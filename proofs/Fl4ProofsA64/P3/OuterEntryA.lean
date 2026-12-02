import Fl4ProofsA64.P3.ScScheduleA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.IpcScReplyTransferA
import Fl4ProofsA64.P1.FastDecline

/-!
The serial AArch64 entry shell on the combined JOIN and MCS base.

* [P] Reuse the frozen MCS clock, budget, timer and root agreements. Supply
  the full saved fault words and the actual IRQ take/classification with
  its architecture successor, independently of the earlier pending probe.
* [S] Use one admitted local serial view. The fast-enabled syscall theorem
  uses P1 fast-hit agreement and concrete decline. The native vector adapter assumes
  the SVC, FP, guest and other early branches have been classified separately.
* [J] Project typed slots at actual lookups, the invocation result and
  reached IPC continuations, and MCS budget and finish records at their
  own successors. Runnable, active-outgoing and inactive-outgoing
  preemption phases each use their own projections.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.OuterEntry

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem withReachedA {α : Type} {program : Result α} {post : α → Prop}
    (h : program ⦃ post ⦄) : program ⦃ r => program = ok r ∧ post r ⦄ := by
  obtain ⟨r, eq, hr⟩ := spec_existsA h
  rw [eq, WP.spec_ok]
  exact ⟨rfl, hr⟩

/-- A CSpace lookup used by receive yields a related held cap or the
precise lookup fault. The other concrete exception constructors cannot
be returned by this lookup. -/
def RecvLookupRelA : core.result.Result capability.Cap error.Exc → Except LookupFailure Cap → Prop
  | .Ok c, .ok cap => CapRelA c cap
  | .Err (.Lookup lf), .error fault => LookupFaultRelA lf fault
  | _, _ => False

theorem lookup_cap_recv_refinesA (th : TypedHeapA) (s : S) (σ : State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (t : U64)
    (ht : th t = some .tcb) (cptr : U64) :
    cspace.lookup_cap st s t cptr ⦃ r =>
      SingleA ((lookupCap (Z := Unit) (specPtr t) (toBl cptr.bv)).run σ) σ (RecvLookupRelA r) ⦄ := by
  unfold cspace.lookup_cap
  refine WP.spec_bind (lookup_slot_refinesA th s σ hR hV t ht cptr) ?_
  rintro result ⟨e, he, hrel, hslot⟩
  cases result with
  | Ok result =>
    cases e with
    | error _ => exact hrel.elim
    | ok found =>
      obtain ⟨slot, rest⟩ := found
      obtain ⟨haddr, -⟩ := hrel
      obtain ⟨p, hp, hkind, -⟩ := hslot
      obtain ⟨cap, hcap, hget⟩ := hR.slot_capA hp hkind
      dsimp only
      rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, bind_ok, WP.spec_ok, haddr]
      refine ⟨.ok cap, ?_, hcap⟩
      unfold lookupCap
      rw [run_bind_okA he]
      exact run_liftEA hget
  | Err lf =>
    cases e with
    | ok _ => exact hrel.elim
    | error fault =>
      rw [WP.spec_ok]
      exact ⟨.error fault, by unfold lookupCap; rw [run_bind_errorA he], hrel⟩

private theorem recvLookupFaultA {m : LFMonad Unit Cap} {σ : State Unit} {e : LookupFailure}
    (h : m.run σ = ({(.error e, σ)}, False)) (p : Word) :
    (capFaultOnFailure p true m).run σ = ({(.error (.capFault p true e), σ)}, False) := by
  unfold capFaultOnFailure
  rw [run_handleE_errA h]
  rfl

private theorem recvLookupCapA {m : LFMonad Unit Cap} {σ : State Unit} {cap : Cap}
    (h : m.run σ = ({(.ok cap, σ)}, False)) (p : Word) :
    (capFaultOnFailure p true m).run σ = ({(.ok cap, σ)}, False) :=
  run_handleE_okA h

private theorem recvLiftMemA {α : Type} {σ τ : State Unit} {v : α} {f : SMonad Unit α}
    (h : (v, τ) ∈ (f σ).1) : (.ok v, τ) ∈ ((NonDetE.liftE (ε := Fault) f).run σ).1 := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  exact mem_bindA.2 ⟨(v, τ), h, rfl⟩

private theorem capRegisterReadA {σ : State Unit} {t : U64} {x : Tcb}
    (hcur : σ.curThread = specPtr t) (hk : σ.kheap (specPtr t) = some (.tcb x)) (r : Register) :
    getCapReg (Z := Unit) r σ = ({(toBl (x.tcbArch.tcbContext.userRegs r), σ)}, False) := by
  unfold getCapReg NonDet.liftM
  rw [nd_gets_bindSc, hcur, nd_bind_singleA' (asUser_getRegister_eqA hk r)]
  rfl

/-- [J] The selected IPC branch has its queue, reply, notification and
fault-delivery projections. They are supplied at the state of receive,
including after an earlier invocation for a combined syscall. -/
structure RecvBranchesA (Rel : S → A → State Unit → Prop) (t : U64) (blocking : Bool)
    (s : S) (a : A) (σ : State Unit) : Prop where
  endpoint : ∀ p b send grant grantReply rc,
    cspace.lookup_cap st s t (L.mem s (regWA t layout.reg.CAP)) =
      ok (.Ok (.Endpoint p b send true grant grantReply)) →
    (rc = .Null ∨ ∃ r g, rc = .Reply r g ∧
      cspace.lookup_cap st s t (L.mem s (regWA t layout.reg.REPLY)) = ok (.Ok rc)) →
    endpoint.receive_ipc st ar s a t (.Endpoint p b send true grant grantReply) blocking rc ⦃ r =>
      ∃ τ, ((), τ) ∈ (receiveIpc (Z := Unit) (specPtr t)
        (absCapA (.Endpoint p b send true grant grantReply)) blocking (absCapA rc) σ).1 ∧ Rel r.1 r.2 τ ⦄
  bound : ∀ p b send, cspace.lookup_cap st s t (L.mem s (regWA t layout.reg.CAP)) =
      ok (.Ok (.Notification p b send true)) →
    getNtfnObjRef (Z := Unit) Notification.ntfnBoundTcb (specPtr p) σ =
      ({(optRefA (L.mem s (Notif.nBoundA p)), σ)}, False)
  signal : ∀ p b send, cspace.lookup_cap st s t (L.mem s (regWA t layout.reg.CAP)) =
      ok (.Ok (.Notification p b send true)) →
    notification.receive_signal st ar s a t p blocking ⦃ r =>
      ∃ τ, ((), τ) ∈ (receiveSignal (Z := Unit) (specPtr t)
        (absCapA (.Notification p b send true)) blocking σ).1 ∧ Rel r.1 r.2 τ ⦄
  fault : ∀ ptr lf e, LookupFaultRelA lf e →
    faults.handle_fault st ar s a t (.Cap ptr true lf) ⦃ r =>
      ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) (specPtr t) (.capFault ptr.bv true e) σ).1 ∧ Rel r.1 r.2 τ ⦄

set_option maxHeartbeats 4500000 in
/-- Receive's two register reads and CSpace lookups refine the port. The
selected IPC or fault operation supplies the joint successor. -/
theorem handle_recv_refinesA (Rel : S → A → State Unit → Prop) (th : TypedHeapA) (s : S)
    (a : A) (σ : State Unit) (blocking canReply : Bool) (t : U64)
    (ht : th t = some .tcb) (hct : sched.cur_thread st s = ok t) (hcur : σ.curThread = specPtr t)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s))
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (capReg : (L.mem s (regWA t layout.reg.CAP)).bv = x.tcbArch.tcbContext.userRegs cap_register)
    (replyReg : (L.mem s (regWA t layout.reg.REPLY)).bv = x.tcbArch.tcbContext.userRegs replyRegister)
    (leaves : RecvBranchesA (st := st) (ar := ar) Rel t blocking s a σ) :
    syscall.handle_recv st ar s a blocking canReply ⦃ r =>
      ∃ τ, ((), τ) ∈ (handleRecv (Z := Unit) blocking canReply σ).1 ∧ Rel r.1 r.2 τ ⦄ := by
  let cp := L.mem s (regWA t layout.reg.CAP)
  let rp := L.mem s (regWA t layout.reg.REPLY)
  have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
      ({(toBl cp.bv, σ)}, False) := by
    unfold NonDet.liftM
    rw [nd_bind_singleA' (asUser_getRegister_eqA hk _), ← capReg]
    rfl
  have replyRead : getCapReg (Z := Unit) replyRegister σ = ({(toBl rp.bv, σ)}, False) := by
    rw [capRegisterReadA hcur hk, ← replyReg]
  have currentRead : (NonDet.gets fun s : State Unit => s.curThread) σ =
      ({(specPtr t, σ)}, False) := by
    change ({(σ.curThread, σ)}, False) = _
    rw [hcur]
  have miss : LookupFaultRelA (.MissingCapability 0#u64) (.missingCapability 0) := rfl
  have fault : ∀ p lf e, LookupFaultRelA lf e →
      (∀ τ, ((), τ) ∈ (handleFault (Z := Unit) (specPtr t) (.capFault p.bv true e) σ).1 →
        ((), τ) ∈ (handleRecv (Z := Unit) blocking canReply σ).1) →
      syscall.cap_fault_recv st ar s a p lf ⦃ r =>
        ∃ τ, ((), τ) ∈ (handleRecv (Z := Unit) blocking canReply σ).1 ∧ Rel r.1 r.2 τ ⦄ := by
    intro p lf e h go
    unfold syscall.cap_fault_recv
    rw [hct, bind_ok]
    exact WP.spec_mono (leaves.fault p lf e h) fun r ⟨τ, hm, hRel⟩ => ⟨τ, go τ hm, hRel⟩
  unfold syscall.handle_recv
  rw [hct, bind_ok, tcb_reg_eqA, bind_ok]
  refine WP.spec_bind (withReachedA (lookup_cap_recv_refinesA th s σ hR hV t ht cp)) ?_
  rintro r ⟨seen, e, he, hr⟩
  cases r with
  | Err exception =>
    cases e with
    | ok _ => cases exception <;> exact hr.elim
    | error lf =>
      cases exception with
      | Lookup lf' =>
        refine fault cp lf' lf hr ?_
        intro τ hm
        rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
        apply mem_bindA.2
        refine ⟨(.error (.capFault cp.bv true lf), σ), ?_, hm⟩
        simp only [ofBl_toBlA]
        rw [run_bind_errorA (recvLookupFaultA he cp.bv)]
        rfl
      | _ => exact hr.elim
  | Ok c =>
    cases e with
    | error _ => exact hr.elim
    | ok ac =>
      obtain ⟨wellFormed, hceq⟩ := hr
      have hcap0 : (capFaultOnFailure (ofBl (toBl cp.bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl cp.bv))).run σ = ({(.ok ac, σ)}, False) :=
        recvLookupCapA he _
      clear wellFormed he
      cases c
      case Endpoint p badge send recv grant grantReply =>
        obtain rfl : absCapA (.Endpoint p badge send recv grant grantReply) = ac := hceq
        have hcap := hcap0
        have rights : (AllowRecv ∈ rightsOfA send recv grant grantReply) ↔ recv = true := by
          simp [AllowRecv, rightsOfA]
        cases recv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine fault cp _ _ miss ?_
          intro τ hm
          rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
          apply mem_bindA.2
          refine ⟨(.error (.capFault cp.bv true (.missingCapability 0)), σ), ?_, hm⟩
          rw [run_bind_okA hcap]
          simp [absCapA, AllowRecv, rightsOfA, ofBl_toBlA]
        · simp only [↓reduceIte]
          cases canReply
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine WP.spec_mono (leaves.endpoint p badge send grant grantReply .Null seen (Or.inl rfl)) ?_
            rintro r ⟨τ, hm, hRel⟩
            refine ⟨τ, ?_, hRel⟩
            rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
            apply mem_bindA.2
            refine ⟨(.ok (), τ), ?_, rfl⟩
            rw [run_bind_okA hcap]
            dsimp only [absCapA]
            rw [if_pos (rights.2 rfl)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [run_bind_okA (run_returnOkA _ _)]
            exact recvLiftMemA hm
          · simp only [↓reduceIte, tcb_reg_eqA, bind_ok]
            refine WP.spec_bind (withReachedA (lookup_cap_recv_refinesA th s σ hR hV t ht rp)) ?_
            rintro r' ⟨replySeen, e', he', hr'⟩
            cases r' with
            | Err exception =>
              cases e' with
              | ok _ => cases exception <;> exact hr'.elim
              | error lf =>
                cases exception with
                | Lookup lf' =>
                  refine fault rp lf' lf hr' ?_
                  intro τ hm
                  rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
                  apply mem_bindA.2
                  refine ⟨(.error (.capFault rp.bv true lf), σ), ?_, hm⟩
                  rw [run_bind_okA hcap]
                  dsimp only [absCapA]
                  rw [if_pos (rights.2 rfl)]
                  simp only [↓reduceIte]
                  have hReply : (lookupReply (Z := Unit)).run σ =
                      ({(.error (.capFault rp.bv true lf), σ)}, False) := by
                    unfold lookupReply
                    rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA currentRead),
                      ofBl_toBlA, run_bind_errorA (recvLookupFaultA he' rp.bv)]
                  rw [run_bind_errorA hReply]
                  rfl
                | _ => exact hr'.elim
            | Ok rc =>
              cases e' with
              | error _ => exact hr'.elim
              | ok arc =>
                obtain ⟨replyWellFormed, hceq'⟩ := hr'
                have hrp := recvLookupCapA he' rp.bv
                clear replyWellFormed he'
                cases rc
                case Reply p' grant' =>
                  obtain rfl : absCapA (.Reply p' grant') = arc := hceq'
                  refine WP.spec_mono
                    (leaves.endpoint p badge send grant grantReply _ seen (Or.inr ⟨p', grant', rfl, replySeen⟩)) ?_
                  rintro r ⟨τ, hm, hRel⟩
                  refine ⟨τ, ?_, hRel⟩
                  rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
                  apply mem_bindA.2
                  refine ⟨(.ok (), τ), ?_, rfl⟩
                  rw [run_bind_okA hcap]
                  dsimp only [absCapA]
                  rw [if_pos (rights.2 rfl)]
                  simp only [↓reduceIte]
                  have hReply : (lookupReply (Z := Unit)).run σ = ({(.ok (absCapA (.Reply p' grant')), σ)}, False) := by
                    unfold lookupReply
                    rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA currentRead),
                      ofBl_toBlA, run_bind_okA hrp]
                    rfl
                  rw [run_bind_okA hReply]
                  exact recvLiftMemA hm
                all_goals
                  refine fault rp _ _ miss ?_
                  intro τ hm
                  rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
                  apply mem_bindA.2
                  refine ⟨(.error (.capFault rp.bv true (.missingCapability 0)), σ), ?_, hm⟩
                  rw [run_bind_okA hcap]
                  dsimp only [absCapA]
                  rw [if_pos (rights.2 rfl)]
                  simp only [↓reduceIte]
                  have hReply : (lookupReply (Z := Unit)).run σ =
                      ({(.error (.capFault rp.bv true (.missingCapability 0)), σ)}, False) := by
                    unfold lookupReply
                    rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA currentRead),
                      ofBl_toBlA, run_bind_okA hrp]
                    rcases CapEqA.eq_or_pt hceq' with rfl | ⟨p'', a'', v'', rfl⟩ <;> rfl
                  rw [run_bind_errorA hReply]
                  rfl
      case Notification p badge send recv =>
        obtain rfl : absCapA (.Notification p badge send recv) = ac := hceq
        have hcap := hcap0
        have rights : (AllowRecv ∈ rightsOfA send recv false false) ↔ recv = true := by
          simp [AllowRecv, rightsOfA]
        refine WP.spec_bind (Notif.obj.Ntfn.bound_tcb.spec s p) ?_
        rintro bound rfl
        let word := L.mem s (Notif.nBoundA p)
        have fits : (optRefA word = some (specPtr t) ∨ optRefA word = none) ↔ (word = t ∨ word = 0#u64) := by
          by_cases hw : word = 0#u64
          · simp [optRefA, hw]
          · rw [optRefA, if_neg hw]
            constructor
            · rintro (h | h)
              · exact Or.inl (specPtr_inj (Option.some.inj h))
              · cases h
            · rintro (rfl | h)
              · exact Or.inl rfl
              · exact (hw h).elim
        cases recv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine fault cp _ _ miss ?_
          intro τ hm
          rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
          apply mem_bindA.2
          refine ⟨(.error (.capFault cp.bv true (.missingCapability 0)), σ), ?_, hm⟩
          rw [run_bind_okA hcap]
          simp [absCapA, AllowRecv, rightsOfA, ofBl_toBlA]
        · have boundRead := run_liftEA (ε := Fault) (leaves.bound p badge send seen)
          by_cases hb : word = t ∨ word = 0#u64
          · have cpass : (if (L.mem s (Notif.nBoundA p) != 0#u64) = true then
                  if (L.mem s (Notif.nBoundA p) != t) = true then
                    syscall.cap_fault_recv st ar s a cp (.MissingCapability 0#u64)
                  else notification.receive_signal st ar s a t p blocking
                else notification.receive_signal st ar s a t p blocking) =
                  notification.receive_signal st ar s a t p blocking := by
              rcases hb with h | h
              · simp only [show L.mem s (Notif.nBoundA p) = t from h, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte, ite_self]
              · simp only [show L.mem s (Notif.nBoundA p) = 0#u64 from h,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [if_pos rfl, cpass]
            refine WP.spec_mono (leaves.signal p badge send seen) ?_
            rintro r ⟨τ, hm, hRel⟩
            refine ⟨τ, ?_, hRel⟩
            rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
            apply mem_bindA.2
            refine ⟨(.ok (), τ), ?_, rfl⟩
            rw [run_bind_okA hcap]
            dsimp only [absCapA]
            rw [if_pos (rights.2 rfl), run_bind_okA boundRead, if_pos (fits.2 hb)]
            exact recvLiftMemA hm
          · have h0 : L.mem s (Notif.nBoundA p) ≠ 0#u64 := fun h => hb (Or.inr h)
            have ht' : L.mem s (Notif.nBoundA p) ≠ t := fun h => hb (Or.inl h)
            have b0 : (L.mem s (Notif.nBoundA p) != 0#u64) = true := by simp [h0]
            have bt : (L.mem s (Notif.nBoundA p) != t) = true := by simp [ht']
            rw [if_pos rfl, if_pos b0, if_pos bt]
            refine fault cp _ _ miss ?_
            intro τ hm
            rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
            apply mem_bindA.2
            refine ⟨(.error (.capFault cp.bv true (.missingCapability 0)), σ), ?_, hm⟩
            rw [run_bind_okA hcap]
            dsimp only [absCapA]
            rw [if_pos (rights.2 rfl), run_bind_okA boundRead, if_neg (fun h => hb (fits.1 h)), ofBl_toBlA]
            rfl
      all_goals
        refine fault cp _ _ miss ?_
        intro τ hm
        rw [handleRecv, nd_gets_bindSc, hcur, nd_bind_oneSc capRead]
        apply mem_bindA.2
        refine ⟨(.error (.capFault cp.bv true (.missingCapability 0)), σ), ?_, hm⟩
        rw [run_bind_okA hcap0]
        rcases CapEqA.eq_or_pt hceq with rfl | ⟨p', a', v', rfl⟩ <;> simp [absCapA, ofBl_toBlA]

private theorem restoreYieldConsumedA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) (v : U64) :
    obj.Sc.set_consumed st sc s v ⦃ s' => ∃ τ,
      setScObjRef (Z := Unit) scConsumedUpdate (scNameA m sc) v.bv σ = ({((), τ)}, False) ∧
      SchedSRA st Z m κ s' τ ∧ τ.machineState = σ.machineState ⦄ := by
  obtain ⟨x, n, hk, R⟩ := H.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_consumed.specSc s sc v) ?_
  rintro s' rfl
  let τ := updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)
  obtain ⟨rel, writes⟩ := R.set_consumed v
  have core : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
  have keep : L.mem (L.wr s (scWA sc 8#u64) v) (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [core]
    apply L.mem_wr_ne (R.hdr (by simp : (8#u64).val < 96) (by simp)).1
      (R.hdr (by simp : (16#u64).val < 96) (by simp)).1
    have fit := R.bounds.2.2
    rw [scWA_val (sc := sc) (K := 8#u64) (by simp; omega),
      scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  refine ⟨τ, ?_, H.scObjA hc hk writes rel rfl rfl rfl rfl keep, rfl⟩
  exact updateSchedContext_eqA hk _

/-- [J] The successful native budget branch supplies the current SC
placement and ownership, including the ordinary nonidle SC selector.
[P] Use the same charge bounds and clock frame as the MCS budget proof. -/
theorem handle_yield_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (Idle : ActIdleA σ)
    (place : EntryBudgetPlaceA st m κ s σ) (nonidle : σ.curSc ≠ idleScPtr)
    (a : A) {Clock : A → MachineState → Prop} (clock : Clock a σ.machineState)
    (timeout : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (minimum : fl4MinBudget = MIN_BUDGET) (minArch : Fl4MinBudgetAgreeA ar a)
    (limit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄) :
    syscall.handle_yield st ar s a ⦃ r => ∃ τ Q R,
      fl4HandleYield (Z := Unit) σ = ({((), τ)}, False) ∧
      SchedSRA st {Z with Q := Q, R := R} m κ r.1 τ ∧ Clock r.2 τ.machineState ⦄ := by
  let sc := L.cscW s
  have hc : sc ∈ Z.C := E.sched.cscC
  have hcur : σ.curSc = scNameA m sc := E.sched.currentScA
  obtain ⟨x, n, hk, R⟩ := E.sched.scr.sc sc hc
  have hx := R.strong (I.active nonidle _ _ (by rwa [hcur]))
  have ne := refills_neL hx.wf
  have hxne : x.scRefills ≠ [] := by simpa [hx.refills] using ne
  unfold syscall.handle_yield
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro csc hcsc
  change csc = sc at hcsc
  subst csc
  refine WP.spec_bind (obj.Sc.consumed.specSc s sc) ?_
  intro old hOld
  refine WP.spec_bind (sched.consumed.specA s) ?_
  intro elapsed hElapsed
  simp only [lift, bind_ok]
  let total := core.num.U64.wrapping_add old elapsed
  have elapsedEq : (L.mem s (L.nodeA s layout.node.CONSUMED)).bv = σ.consumedTime :=
    E.sched.rest.consumed.symm
  have hTotal : total.bv = x.scConsumed + σ.consumedTime := by
    unfold total
    rw [core.num.U64.wrapping_add_bv_eq, hOld, ← R.consumed, hElapsed, elapsedEq]
  refine WP.spec_bind (sporadic.head.spec s sc) ?_
  intro head hHead
  have hAmount : (refillHd x).rAmount = head.amount.bv := by
    rw [refillHd_mapA hx.refills ne, ← head_eqA hx.wf, ← hHead]
    rfl
  refine WP.spec_bind (charge_budget_entry_refinesA E I Idle place a clock timeout minimum minArch limit
    head.amount false) ?_
  rintro ⟨s1, a1⟩ ⟨τ1, Q, Rq, hCharge, H, hClock, -⟩
  refine WP.spec_bind (restoreYieldConsumedA H.sched hc total) ?_
  rintro s2 ⟨τ, hRestore, after, machine⟩
  rw [WP.spec_ok]
  refine ⟨τ, Q, Rq, ?_, after, ?_⟩
  · unfold fl4HandleYield
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (getSchedContext_eqA hk), nd_gets_bindSc,
      nd_bind_oneSc (getRefillHead_eqA hk hxne), hAmount, nd_bind_oneSc hCharge, ← hTotal]
    exact hRestore
  · rw [machine]
    exact hClock

/-- An operation has an actual abstract successor related to its concrete
system and architecture return. -/
def StepPostA (Rel : S → A → State Unit → Prop) (operation : SMonad Unit Unit)
    (σ : State Unit) (r : S × A) : Prop :=
  ∃ τ, ((), τ) ∈ (operation σ).1 ∧ Rel r.1 r.2 τ

/-- [J] Build the existing MCS phase inputs from a reached state before
using this theorem. The post uses the actual scheduler and activation
result and the updated queue and current-owner projections. -/
theorem finish_entry_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {timer : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (arch : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar timer view AR)
    (activation : ∀ (r : S × A) τ Q R Tcur Ccur,
      sched.schedule st ar s a = ok r →
      ((), τ) ∈ (fl4Schedule layout.NUM_DOMAIN_SCHEDULES.val view σ).1 →
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ →
      ScheduleFinishInputsA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur}
        m κ r.1 r.2 τ ar) :
    syscall.finish st ar s a ⦃ r =>
      StepPostA (fun s' _ τ => ∃ Q R Tcur Ccur,
        YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ s' τ)
        (fl4Finish layout.NUM_DOMAIN_SCHEDULES.val view) σ r ⦄ := by
  refine WP.spec_mono (finish_refinesA arch view inputs activation) ?_
  rintro r ⟨τ, Q, R, Tcur, Ccur, h, post⟩
  exact ⟨τ, h, Q, R, Tcur, Ccur, post⟩

/-- [J] The finish producer is applied to a body outcome at the state
which the body actually returned. -/
private theorem serialFinishBindA
    {body : Result (S × A)} {op : SMonad Unit Unit} {σ : State Unit}
    {Rel Final : S → A → State Unit → Prop} {limit : Nat} {view : State Unit → Fl4TimerView}
    (step : body ⦃ r => StepPostA Rel op σ r ⦄)
    (finish : ∀ r τ, body = ok r → ((), τ) ∈ (op σ).1 → Rel r.1 r.2 τ →
      syscall.finish st ar r.1 r.2 ⦃ out => StepPostA Final (fl4Finish limit view) τ out ⦄) :
    (do let (s', a') ← body; syscall.finish st ar s' a') ⦃ r =>
      StepPostA Final (op >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  refine WP.spec_bind (withReachedA step) ?_
  rintro ⟨s', a'⟩ ⟨eq, τ, bodyMem, H⟩
  refine WP.spec_mono (finish (s', a') τ eq bodyMem H) ?_
  rintro r ⟨υ, tail, out⟩
  exact ⟨υ, mem_bindA.2 ⟨((), τ), bodyMem, tail⟩, out⟩

/-- [J] The prefix comes from `budget_ok_refinesA` with the contract's
clock and scheduler projections. The fault leaf is used only at an
actual successful prefix, with its full concrete and abstract payload. -/
theorem budgetFault_refinesA {s : S} {a : A} {σ : State Unit}
    {Rel : S → A → State Unit → Prop} {fault : Fault} {concrete : error.Fault}
    (budget : syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → Rel s' a' τ →
      (do let t ← sched.cur_thread st s'; faults.handle_fault st ar s' a' t concrete) ⦃ r =>
        StepPostA Rel (do let t ← NonDet.gets fun k : State Unit => k.curThread; handleFault t fault) τ r ⦄) :
    (do
      let (b, s', a') ← syscall.budget_ok st ar s a
      if b then do
        let t ← sched.cur_thread st s'
        faults.handle_fault st ar s' a' t concrete
      else ok (s', a')) ⦃ r => StepPostA Rel (fl4BudgetFault fault) σ r ⦄ := by
  refine WP.spec_bind (withReachedA budget) ?_
  rintro ⟨b, s', a'⟩ ⟨eq, τ, bspec, H⟩
  cases b
  · refine (WP.spec_ok _).2 ⟨τ, ?_, H⟩
    rw [fl4BudgetFault, nd_bind_oneSc bspec]
    rfl
  · refine WP.spec_mono (deliver s' a' τ eq bspec H) ?_
    rintro r ⟨υ, mem, rel⟩
    refine ⟨υ, ?_, rel⟩
    rw [fl4BudgetFault, nd_bind_oneSc bspec]
    exact mem

/-- [J] A user exception uses the full words and the reached fault and
finish projections. The port's masked event is an agreement case. -/
theorem userExceptionEntry_refinesA {s : S} {a : A} {σ : State Unit} (number code : U64)
    {Rel Final : S → A → State Unit → Prop} (limit : Nat) (view : State Unit → Fl4TimerView)
    (budget : syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → Rel s' a' τ →
      (do let t ← sched.cur_thread st s'; faults.handle_fault st ar s' a' t (.UserException number code)) ⦃ r =>
        StepPostA Rel (do let t ← NonDet.gets fun k : State Unit => k.curThread
                          handleFault t (.userException number.bv code.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.userException number.bv code.bv) σ).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ r =>
      StepPostA Final (fl4BudgetFault (.userException number.bv code.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  unfold syscall.handle_user_exception
  have h := serialFinishBindA (budgetFault_refinesA budget deliver)
    (fun r τ _ mem rel => finish r.1 r.2 τ mem rel)
  obtain ⟨⟨b, s', a'⟩, budgetEq, _⟩ := spec_existsA budget
  simp only [budgetEq, bind_ok] at h ⊢
  exact h

private theorem vmFaultWordsA (addr esr : U64) :
    (do
      let status ← esr >>> 26#i32
      let ec ← lift (status &&& 63#u64)
      vspace.vm_fault addr esr (ec = 32#u64)) =
      ok (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) := by
  rw [shr_eqA esr 26#i32 (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok, vspace.vm_fault]
  congr 2
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  exact ⟨fun h => congrArg UScalar.bv h, P1.eq_of_bv⟩

/-- [J] A native abort follows the actual budget and IRQ-independent
finish path. ESR and FAR/ELR observations enter with their full widths. -/
theorem vmFaultEntry_refinesA {s : S} {a : A} {σ : State Unit} (addr esr : U64)
    {Rel Final : S → A → State Unit → Prop} (limit : Nat) (view : State Unit → Fl4TimerView)
    (budget : syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → Rel s' a' τ →
      (do let t ← sched.cur_thread st s'
          faults.handle_fault st ar s' a' t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32)))) ⦃ r =>
        StepPostA Rel (do let t ← NonDet.gets fun k : State Unit => k.curThread
                          handleFault t (fl4VmFault addr.bv esr.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (fl4VmFault addr.bv esr.bv) σ).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vm_fault st ar s a addr esr ⦃ r =>
      StepPostA Final (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  unfold syscall.handle_vm_fault
  have step (s' : S) (a' : A) :
      (do
        let t ← sched.cur_thread st s'
        let i ← esr >>> 26#i32
        let ec ← lift (i &&& 63#u64)
        let fault ← vspace.vm_fault addr esr (ec = 32#u64)
        faults.handle_fault st ar s' a' t fault) =
      (do
        let t ← sched.cur_thread st s'
        faults.handle_fault st ar s' a' t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32)))) := by
    apply congrArg (fun k => Std.bind (sched.cur_thread st s') k)
    funext t
    have reassoc :
        Std.bind (do let i ← esr >>> 26#i32
                     let ec ← lift (i &&& 63#u64)
                     vspace.vm_fault addr esr (ec = 32#u64))
          (fun fault => faults.handle_fault st ar s' a' t fault) =
        (do let i ← esr >>> 26#i32
            let ec ← lift (i &&& 63#u64)
            let fault ← vspace.vm_fault addr esr (ec = 32#u64)
            faults.handle_fault st ar s' a' t fault) := by
      rw [Std.bind_assoc]
      apply congrArg (Std.bind (esr >>> 26#i32))
      funext i
      rw [Std.bind_assoc]
    exact reassoc.symm.trans (by rw [vmFaultWordsA, bind_ok])
  have h := serialFinishBindA (budgetFault_refinesA budget deliver)
    (fun r τ _ mem rel => finish r.1 r.2 τ mem rel)
  obtain ⟨⟨b, s', a'⟩, budgetEq, _⟩ := spec_existsA budget
  simp only [budgetEq, bind_ok] at h ⊢
  cases b
  · exact h
  · exact (congrArg (fun p : Result (S × A) =>
      (do let (sf, af) ← p; syscall.finish st ar sf af) ⦃ r =>
        StepPostA Final (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄)
      (step s' a')).mpr h

/-- [J] The timestamp and plain budget prefix supplies the reached IRQ
state. The service contract consumes the observed IRQ on both Boolean
outcomes before entering the common finish. -/
theorem interruptEntry_refinesA {s : S} {a : A} {σ : State Unit} (irq : U64)
    {Rel Final : S → A → State Unit → Prop} (limit : Nat) (view : State Unit → Fl4TimerView)
    (service : SMonad Unit Unit)
    (budget : (do let (s', a') ← sched.update_timestamp st ar s a; sched.check_budget st ar s' a') ⦃ r =>
      ∃ τ, ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(r.1, τ)}, False) ∧
        Rel r.2.1 r.2.2 τ ⦄)
    (handle : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) =
        ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      Rel s' a' τ → interrupt.handle_interrupt st ar s' a' irq ⦃ r => StepPostA Rel service τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4AcceptedIrqBody service σ).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ r =>
      StepPostA Final (fl4AcceptedIrqBody service >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  have body : (do
      let (_, s', a') ← do
        let (s0, a0) ← sched.update_timestamp st ar s a
        sched.check_budget st ar s0 a0
      interrupt.handle_interrupt st ar s' a' irq) ⦃ r => StepPostA Rel (fl4AcceptedIrqBody service) σ r ⦄ := by
    refine WP.spec_bind (withReachedA budget) ?_
    rintro ⟨b, s', a'⟩ ⟨budgetEq, τ, bspec, H⟩
    refine WP.spec_mono (handle b s' a' τ budgetEq bspec H) ?_
    rintro r ⟨υ, mem, related⟩
    refine ⟨υ, ?_, related⟩
    unfold fl4AcceptedIrqBody
    rw [← nd_bind_assocSc, nd_bind_oneSc bspec]
    exact mem
  unfold syscall.handle_interrupt_entry
  have h := serialFinishBindA body (fun r τ _ mem rel => finish r.1 r.2 τ mem rel)
  obtain ⟨⟨b, s', a'⟩, budgetEq, _⟩ := spec_existsA budget
  obtain ⟨⟨s0, a0⟩, timestamp, checked⟩ := bind_eq_ok budgetEq
  change sched.check_budget st ar s0 a0 = ok (b, s', a') at checked
  simp only [timestamp, bind_ok] at h ⊢
  change (do let (_, s2, a2) ← sched.check_budget st ar s0 a0
             let (s3, a3) ← interrupt.handle_interrupt st ar s2 a2 irq
             syscall.finish st ar s3 a3) ⦃ _ ⦄
  change (do
    let (s2, a2) ← (do let (_, s1, a1) ← sched.check_budget st ar s0 a0
                       interrupt.handle_interrupt st ar s1 a1 irq)
    syscall.finish st ar s2 a2) ⦃ _ ⦄ at h
  simp only [checked, bind_ok] at h ⊢
  exact h

private theorem settle_ok_memA {pending : SMonad Unit Unit} {op : PMonad Unit Unit}
    {σ τ : State Unit} (h : (.ok (), τ) ∈ (op.run σ).1) :
    ((), τ) ∈ (fl4SettleDispatch pending op σ).1 :=
  mem_bindA.2 ⟨(.ok (), τ), h, rfl⟩

private theorem settle_error_memA {pending : SMonad Unit Unit} {op : PMonad Unit Unit}
    {σ τ υ : State Unit} (h : (.error (), τ) ∈ (op.run σ).1)
    (tail : ((), υ) ∈ (fl4PreemptionPath pending τ).1) :
    ((), υ) ∈ (fl4SettleDispatch pending op σ).1 :=
  mem_bindA.2 ⟨(.error (), τ), h, tail⟩

/-- Encode the standard eleven syscall cases using the extracted ABI. -/
def syscallNumberA : Syscall → I64
  | .sysCall => fl4_abi.syscall.SysCall
  | .sysReplyRecv => fl4_abi.syscall.SysReplyRecv
  | .sysNBSendRecv => fl4_abi.syscall.SysNBSendRecv
  | .sysNBSendWait => fl4_abi.syscall.SysNBSendWait
  | .sysSend => fl4_abi.syscall.SysSend
  | .sysNBSend => fl4_abi.syscall.SysNBSend
  | .sysRecv => fl4_abi.syscall.SysRecv
  | .sysNBRecv => fl4_abi.syscall.SysNBRecv
  | .sysWait => fl4_abi.syscall.SysWait
  | .sysNBWait => fl4_abi.syscall.SysNBWait
  | .sysYield => fl4_abi.syscall.SysYield

theorem syscallNumberInRangeA (call : Syscall) :
    ¬syscallNumberA call < fl4_abi.syscall.SYSCALL_MIN ∧
    ¬fl4_abi.syscall.SYSCALL_MAX < syscallNumberA call := by
  cases call <;> simp only [syscallNumberA, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
    fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv,
    fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend,
    fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait,
    fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysYield] <;> decide

private theorem syscallNumber_injA (x y : Syscall) : syscallNumberA x = syscallNumberA y ↔ x = y := by
  constructor
  · intro h
    cases x <;> cases y <;> try rfl
    all_goals exfalso
    all_goals simp only [syscallNumberA, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysSend,
      fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv,
      fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysYield] at h
    all_goals revert h
    all_goals decide
  · exact congrArg syscallNumberA

/-- Which first-phase leaf the proof may use for this request. The
dispatcher theorem checks these selectors against the extracted code
and the abstract dispatcher table. -/
inductive DispatchInvokeAtA (cap reply dest : U64) :
    Syscall → Bool → Bool → Bool → Bool → U64 → Prop where
  | send : DispatchInvokeAtA cap reply dest .sysSend false true false false cap
  | nbsend : DispatchInvokeAtA cap reply dest .sysNBSend false false false false cap
  | call : DispatchInvokeAtA cap reply dest .sysCall true true true false cap
  | replyRecv : DispatchInvokeAtA cap reply dest .sysReplyRecv false false true true reply
  | nbsendRecv : DispatchInvokeAtA cap reply dest .sysNBSendRecv false false true true dest
  | nbsendWait : DispatchInvokeAtA cap reply dest .sysNBSendWait false false true true reply

/-- Which standalone receive leaf the proof may use. -/
inductive DispatchRecvAtA : Syscall → Bool → Bool → Prop where
  | recv : DispatchRecvAtA .sysRecv true true
  | nbrecv : DispatchRecvAtA .sysNBRecv false true
  | wait : DispatchRecvAtA .sysWait true false
  | nbwait : DispatchRecvAtA .sysNBWait false false

/-- Combined receive's reply-register use is selected by the syscall. -/
inductive DispatchCombinedAtA : Syscall → Bool → Prop where
  | replyRecv : DispatchCombinedAtA .sysReplyRecv true
  | nbsendRecv : DispatchCombinedAtA .sysNBSendRecv true
  | nbsendWait : DispatchCombinedAtA .sysNBSendWait false

/-- [J] A concrete invocation returns the same success or preemption as
the chosen dispatcher and relates the corresponding successor. The
post-preemption and combined receive hooks consume only reached results. -/
structure DispatchBranchesA (st : machine.Store S) (ar : machine.Arch A)
    (s : S) (a : A) (σ : State Unit)
    (call : Syscall) (cap reply dest : U64)
    (invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Unit Unit)
    (pending : SMonad Unit Unit) (InvRel : Except Unit Unit → S → A → State Unit → Prop)
    (Rel : S → A → State Unit → Prop) : Prop where
  inv : ∀ calling blocking donate first (cptr : U64),
    DispatchInvokeAtA cap reply dest call calling blocking donate first cptr →
    syscall.handle_invocation st ar s a calling blocking donate first cptr ⦃ r =>
      ∃ e τ, (e, τ) ∈ ((invoke calling blocking donate first (toBl cptr.bv)).run σ).1 ∧
        r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err .Preempted) ∧
        InvRel e r.2.1 r.2.2 τ ⦄
  done : ∀ calling blocking donate first (cptr : U64) s' a' τ,
    DispatchInvokeAtA cap reply dest call calling blocking donate first cptr →
    first = false →
    syscall.handle_invocation st ar s a calling blocking donate first cptr = ok (.Ok (), s', a') →
    (.ok (), τ) ∈ ((invoke calling blocking donate first (toBl cptr.bv)).run σ).1 →
    InvRel (.ok ()) s' a' τ → Rel s' a' τ
  preempt : ∀ calling blocking donate first (cptr : U64) s' a' τ,
    DispatchInvokeAtA cap reply dest call calling blocking donate first cptr →
    syscall.handle_invocation st ar s a calling blocking donate first cptr = ok (.Err .Preempted, s', a') →
    (.error (), τ) ∈ ((invoke calling blocking donate first (toBl cptr.bv)).run σ).1 →
    InvRel (.error ()) s' a' τ →
    syscall.after_invocation st ar s' a' (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA Rel (fl4PreemptionPath pending) τ r.2 ⦄
  combined : ∀ (cptr : U64) (receiveReply : Bool) s' a' τ,
    DispatchInvokeAtA cap reply dest call false false true true cptr →
    DispatchCombinedAtA call receiveReply →
    syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s', a') →
    (.ok (), τ) ∈ ((invoke false false true true (toBl cptr.bv)).run σ).1 →
    InvRel (.ok ()) s' a' τ →
    syscall.handle_recv st ar s' a' true receiveReply ⦃ r => StepPostA Rel (handleRecv true receiveReply) τ r ⦄
  recv : ∀ blocking receiveReply, DispatchRecvAtA call blocking receiveReply →
    syscall.handle_recv st ar s a blocking receiveReply ⦃ r =>
      StepPostA Rel (handleRecv blocking receiveReply) σ r ⦄
  yield : call = .sysYield → syscall.handle_yield st ar s a ⦃ r => StepPostA Rel fl4HandleYield σ r ⦄

private theorem dispatchInvokeOnlyA
    {s : S} {a : A} {σ : State Unit} {invoke pending InvRel Rel}
    {call : Syscall} {cap reply dest : U64}
    (B : DispatchBranchesA st ar s a σ call cap reply dest invoke pending InvRel Rel)
    {calling blocking donate first : Bool} {cp : U64}
    (allowed : DispatchInvokeAtA cap reply dest call calling blocking donate first cp) (last : first = false) :
    (do let (e, s1, a1) ← syscall.handle_invocation st ar s a calling blocking donate first cp
        let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 e
        ok (s2, a2)) ⦃ r =>
      StepPostA Rel (fl4SettleDispatch pending (invoke calling blocking donate first (toBl cp.bv))) σ r ⦄ := by
  refine WP.spec_bind (withReachedA (B.inv calling blocking donate first cp allowed)) ?_
  rintro ⟨r, s1, a1⟩ ⟨eq, e, τ, mem, rEq, R⟩
  cases e with
  | ok u =>
    cases u
    change r = .Ok () at rEq
    subst r
    change (do let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 (.Ok ())
               ok (s2, a2)) ⦃ _ ⦄
    rw [show syscall.after_invocation st ar s1 a1 (.Ok ()) = ok (true, s1, a1) from rfl, bind_ok]
    refine (WP.spec_ok _).2 ⟨τ, settle_ok_memA mem, ?_⟩
    exact B.done calling blocking donate first cp s1 a1 τ allowed last eq mem R
  | error u =>
    cases u
    change r = .Err .Preempted at rEq
    subst r
    refine WP.spec_bind (B.preempt calling blocking donate first cp s1 a1 τ allowed eq mem R) ?_
    rintro ⟨b, s2, a2⟩ ⟨_, υ, tail, related⟩
    exact (WP.spec_ok _).2 ⟨υ, settle_error_memA mem tail, related⟩

private theorem dispatchCombinedA
    {s : S} {a : A} {σ : State Unit} {invoke pending InvRel Rel}
    {call : Syscall} {cap replyPtr dest cp : U64} {reply : Bool}
    (B : DispatchBranchesA st ar s a σ call cap replyPtr dest invoke pending InvRel Rel)
    (allowed : DispatchInvokeAtA cap replyPtr dest call false false true true cp)
    (receive : DispatchCombinedAtA call reply) :
    (do let (e, s1, a1) ← syscall.handle_invocation st ar s a false false true true cp
        let (go, s2, a2) ← syscall.after_invocation st ar s1 a1 e
        if go then syscall.handle_recv st ar s2 a2 true reply else ok (s2, a2)) ⦃ r =>
      StepPostA Rel (fl4SettleDispatch pending (do
        invoke false false true true (toBl cp.bv)
        withoutPreemption (handleRecv true reply))) σ r ⦄ := by
  refine WP.spec_bind (withReachedA (B.inv false false true true cp allowed)) ?_
  rintro ⟨r, s1, a1⟩ ⟨eq, e, τ, mem, rEq, R⟩
  cases e with
  | ok u =>
    cases u
    change r = .Ok () at rEq
    subst r
    change (do let (b, s2, a2) ← syscall.after_invocation st ar s1 a1 (.Ok ())
               if b then syscall.handle_recv st ar s2 a2 true reply else ok (s2, a2)) ⦃ _ ⦄
    rw [show syscall.after_invocation st ar s1 a1 (.Ok ()) = ok (true, s1, a1) from rfl, bind_ok]
    change syscall.handle_recv st ar s1 a1 true reply ⦃ _ ⦄
    refine WP.spec_mono (B.combined cp reply s1 a1 τ allowed receive eq mem R) ?_
    rintro out ⟨υ, tail, related⟩
    refine ⟨υ, settle_ok_memA ?_, related⟩
    rw [ExceptT.run_bind]
    exact mem_bindA.2 ⟨(.ok (), τ), mem, liftE_memA tail⟩
  | error u =>
    cases u
    change r = .Err .Preempted at rEq
    subst r
    have errorMem : (.error (), τ) ∈ ((do
          invoke false false true true (toBl cp.bv)
          withoutPreemption (handleRecv (Z := Unit) true reply) : PMonad Unit Unit).run σ).1 := by
      rw [ExceptT.run_bind]
      exact mem_bindA.2 ⟨(.error (), τ), mem, rfl⟩
    refine WP.spec_bind (B.preempt false false true true cp s1 a1 τ allowed eq mem R) ?_
    rintro ⟨b, s2, a2⟩ ⟨stopped, υ, tail, related⟩
    change b = false at stopped
    subst b
    exact (WP.spec_ok _).2 ⟨υ, settle_error_memA errorMem tail, related⟩

/-- [J] The CAP, REPLY and destination registers come from the current
TCB and the same abstract context. This theorem matches the eleven
serial cases, including the three conditional receive continuations. -/
theorem dispatchSyscall_refinesA {s : S} {a : A} {σ : State Unit} {invoke pending InvRel Rel}
    (call : Syscall) {t : U64} {x : Tcb} (hct : sched.cur_thread st s = ok t)
    (B : DispatchBranchesA st ar s a σ call
      (L.mem s (regWA t layout.reg.CAP))
      (L.mem s (regWA t layout.reg.REPLY))
      (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)) invoke pending InvRel Rel)
    (hcur : σ.curThread = specPtr t) (hk : σ.kheap (specPtr t) = some (.tcb x))
    (cap : x.tcbArch.tcbContext.userRegs cap_register = (L.mem s (regWA t layout.reg.CAP)).bv)
    (reply : x.tcbArch.tcbContext.userRegs replyRegister = (L.mem s (regWA t layout.reg.REPLY)).bv)
    (dest : x.tcbArch.tcbContext.userRegs nbsendRecvDest = (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)).bv) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA Rel (fl4SettleDispatch pending (fl4DispatchSyscall invoke call)) σ r ⦄ := by
  have capRead := run_liftEA (ε := Unit) (capRegisterReadA hcur hk cap_register)
  have replyRead := run_liftEA (ε := Unit) (capRegisterReadA hcur hk replyRegister)
  have destRead := run_liftEA (ε := Unit) (capRegisterReadA hcur hk nbsendRecvDest)
  rw [cap] at capRead
  rw [reply] at replyRead
  rw [dest] at destRead
  unfold syscall.dispatch_syscall
  rw [hct, bind_ok, tcb_reg_eqA, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [← syscallNumberA.eq_1, ← syscallNumberA.eq_2, ← syscallNumberA.eq_3,
    ← syscallNumberA.eq_4, ← syscallNumberA.eq_5, ← syscallNumberA.eq_6, ← syscallNumberA.eq_7,
    ← syscallNumberA.eq_8, ← syscallNumberA.eq_9, ← syscallNumberA.eq_10, ← syscallNumberA.eq_11,
    syscallNumber_injA]
  cases call <;> simp only [fl4DispatchSyscall, fl4HandleSyscallWith,
    reduceCtorEq, ↓reduceIte]
  case sysRecv | sysNBRecv | sysWait | sysNBWait =>
    refine WP.spec_mono (B.recv _ _ (by constructor)) ?_
    rintro r ⟨τ, mem, related⟩
    exact ⟨τ, settle_ok_memA (liftE_memA mem), related⟩
  case sysYield =>
    exact WP.spec_mono (B.yield rfl) fun r ⟨τ, mem, related⟩ =>
      ⟨τ, settle_ok_memA (liftE_memA mem), related⟩
  case sysSend | sysNBSend | sysCall =>
    refine WP.spec_mono (dispatchInvokeOnlyA B (by constructor) rfl) ?_
    rintro r ⟨τ, mem, related⟩
    refine ⟨τ, ?_, related⟩
    obtain ⟨step, body, after⟩ := mem_bindA.1 mem
    refine mem_bindA.2 ⟨step, ?_, after⟩
    rw [run_bind_okA capRead]
    exact body
  case sysReplyRecv | sysNBSendWait =>
    refine WP.spec_mono (dispatchCombinedA B (by constructor) (by constructor)) ?_
    rintro r ⟨τ, mem, related⟩
    refine ⟨τ, ?_, related⟩
    obtain ⟨step, body, after⟩ := mem_bindA.1 mem
    refine mem_bindA.2 ⟨step, ?_, after⟩
    unfold withoutPreemption
    rw [run_bind_okA replyRead]
    exact body
  case sysNBSendRecv =>
    rw [tcb_reg_eqA, bind_ok]
    refine WP.spec_mono (dispatchCombinedA B (by constructor) (by constructor)) ?_
    rintro r ⟨τ, mem, related⟩
    refine ⟨τ, ?_, related⟩
    obtain ⟨step, body, after⟩ := mem_bindA.1 mem
    refine mem_bindA.2 ⟨step, ?_, after⟩
    unfold withoutPreemption
    rw [run_bind_okA destRead]
    exact body

private theorem liftedSingletonA {α : Type} {m : SMonad Unit α} {σ τ : State Unit} {v : α}
    (h : m σ = ({(v, τ)}, False)) :
    (NonDetE.liftE (ε := Unit) m).run σ = ({(.ok v, τ)}, False) := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  change (m >>= fun v => NonDet.pure (Except.ok v : Except Unit α)) σ = _
  rw [nd_bind_oneSc h]
  rfl

private theorem budgetSettledA {σ τ : State Unit} {b : Bool} {invoke pending} {call : Syscall}
    (h : fl4BudgetOk (Z := Unit) σ = ({(b, τ)}, False)) :
    fl4SettleDispatch pending (fl4SerialSyscallBody invoke call) σ =
    (if b then fl4SettleDispatch pending (fl4DispatchSyscall invoke call) τ
     else ({((), τ)}, False)) := by
  have runs : (fl4SerialSyscallBody invoke call).run σ =
      (NonDetE.whenE (b = true) (fl4DispatchSyscall invoke call)).run τ := by
    unfold fl4SerialSyscallBody
    rw [ExceptT.run_bind]
    exact nd_bind_oneSc (liftedSingletonA h) _
  calc
    _ = fl4SettleDispatch pending (NonDetE.whenE (b = true) (fl4DispatchSyscall invoke call)) τ := by
      simp only [fl4SettleDispatch, NonDetE.catch, NonDet.bind, runs]
    _ = _ := by
      cases b
      · unfold fl4SettleDispatch NonDetE.catch
        change (NonDet.pure (Except.ok () : Except Unit Unit) >>= _) τ = _
        have one : NonDet.pure (Except.ok () : Except Unit Unit) τ = ({(.ok (), τ)}, False) := rfl
        rw [nd_bind_oneSc one]
        rfl
      · rfl

/-- [J] Dispatch occurs at the actual successful budget successor, or
after the observed fast decline on the same abstract state. Finish
consumes the body successor even when the budget check declined. -/
theorem knownSyscallCore_refinesA {s : S} {a : A} {σ : State Unit} {t : U64}
    (call : Syscall) (fast : Bool) {invoke pending} {Rel Final : S → A → State Unit → Prop}
    (limit : Nat) (view : State Unit → Fl4TimerView)
    (hct : sched.cur_thread st s = ok t)
    {flags : U64} {sPC : S} {τPC : State Unit}
    (writePC : obj.Tcb.set_reg st t s layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (L.mem s (regWA t layout.reg.NEXT_IP)) 4#u64) = ok sPC)
    (pc : fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False))
    (readFlags : obj.Tcb.flags st t sPC = ok flags)
    (untrapped : ¬ ((flags &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) != 0#u64) = true)
    (budget : syscall.budget_ok st ar sPC a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) τPC = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (dispatch : ∀ sb ab sd ad τ,
      syscall.budget_ok st ar sPC a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      ((sd, ad) = (sb, ab) ∨
        (fast = true ∧ call = .sysReplyRecv ∧ fastpath.reply_recv st ar sb ab = ok (false, sd, ad))) →
      Rel sd ad τ → syscall.dispatch_syscall st ar sd ad (syscallNumberA call) ⦃ r =>
        StepPostA Rel (fl4SettleDispatch pending (fl4DispatchSyscall invoke call)) τ r ⦄)
    (decline : fast = true → call = .sysReplyRecv → ∀ s' a' τ,
      syscall.budget_ok st ar sPC a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) → Rel s' a' τ →
      fastpath.reply_recv st ar s' a' ⦃ r => r.1 = false ∧ Rel r.2.1 r.2.2 τ ⦄)
    (finish : ∀ s' a' τ,
      ((), τ) ∈ (fl4SettleDispatch pending (fl4SerialSyscallBody invoke call) τPC).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r =>
        StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.syscall st ar s a (syscallNumberA call) fast ⦃ r =>
      r.1 = false ∧ StepPostA Final (fl4SerialSyscallEntry limit view pending invoke call) σ r.2 ⦄ := by
  have finishAt (s' : S) (a' : A) (τ : State Unit)
      (mem : ((), τ) ∈ (fl4SettleDispatch pending (fl4SerialSyscallBody invoke call) τPC).1)
      (rel : Rel s' a' τ) :
      (do let (ss, aa) ← syscall.finish st ar s' a'
          ok (false, ss, aa)) ⦃ r =>
        r.1 = false ∧ StepPostA Final (fl4SerialSyscallEntry limit view pending invoke call) σ r.2 ⦄ := by
    refine WP.spec_bind (finish s' a' τ mem rel) ?_
    rintro ⟨ss, aa⟩ ⟨υ, tail, post⟩
    refine (WP.spec_ok _).2 ⟨rfl, υ, ?_, post⟩
    unfold fl4SerialSyscallEntry fl4CallSerial
    rw [nd_gets_bindSc, nd_bind_oneSc pc]
    exact mem_bindA.2 ⟨((), τ), mem, tail⟩
  have dispatchAt (sb : S) (ab : A) (s' : S) (a' : A) (τ : State Unit)
      (eq : syscall.budget_ok st ar sPC a = ok (true, sb, ab))
      (b : fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False))
      (route : (s', a') = (sb, ab) ∨
        (fast = true ∧ call = .sysReplyRecv ∧ fastpath.reply_recv st ar sb ab = ok (false, s', a')))
      (rel : Rel s' a' τ) :
      (do let (sd, ad) ← syscall.dispatch_syscall st ar s' a' (syscallNumberA call)
          let (ss, aa) ← syscall.finish st ar sd ad
          ok (false, ss, aa)) ⦃ r =>
        r.1 = false ∧ StepPostA Final (fl4SerialSyscallEntry limit view pending invoke call) σ r.2 ⦄ := by
    refine WP.spec_bind (dispatch sb ab s' a' τ eq b route rel) ?_
    rintro ⟨sd, ad⟩ ⟨υ, mem, rel'⟩
    refine finishAt sd ad υ ?_ rel'
    rw [budgetSettledA b]
    exact mem
  unfold syscall.syscall
  rw [hct, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok, writePC, readFlags]
  have bounds := syscallNumberInRangeA call
  rw [if_neg untrapped, if_neg bounds.1, if_neg bounds.2]
  refine WP.spec_bind (withReachedA budget) ?_
  rintro ⟨go, s', a'⟩ ⟨eq, τ, b, rel⟩
  cases go
  · refine finishAt s' a' τ ?_ rel
    rw [budgetSettledA b]
    rfl
  · by_cases hf : fast = true
    · by_cases hr : call = .sysReplyRecv
      · have num : syscallNumberA call = fl4_abi.syscall.SysReplyRecv := by rw [hr]; rfl
        simp only [hf, num, ↓reduceIte]
        refine WP.spec_bind (withReachedA (decline hf hr s' a' τ eq b rel)) ?_
        rintro ⟨hit, s'', a''⟩ ⟨observed, noHit, rel'⟩
        change hit = false at noHit
        subst hit
        change (do
          let (sd, ad) ← syscall.dispatch_syscall st ar s'' a'' fl4_abi.syscall.SysReplyRecv
          let (ss, aa) ← syscall.finish st ar sd ad
          ok (false, ss, aa)) ⦃ _ ⦄
        rw [← num]
        exact dispatchAt s' a' s'' a'' τ eq b (Or.inr ⟨hf, hr, observed⟩) rel'
      · have num : syscallNumberA call ≠ fl4_abi.syscall.SysReplyRecv := fun h =>
          hr ((syscallNumber_injA call .sysReplyRecv).1 h)
        simp only [hf, num, ↓reduceIte]
        exact dispatchAt s' a' s' a' τ eq b (Or.inl rfl) rel
    · simp only [hf, ↓reduceIte]
      exact dispatchAt s' a' s' a' τ eq b (Or.inl rfl) rel

/-- The public syscall wrappers drop the fast-path result. The serial
hardware dispatcher can use the same core result with the Boolean
preserved via `syscall.handle_syscall_fast`. -/
theorem syscallReturn_refinesA {s : S} {a : A} {number : I64} (fast : Bool) {Post : S × A → Prop}
    (core : syscall.syscall st ar s a number fast ⦃ r => Post r.2 ⦄) :
    (if fast then syscall.handle_syscall st ar s a number
      else syscall.handle_syscall_general st ar s a number) ⦃ Post ⦄ := by
  cases fast <;> simp only [Bool.false_eq_true, ↓reduceIte, syscall.handle_syscall, syscall.handle_syscall_general]
  all_goals
    refine WP.spec_bind core ?_
    rintro ⟨_, s', a'⟩ h
    exact (WP.spec_ok (s', a')).2 h

/-- [J] With fast paths disabled, the word selected by the caller (raw
trapped X8 or bit-cast signed X7) reaches the ordinary unknown-syscall
fault handler. Both budget outcomes use the same finish. -/
theorem unknownSyscallFault_refinesA {s : S} {a : A} {σ : State Unit} (number : U64)
    {Rel Final : S → A → State Unit → Prop} (limit : Nat) (view : State Unit → Fl4TimerView)
    (budget : syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧ Rel r.2.1 r.2.2 τ ⦄)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → Rel s' a' τ →
      (do let t ← sched.cur_thread st s'; faults.handle_fault st ar s' a' t (.UnknownSyscall number)) ⦃ r =>
        StepPostA Rel (do let t ← NonDet.gets fun k : State Unit => k.curThread
                          handleFault t (.unknownSyscallException number.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1 →
      Rel s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ r => r.1 = false ∧
      StepPostA Final (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish limit view) σ r.2 ⦄ := by
  have close (s' : S) (a' : A) (τ : State Unit)
      (mem : ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1)
      (related : Rel s' a' τ) :
      (do let (s'', a'') ← syscall.finish st ar s' a'
          ok (false, s'', a'')) ⦃ r => r.1 = false ∧
        StepPostA Final (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish limit view) σ r.2 ⦄ := by
    refine WP.spec_bind (finish s' a' τ mem related) ?_
    rintro ⟨s'', a''⟩ ⟨υ, tail, final⟩
    exact (WP.spec_ok (false, s'', a'')).2 ⟨rfl, υ, mem_bindA.2 ⟨((), τ), mem, tail⟩, final⟩
  unfold syscall.unknown_syscall_fault
  refine WP.spec_bind (withReachedA budget) ?_
  rintro ⟨go, s', a'⟩ ⟨seen, τ, bspec, rel⟩
  cases go
  · refine close s' a' τ ?_ rel
    rw [fl4BudgetFault, nd_bind_oneSc bspec]
    rfl
  · change (do let t ← sched.cur_thread st s'
               let (s'', a'') ← faults.handle_fault st ar s' a' t (.UnknownSyscall number)
               let (sf, af) ← syscall.finish st ar s'' a''
               ok (false, sf, af)) ⦃ _ ⦄
    obtain ⟨r, run, υ, delivered, rRel⟩ := spec_existsA (deliver s' a' τ seen bspec rel)
    obtain ⟨t, current, fault⟩ := bind_eq_ok run
    change faults.handle_fault st ar s' a' t (.UnknownSyscall number) = ok r at fault
    rw [current, bind_ok, fault, bind_ok]
    obtain ⟨sf, af⟩ := r
    refine close sf af υ ?_ rRel
    rw [fl4BudgetFault, nd_bind_oneSc bspec]
    exact delivered

/-- [J] The saved NextIP is projected from the current TCB. The wrapper
writes just FaultIP, using modulo-64-bit subtraction of the SVC width. -/
theorem syscallFaultIP_eqA {s : S} {σ : State Unit} {t : U64} {x : Tcb}
    (hcur : σ.curThread = specPtr t) (hk : σ.kheap (specPtr t) = some (.tcb x))
    (next : x.tcbArch.tcbContext.userRegs nextInstructionRegister =
      (L.mem s (regWA t layout.reg.NEXT_IP)).bv) :
    let ip := core.num.U64.wrapping_sub (L.mem s (regWA t layout.reg.NEXT_IP)) 4#u64
    obj.Tcb.set_reg st t s layout.reg.FAULT_IP ip = ok (L.wr s (regA t layout.reg.FAULT_IP) ip) ∧
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ =
        ({((), updKSc σ (specPtr t) (.tcb (yieldRegA x faultRegister ip.bv)))}, False) := by
  dsimp only
  refine ⟨Endp.set_reg_eqA _ _ _ _, ?_⟩
  rw [hcur, core.num.U64.wrapping_sub_bv_eq, ← next, ← yieldAsUserRegA hk]
  unfold fl4SyscallFaultIP asUser
  have get : NonDet.getsThe (getTcb (Z := Unit) (specPtr t)) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]
    rfl
  simp only [nd_bind_oneSc get, nd_pure_bindSc]
  have regs :
      (NonDet.bind (getRegister nextInstructionRegister) fun n => setRegister faultRegister (n - 4))
          (archTcbContextGet x.tcbArch) =
        setRegister faultRegister (x.tcbArch.tcbContext.userRegs nextInstructionRegister - 4)
          (archTcbContextGet x.tcbArch) := by
    change (getRegister nextInstructionRegister >>= _) (archTcbContextGet x.tcbArch) = _
    rw [getRegister, nd_gets_bindSc]
    rfl
  rw [regs] <;> rfl

/-- The pending IRQ reported by the platform is independent of any
earlier budget preemption probe. An absent IRQ keeps the poll's state. -/
def pendingIrqA (poll : SMonad Unit (Option Word)) (service : Word → SMonad Unit Unit) :
    SMonad Unit Unit := do
  let irq ← poll
  match irq with
  | none => pure ()
  | some irq => service irq

/-- [P] The take operation relates the concrete IAR/filtering observation
to the abstract IRQ option and carries its architecture successor.
[J] Service consumes that exact observation and successor. -/
theorem pendingIrq_refinesA {s : S} {a : A} {σ : State Unit}
    {poll : SMonad Unit (Option Word)} {service : Word → SMonad Unit Unit}
    {Rel : S → A → State Unit → Prop}
    (take : ar.take_pending_irq a ⦃ r =>
      ∃ τ, (if r.1 = syscall.NO_IRQ then none else some r.1.bv, τ) ∈ (poll σ).1 ∧ Rel s r.2 τ ⦄)
    (handle : ∀ irq a' τ, ar.take_pending_irq a = ok (irq, a') →
      irq ≠ syscall.NO_IRQ → (some irq.bv, τ) ∈ (poll σ).1 → Rel s a' τ →
      interrupt.handle_interrupt st ar s a' irq ⦃ r => StepPostA Rel (service irq.bv) τ r ⦄) :
    (do let (irq, a') ← ar.take_pending_irq a
        syscall.check_interrupt st ar s a' irq) ⦃ r =>
      StepPostA Rel (pendingIrqA poll service) σ r ⦄ := by
  refine WP.spec_bind (withReachedA take) ?_
  rintro ⟨irq, a'⟩ ⟨obs, τ, mem, rel⟩
  change ((if irq = syscall.NO_IRQ then none else some irq.bv), τ) ∈ (poll σ).1 at mem
  change syscall.check_interrupt st ar s a' irq ⦃ _ ⦄
  unfold syscall.check_interrupt
  by_cases h : irq = syscall.NO_IRQ
  · subst irq
    have guard : ¬ ((syscall.NO_IRQ != syscall.NO_IRQ) = true) := by simp
    rw [if_neg guard, WP.spec_ok]
    simp only [↓reduceIte] at mem
    exact ⟨τ, mem_bindA.2 ⟨(none, τ), mem, rfl⟩, rel⟩
  · have guard : (irq != syscall.NO_IRQ) = true := by simpa using h
    rw [if_pos guard]
    rw [if_neg h] at mem
    refine WP.spec_mono (handle irq a' τ obs h mem rel) ?_
    rintro r ⟨υ, tail, rel'⟩
    exact ⟨υ, mem_bindA.2 ⟨(some irq.bv, τ), mem, tail⟩, rel'⟩

/-- [J] At a partial invocation successor the runnable branch uses the
existing plain budget check. An active outgoing SC uses timeout-disabled
charge. The inactive branch resets the node accumulator.
[P] The pending IRQ is taken once, after each of those paths. -/
theorem afterInvocationPreempt_refinesA {s : S} {a : A} {σ : State Unit}
    {pending : SMonad Unit Unit} {Rel Final : S → A → State Unit → Prop}
    {t : U64} (thread : sched.cur_thread st s = ok t)
    (eligible : sched.is_schedulable st s t = ok (schedulable σ.curThread σ))
    (check : schedulable σ.curThread σ = true → sched.check_budget st ar s a ⦃ r =>
      ∃ τ, (r.1, τ) ∈ (fl4CheckBudget σ).1 ∧ Rel r.2.1 r.2.2 τ ⦄)
    (readSC : schedulable σ.curThread σ = false → ∃ (sc : U64) (active : Bool),
      sched.cur_sc st s = ok sc ∧ sporadic.sc_active st s sc = ok active ∧
        getScActive σ.curSc σ = ({(active, σ)}, False))
    (consumed : sched.consumed st s = ok ⟨σ.consumedTime⟩)
    (charge : schedulable σ.curThread σ = false →
      getScActive σ.curSc σ = ({(true, σ)}, False) →
      sched.charge_budget st ar s a ⟨σ.consumedTime⟩ false ⦃ r =>
        StepPostA Rel (fl4ChargeBudget σ.consumedTime false) σ r ⦄)
    (clear : schedulable σ.curThread σ = false →
      getScActive σ.curSc σ = ({(false, σ)}, False) →
      (do let cpu ← st.cur_cpu s
          let s' ← obj.node_set st s cpu layout.node.CONSUMED 0#u64
          ok (s', a)) ⦃ r => Rel r.1 r.2 {σ with consumedTime := 0} ⦄)
    (take : ∀ r τ, syscall.mcs_preemption_point st ar s a = ok r → Rel r.1 r.2 τ →
      (do let (irq, a') ← ar.take_pending_irq r.2
          syscall.check_interrupt st ar r.1 a' irq) ⦃ out => StepPostA Final pending τ out ⦄) :
    syscall.after_invocation st ar s a (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA Final (fl4PreemptionPath pending) σ r.2 ⦄ := by
  have continueFrom (r : S × A) (τ : State Unit)
      (seen : syscall.mcs_preemption_point st ar s a = ok r) (related : Rel r.1 r.2 τ)
      (advance : ∀ υ, ((), υ) ∈ (pending τ).1 → ((), υ) ∈ (fl4PreemptionPath pending σ).1) :
      syscall.after_invocation st ar s a (.Err .Preempted) ⦃ out =>
        out.1 = false ∧ StepPostA Final (fl4PreemptionPath pending) σ out.2 ⦄ := by
    obtain ⟨s', a'⟩ := r
    unfold syscall.after_invocation
    rw [seen, bind_ok]
    change (do let (irq, ap) ← ar.take_pending_irq a'
               let (sf, af) ← syscall.check_interrupt st ar s' ap irq
               ok (false, sf, af)) ⦃ _ ⦄
    obtain ⟨out, taken, υ, tail, related'⟩ := spec_existsA (take (s', a') τ seen related)
    obtain ⟨⟨irq, a2⟩, hw, checked⟩ := bind_eq_ok taken
    change syscall.check_interrupt st ar s' a2 irq = ok out at checked
    rw [hw, bind_ok]
    change (do let (sf, af) ← syscall.check_interrupt st ar s' a2 irq
               ok (false, sf, af)) ⦃ _ ⦄
    rw [checked, bind_ok]
    obtain ⟨sf, af⟩ := out
    exact (WP.spec_ok (false, sf, af)).2 ⟨rfl, υ, advance υ tail, related'⟩
  have mcsEq : syscall.mcs_preemption_point st ar s a =
      (if schedulable σ.curThread σ then
        (do let (_, s', a') ← sched.check_budget st ar s a; ok (s', a'))
       else do
         let sc ← sched.cur_sc st s
         let active ← sporadic.sc_active st s sc
         if active then
           let c ← sched.consumed st s
           sched.charge_budget st ar s a c false
         else
           let cpu ← st.cur_cpu s
           let s' ← obj.node_set st s cpu layout.node.CONSUMED 0#u64
           ok (s', a)) := by
    unfold syscall.mcs_preemption_point
    rw [thread, bind_ok, eligible, bind_ok]
  cases e : schedulable σ.curThread σ
  · obtain ⟨sc, active, hsc, hactive, specActive⟩ := readSC e
    simp only [e, Bool.false_eq_true, ↓reduceIte] at mcsEq
    rw [hsc, bind_ok, hactive, bind_ok] at mcsEq
    cases active
    · simp only [Bool.false_eq_true, ↓reduceIte] at mcsEq
      obtain ⟨r, eq, related⟩ := spec_existsA (clear e specActive)
      refine continueFrom r {σ with consumedTime := 0} (mcsEq.trans eq) related ?_
      intro υ mem
      unfold fl4PreemptionPath
      rw [nd_gets_bindSc, nd_gets_bindSc]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      rw [nd_gets_bindSc, nd_bind_oneSc specActive]
      exact mem_bindA.2 ⟨((), {σ with consumedTime := 0}), rfl, mem⟩
    · simp only [↓reduceIte] at mcsEq
      rw [consumed, bind_ok] at mcsEq
      obtain ⟨r, eq, τ, charged, related⟩ := spec_existsA (charge e specActive)
      refine continueFrom r τ (mcsEq.trans eq) related ?_
      intro υ mem
      unfold fl4PreemptionPath
      rw [nd_gets_bindSc, nd_gets_bindSc]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      rw [nd_gets_bindSc, nd_bind_oneSc specActive]
      change ((), υ) ∈ ((NonDet.gets (fun k : State Unit => k.consumedTime) >>= fun c =>
        fl4ChargeBudget c false >>= fun _ => pending) σ).1
      rw [nd_gets_bindSc]
      exact mem_bindA.2 ⟨((), τ), charged, mem⟩
  · obtain ⟨⟨b, s', a'⟩, eq, τ, checked, related⟩ := spec_existsA (check e)
    simp only [e, ↓reduceIte, eq, bind_ok] at mcsEq
    refine continueFrom (s', a') τ mcsEq related ?_
    intro υ mem
    unfold fl4PreemptionPath
    rw [nd_gets_bindSc, nd_gets_bindSc]
    simp only [e, ↓reduceIte]
    exact mem_bindA.2 ⟨(b, τ), checked, mem⟩

/-- [P] Reuse P1's existing fast-hit agreement at the serial entry.
A decline has the exact general result. A hit preserves the general
postcondition and retains the observed true indicator for root repair. -/
theorem syscallFastResult_refinesA {s : S} {a : A} {number : I64} {Post : S × A → Prop}
    (totalStore : Fl4ProofsA64.P0.StoreTotal st) (totalArch : Fl4ProofsA64.P0.ArchTotal ar)
    (hit : FastAcc st ar s a number Post)
    (slow : syscall.handle_syscall_general st ar s a number ⦃ Post ⦄) :
    syscall.handle_syscall_fast st ar s a number ⦃ r => Post r.2 ⦄ := by
  obtain ⟨⟨b, s', a'⟩, run, _⟩ := spec_existsA
    (Fl4ProofsA64.P0.syscall.handle_syscall_fast.p0 st ar s a number totalStore totalArch)
  rw [run, WP.spec_ok]
  cases b
  · have internal : syscall.syscall st ar s a number true = ok (false, s', a') := run
    have general : syscall.handle_syscall_general st ar s a number = ok (s', a') := by
      unfold syscall.handle_syscall_general
      rw [syscall_decline st ar internal, bind_ok]
      rfl
    rwa [general, WP.spec_ok] at slow
  · exact hit slow s' a' run

/-- [J] The trapped SVC arm reads raw X8 after installing FaultIP.
Its payload does not depend on the signed ABI number in X7. -/
theorem trappedSyscallCore_refinesA {s : S} {a : A} {σ : State Unit} {t : U64}
    {sPC : S} {τPC : State Unit} {flags : U64}
    (number : I64) (fast : Bool) {Final : S → A → State Unit → Prop}
    (limit : Nat) (view : State Unit → Fl4TimerView)
    (hct : sched.cur_thread st s = ok t)
    (writePC : obj.Tcb.set_reg st t s layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (L.mem s (regWA t layout.reg.NEXT_IP)) 4#u64) = ok sPC)
    (pc : fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False))
    (readFlags : obj.Tcb.flags st t sPC = ok flags)
    (trapped : ((flags &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) != 0#u64) = true)
    (fault : syscall.unknown_syscall_fault st ar sPC a (L.mem sPC (regWA t layout.reg.X8)) fast ⦃ r =>
      r.1 = false ∧ StepPostA Final
        (fl4BudgetFault (.unknownSyscallException (L.mem sPC (regWA t layout.reg.X8)).bv) >>=
          fun _ => fl4Finish limit view) τPC r.2 ⦄) :
    syscall.syscall st ar s a number fast ⦃ r => r.1 = false ∧ StepPostA Final (do
      let ct ← NonDet.gets (fun k : State Unit => k.curThread)
      fl4SyscallFaultIP ct
      fl4BudgetFault (.unknownSyscallException (L.mem sPC (regWA t layout.reg.X8)).bv)
      fl4Finish limit view) σ r.2 ⦄ := by
  unfold syscall.syscall
  rw [hct, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok, writePC, readFlags, trapped, ↓reduceIte, tcb_reg_eqA]
  refine WP.spec_mono fault ?_
  rintro r ⟨slow, υ, mem, related⟩
  refine ⟨slow, υ, ?_, related⟩
  rw [nd_gets_bindSc, nd_bind_oneSc pc]
  exact mem

/-- [S] Beyond the signed API range, exclude only the selected special
numbers. The remaining unknown-syscall path bit-casts the original X7
word, preserving every bit before fault delivery. -/
theorem ordinaryUnknownRoute_eqA {s : S} {a : A} {t : U64} (number : I64) (fast : Bool)
    (hct : sched.cur_thread st s = ok t)
    (put : number ≠ fl4_abi.syscall.SysDebugPutChar)
    (dump : number ≠ fl4_abi.syscall.SysDebugDumpScheduler)
    (debug : syscall.debug_syscall st ar s a t number = ok (false, s, a))
    (tls : number ≠ fl4_abi.syscall.SysSetTLSBase)
    (vm : number ≠ fl4_abi.syscall.SysVMEnter) :
    syscall.handle_unknown_syscall st ar s a number fast =
      syscall.unknown_syscall_fault st ar s a (IScalar.hcast .U64 number) fast := by
  unfold syscall.handle_unknown_syscall
  simp only [hct, bind_ok, put, dump, debug, tls, vm, fl4_abi.config.PRINTING,
    fl4_abi.config.DEBUG_BUILD, fl4_abi.config.SET_TLS_BASE_SELF, ↓reduceIte, lift]
  rfl

/-- The native synchronous slow dispatch in `entry.rs`. The vector
selects using the full shifted ESR. The VM fault encoder independently
masks the EC field to distinguish data and instruction payloads. -/
def nativeSyncCoreA (st : machine.Store S) (ar : machine.Arch A)
    (s : S) (a : A) (esr far elr : U64) : Result (S × A) :=
  if esr.bv >>> 26 = 0x24 then syscall.handle_vm_fault st ar s a far esr
  else if esr.bv >>> 26 = 0x20 then syscall.handle_vm_fault st ar s a elr esr
  else syscall.handle_user_exception st ar s a esr 0#u64

/-- [S] The vector admitted a native synchronous slow entry after the
SVC and enabled-FP alternatives were handled. [P] ESR, FAR and saved
ELR are the full observed words. [J] Each concrete leaf uses the
corresponding payload at this admitted state. -/
theorem nativeSyncEntry_refinesA {s : S} {a : A} {σ : State Unit}
    (esr far elr : U64) {Final : S → A → State Unit → Prop}
    (limit : Nat) (view : State Unit → Fl4TimerView)
    (dataAbort : esr.bv >>> 26 = 0x24 →
      syscall.handle_vm_fault st ar s a far esr ⦃ r =>
        StepPostA Final (fl4BudgetFault (fl4VmFault far.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄)
    (insnAbort : esr.bv >>> 26 = 0x20 →
      syscall.handle_vm_fault st ar s a elr esr ⦃ r =>
        StepPostA Final (fl4BudgetFault (fl4VmFault elr.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄)
    (userExn : esr.bv >>> 26 ≠ 0x24 → esr.bv >>> 26 ≠ 0x20 →
      syscall.handle_user_exception st ar s a esr 0#u64 ⦃ r =>
        StepPostA Final (fl4BudgetFault (.userException esr.bv 0) >>= fun _ => fl4Finish limit view) σ r ⦄) :
    nativeSyncCoreA st ar s a esr far elr ⦃ r =>
      StepPostA Final (fl4BudgetFault (fl4NativeSyncFault esr.bv far.bv elr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  unfold nativeSyncCoreA fl4NativeSyncFault
  by_cases dataSel : esr.bv >>> 26 = 0x24
  · simp only [dataSel, ↓reduceIte]
    exact dataAbort dataSel
  · by_cases insnSel : esr.bv >>> 26 = 0x20
    · simp only [dataSel, insnSel, ↓reduceIte]
      exact insnAbort insnSel
    · simp only [dataSel, insnSel, ↓reduceIte]
      exact userExn dataSel insnSel

/-- The root-cap pair compared by the Rust native dispatch adapters.
The post-body read is guarded by the saved TCB still being current. -/
def readEntryRootsA (st : machine.Store S) (s : S) (t : U64) :
    Result (capability.Cap × capability.Cap) := do
  let vslot ← obj.Tcb.slot t layout.tcb.SLOT_VTABLE
  let vcap ← obj.Slot.cap st vslot s
  let hslot ← obj.Tcb.slot t layout.tcb.SLOT_HIGH_VSPACE
  let hcap ← obj.Slot.cap st hslot s
  ok (vcap, hcap)

/-- Same-thread root repair around the admitted SVC and synchronous
fault bodies. Normal IRQ entry has its separate return adapter. -/
noncomputable def repairEntryRootsA (st : machine.Store S) (ar : machine.Arch A)
    (old : U64) (roots : capability.Cap × capability.Cap) (s : S) (a : A) : Result (S × A) := by
  classical
  exact do
    let current ← sched.cur_thread st s
    if current = old then
      let now ← readEntryRootsA st s old
      if now = roots then ok (s, a) else vspace.set_vm_root st ar s a old
    else ok (s, a)

open Classical in
/-- [J] On return from the body, compare both observed root caps on the
same thread. [P] Reinstallation uses the selected thread's reached
root view and the ordered root writes from the architecture contract. -/
theorem repairEntryRoots_refinesA {s : S} {a : A} {σ : State Unit}
    {old current : U64} {roots newRoots : capability.Cap × capability.Cap}
    {reinstall : SMonad Unit Unit} {Final : S → A → State Unit → Prop}
    (thread : sched.cur_thread st s = ok current)
    (readRoots : current = old → readEntryRootsA st s old = ok newRoots)
    (stay : (current = old → newRoots = roots) → Final s a σ)
    (writeRoots : current = old → newRoots ≠ roots →
      vspace.set_vm_root st ar s a old ⦃ r => StepPostA Final reinstall σ r ⦄) :
    repairEntryRootsA st ar old roots s a ⦃ r =>
      StepPostA Final (if current = old ∧ newRoots ≠ roots then reinstall else pure ()) σ r ⦄ := by
  classical
  unfold repairEntryRootsA
  rw [thread, bind_ok]
  by_cases hct : current = old
  · rw [if_pos hct, readRoots hct, bind_ok]
    by_cases same : newRoots = roots
    · rw [if_pos same]
      exact (WP.spec_ok (s, a)).2 ⟨σ, by simp [same] <;> rfl, stay fun _ => same⟩
    · rw [if_neg same]
      rw [if_pos (show current = old ∧ newRoots ≠ roots from ⟨hct, same⟩)]
      exact writeRoots hct same
  · rw [if_neg hct]
    exact (WP.spec_ok (s, a)).2 ⟨σ, by simp [hct] <;> rfl, stay fun h => (hct h).elim⟩

/-- The dispatch adapter snapshots both root caps, runs the selected
body and repairs the roots before returning its fast-path indicator. -/
def withEntryRootsA {α : Type} (st : machine.Store S) (ar : machine.Arch A)
    (s : S) (a : A) (body : S → A → Result (α × S × A)) : Result (α × S × A) := do
  let old ← sched.cur_thread st s
  let roots ← readEntryRootsA st s old
  let (result, s', a') ← body s a
  let (s'', a'') ← repairEntryRootsA st ar old roots s' a'
  ok (result, s'', a'')

/-- [J] The input root read and the result's root repair are tied to the
body's actual output. [P] Return preserves the body's indicator and uses
the post-repair hardware state. -/
theorem withEntryRoots_refinesA {α : Type} {s : S} {a : A} {σ : State Unit}
    {old : U64} {roots : capability.Cap × capability.Cap}
    {body : S → A → Result (α × S × A)} {op : SMonad Unit α}
    {Rel Final : S → A → State Unit → Prop} (returnRoots : State Unit → SMonad Unit Unit)
    (thread : sched.cur_thread st s = ok old)
    (readRoots : readEntryRootsA st s old = ok roots)
    (runBody : body s a ⦃ r =>
      ∃ τ, (r.1, τ) ∈ (op σ).1 ∧ Rel r.2.1 r.2.2 τ ⦄)
    (repair : ∀ (r : α × S × A) τ, body s a = ok r → (r.1, τ) ∈ (op σ).1 →
      Rel r.2.1 r.2.2 τ → repairEntryRootsA st ar old roots r.2.1 r.2.2 ⦃ out =>
        StepPostA Final (returnRoots τ) τ out ⦄) :
    withEntryRootsA st ar s a body ⦃ r =>
      ∃ τ υ, (r.1, τ) ∈ (op σ).1 ∧
        ((), υ) ∈ (returnRoots τ τ).1 ∧ Final r.2.1 r.2.2 υ ⦄ := by
  unfold withEntryRootsA
  rw [thread, bind_ok, readRoots, bind_ok]
  refine WP.spec_bind (withReachedA runBody) ?_
  rintro ⟨result, s', a'⟩ ⟨seen, τ, mem, rel⟩
  refine WP.spec_bind (repair (result, s', a') τ seen mem rel) ?_
  rintro ⟨s'', a''⟩ ⟨υ, tail, final⟩
  exact (WP.spec_ok (result, s'', a'')).2 ⟨τ, υ, mem, tail, final⟩

/-- [P] The admitted vector supplies the GIC result and the post-IAR
architecture state. [S] A normal IRQ enters the serial core; an absent
classification leaves the post-IAR state before the hardware return. -/
theorem nativeIrqAdapter_refinesA {s : S} {a : A} {σ : State Unit}
    (irq : Option U64) {Final : S → A → State Unit → Prop}
    (limit : Nat) (view : State Unit → Fl4TimerView) (service : U64 → SMonad Unit Unit)
    (nonePost : irq = none → Final s a σ)
    (irqPost : ∀ number, irq = some number →
      syscall.handle_interrupt_entry st ar s a number ⦃ r =>
        StepPostA Final (fl4AcceptedIrqBody (service number) >>= fun _ => fl4Finish limit view) σ r ⦄) :
    (match irq with
      | none => ok (s, a)
      | some number => syscall.handle_interrupt_entry st ar s a number) ⦃ r =>
      StepPostA Final (match irq with
        | none => pure ()
        | some number => fl4AcceptedIrqBody (service number) >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  cases irq with
  | none => exact (WP.spec_ok (s, a)).2 ⟨σ, rfl, nonePost rfl⟩
  | some number => exact irqPost number rfl

end

end Fl4ProofsA64.P3.OuterEntry
