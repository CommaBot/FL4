import Fl4ProofsA64.P3.ScScheduleA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.IpcScReplyTransferA

/-!
The serial AArch64 syscall boundary on the combined JOIN and MCS base.
[J] The caller projects typed slots and IPC continuations at the actual
receive state, and the MCS entry and finish records at their reached
states. [P] The clock, minimum, release bound, timer and root operations
use the MCS agreements. [S] The entry is in the one-domain local view.
The invocation dispatcher and its joint result remain parameters.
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
      obtain ⟨wellFormed, rfl⟩ := hr
      have hcap : (capFaultOnFailure (ofBl (toBl cp.bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl cp.bv))).run σ = ({(.ok (absCapA c), σ)}, False) :=
        recvLookupCapA he _
      clear wellFormed he
      cases c
      case Endpoint p badge send recv grant grantReply =>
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
                obtain ⟨replyWellFormed, rfl⟩ := hr'
                have hrp := recvLookupCapA he' rp.bv
                clear replyWellFormed he'
                cases rc
                case Reply p' grant' =>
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
                    rfl
                  rw [run_bind_errorA hReply]
                  rfl
      case Notification p badge send recv =>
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
        rw [run_bind_okA hcap]
        simp [absCapA, ofBl_toBlA]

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

end

end Fl4ProofsA64.P3.OuterEntry
