/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the live Reply to a faulted caller with the record's exports**, the fault
sibling of `do_reply_transfer_keepA`.

* **`do_reply_transfer_keepFA`**: `ipc.do_reply_transfer` for a caller blocked on the reply object that has a pending
  fault `f`: the removal, the refill test, `handle_fault_reply`'s register writes, the fault clear and `Restart` /
  `Inactive`, the SC tail. It exports `IpcSchedRelA`, the write set (`ReplyFootW`, narrow: `ReplyNwFA`), `SSzA`,
  `EpStateRel`, `ReplyStackRelA` over a stack contained in the old one, and the spec keeps from the pre-state *with the
  caller's fault cleared* (`IpcKeepA (faultClrA σ t xt) σ5`, `SInvXA`, `SIdleA`, `SchedValidA`, `QSendA`, no user byte
  written).
* `ReplyNwFA`: `ReplyNwA` and the fault word.

Premises: those of `do_reply_transfer_keepA` (the fault-free selectors `hfr` / `hfs` / `hcaps` are replaced by `hfr` the
caller's fault `f`, `hok` ([S] `FaultReplyOKA`) and `hvc` ([J] its VCPU link)); `hwords` (the caller's VCPU and fault-word-1 words are off the
removal's write set); `hL` (`LoopInvA`: no pending switch survives to the caller); `tailS` is stated at the reached
state from the cleared pre-state. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyLiveKeepA
import Fl4ProofsA64.P3.Stage3ReplyFaultClrA
import Fl4ProofsA64.P3.Stage3ReplyFaultMidA
import Fl4ProofsA64.P3.Stage3ReplyFaultKeepSpecA
import Fl4ProofsA64.P3.Stage3ReplyTmoMidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The narrow write set of the fault Reply: the removal's, the caller's registers and buffer words, and its fault
word. -/
def ReplyNwFA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState) (σ : State Unit)
    (s : S) (R : Set U64) (r t : U64) (Bf : Set (U64 × Word)) (b : U64) : Prop :=
  ReplyNwA (st := st) Z m σ s R r t Bf b ∨ b = faultA t

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem reachedRFA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

/-- The `ts` write (`Restart` / `Inactive`) of an `Inactive` thread keeps the endpoint relation. -/
theorem epRel_stateA {s s' : S} {σ σ' : State Unit} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) (E0 : EpStateRel Z.T E R Bf (L.mem s) σ)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hx : x.tcbState = .inactive)
    {ts : ThreadState} (hts : tsCode ts < 3)
    (hkh : σ'.kheap = Function.update σ.kheap (specPtr t) (some (.tcb { x with tcbState := ts })))
    (hm : σ'.machineState = σ.machineState) (hst : (L.mem s' (stA t)).val = tsCode ts)
    (w : WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    EpStateRel Z.T E R Bf (L.mem s') σ' := by
  have hT : TcbRelE R (L.mem s) t x := by
    obtain ⟨y, hy, h⟩ := E0.tcb t ht
    rw [hk] at hy
    cases hy
    exact h
  have h0 : (L.mem s (stA t)).val = 0 := by rw [hT.st, hx]; rfl
  have nq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz hmem
    obtain ⟨z', hz', hr⟩ := E0.ep e he
    rw [hz] at hz'
    cases hz'
    have key : ∀ (xs : List U64) (k : Nat), k ≠ 0 → (∀ y ∈ xs, QueuedOn (L.mem s) e k y) →
        specPtr t ∈ xs.map specPtr → False := by
      intro xs k hk0 hq hmm
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 hmm
      have := (hq y hy).1
      rw [specPtr_inj ey, h0] at this
      exact hk0 this.symm
    cases z with
    | idleEP => cases hmem
    | sendEP q =>
      obtain ⟨-, xs, -, eq, -, hq⟩ := hr
      rw [Endpoint.epQueue, eq] at hmem
      exact key xs 4 (by omega) hq hmem
    | recvEP q =>
      obtain ⟨-, xs, -, eq, -, hq⟩ := hr
      rw [Endpoint.epQueue, eq] at hmem
      exact key xs 3 (by omega) hq hmem
  have node : ∀ b, EFoot Z.T E R Bf b → b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    intro b hb e
    refine endpFootOffWrite H P hb ?_
    rw [e]
    exact Or.inr (Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
  have hA : Agree (L.mem s) (L.mem s') (fun b => EFoot Z.T E R Bf b ∧ ¬ TF t b) := by
    intro b ha hb
    refine w.2.2 b ha fun h => ?_
    rcases h with h | h
    · refine hb.2 ?_
      rw [h]
      exact (a_st (PE.tcb t ht)).2
    · exact node b hb.1 h
  have hT' : TcbRelE R (L.mem s') t { x with tcbState := ts } := by
    refine TcbRelE.with_state (PE.tcb t ht) hT ts hts hst fun b ha hb => w.2.2 b ha fun h => ?_
    rcases h with h | h
    · exact hb.2 (by rw [h])
    · exact node b (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl hb.1⟩))) h
  have U := EpStateRel.upd_tcb E0 PE ht _ hA (Or.inl nq) hT'
  refine U.frame PE (fun _ _ _ => rfl) ⟨fun p y h => ?_, fun p y h => ⟨y, ?_, rfl⟩,
    fun p y h => ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [hkh]; exact h
  · rw [hkh]; exact h
  · rw [hkh]; exact h
  · rw [hm]; rfl

set_option maxHeartbeats 2000000 in
/-- **The live Reply to a faulted caller with the record's exports** (module docstring). -/
theorem do_reply_transfer_keepFTA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64} {n : Nat}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sender r t : U64} {grant : Bool} (hr : r ∈ R) (hs : sender ∈ Z.T) (ht : t ∈ Z.T)
    (hne : sender ≠ t)
    {xt xs : Tcb} {xr : Reply} {f : Fault} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hks : σ.kheap (specPtr sender) = some (.tcb xs))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hfr : xt.tcbFault = some f)
    (hok : FaultReplyOKA (L := L) s t
      (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f)
    (hvc : xt.tcbArch.tcbVcpu ≠ none ↔ L.mem s (tVcpuA t) ≠ 0#u64)
    (hwords : ∀ s2, WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) →
      L.mem s2 (tVcpuA t) = L.mem s (tVcpuA t) ∧ L.mem s2 (tFw1A t) = L.mem s (tFw1A t))
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      y.scTcb = some (specPtr t))
    (hL : LoopInvA σ m n) (hSV : SchedValidA σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hcur : specPtr t ≠ σ.curThread)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → BoundActive (specPtr t) σ4 →
      SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true (faultClrA σ (specPtr t) xt) σ4 →
      WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler))
    {RT : S → A → State Unit → Prop}
    (tmo : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 stack4 (x : Tcb),
      ReplyTmoMidA st Z m κ E R Bf s σ (faultClrA σ (specPtr t) xt) t (ReplyNwFA (st := st) Z m σ s R r t Bf) s4 σ4
        Q4 R4 stack4 x →
      ∀ sc y k (badge : U64), L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
      σ4.kheap (scNameA m sc) = some (.schedContext y k) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true →
      faults.handle_timeout st ar s4 a t (.Timeout badge) ⦃ o =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧ RT o.1 o.2 σ' ⦄) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ5,
      ((), σ5) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧ ((∃ stack', out.2 = a ∧
      IpcSchedRelA st Z m κ out.1 σ5 ∧
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ5 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ5 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA (faultClrA σ (specPtr t) xt) σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧
      QSendA σ σ5 ∧ UFrA (fun _ => False) σ σ5 ∧
      WritesIn st s out.1 (ReplyNwFA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true (faultClrA σ (specPtr t) xt) σ4 ∧
        σ5.kheap = σ4.kheap ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .restart ∨ x.tcbState = .inactive)) ∧ RepEndA σ σ5) ∨
        RT out.1 out.2 σ5) ⦄ := by
  have hrt : xr.replyTcb = optRef (L.mem s (Endp.rTcbA r)) := by
    obtain ⟨x, hx, h⟩ := HE.reply r hr
    rw [hkr] at hx
    cases hx
    exact h
  obtain ⟨hw0, hwt⟩ := optRef_some (hrt.symm.trans hb)
  have hw : L.mem s (Endp.rTcbA r) = t := specPtr_inj hwt
  have htr : obj.Reply.tcb st r s = ok t :=
    (eq_of_spec_fd (obj.Reply.tcb.spec (st := st) s r)).trans (by rw [hw])
  have hn : t ≠ 0#u64 := hw ▸ hw0
  have hrel : TcbRelE R (L.mem s) t xt := by
    obtain ⟨x, hx, h⟩ := HE.tcb t ht
    rw [hkt] at hx
    cases hx
    exact h
  have hsr : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY := by
    have hsw' : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY := by
      apply UScalar.eq_of_val_eq
      rw [hrel.st, hst]
      unfold sched.TS_BLOCKED_ON_REPLY
      rfl
    exact (eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)).trans (by rw [hsw'])
  have hD : RqDomPrio σ := rqDomPrio_of_schedA H
  have hLsw : NoSwA σ := hsw
  refine do_reply_transfer_liveA
    (M1 := fun s1 a1 σ1 => a1 = a ∧ replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      replyUnblockProgramA st s1 t ⦃ s2 => ∃ σ2,
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ∧ WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) ⦄)
    (M2 := fun s2 a1 σ2 => a1 = a ∧ (∃ σ1, replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False)) ∧ ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ∧
      WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t))
    (M3 := fun s4 a4 σ4 ft fault => a4 = a ∧ fault = some f ∧
      (ft != fl4_abi.consts.fault.Timeout) = !isTimeoutFault f ∧
      ∃ σ1 σ2 σ3 σ3c stack' Q R' x y2 uc ts,
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        σ2.kheap (specPtr t) = some (.tcb y2) ∧
        ((), σ3) ∈ (asUser (Z := Unit) (specPtr t) (fun _ => ({((), uc)}, False)) σ2).1 ∧
        ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) (specPtr t) σ3).1 ∧
        RqDomPrio σ3c ∧ (ts = .restart ∨ ts = .inactive) ∧
        ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) ts σ3c).1 ∧
        (ts = .inactive → (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ σ4.schedulerAction ≠ .switchThread (specPtr t)) ∧
        SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧ StEqA Z.T (L.mem s4) σ4 ∧
        σ4.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = ts ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        EpStateRel Z.T E R Bf (L.mem s4) σ4 ∧ ReplyStackRelA (L.mem s4) R Z.C σ4 (scNameA m) stack' ∧
        WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ4 ∧
        WritesIn st s s4 (ReplyNwFA (st := st) Z m σ s R r t Bf))
    (R := fun s' a' σ' => (∃ stack', a' = a ∧ IpcSchedRelA st Z m κ s' σ' ∧
      WritesIn st s s' (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ' ∧
      EpStateRel Z.T E R Bf (L.mem s') σ' ∧ ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA (faultClrA σ (specPtr t) xt) σ' ∧ SInvXA σ' m n ∧ SIdleA σ' m n ∧ SchedValidA σ' ∧
      QSendA σ σ' ∧ UFrA (fun _ => False) σ σ' ∧
      WritesIn st s s' (ReplyNwFA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true (faultClrA σ (specPtr t) xt) σ4 ∧
        σ'.kheap = σ4.kheap ∧ EpStateRel Z.T E R Bf (L.mem s') σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .restart ∨ x.tcbState = .inactive)) ∧ RepEndA σ σ') ∨
        RT s' a' σ')
    hkr hb hkt hst htr hn hsr ?_ ?_ ?_ ?_
  · refine WP.spec_mono (replyRemoveThenUnblockQA (ar := ar) a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal
      unb hoff hSt hV hC hNative) ?_
    rintro out ⟨σ1, h1, ha, hU⟩
    exact ⟨σ1, h1, ha, h1, hU⟩
  · rintro s1 a1 σ1 ⟨ha, h1, hU⟩
    refine WP.spec_mono hU ?_
    rintro s2 ⟨σ2, h2, hM⟩
    exact ⟨σ2, h2, ha, ⟨σ1, h1, h2⟩, hM⟩
  · -- the fault body
    rintro s2 a1 σ2 ft ⟨ha1, ⟨σ1, h1, h2⟩, hM⟩ hft
    obtain ⟨⟨Q1, R1, stack', H2, E2, S2, -, keep, hSt2, hV2, hC2, hN2, ⟨y2, hy2, hy2s⟩, wm, szm⟩, wn⟩ := id hM
    have m1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1 := by
      rw [h1]; exact Set.mem_singleton _
    have m2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1).1 := by
      rw [h2]; exact Set.mem_singleton _
    have hrel2 : TcbRelE R (L.mem s2) t y2 := by
      obtain ⟨x, hx, h⟩ := E2.tcb t ht
      rw [hy2] at hx
      cases hx
      exact h
    obtain ⟨ys, st1, sc1, hys, eys⟩ := keep.2.2 _ xs hks
    obtain ⟨yt, st2, sc2, hyt, eyt⟩ := keep.2.2 _ xt hkt
    have e2 : yt = y2 := by
      rw [hy2] at hyt
      exact (KernelObject.tcb.inj (Option.some.inj hyt)).symm
    subst e2
    have hf2 : yt.tcbFault = some f := by rw [eyt]; exact hfr
    have hft0 : ft ≠ fl4_abi.consts.fault.NullFault := fun h0 => by
      have h00 : L.mem s2 (tFaultA t) = 0#u64 := by rw [← hft, h0]; unfold fl4_abi.consts.fault.NullFault; rfl
      have := hrel2.fault0.1 h00
      rw [hf2] at this
      cases this
    have hbne : (ft != fl4_abi.consts.fault.Timeout) = !isTimeoutFault f := by
      rw [hft]
      exact faultTBneA hrel2 hf2
    have hokS : FaultReplyOKA (L := L) s2 t
        (unat (dataToMessageInfo (ys.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f := by
      obtain ⟨-, hv2⟩ := hwords s2 wn
      have e1 : yt.tcbArch = xt.tcbArch := by rw [eyt]
      have e3 : ys.tcbArch = xs.tcbArch := by rw [eys]
      rw [e3]
      exact ⟨fun h => by rw [hv2]; exact hok.trap h⟩
    have hvcS : yt.tcbArch.tcbVcpu ≠ none ↔ L.mem s2 (tVcpuA t) ≠ 0#u64 := by
      have e1 : yt.tcbArch = xt.tcbArch := by rw [eyt]
      rw [e1, (hwords s2 wn).1]
      exact hvc
    have hz2 : SSzA σ σ2 := szm
    refine WP.spec_mono (replyFaultBody_refinesA (st := st) (ar := ar) (s := s2) (a := a1) (σ := σ2) (sender := sender)
      (t := t) (grant := grant) (ft := ft) (fault := f) hft0
      (M := fun s3 a3 σ3 => a3 = a1 ∧ ∃ uc, σ3 = updK σ2 (specPtr t)
          (.tcb { yt with tcbArch := archTcbContextSet uc yt.tcbArch }) ∧
        EpStateRel Z.T E R Bf (L.mem s3) σ3 ∧ IpcSchedRelA st Z m κ s3 σ3 ∧
        WritesIn st s2 s3 (fun b => ∃ r : Register, b = Endp.regA t (regIdxA r)) ∧
        WritesIn st s2 s3 (EWrite Z.T E R Bf))
      (R := fun s4 a4 σ4 => a4 = a1 ∧ ∃ σ3 σ3c Q R' x uc ts,
        σ3 = updK σ2 (specPtr t) (.tcb { yt with tcbArch := archTcbContextSet uc yt.tcbArch }) ∧
        ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) (specPtr t) σ3).1 ∧
        RqDomPrio σ3c ∧ (ts = .restart ∨ ts = .inactive) ∧
        ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) ts σ3c).1 ∧
        (ts = .inactive → (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ σ4.schedulerAction ≠ .switchThread (specPtr t)) ∧
        SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧ StEqA Z.T (L.mem s4) σ4 ∧
        σ4.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = ts ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        EpStateRel Z.T E R Bf (L.mem s4) σ4 ∧ ReplyStackRelA (L.mem s4) R Z.C σ4 (scNameA m) stack' ∧
        WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ4 ∧
        WritesIn st s s4 (ReplyNwFA (st := st) Z m σ s R r t Bf))
      ?_ ?_) ?_
    · refine WP.spec_mono (handle_fault_reply_regsA (ar := ar)
        (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P) PE s2 a1 σ2 E2 ⟨_, _, H2⟩ hSt2 hC2 hN2 ht hs hne
        ((H2.toSchedSRN.thT sender).2 hs) hys hy2 hf2 hokS hvcS) ?_
      rintro ⟨restart, s3, a3⟩ ⟨ha3, x', ⟨uc, hx'⟩, hpay, E3, SR3, wreg, wE⟩
      refine ⟨updK σ2 (specPtr t) (.tcb x'), x', by rw [updK_kheap, Function.update_self],
        ⟨ha3, uc, by rw [hx'], E3, SR3, wreg, wE⟩, ?_⟩
      show (restart, _) ∈ (faultPayloadA (specPtr sender) (specPtr t) f σ2).1
      rw [hpay]
      exact Set.mem_singleton _
    · rintro s3 a3 σ3 x restart ⟨ha3, uc, e3, E3, ⟨Q3, R3, H3⟩, wreg, wE⟩ hk3
      rw [show fl4_abi.consts.fault.NullFault = 0#u64 by unfold fl4_abi.consts.fault.NullFault; rfl]
      have hxx : x = { yt with tcbArch := archTcbContextSet uc yt.tcbArch } := by
        rw [e3, updK_kheap, Function.update_self] at hk3
        exact (KernelObject.tcb.inj (Option.some.inj hk3)).symm
      have hxin : x.tcbState = .inactive := by rw [hxx]; exact hy2s
      have HB := H3.clearFaultA ht hk3
      have EC := E3.clearFaultA PE ht hk3
      have hstC : StEqA Z.T (L.mem (L.wr s3 (faultA t) 0#u64)) (faultClrA σ3 (specPtr t) x) :=
        fun u hu y hy => (EC.at_tcb hu hy).st
      have hkc : (faultClrA σ3 (specPtr t) x).kheap (specPtr t) = some (.tcb { x with tcbFault := none }) :=
        faultClrA_at
      have hcls : ¬ inClassRSc x.tcbState none := by rw [hxin]; simp [inClassRSc, runnable]
      have HA3c := HB.toA_ncA hkc hcls
      have hnq3 := HA3c.notQueued hkc (by show runnable x.tcbState = false; rw [hxin]; rfl)
      have hD3 : RqDomPrio (faultClrA σ3 (specPtr t) x) := rqDomPrio_of_schedA HA3c
      have h3c : ((), faultClrA σ3 (specPtr t) x) ∈
          (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) (specPtr t) σ3).1 := by
        rw [threadSet_eqSc _ hk3]
        exact Set.mem_singleton _
      have h3m : ((), σ3) ∈ (asUser (Z := Unit) (specPtr t) (fun _ => ({((), uc)}, False)) σ2).1 := by
        rw [e3, asUser_writeA hy2 (f := fun _ => ({((), uc)}, False)) (u := uc) rfl]
        exact Set.mem_singleton _
      have wc : WritesIn st s3 (L.wr s3 (faultA t) 0#u64) (· = faultA t) := writesIn_wr (a_fault (PE.tcb t ht)).1
      refine WP.spec_mono (fault_stateRunA HB hstC ht hkc hxin hnq3 restart) ?_
      rintro s4 ⟨σ4, he, HB4, hst4, hk4, hm4, q1, q2, ws⟩
      have h4m : ((), σ4) ∈ (setThreadState (Z := Unit) (specPtr t) (if restart then .restart else .inactive)
          (faultClrA σ3 (specPtr t) x)).1 := by
        rw [he]
        exact Set.mem_singleton _
      have hts : (if restart then ThreadState.restart else .inactive) = .restart ∨
          (if restart then ThreadState.restart else .inactive) = .inactive := by cases restart <;> simp
      have hsw4 := replyFault_noSwA (m := m) (n := n) hkt hst hL hsw m1 m2 h3m h3c h4m
      have hx4 : σ4.kheap (specPtr t) = some (.tcb { ({ x with tcbFault := none } : Tcb) with
          tcbState := if restart then .restart else .inactive }) := by rw [hk4, Function.update_self]
      have hker : ∀ p, p ≠ specPtr t → σ4.kheap p = σ2.kheap p := by
        intro p hp
        rw [hk4, Function.update_of_ne hp, faultClrA_ne hp, e3, updK_kheap, Function.update_of_ne hp]
      have hz23 : SSzA σ2 σ3 := by rw [e3]; exact ssz_updK_tcb _ _ _
      have hz33 : SSzA σ3 (faultClrA σ3 (specPtr t) x) := ssz_updK_tcb _ _ _
      have hz34 : SSzA (faultClrA σ3 (specPtr t) x) σ4 :=
        (SPresInst.pres (m := setThreadState (Z := Unit) (specPtr t) (if restart then .restart else .inactive))
          _ _ h4m).2.1
      have E4 : EpStateRel Z.T E R Bf (L.mem s4) σ4 := by
        cases restart
        · exact epRel_stateA (Z := { Z with Q := Q3, R := R3 }) HB.toSchedSRN P PE EC ht hkc hxin
            (ts := .inactive) (by decide) hk4 hm4 (hst4 t ht _ hx4) ws
        · exact epRel_stateA (Z := { Z with Q := Q3, R := R3 }) HB.toSchedSRN P PE EC ht hkc hxin
            (ts := .restart) (by decide) hk4 hm4 (hst4 t ht _ hx4) ws
      have hid : (if restart then ThreadState.restart else .inactive) = .inactive →
          (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ σ4.schedulerAction ≠ .switchThread (specPtr t) :=
        fun _ => ⟨fun d p => by rw [q1]; exact hnq3.1 d p, fun e => (hsw4 _ e).2 rfl⟩
      have hnr : (∀ d p, specPtr t ∉ σ4.readyQueues d p) := fun d p => by rw [q1]; exact hnq3.1 d p
      have hnl : specPtr t ∉ σ4.releaseQueue := by rw [q2]; exact hnq3.2
      rw [show updKSc σ3 (specPtr t) (.tcb { x with tcbFault := none }) = faultClrA σ3 (specPtr t) x from rfl]
      generalize (if restart = true then ThreadState.restart else ThreadState.inactive) = ts at h4m hts hx4 hid
      refine ⟨σ4, h4m, ha3, σ3, faultClrA σ3 (specPtr t) x, Q3, R3,
        { ({ x with tcbFault := none } : Tcb) with tcbState := ts }, uc, ts, e3, h3c, hD3, hts, h4m,
        hid, HB4, hst4, hx4, rfl, hnr, hnl, E4, ?_, ?_, ?_, ?_⟩
      · have link : ∀ q ∈ R, ∀ b, Aligned b → q.val < b.val → b.val < q.val + 32 →
            L.mem s4 b = L.mem s2 b := by
          intro q hq b ha hl hh
          have off := replyLinkOffEp H2.toSchedSRN P PE hq hl hh
          have off3 := replyLinkOffEp H3.toSchedSRN P PE hq hl hh
          have offB := replyLinkOffEp HB.toSchedSRN P PE hq hl hh
          have a3 : L.mem s3 b = L.mem s2 b := wE.2.2 b ha fun h => off h.foot
          have a3c : L.mem (L.wr s3 (faultA t) 0#u64) b = L.mem s3 b :=
            wc.2.2 b ha fun h => off3 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (by
              rw [h]; exact (a_fault (PE.tcb t ht)).2)⟩)))
          rw [← a3, ← a3c]
          refine ws.2.2 b ha fun h => ?_
          rcases h with h | h
          · refine offB (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
            rw [h]; exact (a_st (PE.tcb t ht)).2
          · refine (replyWordOffSchedA (b := b) HB.toSchedSRN P hq (by omega) (by omega)).2 ?_
            rw [h]
            exact Or.inr (Or.inl (HB.toSchedSRN.node_sks HB.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])))
        refine S2.frame (fun q hq => ?_) (fun c _ y k hy => ?_) (fun q hq y' hy' => ?_)
        · have v1 := replyNextPlaceA (Z := Z) PE hq
          have v2 := replyPrevPlaceA (Z := Z) PE hq
          exact ⟨link q hq _ v1.1 (by omega) (by omega), link q hq _ v2.1 (by omega) (by omega)⟩
        · have npt : scNameA m c ≠ specPtr t := fun e => by rw [e, hy2] at hy; cases hy
          exact ⟨y, k, by rw [hker _ npt]; exact hy, rfl⟩
        · have npt : specPtr q ≠ specPtr t := fun e => by rw [e, hx4] at hy'; cases hy'
          exact ⟨y', by rw [← hker _ npt]; exact hy', rfl⟩
      · have wa3 : ∀ b, (b = stA t ∨ b = L.nodeAt (L.wr s3 (faultA t) 0#u64) (L.cpu (L.wr s3 (faultA t) 0#u64))
            layout.node.SCHED_ACTION) → ReplyFootW (st := st) { Z with Q := Q3, R := R3 } m
              (faultClrA σ3 (specPtr t) x) (L.wr s3 (faultA t) 0#u64) E R Bf b := by
          rintro b (h | h)
          · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
            have hfit := (PE.tcb t ht).fits
            have v : (stA t).val = t.val + 3328 := by
              rw [stA_eq, tw_val (PE.tcb t ht) (by simp)]; simp
            rw [h]
            exact ⟨by omega, by unfold TWOffN; omega⟩
          · refine Or.inr (Or.inl (Or.inr (Or.inl ?_)))
            rw [h]
            exact HB.toSchedSRN.node_sks HB.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])
        have wcF : ∀ b, b = faultA t →
            ReplyFootW (st := st) { Z with Q := Q3, R := R3 } m σ3 s3 E R Bf b := by
          intro b h
          refine Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
          have hv : (faultA t).val = t.val + 3376 := field_val (PE.tcb t ht) (K := 3376#u64) (by simp)
          rw [h]
          unfold TWF
          rw [hv]
          exact ⟨by omega, by unfold TWOffN; omega⟩
        have w3' : WritesIn st s2 s3 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ2 s2 E R Bf) :=
          wE.mono fun b h => Or.inl h
        have w23c := ReplyFootW.trans (Z := { Z with Q := Q1, R := R1 }) (Z' := { Z with Q := Q3, R := R3 })
          rfl rfl w3' hz23 (wc.mono wcF)
        have w24 := ReplyFootW.trans (Z := { Z with Q := Q1, R := R1 }) (Z' := { Z with Q := Q3, R := R3 })
          rfl rfl w23c (hz23.trans hz33) (ws.mono wa3)
        exact ReplyFootW.trans (Z' := { Z with Q := Q1, R := R1 }) rfl rfl wm szm w24
      · exact szm.trans (hz23.trans (hz33.trans hz34))
      · have wcomp := (((wn.trans (wreg.mono fun b ⟨r, h⟩ => (⟨r, by rw [h]⟩ : RcvRegA t b))).trans wc).trans ws)
        refine wcomp.mono fun b hb => ?_
        rcases hb with ((h | h) | h) | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
        · refine Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mwr_back (Z := Z)
            (Z' := { Z with Q := Q3, R := R3 }) rfl rfl (szm.trans (hz23.trans hz33))
            (wc.1.trans (wE.1.trans wm.1)) (Or.inr (Or.inl ?_)))))))
          rw [h]
          exact HB.toSchedSRN.node_sks HB.toSchedSRN.sch.cpuCs (by simp [layout.node.SCHED_ACTION])
    · rintro ⟨s4, a4⟩ ⟨σ4, hm, ha4, σ3, σ3c, Q, R', x, uc, ts, e3, h3c, hD3, hts, h4, hid, HB, hst4, hx4, hxs,
        hnq4, hnr4, E4, S4, w04, sz04, w04n⟩
      have h3m : ((), σ3) ∈ (asUser (Z := Unit) (specPtr t) (fun _ => ({((), uc)}, False)) σ2).1 := by
        rw [e3, asUser_writeA hy2 (f := fun _ => ({((), uc)}, False)) (u := uc) rfl]
        exact Set.mem_singleton _
      exact ⟨σ4, yt, hy2, Or.inr ⟨f, hf2, hm⟩, ha4.trans ha1, hf2, hbne, σ1, σ2, σ3, σ3c, stack', Q, R', x, yt, uc,
        ts, h1, h2, hy2, h3m, h3c, hD3, hts, h4, hid, HB, hst4, hx4, hxs, hnq4, hnr4, E4, S4, w04, sz04, w04n⟩
  · rintro s4 a4 σ4 ft fault ⟨ha4, hf0, hbne, σ1, σ2, σ3, σ3c, stack', Q, R', x, y2, uc, ts, h1, h2, hy2, h3, h3c,
      hD3, hts, h4, hid, HB, hst4, hx4, hxs, hnqs, hnrel, E4, S4, w04, sz04, w04n⟩
    subst hf0
    have m1 : ((), σ1) ∈ (replyRemove (Z := Unit) (specPtr t) (specPtr r) σ).1 := by
      rw [h1]; exact Set.mem_singleton _
    have m2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1).1 := by
      rw [h2]; exact Set.mem_singleton _
    obtain ⟨S14, F4, B4⟩ := replyFault_midA hkt hst hL.sinv hL.sidle hSV hD hA m1 m2 h3 h3c hts h4
    obtain ⟨hon, hcpu, hact, hv⟩ := tailS s4 σ4 Q R' x HB hx4 B4 S14 w04
    have hcls : runnable x.tcbState = true ∨ ¬ inClassRSc x.tcbState x.tcbFault := by
      rcases hts with h | h
      · exact Or.inl (by rw [hxs, h]; rfl)
      · exact Or.inr (by rw [hxs, h]; simp [inClassRSc, runnable])
    obtain ⟨RS4, QS4, D4, U4⟩ := replyFault_midXA hkt hst hL.sidle hL.sinv m1 m2 h3 h3c hD3 hts h4
    have tmo4 : runnable x.tcbState = true → _ := fun hrun => tmo s4 σ4 Q R' stack' x
      { sr := HB, stq := hst4, kx := hx4, run := hrun, nq := hnqs, nrel := hnrel, ep := E4, rs := S4,
        w := w04, wn := w04n, sz := sz04, clr := Or.inr ⟨xt, hkt, rfl⟩, keep := S14, fia := F4, bnd := B4, dom := D4,
        qs := QS4, rsub := RS4, ufr := ⟨xt, hkt, ⟨U4.1, U4.2.1, fun a _ => U4.2.2 a id⟩⟩,
        nsw := replyFault_noSwA hkt hst hL hLsw m1 m2 h3 h3c h4, bl := replyFault_blA m1 m2 h3 h3c h4 }
    rw [← ha4] at tmo4
    have key := replyTailExTA (st := st) (ar := ar) (a := a4) (ft := ft)
      (R := fun s' a' σ' => (¬ ReplyTmoCondA σ4 (specPtr t) (some f) ∧ a' = a4 ∧
        (∃ Q'' R'', SchedSRA st { Z with Q := Q'', R := R'' } m κ s' σ') ∧
        σ'.kheap = σ4.kheap ∧ WritesIn st s4 s' (MWrA (st := st) { Z with Q := Q, R := R' } m σ4 s4)) ∨ RT s' a' σ')
      HB hst4 ht hon (hmb a4) (some f) hx4 hcls hidle hact hv hbne hcpu hnqs hnrel
      (fun hnt H' => Or.inl ⟨hnt, rfl, ⟨_, _, H'⟩, rfl, WritesIn.refl _ _⟩)
      (fun hnt _ _ Q' H' hk w => Or.inl ⟨hnt, rfl, ⟨Q', R', H'⟩, hk, w.mono fun _ hb => Or.inr hb⟩)
      (fun hnt _ _ R'' H' hk _ w => Or.inl ⟨hnt, rfl, ⟨Q, R'', H'⟩, hk, w.mono fun b hb => Or.inr (by
        rcases hb with hb | hb
        · exact HB.toSchedSRN.qfoot_swr (fun v hv => (List.mem_cons.1 hv).elim (· ▸ ht)
            (fun e => (HB.toSchedSRN.relAct v e).1)) HB.toSchedSRN.sch.cpuCs ht hb
        · rw [hb]; exact HB.toSchedSRN.repr_swr)⟩)
      (fun sc y k badge h1 h2 h3 h4 h5 _ hrun => WP.spec_mono (tmo4 hrun sc y k badge h1 h2 h3 h4 h5)
        fun _ ⟨σ', hm, hR⟩ => ⟨σ', hm, Or.inr hR⟩)
    refine WP.spec_mono key ?_
    rintro out ⟨σ5, hm, hR⟩
    refine ⟨σ5, hm, ?_⟩
    rcases hR with ⟨hnt, ha5, ⟨Q5, R5, H5⟩, hk5, w5⟩ | hRT
    swap
    · exact Or.inr hRT
    refine Or.inl ?_
    have m5 : ((), σ5) ∈ (replyTailSpecA (specPtr t) (some f) σ4).1 := hm
    obtain ⟨K, I5, D5, V5, Qs, Rs, U5, -, mach⟩ := replyFault_specKeepA hkt hst hback hL.sinv hL.sidle hSV hD hA
      hsw hnq hcur m1 m2 h3 h3c hD3 hts h4 (fun z hz => by rw [hx4] at hz; cases hz; exact hxs) hid
      (fun x' p y k hx' hp hy ha => by
        rw [fl4RefillSufficient_eq_l4v hag]
        exact HB.inv.suff hy ha (HB.inv.tcbScNotIdle _ x' p hx' hp hidle)) m5 hnt
    have E5 : EpStateRel Z.T E R Bf (L.mem out.1) σ5 := by
      refine E4.frame PE (fun b ha hb => w5.2.2 b ha (endpFootOffWrite HB.toSchedSRN P hb)) ⟨fun p y h => ?_,
        fun p y h => ⟨y, ?_, rfl⟩, fun p y h => ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩, mach⟩
      · rw [hk5]; exact h
      · rw [hk5]; exact h
      · rw [hk5]; exact h
    have S5 : ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' := by
      refine S4.frame (fun q hq => ?_) (fun c _ y k h => ⟨y, k, by rw [hk5]; exact h, rfl⟩)
        (fun q _ y h => ⟨y, by rw [← hk5]; exact h, rfl⟩)
      have link : ∀ b, Aligned b → q.val < b.val → b.val < q.val + 32 → L.mem out.1 b = L.mem s4 b :=
        fun b ha hl hh => w5.2.2 b ha (replyWordOffSchedA (b := b) HB.toSchedSRN P hq (by omega) (by omega)).2
      have v1 := replyNextPlaceA (Z := Z) PE hq
      have v2 := replyPrevPlaceA (Z := Z) PE hq
      exact ⟨link _ v1.1 (by omega) (by omega), link _ v2.1 (by omega) (by omega)⟩
    have sub : ∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c := by
      intro c hc q hq
      obtain ⟨⟨y5, n5, hy5, l5⟩, -⟩ := S5.stackRel c hc
      obtain ⟨⟨y0, n0, hy0, l0⟩, -⟩ := HS.stackRel c hc
      obtain ⟨y, k, hy, sb⟩ := Rs _ _ _ hy5
      rw [hy0] at hy
      cases hy
      have := sb (specPtr q) (by rw [l5]; exact List.mem_map_of_mem hq)
      rw [l0] at this
      obtain ⟨q', hq', e⟩ := List.mem_map.1 this
      rwa [specPtr_inj e] at hq'
    have w05 : WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) :=
      ReplyFootW.trans (Z' := { Z with Q := Q, R := R' }) rfl rfl w04 sz04 (w5.mono fun _ h => Or.inr (Or.inl h))
    have sz45 : SSzA σ4 σ5 := SSzA.of_kheap hk5
    have w05n : WritesIn st s out.1 (ReplyNwFA (st := st) Z m σ s R r t Bf) :=
      (w04n.trans w5).mono fun b hb => hb.elim id fun h => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr
        (mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl sz04 w04.1 h)))))
    exact ⟨stack', ha5.trans ha4, ⟨Q5, R5, H5⟩, w05, sz04.trans sz45, E5, S5, sub, K, I5, D5, V5, Qs, U5, w05n, ⟨σ4,
      S14, hk5, E4.frame PE (fun b ha hb => w5.2.2 b ha (endpFootOffWrite HB.toSchedSRN P hb))
        ⟨fun _ _ h => h, fun _ y h => ⟨y, h, rfl⟩, fun _ y h => ⟨y, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      fun z hz => by
        rw [hx4] at hz
        cases hz
        rcases hts with h | h
        · exact Or.inl (hxs.trans h)
        · exact Or.inr (hxs.trans h)⟩,
      RepEndA.ofTail S14 rfl (by simp [faultClrA, Function.update_of_ne (Ne.symm hcur)]) hcur hsw
        (fun u e => (replyFault_noSwA (m := m) (n := n) hkt hst hL hLsw m1 m2 h3 h3c h4 u e).2)
        (replyFault_blA m1 m2 h3 h3c h4) hx4 B4 hnt m5 hk5⟩


set_option maxHeartbeats 1000000 in
/-- **The live Reply to a faulted caller with the record's exports** (module docstring). -/
theorem do_reply_transfer_keepFA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64} {n : Nat}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sender r t : U64} {grant : Bool} (hr : r ∈ R) (hs : sender ∈ Z.T) (ht : t ∈ Z.T)
    (hne : sender ≠ t)
    {xt xs : Tcb} {xr : Reply} {f : Fault} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hks : σ.kheap (specPtr sender) = some (.tcb xs))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (hfr : xt.tcbFault = some f) (hto : isEpCap xt.tcbTimeoutHandler = false)
    (hok : FaultReplyOKA (L := L) s t
      (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength) f)
    (hvc : xt.tcbArch.tcbVcpu ≠ none ↔ L.mem s (tVcpuA t) ≠ 0#u64)
    (hwords : ∀ s2, WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) →
      L.mem s2 (tVcpuA t) = L.mem s (tVcpuA t) ∧ L.mem s2 (tFw1A t) = L.mem s (tFw1A t))
    (hback : ∀ sc, xt.tcbSchedContext = some sc → ∀ y k, σ.kheap sc = some (.schedContext y k) →
      y.scTcb = some (specPtr t))
    (hL : LoopInvA σ m n) (hSV : SchedValidA σ) (hA : ActRepA σ)
    (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hcur : specPtr t ≠ σ.curThread)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → BoundActive (specPtr t) σ4 →
      SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true (faultClrA σ (specPtr t) xt) σ4 →
      WritesIn st s s4 (ReplyFootW (st := st) Z m σ s E R Bf) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler)) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ5 stack',
      ((), σ5) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧ out.2 = a ∧
      IpcSchedRelA st Z m κ out.1 σ5 ∧
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ5 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ5 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ5 (scNameA m) stack' ∧
      (∀ c ∈ Z.C, ∀ q ∈ stack' c, q ∈ stack c) ∧
      IpcKeepA (faultClrA σ (specPtr t) xt) σ5 ∧ SInvXA σ5 m n ∧ SIdleA σ5 m n ∧ SchedValidA σ5 ∧
      QSendA σ σ5 ∧ UFrA (fun _ => False) σ σ5 ∧
      WritesIn st s out.1 (ReplyNwFA (st := st) Z m σ s R r t Bf) ∧
      (∃ σ4, SIKA σ.idleThread (· = specPtr t) (· = specPtr t) true (faultClrA σ (specPtr t) xt) σ4 ∧
        σ5.kheap = σ4.kheap ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ4 ∧
        (∀ x, σ4.kheap (specPtr t) = some (.tcb x) → x.tcbState = .restart ∨ x.tcbState = .inactive)) ∧ RepEndA σ σ5 ⦄ := by
  refine WP.spec_mono (do_reply_transfer_keepFTA (RT := fun _ _ _ => False) H P PE HE HS hr hs ht hne hkt hkr hb hst hks
    hq cov hsc0 hlocal unb hoff hSt hV hC hNative hag hmb hidle hfr hok hvc hwords hback hL hSV hA hsw hnq hcur tailS
    ?_) ?_
  · intro s4 σ4 Q4 R4 stack4 x M sc y k badge _ _ _ _ he
    exfalso
    obtain ⟨z, hz, g⟩ := M.keep.tcbF (faultClrA_at (σ := σ) (t := specPtr t) (x := xt))
    rw [M.kx] at hz
    cases hz
    have one : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
      simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
    rw [Option.some.inj ((one x).symm.trans ((congrFun g.caps (tcbCnodeIndex 4)).trans
      (one { xt with tcbFault := none }))), hto] at he
    cases he
  · rintro out ⟨σ5, hm, ⟨stack', rest⟩ | h⟩
    · exact ⟨σ5, stack', hm, rest⟩
    · exact h.elim
end Store

end

end Fl4ProofsA64.P3.Sched
