/-
P4 (DESIGN.md §9), S3a, AArch64: **the fault events and the Reply invocation**: `handleFault` with any handler rights,
`handleVmFault` followed by `handleFault`, `handleHypervisorFault`, and `fl4DoReplyTransfer` through a Reply cap (grant
or not; `invokeReply`).

The send right on the handler endpoint comes from `VfhSpecA` (`P4/AcVfhSpecA`; `vfhSpec_of_entry` derives it from the
entry record on `par/p4-int-w4`). Named hypothesis left: for the reply, no timeout fault. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcDisp
import Fl4ProofsA64.P4.AcIpcReplyGrant
import Fl4ProofsA64.P4.AcVfhSpecA
import Fl4ProofsA64.P4.AcUtMach

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' : State Z}

/-- `FaultHyp` without `bound`: a fault send donates only when the faulting thread has a scheduling context. -/
structure FaultBase {Z : Type} [StateExt Z] (thread : ObjRef) (tc : Tcb) (σ : State Z) : Prop where
  thr : σ.kheap thread = some (.tcb tc)
  notRecv : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl
  don : ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc
  waiting : ∀ ref badge rights, capsOfState σ (getTcbFaultHandlerPtr thread) = some (.endpointCap ref badge rights) →
    ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
      σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- What a fault send uses of the faulting thread and of a receiver waiting at its handler (heap facts only). -/
structure FaultHyp (thread : ObjRef) (tc : Tcb) (σ : State Z) : Prop where
  thr : σ.kheap thread = some (.tcb tc)
  notRecv : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl
  bound : tc.tcbSchedContext ≠ none
  don : ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc
  waiting : ∀ ref badge rights, capsOfState σ (getTcbFaultHandlerPtr thread) = some (.endpointCap ref badge rights) →
    ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
      σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

theorem FaultHyp.congr {thread : ObjRef} {tc : Tcb} (H : FaultHyp thread tc σ) (e : σ'.kheap = σ.kheap) :
    FaultHyp thread tc σ' where
  thr := by rw [e]; exact H.thr
  notRecv := H.notRecv
  bound := H.bound
  don sc a := by
    obtain ⟨h, s⟩ := H.don sc a
    exact ⟨by rw [e]; exact h, by rw [e]; exact s⟩
  waiting ref badge rights hc dest q hep := by
    rw [e] at hep ⊢
    exact H.waiting ref badge rights (by rw [← capsOfState_of_kheap e]; exact hc) dest q hep

/-- **`handleFault`** of the subject's thread, for any valid handler. -/
theorem handleFault_base (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hv : VfhSpecA σ) {thread : ObjRef}
    {ex : Fault} {tc : Tcb} (hown : aag.objAbs thread = aag.subject) (H : FaultBase thread tc σ)
    {x : Unit × State Z} (h : x ∈ ((handleFault thread ex : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have htc := H.thr
  unfold handleFault at h
  obtain ⟨⟨slot, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (slot, s1) = (getTcbFaultHandlerPtr thread, σ) := pure_mem h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨c, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : s2 = σ := (inferInstance : IsRO (getCap (Z := Z) (getTcbFaultHandlerPtr thread))).ro σ _ h3
  have hcs : capsOfState σ (getTcbFaultHandlerPtr thread) = some c := (getCap_mem h3).2
  rw [e3] at h4
  obtain ⟨⟨scOpt, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨t5, ht5, e5⟩ := threadGet_memT h5
  rw [htc] at ht5
  cases ht5
  have esc : scOpt = tc.tcbSchedContext := (Prod.mk.inj e5).1
  have es3 : s3 = σ := (Prod.mk.inj e5).2
  rw [es3, esc] at h6
  obtain ⟨⟨has, s4⟩, h7, h8⟩ := bind_mem h6
  have k0 : SendK aag σ thread ∅ σ := SendK.start hp htc
  have done : ∀ s : State Z, Integrity aag σ s → PasRefined aag s → ∀ y : Unit × State Z,
      y ∈ ((NonDet.unless true (handleNoFault thread) >>= fun _ => pure () : SMonad Z Unit) s).1 →
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
    intro s hi hps y hy
    obtain ⟨⟨u, s5⟩, a1, a2⟩ := bind_mem hy
    have e5 : s5 = s := by
      unfold NonDet.unless at a1
      simp at a1
      exact (Prod.mk.inj (pure_mem a1)).2
    rw [(Prod.mk.inj (pure_mem a2)).2, e5]
    exact ⟨hi, hps⟩
  unfold sendFaultIpc at h7
  cases c with
  | nullCap =>
    have e7 : (has, s4) = (false, σ) := pure_mem h7
    rw [(Prod.mk.inj e7).1, (Prod.mk.inj e7).2] at h8
    obtain ⟨⟨u, s5⟩, a1, a2⟩ := bind_mem h8
    have a1' : (u, s5) ∈ ((setThreadState thread .inactive : SMonad Z Unit) σ).1 := by
      unfold NonDet.unless at a1
      simpa [handleNoFault] using a1
    obtain ⟨t6, ht6, k6, f6⟩ := k0.setState hm (st := .inactive) rfl a1' (fun e => absurd rfl e)
    rw [htc] at ht6
    cases ht6
    have h6t := f6.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    rw [(Prod.mk.inj (pure_mem a2)).2]
    exact ⟨k6.close_own hm hown htc h6t (fun _ => rfl), k6.pas⟩
  | endpointCap ref badge rights =>
    dsimp only at h7
    obtain ⟨⟨u1, s5⟩, a1, a2⟩ := bind_mem h7
    obtain ⟨t6, ht6, ex6⟩ := threadSet_memT a1
    rw [htc] at ht6
    cases ht6
    have es5 : s5 = updHeap σ thread (.tcb { tc with tcbFault := some ex }) := (Prod.mk.inj ex6).2
    have k5 : SendK aag σ thread ∅ s5 := by
      rw [es5]
      refine k0.write hm htc trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
      exact PasRefined.of_tcbLink (p := thread) (t := tc) (t' := { tc with tcbFault := some ex }) hp htc rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)
    have h5t : s5.kheap thread = some (.tcb { tc with tcbFault := some ex }) := by rw [es5, updHeap_eq]
    have i5 : Integrity aag σ s5 := k5.close_own hm hown htc h5t (fun _ => rfl)
    have keep : ∀ q ko, q ≠ thread → σ.kheap q = some ko → s5.kheap q = some ko := fun q ko hq hk => by
      rw [es5, updHeap_ne hq]; exact hk
    have nt : ∀ q ko, (∀ t, ko ≠ KernelObject.tcb t) → σ.kheap q = some ko → s5.kheap q = some ko :=
      fun q ko hn hk => keep q ko (fun e => by
        rw [e, htc] at hk
        cases hk
        exact hn _ rfl) hk
    have hsend : Rights.allowWrite ∈ rights := by
      have hc3 := capsOfState_fault htc
      rw [hcs] at hc3
      exact validFaultHandler_send (hv thread tc htc).1 (Option.some.inj hc3).symm
    have edge : ∀ a, a ∈ capRightsToAuth rights true → (aag.subject, a, aag.objAbs ref) ∈ aag.policy := fun a ha => by
      rw [← hown]
      exact hp.objs _ _ _ (.caps (getTcbFaultHandlerPtr thread) _ ref a hcs (by simp [objRefsAc, objRefs]) ha)
    have F : DispBase thread ref { tc with tcbFault := some ex } s5 ∧
        (∀ sc, tc.tcbSchedContext = some sc → DonOk s5 thread sc) := by
      have donF : ∀ sc, tc.tcbSchedContext = some sc → DonOk s5 thread sc := fun sc a => by
        obtain ⟨_, s, n, hsc, hh, hhd⟩ := H.don sc a
        refine ⟨⟨_, h5t, a⟩, s, n, nt _ _ (fun _ e => by cases e) hsc, hh, fun r0 rs e => ?_⟩
        obtain ⟨ro, hro, h0⟩ := hhd r0 rs e
        exact ⟨ro, nt _ _ (fun _ e => by cases e) hro, h0⟩
      refine ⟨?_, donF⟩
      exact
    { thr := h5t
      waiting := fun dest q hep => by
        have hne : ref ≠ thread := by
          intro e'
          rw [e', h5t] at hep
          cases hep
        rw [es5, updHeap_ne hne] at hep
        obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := H.waiting ref badge rights hcs dest q hep
        have hnd : thread ≠ dest := by
          intro e'
          rw [← e', htc] at hd
          cases hd
          exact H.notRecv _ _ _ hst
        exact ⟨reply, td, pl, keep _ _ (Ne.symm hnd) hd, hst, hnd, hal, hnw⟩ }
    obtain ⟨⟨u2, s6⟩, a3, a4⟩ := bind_mem a2
    rw [sendIpc_eqG] at a3
    have R := sendG_dispatch' faultXfer_l4v hm k5.pas hown hsend edge F.1 (fun _ => F.2)
      (fun h => of_decide_eq_true h) a3
    have e7 : (has, s4) = (true, s6) := pure_mem a4
    rw [(Prod.mk.inj e7).1, (Prod.mk.inj e7).2] at h8
    exact done s6 (Integrity.trans i5 R.1) R.2 x h8
  | _ => exact absurd h7 (by simp [NonDet.fail])

theorem handleFault_all (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (hv : VfhSpecA σ) {thread : ObjRef}
    {ex : Fault} {tc : Tcb} (hown : aag.objAbs thread = aag.subject) (H : FaultHyp thread tc σ)
    {x : Unit × State Z} (h : x ∈ ((handleFault thread ex : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  handleFault_base hm hp hv hown ⟨H.thr, H.notRecv, H.don, H.waiting⟩ h

/-! ### The VM and hypervisor faults: machine reads, then `handleFault` -/

/-- Only `MachineKeep` machine state changed. -/
structure MachStep (σ σ' : State Z) : Prop where
  heap : σ'.kheap = σ.kheap
  frame : FrameC σ σ'

theorem MachStep.refl (σ : State Z) : MachStep σ σ := ⟨rfl, FrameC.refl _⟩

theorem MachStep.trans {σ'' : State Z} (h1 : MachStep σ σ') (h2 : MachStep σ' σ'') : MachStep σ σ'' :=
  ⟨h2.heap.trans h1.heap, h1.frame.trans h2.frame⟩

theorem MachStep.of_eq (e : σ' = σ) : MachStep σ σ' := by rw [e]; exact MachStep.refl _

theorem doMachineOp_step {α : Type} {mop : NonDet MachineState α}
    (hk : ∀ ms a ms', (a, ms') ∈ (mop ms).1 → MachineKeep ms ms') {x : α × State Z}
    (h : x ∈ ((doMachineOp mop : SMonad Z α) σ).1) : MachStep σ x.2 := by
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem h
  rw [e]
  exact ⟨rfl, ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, hk _ _ _ hm, rfl⟩⟩

theorem gets_keep {α : Type} (f : MachineState → α) :
    ∀ ms a ms', (a, ms') ∈ ((NonDet.gets f : NonDet MachineState α) ms).1 → MachineKeep ms ms' := by
  intro ms a ms' h
  have e : (a, ms') = (f ms, ms) := h
  rw [(Prod.mk.inj e).2]
  exact MachineKeep.refl _

theorem translate_keep (w : Word) :
    ∀ ms a ms', (a, ms') ∈ (addressTranslateS1 w ms).1 → MachineKeep ms ms' := by
  intro ms a ms' h
  unfold addressTranslateS1 at h
  obtain ⟨⟨u, m1⟩, h1, h2⟩ := h
  exact (machineOpLift_keep _ _ _ _ h1).trans (gets_keep _ _ _ _ h2)

/-- A step of the exception monad that lifts a machine-neutral step. -/
theorem liftE_step {ε α : Type} {m : SMonad Z α} (hm : ∀ τ (y : α × State Z), y ∈ (m τ).1 → MachStep τ y.2)
    {x : Except ε α × State Z} (h : x ∈ ((NonDetE.liftE m : NonDetE (State Z) ε α) σ).1) :
    (∃ a, x.1 = .ok a) ∧ MachStep σ x.2 := by
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  rw [e]
  exact ⟨⟨a, rfl⟩, hm _ _ ha⟩

/-- A computation that always throws, having changed no object. -/
def Throws (m : FMonad Z Unit) : Prop :=
  ∀ τ (y : Except Fault Unit × State Z), y ∈ (m τ).1 → (∃ e, y.1 = .error e) ∧ MachStep τ y.2

theorem Throws.throw (e : Fault) : Throws (NonDetE.throwError e : FMonad Z Unit) := fun τ y hy => by
  rw [throwE_mem hy]
  exact ⟨⟨_, rfl⟩, MachStep.refl _⟩

theorem Throws.lift {α : Type} {m : SMonad Z α} (hm : ∀ τ (y : α × State Z), y ∈ (m τ).1 → MachStep τ y.2)
    {f : α → FMonad Z Unit} (hf : ∀ a, Throws (f a)) : Throws (NonDetE.liftE m >>= f : FMonad Z Unit) := by
  intro τ y hy
  rcases bindE_mem hy with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have S := (liftE_step hm h1).2
    have R := hf a s1 y h2
    exact ⟨R.1, S.trans R.2⟩
  · obtain ⟨a, ha⟩ := (liftE_step hm h1).1
    cases ha

theorem Throws.ret {α : Type} {a : α} {f : α → FMonad Z Unit} (hf : Throws (f a)) :
    Throws (NonDetE.returnOk a >>= f : FMonad Z Unit) := by
  intro τ y hy
  rcases bindE_mem hy with ⟨b, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have e1 := returnOkE_mem h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    rw [e1.1, e1.2] at h2
    exact hf τ y h2
  · have := returnOkE_mem h1; simp at this

/-- `handleVmFault` always throws, having changed no object. -/
theorem handleVmFault_throws (thread : ObjRef) (ft : VMFaultType) :
    Throws (handleVmFault thread ft : FMonad Z Unit) := by
  have esr : ∀ τ (y : Word × State Z), y ∈ ((doMachineOp getESR : SMonad Z Word) τ).1 → MachStep τ y.2 :=
    fun _ _ h => doMachineOp_step (gets_keep _) h
  have tr : ∀ (v : Word) τ (y : Word × State Z), y ∈ ((doMachineOp (addressTranslateS1 v) : SMonad Z Word) τ).1 →
      MachStep τ y.2 := fun _ _ _ h => doMachineOp_step (translate_keep _) h
  have curV : ∀ τ (y : _ × State Z), y ∈ ((NonDet.gets fun s : State Z => s.archState.armCurrentVcpu) τ).1 →
      MachStep τ y.2 := fun τ y h => by
    have e : y = (τ.archState.armCurrentVcpu, τ) := h
    exact MachStep.of_eq (by rw [e])
  cases ft with
  | armDataAbort =>
    unfold handleVmFault
    refine Throws.lift (m := doMachineOp getFAR) (fun _ _ h => doMachineOp_step (gets_keep _) h) (fun addr => ?_)
    refine Throws.lift esr (fun f => ?_)
    refine Throws.lift curV (fun cv => ?_)
    dsimp only
    split
    · exact Throws.ret (Throws.lift (tr _) (fun _ => Throws.ret (Throws.throw _)))
    · exact Throws.ret (Throws.throw _)
  | armPrefetchAbort =>
    unfold handleVmFault
    refine Throws.lift (m := asUser thread getRestartPC) (fun τ y h => ?_) (fun pc => ?_)
    · have ro : IsRO (asUser thread getRestartPC : SMonad Z Word) :=
        asUser_ro thread _ (UserRO.getRegister _)
      exact MachStep.of_eq (ro.ro τ _ h)
    refine Throws.lift esr (fun f => ?_)
    refine Throws.lift curV (fun cv => ?_)
    dsimp only
    split
    · exact Throws.ret (Throws.lift (tr _) (fun _ => Throws.ret (Throws.throw _)))
    · exact Throws.ret (Throws.throw _)

end

section
variable {L : Type} {aag : PASA L} {σ : State Unit}

theorem IpcInvA.faultHyp (I : IpcInvA σ) {tc : Tcb} (htc : σ.kheap σ.curThread = some (.tcb tc)) :
    FaultHyp σ.curThread tc σ where
  thr := htc
  notRecv ep r pl hst := I.cur.ne_queued htc (by rw [hst]; rfl) rfl
  bound := I.cur.hasSc htc
  don _ a := I.donOk htc a
  waiting ref badge rights hc dest q hep := by
    have hh : HolderOkA σ (getTcbFaultHandlerPtr σ.curThread).1 := Or.inl ⟨tc, htc⟩
    obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc hep
    obtain ⟨hal, hnw⟩ := I.buf hd
    exact ⟨reply, td, pl, hd, hst, hal, hnw⟩

/-- `handleFault` of the current thread after machine reads. -/
theorem handleFault_step (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {σ1 : State Unit}
    (S : MachStep σ σ1) {ex : Fault} {x : Unit × State Unit}
    (h : x ∈ ((handleFault σ.curThread ex : SMonad Unit Unit) σ1).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, _, htc, _, _⟩ := I.cur.cur
  have p1 : PasRefined aag σ1 := PasRefined.of_frameC hp S.frame
  have hv1 : VfhSpecA σ1 := fun t y hk => hv t y (by rw [← S.heap]; exact hk)
  have R := handleFault_all hm p1 hv1 hown ((I.faultHyp htc).congr S.heap) h
  exact ⟨Integrity.trans (Integrity.of_frameC S.frame hm) R.1, R.2⟩

/-- **The current thread's fault without an SC requirement** (a passive server). -/
theorem handleFault_cur_core (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcCoreA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {tc : Tcb} (htc : σ.kheap σ.curThread = some (.tcb tc))
    (hnr : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl) {ex : Fault} {x : Unit × State Unit}
    (h : x ∈ ((handleFault σ.curThread ex : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  refine handleFault_base hm hp hv hown (tc := tc) ⟨htc, hnr, fun _ a => I.donOk htc a, fun ref badge rights hc dest q hep => ?_⟩ h
  have hh : HolderOkA σ (getTcbFaultHandlerPtr σ.curThread).1 := Or.inl ⟨tc, htc⟩
  obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc hep
  obtain ⟨hal, hnw⟩ := I.buf hd
  exact ⟨reply, td, pl, hd, hst, hal, hnw⟩

/-- **The current thread's fault** (user exception, unknown syscall, capability fault). -/
theorem handleFault_cur (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {ex : Fault}
    {x : Unit × State Unit} (h : x ∈ ((handleFault σ.curThread ex : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  handleFault_step hm hp I hv hown (MachStep.refl _) h

/-- **The VM fault event** of the current thread. -/
theorem vmFault_cur (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {ft : VMFaultType}
    {x : Unit × State Unit}
    (h : x ∈ ((NonDetE.catch (handleVmFault σ.curThread ft) (handleFault σ.curThread) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨⟨f, ef⟩, S⟩ := handleVmFault_throws _ _ _ _ h1
  have er : r = .error f := ef
  rw [er] at h2
  exact handleFault_step hm hp I hv hown S h2

/-- **The hypervisor fault event** of the current thread. -/
theorem hypFault_cur (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) (hv : VfhSpecA σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {ft : HypFaultType}
    {x : Unit × State Unit}
    (h : x ∈ ((handleHypervisorFault σ.curThread ft : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases ft with
  | armVCPUFault hsr =>
    by_cases hc : hsr = 0x2000000
    · simp only [handleHypervisorFault, hc, if_true] at h
      obtain ⟨⟨esr, s1⟩, h1, h2⟩ := bind_mem h
      exact handleFault_step hm hp I hv hown (doMachineOp_step (gets_keep _) h1) h2
    · simp only [handleHypervisorFault, hc, if_false] at h
      exact handleFault_cur hm hp I hv hown h

/-- **The Reply invocation** through a Reply cap the subject holds, with its grant right, with no timeout fault. -/
theorem fl4DoReplyTransfer_cap (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {x : Unit × State Unit}
    (h : x ∈ ((fl4DoReplyTransfer σ.curThread r (decide (Rights.allowGrant ∈ rr)) : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  by_cases hg : Rights.allowGrant ∈ rr
  · rw [decide_eq_true hg] at h
    exact fl4DoReplyTransfer_grant_inv hm hp I hcap hg hholder hown hr hrt htc hnt h
  · rw [decide_eq_false hg] at h
    exact fl4DoReplyTransfer_inv hm hp I hcap hholder hown hr hrt htc hnt h

end

end Fl4ProofsA64.P4
