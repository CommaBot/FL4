/-
P3 (AArch64): abstract one-word kernel reply when completing a yield.
The IPC-frame lookup returns a value for every related TCB. The reply
fits in a message register and keeps memory for either lookup outcome.
-/
import Fl4ProofsA64.P3.ScConsumeMsgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section

private theorem yieldGetIpcCapA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) :
    getCap (Z := Unit) (p, tcbCnodeIndex 2) σ = ({(x.tcbIpcframe, σ)}, False) := by
  unfold getCap
  dsimp only
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  dsimp only
  rw [nd_pure_bindSc]
  have h : tcbCnodeMap x (tcbCnodeIndex 2) = some x.tcbIpcframe := by
    have e3 : toBl (2#3 : BitVec 3) ≠ toBl (3#3 : BitVec 3) := by decide
    have e4 : toBl (2#3 : BitVec 3) ≠ toBl (4#3 : BitVec 3) := by decide
    have e5 : toBl (2#3 : BitVec 3) ≠ toBl (5#3 : BitVec 3) := by decide
    have e6 : toBl (2#3 : BitVec 3) ≠ toBl (6#3 : BitVec 3) := by decide
    simp [tcbCnodeMap, tcbStage2Slot, tcbHighVSpaceSlot, Function.update_apply, tcbCnodeIndex, e3, e4, e5, e6]
  rw [h]
  rfl

private theorem yieldLookupIpcA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) :
    ∃ buf, lookupIpcBuffer (Z := Unit) true p σ = ({(buf, σ)}, False) := by
  unfold lookupIpcBuffer
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), nd_pure_bindSc, nd_bind_oneSc (yieldGetIpcCapA hk)]
  cases h : x.tcbIpcframe
  all_goals try exact ⟨none, rfl⟩
  next a =>
    cases a
    all_goals try exact ⟨none, rfl⟩
    next p R v d asid =>
      cases d
      · by_cases hR : vmReadWrite ⊆ R
        · exact ⟨some (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize v))), by simp [hR]⟩
        · exact ⟨none, by simp [hR]⟩
      · exact ⟨none, rfl⟩

/-- Replace the indicated register and keep the TCB's other fields. -/
def yieldRegA (x : Tcb) (r : Register) (v : Word) : Tcb :=
  { x with tcbArch := archTcbSetRegisters (Function.update (archTcbGetRegisters x.tcbArch) r v) x.tcbArch }

private theorem yieldAsUserRegA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (r : Register) (v : Word) :
    asUser (Z := Unit) p (setRegister r v) σ = ({((), updKSc σ p (.tcb (yieldRegA x r v)))}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) p) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]
    rfl
  unfold asUser
  rw [nd_bind_oneSc hg, nd_pure_bindSc]
  have hsel : NonDet.selectF (setRegister r v (archTcbContextGet x.tcbArch)) σ =
      ({(((), ⟨(archTcbContextGet x.tcbArch).userFpuState,
        Function.update (archTcbContextGet x.tcbArch).userRegs r v⟩), σ)}, False) := by
    simp [setRegister, NonDet.modify, NonDet.selectF, Set.ext_iff]
  rw [nd_bind_oneSc hsel]
  dsimp only
  rw [nd_pure_bindSc]
  have hs := setObject_eqSc hk (o' := .tcb (yieldRegA x r v)) rfl
  unfold yieldRegA archTcbSetRegisters archTcbGetRegisters at hs ⊢
  simp only [archTcbContextSet, archTcbContextGet]
  rw [nd_bind_oneSc hs]
  rfl

private theorem yieldSetMrA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (buf : Option ObjRef) (d : Data) :
    setMrs (Z := Unit) p buf [d] σ = ({(natToLen 1, updKSc σ p (.tcb (yieldRegA x .x2 d)))}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) p) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]
    rfl
  unfold setMrs
  rw [nd_bind_oneSc hg, nd_pure_bindSc, nd_pure_bindSc]
  have reg : (fun r : Register =>
      if r ∈ msg_registers.take [d].length then the [d][theIndex msg_registers r]?
      else archTcbGetRegisters x.tcbArch r) =
      Function.update (archTcbGetRegisters x.tcbArch) .x2 d := by
    funext r
    by_cases hr : r = .x2
    · subst r
      simp [msg_registers, msgRegisters, Register.x2ToX5, theIndex, the]
    · simp [msg_registers, msgRegisters, Register.x2ToX5, hr, Function.update_of_ne]
  rw [reg]
  have hs := setObject_eqSc hk (o' := .tcb (yieldRegA x .x2 d)) rfl
  unfold yieldRegA at hs
  rw [nd_bind_oneSc hs, nd_pure_bindSc]
  cases buf with
  | none => rfl
  | some pptr =>
    change ((NonDet.pure (σ := State Unit) () >>= fun _ => pure (natToLen 1))
      (updKSc σ p (.tcb (yieldRegA x .x2 d)))) = _
    exact nd_pure_bindSc () (fun _ => (pure (natToLen 1) : SMonad Unit LengthType)) _

/-- The reply to a live yielder sets three registers. The machine memory
and the TCB's IPC frame are projections of the original state. -/
theorem yield_reply_wordA {σ : State Unit} {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (d : Data) :
    let z := yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 d) msg_info_register
      (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩)
    replyFromKernel (Z := Unit) p (0, [d]) σ = ({((), updKSc σ p (.tcb z))}, False) := by
  dsimp only
  obtain ⟨buf, hbuf⟩ := yieldLookupIpcA hk
  unfold replyFromKernel
  rw [nd_pure_bindSc]
  dsimp only
  rw [nd_bind_oneSc hbuf, nd_bind_oneSc (yieldAsUserRegA hk _ _)]
  rw [nd_bind_oneSc (yieldSetMrA (updKSc_same _ _ _) _ _)]
  unfold setMessageInfo
  rw [yieldAsUserRegA (updKSc_same _ _ _)]
  congr 2
  unfold updKSc
  simp [Function.update_idem]

end

end Fl4ProofsA64.P3.Sched
