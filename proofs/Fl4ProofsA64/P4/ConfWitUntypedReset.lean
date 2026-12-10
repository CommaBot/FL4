/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 2a-wit** (`clearMemory_rr`, `resetChunks_rr`; policy `gD`, `PolicyWfNI`): `sR o` is `vS o` with a readable `curSc` and a non-zero byte at `rP`;
the two runs differ in the hidden notification `0`; one chunk zeroes the word at `rP`, rewrites the cap in `slotU` and passes the preemption point. No premises.
-/
import Fl4ProofsA64.P4.ConfInvUntypedReset
import Fl4ProofsA64.P4.ConfWitFfArm
import Fl4ProofsA64.P4.ConfWitCNodeD
import Fl4ProofsA64.P4.ConfWitTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

abbrev rP : Word := 4096

def wR (o : Notification) : State Unit :=
  { vS o with curSc := 6, machineState := { (vS o).machineState with underlyingMemory := fun a => if a = rP then 1 else 0 } }

def sR (o : Notification) : State DetExt := emb (wR o)

theorem wR_witSt {o : Notification} (h : o.ntfnSc = none) : WitSt (wR o) := (vS_witSt h).of_eq rfl rfl rfl rfl

theorem wR_n0 (o o' : Notification) : wR o' = updK (wR o) 0 (.notification o') := by
  unfold wR
  rw [vS_n0 o o']
  rfl

theorem sR_pair (o o' : Notification) : ReadsEquiv (wAag gD ExL.lo) (sR o) (sR o') ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (sR o) (sR o') := by
  refine ⟨ReadsEquiv.emb ?_, AffectsEquiv.emb ?_⟩
  · rw [wR_n0 o o, wR_n0 o o']
    exact (ReadsEquiv.refl (wAag gD ExL.lo) (wR o)).write_unobs (NonArch.notification o) (NonArch.notification o') gD_hidden
  · rw [wR_n0 o o, wR_n0 o o']
    have h2 : AffectsEquiv (wAag gD ExL.lo) ExL.lo (wR o) (wR o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun h => gD_hidden h.2

theorem sR_k0 (o : Notification) : (sR o).kheap 0 = some (.notification o) := by
  show uK o 0 = _
  simp [uK]

theorem sR_k4 (o : Notification) : (sR o).kheap 4 = some (.cnode 1 csF) := by
  show uK o 4 = _
  simp [uK]

abbrev clr (σ : State DetExt) : State DetExt := { σ with machineState := { σ.machineState with underlyingMemory := storeB rP 0 σ.machineState.underlyingMemory } }

theorem clr_mem (σ : State DetExt) : ((), clr σ) ∈ ((doMachineOp (clearMemory rP 8) : SMonad DetExt Unit) σ).1 := by
  refine doMachineOp_mem_rev ?_
  have e : uptoEnumStep rP (rP + BitVec.ofNat 64 wordSize) (rP + BitVec.ofNat 64 8 - 1) = [rP] := by decide
  unfold clearMemory
  rw [e]
  unfold NonDet.mapMx
  refine mem_bind_ndD (x := ((), (clr σ).machineState)) ?_ rfl
  unfold storeWord
  exact mem_bind_ndD (x := ((), σ.machineState)) ⟨by decide, rfl⟩ rfl

def outR (o : Notification) : State DetExt := wuSet (clr (sR o)) 1

abbrev chunkR : PMonad DetExt Unit := NonDetE.mapMEx (fun _ : Nat => do
  NonDetE.liftE (doMachineOp (clearMemory rP 8))
  NonDetE.liftE (setCap capU slotU)
  preemptionPoint) [0]

theorem chunk_mem (o : Notification) : ((Except.ok () : Except Unit Unit), outR o) ∈ (chunkR (sR o)).1 := by
  have hs : ((), clr (sR o)) ∈ ((setCap capU slotU : SMonad DetExt Unit) (clr (sR o))).1 := by
    have h := setCap_cnode_memD (σ := clr (sR o)) (p := 4) (idx := [false]) capU (sR_k4 o) csF_wf rfl
    have e1 : Function.update csF [false] (some capU) = csF := Function.update_eq_self_iff.2 (by simp [csF, capU])
    have e2 : Function.update (clr (sR o)).kheap 4 (some (.cnode 1 csF)) = (clr (sR o)).kheap := Function.update_eq_self_iff.2 (sR_k4 o).symm
    rw [e1, e2] at h
    exact h
  have hp : ((Except.ok () : Except Unit Unit), outR o) ∈ ((preemptionPoint : PMonad DetExt Unit) (clr (sR o))).1 := by
    unfold preemptionPoint
    refine mem_bindE_okD (a := ()) (s' := outR o) (mem_liftED (doExtendedOp_memD (σ'' := outR o) rfl)) ?_
    unfold Fl4SpecA64.orChoiceE
    refine mem_bindE_okD (a := outR o) (s' := outR o) (mem_liftED rfl) (mem_bindE_okD (a := (false, outR o)) (s' := outR o) (mem_liftED ⟨?_, rfl⟩) rfl)
    show (false, outR o) ∈ (workUnitsLimitReached (outR o)).1
    exact ⟨(1, outR o), rfl, rfl⟩
  unfold NonDetE.mapMEx
  exact mem_bindE_okD (a := ()) (s' := outR o) (mem_bindE_okD (a := ()) (s' := clr (sR o)) (mem_liftED (clr_mem _))
    (mem_bindE_okD (a := ()) (s' := clr (sR o)) (mem_liftED hs) hp)) rfl

/-- **The witness**: `clearMemory_rr` and `resetChunks_rr` on two different `PasRefined` states; the byte at `rP` is cleared and the outcomes stay different. -/
theorem reset_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    let aag := wAag gD ExL.lo
    PolicyWfNI aag ∧ PasRefined aag (sR o) ∧ PasRefined aag (sR o') ∧ sR o ≠ sR o' ∧
    ((), clr (sR o)) ∈ ((doMachineOp (clearMemory rP 8) : SMonad DetExt Unit) (sR o)).1 ∧ ReadsEquiv aag (clr (sR o)) (clr (sR o')) ∧ AffectsEquiv aag ExL.lo (clr (sR o)) (clr (sR o')) ∧
    ((Except.ok () : Except Unit Unit), outR o) ∈ (chunkR (sR o)).1 ∧ ((Except.ok () : Except Unit Unit), outR o') ∈ (chunkR (sR o')).1 ∧
    ReadsEquiv aag (outR o) (outR o') ∧ AffectsEquiv aag ExL.lo (outR o) (outR o') ∧ PasRefined aag (outR o) ∧ PasRefined aag (outR o') ∧
    (sR o).machineState.underlyingMemory rP = 1 ∧ (outR o).machineState.underlyingMemory rP = 0 ∧ outR o ≠ outR o' := by
  intro aag
  have ne : ∀ f : Notification → State DetExt, (∀ n, (f n).kheap 0 = some (.notification n)) → f o ≠ f o' := fun f hf h =>
    hne (KernelObject.notification.inj (Option.some.inj ((hf o).symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans (hf o')))))
  have own : ∀ p : ObjRef, p ≠ 0 → aag.canRead p := fun p hp => canRead_of_owned (if_neg hp)
  have ref : ∀ n : Notification, n.ntfnSc = none → PasRefined aag (sR n) ∧ PasRefined aag (outR n) := fun n h =>
    ⟨pasRefined_emb.2 (wit_refinedD (wR_witSt h)), pasRefined_trunc.1 (wit_refinedD ((wR_witSt h).of_eq rfl rfl rfl rfl))⟩
  obtain ⟨hI, hA⟩ := sR_pair o o'
  have kc := clearMemory_rr aag ExL.lo hI hA rP 8 (clr_mem (sR o)) (clr_mem (sR o'))
  have key := resetChunks_rr aag ExL.lo (slot := slotU) (own 4 (by decide)) (fun _ => rP) 8 (fun _ => capU) [0] hI hA (own 6 (by decide)) _ (chunk_mem o) _ (chunk_mem o')
  have z : (outR o).machineState.underlyingMemory rP = 0 := by
    show storeB rP 0 (sR o).machineState.underlyingMemory rP = 0
    unfold storeB
    simp [intUpto, List.range_succ] <;> decide
  exact ⟨gD_wfNI, (ref o ho).1, (ref o' ho').1, ne sR sR_k0, clr_mem _, kc.1, kc.2, chunk_mem o, chunk_mem o', key.2.1, key.2.2, (ref o ho).2, (ref o' ho').2,
    (show (if rP = rP then (1 : Word8) else 0) = 1 from if_pos rfl), z, ne outR sR_k0⟩

end

end Fl4ProofsA64.P4
