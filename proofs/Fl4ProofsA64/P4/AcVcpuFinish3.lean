/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`, part 3), AArch64: **`fl4VcpuExtUpdate … runCaller := none` of a VCPU of any label**
(`extUpdate_int`): one `vcpu` atom on the object, and `IntegrityHyp`'s `VcpuRunRel` second branch on the hyp view
(`vcpuOfState_runClear`: the hardware completion commutes with dropping the run link); `PasRefined` by `ObjShrink`.
`OnlyVcpus` for the frame. Needs `mayActivate` only for the second branch. No premises.
-/
import Fl4ProofsA64.P4.AcVcpuFinish2

namespace Fl4ProofsA64.P4

variable {L : Type} {aag : PASA L}

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

theorem vcpuOfState_runClear (vst : VcpuState) (cv : Option Bool) (n : Nat) (v : Vcpu) :
    ∃ v'', vcpuOfState vst cv n (some v) = some v'' ∧
      vcpuOfState vst cv n (some (vcpuRunClear v)) = some (vcpuRunClear v'') := by
  cases cv <;> exact ⟨_, rfl, rfl⟩

theorem VcpuRunRel.clear (activate : Prop) (hact : activate) (v : Vcpu) :
    VcpuRunRel activate (some v) (some (vcpuRunClear v)) := by
  by_cases hrc : v.vcpuExt.runCaller = none
  · have key : ∀ d : ExtVcpu, d.runCaller = none → d = { d with runCaller := none } := by
      intro d h; cases d; simp_all
    refine Or.inl (congrArg some ?_)
    cases v with
    | mk a b c d => simp only [vcpuRunClear]; rw [← key d hrc]
  · exact Or.inr ⟨hact, v, rfl, hrc, rfl⟩

theorem extUpdate_int {σ : State Unit} {vc : ObjRef} {v : Vcpu} (hact : aag.mayActivate) (hp : PasRefined aag σ)
    (hk : σ.kheap vc = some (.archObj (.vcpu v))) {x : Unit × State Unit}
    (h : x ∈ ((fl4VcpuExtUpdate vc fun e => { e with runCaller := none } : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ OnlyVcpus σ x.2 ∧ ∀ q, q ≠ vc → x.2.kheap q = σ.kheap q := by
  unfold fl4VcpuExtUpdate at h
  obtain ⟨⟨v0, s⟩, hg0, g⟩ := bind_mem h
  obtain ⟨hk0, es⟩ := getVcpu_mem hg0
  dsimp only at hk0 es g
  subst es
  unfold setVcpu at g
  obtain ⟨_, _, e⟩ := setObject_memC g
  subst e
  dsimp only
  rw [hk] at hk0
  have hvv : v0 = v := by simpa using hk0.symm
  rw [hvv]
  rw [show ({ v with vcpuExt := { v.vcpuExt with runCaller := none } } : Vcpu) = vcpuRunClear v from rfl]
  refine ⟨?_, hp.of_shrink hk (new := .archObj (.vcpu (vcpuRunClear v))) ⟨Or.inl rfl, Or.inr rfl⟩, ?_, fun q hq => by simp [updHeap, Function.update_of_ne hq]⟩
  · refine
    { obj := fun y => ?_, cdt := fun q => Or.inl rfl, irq := fun i => IntegrityIrq.refl _ _ _ _,
      rq := fun d p => IntegrityRq.refl _ _ _ _, relq := IntegrityRelQ.refl _ _ _ _,
      mem := fun x => .orefl rfl, dev := fun x => .orefl rfl, asids := fun y a => ?_, hyp := fun y => ?_,
      fpu := fun y => fun _ => ?_ }
    · by_cases hy : y = vc
      · subst hy
        simp only [updHeap, Function.update_self, hk]
        exact Relation.ReflTransGen.single (IntegrityAtomic.vcpu v (vcpuRunClear v))
      · simp only [updHeap, Function.update_of_ne hy]
        exact IntegrityObj.refl _ _
    · refine ⟨fun h => absurd rfl h, fun _ pool hyp' => ?_⟩
      have hxp : y ≠ vc := by
        rintro rfl
        rw [hk] at hyp'
        cases hyp'
      simp only [updHeap, Function.update_of_ne hxp]
      refine ⟨⟨pool, hyp'⟩, fun pool' h hne => ?_⟩
      rw [hyp'] at h
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
      exact absurd h hne
    · refine ⟨rfl, fun _ => ?_⟩
      by_cases hy : y = vc
      · subst hy
        have e1 : vcpuAt s y = some v := by simp [vcpuAt, hk]
        have e2 : vcpuAt (updHeap s y (.archObj (.vcpu (vcpuRunClear v)))) y = some (vcpuRunClear v) := by
          simp [vcpuAt, updHeap]
        rw [e1, e2]
        obtain ⟨v'', h1, h2⟩ := vcpuOfState_runClear s.machineState.vcpuState (curVcpuOf s.archState.armCurrentVcpu y)
          s.archState.armGicvcpuNumlistregs v
        refine ⟨rfl, ?_⟩
        show VcpuRunRel aag.mayActivate (vcpuOfState _ _ _ _) (vcpuOfState _ _ _ _)
        rw [h1, h2]
        exact VcpuRunRel.clear _ hact v''
      · have hv : vcpuAt (updHeap s vc (.archObj (.vcpu (vcpuRunClear v)))) y = vcpuAt s y := by
          simp [vcpuAt, updHeap, Function.update_of_ne hy]
        rw [hv]
        exact ⟨rfl, VcpuRunRel.refl _ _⟩
    · rw [fpuOfState_fin, fpuOfState_fin]
      by_cases hx : y = vc
      · subst hx; simp [updHeap, hk, finObjFpu]
      · simp [updHeap, Function.update_of_ne hx]
  · intro q
    by_cases hq : q = vc
    · subst hq; exact Or.inr ⟨vcpuRunClear v, by simp [updHeap]⟩
    · exact Or.inl (by simp [updHeap, Function.update_of_ne hq])

end

end Fl4ProofsA64.P4
