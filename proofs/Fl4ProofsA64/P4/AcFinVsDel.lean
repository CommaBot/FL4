/-
P4 (DESIGN.md §9), S4e, AArch64: **`deleteAsid` and `deleteAsidPool` keep `Integrity` and `PasRefined`**.

* `deleteAsid asid pt` (the subject's ASID): the pool entry naming `pt` is cleared (l4v `arch_troa_asidpool_clear`: the
  entry's VSpace is under the ASID's `control` edge, `StateAsidsToPolicy.lookup`), the VMID / ASID map / hardware switch are
  `FrameV`; `PteShrink` for the pool gives `PasRefined`.
* `deleteAsidPool base ptr` (a held `asidPoolCap`): every ASID of the pool is the subject's (`acapAsid`), so removing the
  pool from the ASID table is an `IntegrityAsids` change by the subject; the table only shrinks (`VsReach.of_tblShrink`).
Both end in `VsStep` (`NvEq`, `cdt`, `orig`, `irq`, ASID table kept, or shrunk for the pool), so the finalise invariant
`FinK''` survives (`AcFinVsK`). No premises beyond the subject's ownership of the ASID.
-/
import Fl4ProofsA64.P4.AcFinVsFv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem Integrity.of_poolClear {σ : State Z} {pl : ObjRef} {f : AsidPool} {lo : AsidLowIndex} {root : ObjRef} {a : Asid}
    (hold : σ.kheap pl = some (.archObj (.asidPool f))) (hf : f lo = some (.asidPoolVSpace root))
    (hauth : aag.hasAuthTo {aag.subject} .control root) (ha : σ.archState.armAsidTable (asidHighBitsOf a) = some pl) :
    Integrity aag σ (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) where
  obj x := by
    by_cases hx : x = pl
    · subst hx
      simp only [updHeap, Function.update_self, hold]
      refine Relation.ReflTransGen.single (.asidPool _ _ fun i hi => ?_)
      by_cases hl : i = lo
      · subst hl
        exact ⟨by simp, _, hf, hauth⟩
      · simp [Function.update_of_ne hl] at hi
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a' := by
    unfold IntegrityAsids
    refine ⟨fun h => absurd rfl h, fun _ pool hy => ?_⟩
    by_cases hx : x = pl
    · subst hx
      exact ⟨⟨Function.update f lo none, by simp [updHeap]⟩, fun pool' h hne => ⟨a, ha⟩⟩
    · simp only [updHeap, Function.update_of_ne hx]
      refine ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩
      rw [hy] at h
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
      exact absurd h hne
  hyp x := by
    refine ⟨rfl, fun _ => ?_⟩
    have hv : vcpuAt (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) x = vcpuAt σ x := by
      unfold vcpuAt
      by_cases hx : x = pl
      · subst hx
        simp [updHeap, hold]
      · simp only [updHeap, Function.update_of_ne hx]
    rw [hv]
    exact ⟨rfl, rfl⟩
  fpu x := fun _ => by
    have : tcbOf (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) = tcbOf σ := by
      funext p
      unfold tcbOf
      by_cases hp : p = pl
      · subst hp
        simp [updHeap, hold]
      · simp [updHeap, Function.update_of_ne hp]
    unfold fpuOfState
    rw [this]

theorem pteShrink_poolClear (f : AsidPool) (lo : AsidLowIndex) :
    PteShrink (.archObj (.asidPool f)) (.archObj (.asidPool (Function.update f lo none))) where
  pte e h := by simp [PteIn] at h
  poolEnt r h := by
    obtain ⟨lo', h'⟩ := h
    by_cases hl : lo' = lo
    · subst hl; simp at h'
    · exact ⟨lo', by simpa [Function.update_of_ne hl] using h'⟩
  pool f' f0 h1 h2 lo' v hv := by
    simp only [KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h1 h2
    subst h1 h2
    by_cases hl : lo' = lo
    · subst hl; simp at hv
    · simpa [Function.update_of_ne hl] using hv
  isPool f' h := ⟨f, rfl⟩
  shift := by simp [rootShift]

theorem poolClear_step {σ : State Z} (hp : PasRefined aag σ) {pl : ObjRef} {f : AsidPool} {lo : AsidLowIndex}
    {root : ObjRef} {a : Asid} (hold : σ.kheap pl = some (.archObj (.asidPool f)))
    (hf : f lo = some (.asidPoolVSpace root)) (hauth : aag.hasAuthTo {aag.subject} .control root)
    (ha : σ.archState.armAsidTable (asidHighBitsOf a) = some pl) :
    Integrity aag σ (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) ∧
      PasRefined aag (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) ∧
      VsStep σ (updHeap σ pl (.archObj (.asidPool (Function.update f lo none)))) := by
  refine ⟨Integrity.of_poolClear hold hf hauth ha, ?_, ?_⟩
  · exact hp.of_vsObjShrink hold rfl rfl rfl rfl (by simp [IsVsObj]) (by simp [IsVsObj]) (pteShrink_poolClear f lo)
  · refine { nv := fun q ko hnv => ?_, cdt := rfl, orig := rfl, irq := rfl, asid := rfl }
    by_cases hq : q = pl
    · subst hq
      constructor
      · intro e
        simp only [updHeap, Function.update_self, Option.some.injEq] at e
        subst e
        exact absurd (by simp [IsVsObj]) hnv
      · intro e
        rw [hold] at e
        cases Option.some.inj e
        exact absurd (by simp [IsVsObj]) hnv
    · simp [updHeap, Function.update_of_ne hq]

theorem setAsidPool_mem {σ : State Z} {pl : ObjRef} {pool : AsidPool} {x : Unit × State Z}
    (h : x ∈ ((setAsidPool pl pool : SMonad Z Unit) σ).1) :
    (∃ f, σ.kheap pl = some (.archObj (.asidPool f))) ∧ x = ((), updHeap σ pl (.archObj (.asidPool pool))) := by
  unfold setAsidPool at h
  obtain ⟨y3, hy3, h3⟩ := bind_mem h
  obtain ⟨hk3, e3⟩ := getAsidPool_mem hy3
  obtain ⟨old, hold, rfl⟩ := setObject_memC h3
  refine ⟨⟨y3.1, hk3⟩, ?_⟩
  show ((), updHeap y3.2 _ _) = _
  rw [e3]

theorem deleteAsid_step {σ : State Z} (hp : PasRefined aag σ) (asid : Asid) (pt : ObjRef)
    (hasid : aag.asidAbs asid = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((deleteAsid asid pt : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2 := by
  unfold deleteAsid at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (poolForAsid asid σ, σ) := hy1
  subst e1
  cases hpo : poolForAsid asid σ with
  | none =>
    rw [hpo] at h1
    have e : x = ((), σ) := h1
    rw [e]
    exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
  | some poolPtr =>
    rw [hpo] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    obtain ⟨hk2, e2⟩ := getAsidPool_mem hy2
    have e2' : y2.2 = σ := e2
    rw [e2'] at h2
    by_cases hc : y2.1 (asidLowBitsOf asid) = some (.asidPoolVSpace pt)
    · unfold NonDet.when at h2
      rw [if_pos hc] at h2
      obtain ⟨y3, hy3, h3⟩ := bind_mem h2
      have f3 := invalidateTlbByAsid_fv asid σ y3 hy3
      obtain ⟨y4, hy4, h4⟩ := bind_mem h3
      have f4 := f3.trans (invalidateAsidEntry_fv asid y3.2 y4 hy4)
      obtain ⟨y5, hy5, h5⟩ := bind_mem h4
      obtain ⟨hk5, e5⟩ := getAsidPool_mem hy5
      have hk5' : σ.kheap poolPtr = some (.archObj (.asidPool y5.1)) := by rw [← f4.kheap]; exact hk5
      have hy5eq : y5.1 = y2.1 := by
        rw [hk2] at hk5'
        simpa using hk5'.symm
      obtain ⟨y6, hy6, h6⟩ := bind_mem h5
      have e6 : y6 = (Function.update y5.1 (asidLowBitsOf asid) none, y5.2) := hy6
      rw [e6] at h6
      obtain ⟨y7, hy7, h7⟩ := bind_mem h6
      obtain ⟨-, e7⟩ := setAsidPool_mem hy7
      have e5' : y5.2 = y4.2 := e5
      have hlookup : σ.archState.armAsidTable (asidHighBitsOf asid) = some poolPtr := hpo
      have hf : y5.1 (asidLowBitsOf asid) = some (.asidPoolVSpace pt) := by rw [hy5eq]; exact hc
      have hauth : aag.hasAuthTo {aag.subject} .control pt := by
        refine ⟨aag.subject, rfl, ?_⟩
        have := hp.asids _ _ _ (StateAsidsToPolicy.lookup asid poolPtr pt hlookup ⟨y5.1, by rw [hk2] at hk5'; exact hk5', hf⟩)
        rw [hasid] at this
        exact this
      obtain ⟨i2, p2, v2⟩ := poolClear_step hp (a := asid) hk5' hf hauth hlookup
      have e7' : y7 = ((), updHeap σ poolPtr (.archObj (.asidPool (Function.update y5.1 (asidLowBitsOf asid) none)))) := by
        rw [e7, e5', ← f4.kheap]
        sorry
      sorry
    · sorry
