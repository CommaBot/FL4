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
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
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
  · refine { nv := fun q ko hnv => ?_, cdt := rfl, orig := rfl, irq := rfl, asid := rfl
             ra := RootAlignedA.write hold (fun r hr => ?_) (fun ⟨_, e⟩ => by cases e) }
    case refine_2 =>
      obtain ⟨lo', hl⟩ := hr
      by_cases e : lo' = lo
      · subst e; simp at hl
      · exact ⟨lo', by simpa [Function.update_of_ne e] using hl⟩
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
        have := hp.asids _ _ _ (StateAsidsToPolicy.lookup asid poolPtr pt hlookup ⟨y5.1, hk5', hf⟩)
        rw [hasid] at this
        exact this
      have hp1 : PasRefined aag y4.2 := f4.pas hp
      have hlookup1 : y4.2.archState.armAsidTable (asidHighBitsOf asid) = some poolPtr := by rw [f4.tbl]; exact hlookup
      obtain ⟨i2, p2, v2⟩ := poolClear_step hp1 (a := asid) hk5 hf hauth hlookup1
      have hy7' : y7 ∈ ((setAsidPool poolPtr (Function.update y5.1 (asidLowBitsOf asid) none) : SMonad Z Unit) y4.2).1 := by
        rw [← e5']; exact hy7
      obtain ⟨-, e7⟩ := setAsidPool_mem hy7'
      obtain ⟨y8, hy8, h8⟩ := bind_mem (show x ∈ ((NonDet.gets (fun s : State Z => s.curThread) >>= fun tcb => setVmRoot tcb :
        SMonad Z Unit) y7.2).1 from h7)
      have e8 : y8 = (y7.2.curThread, y7.2) := hy8
      have f8 := setVmRoot_fv y8.1 y8.2 x h8
      have e82 : y8.2 = updHeap y4.2 poolPtr (.archObj (.asidPool (Function.update y5.1 (asidLowBitsOf asid) none))) := by
        rw [e8, e7]
      rw [e82] at f8
      exact ⟨Integrity.trans f4.integrity (Integrity.trans i2 f8.integrity), f8.pas p2,
        f4.vsStep.trans (v2.trans f8.vsStep)⟩
    · unfold NonDet.when at h2
      rw [if_neg hc] at h2
      have e : x = ((), σ) := pure_mem h2
      rw [e]
      exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩

theorem VsReach.of_tblShrink {σ σ' : State Z} {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh)
    (hk : σ'.kheap = σ.kheap)
    (ht : ∀ i p, σ'.archState.armAsidTable i = some p → σ.archState.armAsidTable i = some p) : VsReach σ q sh := by
  induction hr with
  | pool hi p f h1 h2 => exact .pool hi p f (ht hi p h1) (by rw [← hk]; exact h2)
  | root pl sh r ko hr' hk' hpe ih =>
    have := VsReach.root pl sh r ko ih (by rw [← hk]; exact hk') hpe
    rw [hk]; exact this
  | child q sh ko e p hr' hk' hpe h2 h3 h4 ih => exact .child q sh ko e p ih (by rw [← hk]; exact hk') hpe h2 h3 h4

theorem Integrity.of_tblNone (σ : State Z) (i : AsidHighIndex)
    (hall : ∀ a, a ≠ 0 → asidHighBitsOf a = i → aag.asidAbs a = aag.subject) :
    Integrity aag σ { σ with archState := { σ.archState with armAsidTable := Function.update σ.archState.armAsidTable i none } } where
  obj x := IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    unfold IntegrityAsids
    refine ⟨fun hne => ?_, fun _ pool hy => ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩⟩
    · by_cases e : asidHighBitsOf a = i
      · refine ⟨fun y hy => ?_, fun a' h0 h1 => ?_⟩
        · simp [e] at hy
        · simp [hall a' h0 (h1.trans e)]
      · exact absurd (by simp [Function.update_of_ne e]) hne
    · have h' : σ.kheap x = some (.archObj (.asidPool pool')) := h
      rw [hy] at h'
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h'
      exact absurd h' hne
  hyp x := ⟨rfl, fun _ => ⟨rfl, VcpuRunRel.refl _ _⟩⟩
  fpu x := fun _ => rfl

theorem pas_tblNone {σ : State Z} (hp : PasRefined aag σ) (i : AsidHighIndex) :
    PasRefined aag { σ with archState := { σ.archState with armAsidTable := Function.update σ.archState.armAsidTable i none } } := by
  have hat : ∀ hi p, (Function.update σ.archState.armAsidTable i none) hi = some p → σ.archState.armAsidTable hi = some p := by
    intro hi p h
    by_cases e : hi = i
    · subst e; simp at h
    · simpa [Function.update_of_ne e] using h
  refine hp.of_vsShrink (fun q ko hn => Iff.rfl) rfl rfl (fun p y hy => ?_) hat (fun asid pp root f hf he => ⟨f, hf, he⟩)
  obtain ⟨sh, ko, hr, hq, hx⟩ := hy
  exact ⟨sh, ko, VsReach.of_tblShrink hr rfl hat, hq, hx⟩

theorem deleteAsidPool_step {σ : State Z} (hp : PasRefined aag σ) (base : Asid) (ptr : ObjRef)
    (hall : ∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((deleteAsidPool base ptr : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  unfold deleteAsidPool at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨-, e1⟩ := hy1
  have e1' : y1.2 = σ := congrArg Prod.snd e1
  rw [e1'] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (asidTable σ, σ) := hy2
  subst e2
  by_cases hc : asidTable σ (asidHighBitsOf base) = some ptr
  · unfold NonDet.when at h2
    rw [if_pos hc] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    obtain ⟨-, e3⟩ := getAsidPool_mem hy3
    have e3' : y3.2 = σ := e3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have f4 : FrameV σ y4.2 := by
      have := FVm.mapM ?_ _ y3.2 y4 hy4
      · rw [e3'] at this; exact this
      · intro a
        exact FVm.when _ (FVm.bind (invalidateTlbByAsid_fv _) fun _ => invalidateAsidEntry_fv _)
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have e5 : y5 = (Function.update (asidTable σ) (asidHighBitsOf base) none, y4.2) := hy5
    rw [e5] at h5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 : y6 = ((), { y4.2 with archState := { y4.2.archState with
        armAsidTable := Function.update (asidTable σ) (asidHighBitsOf base) none } }) := hy6
    obtain ⟨y7, hy7, h7⟩ := bind_mem h6
    have e7 : y7 = (y6.2.curThread, y6.2) := hy7
    have f7 := setVmRoot_fv y7.1 y7.2 x h7
    have htb : asidTable σ = y4.2.archState.armAsidTable := by rw [f4.tbl]
    have hp1 : PasRefined aag y4.2 := f4.pas hp
    have e72 : y7.2 = { y4.2 with archState := { y4.2.archState with
        armAsidTable := Function.update y4.2.archState.armAsidTable (asidHighBitsOf base) none } } := by
      rw [e7, e6, htb]
    rw [e72] at f7
    refine ⟨Integrity.trans f4.integrity (Integrity.trans (Integrity.of_tblNone y4.2 _ hall) f7.integrity),
      f7.pas (pas_tblNone hp1 _), fun q ko hv => ?_, fun A => ?_⟩
    · exact (f7.vsStep.nv q ko hv).trans ((Iff.rfl : _ ↔ _).trans (f4.vsStep.nv q ko hv))
    · refine f7.vsStep.ra (RootAlignedA.shrinkTable (σ := y4.2) rfl (fun hi pl ht => ?_) (f4.vsStep.ra A))
      simp only [Function.update_apply] at ht
      split at ht
      · cases ht
      · exact ht
  · unfold NonDet.when at h2
    rw [if_neg hc] at h2
    have e : x = ((), σ) := pure_mem h2
    rw [e]
    exact ⟨Integrity.refl _ _, hp, NvRa.refl _⟩

end

end Fl4ProofsA64.P4
