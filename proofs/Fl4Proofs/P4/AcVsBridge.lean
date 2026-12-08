/-
P4 (DESIGN.md §9), S2f, x86 gate: **the VSpace `[J-x86-bridge?]` facts from the x86 P3 relations** (`Vs.VsRel`, `Vs.PtRel`, `Vs.PoolsIn`, `Vs.PtPlaced`; all in `JAtZ.xtop`).

* `vsReach_inSets`: a table reached from the ASID table is an object of one of the ghost sets `P`, `L4`, `L3`, `L2`, `L1` (the pool by `VsRel`, its native entry by
  `PoolsIn`, a child by `PtRel`: the entry names the next set's table, `eT w ∈ L(k+1)`).
* `vsTable_in_sets`: the table a set object's entry points to is in the next set.
* `VsAligned.ofVs`: so it is 4 KiB aligned (`PtPlaced`). `VsAligned` asks it of the reached tables only: P3's `PtRel` relates the sets' tables, and
  a spec table outside the sets (a fresh or detached one) is not related.
-/
import Fl4Proofs.P4.AcVsAsid
import Fl4Proofs.P4.AcVsWalk
import Fl4Proofs.P4.AcVsDecTab
import Fl4Proofs.P3.VsNamed
import Fl4Proofs.P3.VsCapWBase
import Fl4Proofs.P3.MdbInsert
import Fl4Proofs.P3.CapRel

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Fl4AcBase Fl4Spec Fl4Proofs.P3.Vs
open Classical

noncomputable section

section
variable {P L4 L3 L2 L1 : Set U64} {m : U64 → U64} {ksb : U64} {σ : State Unit}

theorem nat_mask_low (x M n : Nat) (hM : M &&& (2 ^ n - 1) = 0) (h : x &&& M = x) : x % 2 ^ n = 0 := by
  have e1 : x % 2 ^ n = x &&& (2 ^ n - 1) := by
    have := Nat.and_two_pow_sub_one_eq_mod x n
    exact this.symm
  calc x % 2 ^ n = (x &&& M) &&& (2 ^ n - 1) := by rw [h]; exact e1
    _ = x &&& (M &&& (2 ^ n - 1)) := Nat.and_assoc _ _ _
    _ = 0 := by rw [hM]; simp

/-- **`PaM` with a mask whose low `n` bits are zero** (`K = 2 ^ n`, `K` a literal for `omega`): the physical address `p - PPTR_BASE` is a multiple of `K`. -/
theorem PaM_shift {p m : U64} (n K : Nat) (hK : K = 2 ^ n) (hz : m.bv.toNat &&& (K - 1) = 0) (h : PaM p m) :
    (2 ^ 64 - 18446743523953737728 + p.bv.toNat) % 2 ^ 64 % K = 0 := by
  subst hK
  unfold PaM at h
  have h1 := congrArg (fun x : U64 => x.bv) h
  simp only [UScalar.bv_and, paddr_bv] at h1
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_and] at h2
  unfold Fl4Spec.addrFromPPtr at h2
  rw [BitVec.toNat_sub] at h2
  have hbn : Fl4Spec.pptrBase.toNat = 18446743523953737728 := by decide
  rw [hbn] at h2
  exact nat_mask_low _ _ n hz h2

/-- **A cap placed with `PaM`** (`VCapW`'s page-aligned physical address) is 4 KiB aligned. -/
theorem PaM_aligned {p : U64} (h : PaM p 4503599627366400#u64) : p.val % 4096 = 0 := by
  have h3 := PaM_shift 12 4096 (by norm_num) (by decide) h
  have hp : p.bv.toNat < 2 ^ 64 := p.bv.isLt
  have hp' : p.bv.toNat = p.val := rfl
  have hnb : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
  omega

/-- A large-page mask (`frameMaskOf .Large`) gives a 2 MiB aligned, non-wrapping frame. -/
theorem PaM_large {p : U64} (h : PaM p 4503599625273344#u64) : p.val + 2 ^ 21 ≤ 2 ^ 64 := by
  have h3 := PaM_shift 21 2097152 (by norm_num) (by decide) h
  have hp : p.bv.toNat < 2 ^ 64 := p.bv.isLt
  have hp' : p.bv.toNat = p.val := rfl
  omega

theorem idx_conv (i : BitVec 9) : ∃ i' : U64, i'.val = i.toNat ∧ Fl4Spec.ucast 9 i'.bv = i := by
  refine ⟨⟨BitVec.setWidth 64 i⟩, ?_, ?_⟩
  · show (BitVec.setWidth 64 i).toNat = i.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (by decide))]
  · unfold Fl4Spec.ucast
    simp

theorem vsTable_in_sets (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) {q p : ObjRef} {ko : KernelObject} {u : U64}
    (hu : u.bv = q) (hmem : u ∈ P ∨ u ∈ L4 ∨ u ∈ L3 ∨ u ∈ L2 ∨ u ∈ L1) (hk : σ.kheap q = some ko) (hvt : VsTable ko p) :
    ∃ u' : U64, u'.bv = p ∧ (u' ∈ L3 ∨ u' ∈ L2 ∨ u' ∈ L1) := by
  have hk' : σ.kheap u.bv = some ko := by rw [hu]; exact hk
  rcases hmem with hP | h4 | h3 | h2 | h1
  · obtain ⟨f, hkf, -⟩ := hR.pool u hP
    rw [hkf] at hk'; cases Option.some.inj hk'; simp [VsTable] at hvt
  · obtain ⟨f, hkf, hrel⟩ := hPt.l4 u h4
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hi, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by unfold UserPml4 at hi; omega)
    rw [hc, hfi] at h
    simp only [PML4ERel] at h
    obtain ⟨-, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inl hT⟩
  · obtain ⟨f, hkf, hrel⟩ := hPt.l3 u h3
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by omega)
    rw [hc, hfi] at h
    simp only [PDPTERel] at h
    obtain ⟨-, -, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inr (Or.inl hT)⟩
  · obtain ⟨f, hkf, hrel⟩ := hPt.l2 u h2
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by omega)
    rw [hc, hfi] at h
    simp only [PDERel] at h
    obtain ⟨-, -, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inr (Or.inr hT)⟩
  · obtain ⟨f, hkf, -⟩ := hPt.l1 u h1
    rw [hkf] at hk'; cases Option.some.inj hk'; simp [VsTable] at hvt

theorem vsReach_inSets (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) (hPI : PoolsIn P L4 m) {q : ObjRef} (h : VsReach σ q) :
    ∃ u : U64, u.bv = q ∧ (u ∈ P ∨ u ∈ L4 ∨ u ∈ L3 ∨ u ∈ L2 ∨ u ∈ L1) := by
  induction h with
  | pool hi p f htab hk =>
    obtain ⟨u, hu, hP⟩ := asidTable_in_P hR htab
    exact ⟨u, hu, Or.inl hP⟩
  | root pl r ko hr' hk hpe ih =>
    obtain ⟨u, hu, hmem⟩ := ih
    have hk' : σ.kheap u.bv = some ko := by rw [hu]; exact hk
    have hP : u ∈ P := by
      rcases hmem with h | h | h | h | h
      · exact h
      · obtain ⟨f, hkf, -⟩ := hPt.l4 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l3 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l2 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l1 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
    obtain ⟨f, hkf, hf⟩ := hR.pool u hP
    rw [hkf] at hk'
    cases Option.some.inj hk'
    obtain ⟨lo, hlo⟩ := hpe
    obtain ⟨w, hw, hwL⟩ := poolEnt_in_L4 hPI hP hf hlo
    exact ⟨w, hw, Or.inr (Or.inl hwL)⟩
  | child q p ko hr' hk hvt ih =>
    obtain ⟨u, hu, hmem⟩ := ih
    obtain ⟨u', hu', hm'⟩ := vsTable_in_sets hR hPt hu hmem hk hvt
    exact ⟨u', hu', by rcases hm' with h | h | h <;> simp [h]⟩

/-- **`VsAligned` from the VSpace relation** (module docstring). -/
theorem VsAligned.ofVs (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) (hPI : PoolsIn P L4 m)
    (hPl : PtPlaced L4 L3 L2 L1) : VsAligned σ := by
  intro q ko p hr hk hvt
  obtain ⟨u, hu, hmem⟩ := vsReach_inSets hR hPt hPI hr
  obtain ⟨u', hu', hm'⟩ := vsTable_in_sets hR hPt hu hmem hk hvt
  have h := hPl u' (by rcases hm' with h | h | h <;> simp [h])
  rw [← hu']
  exact h

/-- A holder-slot cap of the spec is the abstraction of a typed-heap slot's cap, which is placed in the ghost sets (`VsSlotsW`). -/
theorem vcap_of_holder {th : Fl4Proofs.P3.TypedHeap}
    (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {cap : Cap} (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some cap) :
    ∃ c : capability.Cap, Fl4Proofs.P3.absCap c = cap ∧ Fl4Proofs.P3.IsSlot th (Fl4Proofs.P3.cslotAddr sl) ∧
      Fl4Proofs.P3.capV m (Fl4Proofs.P3.cslotAddr sl) = c ∧ VCapW P L4 L3 L2 L1 c := by
  obtain ⟨hab, c, hcat, hcr⟩ := hrel sl cap hh hc
  have hsl := Fl4Proofs.P3.AbsSlot.isSlot hab
  have hcv : Fl4Proofs.P3.capV m (Fl4Proofs.P3.cslotAddr sl) = c := by
    have := Fl4Proofs.P3.capAt_capV m (Fl4Proofs.P3.cslotAddr sl)
    rw [hcat] at this
    have h2 : (ok (Fl4Proofs.P3.capV m (Fl4Proofs.P3.cslotAddr sl)) : Result capability.Cap) = ok c := this.symm
    simpa using h2
  refine ⟨c, hcr.2, hsl, hcv, ?_⟩
  have := hS _ hsl
  rwa [hcv] at this

/-- A mapped frame, table or PML4 address is a user address: `UserV` bounds the entry's PML4 index to the lower half. -/
theorem userPml4_of_userV {v : U64} (h : UserV v) : UserPml4 (ucast 9 (getPml4Index v.bv)) :=
  userPml4_of_le (by
    simp only [userVtop, pptrUserTop, BitVec.lt_def, not_lt]
    have : v.val ≤ 140737488355327 := h
    exact this)

theorem vsCaps_pt {th : Fl4Proofs.P3.TypedHeap} (hPt : PtRel L4 L3 L2 L1 m σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hN : VsNamed th m ksb)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)} (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pageTableCap p md))) :
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (md = none → ∃ f, σ.kheap p = some (.archObj (.pageTable f)) ∧ ∀ i, f i = .invalidPTE) ∧
      ∀ a v, md = some (a, v) → UserPml4 (ucast 9 (getPml4Index v)) := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' mp a' v'
  obtain ⟨hp', hmd⟩ := hab
  subst hp'
  obtain ⟨hL, hpa, -, huv⟩ := hvc
  have hal : p'.val % 4096 = 0 := PaM_aligned hpa
  have hlt : p'.val < 2 ^ 64 := p'.bv.isLt
  refine ⟨hal, by show p'.val + 4096 ≤ 2 ^ 64; omega, fun hm => ?_, fun a v hm => ?_⟩
  · have hmp : mp = false := by
      cases mp
      · rfl
      · simp at hmd; rw [← hmd] at hm; simp at hm
    obtain ⟨f, hkf, hrl⟩ := hPt.l1 p' (hL hmp)
    refine ⟨f, hkf, fun i => ?_⟩
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have hem := hN.empty _ hsl (by rw [hcv]; exact hmp) 1 p' (by rw [hcv]; rfl) i' (by simp; omega)
    have hr := hrl i' (by omega)
    rw [hc] at hr
    cases hfi : f i
    · rfl
    all_goals (rw [hfi] at hr; exact absurd hr.1 hem)
  · have hmp : mp = true := by
      cases mp
      · simp at hmd; rw [← hmd] at hm; simp at hm
      · rfl
    subst hmp
    simp at hmd
    rw [← hmd] at hm
    simp at hm
    obtain ⟨-, rfl⟩ := hm
    exact userPml4_of_userV (huv rfl)

theorem vsCaps_pd {th : Fl4Proofs.P3.TypedHeap} (hPt : PtRel L4 L3 L2 L1 m σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hN : VsNamed th m ksb)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)} (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pageDirectoryCap p md))) :
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (md = none → ∃ f, σ.kheap p = some (.archObj (.pageDirectory f)) ∧ ∀ i, f i = .invalidPDE) ∧
      ∀ a v, md = some (a, v) → UserPml4 (ucast 9 (getPml4Index v)) := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' mp a' v'
  obtain ⟨hp', hmd⟩ := hab
  subst hp'
  obtain ⟨hL, hpa, -, huv⟩ := hvc
  have hal : p'.val % 4096 = 0 := PaM_aligned hpa
  have hlt : p'.val < 2 ^ 64 := p'.bv.isLt
  refine ⟨hal, by show p'.val + 4096 ≤ 2 ^ 64; omega, fun hm => ?_, fun a v hm => ?_⟩
  · have hmp : mp = false := by
      cases mp
      · rfl
      · simp at hmd; rw [← hmd] at hm; simp at hm
    obtain ⟨f, hkf, hrl⟩ := hPt.l2 p' (hL hmp)
    refine ⟨f, hkf, fun i => ?_⟩
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have hem := hN.empty _ hsl (by rw [hcv]; exact hmp) 2 p' (by rw [hcv]; rfl) i' (by simp; omega)
    have hr := hrl i' (by omega)
    rw [hc] at hr
    cases hfi : f i
    · rfl
    all_goals (rw [hfi] at hr; exact absurd hr.1 hem)
  · have hmp : mp = true := by
      cases mp
      · simp at hmd; rw [← hmd] at hm; simp at hm
      · rfl
    subst hmp
    simp at hmd
    rw [← hmd] at hm
    simp at hm
    obtain ⟨-, rfl⟩ := hm
    exact userPml4_of_userV (huv rfl)

theorem vsCaps_pdpt {th : Fl4Proofs.P3.TypedHeap} (hPt : PtRel L4 L3 L2 L1 m σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hN : VsNamed th m ksb)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)} (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pdPointerTableCap p md))) :
    p.toNat % 4096 = 0 ∧ p.toNat + 4096 ≤ 2 ^ 64 ∧ (md = none → ∃ f, σ.kheap p = some (.archObj (.pdPointerTable f)) ∧ ∀ i, f i = .invalidPDPTE) ∧
      ∀ a v, md = some (a, v) → UserPml4 (ucast 9 (getPml4Index v)) := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' mp a' v'
  obtain ⟨hp', hmd⟩ := hab
  subst hp'
  obtain ⟨hL, hpa, -, huv⟩ := hvc
  have hal : p'.val % 4096 = 0 := PaM_aligned hpa
  have hlt : p'.val < 2 ^ 64 := p'.bv.isLt
  refine ⟨hal, by show p'.val + 4096 ≤ 2 ^ 64; omega, fun hm => ?_, fun a v hm => ?_⟩
  · have hmp : mp = false := by
      cases mp
      · rfl
      · simp at hmd; rw [← hmd] at hm; simp at hm
    obtain ⟨f, hkf, hrl⟩ := hPt.l3 p' (hL hmp)
    refine ⟨f, hkf, fun i => ?_⟩
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have hem := hN.empty _ hsl (by rw [hcv]; exact hmp) 3 p' (by rw [hcv]; rfl) i' (by simp; omega)
    have hr := hrl i' (by omega)
    rw [hc] at hr
    cases hfi : f i
    · rfl
    all_goals (rw [hfi] at hr; exact absurd hr.1 hem)
  · have hmp : mp = true := by
      cases mp
      · simp at hmd; rw [← hmd] at hm; simp at hm
      · rfl
    subst hmp
    simp at hmd
    rw [← hmd] at hm
    simp at hm
    obtain ⟨-, rfl⟩ := hm
    exact userPml4_of_userV (huv rfl)

theorem vsCaps_pml4 {th : Fl4Proofs.P3.TypedHeap} (hPt : PtRel L4 L3 L2 L1 m σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hN : VsNamed th m ksb)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {r : ObjRef} {md : Option Asid} (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pml4Cap r md))) (hm : md = none) :
    ∃ f, σ.kheap r = some (.archObj (.pageMapL4 f)) ∧ ∀ i, UserPml4 i → f i = .invalidPML4E := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' mp a'
  obtain ⟨hp', hmd⟩ := hab
  subst hp'
  obtain ⟨hL, -⟩ := hvc
  have hmp : mp = false := by
    cases mp
    · rfl
    · simp at hmd; rw [← hmd] at hm; simp at hm
  obtain ⟨f, hkf, hrl⟩ := hPt.l4 p' (hL hmp)
  refine ⟨f, hkf, fun i hi => ?_⟩
  obtain ⟨i', hv, hc⟩ := idx_conv i
  have hlt : i.toNat < 256 := hi
  have hem := hN.empty _ hsl (by rw [hcv]; exact hmp) 4 p' (by rw [hcv]; rfl) i' (by simp; omega)
  have hr := hrl i' (by omega)
  rw [hc] at hr
  cases hfi : f i
  · rfl
  all_goals (rw [hfi] at hr; exact absurd hr.1 hem)

theorem vsCaps_pool {th : Fl4Proofs.P3.TypedHeap} (hR : VsRel P m ksb σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {p : ObjRef} {b : Asid} (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.asidPoolCap p b))) :
    asidLowBitsOf b = 0 ∧ ∃ f, σ.kheap p = some (.archObj (.asidPool f)) := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' b'
  obtain ⟨hp', hb'⟩ := hab
  subst hp'; subst hb'
  obtain ⟨⟨hP, -⟩, hb, -⟩ := hvc
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold asidLowBitsOf Fl4Spec.ucast
    simp only [BitVec.toNat_setWidth]
    have : b'.bv.toNat % 512 = 0 := hb
    simpa [asidLowLen] using this
  · obtain ⟨f, hkf, -⟩ := hR.pool p' hP
    exact ⟨f, hkf⟩

theorem vsCaps_page {th : Fl4Proofs.P3.TypedHeap} (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {dev : Bool} {b : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {asid : Asid} {v : VSpaceRef}
    (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pageCap dev b R mt sz (some (asid, v))))) :
    UserPml4 (ucast 9 (getPml4Index v)) := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' sz' r' dev' m' ept' a' v'
  obtain ⟨-, -, -, -, -, hm⟩ := hab
  obtain ⟨-, -, huv⟩ := hvc
  have hmp : m' = true := by
    cases m'
    · simp at hm
    · rfl
  subst hmp
  simp at hm
  obtain ⟨-, rfl⟩ := hm
  exact userPml4_of_userV (huv rfl)

theorem vsCaps_pageLarge {th : Fl4Proofs.P3.TypedHeap} (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap)
    {sl : CslotPtr} {dev : Bool} {b : ObjRef} {R : CapRights} {mt : VMMapType} {md : Option (Asid × VSpaceRef)}
    (hh : HolderOkA σ sl.1)
    (hcap : capsOfState σ sl = some (.archObjectCap (.pageCap dev b R mt .x64LargePage md))) :
    b.toNat + 2 ^ 21 ≤ 2 ^ 64 := by
  obtain ⟨c, hab, hsl, hcv, hvc⟩ := vcap_of_holder hS hrel hh hcap
  cases c <;> simp [Fl4Proofs.P3.absCap] at hab
  rename_i p' sz' r' dev' m' ept' a' v'
  obtain ⟨-, hb, -, -, hsz, -⟩ := hab
  obtain ⟨-, hpa, -⟩ := hvc
  cases sz' <;> simp [Fl4Proofs.P3.frameSizeOf] at hsz
  simp only [frameMaskOf] at hpa
  have := PaM_large hpa
  have e : b.toNat = p'.val := by rw [← hb]; rfl
  omega

/-- **`VsCapsA` from the x86 P3 relations**: the placed VSpace caps (`VsSlotsW`), the table relation (`PtRel`), the ASID pools (`VsRel`) and the
emptiness of unmapped tables (`VsNamed.empty`), through the spec-to-Rust cap relation of the holder slots (`hrel`, L2's `BridgeX.holder_rel`). -/
theorem VsCapsA.ofBridge {th : Fl4Proofs.P3.TypedHeap} (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) (hS : VsSlotsW th P L4 L3 L2 L1 m)
    (hN : VsNamed th m ksb)
    (hrel : ∀ sl cap, HolderOkA σ sl.1 → capsOfState σ sl = some cap →
      Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt m (Fl4Proofs.P3.cslotAddr sl) = ok c ∧ Fl4Proofs.P3.CapRel c cap) : VsCapsA σ where
  pool sl p b hh hcap := vsCaps_pool hR hS hrel hh hcap
  pml4 sl r md hh hcap hm := vsCaps_pml4 hPt hS hN hrel hh hcap hm
  pt sl p md hh hcap := vsCaps_pt hPt hS hN hrel hh hcap
  pd sl p md hh hcap := vsCaps_pd hPt hS hN hrel hh hcap
  pdpt sl p md hh hcap := vsCaps_pdpt hPt hS hN hrel hh hcap
  page sl dev b R mt sz asid v hh hcap := vsCaps_page hS hrel hh hcap
  pageLarge sl dev b R mt md hh hcap := vsCaps_pageLarge hS hrel hh hcap

end

end

end Fl4Proofs.P4
