/-
P3 (AArch64, E0.5b): **the J5 slot across `cdt::insert_with_cap` of a subframe** — `J5A.insA`'s sibling with the
`SubInsCtxA` of A64 P1's `MdbInvSubA` (the alias is a frame cap inside the large frame cap's range, the source's cap is
kept) in place of `InsCtxA`; the range hypothesis `hno` is `FrLamA` at the large frame cap.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3CnInsA
import Fl4ProofsA64.P1.MdbInvSubA
import Fl4ProofsA64.P1.S1aSubTree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

set_option maxHeartbeats 2000000 in
/-- **The concrete J5 slot across `cdt::insert_with_cap` of a subframe** (module docstring). -/
theorem J5A.insSubA {Z : XSetsA} {H : Heap} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hSs : IsSlotA Z.th src) (hSd : IsSlotA Z.th dest)
    (hsn : capA st s src ≠ .Null) (hdn : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    {nc : capability.Cap} (hw : CapRt.EncWf nc)
    (hS : SubA nc (capA st s src)) (hsF : isFrA (capA st s src) = true) (hcF : isFrA nc = true)
    (hno : ∀ x ∈ Z.G.chains.flatten, physA (capA st s x) = true →
      DisjA (capA st s x) (capA st s src) ∨ (isFrA (capA st s x) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s x = false) ∨
        WithinA (capA st s src) (capA st s x))
    (hst : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    cdt.insert_with_cap st s nc (capA st s src) src dest ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' dest = nc ∧
      FullA (capA st s' src) (capA st s src) ∧ (∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) ∧
      J5A st { Z with G := ⟨insG src dest Z.G.chains, insParA Z.G.par src dest
        (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s src) (capA st s src) nc (revFA nc (capA st s src)))⟩ } H OS s' σ' m' ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hsG : src ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsrc, hsn⟩
  have hdG : dest ∉ Z.G.chains.flatten := fun h => ((hT.lk.members _).1 h).2 hdn
  have hsd : src ≠ dest := fun e => hdG (e ▸ hsG)
  have hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (F.nxm _ hsG h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.lrF (osokA hO) (LR.self s) hsrc hd hsd hdc rfl hsn hw hnN)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd rfl hw hnN))
    (insWC_bitsA hO hsrc hd hsd rfl hw hnN)) ?_
  rintro s' ⟨⟨⟨w, hL, ed, -, -, ek, -⟩, hfull⟩, hbk, hrd, hfd⟩
  have hxk : capA st s' src = capA st s src := by
    rcases hfull with e | ⟨p, b, i, d, i1, h1, h2, -⟩
    · first | exact e | exact e.symm
    · rw [h1] at hsF; simp [isFrA] at hsF
  have hirq : ∀ i, nc = .IrqHandler i ↔ capA st s src = .IrqHandler i := fun i =>
    ⟨fun h => by rw [h] at hcF; simp [isFrA] at hcF, fun h => by rw [h] at hsF; simp [isFrA] at hsF⟩
  have aOS : ∀ a, (a = dest ∨ a ∈ Z.G.chains.flatten) → a ∈ OS := fun a ha => ha.elim (fun e => e ▸ hd) (inOS a)
  have C : SubInsCtxA st OS Z.G.chains Z.G.par s s' src dest nc := by
    refine ⟨hT.lk, hT.tree, J.1.1, hsG, hdG, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      hsF, hcF, hS.reg, hS.win, hno⟩
    · have e := (hL a (aOS a ha)).2
      rw [e]
      by_cases e1 : a = dest <;> by_cases e2 : a = src <;> simp [e1, e2, hsd, Ne.symm hsd]
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact ed
      · rw [if_neg e1]
        by_cases e2 : a = src
        · rw [e2]; exact hxk
        · exact ek a (aOS a ha) e2 e1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hrd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hfd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).2
  have hk : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => by
      by_cases e2 : y = src
      · rw [e2, hxk]
      · rw [ek y (inOS y hy) e2 (C.dne hy)]
  refine ⟨w, ed, hfull, ek, ⟨C.inv, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins J.1.2.1 hT.lk.nodup hsG hdG hk
      (fun i h => Or.inl ((hirq i).1 (ed.symm.trans h))) (fun i h => ed.trans ((hirq i).2 h))
  · exact Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA.ins_derived J.1.2.2 hsG (fun y hy i h => (hk y hy i).1 h)
      (fun i h => (hirq i).1 (ed.symm.trans h)) w.1 (hst s' w)
  · have f1 : y ≠ src := fun e => hns (e ▸ hSs)
    have f2 : y ≠ dest := fun e => hns (e ▸ hSd)
    rw [ek y hy f1 f2]; exact J.2.2 y hy hns


theorem u64_beqA' (x y : U64) : (x == y) = decide (x.bv = y.bv) := by
  rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv_bv_eq]

/-- **FL4's parent bit is l4v's `should_be_parent_of` for a frame cap inserted from a frame cap** (the alias of
`DeriveSubframe`; `sbp_eqA` needs the same shape, which an alias does not have). -/
theorem sbp_eqFrA (sc nc : capability.Cap) (io : Bool) (hsF : isFrA sc = true) (hcF : isFrA nc = true)
    (hsr : Fl4SpecA64.sameRegionAs (absCapA sc) (absCapA nc)) (hss : sraA sc nc = true)
    (hk : SameBadgeKindA nc sc) (hw : CapWfA nc) :
    decide (Fl4SpecA64.shouldBeParentOf (absCapA sc) io (absCapA nc)
      (decide (Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA sc)))) = isPFA io sc nc (revFA nc sc) := by
  have hrv : decide (Fl4SpecA64.isCapRevocable (absCapA nc) (absCapA sc)) = revFA nc sc := by
    have := revFA_spec nc sc hk hw
    cases h : revFA nc sc <;> simp_all
  rw [hrv]
  unfold Fl4SpecA64.shouldBeParentOf isPFA
  rw [hss]
  simp only [eq_true hsr, true_and, Bool.and_true]
  obtain ⟨p1, s1, r1, d1, m1, e1, a1, v1, rfl⟩ := isFrA_ex hsF
  obtain ⟨p2, s2, r2, d2, m2, e2, a2, v2, rfl⟩ := isFrA_ex hcF
  cases e1 <;> cases e2 <;> cases io <;> simp [absCapA, absFrameE, isBadgedA, revFA, Fl4SpecA64.shouldBeArchParentOf,
    Fl4SpecA64.ArchCap.isSGISignalCap, Fl4SpecA64.ArchCap.isSMCCap, Fl4SpecA64.ArchCap.acapSmcBadge]

end

end

end Fl4ProofsA64.P3
