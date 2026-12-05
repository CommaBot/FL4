/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the MDB slot and the cap relation across `cdt::insert_with_cap`**
(CNode Copy / Mint).

* `insWC_bitsA`: `insert_with_cap` and the revocable / first-badged bits, exactly: every slot but `dest` keeps both,
  `dest` gets `is_cap_revocable` in both (`set_nf_rvE`, `set_nf_fbE`).
* `J5A.insA`: the concrete J5 slot across the insertion — the first **`InsCtxA`** instance (A64 P1's
  `InsCtxA.inv`), `IrqRunA.ins`, `HandlersActiveA.ins_derived` — at the ghost with `dest` after `src`, FL4's parent
  bit `isPFA`.
* `sbp_eqA` (x86 `MdbSpec.sbp_eq`): FL4's parent bit is l4v's `should_be_parent_of` for a new cap of the source's
  shape and badge kind, so the ghost of `cap_insert_refinesA` (`insBA`) is J5's.
* `capInsert_outA`: every outcome of `cap_insert` (`set_untyped_cap_as_full`, `set_cap`, the CDT and the flag).
* `CapsFromA.of_insA`: the slot caps after an insertion, derived both ways (the source's untyped index grows to
  full, A64 P1's `UtInvA.fib`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmCnSwapA
import Fl4ProofsA64.P3.InsDisA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "FBB" => (562949953421312#u64 : U64)
local notation "RV" => (281474976710656#u64 : U64)

theorem u64_beqA (x y : U64) : (x == y) = decide (x.bv = y.bv) := by
  rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv_bv_eq]

/-- **FL4's parent bit is l4v's `should_be_parent_of`** (module docstring; x86 `sbp_eq`). -/
theorem sbp_eqA (sc nc : capability.Cap) (io : Bool) (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA sc)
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
  cases sc <;> cases nc <;> simp [Fl4ProofsA64.P3.shapeA] at hsh
  all_goals (try casesm* _ ∧ _)
  all_goals (try subst_vars)
  all_goals cases io <;> (try simp only [absCapA, absFrameE, isBadgedA, ↓reduceIte, Bool.false_eq_true]) <;>
    (try split_ifs) <;> simp [isBadgedA, badgeA,
    Fl4SpecA64.capEpBadge, UScalar.eq_equiv_bv_eq, u64_beqA, Fl4SpecA64.shouldBeArchParentOf,
    Fl4SpecA64.ArchCap.isSGISignalCap, Fl4SpecA64.ArchCap.isSMCCap]

/-- **Every outcome of `cap_insert`** at a source whose `get_cap` is `asc` (module docstring). -/
theorem capInsert_outA {σ σ' : Fl4SpecA64.State Unit} {a asc : Fl4SpecA64.Cap} {ss sd : Fl4SpecA64.CslotPtr}
    (hgs : (getCap (Z := Unit) ss σ).1 = {(asc, σ)}) (hgd : ∀ x ∈ (getCap (Z := Unit) sd σ).1, x.2 = σ)
    (h : ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) a ss sd σ).1) :
    ∃ σa σb, ∃ v : Bool, (σa = σ ∨ ((), σa) ∈ (setCap (Z := Unit) (maxFreeIndexUpdate asc) ss σ).1) ∧
      ((), σb) ∈ (setCap (Z := Unit) a sd σa).1 ∧
      σ'.cdt = Function.update σb.cdt sd (if v then some ss else σb.cdt ss) ∧
      σ'.isOriginalCap = Function.update σb.isOriginalCap sd (decide (Fl4SpecA64.isCapRevocable a asc)) ∧
      σ'.kheap = σb.kheap := by
  unfold Fl4SpecA64.capInsert at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  rw [hgs] at hx
  obtain rfl : x = (asc, σ) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (decide (Fl4SpecA64.isCapRevocable a asc), σ) := hx
  obtain ⟨⟨c, σx⟩, hx, h⟩ := mem_bindA.1 h
  have ex : σx = σ := hgd _ hx
  subst ex
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain ⟨-, rfl⟩ := hx
  obtain ⟨⟨_, σa⟩, h1, h⟩ := mem_bindA.1 h
  obtain ⟨⟨_, σb⟩, h2, h⟩ := mem_bindA.1 h
  have h1' : σa = σx ∨ ((), σa) ∈ (setCap (Z := Unit) (maxFreeIndexUpdate asc) ss σx).1 := by
    unfold Fl4SpecA64.setUntypedCapAsFull at h1
    split at h1
    · exact Or.inr h1
    · have e : ((), σa) = ((), σx) := h1
      exact Or.inl (Prod.mk.inj e).2
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σb.isOriginalCap, σb) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (decide (Fl4SpecA64.shouldBeParentOf asc (σb.isOriginalCap ss) a
    (decide (Fl4SpecA64.isCapRevocable a asc))), σb) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σb.cdt ss, σb) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σb.cdt sd, σb) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold updateCdt at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = (σb.cdt, σb) := hy
  unfold setCdt at hx
  obtain ⟨z, hz, hx⟩ := mem_bindA.1 hx
  obtain rfl : z = (σb, σb) := hz
  obtain rfl : x = _ := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold doExtendedOp at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = _ := hy
  obtain ⟨z, hz, hx⟩ := mem_bindA.1 hx
  have ez := hz.2
  obtain rfl : x = _ := hx
  rw [ez] at h
  unfold setOriginal at h
  obtain ⟨y, hy, h⟩ := mem_bindA.1 h
  obtain rfl : y = _ := hy
  have e := (Prod.mk.inj h).2
  subst e
  exact ⟨σa, σb, _, h1', h2, rfl, rfl, rfl⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

set_option maxHeartbeats 2000000 in
/-- **`insert_with_cap` and the two flag bits, exactly** (module docstring). -/
theorem insWC_bitsA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc sc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hsc : capA st s src = sc) (hw : CapRt.EncWf nc)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y ∧ fbA st s' y = fbA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = revFA nc sc ∧ fbA st s' dest = revFA nc sc ⦄ := by
  unfold cdt.insert_with_cap
  rw [revFA_eq, bind_ok, next_eq, bind_ok]
  refine WP.spec_bind (cdt.set_untyped_cap_as_full.w2 (nc := nc) hsc) fun s1 h1 => ?_
  have K1 : ∀ y ∈ OS, L.mem s1 (wa y 24#u64) = L.mem s (wa y 24#u64) := by
    rcases h1 with rfl | ⟨w0, w1, rfl⟩
    · exact fun _ _ => rfl
    · exact fun y hy => (set_cap_links hO hsrc y hy).2
  obtain ⟨w0, w1, he, -⟩ := CapRt.decode_encode nc hw
  rw [set_cap_eq he, bind_ok]
  have K2 : ∀ y ∈ OS, L.mem (L.wr (L.wr s1 dest w0) (wa dest 8#u64) w1) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (set_cap_links hO hd y hy).2.trans (K1 y hy)
  generalize L.wr (L.wr s1 dest w0) (wa dest 8#u64) w1 = s2 at K2 ⊢
  rw [set_prev_eq, bind_ok]
  have K3 : ∀ y ∈ OS, L.mem (L.wr s2 (wa dest 16#u64) src) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (w24_wr16 hO s2 hd hy src).trans (K2 y hy)
  generalize L.wr s2 (wa dest 16#u64) src = s3 at K3 ⊢
  refine WP.spec_bind (WP.spec_and (set_nf_rvE s3 dest _ (revFA nc sc) (revFA nc sc))
    (set_nf_fbE s3 dest _ (revFA nc sc) (revFA nc sc))) ?_
  rintro s4 ⟨⟨w4, rfl, hr4⟩, ⟨w4', e4, hf4⟩⟩
  have ew : w4' = w4 := by
    have := congrArg (fun t => L.mem t (wa dest 24#u64)) e4
    simp only [w24_self hO s3 hd] at this
    exact this.symm
  rw [ew] at hf4
  have hr4' : w4 &&& RV = (if revFA nc sc then RV else 0#u64) := hr4
  rw [set_next_eq, bind_ok]
  have K5 : ∀ y ∈ OS, y ≠ dest → (L.mem (L.wr (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64)
      ((L.mem (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64) &&& ~~~ obj.MDB_PTR_MASK) |||
        (dest &&& obj.MDB_PTR_MASK))) (wa y 24#u64) &&& RV = L.mem s (wa y 24#u64) &&& RV) ∧
      (L.mem (L.wr (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64)
      ((L.mem (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64) &&& ~~~ obj.MDB_PTR_MASK) |||
        (dest &&& obj.MDB_PTR_MASK))) (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB) := by
    intro y hy e
    by_cases ys : y = src
    · rw [ys, w24_self hO _ hsrc, w24_wr24 hO s3 hd hsrc hsd, K3 src hsrc]
      exact ⟨ptr_rvb _ _, ptr_bitsFA _ _ _ _ (by unfold obj.MDB_PTR_MASK; rfl) (by unfold obj.MDB_PTR_MASK; rfl)⟩
    · rw [w24_wr24 hO _ hsrc hy ys, w24_wr24 hO s3 hd hy e, K3 y hy]
      exact ⟨rfl, rfl⟩
  have D5 : L.mem (L.wr (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64)
      ((L.mem (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64) &&& ~~~ obj.MDB_PTR_MASK) |||
        (dest &&& obj.MDB_PTR_MASK))) (wa dest 24#u64) = w4 := by
    rw [w24_wr24 hO _ hsrc hd hsd.symm, w24_self hO s3 hd]
  generalize L.wr (L.wr s3 (wa dest 24#u64) w4) (wa src 24#u64) _ = s5 at K5 D5 ⊢
  simp only [obj.Slot.is_null, bind_ok]
  have fin : ∀ s6 : S, (∀ y ∈ OS, L.mem s6 (wa y 24#u64) = L.mem s5 (wa y 24#u64)) →
      (∀ y ∈ OS, y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s6 y = Fl4ProofsA64.P1.W7.R.ST.revA st s y ∧ fbA st s6 y = fbA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s6 dest = revFA nc sc ∧ fbA st s6 dest = revFA nc sc := by
    intro s6 h6
    refine ⟨fun y hy e => ⟨?_, ?_⟩, ?_, ?_⟩
    · show (L.mem s6 (wa y 24#u64) &&& RV != 0#u64) = (L.mem s (wa y 24#u64) &&& RV != 0#u64)
      rw [h6 y hy, (K5 y hy e).1]
    · show (L.mem s6 (wa y 24#u64) &&& FBB != 0#u64) = (L.mem s (wa y 24#u64) &&& FBB != 0#u64)
      rw [h6 y hy, (K5 y hy e).2]
    · show (L.mem s6 (wa dest 24#u64) &&& RV != 0#u64) = revFA nc sc
      rw [h6 dest hd, D5, hr4']
      cases revFA nc sc <;> rfl
    · show (L.mem s6 (wa dest 24#u64) &&& FBB != 0#u64) = revFA nc sc
      rw [h6 dest hd, D5, hf4]
      cases revFA nc sc <;> rfl
  split
  · exact (WP.spec_ok _).2 (fin s5 fun _ _ => rfl)
  · rename_i hn0
    have hN0 : NxA st s src ≠ 0#u64 := by simpa using hn0
    rw [set_prev_eq, WP.spec_ok]
    exact fin _ fun y hy => w24_wr16 hO s5 (hnN hN0) hy _

/-- **The concrete J5 slot across `cdt::insert_with_cap`** (module docstring): the first `InsCtxA` instance. -/
theorem J5A.insA {Z : XSetsA} {H : Heap} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hSs : IsSlotA Z.th src) (hSd : IsSlotA Z.th dest)
    (hsn : capA st s src ≠ .Null) (hdn : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    {nc : capability.Cap} (hw : CapRt.EncWf nc)
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s src))
    (hbd : badgeA nc = badgeA (capA st s src) ∨ badgeA (capA st s src) = 0#u64)
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s src = .IrqHandler i)
    (hut : isUtA (capA st s src) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y src)
    (hzb : isZbA (capA st s src) = false)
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
  have hc1 : Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s' src) = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s src) ∧
      badgeA (capA st s' src) = badgeA (capA st s src) := by
    rcases hfull with e | ⟨p, b, i, d, i1, h1, h2, -⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
  have aOS : ∀ a, (a = dest ∨ a ∈ Z.G.chains.flatten) → a ∈ OS := fun a ha => ha.elim (fun e => e ▸ hd) (inOS a)
  have C : InsCtxA st OS Z.G.chains Z.G.par s s' src dest nc (capA st s' src) := by
    refine ⟨hT.lk, hT.tree, J.1.1, hsG, hdG, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      hsh, hbd, hc1.1, hc1.2, hut, hzb⟩
    · have e := (hL a (aOS a ha)).2
      rw [e]
      by_cases e1 : a = dest <;> by_cases e2 : a = src <;> simp [e1, e2, hsd, Ne.symm hsd]
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact ed
      · rw [if_neg e1]
        by_cases e2 : a = src
        · rw [if_pos e2, e2]
        · rw [if_neg e2]; exact ek a (aOS a ha) e2 e1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hrd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hfd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).2
  have hk : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => by
      by_cases e2 : y = src
      · rw [e2]
        rcases hfull with e | ⟨p, b, ii, d, i1, h1, h2, -⟩
        · rw [e]
        · rw [h1, h2]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [ek y (inOS y hy) e2 (C.dne hy)]
  refine ⟨w, ed, hfull, ek, ⟨C.inv, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins J.1.2.1 hT.lk.nodup hsG hdG hk
      (fun i h => Or.inl ((hirq i).1 (ed.symm.trans h))) (fun i h => ed.trans ((hirq i).2 h))
  · exact Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA.ins_derived J.1.2.2 hsG (fun y hy i h => (hk y hy i).1 h)
      (fun i h => (hirq i).1 (ed.symm.trans h)) w.1 (hst s' w)
  · have f1 : y ≠ src := fun e => hns (e ▸ hSs)
    have f2 : y ≠ dest := fun e => hns (e ▸ hSd)
    rw [ek y hy f1 f2]; exact J.2.2 y hy hns

/-- **The slot caps after an insertion**: `dest` holds a cap derived from the source's, the source its cap or that
untyped at full index. -/
theorem CapsFromA.of_insA {s s' : S} {src dest : U64} (hs : src ∈ OS) (hd : dest ∈ OS)
    {nc : capability.Cap} (hD : Fl4ProofsA64.P3.DerivA nc (capA st s src)) (hdn : capA st s dest = .Null)
    (ed : capA st s' dest = nc) (hf : FullA (capA st s' src) (capA st s src))
    (hfi : ∀ p b i d, capA st s src = .Untyped p b i d → i.val ≤ 2 ^ b.val)
    (ek : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y)
    (hr : ∀ y ∈ OS, y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    (hrd : isFrA (capA st s' dest) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = false) : CapsFromA st OS s s' := by
  have hDs : Fl4ProofsA64.P3.DerivA (capA st s' src) (capA st s src) := by
    rcases hf with e | ⟨p, b, i, d, i1, h1, h2, hi⟩
    · rw [e]; exact .refl _
    · rw [h1, h2]; exact .ut p b i i1 d (by have := hfi p b i d h1; omega)
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun u hu fu => ?_⟩
  · by_cases e1 : u = src
    · exact Or.inr ⟨src, hs, by rw [e1]; exact hDs⟩
    by_cases e2 : u = dest
    · exact Or.inr ⟨src, hs, by rw [e2, ed]; exact hD⟩
    exact Or.inr ⟨u, hu, by rw [ek u hu e1 e2]; exact .refl _⟩
  · by_cases e1 : v = src
    · exact Or.inr ⟨src, hs, by rw [e1]; exact hDs⟩
    by_cases e2 : v = dest
    · exact Or.inl (e2 ▸ hdn)
    exact Or.inr ⟨v, hv, by rw [ek v hv e1 e2]; exact .refl _⟩
  · by_cases e2 : u = dest
    · exact Or.inl (by rw [e2] at fu ⊢; exact hrd fu)
    right
    by_cases e1 : u = src
    · subst e1
      rcases hf with e | ⟨p, b, i, d, i1, h1, h2, hi⟩
      · have e' : capA st s' u = capA st s u := by first | exact e | exact e.symm
        rw [e'] at fu
        exact ⟨u, hu, fu, by rw [e'], by rw [e'], (hr u hu e2).symm⟩
      · rw [h2] at fu; simp [isFrA] at fu
    · rw [ek u hu e1 e2] at fu
      exact ⟨u, hu, fu, by rw [ek u hu e1 e2], by rw [ek u hu e1 e2], (hr u hu e2).symm⟩

end

end

end Fl4ProofsA64.P3
