-- GENERATED from Fl4Proofs/P2/SlJEnt.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (AArch64, A64-P3 S1b): `RegionOKX` from the placement `LayP`

The P3-free first section of x86_64 `P2/SlJEnt.lean`: `regionOKX_of` (`RegionOKX` from `LayP` and five layout facts)
and its region lemmas (`LayP.slj_slot_uniq`, `slj_region_slot`, `slj_region_obj`, `slj_region_node`). x86_64's
`SlJAt` bundle (over P3's `JAtZ`) is not ported; the AArch64 layout bridge from P1 is `P2/S1bLay.lean`.
AArch64 delta: the ASID table's 128 entries (`asidT`). No premises beyond the theorems' hypotheses.
-/
import Fl4ProofsA64.P2.SlLay  -- a64: x86_64 P2.SlLP
import Fl4ProofsA64.P2.OwnLayout  -- a64: x86_64 P2.OwnJAtZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.OwnMap Fl4ProofsA64.P0.Consts

/-! ## `RegionOKX` from the placement -/

section
variable {K : KLayout}

theorem slj_slotIdx_val {t i : U64} (h : t.val + 32 * i.val + 32 ≤ 2 ^ 64) :
    (slotIdx t i).val = t.val + 32 * i.val := by
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem slj_add8_val {p : U64} (h : p.val + 8 < 2 ^ 64) :
    (core.num.U64.wrapping_add p 8#u64).val = p.val + 8 := by
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

/-- Two slots holding one word are one (slots are 32-aligned). -/
theorem _root_.Fl4ProofsA64.P2.OwnMap.LayP.slj_slot_uniq (h : LayP K) {p q b : U64} (hp : p ∈ K.slots) (hq : q ∈ K.slots)
    (hb : InW p 32 b) (hb' : InW q 32 b) : p = q := by
  have e1 := (h.slot p hp).1
  have e2 := (h.slot q hq).1
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨b3, b4⟩ := hb'
  exact UScalar.eq_of_val_eq (by omega)

/-- The region of a word of a slot is that slot. -/
theorem _root_.Fl4ProofsA64.P2.OwnMap.LayP.slj_region_slot (h : LayP K) {p b : U64} (hp : p ∈ K.slots) (hb : InW p 32 b) :
    region K b = .slot p := by
  have hex : ∃ q ∈ K.slots, InW q 32 b := ⟨p, hp, hb⟩
  obtain ⟨q, k, hq, hqb, -, -⟩ := h.slot_obj hp hb
  unfold region
  rw [dif_neg (h.no_node hq hqb), dif_pos hex]
  have hc := Classical.choose_spec hex
  rw [h.slj_slot_uniq hc.1 hp hc.2 hb]

/-- The region of a word of an endpoint or reply object. -/
theorem _root_.Fl4ProofsA64.P2.OwnMap.LayP.slj_region_obj (h : LayP K) {p b : U64} {k : HKind} (hp : K.heap p = some k)
    (hk : k = .ep ∨ k = .reply) (hb : InW p (2 ^ k.bits) b) : region K b = .obj p := by
  have hk1 : ∀ z, k ≠ .other z := by intro z e; rcases hk with rfl | rfl <;> cases e
  have hk2 : k ≠ .tcb := by intro e; rcases hk with rfl | rfl <;> cases e
  have hex : ∃ p, (K.heap p = some .ep ∧ InW p (2 ^ 4) b) ∨ (K.heap p = some .reply ∧ InW p (2 ^ 5) b) := by
    rcases hk with rfl | rfl
    · exact ⟨p, Or.inl ⟨hp, hb⟩⟩
    · exact ⟨p, Or.inr ⟨hp, hb⟩⟩
  unfold region
  rw [dif_neg (h.no_node hp hb), dif_neg (h.no_slot hp hb hk1 (fun e => absurd e hk2)), dif_neg, dif_neg,
    dif_pos hex]
  · have hc := Classical.choose_spec hex
    rcases hc with ⟨hq, hqb⟩ | ⟨hq, hqb⟩
    · exact congrArg Region.obj (h.uniq hq hp hqb hb).1
    · exact congrArg Region.obj (h.uniq hq hp hqb hb).1
  · rintro ⟨q, hq, hqb⟩
    have := (h.uniq hq hp hqb hb).2
    subst this; rcases hk with e | e <;> cases e
  · rintro ⟨t, ht, htb⟩
    have := (h.uniq ht hp htb hb).2
    subst this; rcases hk with e | e <;> cases e

/-- The region of a node word. -/
theorem slj_region_node {c b : U64} (hb : InNode K c b) : region K b = .node c := by
  have hex : ∃ c, InNode K c b := ⟨c, hb⟩
  unfold region
  rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  obtain ⟨-, h1, h2⟩ := hc
  obtain ⟨-, h3, h4⟩ := hb
  congr 1
  apply UScalar.eq_of_val_eq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (Classical.choose hex).val * 4288 + 4288 ≤ c.val * 4288 := by
      have := Nat.mul_le_mul_right 4288 (Nat.succ_le_of_lt hl); simpa [Nat.succ_mul] using this
    omega
  · have : c.val * 4288 + 4288 ≤ (Classical.choose hex).val * 4288 := by
      have := Nat.mul_le_mul_right 4288 (Nat.succ_le_of_lt hl); simpa [Nat.succ_mul] using this
    omega

/-- (AArch64, gen 3) A TCB word from offset 192 is the TCB's when no slot of the layout lies in the TCB's words
from offset 192 (`LayP` alone allows the seventh slot, offsets 192..224). -/
theorem _root_.Fl4ProofsA64.P2.OwnMap.LayP.slj_region_tcb6 (h : LayP K)
    (h6 : ∀ t, K.heap t = some .tcb → ∀ q ∈ K.slots, ¬ (t.val + 192 ≤ q.val ∧ q.val < t.val + 4096))
    {t b : U64} (ht : K.heap t = some .tcb) (hb : InW t (2 ^ 12) b) (h192 : t.val + 192 ≤ b.val) :
    region K b = .tcb t := by
  have hex : ∃ t, K.heap t = some .tcb ∧ InW t (2 ^ 12) b := ⟨t, ht, hb⟩
  have hns : ¬ ∃ q ∈ K.slots, InW q 32 b := by
    rintro ⟨q, hq, hqb⟩
    obtain ⟨h32, q', k', hq', g1, g2, g3, -⟩ := h.slot q hq
    obtain ⟨b1, b2⟩ := hqb
    obtain ⟨b3, b4⟩ := hb
    obtain ⟨e1, e2⟩ := h.uniq hq' ht ⟨by omega, by omega⟩ ⟨b3, b4⟩
    subst e2
    have g4 := g3 rfl
    rw [e1] at g1 g4
    have ha := h.heap.align _ _ ht
    simp only [HKind.bits] at ha
    exact h6 _ ht q hq ⟨by omega, by omega⟩
  unfold region
  rw [dif_neg (h.no_node ht hb), dif_neg hns, dif_pos hex]
  have hc := Classical.choose_spec hex
  rw [(h.uniq hc.1 ht hc.2 hb).1]

/-- **`RegionOKX` from the placement** `LayP` and four layout facts: the TCBs' six slots are
slots of the layout; user words lie in no endpoint, reply or node; and the residual kernel-state
facts (`ks`, `asidT`, as in `RegionOKX`). AArch64 (gen 3): `h6`, no slot in a TCB's words from offset
192 (`LayP` allows slots up to offset 224). -/
theorem regionOKX_of (h : LayP K)
    (h6 : ∀ t, K.heap t = some .tcb → ∀ q ∈ K.slots, ¬ (t.val + 192 ≤ q.val ∧ q.val < t.val + 4096))  -- a64
    (hts : ∀ t, K.heap t = some .tcb → ∀ i : U64, i.val < 6 → slotIdx t i ∈ K.slots)
    (huE : ∀ x ∈ K.user, ∀ p k, K.heap p = some k → (k = .ep ∨ k = .reply) → ¬ InW p (2 ^ k.bits) x)
    (huN : ∀ x ∈ K.user, ∀ c, ¬ InNode K c x)
    (hks : ∀ b, Aligned b → K.ksb.val ≤ b.val → b.val < K.ksb.val + 256 → region K b = .none)
    (hasid : ∀ hi : U64, hi.val < 128 →  -- a64: 128 entries
    region K (atAF K.ksb hi) = .none ∧ Aligned (atAF K.ksb hi)) :
    RegionOKX K where
  tslot t ht i hi := by
    have hf := h.heap.fits t _ ht
    have ha := h.heap.align t _ ht
    simp only [HKind.bits] at hf ha
    have hs := hts t ht i hi
    have hv : (slotIdx t i).val = t.val + 32 * i.val := slj_slotIdx_val (by omega)
    have h8 : (core.num.U64.wrapping_add (slotIdx t i) 8#u64).val = t.val + 32 * i.val + 8 := by
      rw [slj_add8_val (by omega), hv]
    refine ⟨hs, ⟨t, ht, by rw [hv]; omega, by rw [hv]; omega⟩, h.slj_region_slot hs ⟨by omega, by omega⟩,
      by omega, ?_, ?_⟩
    · have := (h.slot _ hs).1; unfold Aligned; omega
    · have := (h.slot _ hs).1; unfold Aligned; omega
  tcbW t ht o h1 h2 h3 := by
    have hv := h.tcb_fld ht h2
    have ha := h.heap.align t _ ht
    simp only [HKind.bits] at ha
    exact ⟨h.slj_region_tcb6 h6 ht ⟨by unfold fld at hv; omega, by unfold fld at hv; omega⟩
      (by unfold fld at hv; omega), by unfold fld at hv; omega, by unfold fld at hv; unfold Aligned; omega⟩
  epW p hp o h1 h2 := by
    have hf := h.heap.fits p _ hp
    have ha := h.heap.align p _ hp
    simp only [HKind.bits] at hf ha
    have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := fld_val (by omega)
    exact ⟨h.slj_region_obj hp (Or.inl rfl) ⟨by omega, by simp only [HKind.bits]; omega⟩,
      by unfold Aligned; omega⟩
  rpW p hp o h1 h2 := by
    have hf := h.heap.fits p _ hp
    have ha := h.heap.align p _ hp
    simp only [HKind.bits] at hf ha
    have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := fld_val (by omega)
    exact ⟨h.slj_region_obj hp (Or.inr rfl) ⟨by omega, by simp only [HKind.bits]; omega⟩,
      by unfold Aligned; omega⟩
  scW p z hp b hb := h.region_sc hp hb
  scP p z hp := by
    have hf := h.heap.fits p _ hp
    have ha := h.heap.align p _ hp
    have hz := h.heap.scmin p z hp
    simp only [HKind.bits] at hf ha
    have h7 : (2 : Nat) ^ 7 ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hz
    exact ⟨align8 ha (by omega), by simpa using h7, hf⟩
  ntW p hp o h1 h2 := by
    have hf := h.heap.fits p _ hp
    have ha := h.heap.align p _ hp
    simp only [HKind.bits] at hf ha
    have hv : (core.num.U64.wrapping_add p o).val = p.val + o.val := fld_val (by omega)
    exact ⟨h.region_ntfn hp ⟨by omega, by omega⟩, by omega, by unfold Aligned; omega⟩
  node c b hb := slj_region_node hb
  ks := hks
  kern b hne hu := by
    apply hne
    unfold region
    rw [dif_neg (fun ⟨c, hc⟩ => huN b hu c hc), dif_neg (fun ⟨p, hp, hpb⟩ => h.userSlot b hu p hp hpb),
      dif_neg (fun ⟨t, ht, htb⟩ => h.user b hu t _ ht (Or.inl rfl) htb),
      dif_neg (fun ⟨p, hp, hpb⟩ => h.user b hu p _ hp (Or.inr (Or.inl rfl)) hpb), dif_neg, dif_neg]
    · rintro ⟨p, z, hp, hpb⟩
      exact h.user b hu p _ hp (Or.inr (Or.inr ⟨z, rfl⟩)) hpb
    · rintro ⟨p, ⟨hp, hpb⟩ | ⟨hp, hpb⟩⟩
      · exact huE b hu p _ hp (Or.inl rfl) hpb
      · exact huE b hu p _ hp (Or.inr rfl) hpb
  asidT := hasid

end

end Fl4ProofsA64.P2.PathObl
