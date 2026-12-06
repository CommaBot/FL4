/-
P3 (aarch64, A64 P7, line `rich`, E3 part 2): **`RichG6`'s `j5` at `w1r`: `J5A`** (the P1-MDB part of the record).

`J5A bst` at `Z = richZA` (the CDT ghost `richG nc` with `w1Par`), `OS = richOS`, the state `richS`: `MdbInvA`, `IrqRunA`,
`HandlersActiveA`, and the two slot-typing facts (`richOS` is exactly the set of slots of `richThA`; an `OS` word that is no
typed slot is `Null`).

* the old slots (`rs i`, `i < 53 + nc`, and the root TCB's `ts k`) read as at `w1` (`rich_cap_old`, `rich_w24_old`), so
  `P1/MdbBootInvA`'s `w1_mdbInvA` transports (`OldSl`); the new slots (the five `w1v` caps, two `Vcpu`, the device Untyped) are
  singleton chains whose `NEXT` word is the flag word (`rich_w24_new`): `NxA = 0`, `revA = true`; their caps are `sraA`-reflexive
  (`rich_self_sra`);
* `rich_slot_iff`: `IsSlotA richThA y ↔ y ∈ richOS`.

Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG5A
import Fl4ProofsA64.P3.Stage3J5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
local notation "revP1" => Fl4ProofsA64.P1.W7.R.ST.revA
local notation "fbP1" => Fl4ProofsA64.P1.W7.R.ST.fbA

section g6
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw

/-! ## Caps and words of the root CNode / root TCB slots -/

/-- A 32-byte slot below the new slots, in the middle gap, above the device slot, or in the root TCB reads its `w1` cap. -/
theorem rich_cap_keep (hnc : nc ≤ 128) {x : U64}
    (h : x.val + 32 ≤ newLo nc ∨ (vcLo nc + 64 ≤ x.val ∧ x.val + 32 ≤ tsLo nc) ∨
      (dvLo nc + 32 ≤ x.val ∧ x.val + 32 ≤ RRn + 262144) ∨ (RTb ≤ x.val ∧ x.val + 32 ≤ RTb + 224)) :
    capA bst SR x = capA bst S1 x := by
  have hw : x.val + 32 ≤ 2 ^ 64 := by omega
  rw [capR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw]
  exact capV_keep (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (x := x) (by omega) (by omega) (by omega) hw

/-- **The cap of root CNode slot `i` at `w1r`.** -/
theorem rich_cap_rs (P : BootLay1 kb ib nc) {i : Nat} (hi : i < 8192) : capA bst SR (rs i) = rcapOf nc i := by
  have hnc := P.w0.nc128
  have hv := rs_val hi
  unfold rcapOf
  by_cases h1 : 53 + nc ≤ i ∧ i < 58 + nc
  · rw [if_pos h1]
    rw [capR_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact capV_new (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hnc (k := i - (53 + nc)) (by omega) (by omega)
  by_cases h2 : 58 + nc ≤ i ∧ i < 60 + nc
  · rw [if_neg h1, if_pos h2]
    exact capR_vc (k := i - (58 + nc)) (by omega) (by omega) (by omega)
  by_cases h3t : i = 62 + nc
  · rw [if_neg h1, if_neg h2, if_pos h3t]
    exact capR_ts (by omega) (by omega)
  by_cases h3 : i = 63 + nc
  · rw [if_neg h1, if_neg h2, if_neg h3t, if_pos h3]
    exact capR_dv (by omega) (by omega)
  rw [if_neg h1, if_neg h2, if_neg h3t, if_neg h3, rich_cap_keep hnc (by omega)]
  exact cap_root P hi hv

/-- A root TCB slot reads its `w1` cap. -/
theorem rich_cap_ts (P : BootLay1 kb ib nc) {k : U64} (hk : k.val < 7) : capA bst SR (ts k) = capA bst S1 (ts k) := by
  have := ts_val hk
  exact rich_cap_keep P.w0.nc128 (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-- The `NEXT` word of a slot below the new slots or in the root TCB is `w1`'s. -/
theorem rich_w24_old (hnc : nc ≤ 128) {x : U64}
    (h : x.val + 32 ≤ newLo nc ∨ (RTb ≤ x.val ∧ x.val + 32 ≤ RTb + 224)) :
    bL.mem SR (wa x 24#u64) = bL.mem S1 (wa x 24#u64) := by
  have v : (wa x 24#u64).val = x.val + 24 := wa_lit (y := 24#u64) (n := 24) rfl (by omega)
  refine rich_old hnc ?_
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega, by omega⟩

theorem nx_of_flag {s : BS} {x : U64} (h : bL.mem s (wa x 24#u64) = bwv (3 * P48n)) : NxA bst s x = 0#u64 := by
  unfold NxA; rw [h]; exact sx_flag

theorem rev_of_flag {s : BS} {x : U64} (h : bL.mem s (wa x 24#u64) = bwv (3 * P48n)) : revP1 bst s x = true := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [h]; decide

theorem rcapOf_old {nc i : Nat} (h : i < 53 + nc) : rcapOf nc i = capOf nc i := by
  unfold rcapOf; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rcapOf_big {nc i : Nat} (h1 : ¬ i < 58 + nc) (h2 : ¬ i < 60 + nc) (h3t : i ≠ 62 + nc) (h3 : i ≠ 63 + nc) (h4 : 53 + nc ≤ i) :
    rcapOf nc i = capOf nc i := by
  unfold rcapOf; rw [if_neg (by omega), if_neg (by omega), if_neg h3t, if_neg h3]

/-- **A new slot's `NEXT` word is the flag word** (`write_slot` leaves `NEXT = REVOCABLE | FIRST_BADGED`). -/
theorem rich_w24_new (P : BootLay1 kb ib nc) {i : Nat} (hi : i ∈ richSingle nc) (hn : 53 + nc ≤ i) :
    bL.mem SR (wa (rs i) 24#u64) = bwv (3 * P48n) := by
  have hnc := P.w0.nc128
  obtain ⟨hlt, hne, -⟩ := richSingle_mem.1 hi
  have hv := rs_val (i := i) (by omega)
  have v : (wa (rs i) 24#u64).val = RRb + 32 * i + 24 := by
    rw [wa_lit (y := 24#u64) (n := 24) rfl (by omega), hv]
  by_cases h1 : i < 58 + nc
  · have := memV_new (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (nc := nc)
      (b := wa (rs i) 24#u64) (k := i - (53 + nc)) (o := 24) (by omega) (by omega) (by omega)
    rw [richMem, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    refine this.trans ?_
    unfold newSlotW
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  by_cases h2 : i < 60 + nc
  · rw [richMem, richFM_vc (d := 32 * (i - (58 + nc)) + 24) (by omega) (by omega)]
    unfold vcSlotW
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  by_cases h3t : i = 62 + nc
  · rw [richMem, richFM_ts (d := 24) (by omega) (by omega)]
    unfold tsSlotW
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  by_cases h3 : i = 63 + nc
  · rw [richMem, richFM_dv (d := 24) (by omega) (by omega)]
    unfold devSlotW
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  exfalso
  apply hne
  rw [rcapOf_big h1 h2 h3t h3 (by omega)]
  exact (capOf_null nc i).2 (capOf_big (by omega))

/-! ## The old slots -/

/-- A slot the boot world `w1` already has: a root CNode slot below the new ones, or a root TCB slot. -/
def OldSl (nc : Nat) (x : U64) : Prop := (∃ i, i < 53 + nc ∧ x = rs i) ∨ ∃ k : U64, k.val < 7 ∧ x = ts k

theorem old_cap (P : BootLay1 kb ib nc) {x : U64} (h : OldSl nc x) : capA bst SR x = capA bst S1 x := by
  have hnc := P.w0.nc128
  rcases h with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · have := rs_val (i := i) (by omega)
    exact rich_cap_keep hnc (Or.inl (by omega))
  · exact rich_cap_ts P hk

theorem old_w24 (P : BootLay1 kb ib nc) {x : U64} (h : OldSl nc x) :
    bL.mem SR (wa x 24#u64) = bL.mem S1 (wa x 24#u64) := by
  have hnc := P.w0.nc128
  rcases h with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · have := rs_val (i := i) (by omega)
    exact rich_w24_old hnc (Or.inl (by omega))
  · have := ts_val hk
    exact rich_w24_old hnc (Or.inr ⟨by omega, by omega⟩)

theorem old_nx (P : BootLay1 kb ib nc) {x : U64} (h : OldSl nc x) : NxA bst SR x = NxA bst S1 x := by
  unfold NxA; rw [old_w24 P h]

theorem old_rev (P : BootLay1 kb ib nc) {x : U64} (h : OldSl nc x) : revP1 bst SR x = revP1 bst S1 x := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [old_w24 P h]

theorem old_fb (P : BootLay1 kb ib nc) {x : U64} (h : OldSl nc x) : fbP1 bst SR x = fbP1 bst S1 x := by
  unfold Fl4ProofsA64.P1.W7.R.ST.fbA; rw [old_w24 P h]

theorem old_pm (P : BootLay1 kb ib nc) {x y : U64} (hx : OldSl nc x) (hy : OldSl nc y) :
    isPMA bst SR x y = isPMA bst S1 x y := by
  unfold isPMA; rw [old_rev P hx, old_cap P hx, old_cap P hy, old_fb P hy]

theorem old_sr (P : BootLay1 kb ib nc) {x y : U64} (hx : OldSl nc x) (hy : OldSl nc y) :
    srMA bst SR x y = srMA bst S1 x y := by
  unfold srMA; rw [old_cap P hx, old_cap P hy]

/-! ## The ghost chains -/

theorem richG_flat {nc : Nat} :
    (richG nc).flatten = [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ++ (richSingle nc).map rs := by
  simp only [richG, List.flatten_append, flat_single]; rfl

theorem richG_mem {nc : Nat} {x : U64} : x ∈ (richG nc).flatten ↔
    x ∈ [rs 2, ts 0#u64, rs 3, ts 1#u64, rs 10, ts 2#u64] ∨ ∃ i ∈ richSingle nc, rs i = x := by
  rw [richG_flat, List.mem_append, List.mem_map]

theorem richG_len {nc : Nat} : ∀ ch ∈ richG nc, ch.length ≤ 2 := by
  intro ch h
  simp only [richG, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
  rcases h with (rfl | rfl | rfl) | ⟨i, -, rfl⟩ <;> simp

/-- **The members of `richG`**: `w1`'s, or a new nonnull root slot. -/
theorem richG_split {nc : Nat} {x : U64} (hx : x ∈ (richG nc).flatten) :
    x ∈ (w1G nc).flatten ∨ ∃ i, 53 + nc ≤ i ∧ i ∈ richSingle nc ∧ x = rs i := by
  rcases richG_mem.1 hx with h6 | ⟨i, hi, rfl⟩
  · exact Or.inl (w1G_mem.2 (Or.inl h6))
  · obtain ⟨hlt, hne, h2, h3, h10⟩ := richSingle_mem.1 hi
    by_cases h : i < 53 + nc
    · refine Or.inl (w1G_mem.2 (Or.inr ⟨i, w1Single_mem.2 ⟨h, fun h0 => hne ?_, h2, h3, h10⟩, rfl⟩))
      rw [rcapOf_old h]
      exact (capOf_null nc i).2 h0
    · exact Or.inr ⟨i, by omega, hi, rfl⟩

theorem w1G_old {nc : Nat} {x : U64} (hx : x ∈ (w1G nc).flatten) : OldSl nc x := by
  rcases w1G_mem.1 hx with h6 | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨2, by omega, rfl⟩
    · exact Or.inr ⟨0#u64, by simp, rfl⟩
    · exact Or.inl ⟨3, by omega, rfl⟩
    · exact Or.inr ⟨1#u64, by simp, rfl⟩
    · exact Or.inl ⟨10, by omega, rfl⟩
    · exact Or.inr ⟨2#u64, by simp, rfl⟩
  · exact Or.inl ⟨i, (w1Single_mem.1 hi).1, rfl⟩

theorem rcapOf_new {nc i : Nat} (h53 : 53 + nc ≤ i) (hi : i ∈ richSingle nc) :
    (∃ k, k < 5 ∧ rcapOf nc i = newC k) ∨ (∃ k, k < 2 ∧ rcapOf nc i = vcC k) ∨ rcapOf nc i = devC ∨ rcapOf nc i = tvC := by
  obtain ⟨hlt, hne, -⟩ := richSingle_mem.1 hi
  unfold rcapOf at *
  by_cases h1 : 53 + nc ≤ i ∧ i < 58 + nc
  · rw [if_pos h1]; exact Or.inl ⟨i - (53 + nc), by omega, rfl⟩
  by_cases h2 : 58 + nc ≤ i ∧ i < 60 + nc
  · rw [if_neg h1, if_pos h2]; exact Or.inr (Or.inl ⟨i - (58 + nc), by omega, rfl⟩)
  by_cases h3t : i = 62 + nc
  · rw [if_neg h1, if_neg h2, if_pos h3t]; exact Or.inr (Or.inr (Or.inr rfl))
  by_cases h3 : i = 63 + nc
  · rw [if_neg h1, if_neg h2, if_neg h3t, if_pos h3]; exact Or.inr (Or.inr (Or.inl rfl))
  exfalso
  rw [if_neg h1, if_neg h2, if_neg h3t, if_neg h3] at hne
  exact hne ((capOf_null nc i).2 (capOf_big h53))

/-! ## The new caps are `sraA`-reflexive and no `IrqHandler` -/

theorem frame_large_bits : capability.FrameSize.Large.bits = ok 21#u64 := rfl

theorem rich_sraA_large_frame (ptr : U64) (r1 r2 : U64) (d1 d2 m1 m2 e1 e2 : Bool) (a1 a2 v1 v2 : U64)
    (hno : ptr.val + 2097151 < 2 ^ 64) :
    sraA (.Frame ptr .Large r1 d1 m1 e1 a1 v1) (.Frame ptr .Large r2 d2 m2 e2 a2 v2) = true := by
  apply sraA_of_eq
  unfold objects.same_region_as
  dsimp only
  simp only [frame_large_bits, mskA_eq 21#u64, lift, bind_ok, le_refl, ↓reduceIte, ge_iff_le]
  have hm : (mskA 21#u64).val = 2097151 := by rw [mskA_val (by decide)]; decide
  have hle : ptr ≤ wa ptr (mskA 21#u64) := by
    change ptr.val ≤ (ptr.val + (mskA 21#u64).val) % 2 ^ 64
    rw [hm, Nat.mod_eq_of_lt hno]; omega
  simp [hle]

theorem rich_sraA_ut_self (p b i : U64) (d : Bool) (hb : b.val < 64)
    (hno : p.val + (2 ^ b.val - 1) < 2 ^ 64) :
    sraA (.Untyped p b i d) (.Untyped p b i d) = true := by
  rw [sraA_ut]
  have hp : physA (.Untyped p b i d) = true := by
    have h := physA_eq (.Untyped p b i d); simp only [objects.cap_is_physical] at h; exact (okinj h).symm
  have hptr : ptrA (.Untyped p b i d) = p := by
    have h := ptrA_eq (.Untyped p b i d); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  have hsz : sizeA (.Untyped p b i d) = b := by
    have h := sizeA_eq (.Untyped p b i d); simp only [objects.cap_size_bits] at h; exact (okinj h).symm
  have hm := mskA_val hb
  have hle : p ≤ wa p (mskA b) := by
    change p.val ≤ (p.val + (mskA b).val) % 2 ^ 64
    rw [hm, Nat.mod_eq_of_lt hno]; omega
  simp [hp, hptr, hsz, hle]

theorem newC_self_sra {k : Nat} (hk : k < 5) : sraA (newC k) (newC k) = true := by
  interval_cases k
  · have e : newC 0 = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 := rfl
    rw [e]; apply sraA_of_eq; simp [objects.same_region_as]
  · have e : newC 1 = .HighVSpace (bwv HWn) true 3#u64 := rfl
    rw [e]; apply sraA_of_eq; simp [objects.same_region_as]
  · have e : newC 2 = .PageTable (bwv T2n) true 2#u64 0#u64 := rfl
    rw [e]; apply sraA_of_eq; simp [objects.same_region_as]
  · have e : newC 3 = .PageTable (bwv UPn) false 0#u64 0#u64 := rfl
    rw [e]; apply sraA_of_eq; simp [objects.same_region_as]
  · have e : newC 4 = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := rfl
    rw [e]
    exact rich_sraA_large_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [bwv_val (by norm_num)]; norm_num)

theorem vcC_self_sra (k : Nat) : sraA (vcC k) (vcC k) = true := by
  unfold vcC; split_ifs <;> (apply sraA_of_eq; simp [objects.same_region_as])

theorem devC_self_sra : sraA devC devC = true := by
  unfold devC
  exact rich_sraA_ut_self _ _ _ _ (by decide) (by rw [bwv_val (by norm_num)]; norm_num)

theorem tvC_self_sra : sraA tvC tvC = true := by
  unfold tvC; apply sraA_of_eq; simp [objects.same_region_as]

theorem tvC_no_irq (j : U64) : tvC ≠ .IrqHandler j := by
  unfold tvC; intro e; cases e

theorem newC_no_irq (k : Nat) (j : U64) : newC k ≠ .IrqHandler j := by
  unfold newC; split_ifs <;> intro e <;> cases e

theorem vcC_no_irq (k : Nat) (j : U64) : vcC k ≠ .IrqHandler j := by
  unfold vcC; split_ifs <;> intro e <;> cases e

theorem devC_no_irq (j : U64) : devC ≠ .IrqHandler j := by
  unfold devC; intro e; cases e

theorem rcapOf_new_self {nc i : Nat} (h53 : 53 + nc ≤ i) (hi : i ∈ richSingle nc) :
    sraA (rcapOf nc i) (rcapOf nc i) = true := by
  rcases rcapOf_new h53 hi with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e
  · rw [e]; exact newC_self_sra hk
  · rw [e]; exact vcC_self_sra k
  · rw [e]; exact devC_self_sra
  · rw [e]; exact tvC_self_sra

theorem rcapOf_new_no_irq {nc i : Nat} (h53 : 53 + nc ≤ i) (hi : i ∈ richSingle nc) (j : U64) :
    rcapOf nc i ≠ .IrqHandler j := by
  rcases rcapOf_new h53 hi with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e
  · rw [e]; exact newC_no_irq k j
  · rw [e]; exact vcC_no_irq k j
  · rw [e]; exact devC_no_irq j
  · rw [e]; exact tvC_no_irq j

/-! ## `MdbInvA`, `IrqRunA`, `HandlersActiveA` -/

/-- **A new single: `NEXT = 0` and revocable.** -/
theorem rich_single_new (P : BootLay1 kb ib nc) {i : Nat} (hi : i ∈ richSingle nc) (h53 : 53 + nc ≤ i) :
    NxA bst SR (rs i) = 0#u64 ∧ revP1 bst SR (rs i) = true :=
  ⟨nx_of_flag (rich_w24_new P hi h53), rev_of_flag (rich_w24_new P hi h53)⟩

theorem rich_mdbInvA (P : BootLay1 kb ib nc) : MdbInvA bst (richG nc) w1Par SR := by
  have hnc := P.w0.nc128
  have I1 := w1_mdbInvA (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have hLk := w1_mdbLk (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  have descOld : ∀ {x y : U64}, Fl4Proofs.P3.Mdb.Desc w1Par y x → OldSl nc x ∧ OldSl nc y := by
    intro x y h
    rcases w1Par_desc_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨2, by omega, rfl⟩, Or.inr ⟨0#u64, by simp, rfl⟩⟩
    · exact ⟨Or.inl ⟨3, by omega, rfl⟩, Or.inr ⟨1#u64, by simp, rfl⟩⟩
    · exact ⟨Or.inl ⟨10, by omega, rfl⟩, Or.inr ⟨2#u64, by simp, rfl⟩⟩
  refine ⟨fun c p h => ?_, fun x y h => ?_, fun y hy hn x hx hnd => ?_, fun ch hch => ?_,
    fun y hy hn hb hsr hb1 hb2 => ?_, fun x hx hu => ?_, fun x hx hz => ?_⟩
  · -- orig
    have hp : OldSl nc p := by
      rcases w1Par_some_iff.1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact Or.inl ⟨_, by omega, rfl⟩
    exact (old_rev P hp).trans (I1.orig c p h)
  · -- desc
    obtain ⟨hx, hy⟩ := descOld h
    exact (old_pm P hx hy).trans (I1.desc x y h)
  · -- after
    rcases richG_split hy with hy1 | ⟨i, h53, hi, rfl⟩
    · have hyO := w1G_old hy1
      rw [old_nx P hyO] at hn hnd ⊢
      have hnO : OldSl nc (NxA bst S1 y) := w1G_old (hLk.next_memA hy1 hn)
      have hxO : OldSl nc x := by
        rcases hx with rfl | hx
        · exact hyO
        · exact (descOld hx).1
      rw [old_pm P hxO hnO]
      exact I1.after y hy1 hn x hx hnd
    · exact absurd (rich_single_new P hi h53).1 hn
  · exact richG_len ch hch |> fun hl => by
      rcases ch with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
      · trivial
      · exact ⟨trivial, trivial⟩
      · simp [Fl4Proofs.P3.Mdb.ChunkL, Fl4Proofs.P3.Mdb.CA]
      · simp at hl
  · -- badges
    rcases richG_split hy with hy1 | ⟨i, h53, hi, rfl⟩
    · have hyO := w1G_old hy1
      rw [old_nx P hyO] at hn hsr hb1 hb2 ⊢
      have hnO : OldSl nc (NxA bst S1 y) := w1G_old (hLk.next_memA hy1 hn)
      rw [old_cap P hyO] at hb hb1
      rw [old_cap P hnO] at hb1 hb2
      rw [old_sr P hyO hnO] at hsr
      rw [old_fb P hnO]
      exact I1.badges y hy1 hn hb hsr hb1 hb2
    · exact absurd (rich_single_new P hi h53).1 hn
  · -- utrev
    rcases richG_split hx with hx1 | ⟨i, h53, hi, rfl⟩
    · have hxO := w1G_old hx1
      rw [old_cap P hxO] at hu
      rw [old_rev P hxO]
      exact I1.utrev x hx1 hu
    · exact (rich_single_new P hi h53).2
  · -- self
    rcases richG_split hx with hx1 | ⟨i, h53, hi, rfl⟩
    · have hxO := w1G_old hx1
      rw [old_cap P hxO] at hz
      rw [old_sr P hxO hxO]
      exact I1.self x hx1 hz
    · unfold srMA
      rw [rich_cap_rs P (by have := richSingle_mem.1 hi; omega)]
      exact rcapOf_new_self h53 hi

theorem rich_no_irq (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ (richG nc).flatten) (j : U64) :
    capA bst SR y ≠ .IrqHandler j := by
  have hnc := P.w0.nc128
  have hLk := w1_mdbLk (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
  rcases richG_split hy with h | ⟨i, h53, hi, rfl⟩
  · rw [old_cap P (w1G_old h)]
    exact w1_no_irq P ((hLk.members y).1 h).1 j
  · rw [rich_cap_rs P (by have := richSingle_mem.1 hi; omega)]
    exact rcapOf_new_no_irq h53 hi j

theorem rich_irqRunA (P : BootLay1 kb ib nc) : Fl4ProofsA64.P1.W7.R.ST.IrqRunA bst (richG nc) SR :=
  Fl4ProofsA64.P1.W7.R.ST.IrqRunA.of_no_irq fun y hy i => rich_no_irq P hy i

theorem rich_handlersActiveA (P : BootLay1 kb ib nc) : Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA bst (richG nc) SR :=
  Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA.of_no_irq fun y hy i => rich_no_irq P hy i

/-! ## The slots of `richThA` -/

theorem w1Th_hi (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64}
    (h : S2n ≤ p.val) : w1ThA kb ib nc p = none := by
  cases h' : w1ThA kb ib nc p with
  | none => rfl
  | some k =>
    exfalso
    rcases w1ThA_cases h' with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | hb
    · have := congrArg UScalar.val e; rw [vRR] at this; omega
    · have := congrArg UScalar.val e; rw [vRT] at this; omega
    · unfold FrPg at e; omega
    · have hkb := P.kbR
      have hib := P.ibR
      rcases bootTh_loc hL hK hb with ⟨c, hc, -, hv, -, -⟩ | ⟨-, i, hi, hv, -, -⟩ <;> omega

theorem rich_tv_slot (i : U64) (hi : i.val < 7) :
    slotAddrA (specPtr (bwv TVn)) (BitVec.ofNat 64 i.val) = slotIdx (bwv TVn) i := by
  apply UScalar.eq_of_val_eq
  rw [slotAddrA_valN (by rw [vTV]; omega), slotIdx_val (by rw [vTV]; norm_num) hi, vTV]
  omega

theorem w1Th_lt (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64} {k : ObjKindA}
    (h : w1ThA kb ib nc p = some k) : p.val < S2n := by
  by_contra hc
  rw [w1Th_hi hL hK P (by omega)] at h
  cases h

theorem richTh_old (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64} {k : ObjKindA}
    (h : w1ThA kb ib nc p = some k) : richThA kb ib nc p = some k := by
  have hlt := w1Th_lt hL hK P h
  unfold richThA
  rw [if_neg (fun e => by rw [e, vTV] at hlt; omega),
    if_neg (fun e => by rcases e with e | e <;> (rw [e] at hlt; first | (rw [vVR] at hlt; omega) | (rw [vVB] at hlt; omega)))]
  exact w1vTh_old hL hK P h

/-- **A slot of `richThA` is a slot of `richOS`.** -/
theorem rich_isSlot (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {y : U64}
    (hy : IsSlotA (richThA kb ib nc) y) : y ∈ richOS kb ib nc := by
  obtain ⟨p, ⟨n, hn, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · by_cases e1 : p = bwv TVn
    · subst e1; rw [richTh_tv] at hn; cases hn
    by_cases e2 : p = bwv VRn ∨ p = bwv VBn
    · unfold richThA at hn; rw [if_neg e1, if_pos e2] at hn; cases hn
    · unfold richThA at hn; rw [if_neg e1, if_neg e2] at hn
      exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inl ⟨n, hn, i, hi, rfl⟩⟩)
  · by_cases e1 : p = bwv TVn
    · subst e1
      have hi7 : i < 7 := by unfold tcbSlotsA at hi; omega
      have hv : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := lit_val (by omega)
      refine Or.inr ⟨⟨BitVec.ofNat 64 i⟩, by omega, ?_⟩
      rw [← rich_tv_slot ⟨BitVec.ofNat 64 i⟩ (by omega), hv]
    by_cases e2 : p = bwv VRn ∨ p = bwv VBn
    · unfold richThA at ht; rw [if_neg e1, if_pos e2] at ht; cases ht
    · unfold richThA at ht; rw [if_neg e1, if_neg e2] at ht
      exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inr ⟨ht, i, hi, rfl⟩⟩)

/-- **Every slot of `richOS` is a slot of `richThA`.** -/
theorem rich_slot_of (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {y : U64}
    (hy : y ∈ richOS kb ib nc) : IsSlotA (richThA kb ib nc) y := by
  rcases hy with hy | ⟨i, hi, rfl⟩
  · have hy' : IsSlotA (w1ThA kb ib nc) y := by rw [← w1OS_eqA hL hK P] at hy; exact hy
    obtain ⟨p, ⟨n, hn, i, hi, e⟩ | ⟨ht, i, hi, e⟩⟩ := hy'
    · exact ⟨p, Or.inl ⟨n, richTh_old hL hK P hn, i, hi, e⟩⟩
    · exact ⟨p, Or.inr ⟨richTh_old hL hK P ht, i, hi, e⟩⟩
  · exact ⟨bwv TVn, Or.inr ⟨richTh_tv, i.val, by unfold tcbSlotsA; omega, (rich_tv_slot i hi).symm⟩⟩

/-- **`J5A` at `w1r`** (module docstring). -/
theorem rich_J5A (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {H : Heap}
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J5A bst (richZA kb ib nc) H (richOS kb ib nc) SR σ m :=
  ⟨⟨rich_mdbInvA P, rich_irqRunA P, rich_handlersActiveA P⟩, fun y hy => rich_isSlot hL hK P hy,
    fun y hy hn => absurd (rich_slot_of hL hK P hy) hn⟩

end g6

end

end Fl4ProofsA64.P3.Wit
