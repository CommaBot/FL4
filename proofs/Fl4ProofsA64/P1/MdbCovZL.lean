/-
P1 (aarch64, gen 66): **`CoverZ` through the deletion loops** (ruling of 2026-11-28 08:54Z, item 1): the `LoopME`
instance for `CoverZ` (QueueZombieQ's gen 65 field with the end facts), so `CoverZ` (hence `CoverA`, `CoverZ.toA`)
holds through gen 41's exposed deletion and gen 39's deferred deletion.

`CovZ` is MdbCovZ's (gen 66: a container cap only, `CtA`, l4v `cte_refs`). Per obligation:

* **`fin`** — **`finCZ`**: every `OS` cap but the IRQ-node slots is kept (`finXQG`'s `OKA`), and an IRQ-node slot
  holds a notification or `Null` (`IrqN`), no cover, so **`CoverZ.oka`**. The remainder (objects.rs
  `finalise_cap_object`): a final `CNode p r` becomes `Zombie p r (2 ^ r)` (**`fin_cnode.zx`**), a final `Thread p`
  `Zombie p 65 7` (`fin_thread.rem`), a `Zombie` itself; each covers what the cap covered (**`CovZ.cn_z`**,
  **`CovZ.th_z`**), so the slot is ready (**`ZrC`**). A removable remainder (cdt.rs `cap_removable`): `Null` from a
  non-final `CNode` / `Thread` cap — `is_final_capability` found a `PREV` / `NEXT` neighbour `same_object_as` it
  (**`nonfinal_nb`**), the same CNode / thread (**`so_cn_inv`**, **`so_th_inv`**), covering the same slots — or from a
  non-container cap (covers nothing); a count-0 `Zombie` covers nothing; a count-1 `Zombie` based at the slot covers
  only the slot itself (`OSOK.disj`). Hence **`EmC`**: no other non-null slot loses its last cover when the slot is
  emptied.
* **`setz`** — **`obj.Slot.set_cap.covZ`** (from `ZrC`); **`setd`** — **`obj.Slot.set_cap.covZd`**: the decrement
  `Zombie p t n → Zombie p t (n − 1)` drops only the band `[p + 32 (n − 1), p + 32 n)`, which holds no `OS` slot but
  the end slot `slotIdx p (n − 1)` (**`band`**); that slot is null or holds a cyclic `Zombie` based at itself with
  count ≥ 2 (`EndE`, `rem_zf`), which covers itself (**`CovZ.zbase`**: a decoded `Zombie`'s type is below 256 and its
  range does not wrap, `UtInvA.reg`); the decremented slot itself is not the end slot (else count 1, removable).
* **`swap`** — `cdt.cap_swap_for_delete.covR` at `CovZ`: the `Zombie p t n` (n > 0) in the second slot covers its
  base `p` (`CovZ.zbase`); **`pre`** — `OSKeep`; **`emp`** — **`CoverZ.emptied`** from `EmC` and
  `cdt.empty_slot.capsJ`.

**`LoopMZ.covZ`**: `CoverZ` added to any `LoopMZ` field whose invariant gives `MdbST` (the `Em` / `Zr` of the
result: `EmC` / the field's `Zr` ∧ `ZrC`).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbCovZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Caps and coverage -/

theorem capA_okZ {s : S} {x : U64} {c : capability.Cap} (h : obj.Slot.cap st x s = ok c) : capA st s x = c :=
  okinj ((capA_eq s x).symm.trans h)

theorem physA_zombie (p t n : U64) : physA (.Zombie p t n) = true := by
  have h := physA_eq (.Zombie p t n); simp only [objects.cap_is_physical] at h; exact (okinj h).symm

theorem physA_thread (p : U64) : physA (.Thread p) = true := by
  have h := physA_eq (.Thread p); simp only [objects.cap_is_physical] at h; exact (okinj h).symm

theorem sizeA_thread (p : U64) : sizeA (.Thread p) = fl4_abi.consts.bits.TCB := by
  have h := sizeA_eq (.Thread p); simp only [objects.cap_size_bits] at h; exact (okinj h).symm

theorem sizeA_zombieT (p t n : U64) (ht : t ≠ capability.ZOMBIE_TCB) :
    sizeA (.Zombie p t n) = wa t fl4_abi.consts.bits.SLOT := by
  have h := sizeA_eq (.Zombie p t n); simp only [objects.cap_size_bits, if_neg ht] at h; exact (okinj h).symm

theorem sizeA_zombie65 (p n : U64) : sizeA (.Zombie p capability.ZOMBIE_TCB n) = fl4_abi.consts.bits.TCB := by
  have h := sizeA_eq (.Zombie p capability.ZOMBIE_TCB n)
  simp only [objects.cap_size_bits, if_pos (rfl : capability.ZOMBIE_TCB = capability.ZOMBIE_TCB)] at h
  exact (okinj h).symm

/-- Coverage depends only on the physical / untyped bits, base and size. -/
theorem CovBy.same {c d : capability.Cap} (hp : physA d = physA c) (hu : isUtA d = isUtA c) (hb : ptrA d = ptrA c)
    (hs : sizeA d = sizeA c) {y : U64} (h : CovBy c y) : CovBy d y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [hp]; exact h1, by rw [hu]; exact h2, ?_, ?_⟩
  · unfold baseA at h3 ⊢; rw [hb]; exact h3
  · unfold topA at h4 ⊢; rw [hb, hs]; exact h4

/-- A covering cap is no notification and not `Null` (so no IRQ-node slot's cap covers anything). -/
theorem CovZ.nirq {c : capability.Cap} {y : U64} (h : CovZ c y) : ¬ IrqNt c := by
  rintro (⟨_, _, _, _, rfl⟩ | rfl)
  · rcases h.2.2 with ⟨_, _, _, _, e⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e
  · exact CovZ.null y h

/-- The five shapes of a cap for the deletion. -/
theorem cap_cls (c : capability.Cap) : (∃ p r g b, c = .CNode p r g b) ∨ (∃ p, c = .Thread p) ∨
    (∃ p t n, c = .Zombie p t n) ∨ c = .Null ∨ (c ≠ .Null ∧ ∀ y, ¬ CovZ c y) := by
  cases c
  all_goals first
    | exact Or.inl ⟨_, _, _, _, rfl⟩
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun e => (by cases e), fun y h => by
        rcases h.2.2 with ⟨_, _, _, _, e⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e⟩)))

/-- Two `OS` slots less than a slot apart are one. -/
theorem near_eq (hO : OSOK T Ω Sg OS) {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS) (h1 : x.val ≤ y.val)
    (h2 : y.val < x.val + 32) : y = x := by
  by_contra hne
  rcases hO.disj x hx y hy (Ne.symm hne) with h | h <;> omega

theorem baseA_zombie {p t n y : U64} (h : CovZ (.Zombie p t n) y) : p.val ≤ y.val := by
  have := h.1.2.2.1; unfold baseA at this; rwa [ptrA_zombie] at this

/-- A CNode cap's coverage below its `2 ^ radix` slots. -/
theorem zidx_cn {p r g b n y : U64} (hr : r.val < 64) (hn : n.val = 2 ^ r.val)
    (h : y.val + 31 ≤ topA (.CNode p r g b)) : y.val < p.val + 32 * n.val := by
  have hy : y.val < 2 ^ 64 := by have := y.hBounds; simpa [U64.size_def, U64.numBits] using this
  have h32 : 32 * n.val = 2 ^ (r.val + 5) := by rw [hn, pow_add]; ring
  rw [h32]
  by_cases h5 : r.val + 5 < 64
  · have hs : (wa r fl4_abi.consts.bits.SLOT).val = r.val + 5 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, fl4_abi.consts.bits.SLOT]; omega
    unfold topA at h
    rw [ptrA_cnode, sizeA_cnode, wa_val, mskA_val (by rw [hs]; exact h5), hs] at h
    have := Nat.mod_le (p.val + (2 ^ (r.val + 5) - 1)) (2 ^ 64)
    have : 1 ≤ 2 ^ (r.val + 5) := Nat.one_le_two_pow
    omega
  · have : 2 ^ 64 ≤ 2 ^ (r.val + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **A final CNode cap's remainder covers what the cap covered** (module docstring). -/
theorem CovZ.cn_z {p r g b n y : U64} (hr : r.val < 64) (hn : n.val = 2 ^ r.val)
    (h : CovZ (.CNode p r g b) y) : CovZ (.Zombie p r n) y := by
  have hne : r ≠ capability.ZOMBIE_TCB := fun e => by
    have := congrArg UScalar.val e; simp [capability.ZOMBIE_TCB] at this; omega
  refine ⟨CovBy.same (c := .CNode p r g b) (d := .Zombie p r n) (by simp only [physA_zombie, physA_cnode]) rfl
    (by simp only [ptrA_zombie, ptrA_cnode]) (by simp only [sizeA_zombieT p r n hne, sizeA_cnode]) h.1, fun p' t' n' e => ?_, Or.inr (Or.inr ⟨p, r, n, rfl⟩)⟩
  cases e
  exact zidx_cn hr hn h.1.2.2.2

/-- **A final thread cap's remainder covers what the cap covered** (its 7 slots, `CtA`). -/
theorem CovZ.th_z {p y : U64} (h : CovZ (.Thread p) y) : CovZ (.Zombie p capability.ZOMBIE_TCB 7#u64) y := by
  refine ⟨CovBy.same (c := .Thread p) (d := .Zombie p capability.ZOMBIE_TCB 7#u64)
    (by simp only [physA_zombie, physA_thread]) rfl (by simp only [ptrA_zombie, ptrA_thread])
    (by simp only [sizeA_zombie65, sizeA_thread]) h.1, fun p' t' n' e => ?_, Or.inr (Or.inr ⟨_, _, _, rfl⟩)⟩
  cases e
  rcases h.2.2 with ⟨_, _, _, _, e⟩ | ⟨q, e, hq⟩ | ⟨_, _, _, e⟩
  · cases e
  · cases e; rw [show (7#u64 : U64).val = 7 from rfl]; omega
  · cases e

/-- Two CNode caps of one base and radix cover the same slots. -/
theorem CovZ.cn_eq {p r g b g' b' y : U64} (h : CovZ (.CNode p r g b) y) : CovZ (.CNode p r g' b') y :=
  ⟨CovBy.same (c := .CNode p r g b) (d := .CNode p r g' b') (by simp only [physA_cnode]) rfl
    (by simp only [ptrA_cnode]) (by simp only [sizeA_cnode]) h.1, fun _ _ _ e => (by cases e), Or.inl ⟨_, _, _, _, rfl⟩⟩

/-- A mask of at least 5 bits, for a decoded `Zombie`'s size. -/
theorem msk_zombie {p t n : U64} (ht : t.val < 256) : 31 ≤ (mskA (sizeA (.Zombie p t n))).val := by
  by_cases h65 : t = capability.ZOMBIE_TCB
  · subst h65
    rw [sizeA_zombie65, mskA_val (by simp [fl4_abi.consts.bits.TCB])]
    simp [fl4_abi.consts.bits.TCB]
  · rw [sizeA_zombieT p t n h65]
    have hs : (wa t fl4_abi.consts.bits.SLOT).val = t.val + 5 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, fl4_abi.consts.bits.SLOT]; omega
    by_cases h64 : t.val + 5 < 64
    · rw [mskA_val (by rw [hs]; exact h64), hs]
      have : 2 ^ 5 ≤ 2 ^ (t.val + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hge : wa t fl4_abi.consts.bits.SLOT ≥ 64#u64 := by
        show (64#u64 : U64).val ≤ (wa t fl4_abi.consts.bits.SLOT).val
        rw [hs]; simp; omega
      have hm : mskA (wa t fl4_abi.consts.bits.SLOT) = core.num.U64.MAX := by
        have h := mskA_eq (wa t fl4_abi.consts.bits.SLOT)
        unfold objects.mask at h; rw [if_pos hge] at h; exact (okinj h).symm
      have hmv : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
      rw [hm, hmv]; omega

/-- **A `Zombie` of positive count covers its base slot** (module docstring): its type below 256 (decoded), its range
not wrapping (`UtInvA.reg`). -/
theorem CovZ.zbase {p t n : U64} (ht : t.val < 256) (hn : 0 < n.val) (hfit : p.val + 32 ≤ 2 ^ 64)
    (hreg : baseA (.Zombie p t n) ≤ topA (.Zombie p t n)) : CovZ (.Zombie p t n) p := by
  refine ⟨⟨physA_zombie p t n, rfl, by unfold baseA; rw [ptrA_zombie], ?_⟩, fun p' t' n' e => ?_,
    Or.inr (Or.inr ⟨p, t, n, rfl⟩)⟩
  · have hm := msk_zombie (p := p) (n := n) ht
    have hmb : (mskA (sizeA (.Zombie p t n))).val < 2 ^ 64 := by
      have := (mskA (sizeA (.Zombie p t n))).hBounds; simpa [U64.size_def, U64.numBits] using this
    unfold baseA at hreg; unfold topA at hreg ⊢
    rw [ptrA_zombie] at hreg ⊢; rw [wa_val] at hreg ⊢
    by_cases hlt : p.val + (mskA (sizeA (.Zombie p t n))).val < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · exfalso
      have e : (p.val + (mskA (sizeA (.Zombie p t n))).val) % 2 ^ 64 =
          p.val + (mskA (sizeA (.Zombie p t n))).val - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e] at hreg; omega
  · cases e; omega

/-! ## Removability and finality -/

theorem rem_z {p t n x : U64} (h : cdt.cap_removable (.Zombie p t n) x = ok true) :
    n = 0#u64 ∨ (n = 1#u64 ∧ x = p) := by
  simp only [cdt.cap_removable] at h
  by_cases h0 : n = 0#u64
  · exact Or.inl h0
  · rw [if_neg h0] at h
    by_cases h1 : n = 1#u64
    · rw [if_pos h1] at h; exact Or.inr ⟨h1, of_decide_eq_true (okinj h)⟩
    · rw [if_neg h1] at h; exact absurd (okinj h) Bool.false_ne_true

/-- A cyclic `Zombie` is not removable: its count is at least 2. -/
theorem rem_zf {p t n : U64} (h : cdt.cap_removable (.Zombie p t n) p = ok false) : 2 ≤ n.val := by
  simp only [cdt.cap_removable] at h
  by_cases h0 : n = 0#u64
  · rw [if_pos h0] at h; exact absurd (okinj h) (by decide)
  · rw [if_neg h0] at h
    by_cases h1 : n = 1#u64
    · rw [if_pos h1] at h; exact absurd (okinj h) (by simp)
    · have a0 : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      have a1 : n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
      omega

/-- `is_final_capability` answers `true` when neither neighbour is `same_object_as` the cap. -/
theorem is_final.true_of {s : S} {x : U64} {c : capability.Cap}
    (hP : L.mem s (wa x 16#u64) = 0#u64 ∨ objects.same_object_as (capA st s (L.mem s (wa x 16#u64))) c = ok false)
    (hN : NxA st s x = 0#u64 ∨ objects.same_object_as c (capA st s (NxA st s x)) = ok false) :
    cdt.is_final_capability_with_cap st s x c = ok true := by
  unfold cdt.is_final_capability_with_cap
  by_cases hp0 : L.mem s (wa x 16#u64) = 0#u64 <;> by_cases hn0 : NxA st s x = 0#u64
  · simp [slot_prev_eq, obj.Slot.is_null, hp0, next_eq, hn0]
  · have hn' := hN.resolve_left hn0
    simp [slot_prev_eq, obj.Slot.is_null, hp0, next_eq, hn0, capA_eq, hn']
  · have hp' := hP.resolve_left hp0
    simp [slot_prev_eq, obj.Slot.is_null, hp0, capA_eq, hp', next_eq, hn0]
  · have hp' := hP.resolve_left hp0
    have hn' := hN.resolve_left hn0
    simp [slot_prev_eq, obj.Slot.is_null, hp0, capA_eq, hp', next_eq, hn0, hn']

/-- **A non-final cap has a `same_object_as` neighbour** (module docstring). -/
theorem nonfinal_nb (h0 : ∀ y ∈ OS, y ≠ 0#u64) {G : List (List U64)} {s : S} (hM : MdbLk st OS G s) {x : U64}
    {c : capability.Cap} (hx : x ∈ OS) (hcx : capA st s x = c) (hc0 : c ≠ .Null)
    (hf : cdt.is_final_capability_with_cap st s x c = ok false) :
    ∃ b ∈ OS, b ≠ x ∧
      (objects.same_object_as (capA st s b) c = ok true ∨ objects.same_object_as c (capA st s b) = ok true) := by
  have F := hM.lkF h0
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have hxG : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; exact hc0⟩
  by_contra hne
  push_neg at hne
  have hP : L.mem s (wa x 16#u64) = 0#u64 ∨
      objects.same_object_as (capA st s (L.mem s (wa x 16#u64))) c = ok false := by
    by_cases hp0 : L.mem s (wa x 16#u64) = 0#u64
    · exact Or.inl hp0
    · obtain ⟨q, hq⟩ := so_total (capA st s (L.mem s (wa x 16#u64))) c
      cases q
      · exact Or.inr hq
      · exact absurd hq (hne _ (inOS _ (F.pvm x hxG hp0)) (F.pvne x hxG)).1
  have hN : NxA st s x = 0#u64 ∨ objects.same_object_as c (capA st s (NxA st s x)) = ok false := by
    by_cases hn0 : NxA st s x = 0#u64
    · exact Or.inl hn0
    · obtain ⟨q, hq⟩ := so_total c (capA st s (NxA st s x))
      cases q
      · exact Or.inr hq
      · exact absurd hq (hne _ (inOS _ (F.nxm x hxG hn0)) (F.nxne x hxG)).2
  exact Bool.false_ne_true (okinj (hf.symm.trans (is_final.true_of hP hN)))

/-- A cap `same_object_as` a CNode cap is a CNode cap of the same base and radix. -/
theorem so_cn_inv {p r g b : U64} {d : capability.Cap}
    (h : objects.same_object_as d (.CNode p r g b) = ok true ∨ objects.same_object_as (.CNode p r g b) d = ok true) :
    ∃ g' b', d = .CNode p r g' b' := by
  by_contra hne
  have key : objects.same_object_as d (.CNode p r g b) = ok false ∧
      objects.same_object_as (.CNode p r g b) d = ok false := by
    cases d
    case CNode p' r' g' b' =>
      by_cases e1 : p' = p
      · have e2 : r' ≠ r := fun e2 => hne ⟨g', b', by rw [e1, e2]⟩
        subst e1
        simp [objects.same_object_as, objects.same_region_as, e2, Ne.symm e2]
      · simp [objects.same_object_as, objects.same_region_as, e1, Ne.symm e1]
    all_goals simp [objects.same_object_as, objects.same_region_as]
  rcases h with h | h
  · exact Bool.false_ne_true (okinj (key.1.symm.trans h))
  · exact Bool.false_ne_true (okinj (key.2.symm.trans h))

/-- A cap `same_object_as` a thread cap is the same thread cap. -/
theorem so_th_inv {p : U64} {d : capability.Cap}
    (h : objects.same_object_as d (.Thread p) = ok true ∨ objects.same_object_as (.Thread p) d = ok true) :
    d = .Thread p := by
  by_contra hne
  have key : objects.same_object_as d (.Thread p) = ok false ∧
      objects.same_object_as (.Thread p) d = ok false := by
    cases d
    case Thread p' =>
      have e1 : p' ≠ p := fun e1 => hne (by rw [e1])
      simp [objects.same_object_as, objects.same_region_as, e1, Ne.symm e1]
    all_goals simp [objects.same_object_as, objects.same_region_as]
  rcases h with h | h
  · exact Bool.false_ne_true (okinj (key.1.symm.trans h))
  · exact Bool.false_ne_true (okinj (key.2.symm.trans h))

/-- **A final CNode cap's remainder, exactly**: `Zombie p r (2 ^ (r mod 64))`, no store write. -/
theorem fin_cnode.zx {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (p r g b : U64) :
    ∃ n : U64, n.val = 2 ^ (r.val % 64) ∧
      objects.finalise_cap st ar s a (.CNode p r g b) true false = ok ((.Zombie p r n, .Null), s, a) := by
  have h63 : (r &&& 63#u64).val = r.val % 64 := by
    simp [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod r.val 6
  have hl : (r &&& 63#u64).val < 64 := by rw [h63]; omega
  obtain ⟨n, hn, hv⟩ := spec_exists_u (shl1_val hl)
  have e63 : (r &&& 63#u64 &&& 63#u64) = r &&& 63#u64 := UScalar.eq_of_val_eq (and63_of_lt hl)
  rw [e63] at hn
  refine ⟨n, by rw [hv, h63], ?_⟩
  simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok, ↓reduceIte, lift]
  rw [hn]
  first
  | (simp only [bind_ok]; done)
  | (simp only [bind_ok]; rfl)
  | simp

/-! ## The slot facts for the field -/

/-- **The slot ready for a `Zombie p t n` write, for `CoverZ`** (module docstring): the written cap (its type kept to 8
bits) covers every other non-null slot the slot's cap covers, and the slot itself has a cover after the write. -/
def ZrC (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (x p t n : U64) : Prop :=
  (∀ y ∈ OS, y ≠ x → capA st s y ≠ .Null → CovZ (capA st s x) y → CovZ (.Zombie p (t &&& 255#u64) n) y) ∧
    ((∃ z ∈ OS, z ≠ x ∧ CovZ (capA st s z) x) ∨ CovZ (.Zombie p (t &&& 255#u64) n) x)

/-- **The slot may be emptied, for `CoverZ`** (module docstring; `cdt.empty_slot.covR`'s `hlast`). -/
def EmC (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (x : U64) : Prop :=
  ∀ y ∈ OS, y ≠ x → capA st s y ≠ .Null → CovZ (capA st s x) y → ∃ z ∈ OS, z ≠ x ∧ CovZ (capA st s z) y

/-- `ZrC` from the remainder covering what the slot's cap covers. -/
theorem ZrC.of_tr {s : S} (h : CoverZ st OS s) {x p t n : U64} (hx : x ∈ OS) (hI : ¬ IslN (L.ksb s) x)
    (hn : capA st s x ≠ .Null)
    (htr : ∀ y, CovZ (capA st s x) y → CovZ (.Zombie p (t &&& 255#u64) n) y) : ZrC st OS s x p t n := by
  refine ⟨fun y _ _ _ hc => htr y hc, ?_⟩
  obtain ⟨z, hz, hc⟩ := h x hx hI hn
  by_cases e : z = x
  · subst e; exact Or.inr (htr _ hc)
  · exact Or.inl ⟨z, hz, e, hc⟩

/-- (gen 117) **A slot holding no notification and no `Null` is no IRQ-node slot** (`IrqN`). -/
theorem not_islN_of_irqN {kb : U64} {s : S} (hN : IrqN st kb s) {x : U64} (hn : ¬ IrqNt (capA st s x)) :
    ¬ IslN kb x := by
  rintro ⟨i, hi, rfl⟩; exact hn (hN i hi _ (capA_eq s _))

/-- An `OKA` step keeps a cap that is no notification and not `Null`. -/
theorem oka_keepN {kb : U64} {s s' : S} (hN : IrqN st kb s) (k : OKA st OS kb s s') {z : U64} (hz : z ∈ OS)
    (hn : ¬ IrqNt (capA st s z)) : capA st s' z = capA st s z := by
  rcases k z hz with e | ⟨⟨i, hi, rfl⟩, -⟩
  · exact capA_okZ (e.trans (capA_eq s _))
  · exact absurd (hN i hi _ (capA_eq s _)) hn

theorem oka_x {kb : U64} {s s' : S} (k : OKA st OS kb s s') {x : U64} (hx : x ∈ OS) :
    capA st s' x = capA st s x ∨ capA st s' x = .Null := by
  rcases k x hx with e | ⟨-, e⟩
  · exact Or.inl (capA_okZ (e.trans (capA_eq s x)))
  · exact Or.inr (capA_okZ e)

/-- **`CoverZ` along an `OKA` step** (module docstring). -/
theorem CoverZ.oka {kb : U64} {s s' : S} (h : CoverZ st OS s) (hN : IrqN st kb s) (k : OKA st OS kb s s')
    (hks : L.ksb s' = L.ksb s) : CoverZ st OS s' :=
  CoverR.step (R := CovZ) h hks (fun z hz ⟨_, hr⟩ => ⟨z, hz, oka_keepN hN k hz hr.nirq⟩) fun y hy _ hn => Or.inl (by
    rcases oka_x k hy with e | e
    · rw [← e]; exact hn
    · exact absurd e hn)

/-- **`CoverZ` after emptying a slot that may be emptied** (`EmC`). -/
theorem CoverZ.emptied {s s' : S} {x : U64} (h : CoverZ st OS s) (he : EmC st OS s x)
    (hcr : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) (hx0 : capA st s' x = .Null)
    (hks : L.ksb s' = L.ksb s) : CoverZ st OS s' := by
  intro y hy hI hn
  have hyx : y ≠ x := fun e => by rw [e, hx0] at hn; exact hn rfl
  have hn0 : capA st s y ≠ .Null := by rw [← hcr y hy hyx]; exact hn
  obtain ⟨z, hz, hcv⟩ := h y hy (hks ▸ hI) hn0
  by_cases hzx : z = x
  · subst hzx
    obtain ⟨z', hz', hzx', hcv'⟩ := he y hy hyx hn0 hcv
    exact ⟨z', hz', by rw [hcr z' hz' hzx']; exact hcv'⟩
  · exact ⟨z, hz, by rw [hcr z hz hzx]; exact hcv⟩

/-! ## The obligations -/

section steps
variable {Vc Ub D : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`fin`** (module docstring). -/
theorem finCZ (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    {s0 s : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) {x : U64} {c : capability.Cap} (hx : x ∈ OS) (hc : obj.Slot.cap st x s = ok c)
    (hX : XQF st K Vc D Scs T Ty (L.ksb s0) s x c) (hm : MdbST st OS s) (hC : CoverZ st OS s) {f : Bool}
    (hf : cdt.is_final_capability_with_cap st s x c = ok f) (a : A) :
    objects.finalise_cap st ar s a c f false ⦃ r => CoverZ st OS r.2.1 ∧
      (∀ p t n, r.1.1 = .Zombie p t n → ZrC st OS r.2.1 x p t n) ∧
      (cdt.cap_removable r.1.1 x = ok true → EmC st OS r.2.1 x) ⦄ := by
  have hcx := capA_okZ hc
  have hN := hX.2.2
  have k0 := finXQG (a := a) (fin := f) hP hO hA hV hR hK hTy h hIO hN hX.2.1 h.ksb hx hc hX.1
  have hIx : ¬ IrqNt (capA st s x) → ¬ IslN (L.ksb s) x := fun hn => by
    rw [h.ksb]; exact not_islN_of_irqN hN hn
  obtain ⟨G, hML, -, -, -, -⟩ := hm.mdbS
  rcases cap_cls c with ⟨p, r, g, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, t, n, rfl⟩ | rfl | ⟨hc0, hnc⟩
  · -- a CNode cap
    have hr : r.val < 64 := (RootOK.of_slot h.1.2 hx hc).2 p r g b rfl
    cases f
    · rw [fin_cnode.f, WP.spec_ok]
      refine ⟨hC, fun _ _ _ e => (by cases e), fun _ y hy hyx _ hcv => ?_⟩
      obtain ⟨b', hb', hbx, hso⟩ := nonfinal_nb hO.nz hML hx hcx (fun e => by cases e) hf
      obtain ⟨g', b'', e'⟩ := so_cn_inv hso
      rw [hcx] at hcv
      exact ⟨b', hb', hbx, by rw [e']; exact CovZ.cn_eq hcv⟩
    · obtain ⟨n, hn, e⟩ := fin_cnode.zx (st := st) ar s a p r g b
      rw [Nat.mod_eq_of_lt hr] at hn
      rw [e, WP.spec_ok]
      refine ⟨hC, fun p' t' n' e' => ?_, fun hrm y hy hyx _ hcv => ?_⟩
      · cases e'
        exact ZrC.of_tr hC hx (hIx (by rw [hcx]; rintro (⟨_, _, _, _, e⟩ | e) <;> cases e))
          (by rw [hcx]; exact fun e => by cases e) fun y hcv => by
          rw [hcx] at hcv; rw [and255 (by omega)]; exact CovZ.cn_z hr hn hcv
      · rw [hcx] at hcv
        have hb : p.val ≤ y.val := by
          have := hcv.1.2.2.1; unfold baseA at this; rwa [ptrA_cnode] at this
        have hz := zidx_cn hr hn hcv.1.2.2.2
        have h2 : (0 : Nat) < 2 ^ r.val := Nat.two_pow_pos r.val
        rcases rem_z hrm with h0 | ⟨h1, hxp⟩
        · have : n.val = 0 := by simp [h0]
          omega
        · have : n.val = 1 := by simp [h1]
          exact absurd (near_eq hO hx hy (by rw [hxp]; exact hb) (by rw [hxp]; omega)) hyx
  · -- a thread cap
    have e := fin_cap_eq_obj (st := st) (ar := ar) (s := s) (a := a) (c := .Thread p) (fin := f) (ex := false)
      (by simp)
    have R := fin_thread.rem (st := st) hP s a p f
    rw [← e] at R
    have hthn : ¬ IrqNt (capA st s x) := by
      rw [hcx]; rintro (⟨_, _, _, _, e⟩ | e) <;> cases e
    refine WP.spec_mono (WP.spec_and k0 R) ?_
    rintro r ⟨⟨-, hj, k, -⟩, e2⟩
    have hks : L.ksb r.2.1 = L.ksb s := hj.ksb.trans h.ksb.symm
    have hxk : capA st r.2.1 x = .Thread p := by rw [oka_keepN hN k hx hthn, hcx]
    refine ⟨hC.oka hN k hks, fun p' t' n' e' => ?_, fun hrm y hy hyx _ hcv => ?_⟩
    · rw [e2] at e'
      cases f
      · simp at e'
      · simp only [↓reduceIte] at e'
        cases e'
        exact ZrC.of_tr (hC.oka hN k hks) hx (by rw [hks]; exact hIx hthn) (by rw [hxk]; exact fun e => by cases e)
          fun y hcv => by
          rw [hxk] at hcv; rw [and255 (by simp [capability.ZOMBIE_TCB])]; exact CovZ.th_z hcv
    · rw [e2] at hrm
      rw [hxk] at hcv
      cases f
      · obtain ⟨b, hb, hbx, hso⟩ := nonfinal_nb hO.nz hML hx hcx (fun e => by cases e) hf
        have eb := so_th_inv hso
        have hbn : ¬ IrqNt (capA st s b) := by
          rw [eb]; rintro (⟨_, _, _, _, e⟩ | e) <;> cases e
        exact ⟨b, hb, hbx, by rw [oka_keepN hN k hb hbn, eb]; exact hcv⟩
      · simp only [↓reduceIte] at hrm
        rcases rem_z hrm with h0 | ⟨h1, -⟩
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
  · -- a `Zombie`
    have ht : t.val < 256 := by
      have hw : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
      rw [hcx] at hw; exact hw.2
    rw [fin_zombie.z, WP.spec_ok]
    refine ⟨hC, fun p' t' n' e' => ?_, fun hrm y hy hyx _ hcv => ?_⟩
    · cases e'
      exact ZrC.of_tr hC hx (hIx (by rw [hcx]; rintro (⟨_, _, _, _, e⟩ | e) <;> cases e))
        (by rw [hcx]; exact fun e => by cases e) fun y hcv => by
        rw [hcx] at hcv; rw [and255 ht]; exact hcv
    · rw [hcx] at hcv
      have hb := baseA_zombie hcv
      have hz := hcv.2.1 p t n rfl
      rcases rem_z hrm with h0 | ⟨h1, hxp⟩
      · have : n.val = 0 := by simp [h0]
        omega
      · have : n.val = 1 := by simp [h1]
        exact absurd (near_eq hO hx hy (by rw [hxp]; exact hb) (by rw [hxp]; omega)) hyx
  · -- `Null`
    have e : objects.finalise_cap st ar s a .Null f false = ok ((.Null, .Null), s, a) := by
      first
      | rfl
      | (simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok]; rfl)
      | simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok]
    rw [e, WP.spec_ok]
    exact ⟨hC, fun _ _ _ e => (by cases e), fun _ y _ _ _ hcv => by
      rw [hcx] at hcv; exact absurd hcv (CovZ.null y)⟩
  · -- a cap covering no slot; on an IRQ-node slot a notification, whose remainder is no `Zombie`
    have hnZ : objects.finalise_cap st ar s a c f false ⦃ r => IslN (L.ksb s) x → ∀ p t n, r.1.1 ≠ .Zombie p t n ⦄ := by
      by_cases hI : IslN (L.ksb s) x
      · obtain ⟨i, hi, ex⟩ := hI
        have hnt : IrqNt c := hN i hi c (by rw [← h.ksb, ← ex]; exact hc)
        rcases hnt with ⟨n0, b0, b1, b2, rfl⟩ | e0
        · rcases hX.1 with ⟨hz, -⟩ | hk'
          · refine WP.spec_mono (remP hP hO hA hV h hIO hN hx hc hz a f) fun r hr _ p t n e => ?_
            rcases hr p t n e with ⟨_, _, _, e'⟩ | e' | ⟨_, _, e'⟩ <;> cases e'
          · exact WP.spec_mono (hK s a _ f hX.2.1 h.ksb hk') fun r hr _ p t n e => by simp [hr.1] at e
        · exact absurd e0 hc0
      · exact WP.spec_mono k0 fun _ _ h' => absurd h' hI
    refine WP.spec_mono (WP.spec_and k0 hnZ) fun r ⟨hr, hz0⟩ => ?_
    obtain ⟨_, hj, k, _⟩ := hr
    have hks : L.ksb r.2.1 = L.ksb s := hj.ksb.trans h.ksb.symm
    have hnc' : ∀ y, ¬ CovZ (capA st r.2.1 x) y := fun y hy => by
      rcases oka_x k hx with e | e <;> rw [e] at hy
      · rw [hcx] at hy; exact hnc y hy
      · exact CovZ.null y hy
    refine ⟨hC.oka hN k hks, fun p' t' n' ez => ⟨fun y _ _ _ hcv => absurd hcv (hnc' y), ?_⟩,
      fun _ y _ _ _ hcv => absurd hcv (hnc' y)⟩
    have hI : ¬ IslN (L.ksb s) x := fun hI => hz0 hI p' t' n' ez
    obtain ⟨z, hz, hcv⟩ := hC x hx hI (by rw [hcx]; exact hc0)
    have hzx : z ≠ x := fun e => by rw [e, hcx] at hcv; exact hnc x hcv
    exact Or.inl ⟨z, hz, hzx, by rw [oka_keepN hN k hz hcv.nirq]; exact hcv⟩

/-- **`setz`** (module docstring). -/
theorem obj.Slot.set_cap.covZ (hO : OSOK T Ω Sg OS) {s : S} {x p t n : U64} (hx : x ∈ OS) (hp : Canon p)
    (h : CoverZ st OS s) (hz : ZrC st OS s x p t n) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => CoverZ st OS s' ⦄ := by
  rw [set_cap_zombie, WP.spec_ok]
  have e0 := capA_wr2_self (st := st) (s := s) hO hx (decode_zw p t n hp)
  have eo : ∀ y ∈ OS, y ≠ x → capA st (L.wr (L.wr s x (zw p t)) (wa x 8#u64) n) y = capA st s y :=
    fun y hy hne => capA_wr2_other hO hx hy hne
  intro y hy hI hn
  simp only [L.ksb_wr] at hI
  by_cases hyx : y = x
  · subst hyx
    rcases hz.2 with ⟨z, hz', hzx, hc⟩ | hc
    · exact ⟨z, hz', by rw [eo z hz' hzx]; exact hc⟩
    · exact ⟨y, hy, by rw [e0]; exact hc⟩
  · have hn0 : capA st s y ≠ .Null := by rw [← eo y hy hyx]; exact hn
    obtain ⟨z, hz', hc⟩ := h y hy hI hn0
    by_cases hzx : z = x
    · subst hzx; exact ⟨z, hz', by rw [e0]; exact hz.1 y hy hyx hn0 hc⟩
    · exact ⟨z, hz', by rw [eo z hz' hzx]; exact hc⟩

/-- **The band the decrement drops holds only the end slot** (module docstring). -/
theorem band (hO : OSOK T Ω Sg OS) {p n y : U64} (hy : y ∈ OS)
    (he : slotIdx p (core.num.U64.wrapping_sub n 1#u64) ∈ OS) (hn : 1 ≤ n.val)
    (h1 : ¬ y.val < p.val + 32 * (core.num.U64.wrapping_sub n 1#u64).val) (h2 : y.val < p.val + 32 * n.val) :
    y = slotIdx p (core.num.U64.wrapping_sub n 1#u64) := by
  have hm : (core.num.U64.wrapping_sub n 1#u64).val = n.val - 1 := by
    have hx : n.val ≤ 18446744073709551615 := by scalar_tac
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have hy64 : y.val < 2 ^ 64 := by have := y.hBounds; simpa [U64.size_def, U64.numBits] using this
  rw [hm] at h1
  have hsl : (slotIdx p (core.num.U64.wrapping_sub n 1#u64)).val =
      (p.val + ((core.num.U64.wrapping_sub n 1#u64).val * 32) % 2 ^ 64) % 2 ^ 64 := by
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [hm] at hsl
  have e1 : ((n.val - 1) * 32) % 2 ^ 64 = (n.val - 1) * 32 := Nat.mod_eq_of_lt (by omega)
  rw [e1, Nat.mod_eq_of_lt (by omega)] at hsl
  exact near_eq hO he hy (by rw [hsl]; omega) (by rw [hsl]; omega)

set_option maxHeartbeats 2000000 in
/-- **`setd`** (module docstring). -/
theorem obj.Slot.set_cap.covZd (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbST st OS s) (h : CoverZ st OS s)
    {x p t n : U64} (hx : x ∈ OS) (hp : Canon p) (hc : obj.Slot.cap st x s = ok (.Zombie p t n))
    (hin : ∀ i : U64, i.val < n.val → slotIdx p i ∈ OS)
    (he : EndE st (slotIdx p (core.num.U64.wrapping_sub n 1#u64)) s) :
    obj.Slot.set_cap st x s (.Zombie p t (core.num.U64.wrapping_sub n 1#u64)) ⦃ s' => CoverZ st OS s' ⦄ := by
  have hcx := capA_okZ hc
  have ht : t.val < 256 := by
    have hw : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
    rw [hcx] at hw; exact hw.2
  generalize hmd : core.num.U64.wrapping_sub n 1#u64 = m at he ⊢
  rw [set_cap_zombie, WP.spec_ok]
  have e0 : capA st (L.wr (L.wr s x (zw p t)) (wa x 8#u64) m) x = .Zombie p t m := by
    rw [capA_wr2_self hO hx (decode_zw p t m hp), and255 ht]
  have eo : ∀ y ∈ OS, y ≠ x → capA st (L.wr (L.wr s x (zw p t)) (wa x 8#u64) m) y = capA st s y :=
    fun y hy hne => capA_wr2_other hO hx hy hne
  have hsz : sizeA (.Zombie p t m) = sizeA (.Zombie p t n) := congrArg Prod.snd (clsA_zombie p t m n)
  -- every slot the old `Zombie` covers keeps a cover
  have key : ∀ y ∈ OS, capA st s y ≠ .Null → CovZ (.Zombie p t n) y →
      ∃ w ∈ OS, CovZ (capA st (L.wr (L.wr s x (zw p t)) (wa x 8#u64) m) w) y := by
    intro y hy hny hcv
    by_cases hlt : y.val < p.val + 32 * m.val
    · exact ⟨x, hx, by
        rw [e0]
        exact ⟨CovBy.same (c := .Zombie p t n) (d := .Zombie p t m) (by simp only [physA_zombie]) rfl
          (by simp only [ptrA_zombie]) hsz hcv.1,
          fun p' t' n' e => (by cases e; exact hlt), Or.inr (Or.inr ⟨_, _, _, rfl⟩)⟩⟩
    · have hb := baseA_zombie hcv
      have hz := hcv.2.1 p t n rfl
      have hn1 : 1 ≤ n.val := by omega
      have hmv : m.val = n.val - 1 := by
        rw [← hmd]
        have hx' : n.val ≤ 18446744073709551615 := by scalar_tac
        simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
      have heO : slotIdx p m ∈ OS := hin m (by omega)
      have hye : y = slotIdx p m := by
        rw [← hmd] at heO hlt ⊢; exact band hO hy heO hn1 hlt hz
      subst hye
      rcases he with e | ⟨p', t', n', ec, rfl, er⟩
      · exact absurd (capA_okZ e) hny
      · have hce := capA_okZ ec
        have hn2 := rem_zf er
        by_cases hex : slotIdx p m = x
        · -- the end slot is the decremented slot: its base `p` is the end slot, so count 1
          exfalso
          have hce' := hce
          rw [hex, hcx] at hce'
          injection hce' with e1 e2 e3
          have hsp : slotIdx p m = p := hex.trans e1.symm
          rw [hsp] at hlt
          rw [← e3] at hn2
          omega
        · refine ⟨slotIdx p m, heO, ?_⟩
          rw [eo _ heO hex, hce]
          have hw : CapRt.EncWf (capA st s (slotIdx p m)) := CapRt.decodeF_encWf _ _
          rw [hce] at hw
          have hreg := hm.reg _ heO (by rw [hce]; exact physA_zombie _ _ _)
          rw [hce] at hreg
          exact CovZ.zbase hw.2 (by omega) (hO.fit _ heO) hreg
  intro y hy hI hn
  simp only [L.ksb_wr] at hI
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨z, hz, hcv⟩ := h y hy hI (by rw [hcx]; exact fun e => by cases e)
    by_cases hzx : z = y
    · subst hzx; rw [hcx] at hcv; exact key z hy (by rw [hcx]; exact fun e => by cases e) hcv
    · exact ⟨z, hz, by rw [eo z hz hzx]; exact hcv⟩
  · have hn0 : capA st s y ≠ .Null := by rw [← eo y hy hyx]; exact hn
    obtain ⟨z, hz, hcv⟩ := h y hy hI hn0
    by_cases hzx : z = x
    · subst hzx; rw [hcx] at hcv; exact key y hy hn0 hcv
    · exact ⟨z, hz, by rw [eo z hz hzx]; exact hcv⟩

/-- **`swap`** (module docstring). -/
theorem cdt.cap_swap_for_delete.covZ (hO : OSOK T Ω Sg OS) (hDO : D ⊆ OS) (hDC : DCan D) {s : S}
    (hm : MdbST st OS s) (h : CoverZ st OS s) {p y : U64} (hp : p ∈ D) (hy : y ∈ D)
    (hz : ∃ t n, obj.Slot.cap st y s = ok (.Zombie p t n) ∧ 0 < n.val) :
    cdt.cap_swap_for_delete st s p y ⦃ s' => CoverZ st OS s' ⦄ := by
  obtain ⟨t, n, hc, hn⟩ := hz
  have hcy := capA_okZ hc
  have hw : CapRt.EncWf (capA st s y) := CapRt.decodeF_encWf _ _
  rw [hcy] at hw
  have hreg := hm.reg y (hDO hy) (by rw [hcy]; exact physA_zombie _ _ _)
  rw [hcy] at hreg
  exact cdt.cap_swap_for_delete.covR hO h hm.mdbS (hDO hp) (hDO hy) (hDC p hp) (hDC y hy)
    (fun _ _ => ⟨y, hDO hy, by rw [hcy]; exact CovZ.zbase hw.2 hn (hO.fit p (hDO hp)) hreg⟩)
    (fun hI _ => h y (hDO hy) hI (by rw [hcy]; exact fun e => by cases e))

end steps

/-! ## The field -/

section field
variable {Vc Ub D : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`CoverZ` added to a `LoopMZ` field whose invariant gives `MdbST`** (module docstring). -/
theorem LoopMZ.covZ {M : S → Prop} {Zr : S → U64 → U64 → U64 → Prop} (hP : P0.ArchTotal ar)
    (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D)
    {s0 : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0))
    (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0)) Zr M)
    (hMS : ∀ s, M s → MdbST st OS s) :
    LoopME st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs T Ty (L.ksb s0))
      (fun s x p t n => Zr s x p t ∧ ZrC st OS s x p t n) (EmC st OS) (fun s => M s ∧ CoverZ st OS s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
      (finCZ hP hO hA hV hR hK hTy hC hIO hx hc hX (hMS s m.1) m.2 hf a))
    fun _ ⟨⟨m1, z1⟩, c1, z2, e2⟩ => ⟨⟨m1, c1⟩, fun p t n e => ⟨z1 p t n e, z2 p t n e⟩, e2⟩
  en s x hn y _ _ _ hc := by rw [capA_okZ hn] at hc; exact absurd hc (CovZ.null y)
  setz s x p t n hC m hx hp hz := WP.spec_mono (WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1)
    (obj.Slot.set_cap.covZ hO hx hp m.2 hz.2)) fun _ h => h
  setd s x p t n hC m hx hp hc he _ := WP.spec_mono (WP.spec_and
    (hM.setz s x p t _ hC m.1 hx hp (hM.zz s x p t n hc))
    (obj.Slot.set_cap.covZd hO (hMS s m.1) m.2 hx hp hc
      (fun i hi => (RootOK.of_slot hC.1.2 hx hc).1.2 p t n rfl i hi) he)) fun _ h => h
  swap s p y hC m hp hy hne hz := WP.spec_mono (WP.spec_and
    (hM.swap s p y hC m.1 hp hy hne (hz.elim fun t h' => h'.elim fun n h'' => ⟨p, t, n, h''.1⟩))
    (cdt.cap_swap_for_delete.covZ hO hDO hDC (hMS s m.1) m.2 hp hy hz)) fun _ h => h
  pre s a hC m := WP.spec_mono (WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.jv hP hO hV hC (by rw [hC.ksb]; exact hW))) fun _ ⟨h1, ⟨hj, k, _⟩⟩ =>
      ⟨h1, m.2.keepO k (hj.ksb.trans hC.ksb.symm)⟩
  emp s a x cl hC m hx hcl he := WP.spec_mono (WP.spec_and (WP.spec_and (hM.emp s a x cl hC m.1 hx hcl)
    (cdt.empty_slot.capsJ hP hO hC hap (hMS s m.1).mdbS hx hcl)) (cdt.empty_slot.fw hP hO hC hx hcl))
    fun _ ⟨⟨h1, h2⟩, w⟩ => ⟨h1, m.2.emptied he h2.1 h2.2 w.1⟩

end field

end ST
end R
end W7

end

end Fl4ProofsA64.P1
