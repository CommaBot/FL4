/-
P1 (aarch64, gen 132): **the S1a case facts across MakePool, Assign and `delete_asid_pool`** (Architect ruling of
gen 132, item 3: preservation sized, proved where it is a short frame argument).

* MakePool (over MdbPoolN's pool heap `PoolH (H.drop R) p 12` and `OffR`): **`HeapKsOff.poolH`** (the new pool lies
  in the untyped's region, off the block by `KsOffA`), **`SlotPlaced.poolH`** (a slot off the region lies in an
  object off it: `RegionIn`), **`NtOffU.poolH`** (no new notification), **`PoolObj.poolH`** (the new entry by the new
  object; an old entry's pool is the new object's address or a 4 KiB-aligned object disjoint from it, so kept).
* Assign (MdbAsidA's `AsgPost`): **`AsgPost.poolObj`**. `HeapKsOff`, `SlotPlaced`, `NtOffU` read only `H`, `OS`, `U`
  (kept); `UserKsOff` reads `U` and the block base (kept by every arm).
* `delete_asid_pool` (MdbPoolDel's `zeroF` frame): **`PoolObj.of_tab`**, **`vspace.delete_asid_pool.poolObj`**.

Named premises: none. Case facts: S1aPlace's `HeapKsOff`, `SlotPlaced`, `PoolObj`, `NtOffU` (ruled gen 132).
-/
import Fl4ProofsA64.P1.MdbPoolDel
import Fl4ProofsA64.P1.S1aPlace
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {A : Type _} {ar : machine.Arch A}

/-! ## MakePool -/

theorem HeapKsOff.poolH {kb p : U64} {n : Nat} {D : U64 → Prop} (h : HeapKsOff H kb)
    (hks : kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ n ≤ kb.val) : HeapKsOff (PoolH (H.drop D) p n) kb := by
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · exact absurd rfl (hk n)
    · exact h.1 q k (Heap.drop_eq_some.1 hq').2 hk
  · rcases Heap.add_eq_some.1 hq with ⟨e, he⟩ | ⟨-, hq'⟩
    · have e' : q = p := e
      cases he
      rw [e']; rcases hks with g | g <;> omega
    · exact h.2 q z (Heap.drop_eq_some.1 hq').2

theorem NtOffU.poolH {p : U64} {n : Nat} {D : U64 → Prop} (h : NtOffU H U) : NtOffU (PoolH (H.drop D) p n) U := by
  intro b hb q hq
  rcases Heap.add_eq_some.1 hq with ⟨-, e⟩ | ⟨-, hq'⟩
  · cases e
  · exact h b hb q (Heap.drop_eq_some.1 hq').2

theorem SlotPlaced.poolH {p : U64} {n : Nat} (h : SlotPlaced H OS) (hRin : RegionIn H p.val (p.val + 2 ^ n))
    (hfr : (H.drop (RegionD H p.val (p.val + 2 ^ n))) p = none) :
    SlotPlaced (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ n))) p n) (OffR p.val (p.val + 2 ^ n) OS) := by
  intro x hx
  obtain ⟨h32, q, k, hq, h1, h2, h3, h4⟩ := h x hx.1
  have hD : ¬ RegionD H p.val (p.val + 2 ^ n) q := fun hD => by
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hD
    have := hx.2; omega
  have hq' : (H.drop (RegionD H p.val (p.val + 2 ^ n))) q = some k := Heap.drop_eq_some.2 ⟨hD, hq⟩
  have hqp : q ≠ p := fun e => by rw [e, hfr] at hq'; cases hq'
  exact ⟨h32, q, k, (Heap.add_of_not (N := (· = p)) (kd := .other n) hqp).trans hq', h1, h2, h3, h4⟩

/-- **`PoolObj` after MakePool** (module docstring). -/
theorem PoolObj.poolH {s0 s : S} {x v p sb i base : U64} (hH : HeapOK H) (hsb : sb.val = 12)
    (Pp : PoolPost st H OS s0 s x v p sb i base) (hPB : PoolObj st H s0) :
    PoolObj st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) s := by
  have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have e12 : HKind.other 12 = HKind.other sb.val := by rw [hsb]
  have hpa := Pp.heap.align p _ (Heap.add_of_mem rfl)
  simp only [HKind.bits, hsb, h4] at hpa
  intro j
  rw [vspace.asid_table.eq, Pp.ksb]
  apply (WP.spec_ok _).2
  intro hne
  by_cases e : AtOff j = AtOff i
  · rw [e, Pp.tabI, e12]; exact Heap.add_of_mem rfl
  · rw [Pp.tab j e] at hne ⊢
    have h0 := hPB j
    rw [vspace.asid_table.eq] at h0
    have hq := (WP.spec_ok _).1 h0 hne
    generalize L.mem s0 (wa (L.ksb s0) (AtOff j)) = q at hq ⊢
    by_cases hqp : q = p
    · rw [hqp, e12]; exact Heap.add_of_mem rfl
    · have hqa := hH.align q _ hq
      simp only [HKind.bits, h4] at hqa
      have hv : q.val ≠ p.val := fun h => hqp (UScalar.eq_of_val_eq h)
      have hD : ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := by
        simp only [RegionD, hq, Option.elim, MeetsR, HKind.bits, hsb, h4]; omega
      exact (Heap.add_of_not (N := (· = p)) (kd := .other sb.val) hqp).trans ((Heap.drop_of_not hD).trans hq)

/-! ## Assign and `delete_asid_pool` -/

/-- **`PoolObj` after Assign**: the table words and the base are kept, the heap is the decode's. -/
theorem AsgPost.poolObj {s s' : S} (Ap : AsgPost st H OS s s')
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (h : PoolObj st H s) : PoolObj st H s' := by
  intro j
  have h0 := h j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [Ap.ksb, Ap.tab hvr j]
  exact h0

/-- **`PoolObj` from a table frame**: the base kept, every table word kept or zero. -/
theorem PoolObj.of_tab {s s' : S} (hk : L.ksb s' = L.ksb s)
    (ht : ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
      L.mem s' (wa (L.ksb s) (AtOff j)) = 0#u64) (h : PoolObj st H s) : PoolObj st H s' := by
  intro j
  have h0 := h j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [hk]
  refine (WP.spec_ok _).2 fun hne => ?_
  rcases ht j with e | e
  · rw [e] at hne ⊢; exact (WP.spec_ok _).1 h0 hne
  · exact absurd e hne

/-- **`delete_asid_pool` keeps `PoolObj`** (MdbPoolDel's `zeroF`). -/
theorem vspace.delete_asid_pool.poolObj (hA : P0.ArchTotal ar) {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (a : A) (base pool : U64) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => PoolObj st H s → PoolObj st H r.1 ⦄ :=
  vspace.delete_asid_pool.q (Q := fun s1 => PoolObj st H s → PoolObj st H s1) hA s a base pool id fun hi =>
    WP.spec_mono (set_asid_table.zeroF hO hvr hkw hi) fun _ h => PoolObj.of_tab h.1 h.2.1

end ST
end R
end W7

end

end Fl4ProofsA64.P1
