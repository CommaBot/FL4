/-
P1 (aarch64, gen 132): **`PoolOff` and `PoolNamed` across `delete_asid_pool`** (Architect ruling of gen 132, item 2;
crates/fl4-core/src/arch/aarch64/vspace.rs 551–570).

`delete_asid_pool base pool` reads the table entry `base >> 9`; if it holds `pool` it invalidates the pool's ASIDs (the
arch state only) and writes the entry to 0 (QueueVsK's `vspace.delete_asid_pool.q`: one `set_asid_table(_, 0)`).

* **`PoolKeep`** (`PoolOff` and `PoolNamed` carried from `s` to `s'` over the same heap and slots) and
  **`poolKeep_of`**: the state block's base kept, every ASID-table word kept or zero, every `OS` cap kept.
* **`set_asid_table.zeroF`** / **`set_asid_table.poolKeep0`** (the zero write at a `VrOK` placement: the table words are aligned and off the `OS`
  slots), **`vspace.delete_asid_pool.poolKeep`**, and the finaliser's arm **`fin_pool.poolKeep`**
  (`finalise_cap_object` of an `AsidPool` cap, any finality).

What this does not cover (gen 133): `PoolNamed` across the `empty_slot` that follows a final pool cap's finalisation
(the cap leaves `OS`, so another table entry holding the same pool would lose its name; see the gen-132 handoff).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {A : Type _} {ar : machine.Arch A}

/-- **`PoolOff` and `PoolNamed` carried from `s` to `s'`** over the heap `H` and the slots `OS`. -/
def PoolKeep (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s s' : S) : Prop :=
  (PoolOff st H Cs OS s → PoolOff st H Cs OS s') ∧ (PoolNamed st OS s → PoolNamed st OS s')

/-- **`PoolKeep` from a frame**: the base kept, every table word kept or zero, every `OS` cap kept. -/
theorem poolKeep_of {s s' : S} (hk : L.ksb s' = L.ksb s)
    (ht : ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
      L.mem s' (wa (L.ksb s) (AtOff j)) = 0#u64)
    (hc : ∀ y ∈ OS, capA st s' y = capA st s y) : PoolKeep st H Cs OS s s' := by
  refine ⟨fun hPO j => ?_, fun hPN j => ?_⟩
  · have h0 := hPO j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [hk]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    rcases ht j with e | e
    · rw [e] at hne ⊢
      have w := (WP.spec_ok _).1 h0 hne asid
      exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb hk w.ks⟩
    · exact absurd e hne
  · have h0 := hPN j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [hk]
    refine (WP.spec_ok _).2 fun hne => ?_
    rcases ht j with e | e
    · rw [e] at hne ⊢
      obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
      exact ⟨y, hy, b, by rw [hc y hy, hcy]⟩
    · exact absurd e hne

/-- **The zero table write's frame** (the table words at a `VrOK` placement: aligned, off the `OS` slots): the base
kept, every table word kept or zero, every `OS` cap kept. -/
theorem set_asid_table.zeroF {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hi : U64) : vspace.set_asid_table st s hi 0#u64 ⦃ s1 => L.ksb s1 = L.ksb s ∧
      (∀ j, L.mem s1 (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
        L.mem s1 (wa (L.ksb s) (AtOff j)) = 0#u64) ∧ ∀ y ∈ OS, capA st s1 y = capA st s y ⦄ := by
  have hal : ∀ j, Aligned (wa (L.ksb s) (AtOff j)) := fun j => hvr.al _ (Or.inr (asW_at _ j))
  have hAv : ∀ j, (wa (L.ksb s) (AtOff j)).val = (L.ksb s).val + (AtOff j).val := fun j => by
    have := (AtOff.v j).2.1; exact wadd_val (by omega)
  rw [vspace.set_asid_table.eq]
  refine (WP.spec_ok _).2 ⟨by simp only [LawfulStore.ksb_wr], fun j => ?_,
    fun y hy => capA_wr_off hO hy (hal hi) fun h => hvr.os _ (Or.inr (asW_at _ hi)) ⟨y, hy, h⟩⟩
  by_cases e : AtOff j = AtOff hi
  · right; rw [e]; exact L.mem_wr_same (hal hi)
  · left
    exact L.mem_wr_ne (hal hi) (hal j) fun h => e (UScalar.eq_of_val_eq (by rw [hAv, hAv] at h; omega))

/-- **The zero table write keeps `PoolKeep`** (`zeroF`). -/
theorem set_asid_table.poolKeep0 {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hi : U64) : vspace.set_asid_table st s hi 0#u64 ⦃ s1 => PoolKeep st H Cs OS s s1 ⦄ :=
  WP.spec_mono (set_asid_table.zeroF hO hvr hkw hi) fun _ h => poolKeep_of h.1 h.2.1 h.2.2

/-- **`delete_asid_pool` keeps `PoolOff` and `PoolNamed`** (module docstring). -/
theorem vspace.delete_asid_pool.poolKeep (hA : P0.ArchTotal ar) {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    (a : A) (base pool : U64) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => PoolKeep st H Cs OS s r.1 ⦄ :=
  vspace.delete_asid_pool.q hA s a base pool ⟨id, id⟩ (set_asid_table.poolKeep0 hO hvr hkw)

/-- **An ASID-pool cap's finalisation keeps `PoolOff` and `PoolNamed`** (any finality; QueueVsK's `fin_pool.z`
shape). -/
theorem fin_pool.poolKeep (hA : P0.ArchTotal ar) {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (a : A)
    (ptr base : U64) (fin : Bool) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    objects.finalise_cap_object st ar s a (.AsidPool ptr base) fin ⦃ r =>
      r.1 = (.Null, .Null) ∧ PoolKeep st H Cs OS s r.2.1 ⦄ := by
  unfold objects.finalise_cap_object
  dsimp only
  split
  · refine WP.spec_bind (vspace.delete_asid_pool.poolKeep (Cs := Cs) hA hO a base ptr hvr hkw) ?_
    rintro ⟨s1, a1⟩ w1
    exact (WP.spec_ok _).2 ⟨rfl, w1⟩
  · exact (WP.spec_ok _).2 ⟨rfl, id, id⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
