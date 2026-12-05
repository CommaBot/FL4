/-
P1 (aarch64, A64-P1-MDB wave 3): **`IrqRunA` and `HandlersActiveA` (`valid_irq_handlers`)**
(x86 counterparts: `Fl4Proofs.P3.FinBase` / `FinOps` for `OKey.irq`, `Fl4Proofs.P3.IrqControl` `HandlersActive`;
l4v sources: `CSpace_AI.thy` `mdb_chunked`, `Invariants_AI.thy` `valid_irq_handlers`).

* **`IrqRunA st G s`**: character-for-character match to CNode consumer `Fl4ProofsA64.P3.IrqRunA`
  (`CnodeFinalA.lean:243–248`): all `IrqHandler i` caps for one IRQ `i` lie in one MDB chain, contiguously.
* **`HandlersActiveA st G s`**: every `IrqHandler i` cap in `G` has `i.val < 5376` and a nonzero IRQ-state word
  `L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64`.
* Mutual-dependence bridges (F4):
  * **`HandlersActiveA.fresh_of_inactive`**: an inactive IRQ (`irq_state = 0`) has no `IrqHandler irq` cap in `G`
    (needed by `invoke_irq_control` to preserve `IrqRunA` and `MdbInvA`).
  * **`IrqRunA.final_unique`**: a final `IrqHandler i` cap (`is_final_capability_with_cap = ok true`) is the unique
    `IrqHandler i` cap in `G` (needed by `empty_slot` + `deleted_irq_handler` to preserve `HandlersActiveA`).
* Step preservation across `empty`, `of_no_irq`, `keepO`, `keepIrq`, `ren` (move/swap), `rem` (`empty_slot`),
  `ins_derived`, `ins_non_irq`, `ins_fresh` (`invoke_irq_control`), and `empty_irq` (`deleted_irq_handler`).

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbInvInsA
import Fl4ProofsA64.P1.MdbSwap
import Fl4ProofsA64.P1.MdbIns
import Fl4ProofsA64.P1.MdbRem
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

noncomputable section

/-! ## Definitions -/

/-- **The handler caps of one IRQ lie in one MDB chain, contiguously** (exact match to `CnodeFinalA.IrqRunA`). -/
structure IrqRunA (st : machine.Store S) [L : LawfulStore st] (G : List (List U64)) (s : S) : Prop where
  one : ∀ y ∈ G.flatten, ∀ y' ∈ G.flatten, ∀ i, capA st s y = .IrqHandler i → capA st s y' = .IrqHandler i →
    ∃ ch ∈ G, y ∈ ch ∧ y' ∈ ch
  chunk : ∀ ch ∈ G, ∀ (a b c : Nat) (y z y' : U64) (i : U64), ch[a]? = some y → ch[b]? = some z → ch[c]? = some y' →
    a < b → b < c → capA st s y = .IrqHandler i → capA st s y' = .IrqHandler i → capA st s z = .IrqHandler i

/-- Address of IRQ `i`'s state word (`ks::IRQ_STATE + 8 * i`, `ks::IRQ_STATE = 224`). -/
def irqStAddrA (kb i : U64) : U64 :=
  wa kb (wa 224#u64 (core.num.U64.wrapping_mul i 8#u64))

/-- **IRQ handler caps exist only for active IRQs** (l4v `valid_irq_handlers`; x86 `HandlersActive`, A64 5376 IRQs). -/
def HandlersActiveA (st : machine.Store S) [L : LawfulStore st] (G : List (List U64)) (s : S) : Prop :=
  ∀ y ∈ G.flatten, ∀ i, capA st s y = .IrqHandler i →
    i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64

/-! ## Boot and basic transport -/

theorem IrqRunA.of_no_irq {G : List (List U64)} {s : S}
    (h : ∀ y ∈ G.flatten, ∀ i, capA st s y ≠ .IrqHandler i) : IrqRunA st G s where
  one y hy _ _ i hc := absurd hc (h y hy i)
  chunk ch hch _ _ _ y _ _ i ha _ _ _ _ hc :=
    absurd hc (h y (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? ha⟩) i)

theorem IrqRunA.empty {s : S} : IrqRunA st [] s :=
  IrqRunA.of_no_irq fun _ hy => by simp at hy

theorem HandlersActiveA.of_no_irq {G : List (List U64)} {s : S}
    (h : ∀ y ∈ G.flatten, ∀ i, capA st s y ≠ .IrqHandler i) : HandlersActiveA st G s :=
  fun y hy i hc => absurd hc (h y hy i)

theorem HandlersActiveA.empty {s : S} : HandlersActiveA st [] s :=
  HandlersActiveA.of_no_irq fun _ hy => by simp at hy

theorem IrqRunA.keepIrq {G : List (List U64)} {s s' : S} (h : IrqRunA st G s)
    (hc : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i) :
    IrqRunA st G s' where
  one y hy y' hy' i k k' := h.one y hy y' hy' i ((hc y hy i).1 k) ((hc y' hy' i).1 k')
  chunk ch hch a b c y z y' i ha hb hc' hab hbc ky ky' := by
    have mem : ∀ {n : Nat} {w : U64}, ch[n]? = some w → w ∈ G.flatten := fun e =>
      List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩
    exact (hc z (mem hb) i).2
      (h.chunk ch hch a b c y z y' i ha hb hc' hab hbc ((hc y (mem ha) i).1 ky) ((hc y' (mem hc') i).1 ky'))

theorem IrqRunA.keepO {OS : Set U64} {G : List (List U64)} {s s' : S} (hM : MdbLk st OS G s)
    (h : IrqRunA st G s) (k : OSKeep st OS s s') : IrqRunA st G s' :=
  h.keepIrq fun y hy _ => by rw [k.capA ((hM.members y).1 hy).1]

theorem HandlersActiveA.keepIrq {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s)
    (hc : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i → capA st s y = .IrqHandler i)
    (hk : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st G s' := fun y hy i k => by
  have ⟨h1, h2⟩ := h y hy i (hc y hy i k)
  exact ⟨h1, by rw [hk, hst i h1]; exact h2⟩

theorem HandlersActiveA.keepO {OS : Set U64} {G : List (List U64)} {s s' : S} (hM : MdbLk st OS G s)
    (h : HandlersActiveA st G s) (k : OSKeep st OS s s') (hk : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st G s' :=
  h.keepIrq (fun y hy _ e => by rwa [k.capA ((hM.members y).1 hy).1] at e) hk hst

/-! ## Freshness from inactive IRQ (for `invoke_irq_control`) -/

/-- An inactive IRQ has no `IrqHandler` cap in `G` (x86 `fresh_of_inactive`). -/
theorem HandlersActiveA.fresh_of_inactive {G : List (List U64)} {s : S} (h : HandlersActiveA st G s)
    {irq : U64} (hin : L.mem s (irqStAddrA (L.ksb s) irq) = 0#u64) :
    ∀ y ∈ G.flatten, capA st s y ≠ .IrqHandler irq :=
  fun y hy hc => (h y hy irq hc).2 hin

theorem HandlersActiveA.fresh_sra {G : List (List U64)} {s : S} (h : HandlersActiveA st G s)
    {irq : U64} (hin : L.mem s (irqStAddrA (L.ksb s) irq) = 0#u64) :
    ∀ y ∈ G.flatten, sraA (.IrqHandler irq) (capA st s y) = false := fun y hy => by
  rw [sraA_irqH_left]
  simp [h.fresh_of_inactive hin y hy]

/-! ## Uniqueness from `is_final_capability_with_cap` (for `deleted_irq_handler`) -/

private theorem soa_irq_self (i : U64) : objects.same_object_as (.IrqHandler i) (.IrqHandler i) = ok true := by
  simp [objects.same_object_as, objects.same_region_as]

/-- Under `IrqRunA` + `MdbLk`, if `x` holds `IrqHandler i` and `is_final_capability_with_cap = ok true`,
then no other slot in `G` holds `IrqHandler i`. -/
theorem IrqRunA.final_unique {OS : Set U64} {G : List (List U64)} {s : S} (h0 : ∀ z ∈ OS, z ≠ 0#u64)
    (hM : MdbLk st OS G s) (hI : IrqRunA st G s) {x i : U64} (hx : x ∈ G.flatten)
    (hcx : capA st s x = .IrqHandler i)
    (hfin : cdt.is_final_capability_with_cap st s x (.IrqHandler i) = ok true) :
    ∀ y ∈ G.flatten, y ≠ x → capA st s y ≠ .IrqHandler i := by
  intro y hy hyx hcy
  obtain ⟨ch, hch, hxch, hych⟩ := hI.one x hx y hy i hcx hcy
  obtain ⟨ix, hix, hgx⟩ := List.getElem_of_mem hxch
  obtain ⟨iy, hiy, hgy⟩ := List.getElem_of_mem hych
  have hne : ix ≠ iy := fun e => by subst e; exact hyx (by rw [← hgy, ← hgx])
  have hprev_eq : ∀ {k : Nat} (hk : k + 1 < ch.length),
      L.mem s (wa ch[k + 1] 16#u64) = ch[k] ∧ NxA st s ch[k] = ch[k + 1] := by
    intro k hk
    have ⟨e1, e2⟩ := hM.chain ch hch k ch[k] ch[k + 1]
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk)
    exact ⟨e2, e1⟩
  have hprev_fn : obj.Slot.prev st x s = ok (L.mem s (wa x 16#u64)) := by
    unfold obj.Slot.prev; simp [cte_prev, L.read_eq, lift, bind_ok]
  have hnext_fn : obj.Slot.next st x s = ok (NxA st s x) := next_eq s x
  have hmem_nz : ∀ {k : Nat} (hk : k < ch.length), ch[k] ≠ 0#u64 := fun {k} hk =>
    h0 ch[k] ((hM.members ch[k]).1 (List.mem_flatten.2 ⟨ch, hch, List.getElem_mem hk⟩)).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ix + 1 < ch.length := by omega
    have hnx : NxA st s x = ch[ix + 1] := by rw [← hgx]; exact (hprev_eq h1).2
    have hcz : capA st s ch[ix + 1] = .IrqHandler i := by
      by_cases e : ix + 1 = iy
      · simp only [e, hgy]; exact hcy
      · exact hI.chunk ch hch ix (ix + 1) iy x ch[ix + 1] y i
          (by rw [List.getElem?_eq_getElem hix, hgx])
          (by rw [List.getElem?_eq_getElem h1])
          (by rw [List.getElem?_eq_getElem hiy, hgy])
          (by omega) (by omega) hcx hcy
    have hnz : ch[ix + 1] ≠ 0#u64 := hmem_nz h1
    unfold cdt.is_final_capability_with_cap at hfin
    rw [hprev_fn, bind_ok] at hfin
    simp only [obj.Slot.is_null, bind_ok] at hfin
    by_cases hp0 : L.mem s (wa x 16#u64) = 0#u64
    · simp [hp0, hnext_fn, hnx, hnz, capA_eq, hcz, soa_irq_self, bind_ok] at hfin
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, capA_eq, bind_ok] at hfin
      obtain ⟨b, hb⟩ : ∃ b, objects.same_object_as (capA st s (L.mem s (wa x 16#u64))) (.IrqHandler i) = ok b := by
        have hp := P0.objects.same_object_as.p0 (capA st s (L.mem s (wa x 16#u64))) (.IrqHandler i)
        revert hp; cases objects.same_object_as _ _ <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]
      rw [hb, bind_ok] at hfin
      cases b
      · simp [hnext_fn, hnx, hnz, hcz, soa_irq_self, bind_ok] at hfin
      · simp at hfin
  · have h1 : ix - 1 + 1 < ch.length := by omega
    have hix' : ix - 1 + 1 = ix := by omega
    have hpv : L.mem s (wa x 16#u64) = ch[ix - 1] := by
      have := (hprev_eq h1).1
      simp only [hix', hgx] at this; exact this
    have hcz : capA st s ch[ix - 1] = .IrqHandler i := by
      by_cases e : iy = ix - 1
      · simp only [← e, hgy]; exact hcy
      · exact hI.chunk ch hch iy (ix - 1) ix y ch[ix - 1] x i
          (by rw [List.getElem?_eq_getElem hiy, hgy])
          (by rw [List.getElem?_eq_getElem (by omega)])
          (by rw [List.getElem?_eq_getElem hix, hgx])
          (by omega) (by omega) hcy hcx
    have hnz : ch[ix - 1] ≠ 0#u64 := hmem_nz (by omega)
    unfold cdt.is_final_capability_with_cap at hfin
    rw [hprev_fn, hpv, bind_ok] at hfin
    simp [obj.Slot.is_null, hnz, capA_eq, hcz, soa_irq_self, bind_ok] at hfin

/-! ## Renaming (`move_cap`, `swap`, `cap_swap_for_delete`) -/

/-- `IrqRunA` along a transposition `swp x1 x2` (`renG x1 x2 G`). -/
theorem IrqRunA.ren {G : List (List U64)} {s s' : S} (h : IrqRunA st G s) {x1 x2 : U64}
    (hc : ∀ y ∈ G.flatten, ∀ i, capA st s' (swp x1 x2 y) = .IrqHandler i ↔ capA st s y = .IrqHandler i) :
    IrqRunA st (renG x1 x2 G) s' where
  one y hy y' hy' i k k' := by
    have a := mem_renG_flat.1 hy
    have a' := mem_renG_flat.1 hy'
    have k0 : capA st s (swp x1 x2 y) = .IrqHandler i := (hc _ a i).1 (by rwa [swp_swp])
    have k0' : capA st s (swp x1 x2 y') = .IrqHandler i := (hc _ a' i).1 (by rwa [swp_swp])
    obtain ⟨c0, hc0, hy0, hy0'⟩ := h.one _ a _ a' i k0 k0'
    exact ⟨c0.map (swp x1 x2), List.mem_map.2 ⟨c0, hc0, rfl⟩,
      List.mem_map.2 ⟨_, hy0, swp_swp ..⟩, List.mem_map.2 ⟨_, hy0', swp_swp ..⟩⟩
  chunk ch hch a b c y z y' i ha hb hc' hab hbc ky ky' := by
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hch
    rw [List.getElem?_map] at ha hb hc'
    obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨y1, hy1, rfl⟩ := Option.map_eq_some_iff.1 hc'
    have mem : ∀ {n : Nat} {w : U64}, c0[n]? = some w → w ∈ G.flatten := fun e =>
      List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? e⟩
    exact (hc z0 (mem hz0) i).2
      (h.chunk c0 hc0 a b c y0 z0 y1 i hy0 hz0 hy1 hab hbc
        ((hc y0 (mem hy0) i).1 ky) ((hc y1 (mem hy1) i).1 ky'))

/-- `HandlersActiveA` along a transposition `swp x1 x2` (`renG x1 x2 G`). -/
theorem HandlersActiveA.ren {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s) {x1 x2 : U64}
    (hc : ∀ y ∈ G.flatten, ∀ i, capA st s' (swp x1 x2 y) = .IrqHandler i → capA st s y = .IrqHandler i)
    (hk : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st (renG x1 x2 G) s' := fun y hy i k => by
  have a := mem_renG_flat.1 hy
  have k0 : capA st s (swp x1 x2 y) = .IrqHandler i := hc _ a i (by rwa [swp_swp])
  have ⟨h1, h2⟩ := h _ a i k0
  exact ⟨h1, by rw [hk, hst i h1]; exact h2⟩

/-! ## Removal (`empty_slot`) -/

/-- `IrqRunA` along removing slot `x` from `G` (`remG x G`). -/
theorem IrqRunA.rem {G : List (List U64)} {s s' : S} (h : IrqRunA st G s) (hnd : G.flatten.Nodup) {x : U64}
    (hk : ∀ y ∈ G.flatten, y ≠ x → capA st s' y = capA st s y) : IrqRunA st (remG x G) s' := by
  have hk' : ∀ y ∈ (remG x G).flatten, capA st s' y = capA st s y := fun y hy =>
    hk y ((remG_flat hnd).1 hy).1 ((remG_flat hnd).1 hy).2
  refine ⟨fun y hy y' hy' i k k' => ?_, fun ch' hch' a b c y z y' i ha hb hc' hab hbc ky ky' => ?_⟩
  · rw [hk' y hy] at k; rw [hk' y' hy'] at k'
    have ay := (remG_flat hnd).1 hy
    have ay' := (remG_flat hnd).1 hy'
    obtain ⟨ch, hch, hych, hy'ch⟩ := h.one y ay.1 y' ay'.1 i k k'
    have hndc : ch.Nodup := (List.nodup_flatten.1 hnd).1 ch hch
    have hye : y ∈ ch.erase x := (List.mem_erase_of_ne ay.2).2 hych
    have hy'e : y' ∈ ch.erase x := (List.mem_erase_of_ne ay'.2).2 hy'ch
    have hne : ch.erase x ≠ [] := fun e => by rw [e] at hye; cases hye
    exact ⟨ch.erase x, remG_of hch hne, hye, hy'e⟩
  · obtain ⟨ch, hch, rfl, -⟩ := remG_mem hch'
    have hndc : ch.Nodup := (List.nodup_flatten.1 hnd).1 ch hch
    have hmem : ∀ w ∈ ch.erase x, w ∈ (remG x G).flatten := fun w hw =>
      List.mem_flatten.2 ⟨ch.erase x, hch', hw⟩
    rw [hk' y (hmem y (List.mem_of_getElem? ha))] at ky
    rw [hk' y' (hmem y' (List.mem_of_getElem? hc'))] at ky'
    rw [hk' z (hmem z (List.mem_of_getElem? hb))]
    by_cases hxc : x ∈ ch
    · obtain ⟨A, B, hsp⟩ := List.append_of_mem hxc
      have hnxA : x ∉ A := by
        rw [hsp, List.nodup_append] at hndc
        intro hA; exact hndc.2.2 x hA x (List.mem_cons_self ..) rfl
      have he : ch.erase x = A ++ B := by
        rw [hsp, List.erase_append_right _ hnxA, List.erase_cons_head]
      rw [he] at ha hb hc'
      -- Map indices `n` in `A ++ B` to `if n < A.length then n else n + 1` in `A ++ x :: B`.
      have mapI : ∀ {n : Nat} {w : U64}, (A ++ B)[n]? = some w →
          ch[if n < A.length then n else n + 1]? = some w := by
        intro n w hn
        rw [hsp]
        by_cases hlt : n < A.length
        · simp only [hlt, ↓reduceIte]
          rw [List.getElem?_append_left hlt] at hn ⊢; exact hn
        · simp only [hlt, ↓reduceIte]
          rw [List.getElem?_append_right (by omega)] at hn
          rw [List.getElem?_append_right (by omega)]
          have e : n + 1 - A.length = (n - A.length) + 1 := by omega
          rw [e]; exact hn
      have ha' := mapI ha; have hb' := mapI hb; have hc'' := mapI hc'
      exact h.chunk ch hch _ _ _ y z y' i ha' hb' hc'' (by split_ifs <;> omega) (by split_ifs <;> omega) ky ky'
    · rw [List.erase_of_not_mem hxc] at ha hb hc'
      exact h.chunk ch hch a b c y z y' i ha hb hc' hab hbc ky ky'

/-- `HandlersActiveA` along removing slot `x` (IRQ states unchanged). -/
theorem HandlersActiveA.rem {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s) (hnd : G.flatten.Nodup)
    {x : U64} (hk : ∀ y ∈ G.flatten, y ≠ x → capA st s' y = capA st s y)
    (hk' : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st (remG x G) s' := fun y hy i k => by
  have ay := (remG_flat hnd).1 hy
  rw [hk y ay.1 ay.2] at k
  have ⟨h1, h2⟩ := h y ay.1 i k
  exact ⟨h1, by rw [hk', hst i h1]; exact h2⟩

/-- `HandlersActiveA` along `empty_slot` with `IrqHandler irq` cleanup (`deleted_irq_handler` sets
`irq_state(irq) := 0`, keeping every other IRQ's state), given that `x` was the unique `IrqHandler irq` in `G`. -/
theorem HandlersActiveA.empty_irq {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s)
    (hnd : G.flatten.Nodup) {x irq : U64}
    (huniq : ∀ y ∈ G.flatten, y ≠ x → capA st s y ≠ .IrqHandler irq)
    (hk : ∀ y ∈ G.flatten, y ≠ x → capA st s' y = capA st s y)
    (hk' : L.ksb s' = L.ksb s)
    (hst : ∀ j : U64, j.val < 5376 → j ≠ irq →
      L.mem s' (irqStAddrA (L.ksb s) j) = L.mem s (irqStAddrA (L.ksb s) j)) :
    HandlersActiveA st (remG x G) s' := fun y hy j k => by
  have ay := (remG_flat hnd).1 hy
  rw [hk y ay.1 ay.2] at k
  have hjne : j ≠ irq := fun e => huniq y ay.1 ay.2 (e ▸ k)
  have ⟨h1, h2⟩ := h y ay.1 j k
  exact ⟨h1, by rw [hk', hst j h1 hjne]; exact h2⟩

/-! ## Insertion (`insert_with_cap`, `insert`, `insert_new_cap`, `invoke_irq_control`) -/

/-- `IrqRunA` along inserting `dest` after `src` (`insG src dest G`), when either:
(a) `dest` is not an `IrqHandler`, OR
(b) `dest` is `IrqHandler i` and `src` holds `IrqHandler i` (derived copy), OR
(c) `dest` is `IrqHandler i` and no existing slot in `G` holds `IrqHandler i` (fresh `invoke_irq_control`). -/
theorem IrqRunA.ins {G : List (List U64)} {s s' : S} (h : IrqRunA st G s) (hnd : G.flatten.Nodup)
    {src dest : U64} (hsrc : src ∈ G.flatten) (hdest : dest ∉ G.flatten)
    (hk : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i)
    (hd : ∀ i, capA st s' dest = .IrqHandler i →
      capA st s src = .IrqHandler i ∨ ∀ y ∈ G.flatten, capA st s y ≠ .IrqHandler i)
    (hs_eq : ∀ i, capA st s src = .IrqHandler i → capA st s' dest = .IrqHandler i) :
    IrqRunA st (insG src dest G) s' := by
  have hfl : ∀ z, z ∈ (insG src dest G).flatten ↔ z = dest ∨ z ∈ G.flatten := by
    intro z; rw [mem_insG_flat hsrc]
  refine ⟨fun y hy y' hy' i ky ky' => ?_, fun ch' hch' a b c y z y' i ha hb hc' hab hbc ky ky' => ?_⟩
  · -- `one`
    rcases (hfl y).1 hy with hyd | hy0 <;> rcases (hfl y').1 hy' with hyd' | hy0'
    · rw [hyd, hyd']
      obtain ⟨ch, hch, hsch⟩ := List.mem_flatten.1 hsrc
      exact ⟨insA src dest ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
        (insA_perm hsch).mem_iff.2 (List.mem_cons_self ..), (insA_perm hsch).mem_iff.2 (List.mem_cons_self ..)⟩
    · rw [hyd] at ky ⊢
      rcases hd i ky with hs | hfr
      · obtain ⟨ch, hch, hsch, hy'ch⟩ := h.one src hsrc y' hy0' i hs ((hk y' hy0' i).1 ky')
        exact ⟨insA src dest ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
          (insA_perm hsch).mem_iff.2 (List.mem_cons_self ..), (insA_perm hsch).mem_iff.2 (List.mem_cons_of_mem _ hy'ch)⟩
      · exact absurd ((hk y' hy0' i).1 ky') (hfr y' hy0')
    · rw [hyd'] at ky' ⊢
      rcases hd i ky' with hs | hfr
      · obtain ⟨ch, hch, hych, hsch⟩ := h.one y hy0 src hsrc i ((hk y hy0 i).1 ky) hs
        exact ⟨insA src dest ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
          (insA_perm hsch).mem_iff.2 (List.mem_cons_of_mem _ hych), (insA_perm hsch).mem_iff.2 (List.mem_cons_self ..)⟩
      · exact absurd ((hk y hy0 i).1 ky) (hfr y hy0)
    · obtain ⟨ch, hch, hych, hy'ch⟩ := h.one y hy0 y' hy0' i ((hk y hy0 i).1 ky) ((hk y' hy0' i).1 ky')
      refine ⟨insA src dest ch, List.mem_map.2 ⟨ch, hch, rfl⟩, ?_, ?_⟩
      · by_cases hsch : src ∈ ch
        · exact (insA_perm hsch).mem_iff.2 (List.mem_cons_of_mem _ hych)
        · rw [insA_of_not_mem hsch]; exact hych
      · by_cases hsch : src ∈ ch
        · exact (insA_perm hsch).mem_iff.2 (List.mem_cons_of_mem _ hy'ch)
        · rw [insA_of_not_mem hsch]; exact hy'ch
  · -- `chunk`
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hch'
    have hmem_ch : ∀ w ∈ ch, w ∈ G.flatten := fun w hw => List.mem_flatten.2 ⟨ch, hch, hw⟩
    by_cases hsch : src ∈ ch
    · obtain ⟨A, B, hsp⟩ := List.append_of_mem hsch
      have hndc : ch.Nodup := (List.nodup_flatten.1 hnd).1 ch hch
      have hnsA : src ∉ A := by
        rw [hsp, List.nodup_append] at hndc
        intro hA; exact hndc.2.2 src hA src (List.mem_cons_self ..) rfl
      have he : insA src dest ch = A ++ src :: dest :: B := by
        rw [hsp, insA_eq, Mdb.insAfter_split hnsA]
      rw [he] at ha hb hc'
      -- Helper: index `n` in `A ++ src :: dest :: B` corresponds to either `n = A.length + 1` (i.e. `dest`)
      -- or an index `idx n` in `ch = A ++ src :: B`.
      have get_idx : ∀ {n : Nat} {w : U64}, (A ++ src :: dest :: B)[n]? = some w →
          (n = A.length + 1 ∧ w = dest) ∨
          (n ≤ A.length ∧ ch[n]? = some w) ∨
          (A.length + 1 < n ∧ ch[n - 1]? = some w) := by
        intro n w hn
        by_cases h1 : n < A.length
        · right; left; refine ⟨by omega, ?_⟩
          rw [List.getElem?_append_left h1] at hn
          rw [hsp, List.getElem?_append_left h1]; exact hn
        · by_cases h2 : n = A.length
          · right; left; refine ⟨by omega, ?_⟩
            subst h2
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hn
            rw [hsp, List.getElem?_append_right (le_refl _), Nat.sub_self]; exact hn
          · by_cases h3 : n = A.length + 1
            · left; refine ⟨h3, ?_⟩
              rw [h3, List.getElem?_append_right (by omega)] at hn
              have e1 : A.length + 1 - A.length = 1 := by omega
              rw [e1] at hn; simpa using hn.symm
            · right; right; refine ⟨by omega, ?_⟩
              rw [List.getElem?_append_right (by omega)] at hn
              have e2 : n - A.length = (n - A.length - 2) + 2 := by omega
              rw [e2] at hn
              rw [hsp, List.getElem?_append_right (by omega)]
              have e3 : n - 1 - A.length = (n - A.length - 2) + 1 := by omega
              rw [e3]; exact hn
      have hsrc_at : ch[A.length]? = some src := by
        rw [hsp, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rcases get_idx hb with ⟨rfl, rfl⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · -- `b = A.length + 1`, so `z = dest`; `a ≤ A.length` and `A.length + 1 < c`, so `y, y' ∈ ch`.
        have ha' : a ≤ A.length ∧ ch[a]? = some y := by
          rcases get_idx ha with ⟨h0, _⟩ | ⟨h0, h1⟩ | ⟨h0, _⟩ <;> [omega; exact ⟨h0, h1⟩; omega]
        have hc'' : ch[c - 1]? = some y' := by
          rcases get_idx hc' with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ <;> [omega; omega; exact h1]
        obtain ⟨ha1, ha2⟩ := ha'
        have ky0 := (hk y (hmem_ch y (List.mem_of_getElem? ha2)) i).1 ky
        have ky0' := (hk y' (hmem_ch y' (List.mem_of_getElem? hc'')) i).1 ky'
        have hsrc_i : capA st s src = .IrqHandler i := by
          by_cases e : a = A.length
          · subst e; rw [hsrc_at] at ha2; injection ha2 with es; exact es ▸ ky0
          · exact h.chunk ch hch a A.length (c - 1) y src y' i ha2 hsrc_at hc'' (by omega) (by omega) ky0 ky0'
        exact hs_eq i hsrc_i
      · -- `b ≤ A.length`, so `z ∈ ch` and `a < b ≤ A.length`, so `y ∈ ch`.
        have ha' : ch[a]? = some y := by
          rcases get_idx ha with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩ <;> [omega; exact h1; omega]
        have ky0 := (hk y (hmem_ch y (List.mem_of_getElem? ha')) i).1 ky
        rcases get_idx hc' with ⟨_, rfl⟩ | ⟨_, hc1⟩ | ⟨_, hc1⟩
        · -- `y' = dest`
          rcases hd i ky' with hsi | hfr
          · by_cases e : b = A.length
            · have hb2' : ch[A.length]? = some z := by rw [← e]; exact hb2
              rw [hsrc_at] at hb2'; injection hb2' with es
              exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2 (es ▸ hsi)
            · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
                (h.chunk ch hch a b A.length y z src i ha' hb2 hsrc_at hab (by omega) ky0 hsi)
          · exact absurd ky0 (hfr y (hmem_ch y (List.mem_of_getElem? ha')))
        · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
            (h.chunk ch hch a b c y z y' i ha' hb2 hc1 hab hbc ky0
              ((hk y' (hmem_ch y' (List.mem_of_getElem? hc1)) i).1 ky'))
        · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
            (h.chunk ch hch a b (c - 1) y z y' i ha' hb2 hc1 hab (by omega) ky0
              ((hk y' (hmem_ch y' (List.mem_of_getElem? hc1)) i).1 ky'))
      · -- `A.length + 1 < b`, so `z ∈ ch` at `b - 1` and `y' ∈ ch` at `c - 1`.
        have hc'' : ch[c - 1]? = some y' := by
          rcases get_idx hc' with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ <;> [omega; omega; exact h1]
        have ky0' := (hk y' (hmem_ch y' (List.mem_of_getElem? hc'')) i).1 ky'
        rcases get_idx ha with ⟨_, rfl⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · -- `y = dest`
          rcases hd i ky with hsi | hfr
          · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
              (h.chunk ch hch A.length (b - 1) (c - 1) src z y' i hsrc_at hb2 hc'' (by omega) (by omega) hsi ky0')
          · exact absurd ky0' (hfr y' (hmem_ch y' (List.mem_of_getElem? hc'')))
        · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
            (h.chunk ch hch a (b - 1) (c - 1) y z y' i ha2 hb2 hc'' (by omega) (by omega)
              ((hk y (hmem_ch y (List.mem_of_getElem? ha2)) i).1 ky) ky0')
        · exact (hk z (hmem_ch z (List.mem_of_getElem? hb2)) i).2
            (h.chunk ch hch (a - 1) (b - 1) (c - 1) y z y' i ha2 hb2 hc'' (by omega) (by omega)
              ((hk y (hmem_ch y (List.mem_of_getElem? ha2)) i).1 ky) ky0')
    · rw [insA_of_not_mem hsch] at ha hb hc'
      have mem : ∀ {n : Nat} {w : U64}, ch[n]? = some w → w ∈ G.flatten := fun e =>
        List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩
      exact (hk z (mem hb) i).2
        (h.chunk ch hch a b c y z y' i ha hb hc' hab hbc
          ((hk y (mem ha) i).1 ky) ((hk y' (mem hc') i).1 ky'))

/-- `HandlersActiveA` along `insert_with_cap` of a derived cap (IRQ states unchanged). -/
theorem HandlersActiveA.ins_derived {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s)
    {src dest : U64} (hsrc : src ∈ G.flatten)
    (hk : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i → capA st s y = .IrqHandler i)
    (hd : ∀ i, capA st s' dest = .IrqHandler i → capA st s src = .IrqHandler i)
    (hks : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st (insG src dest G) s' := fun y hy i k => by
  rcases (mem_insG_flat hsrc).1 hy with rfl | hy0
  · have ⟨h1, h2⟩ := h src hsrc i (hd i k)
    exact ⟨h1, by rw [hks, hst i h1]; exact h2⟩
  · have ⟨h1, h2⟩ := h y hy0 i (hk y hy0 i k)
    exact ⟨h1, by rw [hks, hst i h1]; exact h2⟩

/-- `HandlersActiveA` along `invoke_irq_control` (`set_irq_state(IRQ_SIGNAL, irq)` + `insert(IrqHandler irq)`). -/
theorem HandlersActiveA.invoke_irq_control {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s)
    {src dest irq : U64} (hsrc : src ∈ G.flatten) (hirq : irq.val < 5376)
    (hk : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i → capA st s y = .IrqHandler i)
    (hd : capA st s' dest = .IrqHandler irq)
    (hks : L.ksb s' = L.ksb s)
    (hst_irq : L.mem s' (irqStAddrA (L.ksb s) irq) ≠ 0#u64)
    (hst_oth : ∀ j : U64, j.val < 5376 → j ≠ irq →
      L.mem s' (irqStAddrA (L.ksb s) j) = L.mem s (irqStAddrA (L.ksb s) j)) :
    HandlersActiveA st (insG src dest G) s' := fun y hy j k => by
  rcases (mem_insG_flat hsrc).1 hy with rfl | hy0
  · rw [hd] at k; injection k with ej; subst ej
    exact ⟨hirq, by rw [hks]; exact hst_irq⟩
  · have ⟨h1, h2⟩ := h y hy0 j (hk y hy0 j k)
    by_cases e : j = irq
    · subst e; exact ⟨hirq, by rw [hks]; exact hst_irq⟩
    · exact ⟨h1, by rw [hks, hst_oth j h1 e]; exact h2⟩

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
