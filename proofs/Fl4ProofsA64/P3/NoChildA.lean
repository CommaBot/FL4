/-
P3 (aarch64, A64-P3 S3 gen 10, ruling 13:44Z item 1): **FL4's `ensure_no_children` at an untyped slot decides the
spec's "has children"** (`noChildren_of_adjA`, discharging `CnodeCapsA`'s `NoChildrenRelA` for `derive_cap` of an
untyped source) — the A64 port of x86's `P3/NoChildren` (`noChildren_of_adj`).

x86 decides it for every slot through the MDB invariant `ParentAdj`; on A64 only untyped sources need it (FL4's
`derive_cap` calls `ensure_no_children` only for them), and A64 P1's tree gives both directions at an untyped slot:
* **the ghost side** (`TreeA.hasChildUtA`): an untyped slot `u` of the tree has a child iff its `NEXT` slot is nonzero
  and lies in `u`'s region (`same_region_as`). Forward: the next slot is the first descendant (`MdbOK`'s segments)
  and descendants lie in the region (A64 P1's `TreeA.inU_desc`). Backward: a cap in the region is a descendant or an
  ancestor (`UtInvA.drange`), and the next slot in the chain is no ancestor (`Mdb.desc_after`, the chain `Nodup`).
  A64 P1's memory-side `cdt.ensure_no_children.noDesc` is the `Ok` half of the same fact;
* **the spec side** (`CdtRelA.hasChildA`, x86 `CdtRel.has_child_iff`): the spec's `cdt` has a child of `sl` iff the
  ghost parent map has one of `cslotAddrA sl`;
* FL4's `is_mdb_parent_of u next` at a revocable untyped `u` is `same_region_as (cap u) (cap next)` (`UtRev`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeCapsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The spec's children through `CdtRelA`** (x86 `CdtRel.has_child_iff`). -/
theorem CdtRelA.hasChildA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s : S} {σ : Fl4SpecA64.State Unit}
    {G : MdbGhostA} (hC : CdtRelA st th s σ G) {sl : Fl4SpecA64.CslotPtr} (hs : AbsSlotA th sl) :
    (∃ c, σ.cdt c = some sl) ↔ ∃ a, G.par a = some (cslotAddrA sl) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨cslotAddrA c, ?_⟩
    rw [← hC.cdt c (hC.cdt_slot c sl hc).1, hc]; rfl
  · rintro ⟨a, ha⟩
    obtain ⟨c, hcs, rfl⟩ := hC.par_slot a _ ha
    have h1 := hC.cdt c hcs
    rw [ha] at h1
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨c, by rw [hq, cslotAddrA_inj hP (hC.cdt_slot c q hq).2 hs hqe]⟩

theorem has_child_desc {par : U64 → Option U64} {u : U64} :
    (∃ a, par a = some u) ↔ ∃ y, Fl4Proofs.P3.Mdb.Desc par y u := by
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, Relation.TransGen.single ha⟩
  · rintro ⟨y, hy⟩
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 hy
    exact ⟨b, hb⟩

/-- A nonzero `NEXT` of a slot of the tree is a slot of the tree. -/
theorem TreeA.nxInA {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hT : TreeA st OS G par s) {u : U64} (hu : u ∈ G.flatten) (hn : NxA st s u ≠ 0#u64) : NxA st s u ∈ OS := by
  obtain ⟨ch, hch, huc⟩ := List.mem_flatten.1 hu
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem huc
  cases B with
  | nil =>
    have : ch.getLast? = some u := by rw [hsplit]; simp
    exact absurd (hT.lk.last ch hch u this) hn
  | cons n B' =>
    rw [nx_split hT.lk hch (by rw [hsplit])]
    exact ((hT.lk.members n).1 (List.mem_flatten.2 ⟨ch, hch, by rw [hsplit]; simp⟩)).1

/-- **An untyped slot of the tree has a child iff its `NEXT` slot is in its region** (module docstring). -/
theorem TreeA.hasChildUtA {T Ω Sg OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS) (hc : capA st s u = .Untyped p b i d) :
    (∃ y, Fl4Proofs.P3.Mdb.Desc par y u) ↔ (NxA st s u ≠ 0#u64 ∧ NxA st s u ∈ OS ∧
      sraA (.Untyped p b i d) (capA st s (NxA st s u)) = true) := by
  have huG : u ∈ G.flatten := (hT.lk.members u).2 ⟨hu, by rw [hc]; exact fun e => by cases e⟩
  obtain ⟨ch, hch, huc⟩ := List.mem_flatten.1 huG
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem huc
  have hnd : ch.Nodup := (List.nodup_flatten.1 hT.lk.nodup).1 ch hch
  have mem : ∀ z ∈ ch, z ∈ OS := fun z hz => ((hT.lk.members z).1 (List.mem_flatten.2 ⟨ch, hch, hz⟩)).1
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨dd, rest, hpost, hd⟩ := hT.tree.seg ch hch A u B hsplit
    have hyd := (hd y).1 hy
    cases dd with
    | nil => simp at hyd
    | cons d0 d' =>
      have e : ch = A ++ u :: d0 :: (d' ++ rest) := by rw [hsplit, hpost]; simp
      have hn := nx_split hT.lk hch e
      have hd0 : Fl4Proofs.P3.Mdb.Desc par d0 u := (hd d0).2 (by simp)
      have hi := hT.inU_desc hu hc hd0
      rw [hn]
      exact ⟨hO.nz _ hi.1, hi.1, hi.2⟩
  · rintro ⟨hn0, hnO, hsr⟩
    cases B with
    | nil =>
      have : ch.getLast? = some u := by rw [hsplit]; simp
      exact absurd (hT.lk.last ch hch u this) hn0
    | cons n B' =>
      have hn : NxA st s u = n := nx_split hT.lk hch (by rw [hsplit])
      rw [hn] at hsr hnO
      have hU := hT.ut
      have hnu : n ≠ u := by
        intro e
        have h3 : (u :: n :: B').Nodup := by rw [hsplit] at hnd; exact List.Nodup.of_append_right hnd
        exact (List.nodup_cons.1 h3).1 (by simp [e])
      rw [sraA_ut] at hsr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
      obtain ⟨h1, h2, h3, h4⟩ := hsr
      have a2 : p.val ≤ (ptrA (capA st s n)).val := h2
      have a3 : topA (capA st s n) ≤ (wa p (mskA b)).val := h3
      have a4 : (ptrA (capA st s n)).val ≤ topA (capA st s n) := h4
      have hnd' : ¬ DisjA (capA st s n) (capA st s u) := by
        unfold DisjA
        have eb : baseA (capA st s u) = p.val := by rw [hc]; unfold baseA; rw [ptrA_ut]
        have et : topA (capA st s u) = (wa p (mskA b)).val := by rw [hc]; unfold topA; rw [ptrA_ut, sizeA_ut]
        have ebn : baseA (capA st s n) = (ptrA (capA st s n)).val := rfl
        rw [eb, et, ebn]; omega
      rcases hU.drange u hu p b i d hc n hnO hnu h1 hnd' with hD | hD
      · exact ⟨n, hD⟩
      · exfalso
        have e : ch = (A ++ [u]) ++ n :: B' := by rw [hsplit]; simp
        have hm := Fl4Proofs.P3.Mdb.desc_after (hT.tree.seg ch hch) e hD
        have h3 : (u :: n :: B').Nodup := by rw [hsplit] at hnd; exact List.Nodup.of_append_right hnd
        exact (List.nodup_cons.1 h3).1 (List.mem_cons_of_mem _ hm)

/-- **`ensure_no_children` decides the spec's "has children" at an untyped slot** (module docstring; x86
`noChildren_of_adj`): at a slot `sl` of the relation, in `OS`, revocable (A64 P1's `UtRev`), holding an untyped cap. -/
theorem noChildren_of_adjA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {T Ω Sg OS : Set U64}
    (hO : OSOK T Ω Sg OS) {G : MdbGhostA} {s : S}
    {σ : Fl4SpecA64.State Unit} (hT : TreeA st OS G.chains G.par s) (hC : CdtRelA st th s σ G)
    {sl : Fl4SpecA64.CslotPtr} (hs : AbsSlotA th sl) (hsO : cslotAddrA sl ∈ OS) {p b i : U64} {d : Bool}
    (hc : capA st s (cslotAddrA sl) = .Untyped p b i d) (hr : obj.Slot.revocable st (cslotAddrA sl) s = ok true) :
    NoChildrenRelA (st := st) s σ (cslotAddrA sl) sl := by
  have h1 := (hC.hasChildA hP hs).trans (has_child_desc.trans (TreeA.hasChildUtA hO hT hsO hc))
  unfold NoChildrenRelA cdt.ensure_no_children
  rw [next_eq]
  simp only [bind_ok, obj.Slot.is_null]
  by_cases hn : NxA st s (cslotAddrA sl) = 0#u64
  · have : ¬ ∃ x, σ.cdt x = some sl := fun h => (h1.1 h).1 hn
    simp [hn, this]
  · have hp : cdt.is_mdb_parent_of st s (cslotAddrA sl) (NxA st s (cslotAddrA sl)) =
        ok (sraA (.Untyped p b i d) (capA st s (NxA st s (cslotAddrA sl)))) := by
      unfold cdt.is_mdb_parent_of
      simp only [hr, capA_eq, hc, sraA_eq, bind_ok, ↓reduceIte]
      split <;> simp_all
    simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, hp, bind_ok]
    by_cases hsr : sraA (.Untyped p b i d) (capA st s (NxA st s (cslotAddrA sl))) = true
    · have hnO : NxA st s (cslotAddrA sl) ∈ OS :=
        TreeA.nxInA hT ((hT.lk.members _).2 ⟨hsO, by rw [hc]; exact fun e => by cases e⟩) hn
      have : ∃ x, σ.cdt x = some sl := h1.2 ⟨hn, hnO, hsr⟩
      simp [hsr, this]
    · have : ¬ ∃ x, σ.cdt x = some sl := fun h => hsr (h1.1 h).2.2
      simp [hsr, this]

end

end

end Fl4ProofsA64.P3
