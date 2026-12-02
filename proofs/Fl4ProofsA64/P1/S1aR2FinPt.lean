/-
P1 (aarch64): finalising a PageTable capability leaves R2 over the other slots (A64-S1A gen 41).

A non-final PageTable cap has an exact copy. A final unmapped one backs nothing. A final mapped one is the
only namer of its table, which `unmap_page_table` makes unreachable; the table's words are not zeroed and
the capability is not rewritten. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FinPool
import Fl4ProofsA64.P1.S1aR2UnmapS1
import Fl4ProofsA64.P1.S1aR2UnmapS2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub T Ω Sg Scs : Set U64} {Z : U64 → Nat} {Lv Re bits : U64 → Nat}
  {n x ptr asid va : U64} {s q : S} {mapped : Bool}

theorem so_pt_inv {p a v : U64} {m : Bool} {d : capability.Cap}
    (h : objects.same_object_as (.PageTable p m a v) d = ok true) : ∃ m' a' v', d = .PageTable p m' a' v' := by
  cases d <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  exact ⟨_, _, _, rfl⟩

theorem so_pt_inv' {p a v : U64} {m : Bool} {d : capability.Cap}
    (h : objects.same_object_as d (.PageTable p m a v) = ok true) : ∃ m' a' v', d = .PageTable p m' a' v' := by
  cases d <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  exact ⟨_, _, _, rfl⟩

/-- A non-final PageTable capability has an exact copy in another slot. -/
theorem is_final.pt_copy (hO : OSOK T Ω Sg OS) (mdb : MdbS st OS s) (refs : S1aTableCaps st OS s) (hx : x ∈ OS)
    (cap : capA st s x = .PageTable ptr mapped asid va)
    (nonfinal : cdt.is_final_capability_with_cap st s x (.PageTable ptr mapped asid va) = ok false) :
    ∃ y ∈ OS, y ≠ x ∧ capA st s y = capA st s x := by
  obtain ⟨G, hM, -, -, -, -⟩ := mdb
  obtain ⟨y, hy, ne, so⟩ := nonfinal_nb hO.nz hM hx cap (fun e => by cases e) nonfinal
  obtain ⟨m', a', v', other⟩ : ∃ m' a' v', capA st s y = .PageTable ptr m' a' v' :=
    so.elim so_pt_inv' so_pt_inv
  have kx : s1aTableKey (capA st s x) = some (0, ptr) := by rw [cap]; rfl
  have ky : s1aTableKey (capA st s y) = some (0, ptr) := by rw [other]; rfl
  have same := refs.references x hx y hy _ kx ky
  have live : s1aTableRef (capA st s x) ≠ none := fun none => ne (refs.unique x hx y hy _ kx ky none)
  refine ⟨y, hy, ne, ?_⟩
  rw [cap] at same live ⊢
  rw [other] at same ⊢
  cases mapped
  · exact (live rfl).elim
  cases m'
  · cases same
  · injection same with same
    injection same with asids vas
    rw [asids, vas]

/-- R2 over the other slots after a keep-or-clear step, for a PageTable slot whose table no surviving walk
reaches. -/
theorem S1aR2.dropPageTable (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (cap : capA st s x = .PageTable ptr mapped asid va)
    (table : TabKeep st s q) (mem : VsZ st (L.ksb s) Pt s q) (headers : HrW st Hr s q)
    (caps : ∀ y ∈ OS, capA st q y = capA st s y)
    (lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits q) (root : RootAgreement st OS Pp q)
    (stage1 : VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q)
    (stage2 : S2TyR st n (PoolSet st Pp q) Hr Te Re bits q)
    (idle : mapped = false ∨ (¬ VsReach st (PoolSet st Pp q) ∅ Lv q ptr ∧ ¬ S2Reach st (PoolSet st Pp q) Re bits q ptr)) :
    S1aR2 st H (OS \ {x}) Pt Pp Tb (HvRt st (OS \ {x}) q) Te Kt Lv Re bits n q := by
  have sub : OS \ {x} ⊆ OS := fun _ h => h.1
  have same (y : U64) (hy : y ∈ OS \ {x}) := caps y hy.1
  have notPt (y : U64) (hy : y ∈ OS) {c : capability.Cap} (eq : capA st q y = c)
      (kind : ∀ p m a v, c ≠ .PageTable p m a v) : y ∈ OS \ {x} :=
    ⟨hy, fun e => kind ptr mapped asid va (eq.symm.trans ((caps y hy).trans (e ▸ cap)))⟩
  have tab := table.toDel
  have poolWord (p : U64) (hp : p ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = 0#u64 :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have highSame : HvRt st (OS \ {x}) q = Hr := by
    rw [h.highRoots]
    ext p
    constructor
    · rintro ⟨y, hy, m, a, eq⟩
      exact ⟨y, hy.1, m, a, (same y hy).symm.trans eq⟩
    · rintro ⟨y, hy, m, a, eq⟩
      have now := (caps y hy).trans eq
      exact ⟨y, notPt y hy now (fun _ _ _ _ e => by cases e), m, a, now⟩
  have noMap (t : U64) (m : MapV (capA st q x) t) (hx : x ∈ OS) : t = ptr ∧ mapped = true := by
    rw [caps x hx, cap] at m
    rcases m with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e
    exact ⟨rfl, rfl⟩
  have witness {y t : U64} (hy : y ∈ OS) (m : MapV (capA st q y) t)
      (reach : VsReach st (PoolSet st Pp q) ∅ Lv q t ∨ S2Reach st (PoolSet st Pp q) Re bits q t) :
      y ∈ OS \ {x} := by
    refine ⟨hy, fun e => ?_⟩
    change y = x at e
    rw [e] at m hy
    obtain ⟨eq, live⟩ := noMap t m hy
    rw [eq] at reach
    rcases idle with idle | ⟨no1, no2⟩
    · rw [idle] at live
      cases live
    · exact reach.elim no1 no2
  have lookup' : VsLk st H (OS \ {x}) Pp Tb Te Kt Lv Re bits q := by
    refine ⟨fun t reach member outside => ?_, fun t reach member => ?_, fun t kernel y hy m => ?_,
      fun u hu y hy p size unm m => ?_, fun u hu p size unm => ?_, ⟨fun u hu p size unm => ?_,
      fun t reach member outside => ?_, lookup.vh.2.2⟩⟩
    · obtain ⟨y, hy, m⟩ := lookup.bk1 t reach member outside
      exact ⟨y, witness hy m (Or.inl reach), m⟩
    · obtain ⟨y, hy, m⟩ := lookup.bk2 t reach member
      exact ⟨y, witness hy m (Or.inr reach), m⟩
    · exact lookup.kt t kernel y hy.1 m
    · exact lookup.ex u hu.1 y hy.1 p size unm m
    · exact lookup.zr u hu.1 p size unm
    · exact lookup.vh.1 u hu.1 p size unm
    · rcases lookup.vh.2.1 t reach member outside with plain | ⟨R, obj, which, y, hy, a, eq⟩
      · exact Or.inl plain
      · exact Or.inr ⟨R, obj, which, y, notPt y hy eq (fun _ _ _ _ e => by cases e), a, eq⟩
  have root' : RootAgreement st (OS \ {x}) Pp q := by
    refine ⟨fun a raw entry => ?_, fun u hu y hy r a1 a2 t1 t2 c1 c2 => root.agree u hu.1 y hy.1 r a1 a2 t1 t2 c1 c2⟩
    obtain ⟨y, hy, backed⟩ := root.backed a raw entry
    refine ⟨y, notPt y hy rfl (fun p m b w e => ?_), backed⟩
    rw [e] at backed
    rcases backed with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;> cases e'
  have pools : S1aPoolCaps st H (OS \ {x}) Pt Pp q := by
    have full := h.poolCaps.zero table poolWord (fun y hy _ _ => by rw [caps y hy])
    refine ⟨fun i hi p word nz => ?_, fun y hy p b eq => full.cap y hy.1 p b eq, full.index, full.noZero⟩
    obtain ⟨active, member, obj, y, hy, b, eq, low⟩ := full.present i hi p word nz
    exact ⟨active, member, obj, y, notPt y hy eq (fun _ _ _ _ e => by cases e), b, eq, low⟩
  have back {tag a t : U64} {sh b : Nat} (path : S1aPath st Pp n q tag a sh b t) : S1aPath st Pp n s tag a sh b t := by
    refine path.back (fun _ _ e => e.back tab poolWord) (fun a raw entry kind => ?_)
      (fun _ _ _ _ _ old _ bd al => mem _ (Or.inl (h.pathWord old bd al)))
    obtain ⟨y, hy, backed⟩ := h.core.root.backed a raw entry
    rw [kind] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, backed⟩
    · cases bad
    · cases bad
    exact headers _ (by rw [h.highRoots]; exact ⟨y, hy, true, a, backed⟩)
  have full : S1aPathBacking st H OS Pp Tb Te Lv Re bits n q :=
    h.paths.shrink (fun _ _ _ _ _ path => back path)
      (fun _ _ _ _ _ path _ bd al => mem _ (Or.inl (h.pathWord (back path) bd al)))
      (fun _ _ _ _ _ _ _ y hy _ eq => ⟨y, hy, (caps y hy).trans eq⟩)
      (fun _ _ _ _ _ _ _ _ y hy _ _ _ _ _ => ⟨y, hy, caps y hy⟩)
  have typed1 {tag a t : U64} {sh b : Nat} (ne : tag ≠ 1#u64) (p : S1aPath st Pp n q tag a sh b t) :
      sh + 9 * Lv t = 39 := by
    have shape := full.tables _ _ _ _ _ p
    rw [ite_eq_right ne] at shape
    exact shape.2
  have typed2 {a t : U64} {sh b : Nat} (p : S1aPath st Pp n q 1#u64 a sh b t) :
      sh = 12 + 9 * Re t ∧ s1aTableWidth 1#u64 n sh ≤ 2 ^ bits t :=
    (show _ ∧ _ ∧ _ from full.tables _ _ _ _ _ p).2
  have highLv a raw (e : ActiveAsidRoot st Pp q a raw) (tag : raw &&& 3#u64 = 2#u64) :
      Lv (raw &&& ~~~3#u64) = 0 := by
    obtain ⟨_, o, _, ho, al, _, p, hp, _, word, nz⟩ := e
    subst raw
    exact ((stage1.pool p hp o ho al nz).2 tag).2
  have paths : S1aPathBacking st H (OS \ {x}) Pp Tb Te Lv Re bits n q := by
    refine ⟨full.tables, fun tag a sh b t path child => ?_, fun tag a sh va' t path o bound al range valid => ?_⟩
    · obtain ⟨y, hy, saved, eq, ref⟩ := full.children tag a sh b t path child
      refine ⟨y, ⟨hy, fun e => ?_⟩, saved, eq, ref⟩
      change y = x at e
      rw [e] at eq hy
      rw [caps x hy, cap] at eq
      injection eq with table' live _ _
      rcases idle with idle | ⟨no1, no2⟩
      · rw [idle] at live
        cases live
      subst table'
      by_cases stage : tag = 1#u64
      · subst tag
        exact no2 (path.toStage2 (fun _ _ _ p => typed2 p))
      · exact no1 (path.toStage1 stage (fun _ _ _ p => typed1 stage p) highLv)
    · obtain ⟨y, hy, sz, rights, dev, address, size, eq, ref, object⟩ :=
        full.leaves tag a sh va' t path o bound al range valid
      exact ⟨y, notPt y hy eq (fun _ _ _ _ e => by cases e), sz, rights, dev, address, size, eq, ref, object⟩
  have stage2' : S2TyR st n (PoolSet st Pp q) (HvRt st (OS \ {x}) q) Te Re bits q := by rw [highSame]; exact stage2
  exact h.zeroedOn heap kinds tab mem headers sub same lookup' root' stage1 stage2' pools paths

/-- Finalising a PageTable capability: `(Null, Null)`, and R2 over the other slots. -/
theorem S1aFin.pageTable (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hO : OSOK T Ω Sg OS)
    (vr : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s) Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (high : HvRt st OS s ⊆ Hr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa s) (mdb : MdbS st OS s) (hx : x ∈ OS)
    (cap : capA st s x = .PageTable ptr mapped asid va) {f : Bool}
    (final : cdt.is_final_capability_with_cap st s x (.PageTable ptr mapped asid va) = ok f) (a : A) :
    objects.finalise_cap st ar s a (.PageTable ptr mapped asid va) f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.2.1 x ⦄ := by
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits hPl.ipa s := M
  have kinds : KindA st OS s := by
    obtain ⟨_, _, _, hK, _, _⟩ := mdb
    exact hK
  rw [fin_cap_eq_obj (by simp)]
  unfold objects.finalise_cap_object
  dsimp only
  cases f
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨trivial, ?_⟩
    obtain ⟨y, hy, ne, same⟩ := is_final.pt_copy hO mdb R.capRefs hx cap final
    exact M.dropCopy hy ne same
  cases mapped
  · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨trivial, ?_⟩
    exact (R.dropPageTable heap kinds cap (TabKeep.refl s) (VsZ.refl s) (fun _ _ => rfl) (fun _ _ => rfl)
      R.core.lookup R.core.root R.core.stage1 R.core.stage2 (Or.inl rfl)).toDelM
  simp only [↓reduceIte]
  have here : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s) := place.monoHigh high
  have found := R.core.walk x hx ptr asid va cap
  have lookup := vspace.unmap_page_table.activeLookup hA hPl a vr hO heap R.pageTables R.eptRoots R.core here found
  have effects := vspace.unmap_page_table.activeUnr hA hPl a R.core here vr.al found
  refine WP.spec_bind (WP.spec_and lookup effects) ?_
  rintro ⟨out, a'⟩ ⟨⟨look, root, stage1, stage2, _, no2, no1⟩, words, headers, _, _, write⟩
  simp only at look root stage1 stage2 no2 no1 words headers write
  have writes := Wr0.w (fun b hb => vr.al b (Or.inl hb)) write
  have table : TabKeep st s out := ⟨writes.1, fun i => by
    rw [writes.1]
    exact writes.mem_eq (vr.al _ (Or.inr (asW_at _ i))) (fun p => ptKs _ p (asW_at _ i))⟩
  have caps : ∀ y ∈ OS, capA st out y = capA st s y := fun y hy => by
    have keep := capk_vsr vr hO (writes.mono fun _ hw => Or.inl hw) y hy
    rw [capA_eq, capA_eq] at keep
    exact okinj keep
  refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
  exact (R.dropPageTable heap kinds cap table words headers caps look root stage1 stage2 (Or.inr ⟨no1, no2⟩)).toDelM

end Fl4ProofsA64.P1.W7.R.ST
