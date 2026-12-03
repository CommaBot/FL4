/-
P1 (aarch64): full R2 after the exact PageTable Map effects.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapGrow
import Fl4ProofsA64.P1.S1aR2UnmapRoute

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s q : S}
  {slot ptr tag oldAsid oldVa : U64}

set_option maxHeartbeats 3900000 in
/-- The concrete Map inserts exactly the published table into the selected
stage's witnesses and preserves R2 on the same heap, slots and footprint. -/
theorem S1aR2.ofTableMap (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (member : slot ∈ OS) (old : capA st s slot = .PageTable ptr false oldAsid oldVa)
    (event : S1aTableMap st OS Pt Pp n tag s q slot ptr) :
    ∃ Tb' Te' Lv' Re' bits', S1aR2 st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' n q := by
  obtain ⟨a, va, saved, addr, word, level, path, above, invalid, valid, target, savedBase, write⟩ := event.edit
  obtain ⟨t, base, o, parent, width, al, position, baseAt, range⟩ := path.alignedAddress
  have paths := write.tablePaths h heap kinds ptKs member old path parent width al position range above invalid valid target
  rw [← baseAt, ← savedBase] at paths
  let Tb' := if tag = 1#u64 then Tb else insert ptr Tb
  let Lv' := if tag = 1#u64 then Lv else Function.update Lv ptr ((39 - level) / 9 + 1)
  let Te' := if tag = 1#u64 then insert ptr Te else Te
  let Re' := if tag = 1#u64 then Function.update Re ptr ((level - 12) / 9 - 1) else Re
  let bits' := if tag = 1#u64 then Function.update bits ptr 12 else bits
  refine ⟨Tb', Te', Lv', Re', bits', ?_⟩
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs path
  have pathBacking : S1aPathBacking st H OS Pp Tb' Te' Lv' Re' bits' n q :=
    paths.backing h heap kinds member old path above valid write
  have refs := write.tableCaps h heap kinds path member old
  have rootSlots := write.rootSlots h heap kinds path
  have teHeap : TeH H Te' Re' bits' n := by
    by_cases stage : tag = 1#u64
    · simpa only [Te', Re', bits', stage, ite_true] using h.growStage2Heap member old (stage ▸ path) above
    · simpa only [Te', Re', bits', stage, ite_false] using h.core.heap
  have place : S1aR2Place Pt (PoolSet st Pp q) Tb' Hr Te' Lv' bits' (L.ksb q) := by
    rw [tab.1, tab.poolSet_eq]
    by_cases stage : tag = 1#u64
    · simpa only [Tb', Te', Lv', bits', stage, ite_true] using h.growStage2Place heap member old
    · simpa only [Tb', Te', Lv', bits', stage, ite_false] using h.growStage1Place heap member old ((39 - level) / 9 + 1)
  have reflect (P : capability.Cap → Prop)
      (atInvoked : P (.PageTable ptr true a saved) ↔ P (.PageTable ptr false oldAsid oldVa))
      (x : U64) (hx : x ∈ OS) : P (capA st q x) ↔ P (capA st s x) := by
    by_cases eq : x = slot
    · rw [eq, write.cap, old]
      exact atInvoked
    · rw [write.other x hx eq]
  have same x (hx : x ∈ OS) (c : capability.Cap)
      (pre : c ≠ .PageTable ptr false oldAsid oldVa) (post : c ≠ .PageTable ptr true a saved) :
      capA st q x = c ↔ capA st s x = c :=
    reflect (· = c) ⟨fun e => (post e.symm).elim, fun e => (pre e.symm).elim⟩ x hx
  have root : RootAgreement st OS Pp q := by
    have rootCap x hx p a k := reflect (fun c => MappedAsidRoot c p a k) (by simp [MappedAsidRoot]) x hx
    constructor
    · intro asid raw e
      obtain ⟨x, hx, c⟩ := h.core.root.backed asid raw ((write.activeAsid h heap kinds ptKs path).1 e)
      exact ⟨x, hx, (rootCap x hx _ _ _).2 c⟩
    · intro x hx y hy p a b k k' c c'
      exact h.core.root.agree x hx y hy p a b k k' ((rootCap x hx p a k).1 c) ((rootCap y hy p b k').1 c')
  have keepHigh x (hx : x ∈ OS) p m a :
      capA st q x = .HighVSpace p m a ↔ capA st s x = .HighVSpace p m a :=
    same x hx _ (by intro e; cases e) (by intro e; cases e)
  have highSet : Hr = HvRt st OS q := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨x, hx, m, a, c⟩
    · exact ⟨x, hx, m, a, (keepHigh x hx p m a).2 c⟩
    · exact ⟨x, hx, m, a, (keepHigh x hx p m a).1 c⟩
  have highObj : HvObjects st H OS q := fun x hx p m a e =>
    h.highObjects x hx p m a ((keepHigh x hx p m a).1 e)
  have ept : EptPlaced st H OS Pt q := fun x hx p l m a v e =>
    h.eptRoots x hx p l m a v ((same x hx _ (by intro e; cases e) (by intro e; cases e)).1 e)
  have pageBase x (hx : x ∈ OS) p m a v (cap : capA st q x = .PageTable p m a v) :
      p ∈ Pt ∧ H p = some (.other 12) := by
    by_cases eq : x = slot
    · rw [eq, write.cap] at cap
      cases cap
      exact ⟨h.pageTables slot member ptr false oldAsid oldVa old, h.pageObjects slot member ptr false oldAsid oldVa old⟩
    · have prior := (write.other x hx eq).symm.trans cap
      exact ⟨h.pageTables x hx p m a v prior, h.pageObjects x hx p m a v prior⟩
  have header r (hr : r ∈ Hr) : L.mem q (wa r 4088#u64) = L.mem s (wa r 4088#u64) :=
    write.highHeader h heap kinds path hr 4088#u64 (by decide) (by decide)
  have link r (hr : r ∈ Hr) :
      wa (L.mem q (wa r 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa r 4096#u64 := by
    rw [header r hr]
    exact h.highLink r hr
  have oldUnmapped : UnmCap (capA st s slot) ptr 4096 := Or.inl ⟨rfl, oldAsid, oldVa, old⟩
  have noKernel := h.core.lookup.unmKt member oldUnmapped
  have closed t (ht : t ∈ Kt) (depth : Lv' t < 3) (o : U64) (bound : o.val < 4096)
      (al : o.val % 8 = 0) (valid : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    have ne : t ≠ ptr := fun e => noKernel (e ▸ ht)
    have kLevel : Lv' t = Lv t := by dsimp [Lv']; split <;> simp only [Function.update_of_ne ne]
    have address : PtW Pt (wa t o) := ⟨t, h.place.tables (h.kernelTables.1 ht), o, bound, al, rfl⟩
    rw [write.memory _ (Or.inl address) (h.pathOffKernel heap path ht o bound)] at valid ⊢
    exact h.kernelClosed t ht (kLevel ▸ depth) o bound al valid
  have priorUnmapped x (hx : x ∈ OS) p size (cap : UnmCap (capA st q x) p size) :
      UnmCap (capA st s x) p size ∧ x ≠ slot := by
    have different : x ≠ slot := by rintro rfl; simp [write.cap, UnmCap] at cap
    exact ⟨by simpa only [write.other x hx different] using cap, different⟩
  have oldMap x (hx : x ∈ OS) p (cap : MapV (capA st s x) p) : MapV (capA st q x) p := by
    have different : x ≠ slot := by rintro rfl; simp [old, MapV] at cap
    simpa only [write.other x hx different] using cap
  have newMapped : MapV (capA st q slot) ptr := Or.inl ⟨a, saved, write.cap⟩
  have raw1 := write.rawStage1 h heap kinds ptKs member old path target paths.empty
  have raw2 := write.rawStage2 h heap kinds ptKs member old path target paths.empty
  have lookup : VsLk st H OS Pp Tb' Te' Kt Lv' Re' bits' q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p reached _ hk
      rcases raw1 p reached with prior | ⟨_, rfl⟩
      · obtain ⟨x, hx, c⟩ := h.core.lookup.bk1 p prior (h.core.stage1.reachableMember prior) hk
        exact ⟨x, hx, oldMap x hx p c⟩
      · exact ⟨slot, member, newMapped⟩
    · intro p reached _
      rcases raw2 p reached with prior | ⟨_, rfl⟩
      · obtain ⟨x, hx, c⟩ := h.core.lookup.bk2 p prior (h.core.stage2.reachableMember prior)
        exact ⟨x, hx, oldMap x hx p c⟩
      · exact ⟨slot, member, newMapped⟩
    · intro p hk x hx cap
      by_cases eq : x = slot
      · simp [eq, write.cap, NamesV] at cap
        exact noKernel (cap ▸ hk)
      · exact h.core.lookup.kt p hk x hx (by simpa only [write.other x hx eq] using cap)
    · intro x hx y hy p size unm mapped
      obtain ⟨before, different⟩ := priorUnmapped x hx p size unm
      by_cases eq : y = slot
      · have sameBase : ptr = p := by simpa [eq, write.cap, MapV] using mapped
        have unmAtPtr : UnmCap (capA st s x) ptr size := sameBase.symm ▸ before
        rcases unmAtPtr with ⟨_, oldA, oldV, oldPage⟩ | ⟨_, oldA, oldV, oldEpt⟩
        · exact different (h.capRefs.unique slot member x hx (0, ptr) (by rw [old]; rfl)
            (by rw [oldPage]; rfl) (by rw [old]; rfl))
        · have two := (h.eptRoots x hx ptr 0#u64 false oldA oldV oldEpt).1
          rw [h.pageObjects slot member ptr false oldAsid oldVa old] at two
          cases two
      · exact h.core.lookup.ex x hx y hy p size before (by simpa only [write.other y hy eq] using mapped)
    · intro x hx p size cap o bound al
      have oldCap := (priorUnmapped x hx p size cap).1
      exact (write.keepUnmappedWord h heap path hx oldCap bound al).trans
        (h.core.lookup.zr x hx p size oldCap o bound al)
    · refine ⟨fun x hx p size cap => h.core.lookup.vh.1 x hx p size (priorUnmapped x hx p size cap).1, ?_, ?_⟩
      · intro p reached _ hk
        rcases raw1 p reached with prior | ⟨_, rfl⟩
        · rcases h.core.lookup.vh.2.1 p prior (h.core.stage1.reachableMember prior) hk with obj | ⟨r, obj, loc, x, hx, a, eq⟩
          · exact Or.inl obj
          · exact Or.inr ⟨r, obj, loc, x, hx, a, (keepHigh x hx r true a).2 eq⟩
        · exact Or.inl (h.pageObjects slot member _ false oldAsid oldVa old)
      · exact fun p _ hp => (teHeap p hp).1
  have kindPost : KindA st OS q := by
    apply kinds.keep
    intro x hx
    by_cases eq : x = slot
    · rw [eq, write.cap, old]
      exact ⟨⟨fun _ => RngKeyA.pt _ _ _ _, fun _ => RngKeyA.pt _ _ _ _⟩,
        fun _ => ⟨by rw [ptrA_pt, ptrA_pt], rfl⟩⟩
    · rw [write.other x hx eq]
      exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  have route : S1aRouteFacts st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' n q :=
    ⟨lookup, root, teHeap, pathBacking, refs, rootSlots, highSet, link, highObj, ept,
      (fun x hx p m a v eq => (pageBase x hx p m a v eq).2), closed⟩
  exact {
    core := ⟨lookup, route.recoverWalk heap kindPost, root,
      write.stage1Typed h heap kinds ptKs member old path target paths.empty,
      write.stage2Typed h heap kinds ptKs member old path target paths.empty, teHeap⟩
    place := place
    poolCaps := h.poolCaps.keep tab pools (fun x hx p a => same x hx _ (by intro e; cases e) (by intro e; cases e))
    capRefs := refs
    paths := pathBacking
    pageTables := fun x hx p m a v eq => (pageBase x hx p m a v eq).1
    footprint := h.footprint
    pageObjects := route.pageObjects
    nativeRoots := fun x hx p m a c => h.nativeRoots x hx p m a
      ((same x hx _ (by intro e; cases e) (by intro e; cases e)).1 c)
    eptRoots := ept
    highObjects := highObj
    highHeaders := fun x hx p m a c => by
      have live : p ∈ Hr := by rw [highSet]; exact ⟨x, hx, m, a, c⟩
      rw [header p live]
      exact h.highHeaders x hx p m a ((keepHigh x hx p m a).1 c)
    highLink := link
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := ⟨fun t ht => by
      by_cases stage : tag = 1#u64
      · simpa only [Tb', stage, ite_true] using h.kernelTables.1 ht
      · simpa only [Tb', stage, ite_false] using Set.mem_insert_of_mem ptr (h.kernelTables.1 ht),
      h.kernelTables.2⟩
    kernelClosed := closed
    rootSlots := rootSlots }

end Fl4ProofsA64.P1.W7.R.ST
