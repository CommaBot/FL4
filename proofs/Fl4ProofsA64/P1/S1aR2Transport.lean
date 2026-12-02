/-
P1 (aarch64): transports for the exact VSpace record.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Contract
import Fl4ProofsA64.P1.S1aR2Keep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {n : U64} {s s' : S}

/-- Preserving the words of surviving table edges preserves their paths. -/
theorem S1aPath.backIf {s s' : S} {Pp : Set U64} {n tag asid t : U64} {shift vaBase : Nat}
    (root : ∀ a raw, ActiveAsidRoot st Pp s' a raw → ActiveAsidRoot st Pp s a raw)
    (header : ∀ a raw, ActiveAsidRoot st Pp s a raw → raw &&& 3#u64 = 2#u64 →
      L.mem s' (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64))
    (word : ∀ k a sh va p, S1aPath st Pp n s k a sh va p →
      ∀ o : U64, o.val < s1aTableWidth k n sh → o.val % 8 = 0 →
      L.mem s' (wa p o) &&& 3#u64 = 3#u64 → L.mem s' (wa p o) = L.mem s (wa p o))
    (path : S1aPath st Pp n s' tag asid shift vaBase t) : S1aPath st Pp n s tag asid shift vaBase t := by
  induction path with
  | native entry tag => exact .native (root _ _ entry) tag
  | high entry tag valid =>
    have old := root _ _ entry
    rw [header _ _ old tag] at valid ⊢
    exact .high old tag valid
  | stage2 entry tag => exact .stage2 (root _ _ entry) tag
  | child _ depth width aligned range valid ih =>
    have keep := word _ _ _ _ _ ih _ width aligned valid
    rw [keep] at valid ⊢
    exact .child ih depth width aligned range valid

/-- A path in the next state also existed in the prior state when active roots
can only disappear and every walked descriptor is kept or cleared. -/
theorem S1aPath.back {s s' : S} {Pp : Set U64} {n tag asid t : U64} {shift vaBase : Nat}
    (root : ∀ a raw, ActiveAsidRoot st Pp s' a raw → ActiveAsidRoot st Pp s a raw)
    (header : ∀ a raw, ActiveAsidRoot st Pp s a raw → raw &&& 3#u64 = 2#u64 →
      L.mem s' (wa (raw &&& ~~~3#u64) 4088#u64) = L.mem s (wa (raw &&& ~~~3#u64) 4088#u64))
    (word : ∀ k a sh va p, S1aPath st Pp n s k a sh va p →
      ∀ o : U64, o.val < s1aTableWidth k n sh → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o) ∨ L.mem s' (wa p o) = 0#u64)
    (path : S1aPath st Pp n s' tag asid shift vaBase t) : S1aPath st Pp n s tag asid shift vaBase t :=
  path.backIf root header fun k a sh va p old o width aligned valid => by
    rcases word k a sh va p old o width aligned with eq | zero
    · exact eq
    · rw [zero] at valid
      exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) valid).elim

/-- Every descriptor the active user walk can read belongs to the shared footprint. -/
theorem S1aR2.pathWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {tag asid t o : U64} {sh va : Nat} (path : S1aPath st Pp n s tag asid sh va t)
    (bound : o.val < s1aTableWidth tag n sh) (aligned : o.val % 8 = 0) : PtW Pt (wa t o) := by
  have typed := h.paths.tables tag asid sh va t path
  by_cases stage : tag = 1#u64
  · rw [ite_eq_left stage] at typed
    exact ptw_mono h.place.granules
      (ptwb_gran h.place.stage2.sz ⟨t, typed.1, o, lt_of_lt_of_le bound typed.2.2, aligned, rfl⟩)
  · rw [ite_eq_right stage] at typed
    have size : s1aTableWidth tag n sh ≤ 4096 := by
      unfold s1aTableWidth
      split
      · split <;> decide
      · decide
    exact ⟨t, h.place.tables typed.1, o, lt_of_lt_of_le bound size, aligned, rfl⟩

private theorem S1aR2.headerWord (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {a raw : U64} (entry : ActiveAsidRoot st Pp s a raw) (kind : raw &&& 3#u64 = 2#u64) :
    PtW Pt (wa (raw &&& ~~~3#u64) 4088#u64) := by
  obtain ⟨x, hx, cap⟩ := h.core.root.backed a raw entry
  rw [kind] at cap
  rcases cap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
  · exact ((by decide : 2#u64 ≠ 0#u64) bad).elim
  · exact ((by decide : 2#u64 ≠ 1#u64) bad).elim
  · have live : (raw &&& ~~~3#u64) ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, true, a, cap⟩
    exact ⟨_, h.place.tables (h.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩

/-- Surviving paths keep their typing and backing through operations that only
remove translation edges. Child and frame witnesses use the concrete cap post. -/
theorem S1aPathBacking.shrink (h : S1aPathBacking st H OS Pp Tb Te Lv Re bits n s)
    (back : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → S1aPath st Pp n s tag a sh va t)
    (mem : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → ∀ o : U64,
      o.val < s1aTableWidth tag n sh → o.val % 8 = 0 →
      L.mem s' (wa t o) = L.mem s (wa t o) ∨ L.mem s' (wa t o) = 0#u64)
    (tables : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → sh < s1aTopShift tag n →
      ∀ x ∈ OS, ∀ address, capA st s x = .PageTable t true a address →
      ∃ y ∈ OS, capA st s' y = .PageTable t true a address)
    (frames : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → ∀ o : U64,
      L.mem s' (wa t o) = L.mem s (wa t o) →
      ∀ x ∈ OS, ∀ size rights dev address,
      capA st s x = .Frame (s1aLeafTarget (L.mem s (wa t o)) sh)
        size rights dev true (tag == 1#u64) a address →
      ∃ y ∈ OS, capA st s' y = capA st s x) :
    S1aPathBacking st H OS Pp Tb Te Lv Re bits n s' where
  tables tag a sh va t path := h.tables tag a sh va t (back tag a sh va t path)
  children tag a sh va t path child := by
    obtain ⟨x, hx, address, eq, ref⟩ := h.children tag a sh va t (back tag a sh va t path) child
    obtain ⟨y, hy, cap⟩ := tables tag a sh va t path child x hx address eq
    exact ⟨y, hy, address, cap, ref⟩
  leaves tag a sh va t path o ho al range valid := by
    rcases mem tag a sh va t path o ho al with word | zero
    · rw [word] at valid ⊢
      obtain ⟨x, hx, sz, rights, dev, address, size, eq, ref, obj⟩ :=
        h.leaves tag a sh va t (back tag a sh va t path) o ho al range valid
      obtain ⟨y, hy, cap⟩ := frames tag a sh va t path o word x hx sz rights dev address eq
      exact ⟨y, hy, sz, rights, dev, address, size, cap.trans eq, ref, obj⟩
    · rw [zero] at valid
      rcases valid with ⟨_, impossible⟩ | ⟨_, impossible⟩
      · exact ((by decide : (0#u64 &&& 3#u64) ≠ 3#u64) impossible).elim
      · exact ((by decide : (0#u64 &&& 3#u64) ≠ 1#u64) impossible).elim

/-- Exact pool-cap links survive when the ASID table and caps stay fixed and pool entries only clear. -/
theorem S1aPoolCaps.zero (h : S1aPoolCaps st H OS Pt Pp s)
    (table : TabKeep st s s')
    (poolWord : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o) ∨ L.mem s' (wa p o) = 0#u64)
    (cap : ∀ x ∈ OS, ∀ p a, capA st s' x = .AsidPool p a ↔ capA st s x = .AsidPool p a) :
    S1aPoolCaps st H OS Pt Pp s' where
  present i hi p word nz := by
    obtain ⟨hp, placed, obj, x, hx, a, eq, low⟩ := h.present i hi p ((table.2 i).symm.trans word) nz
    exact ⟨hp, placed, obj, x, hx, a, (cap x hx p a).2 eq, low⟩
  cap x hx p a eq := by
    obtain ⟨i, hi, low, nz, word⟩ := h.cap x hx p a ((cap x hx p a).1 eq)
    exact ⟨i, hi, low, nz, (table.2 i).trans word⟩
  index i j p hi hj nz wi wj :=
    h.index i j p hi hj nz ((table.2 i).symm.trans wi) ((table.2 j).symm.trans wj)
  noZero raw entry := h.noZero raw (entry.back table.toDel poolWord)

/-- Exact pool-cap links survive when the table, its pool words, and its caps stay fixed. -/
theorem S1aPoolCaps.keep (h : S1aPoolCaps st H OS Pt Pp s)
    (table : TabKeep st s s')
    (poolWord : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o))
    (cap : ∀ x ∈ OS, ∀ p a, capA st s' x = .AsidPool p a ↔ capA st s x = .AsidPool p a) :
    S1aPoolCaps st H OS Pt Pp s' :=
  h.zero table (fun p hp o ho al => Or.inl (poolWord p hp o ho al)) cap

/-- Root slots are preserved when old root capabilities survive and the relevant
words are kept or cleared. The surviving slots may have moved or been removed. -/
theorem S1aR2.rootSlotsOfZero {OS' : Set U64} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (caps : ∀ x ∈ OS', R2TableCap (capA st s' x) → ∃ y ∈ OS, capA st s y = capA st s' x)
    (mem : ∀ b, PtW Pt b → L.mem s' b = L.mem s b ∨ L.mem s' b = 0#u64) :
    S1aRootSlots st OS' Kt n s' := by
  have source x (hx : x ∈ OS') c (kind : R2TableCap c) (eq : capA st s' x = c) :=
    caps x hx (eq.symm ▸ kind)
  constructor
  · intro x hx p m a cap o bound al
    obtain ⟨y, hy, before⟩ := source x hx (.Pml4 p m a) trivial cap
    have old := before.trans cap
    have placed := (h.nativeRoots y hy p m a old).2
    exact (mem _ ⟨p, placed, o, bound.2, al, rfl⟩).elim
      (·.trans (h.rootSlots.native y hy p m a old o bound al)) id
  · intro x hx p m a v cap o bound al
    obtain ⟨y, hy, before⟩ := source x hx (.Ept p 0#u64 m a v) trivial cap
    have old := before.trans cap
    have placed := (h.eptRoots y hy p 0#u64 m a v old).2
    have word : PtWb {p} (fun _ => 13) (wa p o) :=
      ⟨p, Set.mem_singleton p, o, bound.2, al, rfl⟩
    have address := ptw_mono placed (ptwb_gran (fun _ _ => Or.inr rfl) word)
    exact (mem _ address).elim (·.trans (h.rootSlots.stage2 y hy p m a v old o bound al)) id
  · intro x hx p m a cap o bound al tag
    obtain ⟨y, hy, before⟩ := source x hx (.HighVSpace p m a) trivial cap
    have old := before.trans cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, m, a, old⟩
    rcases mem _ ⟨p, h.place.tables (h.place.high.sub live), o, by omega, al, rfl⟩ with same | empty
    · rw [same] at tag ⊢
      exact h.rootSlots.highCopies y hy p m a old o bound al tag
    · rw [empty] at tag
      cases tag
  · intro x hx p m a cap o bound al
    obtain ⟨y, hy, before⟩ := source x hx (.HighVSpace p m a) trivial cap
    have old := before.trans cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, m, a, old⟩
    have placed := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
    exact (mem _ ⟨_, placed, o, bound.1, al, rfl⟩).elim
      (·.trans (h.rootSlots.highPrivate y hy p m a old o bound al)) id

/-- Exact R2 transport through a fixed-footprint and fixed-capability post. -/
theorem S1aR2.keep (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (core : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s')
    (base : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s')
    (caps : ∀ x ∈ OS, capA st s' x = capA st s x) :
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' := by
  have table : TabKeep st s s' :=
    ⟨base, fun i => by rw [base]; exact mem _ (Or.inr (asW_at _ i))⟩
  have poolWord p (hp : p ∈ PoolSet st Pp s) o (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem s' (wa p o) = L.mem s (wa p o) :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have rootBack : ∀ a raw, ActiveAsidRoot st Pp s' a raw → ActiveAsidRoot st Pp s a raw :=
    fun _ _ entry => entry.back table.toDel (fun p hp o ho al => Or.inl (poolWord p hp o ho al))
  have pathBack : ∀ tag a sh va t, S1aPath st Pp n s' tag a sh va t → S1aPath st Pp n s tag a sh va t :=
    fun _ _ _ _ _ path => path.back rootBack
      (fun _ _ root tag => mem _ (Or.inl (h.headerWord root tag)))
      (fun _ _ _ _ _ old _ bd al => Or.inl (mem _ (Or.inl (h.pathWord old bd al))))
  have keepHeader p (hp : p ∈ Hr) : L.mem s' (wa p 4088#u64) = L.mem s (wa p 4088#u64) :=
    mem _ (Or.inl ⟨p, h.place.tables (h.place.high.sub hp), 4088#u64, by decide, by decide, rfl⟩)
  have keepHigh : HvRt st OS s' = HvRt st OS s := by
    ext p
    constructor <;> rintro ⟨x, hx, m, a, eq⟩
    · exact ⟨x, hx, m, a, (caps x hx).symm.trans eq⟩
    · exact ⟨x, hx, m, a, (caps x hx).trans eq⟩
  refine {
    core := core
    place := by rw [base, table.poolSet_eq]; exact h.place
    poolCaps := h.poolCaps.keep table poolWord (fun x hx _ _ => by rw [caps x hx])
    capRefs := ?_
    paths := h.paths.shrink pathBack
      (fun tag a sh va t path _ bd al => Or.inl (mem _ (Or.inl (h.pathWord (pathBack tag a sh va t path) bd al))))
      (fun _ _ _ _ _ _ _ x hx _ eq => ⟨x, hx, (caps x hx).trans eq⟩)
      (fun _ _ _ _ _ _ _ _ x hx _ _ _ _ _ => ⟨x, hx, caps x hx⟩)
    pageTables := fun x hx p m a v eq => h.pageTables x hx p m a v ((caps x hx).symm.trans eq)
    footprint := h.footprint
    pageObjects := fun x hx p m a v eq => h.pageObjects x hx p m a v ((caps x hx).symm.trans eq)
    nativeRoots := fun x hx p m a eq => h.nativeRoots x hx p m a ((caps x hx).symm.trans eq)
    eptRoots := ?_
    highObjects := ?_
    highHeaders := ?_
    highLink := fun p hp => by rw [keepHeader p hp]; exact h.highLink p hp
    highRoots := h.highRoots.trans keepHigh.symm
    highFootprint := h.highFootprint
    kernelTables := h.kernelTables
    kernelClosed := ?_
    rootSlots := h.rootSlotsOfZero (fun x hx _ => ⟨x, hx, (caps x hx).symm⟩)
      (fun b hb => Or.inl (mem b (Or.inl hb)))
  }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy k kx ky
      rw [caps x hx] at kx
      rw [caps y hy] at ky
      rw [caps x hx, caps y hy]
      exact h.capRefs.references x hx y hy k kx ky
    · intro x hx y hy k kx ky empty
      rw [caps x hx] at kx empty
      rw [caps y hy] at ky
      exact h.capRefs.unique x hx y hy k kx ky empty
    · intro x hx p a eq o ho al
      have old := (caps x hx).symm.trans eq
      rw [mem _ (Or.inl ⟨p, (h.nativeRoots x hx p false a old).2, o, ho, al, rfl⟩)]
      exact h.capRefs.nativeEmpty x hx p a old o ho al
    · intro x hx p a eq o ho al
      have old := (caps x hx).symm.trans eq
      have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, false, a, old⟩
      have granule := h.highFootprint ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
      rw [mem _ (Or.inl ⟨_, granule, o, ho, al, rfl⟩)]
      exact h.capRefs.highEmpty x hx p a old o ho al
  · intro x hx
    rw [caps x hx]
    exact h.eptRoots x hx
  · intro x hx p m a eq
    exact h.highObjects x hx p m a ((caps x hx).symm.trans eq)
  · intro x hx p m a eq
    have old := (caps x hx).symm.trans eq
    have hp : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, old⟩
    rw [keepHeader p hp]
    exact h.highHeaders x hx p m a old
  · intro t ht level o ho al valid
    rw [mem _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩)] at valid ⊢
    exact h.kernelClosed t ht level o ho al valid

section keeping

variable {Cs Vc Ub U Ac : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot lbl : U64}

/-- The keeping dispatcher arms whose post keeps every capability transport the full record. -/
theorem syscall.decode_invocation.keepingExactR2 (hA : P0.ArchTotal ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (source : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256)
    (sc : L.mem s (scA (L.curW s)) ≠ 0#u64) (arm : DecArmKK3 cap lbl)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.armKK3At hA I D P B Y source hks mcp sc a arm len blk call don fp buf)
    (fun _ ⟨_, _, slots, mem⟩ => ?_)
  have frozen : ∀ x ∈ OS, capA st _ x = capA st s x := fun _ hx => slots.capA hx
  have unmapped := h.eptRoots.unmZ h.core P.heap h.pageTables
  exact h.keep (h.core.ofKeepingArm place I unmapped mem (R2CapImage.keep frozen))
    mem.1 (mem.vsKeep I.del.vr I.fu) frozen

/-- Cache-only dispatch, including rejected legacy caps, keeps the exact record. -/
theorem syscall.decode_invocation.cacheExactR2
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hA : P0.ArchTotal ar) (a : A) (arm : DecArmR2Cache cap lbl)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' ⦄ := by
  refine syscall.decode_invocation.cacheInvariant h ?_ hA a arm len slot blk call don fp buf
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.restartR2 h.core place I D)
    (sched.set_thread_state.unmMid I D)) (fun _ ⟨core, mid, mem⟩ => ?_)
  exact h.keep core mid.tz.1 mem (fun _ hx => mid.k.capA hx)

end keeping

end Fl4ProofsA64.P1.W7.R.ST
