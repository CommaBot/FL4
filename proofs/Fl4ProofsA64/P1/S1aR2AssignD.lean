/-
P1 (aarch64, A64-S1A gen 41): ASIDPool Assign keeps R2 from the assigned root's descriptor facts alone.

`S1aR2.ofAssign` reads the full `VsTy` only at the newly reachable tables of a tag-2 Assign: the root, its private
level-1 table and the kernel tables (`S1aAssignRawStage1`). `S1aAssignDesc` is `VsTy.desc` at exactly those tables;
`highChildD`, `stage1TypingD`, `geometryD`, `ofAssignD` and `assignExactR2D` are the old lemmas over it (same
proofs). Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignPost
import Fl4ProofsA64.P1.S1aR2AssignPlace

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

variable (st) in
/-- **`VsTy.desc` at the tables a tag-2 Assign of `root` makes reachable**: the root, its private level-1 table and
the kernel tables. -/
def S1aAssignDesc (Tb Kt : Set U64) (Lv : U64 → Nat) (s : S) (root : U64) : Prop :=
  ∀ p, (p = root ∨ p = wa root 4096#u64 ∨ p ∈ Kt) → p ∈ Tb → Lv p < 3 → ∀ o : U64, o.val < 4096 →
    o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Tb ∧
      Lv (wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = Lv p + 1

/-- The full typing gives the descriptor facts. -/
theorem VsTy.assignDesc {kb : U64} (ty : VsTy st kb Pp Tb Lv s) (r : U64) : S1aAssignDesc st Tb Kt Lv s r :=
  fun p _ member level o width al edge => ty.desc p member level o width al edge

/-- `highChild` from the Assign root's descriptor facts. -/
theorem S1aAssignWrite.highChildD
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (dsc : S1aAssignDesc st Tb Kt Lv s root) (tg : tag = 2#u64) :
    wa root 4096#u64 ∈ Tb ∧ Lv (wa root 4096#u64) = 1 := by
  have member := ev.highMember h tg
  have level := h.place.high.lv root member
  have edge := h.core.stage2.hi root member
  have child := dsc root (Or.inl rfl) (h.place.high.sub member) (by omega) 4088#u64 (by decide) (by decide) edge
  simpa only [h.highLink root member, level, Nat.zero_add] using child

set_option maxHeartbeats 3500000 in
/-- `stage1Typing` from the Assign root's descriptor facts. -/
theorem S1aAssignWrite.stage1TypingD
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (table : TabKeep st s q) (dsc : tag = 2#u64 → S1aAssignDesc st Tb Kt Lv s root) :
    VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ (s1aAssignTables tag root Tb) (s1aAssignLv tag root Lv) q := by
  refine ⟨?_, ?_, ?_⟩
  · intro o lo hi al nz
    have kept := table.off lo hi al
    rw [kept] at nz ⊢
    exact table.poolSet_eq.symm ▸ h.core.stage1.tbl o lo hi al nz
  · intro p live o width al nz
    rw [table.poolSet_eq] at live
    exact ev.stage1RootTyping h heap kinds live width al nz
  · intro p member path level o width al edge
    rcases ev.rawStage1 h heap kinds table path with prior | ⟨tg, rfl⟩ | ⟨tg, which⟩
    · have priorMember := h.core.stage1.reachableMember prior
      have loc : PtW Pt (wa p o) := ⟨p, h.place.tables priorMember, o, width, al, rfl⟩
      have kept := ev.edgeKept h heap loc edge
      rw [(ev.stage1KeepType h heap kinds prior).2] at level
      have parentDepth := (ev.stage1KeepType h heap kinds prior).2
      rw [parentDepth]
      rw [kept] at edge ⊢
      obtain ⟨child, same⟩ := ev.stage1KeepType h heap kinds (.step prior level width al edge)
      exact ⟨child, same.trans (h.core.stage1.desc p priorMember prior level o width al edge).2⟩
    · exact (ev.nativeNoEdge h heap tg width al edge).elim
    · have unchanged : s1aAssignLv tag root Lv = Lv := by simp [s1aAssignLv, tg]
      have sameTables : s1aAssignTables tag root Tb = Tb := by simp [s1aAssignTables, tg]
      rw [sameTables] at member
      rw [unchanged] at level
      have loc : PtW Pt (wa p o) := ⟨p, h.place.tables member, o, width, al, rfl⟩
      have kept := ev.edgeKept h heap loc edge
      rw [kept] at edge
      rw [kept, unchanged, sameTables]
      exact dsc tg p which member level o width al edge

set_option maxHeartbeats 3300000 in
theorem S1aAssignWrite.geometryD
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (named : PoolNamed st OS s) (kinds : KindA st OS s) (table : TabKeep st s q)
    (dsc : tag = 2#u64 → S1aAssignDesc st Tb Kt Lv s root)
    {k a t : U64} {sh b : Nat} (path : S1aPath st Pp n q k a sh b t) :
    if k = 1#u64 then
      t ∈ s1aAssignEpt tag root Te ∧ sh = 12 + 9 * s1aAssignRe tag root n Re t ∧
        s1aTableWidth k n sh ≤ 2 ^ s1aAssignBits tag root bits t
    else t ∈ s1aAssignTables tag root Tb ∧ sh + 9 * s1aAssignLv tag root Lv t = 39 := by
  rcases ev.pathCases h heap named kinds table path with old | fresh
  · have typed := h.paths.tables k a sh b t old
    by_cases stage : k = 1#u64
    · subst k
      rw [if_pos rfl] at typed ⊢
      have reach := old.toStage2 fun sh' b' t' earlier =>
        (show _ ∧ _ ∧ _ from h.paths.tables 1#u64 a sh' b' t' earlier).2
      obtain ⟨m, depth, storage⟩ := ev.stage2KeepType h reach
      rw [depth, storage]
      exact ⟨m, typed.2⟩
    · rw [if_neg stage] at typed ⊢
      have priorDepth (sh' b' : Nat) (t' : U64) (earlier : S1aPath st Pp n s k a sh' b' t') :
          sh' + 9 * Lv t' = 39 := by
        have geom := h.paths.tables k a sh' b' t' earlier
        rw [if_neg stage] at geom
        exact geom.2
      have highDepth (id raw : U64) (entry : ActiveAsidRoot st Pp s id raw) (tg : raw &&& 3#u64 = 2#u64) :
          Lv (raw &&& ~~~3#u64) = 0 := by
        obtain ⟨_, o, _, width, al, _, p, hp, _, word, nz⟩ := entry
        rw [← word] at tg ⊢
        exact ((h.core.stage1.pool p hp o width al (fun zero => nz (word ▸ zero))).2 tg).2
      have reach := old.toStage1 stage priorDepth highDepth
      obtain ⟨m, depth⟩ := ev.stage1KeepType h heap kinds reach
      rw [depth]
      exact ⟨m, typed.2⟩
  · obtain ⟨stage, id, depth, _, base⟩ := fresh
    subst k a sh t
    rcases ev.before with ⟨tg, _⟩ | ⟨tg, _⟩ | ⟨tg, _⟩
    · subst tag
      norm_num [s1aAssignTables, s1aAssignLv, s1aTopShift,
        show (0#u64 : U64) ≠ 1#u64 by decide, show (0#u64 : U64) ≠ 2#u64 by decide]
    · obtain ⟨member, level⟩ := ev.highChildD h (dsc tg) tg
      simp [tg, s1aAssignTables, s1aAssignLv, s1aTopShift, member, level]
    · subst tag
      have width := s1aTableWidth.leStorage 1#u64 n (s1aTopShift 1#u64 n)
      simp only [s1aTableStorage, and_self, ite_true] at width
      have top : s1aTopShift 1#u64 n = 12 + 9 * (s2lv n - 1) := by
        simp only [s1aTopShift, s2lv, show (1#u64 : U64) ≠ 0#u64 by decide,
          show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
        split <;> decide
      simpa [s1aAssignEpt, s1aAssignRe, s1aAssignBits, top] using width

set_option maxHeartbeats 3700000 in
/-- Assign grows the selected table witnesses on the original heap, slots and footprint. -/
theorem S1aR2.ofAssignD
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (dsc : tag = 2#u64 → S1aAssignDesc st Tb Kt Lv s root)
    (heap : HeapOK H) (named : PoolNamed st OS s) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) :
    ∃ Tb' Te' Lv' Re' bits', S1aR2 st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' n q := by
  let Tb' := s1aAssignTables tag root Tb
  let Te' := s1aAssignEpt tag root Te
  let Lv' := s1aAssignLv tag root Lv
  let Re' := s1aAssignRe tag root n Re
  let bits' := s1aAssignBits tag root bits
  refine ⟨Tb', Te', Lv', Re', bits', ?_⟩
  have tab := ev.table h ptKs
  obtain ⟨granules, size, typedHeap⟩ := ev.stage2Placement h heap kinds
  obtain ⟨tables, highPlace⟩ := ev.stage1Placement h heap
  have lookup := ev.lookup h heap kinds tab typedHeap
  have agree := ev.rootAgreement h heap named kinds tab
  have exactPaths : S1aPathBacking st H OS Pp Tb' Te' Lv' Re' bits' n q :=
    ev.pathBacking h heap named kinds tab (fun _ _ _ _ _ => ev.geometryD h heap named kinds tab dsc)
  have highSet : Hr = HvRt st OS q := h.highRoots.trans ev.highSet
  have header p (live : p ∈ Hr) : L.mem q (wa p 4088#u64) = L.mem s (wa p 4088#u64) :=
    ev.highHeader h heap kinds p live 4088#u64 (by decide) (by decide)
  have highObj : HvObjects st H OS q := by
    intro y hy p m a cap
    obtain ⟨oldM, oldA, prior⟩ := ev.highSource hy cap
    exact h.highObjects y hy p oldM oldA prior
  have ept : EptPlaced st H OS Pt q := by
    intro y hy p l m a v cap
    obtain ⟨oldM, oldA, oldV, prior⟩ := ev.eptSource hy cap
    exact h.eptRoots y hy p l oldM oldA oldV prior
  have kernelMember : Kt ⊆ Tb' := by
    intro t ht
    have member := h.kernelTables.1 ht
    dsimp [Tb', s1aAssignTables]
    split
    · exact Set.mem_insert_of_mem _ member
    · exact member
  have closed t (ht : t ∈ Kt) (depth : Lv' t < 3) (o : U64) (width : o.val < 4096) (al : o.val % 8 = 0)
      (edge : L.mem q (wa t o) &&& 3#u64 = 3#u64) :
      wa (L.mem q (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt := by
    have level : Lv' t = Lv t := by
      dsimp [Lv', s1aAssignLv]
      split
      · rename_i stage
        apply Function.update_of_ne
        intro eq
        obtain ⟨a, cap⟩ := ev.nativeCap stage
        exact h.core.lookup.kt t ht x ev.rootSlot (Or.inr (Or.inl ⟨false, a, eq.symm ▸ cap⟩))
      · rfl
    rw [level] at depth
    have loc : PtW Pt (wa t o) := ⟨t, h.place.tables (h.kernelTables.1 ht), o, width, al, rfl⟩
    have kept := ev.edgeKept h heap loc edge
    rw [kept] at edge ⊢
    exact h.kernelClosed t ht depth o width al edge
  have routes : S1aRouteFacts st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' n q :=
    ⟨lookup, agree, typedHeap, exactPaths, ev.tableCaps h heap kinds, ev.rootSlots h heap kinds, highSet,
      (fun p live => by rw [header p live]; exact h.highLink p live), highObj, ept,
      (fun y hy p m a v cap => h.pageObjects y hy p m a v ((ev.pageTableIff hy).mp cap)), closed⟩
  exact {
    core := ⟨lookup, routes.recoverWalk heap (ev.kindPost kinds), agree,
      ev.stage1TypingD h heap kinds tab dsc, ev.stage2Typing h heap kinds tab, typedHeap⟩
    place := by rw [tab.1, tab.poolSet_eq]; exact ⟨h.place.pools, tables, granules, highPlace, size⟩
    poolCaps := ev.poolCaps h heap named tab
    capRefs := routes.capRefs
    paths := exactPaths
    pageTables := fun y hy p m a v cap => h.pageTables y hy p m a v ((ev.pageTableIff hy).mp cap)
    footprint := h.footprint
    pageObjects := routes.pageObjects
    nativeRoots := fun y hy p m a cap => by
      obtain ⟨oldM, oldA, prior⟩ := ev.nativeSource hy cap
      exact h.nativeRoots y hy p oldM oldA prior
    eptRoots := ept
    highObjects := highObj
    highHeaders := fun y hy p m a cap => by
      have member : p ∈ Hr := by rw [highSet]; exact ⟨y, hy, m, a, cap⟩
      rw [header p member]
      exact h.core.stage2.hi p member
    highLink := routes.highLink
    highRoots := highSet
    highFootprint := h.highFootprint
    kernelTables := ⟨kernelMember, h.kernelTables.2⟩
    kernelClosed := closed
    rootSlots := routes.rootSlots }

section dispatch

variable {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64} {ia ie : Nat}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot base : U64}

/-- The concrete Assign dispatch preserves R2 on all outcomes, from the assigned root's descriptor facts. -/
theorem syscall.decode_invocation.assignExactR2D
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (dsc : ∀ y ∈ OS, ∀ r a, capA st s y = .HighVSpace r false a → S1aAssignDesc st Tb Kt Lv s r)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pool base) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (src : obj.Slot.cap st slot s = ok (.AsidPool pool base))
    (named : PoolNamed st OS s) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign len slot
      (.AsidPool pool base) blk call don fp buf extra ⦃ _ q _ =>
      ∃ Tb' Te' Lv' Re' bits', S1aR2 st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' n q ⦄ := by
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_mono (vspace.decode.assignExactWrite h vr D P src a len buf call) ?_
  rintro ⟨_, q, _⟩ (reject | ⟨x, root, tag, asid, index, off, ev⟩)
  · change q = s at reject
    subst q
    exact ⟨Tb, Te, Lv, Re, bits, h⟩
  · exact h.ofAssignD (fun tg => let ⟨a, c⟩ := ev.highCap tg; dsc x ev.rootSlot root a c) P.heap named kinds ptKs ev

end dispatch

end Fl4ProofsA64.P1.W7.R.ST
