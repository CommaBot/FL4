/-
P1 (aarch64): full R2 preservation at the concrete ASIDPool Assign dispatcher.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignLookup

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

set_option maxHeartbeats 3700000 in
/-- Assign grows the selected table witnesses on the original heap, slots and footprint. -/
theorem S1aR2.ofAssign
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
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
    ev.pathBacking h heap named kinds tab (fun _ _ _ _ _ => ev.geometry h heap named kinds tab W.ty.1)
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
      ev.stage1Typing h heap kinds tab W.ty.1, ev.stage2Typing h heap kinds tab, typedHeap⟩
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

/-- The concrete Assign dispatch preserves R2 on all outcomes, using the existing HighVSpace typing. -/
theorem syscall.decode_invocation.assignExactR2
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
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
  · exact h.ofAssign W P.heap named kinds ptKs ev

end dispatch

end Fl4ProofsA64.P1.W7.R.ST
