/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, S0a): **the VSpace contract-tightening record `VsUniqA`** (a field of
`JAtZA`, next to `pml`; handoff `a64p5-vsinv-step0.md`).

* `WalkSlotA`: the slots on the walk of an address `va` from a root table, through valid table descriptors of the
  tracked tables (`P`).
* `S2EntryA` (moved here from `Stage3ArmPtUnmT2A`): the entry words of the reachable Stage-2 tables.
* `VsUniqA` (cap-universal, conditional on a *reachable* reference):
  `t2` — a mapped page-table cap `(ptr, asid, va)` of a Stage-2 table: every reachable valid table descriptor naming
  `ptr` lies on the walk of `va` from the Stage-2 root installed at `asid` (so the unmap of the cap clears it; replaces
  the former case premises `PtUniqT2A` and "root kind ≠ stage1");
  `s1` — the same for a Stage-1 / high-window table (S1 shrink);
  `out` — an unmapped page-table cap names an untracked table (`ptr ∉ S1 ∪ T2`).
* Generic frames `VsUniqA.ofNoPt`, `of_frame` (same ghosts; words kept on the footprint, ASID table and pools kept, caps
  unchanged or no page-table cap).

No named premise. New module.
-/
import Fl4ProofsA64.P3.StateRelA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P3.ExtVsDefA
import Fl4ProofsA64.P3.VsUClosedA
import Fl4ProofsA64.P1.MdbRoot
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The index of `va` at shift `sh` in a table of `n` entries. -/
def walkIdx (va : U64) (sh n : Nat) : U64 := ⟨BitVec.ofNat 64 (va.val / 2 ^ sh % n)⟩

/-- **The slots on the walk of `va`** from the table `t` (shift `sh`, `n` entries): the slot of `va` in `t`, and the
walk's slots in the child tables reached through valid table descriptors of the tracked tables `P`. -/
inductive WalkSlotA (P : U64 → Prop) (mem : U64 → U64) (va : U64) : U64 → Nat → Nat → U64 → Prop
  | here (t : U64) (sh n : Nat) : WalkSlotA P mem va t sh n (peAF t (walkIdx va sh n))
  | down (t : U64) (sh n : Nat) (w : U64) :
      (mem (peAF t (walkIdx va sh n)) &&& 3#u64) = 3#u64 → 12 < sh →
      P (dTabA (mem (peAF t (walkIdx va sh n)))) →
      WalkSlotA P mem va (dTabA (mem (peAF t (walkIdx va sh n)))) (sh - 9) 512 w →
      WalkSlotA P mem va t sh n w

/-- A walk reads only the words `hq` keeps (the start table at its size, the tracked tables at 512 entries). -/
theorem WalkSlotA.of_mem {P : U64 → Prop} {mem mem' : U64 → U64} {va t w : U64} {sh n : Nat}
    (h : WalkSlotA P mem' va t sh n w)
    (hq : ∀ t' sh' n', ((t' = t ∧ n' = n) ∨ (P t' ∧ n' = 512)) →
      mem' (peAF t' (walkIdx va sh' n')) = mem (peAF t' (walkIdx va sh' n'))) :
    WalkSlotA P mem va t sh n w := by
  induction h with
  | here t sh n => exact .here t sh n
  | @down t sh n w h3 h12 hP hw ih =>
    have e := hq t sh n (Or.inl ⟨rfl, rfl⟩)
    have ih' := ih (fun t' sh' n' hh => by
      rcases hh with ⟨rfl, rfl⟩ | hh
      · exact hq _ _ _ (Or.inr ⟨hP, rfl⟩)
      · exact hq _ _ _ (Or.inr hh))
    refine .down t sh n w ?_ h12 ?_ ?_
    · rw [← e]; exact h3
    · rw [← e]; exact hP
    · rw [← e]; exact ih'

/-- The reverse direction (`mem'` and `mem` swapped). -/
theorem WalkSlotA.of_mem' {P : U64 → Prop} {mem mem' : U64 → U64} {va t w : U64} {sh n : Nat}
    (h : WalkSlotA P mem va t sh n w)
    (hq : ∀ t' sh' n', ((t' = t ∧ n' = n) ∨ (P t' ∧ n' = 512)) →
      mem' (peAF t' (walkIdx va sh' n')) = mem (peAF t' (walkIdx va sh' n'))) :
    WalkSlotA P mem' va t sh n w :=
  WalkSlotA.of_mem (mem := mem') (mem' := mem) h fun t' sh' n' hh => (hq t' sh' n' hh).symm

/-- **The entry words of the reachable Stage-2 tables** (root entries of an active root, entries of a reachable
table `t ∈ T2` above the leaf level). -/
def S2EntryA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (w : U64) : Prop :=
  (∃ r i : U64, ActiveS2RootA Pp X σ r ∧ i.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ w = peAF r i) ∨
  (∃ t i : U64, S2ReachA Pp X T2 Sh2 mem σ t ∧ t ∈ T2 ∧ 12 < Sh2 t ∧ i.val < 512 ∧ w = peAF t i)

/-- The Stage-2 root installed at `asid` (`ActiveS2RootA` at a given ASID). -/
def S2RootOfAsidA (Pp X : Set U64) (σ : Fl4SpecA64.State Unit) (asid : U64) (r : U64) : Prop :=
  r ∈ X ∧ ∃ (p : U64) (f : Fl4SpecA64.AsidPool),
    0 < BitVec.ofNat 16 asid.val ∧ p ∈ Pp ∧
    σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 asid.val)) = some (specPtr p) ∧
    σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
    f (Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 asid.val)) = some (.asidPoolVSpace (specPtr r))

/-- **A root-kind cap of `r`** (A′, `rootOnce`): a Stage-1 `Pml4`, a level-zero `Ept` or a `HighVSpace` cap. -/
def RootKindA (r : U64) (c : capability.Cap) : Prop :=
  (∃ mp asid, c = .Pml4 r mp asid) ∨ (∃ mp asid va, c = .Ept r 0#u64 mp asid va) ∨
    (∃ mp asid, c = .HighVSpace r mp asid)

/-- An UNMAPPED root-kind cap of `r` (not yet assigned to an ASID). -/
def RootUnmA (r : U64) (c : capability.Cap) : Prop :=
  (∃ asid, c = .Pml4 r false asid) ∨ (∃ asid va, c = .Ept r 0#u64 false asid va) ∨
    (∃ asid, c = .HighVSpace r false asid)

theorem RootUnmA.kind {r : U64} {c : capability.Cap} (h : RootUnmA r c) : RootKindA r c := by
  rcases h with ⟨a, rfl⟩ | ⟨a, v, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)

/-- A cap that is no root-kind cap. -/
def NoRootKindA (c : capability.Cap) : Prop := ∀ r, ¬ RootKindA r c

/-- A cap that is neither a page-table cap nor a root-kind cap. -/
def NoVsCapA (c : capability.Cap) : Prop :=
  (∀ ptr asid va : U64, ∀ mp : Bool, c ≠ .PageTable ptr mp asid va) ∧ NoRootKindA c

theorem NoRootKindA.null : NoRootKindA .Null := by
  intro r h
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem NoRootKindA.of_ne {c : capability.Cap} (h : ∀ r mp asid, c ≠ .Pml4 r mp asid)
    (h2 : ∀ r mp asid va, c ≠ .Ept r 0#u64 mp asid va) (h3 : ∀ r mp asid, c ≠ .HighVSpace r mp asid) : NoRootKindA c := by
  intro r hk
  rcases hk with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩
  exacts [h _ _ _ e, h2 _ _ _ _ e, h3 _ _ _ e]

theorem NoRootKindA.untyped (p b i e) : NoRootKindA (.Untyped p b i e) :=
  NoRootKindA.of_ne (fun _ _ _ => by intro h; cases h) (fun _ _ _ _ => by intro h; cases h)
    (fun _ _ _ => by intro h; cases h)

theorem rootUCls : UCls RootKindA RootUnmA :=
  ⟨fun _ _ h => h.kind, fun r h => NoRootKindA.null r h, fun r p b i e h => NoRootKindA.untyped p b i e r h⟩

/-- **A `PageTable` cap of `r`** (the page-table twin of `RootKindA`, ruling 20:28Z). -/
def PtKindA (r : U64) (c : capability.Cap) : Prop := ∃ mp asid va, c = .PageTable r mp asid va

/-- An UNMAPPED `PageTable` cap of `r`. -/
def PtUnmA (r : U64) (c : capability.Cap) : Prop := ∃ asid va, c = .PageTable r false asid va

theorem PtUnmA.kind {r : U64} {c : capability.Cap} (h : PtUnmA r c) : PtKindA r c := by
  obtain ⟨a, v, e⟩ := h; exact ⟨false, a, v, e⟩

theorem ptUCls : UCls PtKindA PtUnmA :=
  ⟨fun _ _ h => h.kind, fun r h => (by obtain ⟨_, _, _, e⟩ := h; cases e),
    fun r p b i e h => (by obtain ⟨_, _, _, e⟩ := h; cases e)⟩

/-- A cap that is no `PageTable` cap. -/
def NoPtKindA (c : capability.Cap) : Prop := ∀ r, ¬ PtKindA r c

theorem NoVsCapA.pt {c : capability.Cap} (h : NoVsCapA c) : NoPtKindA c := by
  intro r hk; obtain ⟨mp, a, v, e⟩ := hk; exact h.1 r a v mp e

theorem NoPtKindA.of_ne {c : capability.Cap} (h : ∀ r mp asid va, c ≠ .PageTable r mp asid va) : NoPtKindA c := by
  intro r hk; obtain ⟨mp, a, v, e⟩ := hk; exact h r mp a v e

theorem NoVsCapA.zombie (p zt n : U64) : NoVsCapA (.Zombie p zt n) :=
  And.intro (fun _ _ _ _ h => by cases h) (NoRootKindA.of_ne (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem NoVsCapA.null : NoVsCapA .Null :=
  And.intro (fun _ _ _ _ h => by cases h) NoRootKindA.null

/-- **`r` is installed at an ASID** (a pool entry naming it, or a spec pool entry naming it). -/
def RootInstA (Pp X : Set U64) (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit) (r : U64) : Prop :=
  (∃ asid raw, ActiveAsidRootA mem ksb Pp asid raw ∧ untagA raw = r) ∨ ∃ asid, S2RootOfAsidA Pp X σ asid r

theorem RootInstA.mem {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}
    {r : U64} (V : VsRelA Pp Tb Lv X Y mem ksb σ) (h : RootInstA Pp X mem ksb σ r) : r ∈ Tb ∨ r ∈ X ∨ r ∈ Y := by
  rcases h with ⟨a, raw, ha, e⟩ | ⟨a, h⟩
  · obtain ⟨pool, hp, hpl, lo, hlo, hw, hne⟩ := ha.activePool
    have hk := V.kind pool hp hpl lo hlo
    rw [hw] at hk
    subst e
    rcases hk with h0 | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h0 hne
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.1)

/-- **`rootOnce`** (A′): an UNMAPPED root-kind cap of `r` is the only root-kind cap of `r`, and `r` is installed at no
ASID (so ASIDPoolAssign keeps `rootInj1/2`). -/
def RootOnceA (th : TypedHeapA) (Pp X : Set U64) (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ y, IsSlotA th y → ∀ r, RootUnmA r (capAtA mem y) →
    ¬ RootInstA Pp X mem ksb σ r ∧ ∀ z, IsSlotA th z → RootKindA r (capAtA mem z) → z = y

/-- **The root-kind step obligation**: an unmapped root-kind cap after the step was one before (at `y0`), and every
other root-kind cap of `r` after is `y` or has a root-kind source other than `y0` before (impossible by `rootOnce`). -/
def RootClosedA (th : TypedHeapA) (mem mem' : U64 → U64) : Prop := UClosed RootKindA RootUnmA th mem mem'

/-- **`ptOnce`** (ruling 20:06Z): an UNMAPPED `PageTable` cap of `r` is the only `PageTable` cap of `r`. -/
def PtOnceA (th : TypedHeapA) (mem : U64 → U64) : Prop :=
  ∀ y, IsSlotA th y → ∀ r, PtUnmA r (capAtA mem y) → ∀ z, IsSlotA th z → PtKindA r (capAtA mem z) → z = y

/-- The page-table step obligation (`UClosedE`: the unmap of the unique holder escapes). -/
def PtUClosedA (th : TypedHeapA) (mem mem' : U64 → U64) : Prop := UClosedE PtKindA PtUnmA th mem mem'

theorem PtOnceA.step {th : TypedHeapA} {mem mem' : U64 → U64} (U : PtOnceA th mem) (hc : PtUClosedA th mem mem') :
    PtOnceA th mem' := by
  intro y hy r h z hz hk
  rcases hc y hy r h with ⟨y0, hy0, h0, hzs⟩ | hz'
  · rcases hzs z hz hk with e | ⟨s, hs, hks, hne⟩
    · exact e
    · exact absurd (U y0 hy0 r h0 s hs hks) hne
  · exact hz' z hz hk

theorem RootOnceA.step {th : TypedHeapA} {Pp Pp' X X' : Set U64} {mem mem' : U64 → U64} {ksb ksb' : U64}
    {σ σ' : Fl4SpecA64.State Unit} (U : RootOnceA th Pp X mem ksb σ) (hc : RootClosedA th mem mem')
    (hI : ∀ r, RootInstA Pp' X' mem' ksb' σ' r → RootInstA Pp X mem ksb σ r) : RootOnceA th Pp' X' mem' ksb' σ' := by
  intro y hy r h
  obtain ⟨y0, hy0, h0, hz⟩ := hc y hy r h
  obtain ⟨hn, hu⟩ := U y0 hy0 r h0
  refine ⟨fun hi => hn (hI r hi), fun z hz' hk => ?_⟩
  rcases hz z hz' hk with e | ⟨s, hs, hks, hne⟩
  · exact e
  · exact absurd (hu s hs hks) hne

section rel
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

/-- **The tracked Stage-1 / high-window tables** (a walk's tables). -/
abbrev S1TabA (S1 Y : Set U64) (t : U64) : Prop := t ∈ S1 ∨ ∃ y ∈ Y, t = wa y 4096#u64

/-- **The VSpace contract record** (module docstring). -/
structure VsUniqA (th : TypedHeapA) (Pp S1 X Y T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (ksb : U64)
    (σ : Fl4SpecA64.State Unit) : Prop where
  /-- A mapped page-table cap of a Stage-2 table: every reachable valid table descriptor naming it is on the walk of
  its address from the Stage-2 root installed at its ASID. -/
  t2 : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr true asid va → ptr ∈ T2 →
    ∀ w, S2EntryA Pp X T2 Sh2 mem σ w → (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) = ptr →
      ∃ r, S2RootOfAsidA Pp X σ asid r ∧
        WalkSlotA (· ∈ T2) mem va r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w
  /-- The same for a Stage-1 / high-window table. -/
  s1 : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr true asid va → ptr ∈ S1 →
    ∀ (tag : U64) (sh : Nat) (t i : U64), VsPathA Pp S1 Y mem ksb tag sh t → S1TabA S1 Y t → 12 < sh →
      i.val < 512 → (mem (peAF t i) &&& 3#u64) = 3#u64 → dTabA (mem (peAF t i)) = ptr →
      ∃ raw, ActiveAsidRootA mem ksb Pp asid raw ∧
        ((tagA raw = 0 ∧ raw ∈ S1 ∧ WalkSlotA (S1TabA S1 Y) mem va raw 39 512 (peAF t i)) ∨
         (tagA raw = 2 ∧ untagA raw ∈ Y ∧ WalkSlotA (S1TabA S1 Y) mem va (wa (untagA raw) 4096#u64) 30 512 (peAF t i)))
  /-- An unmapped page-table cap names an untracked Stage-2 table (the Stage-1 half, `ptr ∉ S1`, waits for the S1
  shrink of the Stage-1 unmap arms, which keep the table in `S1`). -/
  out : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr false asid va → ptr ∉ T2
  /-- **Stage-2 reach is a forest**: two reachable valid descriptors naming one tracked table are one slot (the
  walk of a cap survives the removal of a descriptor off it). -/
  inj2 : ∀ w1 w2, S2EntryA Pp X T2 Sh2 mem σ w1 → S2EntryA Pp X T2 Sh2 mem σ w2 →
    (mem w1 &&& 3#u64) = 3#u64 → (mem w2 &&& 3#u64) = 3#u64 → dTabA (mem w1) = dTabA (mem w2) →
    dTabA (mem w1) ∈ T2 → w1 = w2
  /-- A Stage-2 root is installed at one ASID (modulo the 16 bits the spec reads). -/
  rootInj2 : ∀ a1 a2 r : U64, S2RootOfAsidA Pp X σ a1 r → S2RootOfAsidA Pp X σ a2 r →
    BitVec.ofNat 16 a1.val = BitVec.ofNat 16 a2.val
  /-- The Stage-1 forest property. -/
  inj1 : ∀ (tag tag' : U64) (sh sh' : Nat) (t t' i i' : U64),
    VsPathA Pp S1 Y mem ksb tag sh t → S1TabA S1 Y t → 12 < sh → i.val < 512 → (mem (peAF t i) &&& 3#u64) = 3#u64 →
    VsPathA Pp S1 Y mem ksb tag' sh' t' → S1TabA S1 Y t' → 12 < sh' → i'.val < 512 →
    (mem (peAF t' i') &&& 3#u64) = 3#u64 → dTabA (mem (peAF t i)) = dTabA (mem (peAF t' i')) →
    dTabA (mem (peAF t i)) ∈ S1 → peAF t i = peAF t' i'
  /-- A Stage-1 / window root word is installed at one ASID. -/
  rootInj1 : ∀ a1 a2 raw : U64, ActiveAsidRootA mem ksb Pp a1 raw → ActiveAsidRootA mem ksb Pp a2 raw → a1 = a2
  /-- **A root cap is installed once** (A′): an unmapped root cap is the only root-kind cap of its root, which is
  installed at no ASID (so `ARMASIDPoolAssign` keeps `rootInj1/2`). -/
  rootOnce : RootOnceA th Pp X mem ksb σ
  /-- An unmapped `PageTable` cap is the only `PageTable` cap of its table. -/
  ptOnce : PtOnceA th mem

/-- The forest fields of `VsUniqA` (the cap-free part). -/
structure VsForestA (Pp S1 X Y T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (ksb : U64)
    (σ : Fl4SpecA64.State Unit) : Prop where
  inj2 : ∀ w1 w2, S2EntryA Pp X T2 Sh2 mem σ w1 → S2EntryA Pp X T2 Sh2 mem σ w2 →
    (mem w1 &&& 3#u64) = 3#u64 → (mem w2 &&& 3#u64) = 3#u64 → dTabA (mem w1) = dTabA (mem w2) →
    dTabA (mem w1) ∈ T2 → w1 = w2
  rootInj2 : ∀ a1 a2 r : U64, S2RootOfAsidA Pp X σ a1 r → S2RootOfAsidA Pp X σ a2 r →
    BitVec.ofNat 16 a1.val = BitVec.ofNat 16 a2.val
  inj1 : ∀ (tag tag' : U64) (sh sh' : Nat) (t t' i i' : U64),
    VsPathA Pp S1 Y mem ksb tag sh t → S1TabA S1 Y t → 12 < sh → i.val < 512 → (mem (peAF t i) &&& 3#u64) = 3#u64 →
    VsPathA Pp S1 Y mem ksb tag' sh' t' → S1TabA S1 Y t' → 12 < sh' → i'.val < 512 →
    (mem (peAF t' i') &&& 3#u64) = 3#u64 → dTabA (mem (peAF t i)) = dTabA (mem (peAF t' i')) →
    dTabA (mem (peAF t i)) ∈ S1 → peAF t i = peAF t' i'
  rootInj1 : ∀ a1 a2 raw : U64, ActiveAsidRootA mem ksb Pp a1 raw → ActiveAsidRootA mem ksb Pp a2 raw → a1 = a2

theorem S2ReachA.empty_false {T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} {q : U64}
    (h : S2ReachA (∅ : Set U64) ∅ T2 Sh2 mem σ q) : False := by
  induction h with
  | root ha => exact Set.notMem_empty _ ha.1
  | stepRoot ha => exact Set.notMem_empty _ ha.1
  | stepPt _ _ _ _ _ _ ih => exact ih

theorem VsPathA.empty_false {Tb Y : Set U64} {mem : U64 → U64} {ksb tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA (∅ : Set U64) Tb Y mem ksb tag sh q) : False := by
  induction h with
  | native hact => obtain ⟨-, -, -, -, -, pool, hp, -⟩ := hact; exact Set.notMem_empty _ hp
  | high hact => obtain ⟨-, -, -, -, -, pool, hp, -⟩ := hact; exact Set.notMem_empty _ hp
  | child _ _ _ _ _ ih => exact ih

/-- **No active pools or Stage-2 roots** (the boot worlds): every forest field is vacuous. -/
theorem VsForestA.empty {S1 Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} : VsForestA (∅ : Set U64) S1 ∅ Y T2 Sh2 mem ksb σ where
  inj2 w1 w2 h1 := by
    rcases h1 with ⟨r, i, ha, -⟩ | ⟨t, i, hr, -⟩
    · exact absurd ha.1 (Set.notMem_empty _)
    · exact hr.empty_false.elim
  rootInj2 a1 a2 r h1 := absurd h1.1 (Set.notMem_empty _)
  inj1 tag tag' sh sh' t t' i i' p1 := p1.empty_false.elim
  rootInj1 a1 a2 raw h1 := by
    obtain ⟨-, -, -, -, -, pool, hp, -⟩ := h1
    exact absurd hp (Set.notMem_empty _)

/-- No slot holds a page-table cap (the boot witnesses), given the forest part. -/
theorem VsUniqA.ofNoPt (h : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, ∀ mp : Bool,
    capAtA mem y ≠ .PageTable ptr mp asid va)
    (hr : ∀ y, IsSlotA th y → ∀ r, ¬ RootUnmA r (capAtA mem y)) (F : VsForestA Pp S1 X Y T2 Sh2 mem ksb σ) :
    VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ where
  t2 y hy ptr asid va hc := (h y hy ptr asid va true hc).elim
  s1 y hy ptr asid va hc := (h y hy ptr asid va true hc).elim
  out y hy ptr asid va hc := (h y hy ptr asid va false hc).elim
  inj2 := F.inj2
  rootInj2 := F.rootInj2
  inj1 := F.inj1
  rootInj1 := F.rootInj1
  rootOnce y hy r h := (hr y hy r h).elim
  ptOnce y hy r := fun ⟨a, v, e⟩ => (h y hy r a v false e).elim

theorem VsUniqA.forest (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) : VsForestA Pp S1 X Y T2 Sh2 mem ksb σ :=
  ⟨U.inj2, U.rootInj2, U.inj1, U.rootInj1⟩

theorem S2EntryA.foot {w : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val) (h : S2EntryA Pp X T2 Sh2 mem σ w) :
    ExtFootE X Y T2 w := by
  rcases h with ⟨r, i, hr, hi, rfl⟩ | ⟨t, i, -, ht, -, hi, rfl⟩
  · have hi1k : i.val < 1024 := by
      unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf at hi
      split_ifs at hi <;> dsimp only at hi <;> omega
    exact rootFootE hr.1 (hxal r hr.1) hi1k
  · exact .s2pt t i ht hi

theorem S2EntryA.of_frame {mem' : U64 → U64} {σ' : Fl4SpecA64.State Unit} {w : U64}
    (hxal : ∀ r ∈ X, 8192 ∣ r.val) (h : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (hw : S2EntryA Pp X T2 Sh2 mem' σ' w) : S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases hw with ⟨r, i, hr, hi, e⟩ | ⟨t, i, hr, ht2, h12, hi, e⟩
  · exact Or.inl ⟨r, i, hr.of_spec ht hkP, hi, e⟩
  · exact Or.inr ⟨t, i, (hr.of_mem hxal h).of_spec ht hkP, ht2, h12, hi, e⟩

end rel

theorem walkIdx_val (va : U64) (sh n : Nat) (hn : 0 < n) (hn2 : n ≤ 2 ^ 64) :
    (walkIdx va sh n).val = va.val / 2 ^ sh % n := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) hn2)

theorem walkIdx_lt (va : U64) (sh n : Nat) (hn : 0 < n) (hn2 : n ≤ 2 ^ 64) : (walkIdx va sh n).val < n := by
  rw [walkIdx_val va sh n hn hn2]; exact Nat.mod_lt _ hn

theorem s2Top1k : Fl4SpecA64.s2Geom.topMask + 1 ≤ 1024 := by
  unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf
  split_ifs <;> dsimp only <;> omega

/-- A page-table cap that need not come from a slot: it names an untracked table, or it is unmapped and names no
Stage-2 table. -/
def PtFreshA (S1 T2 : Set U64) (mp : Bool) (ptr : U64) : Prop :=
  (ptr ∉ S1 ∧ ptr ∉ T2) ∨
  -- TIGHTEN after S1 shrink: remove this disjunct (an unmap arm still keeps its Stage-1 table in `S1`).
  (mp = false ∧ ptr ∉ T2)

/-- **The page-table caps after a slot step were page-table caps before, or name untracked tables** (same content at
some slot, or `ptr ∉ S1 ∪ T2`: a freshly mapped table, an unmapped cap): every step that only copies, moves or deletes
caps satisfies it; so does a page-table map's cap write before the ghosts grow. -/
def PtCapClosedA (th : TypedHeapA) (S1 T2 : Set U64) (mem mem' : U64 → U64) : Prop :=
  ∀ y, IsSlotA th y → ∀ ptr asid va : U64, ∀ mp : Bool, capAtA mem' y = .PageTable ptr mp asid va →
    (∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = .PageTable ptr mp asid va) ∨ PtFreshA S1 T2 mp ptr

/-- **The VSpace caps after a step**: page-table caps closed (`PtCapClosedA`) and root-kind caps closed
(`RootClosedA`, A′). -/
structure PtClosedA (th : TypedHeapA) (S1 T2 : Set U64) (mem mem' : U64 → U64) : Prop where
  pt : PtCapClosedA th S1 T2 mem mem'
  root : RootClosedA th mem mem'
  ptu : PtUClosedA th mem mem'

theorem RootClosedA.refl (th : TypedHeapA) (mem : U64 → U64) : RootClosedA th mem mem := UClosed.refl th mem

/-- Every slot's cap unchanged, or no root-kind cap. -/
theorem RootClosedA.of_cap {th : TypedHeapA} {mem mem' : U64 → U64}
    (hc : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ NoRootKindA (capAtA mem' y)) : RootClosedA th mem mem' := UClosed.of_cap rootUCls hc

theorem PtClosedA.refl (th : TypedHeapA) (S1 T2 : Set U64) (mem : U64 → U64) : PtClosedA th S1 T2 mem mem :=
  ⟨fun y hy _ _ _ _ h => Or.inl ⟨y, hy, h⟩, RootClosedA.refl th mem, (UClosed.refl th mem).toE⟩

/-- Caps unchanged or no page-table cap and no root-kind cap. -/
theorem PtClosedA.of_cap {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64}
    (hc : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ NoVsCapA (capAtA mem' y)) :
    PtClosedA th S1 T2 mem mem' where
  pt y hy ptr asid va mp h := by
    rcases hc y hy with e | e
    · exact Or.inl ⟨y, hy, e ▸ h⟩
    · exact (e.1 ptr asid va mp h).elim
  root := RootClosedA.of_cap fun y hy => (hc y hy).imp id (fun e => e.2)
  ptu := (UClosed.of_cap ptUCls fun y hy => (hc y hy).imp id (fun e => e.pt)).toE

/-- **A cap about to be written is a page-table cap only if it already sits in a slot, or names an untracked table**
(a copy / move of a cap of the record; a derived cap of a kind derivation does not change; a table about to be
mapped). -/
def PtSrcA (th : TypedHeapA) (S1 T2 : Set U64) (mem : U64 → U64) (c : capability.Cap) : Prop :=
  ∀ ptr asid va : U64, ∀ mp : Bool, c = .PageTable ptr mp asid va →
    (∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = c) ∨ PtFreshA S1 T2 mp ptr

/-- A source at another memory whose slot caps agree. -/
theorem PtSrcA.congr {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {c : capability.Cap}
    (h : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) (hp : PtSrcA th S1 T2 mem c) :
    PtSrcA th S1 T2 mem' c := fun ptr asid va mp e =>
  (hp ptr asid va mp e).imp (fun ⟨y0, hy0, hc⟩ => ⟨y0, hy0, (h y0 hy0).trans hc⟩) id

/-- A cap that is no page-table cap is a source. -/
theorem PtSrcA.nopt {th : TypedHeapA} {S1 T2 : Set U64} {mem : U64 → U64} {c : capability.Cap}
    (h : ∀ ptr asid va : U64, ∀ mp : Bool, c ≠ .PageTable ptr mp asid va) : PtSrcA th S1 T2 mem c :=
  fun ptr asid va mp e => (h ptr asid va mp e).elim

/-- **A cap `c` written over `old` is root-kind (unmapped) only if `old` was** (a write that creates no root cap; the
Assign cap write has `old` unmapped, `c` mapped). -/
def RootSetA (old c : capability.Cap) : Prop :=
  (∀ r, RootKindA r c → RootKindA r old) ∧ (∀ r, RootUnmA r c → RootUnmA r old)

theorem RootSetA.of_noRoot {old c : capability.Cap} (h : NoRootKindA c) : RootSetA old c :=
  ⟨fun r hk => (h r hk).elim, fun r hu => (h r hu.kind).elim⟩

theorem RootSetA.refl (c : capability.Cap) : RootSetA c c := ⟨fun _ h => h, fun _ h => h⟩

/-- Discharges `RootSetA old c` for a `c` with a concrete non-root constructor (the `autoParam` of the cap-write
lemmas; a root-kind `c` (Assign, a copied root cap) passes the proof explicitly). -/
macro "root_nr" : tactic => `(tactic| exact RootSetA.of_noRoot (fun r hk => by
  rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h))

/-- The cap at a slot rewritten to `c`, the others kept. -/
theorem PtCapClosedA.of_set {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {x : U64} {c : capability.Cap}
    (hc : PtSrcA th S1 T2 mem c) (hcx : capAtA mem' x = c)
    (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y) : PtCapClosedA th S1 T2 mem mem' :=
  fun y hy ptr asid va mp h => by
    by_cases hne : y = x
    · subst hne
      rw [hcx] at h
      rcases hc ptr asid va mp h with ⟨y0, hy0, e⟩ | hu
      · exact Or.inl ⟨y0, hy0, e.trans h⟩
      · exact Or.inr hu
    · exact Or.inl ⟨y, hy, by rw [← hco y hy hne]; exact h⟩

/-- A slot after the step holds `Null`, its old cap, or `nc` (move, insert, swap): closed when `nc` is a source. -/
theorem PtCapClosedA.of_three {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hn : PtSrcA th S1 T2 mem nc)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = .Null ∨ capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc) :
    PtCapClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | e
  · rw [e] at h; cases h
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases hn ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu

/-- Insert: a slot after the step holds its old cap, `nc`, or an Untyped cap. -/
theorem PtCapClosedA.of_ins {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hn : PtSrcA th S1 T2 mem nc)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc ∨
      ∃ p b i e, capAtA mem' y = .Untyped p b i e) :
    PtCapClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | ⟨p, b, i, e', e⟩
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases hn ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu
  · rw [e] at h; cases h

/-- Swap: a slot after the step holds its old cap, `c1` or `c2`. -/
theorem PtCapClosedA.of_swap {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {c1 c2 : capability.Cap}
    (h1 : PtSrcA th S1 T2 mem c1) (h2 : PtSrcA th S1 T2 mem c2)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = c1 ∨ capAtA mem' y = c2) :
    PtCapClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | e
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases h1 ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu
  · rw [e] at h
    rcases h2 ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu

/-- Two root-closed steps compose. -/
theorem RootClosedA.trans {th : TypedHeapA} {m0 m1 m2 : U64 → U64} (h1 : RootClosedA th m0 m1)
    (h2 : RootClosedA th m1 m2) : RootClosedA th m0 m2 := UClosed.trans h1 h2

/-- **Root-kind caps only where they were** (a step that rewrites no root-kind cap into existence). -/
theorem RootClosedA.pos {th : TypedHeapA} {mem mem' : U64 → U64}
    (hU : ∀ y, IsSlotA th y → ∀ r, RootUnmA r (capAtA mem' y) → RootUnmA r (capAtA mem y))
    (hK : ∀ y, IsSlotA th y → ∀ r, RootKindA r (capAtA mem' y) → RootKindA r (capAtA mem y)) :
    RootClosedA th mem mem' := UClosed.pos hU hK

/-- A cap written at `x` (the others kept) is root-kind of `r` only when the cap it replaces is, and unmapped only
when that is. -/
theorem RootClosedA.of_set {th : TypedHeapA} {mem mem' : U64 → U64} {x : U64} {c : capability.Cap}
    (hcx : capAtA mem' x = c) (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y)
    (hk : ∀ r, RootKindA r c → RootKindA r (capAtA mem x))
    (hu : ∀ r, RootUnmA r c → RootUnmA r (capAtA mem x)) : RootClosedA th mem mem' := UClosed.of_set hcx hco hk hu

/-- A step that permutes the slots (`π` a bijection of slots): every root-kind cap after is the cap of its `π`-image
before (the other caps are arbitrary but not root-kind). -/
theorem RootClosedA.of_perm {th : TypedHeapA} {mem mem' : U64 → U64} {π : U64 → U64}
    (hπ : ∀ y, IsSlotA th y → IsSlotA th (π y) ∧ ∀ r, RootKindA r (capAtA mem' y) → capAtA mem' y = capAtA mem (π y))
    (hinj : ∀ y z, IsSlotA th y → IsSlotA th z → π y = π z → y = z) : RootClosedA th mem mem' := UClosed.of_perm rootUCls hπ hinj

/-- A swap of the slots `a ≠ b` writing `c2` at `a` and `c1` at `b` (root-kind `c1`, `c2` are the caps they came from). -/
theorem RootClosedA.of_swapC {th : TypedHeapA} {mem mem' : U64 → U64} {a b : U64} {c1 c2 : capability.Cap}
    (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = c2) (h2 : capAtA mem' b = c1)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y)
    (hk1 : ∀ r, RootKindA r c1 → c1 = capAtA mem a) (hk2 : ∀ r, RootKindA r c2 → c2 = capAtA mem b) :
    RootClosedA th mem mem' := UClosed.of_swapC rootUCls ha hb h1 h2 ho hk1 hk2

/-- Two slots exchange their caps (a move onto a `Null` slot, a swap), the others kept. -/
theorem RootClosedA.of_exch {th : TypedHeapA} {mem mem' : U64 → U64} {a b : U64} (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = capAtA mem b) (h2 : capAtA mem' b = capAtA mem a)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y) : RootClosedA th mem mem' := UClosed.of_exch rootUCls ha hb h1 h2 ho

/-- A move: `ss` becomes `Null`, `sd` holds `nc`, the others kept; a root-kind `nc` has a root-kind source at `ss`
of the same unmappedness. -/
theorem RootClosedA.of_mv {th : TypedHeapA} {mem mem' : U64 → U64} {ss sd : U64} {nc : capability.Cap}
    (h1 : capAtA mem' ss = .Null) (h2 : capAtA mem' sd = nc) (hss : IsSlotA th ss)
    (ho : ∀ y, IsSlotA th y → y ≠ ss → y ≠ sd → capAtA mem' y = capAtA mem y)
    (hk : ∀ r, RootKindA r nc → RootKindA r (capAtA mem ss))
    (hu : ∀ r, RootUnmA r nc → RootUnmA r (capAtA mem ss)) : RootClosedA th mem mem' := UClosed.of_mv rootUCls h1 h2 hss ho hk hu

/-- A cap `nc` is inserted (copy / mint): the others are kept (or become Untyped). `nc` is never unmapped, and a
root-kind `nc` has a mapped root-kind source (`derive_cap` refuses unmapped root caps). -/
theorem RootClosedA.of_copy {th : TypedHeapA} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc ∨
      ∃ p b i e, capAtA mem' y = .Untyped p b i e)
    (hn : ∀ r, ¬ RootUnmA r nc)
    (hs : ∀ r, RootKindA r nc → ∃ s0, IsSlotA th s0 ∧ RootKindA r (capAtA mem s0) ∧ ¬ RootUnmA r (capAtA mem s0)) :
    RootClosedA th mem mem' := UClosed.of_copy rootUCls hcs hn hs

/-- **`derive_cap`'s facts of a derived cap** (`derive_cap` refuses unmapped root caps and unmapped page-table caps; a
root-kind or page-table cap comes out only as it went in): `nc` is a table-kind cap only as the source `c`, and is no
unmapped one. -/
structure RootDerivA (nc c : capability.Cap) : Prop where
  rk : ∀ r, RootKindA r nc → nc = c
  ru : ∀ r, ¬ RootUnmA r nc
  pk : ∀ r, PtKindA r nc → nc = c
  pu : ∀ r, ¬ PtUnmA r nc

/-- The P1 view (`RootCapK` / `RootCapU` cover both classes). -/
theorem RootKindA.to_p1 {r : U64} {c : capability.Cap} (h : RootKindA r c) : W7.R.ST.RootCapK c := by
  rcases h with ⟨m, a, e⟩ | ⟨m, a, v, e⟩ | ⟨m, a, e⟩
  · exact Or.inl ⟨_, m, a, e⟩
  · exact Or.inr (Or.inl ⟨_, m, a, v, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, m, a, e⟩))

theorem RootUnmA.to_p1 {r : U64} {c : capability.Cap} (h : RootUnmA r c) : W7.R.ST.RootCapU c := by
  rcases h with ⟨a, e⟩ | ⟨a, v, e⟩ | ⟨a, e⟩
  · exact Or.inl ⟨_, a, e⟩
  · exact Or.inr (Or.inl ⟨_, a, v, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, a, e⟩))

theorem PtKindA.to_p1 {r : U64} {c : capability.Cap} (h : PtKindA r c) : W7.R.ST.RootCapK c := by
  obtain ⟨m, a, v, e⟩ := h; exact Or.inr (Or.inr (Or.inr ⟨_, m, a, v, e⟩))

theorem PtUnmA.to_p1 {r : U64} {c : capability.Cap} (h : PtUnmA r c) : W7.R.ST.RootCapU c := by
  obtain ⟨a, v, e⟩ := h; exact Or.inr (Or.inr (Or.inr ⟨_, a, v, e⟩))

theorem RootDerivA.of_p1 {nc c : capability.Cap} (h : W7.R.ST.RootDerA nc c) : RootDerivA nc c :=
  ⟨fun _ hk => h.1 hk.to_p1, fun _ hu => h.2 hu.to_p1, fun _ hk => h.1 hk.to_p1, fun _ hu => h.2 hu.to_p1⟩

theorem RootDerivA.of_no {nc c : capability.Cap} (h : NoRootKindA nc) (hp : NoPtKindA nc) : RootDerivA nc c :=
  ⟨fun r hk => absurd hk (h r), fun r hu => h r hu.kind, fun r hk => absurd hk (hp r), fun r hu => hp r hu.kind⟩

/-- A copy / mint's new cap `nc` against the slot caps `mem` (the premise of `RootClosedA.of_copy`): no unmapped
table-kind cap, and each table-kind cap of `nc` already sits mapped in a slot. -/
structure RootCopyA (th : TypedHeapA) (mem : U64 → U64) (nc : capability.Cap) : Prop where
  ru : ∀ r, ¬ RootUnmA r nc
  rk : ∀ r, RootKindA r nc → ∃ s0, IsSlotA th s0 ∧ RootKindA r (capAtA mem s0) ∧ ¬ RootUnmA r (capAtA mem s0)
  pu : ∀ r, ¬ PtUnmA r nc
  pk : ∀ r, PtKindA r nc → ∃ s0, IsSlotA th s0 ∧ PtKindA r (capAtA mem s0) ∧ ¬ PtUnmA r (capAtA mem s0)

/-- The derive facts at the source slot give `RootCopyA`. -/
theorem RootCopyA.of_der {th : TypedHeapA} {mem : U64 → U64} {src : U64} {nc : capability.Cap}
    (hsS : IsSlotA th src) (h : RootDerivA nc (capAtA mem src)) : RootCopyA th mem nc :=
  ⟨h.ru, fun r hk => ⟨src, hsS, (h.rk r hk) ▸ hk, (h.rk r hk) ▸ h.ru r⟩, h.pu,
    fun r hk => ⟨src, hsS, (h.pk r hk) ▸ hk, (h.pk r hk) ▸ h.pu r⟩⟩

/-- A new cap that is no table-kind cap. -/
theorem RootCopyA.of_no {th : TypedHeapA} {mem : U64 → U64} {nc : capability.Cap} (h : NoRootKindA nc)
    (hp : NoPtKindA nc) : RootCopyA th mem nc :=
  ⟨fun r hu => h r hu.kind, fun r hk => absurd hk (h r), fun r hu => hp r hu.kind, fun r hk => absurd hk (hp r)⟩

/-- A move's new cap `nc` against the source cap `c`: a table-kind (unmapped) cap of `nc` is one of `c`. -/
structure RootMvA (nc c : capability.Cap) : Prop where
  rk : ∀ r, RootKindA r nc → RootKindA r c
  ru : ∀ r, RootUnmA r nc → RootUnmA r c
  pk : ∀ r, PtKindA r nc → PtKindA r c
  pu : ∀ r, PtUnmA r nc → PtUnmA r c

theorem RootMvA.of_der {nc c : capability.Cap} (h : ∀ r, RootKindA r nc → nc = c)
    (hp : ∀ r, PtKindA r nc → nc = c) : RootMvA nc c :=
  ⟨fun r hk => h r hk ▸ hk, fun r hu => h r hu.kind ▸ hu, fun r hk => hp r hk ▸ hk, fun r hu => hp r hu.kind ▸ hu⟩

/-- **A cap `c` written over `old` is a `PageTable` cap (unmapped) only if `old` was** (the page-table twin of
`RootSetA`; the page-table map has `old` unmapped, `c` mapped). -/
def PtSetA (old c : capability.Cap) : Prop :=
  (∀ r, PtKindA r c → PtKindA r old) ∧ (∀ r, PtUnmA r c → PtUnmA r old)

theorem PtSetA.of_noPt {old c : capability.Cap} (h : NoPtKindA c) : PtSetA old c :=
  ⟨fun r hk => (h r hk).elim, fun r hu => (h r hu.kind).elim⟩

theorem PtSetA.refl (c : capability.Cap) : PtSetA c c := ⟨fun _ h => h, fun _ h => h⟩

/-- **A write of an unmapped page-table cap over an unmapped one of the same table.** -/
theorem PtSetA.unm {old : capability.Cap} {ptr asid0 va0 asid1 va1 : U64}
    (h : old = .PageTable ptr false asid0 va0) : PtSetA old (.PageTable ptr false asid1 va1) :=
  ⟨fun r hk => by obtain ⟨_, _, _, e⟩ := hk; cases e; exact ⟨_, _, _, h⟩,
   fun r hu => by obtain ⟨_, _, e⟩ := hu; cases e; exact ⟨_, _, h⟩⟩

/-- **A page-table map**: the old cap is a `PageTable ptr` cap, the new cap the mapped `PageTable ptr` cap. -/
theorem PtSetA.map {old : capability.Cap} {ptr asid0 va0 asid1 va1 : U64} {mp : Bool}
    (h : old = .PageTable ptr mp asid0 va0) : PtSetA old (.PageTable ptr true asid1 va1) :=
  ⟨fun r hk => by obtain ⟨_, _, _, e⟩ := hk; cases e; exact ⟨_, _, _, h⟩,
   fun r hu => by obtain ⟨_, _, e⟩ := hu; cases e⟩

/-- **The page-table cap write at `x`**: `PtSetA` (a write that creates no unmapped page-table cap), or **the unmap of the
unique holder**: a `PageTable` cap of `c` was one at `x`, and when `c` is unmapped no other slot holds a `PageTable` cap
of its table (`cdt::is_final_capability`, so the new unmapped cap is the only one). -/
def PtSetE (th : TypedHeapA) (mem : U64 → U64) (x : U64) (c : capability.Cap) : Prop :=
  PtSetA (capAtA mem x) c ∨ ((∀ r, PtKindA r c → PtKindA r (capAtA mem x)) ∧
    ∀ r, PtUnmA r c → ∀ y, IsSlotA th y → y ≠ x → ¬ PtKindA r (capAtA mem y))

/-- **The unmap of the unique holder** of a mapped `PageTable ptr` cap at `x`, to the unmapped `PageTable ptr` cap. -/
theorem PtSetE.unmapHolder {th : TypedHeapA} {mem : U64 → U64} {x : U64} {ptr asid va : U64}
    (hcapx : capAtA mem x = .PageTable ptr true asid va)
    (hno : ∀ y, IsSlotA th y → y ≠ x → ∀ (mp : Bool) (a v : U64), capAtA mem y ≠ .PageTable ptr mp a v) :
    PtSetE th mem x (.PageTable ptr false 0#u64 0#u64) :=
  Or.inr ⟨fun r hk => by obtain ⟨_, _, _, e⟩ := hk; cases e; rw [hcapx]; exact ⟨true, asid, va, rfl⟩,
    fun r hu y hy hne hk => by
      obtain ⟨_, _, e⟩ := hu; cases e
      obtain ⟨mp, a, v, e'⟩ := hk; exact hno y hy hne mp a v e'⟩

/-- The same at a memory whose slot caps agree. -/
theorem PtSetE.congr {th : TypedHeapA} {mem mem' : U64 → U64} {x : U64} {c : capability.Cap}
    (h : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) (hx : IsSlotA th x) (hp : PtSetE th mem x c) :
    PtSetE th mem' x c := by
  rcases hp with hp | ⟨hk, hu⟩
  · exact Or.inl (by rw [h x hx]; exact hp)
  · exact Or.inr ⟨fun r h' => by rw [h x hx]; exact hk r h',
      fun r h' y hy hne => by rw [h y hy]; exact hu r h' y hy hne⟩

/-- Discharges `PtSetA old c` for a `c` with a concrete non-`PageTable` constructor (the `autoParam` of the cap-write
lemmas; a `PageTable` cap `c` passes the proof explicitly). -/
macro "pt_nr" : tactic => `(tactic| exact Or.inl (PtSetA.of_noPt (fun r hk => by obtain ⟨_, _, _, h⟩ := hk; cases h)))

/-- The `PtClosedA` of a single slot write `c` at `x` (the others kept). -/
theorem PtClosedA.of_set {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {x : U64} {c : capability.Cap}
    (hc : PtSrcA th S1 T2 mem c) (hcx : capAtA mem' x = c)
    (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y) (hr : RootSetA (capAtA mem x) c := by root_nr)
    (hp : PtSetE th mem x c := by pt_nr) :
    PtClosedA th S1 T2 mem mem' :=
  ⟨PtCapClosedA.of_set hc hcx hco, RootClosedA.of_set hcx hco hr.1 hr.2,
    hp.elim (fun hp => (UClosed.of_set hcx hco hp.1 hp.2).toE)
      (fun ⟨hk, hu⟩ => UClosedE.of_set_esc hcx hco hk hu)⟩

/-- **Both table classes' step obligations** (root kinds and page tables): the sites' one-call constructors. -/
structure TabClosedA (th : TypedHeapA) (mem mem' : U64 → U64) : Prop where
  root : RootClosedA th mem mem'
  pts : UClosed PtKindA PtUnmA th mem mem'

theorem TabClosedA.trans {th : TypedHeapA} {m0 m1 m2 : U64 → U64} (h1 : TabClosedA th m0 m1) (h2 : TabClosedA th m1 m2) :
    TabClosedA th m0 m2 := ⟨UClosed.trans h1.root h2.root, UClosed.trans h1.pts h2.pts⟩

theorem PtClosedA.ofTab {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} (hpt : PtCapClosedA th S1 T2 mem mem')
    (tc : TabClosedA th mem mem') : PtClosedA th S1 T2 mem mem' := ⟨hpt, tc.root, tc.pts.toE⟩

theorem TabClosedA.of_mv {th : TypedHeapA} {mem mem' : U64 → U64} {ss sd : U64} {nc : capability.Cap}
    (h1 : capAtA mem' ss = .Null) (h2 : capAtA mem' sd = nc) (hss : IsSlotA th ss)
    (ho : ∀ y, IsSlotA th y → y ≠ ss → y ≠ sd → capAtA mem' y = capAtA mem y)
    (hr : RootMvA nc (capAtA mem ss)) : TabClosedA th mem mem' :=
  ⟨UClosed.of_mv rootUCls h1 h2 hss ho hr.rk hr.ru, UClosed.of_mv ptUCls h1 h2 hss ho hr.pk hr.pu⟩

theorem TabClosedA.of_copy {th : TypedHeapA} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc ∨
      ∃ p b i e, capAtA mem' y = .Untyped p b i e)
    (hr : RootCopyA th mem nc) : TabClosedA th mem mem' :=
  ⟨UClosed.of_copy rootUCls hcs hr.ru hr.rk, UClosed.of_copy ptUCls hcs hr.pu hr.pk⟩

theorem TabClosedA.of_exch {th : TypedHeapA} {mem mem' : U64 → U64} {a b : U64} (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = capAtA mem b) (h2 : capAtA mem' b = capAtA mem a)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y) : TabClosedA th mem mem' :=
  ⟨UClosed.of_exch rootUCls ha hb h1 h2 ho, UClosed.of_exch ptUCls ha hb h1 h2 ho⟩

/-- The table-kind caps of `nc` are `c` itself (both classes). -/
def KindEqA (nc c : capability.Cap) : Prop := (∀ r, RootKindA r nc → nc = c) ∧ ∀ r, PtKindA r nc → nc = c

theorem RootMvA.of_kindEq {nc c : capability.Cap} (h : KindEqA nc c) : RootMvA nc c := RootMvA.of_der h.1 h.2

/-- A rotation `sd ← sp ← ss ← Null` (module `CnodeRotA`). -/
theorem TabClosedA.of_rot {th : TypedHeapA} {mem mem' : U64 → U64} {sd sp ss : U64} {np ns : capability.Cap}
    (hdS : IsSlotA th sd) (hpS : IsSlotA th sp) (hsS : IsSlotA th ss)
    (hdp : sd ≠ sp) (hds : sd ≠ ss) (hps : sp ≠ ss)
    (cd : capAtA mem' sd = np) (cp : capAtA mem' sp = ns) (cs : capAtA mem' ss = .Null)
    (co : ∀ y, IsSlotA th y → y ≠ sd → y ≠ sp → y ≠ ss → capAtA mem' y = capAtA mem y)
    (hrp : KindEqA np (capAtA mem sp)) (hrs : KindEqA ns (capAtA mem ss)) : TabClosedA th mem mem' :=
  ⟨UClosed.of_rot rootUCls hdS hpS hsS hdp hds hps cd cp cs co hrp.1 hrs.1,
   UClosed.of_rot ptUCls hdS hpS hsS hdp hds hps cd cp cs co hrp.2 hrs.2⟩

/-- A swap of the slots `a ≠ b` writing `c2` at `a` and `c1` at `b`; table-kind `c1`, `c2` are the caps they came from. -/
theorem TabClosedA.of_swapC {th : TypedHeapA} {mem mem' : U64 → U64} {a b : U64} {c1 c2 : capability.Cap}
    (ha : IsSlotA th a) (hb : IsSlotA th b)
    (h1 : capAtA mem' a = c2) (h2 : capAtA mem' b = c1)
    (ho : ∀ y, IsSlotA th y → y ≠ a → y ≠ b → capAtA mem' y = capAtA mem y)
    (hk1 : ∀ r, RootKindA r c1 → c1 = capAtA mem a) (hk2 : ∀ r, RootKindA r c2 → c2 = capAtA mem b)
    (hp1 : ∀ r, PtKindA r c1 → c1 = capAtA mem a) (hp2 : ∀ r, PtKindA r c2 → c2 = capAtA mem b) :
    TabClosedA th mem mem' :=
  ⟨UClosed.of_swapC rootUCls ha hb h1 h2 ho hk1 hk2, UClosed.of_swapC ptUCls ha hb h1 h2 ho hp1 hp2⟩

/-- The pools and the ASID table kept. -/
def PoolKeepA (Pp : Set U64) (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  σ'.archState.armAsidTable = σ.archState.armAsidTable ∧ ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p)

section frame
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

theorem S2RootOfAsidA.of_spec {asid r : U64}
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p)) (h : S2RootOfAsidA Pp X σ asid r) :
    S2RootOfAsidA Pp X σ' asid r := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  exact ⟨hr, p, f, h0, hp, by rw [ht]; exact htab, by rw [hkP p hp]; exact hk, hf⟩

/-- **`VsUniqA` across a step that keeps the ghosts**: words kept on the footprints, the ASID table and the pools kept,
every slot's cap unchanged or no page-table cap. -/
theorem VsUniqA.of_frame (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hm : ∀ b, ExtFootE X Y T2 b ∨ VsFootA Pp S1 Y ksb b → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ') (hc : PtClosedA th S1 T2 mem mem') :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' where
  t2 y hy ptr asid va hcap hT w hw h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right (fun h => h.elim (fun h => h.2 hT) (fun h => h.2 hT))
    have hw0 := S2EntryA.of_frame hxal (fun b hb => hm b (Or.inl hb)) hP.1 hP.2 hw
    have hf : mem' w = mem w := hm w (Or.inl (hw0.foot hxal))
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 yc hyc ptr asid va hcap0 hT w hw0 h3 hd
    refine ⟨r, hr.of_spec hP.1 hP.2, hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hm _ (Or.inl _)
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr.1 (hxal _ hr.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt va sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  s1 y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc.pt y hy ptr asid va true hcap).resolve_right (fun h => h.elim (fun h => h.1 hS) (fun h => by cases h.1))
    have hv : ∀ b, VsFootA Pp S1 Y ksb b → mem' b = mem b := fun b hb => hm b (Or.inr hb)
    have path0 := hpath.of_mem hv
    have hf : mem' (peAF t i) = mem (peAF t i) := by
      rcases htab with ht | ⟨y0, hy0, rfl⟩
      · exact hv _ (.pt t i ht hi)
      · exact hv _ (.high y0 i hy0 hi)
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw⟩ := U.s1 yc hyc ptr asid va hcap0 hS tag sh t i path0 htab h12 hi h3 hd
    have hact' : ActiveAsidRootA mem' ksb Pp asid raw :=
      ActiveAsidRootA.of_mem (mem := mem') (mem' := mem) (Tb := S1) (Y := Y)
        (fun b hb => (hv b hb).symm) hact
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va sh' 512)) = mem (peAF t' (walkIdx va sh' 512)) := by
      intro t' sh' h
      have hl := walkIdx_lt va sh' 512 (by norm_num) (by norm_num)
      rcases h with ht | ⟨y0, hy0, rfl⟩
      · exact hv _ (.pt t' _ ht hl)
      · exact hv _ (.high y0 _ hy0 hl)
    refine ⟨raw, hact', ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine Or.inl ⟨h0, hr, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  out y hy ptr asid va hcap := by
    rcases hc.pt y hy ptr asid va false hcap with ⟨yc, hyc, hcap0⟩ | hu
    · exact U.out yc hyc ptr asid va hcap0
    · exact hu.elim (fun h => h.2) (fun h => h.2)
  inj2 w1 w2 h1 h2 v1 v2 hd hT := by
    have h1' := S2EntryA.of_frame hxal (fun b hb => hm b (Or.inl hb)) hP.1 hP.2 h1
    have h2' := S2EntryA.of_frame hxal (fun b hb => hm b (Or.inl hb)) hP.1 hP.2 h2
    have f1 : mem' w1 = mem w1 := hm w1 (Or.inl (h1'.foot hxal))
    have f2 : mem' w2 = mem w2 := hm w2 (Or.inl (h2'.foot hxal))
    rw [f1] at v1 hd hT
    rw [f2] at v2 hd
    exact U.inj2 w1 w2 h1' h2' v1 v2 hd hT
  rootInj2 a1 a2 r h1 h2 :=
    U.rootInj2 a1 a2 r (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1)
      (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h2)
  inj1 tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd hS := by
    have hv : ∀ b, VsFootA Pp S1 Y ksb b → mem' b = mem b := fun b hb => hm b (Or.inr hb)
    have hf : ∀ t i, S1TabA S1 Y t → i.val < 512 → mem' (peAF t i) = mem (peAF t i) := by
      intro t i htb hi
      rcases htb with ht | ⟨y0, hy0, rfl⟩
      · exact hv _ (.pt t i ht hi)
      · exact hv _ (.high y0 i hy0 hi)
    rw [hf t i tb1 hi] at v1 hd hS
    rw [hf t' i' tb2 hi'] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' i i' (p1.of_mem hv) tb1 h12 hi v1 (p2.of_mem hv) tb2 h12' hi' v2 hd hS
  rootInj1 a1 a2 raw h1 h2 :=
    U.rootInj1 a1 a2 raw (ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) (fun b hb => hm b (Or.inr hb)) h1)
      (ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) (fun b hb => hm b (Or.inr hb)) h2)
  rootOnce := U.rootOnce.step hc.root (fun r hI => by
    rcases hI with ⟨a, raw, h1, e⟩ | ⟨a, h1⟩
    · exact Or.inl ⟨a, raw, ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) (fun b hb => hm b (Or.inr hb)) h1, e⟩
    · exact Or.inr ⟨a, S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1⟩)
  ptOnce := U.ptOnce.step hc.ptu

end frame

end

end Fl4ProofsA64.P3
