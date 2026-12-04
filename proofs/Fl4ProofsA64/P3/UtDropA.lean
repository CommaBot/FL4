/-
P3 (aarch64, A64-P3 Untyped `UtDropA`; Architect 23:14Z, blocker 2): **dropping the dead objects of a region from the
unified record**. Spec `deleteObjects` removes every `kheap` object of the region; the drop step moves the record from
`(Z, H, σ)` to `(dropZA D Z, dropHA D H, detype D σ)` at the same FL4 state, `D` being the spec addresses removed.

This module has one lemma per record field or field group, for the fields that do not depend on the VSpace relation's
shape. **Not here, and no top lemma yet**: `VsRelA`, `ExtVsRelA`, the `Z.S1` / `Z.X` / `Z.Y` / `Z.Pp` membership
clauses (`pml`, `Stage2CoreA`, `HighVSpaceCoreA`, `pp`, `s1`, `ptH`, `tabInj`, `poolOff`, `vsVc`, `SlotApA.vs` /
`.ext`, `SetsInHA`, `DeadExtA.asid`, `UnmPtSpecA`, `tabS1`, `tabExt`): they follow the `VsRelA` freeze.

Each lemma takes only the closure facts it needs, "no retained object refers into `D`"; their producers are the
childless untyped and A64 P1's invariants. `utDrop_deadDropA` gives the former `DeadDrop4KA` statement on the dropped
record. `P3/UtClosA` produces the closure facts from A64 P1's `DropOK`. `utDrop_syslA` is P1's `SysL.dropR`;
`utDrop_treeA` the CDT tree; `utDrop_deviceA` the device case. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P1.MdbDropR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The dropped record -/

/-- The retained members of a set of FL4 addresses. -/
def dropSetA (D : Set Fl4SpecA64.ObjRef) (X : Set U64) : Set U64 := {p | p ∈ X ∧ specPtr p ∉ D}

def dropThA (D : Set Fl4SpecA64.ObjRef) (th : TypedHeapA) : TypedHeapA :=
  fun p => if specPtr p ∈ D then none else th p

def dropHA (D : Set Fl4SpecA64.ObjRef) (H : Heap) : Heap := fun p => if specPtr p ∈ D then none else H p

/-- The new TCBs' map of affinities loses the dropped threads. -/
def dropMA (D : Set Fl4SpecA64.ObjRef) (m : Fl4SpecA64.McState) : Fl4SpecA64.McState :=
  { m with tcbAffinity := fun p => if p ∈ D then none else m.tcbAffinity p }

def dropZA (D : Set Fl4SpecA64.ObjRef) (Z : XSetsA) : XSetsA :=
  { Z with th := dropThA D Z.th, T := dropSetA D Z.T, C := dropSetA D Z.C, V := dropSetA D Z.V,
           X := dropSetA D Z.X, Y := dropSetA D Z.Y, Pp := dropSetA D Z.Pp, S1 := dropSetA D Z.S1,
           T2 := dropSetA D Z.T2 }

variable {D : Set Fl4SpecA64.ObjRef}

theorem dropThA_someA {th : TypedHeapA} {p : U64} {k : ObjKindA} :
    dropThA D th p = some k ↔ specPtr p ∉ D ∧ th p = some k := by
  unfold dropThA
  by_cases h : specPtr p ∈ D <;> simp [h]

theorem dropHA_someA {H : Heap} {p : U64} {k : HKind} : dropHA D H p = some k ↔ specPtr p ∉ D ∧ H p = some k := by
  unfold dropHA
  by_cases h : specPtr p ∈ D <;> simp [h]

theorem detype_keptA (σ : Fl4SpecA64.State Unit) {q : Fl4SpecA64.ObjRef} (h : q ∉ D) :
    (Fl4SpecA64.detype D σ).kheap q = σ.kheap q := by
  show (if q ∈ D then none else σ.kheap q) = σ.kheap q
  rw [ite_eq_right h]

theorem detype_someA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {o} :
    (Fl4SpecA64.detype D σ).kheap q = some o ↔ q ∉ D ∧ σ.kheap q = some o := by
  show (if q ∈ D then none else σ.kheap q) = some o ↔ _
  by_cases h : q ∈ D <;> simp [h]

theorem dropHA_tcbsA (H : Heap) : (dropHA D H).tcbs = dropSetA D H.tcbs := by
  ext p
  show dropHA D H p = some .tcb ↔ H p = some .tcb ∧ specPtr p ∉ D
  rw [dropHA_someA, and_comm]

theorem dropHA_scsA (H : Heap) : (dropHA D H).scs = dropSetA D H.scs := by
  ext p
  show (∃ z, dropHA D H p = some (.sc z)) ↔ (∃ z, H p = some (.sc z)) ∧ specPtr p ∉ D
  simp only [dropHA_someA]
  constructor
  · rintro ⟨z, h, e⟩
    exact ⟨⟨z, e⟩, h⟩
  · rintro ⟨⟨z, e⟩, h⟩
    exact ⟨z, h, e⟩

theorem dropHA_scBitsA (H : Heap) {c : U64} (h : specPtr c ∉ D) : (dropHA D H).scBits c = H.scBits c := by
  unfold Heap.scBits dropHA
  rw [ite_eq_right h]

theorem isSlot_dropA {th : TypedHeapA} {a : U64} (h : IsSlotA (dropThA D th) a) : IsSlotA th a := by
  obtain ⟨p, ⟨r, hr, hi⟩ | ⟨ht, hi⟩⟩ := h
  · exact ⟨p, Or.inl ⟨r, (dropThA_someA.1 hr).2, hi⟩⟩
  · exact ⟨p, Or.inr ⟨(dropThA_someA.1 ht).2, hi⟩⟩

theorem absSlot_dropA {th : TypedHeapA} {sl : Fl4SpecA64.CslotPtr} :
    AbsSlotA (dropThA D th) sl ↔ AbsSlotA th sl ∧ sl.1 ∉ D := by
  constructor
  · rintro ⟨p, hp, h | ⟨h, hi⟩⟩
    · have := dropThA_someA.1 h
      exact ⟨⟨p, hp, Or.inl this.2⟩, hp ▸ this.1⟩
    · have := dropThA_someA.1 h
      exact ⟨⟨p, hp, Or.inr ⟨this.2, hi⟩⟩, hp ▸ this.1⟩
  · rintro ⟨⟨p, hp, h | ⟨h, hi⟩⟩, hk⟩
    · exact ⟨p, hp, Or.inl (dropThA_someA.2 ⟨hp ▸ hk, h⟩)⟩
    · exact ⟨p, hp, Or.inr ⟨dropThA_someA.2 ⟨hp ▸ hk, h⟩, hi⟩⟩

/-- A retained SC keeps its (possibly renamed) spec object; `hA`: the idle-SC anchor is not removed. -/
theorem scRen_keptA {m : Fl4SpecA64.McState} {c : U64} (hA : Fl4SpecA64.idleScPtr ∉ D) (hc : specPtr c ∉ D) :
    scRenA m c ∉ D := by
  unfold scRenA
  split
  · exact hA
  · exact hc

theorem scName_keptA {m : Fl4SpecA64.McState} {c : U64} (hA : Fl4SpecA64.idleScPtr ∉ D) (hc : specPtr c ∉ D) :
    scNameA m c ∉ D := by
  unfold scNameA
  split
  · exact hA
  · exact hc

/-! ## Heap placement and the untyped fields (J1) -/

theorem jointObject_dropA {Z : XSetsA} {H : Heap} {p : U64} {bytes : Nat}
    (h : JointObjectA (dropZA D Z) (dropHA D H) p bytes) : JointObjectA Z H p bytes := by
  rcases h with ⟨hb, h | h | h | h | h⟩ | ⟨hb, h | h⟩ | ⟨k, hk, hb⟩ | ⟨k, hk, hb⟩
  · exact Or.inl ⟨hb, Or.inl h.1⟩
  · exact Or.inl ⟨hb, Or.inr (Or.inl h.1)⟩
  · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inl h.1))⟩
  · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl h.1)))⟩
  · exact Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  · exact Or.inr (Or.inl ⟨hb, Or.inl h.1⟩)
  · exact Or.inr (Or.inl ⟨hb, Or.inr h.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, (dropThA_someA.1 hk).2, hb⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, (dropHA_someA.1 hk).2, hb⟩))

/-- Every retained joint object but the idle-SC anchor starts outside `D`. -/
theorem jointObject_keptA {Z : XSetsA} {H : Heap} {p : U64} {bytes : Nat}
    (h : JointObjectA (dropZA D Z) (dropHA D H) p bytes) :
    specPtr p ∉ D ∨ (p = fl4Ptr Fl4SpecA64.idleScPtr ∧ bytes = 4096) := by
  rcases h with ⟨hb, h | h | h | h | h⟩ | ⟨-, h | h⟩ | ⟨k, hk, -⟩ | ⟨k, hk, -⟩
  · exact Or.inl h.2
  · exact Or.inl h.2
  · exact Or.inl h.2
  · exact Or.inl h.2
  · exact Or.inr ⟨h, hb⟩
  · exact Or.inl h.2
  · exact Or.inl h.2
  · exact Or.inl (dropThA_someA.1 hk).1
  · exact Or.inl (dropHA_someA.1 hk).1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- J1, `ObjAllocA`. -/
theorem utDrop_objAllocA {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S} (h : ObjAllocA (st := st) Z H OS s) :
    ObjAllocA (st := st) (dropZA D Z) (dropHA D H) (dropSetA D OS) s :=
  fun p bytes hp u hu q b fi d hc => h p bytes (jointObject_dropA hp) u hu.1 q b fi d hc

/-- J1, `IdleAnchorOffA`. -/
theorem utDrop_idleAnchorA {OS : Set U64} {s : S} (h : IdleAnchorOffA (st := st) OS s) :
    IdleAnchorOffA (st := st) (dropSetA D OS) s := fun u hu q b fi d hc => h u hu.1 q b fi d hc

/-- **The former `DeadDrop4KA` [J], on the dropped record**: no retained joint object lies in `[frame, frame + fi)`.
`hD`: `D` holds the spec address of every FL4 address of the used prefix. `hidle`: the idle-SC anchor is outside it.
`hpos`: no joint object is empty. -/
theorem utDrop_deadDropA {Z : XSetsA} {H : Heap} {frame fi : U64}
    (hD : ∀ p : U64, frame.val ≤ p.val → p.val < frame.val + fi.val → specPtr p ∈ D)
    (hidle : (fl4Ptr Fl4SpecA64.idleScPtr).val + 4096 ≤ frame.val ∨
      frame.val + fi.val ≤ (fl4Ptr Fl4SpecA64.idleScPtr).val)
    (hpos : ∀ p bytes, JointObjectA Z H p bytes → 0 < bytes) :
    DeadDrop4KA (dropZA D Z) (dropHA D H) frame fi := by
  intro p bytes hp h1 h2
  have hb := hpos p bytes (jointObject_dropA hp)
  rcases jointObject_keptA hp with h | ⟨rfl, rfl⟩
  · exact h (hD p h1 (by omega))
  · omega

/-- `SpecFreeA` (J3). -/
theorem utDrop_specFreeA {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} (h : SpecFreeA st OS s σ) :
    SpecFreeA st (dropSetA D OS) s (Fl4SpecA64.detype D σ) := by
  have hf : ∀ a, UtFreeA st (dropSetA D OS) s (fun _ => True) a → UtFreeA st OS s (fun _ => True) a :=
    fun a ⟨u, hu, rest⟩ => ⟨u, hu.1, rest⟩
  refine ⟨fun p hp => ?_, fun x y hxy p hp => h.cdt x y hxy p (hf _ hp), fun x hx p hp => h.orig x hx p (hf _ hp)⟩
  show (if specPtr p ∈ D then none else σ.kheap (specPtr p)) = none
  rw [h.heap p (hf _ hp), ite_self]

/-- `UtBlk39A` (J4). -/
theorem utDrop_utBlkA {OS : Set U64} {s : S} (h : UtBlk39A st OS s) : UtBlk39A st (dropSetA D OS) s :=
  fun u hu q b fi d hc => h u hu.1 q b fi d hc

/-- `SpecZeroFreeA` (J10): `detype` keeps user memory. -/
theorem utDrop_specZeroA {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} (h : SpecZeroFreeA st OS s σ) :
    SpecZeroFreeA st (dropSetA D OS) s (Fl4SpecA64.detype D σ) :=
  fun a ⟨u, hu, rest⟩ => h a ⟨u, hu.1, rest⟩

/-- `SlotApA` without its two VSpace clauses (`vs`, `ext`: after the freeze). -/
theorem utDrop_slotApA {Z : XSetsA} {H : Heap} {OS : Set U64} {kb : U64} (h : SlotApA Z H OS kb) :
    ScApart (dropHA D H).scs (dropHA D H).scBits (dropSetA D OS) ∧ IrqStApart (dropSetA D OS) kb ∧
    (∀ v ∈ (dropZA D Z).V, Aligned v) ∧
    (∀ v ∈ (dropZA D Z).V, ∀ b, (b = v ∨ b = wa v 24#u64) → ¬ InOS (dropSetA D OS) b ∧
      ¬ W7.TLow (dropHA D H).tcbs b) := by
  refine ⟨?_, fun o h1 h2 y hy => h.irqSt o h1 h2 y hy.1, fun v hv => h.vcAl v hv.1, fun v hv b hb => ?_⟩
  · intro x hx c hc
    rw [dropHA_scsA] at hc
    rw [dropHA_scBitsA H hc.2]
    exact h.sca x hx.1 c hc.1
  · obtain ⟨h1, h2⟩ := h.vc v hv.1 b hb
    refine ⟨fun ⟨y, hy, r⟩ => h1 ⟨y, hy.1, r⟩, fun ⟨t, ht, r⟩ => h2 ⟨t, ?_, r⟩⟩
    rw [dropHA_tcbsA] at ht
    exact ht.1

/-- `HeapKsOff`. -/
theorem utDrop_koA {H : Heap} {kb : U64} (h : HeapKsOff H kb) : HeapKsOff (dropHA D H) kb :=
  ⟨fun p k hk => h.1 p k (dropHA_someA.1 hk).2, fun p z hz => h.2 p z (dropHA_someA.1 hz).2⟩

/-- `JEntA.tcbs` and `.scs`. -/
theorem utDrop_heapSetsA {Z : XSetsA} {H : Heap} (ht : H.tcbs = Z.T) (hc : H.scs = Z.C) :
    (dropHA D H).tcbs = (dropZA D Z).T ∧ (dropHA D H).scs = (dropZA D Z).C := by
  rw [dropHA_tcbsA, dropHA_scsA, ht, hc]
  exact ⟨rfl, rfl⟩

/-! ## The state, CDT and scheduler relations -/

/-- `StateRelA`: no closure fact is needed. -/
theorem utDrop_stateRelA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} (h : StateRelA th mem σ) :
    StateRelA (dropThA D th) mem (Fl4SpecA64.detype D σ) := by
  constructor
  · intro p r hp
    obtain ⟨hk, hp⟩ := dropThA_someA.1 hp
    rw [detype_keptA σ hk]
    exact h.cnode p r hp
  · intro t ht
    obtain ⟨hk, ht⟩ := dropThA_someA.1 ht
    rw [detype_keptA σ hk]
    exact h.tcb t ht

/-- `CdtRelA`. `hT` **(A64 P1 dependency)**: the MDB tree invariant over the retained slots. Closure: the removed
objects' slots have no CDT edge in the spec (`hcdt`) and none in FL4's tree (`hpar`). -/
theorem utDrop_cdtRelA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}
    (h : CdtRelA (L := L) _ th s σ G)
    (hT : Fl4ProofsA64.P1.W7.R.ST.TreeA st {a | IsSlotA (dropThA D th) a} G.chains G.par s)
    (hcdt : ∀ sl q, σ.cdt sl = some q → sl.1 ∉ D ∧ q.1 ∉ D)
    (hpar : ∀ a b, G.par a = some b → ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = a ∧ sl.1 ∉ D) :
    CdtRelA (L := L) _ (dropThA D th) s (Fl4SpecA64.detype D σ) G where
  tree := hT
  cdt := fun sl hsl => h.cdt sl (absSlot_dropA.1 hsl).1
  cdt_slot := fun sl q hq => by
    have h1 := h.cdt_slot sl q hq
    have h2 := hcdt sl q hq
    exact ⟨absSlot_dropA.2 ⟨h1.1, h2.1⟩, absSlot_dropA.2 ⟨h1.2, h2.2⟩⟩
  orig := fun sl hsl => h.orig sl (absSlot_dropA.1 hsl).1
  par_slot := fun a b hab => by
    obtain ⟨sl, h1, h2, h3⟩ := hpar a b hab
    exact ⟨sl, absSlot_dropA.2 ⟨h1, h3⟩, h2⟩
  prev := h.prev

/-- `SchedRelA`. Closure: the idle-SC anchor is retained (`hA`). -/
theorem utDrop_schedRelA {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m) (hA : Fl4SpecA64.idleScPtr ∉ D) :
    SchedRelA (L := L) (dropSetA D T) (dropSetA D C) Cs curOf curScOf s (Fl4SpecA64.detype D σ) (dropMA D m) where
  core := h.core
  cpuCs := h.cpuCs
  curOfW := h.curOfW
  curScOfW := h.curScOfW
  cur := h.cur
  csc := h.csc
  idle := h.idle
  idleOf := h.idleOf
  idleScOf := h.idleScOf
  act := h.act
  time := h.time
  aff := fun t ht => by
    show (if specPtr t ∈ D then none else m.tcbAffinity (specPtr t)) = _
    rw [ite_eq_right ht.2]
    exact h.aff t ht.1
  affT := fun p c hp => by
    change (if p ∈ D then none else m.tcbAffinity p) = some c at hp
    by_cases hk : p ∈ D
    · rw [ite_eq_left hk] at hp
      cases hp
    rw [ite_eq_right hk] at hp
    obtain ⟨t, ht, e⟩ := h.affT p c hp
    exact ⟨t, ⟨ht, e ▸ hk⟩, e⟩
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.tcb t ht.1
  sc := fun c hc => by
    show ∃ y n, (Fl4SpecA64.detype D σ).kheap (scRenA m c) = some (.schedContext y n) ∧ _
    rw [detype_keptA σ (scRen_keptA hA hc.2)]
    exact h.sc c hc.1
  scOff := fun c hc => h.scOff c hc.1

/-- `PlaceA`. Closure: the interrupt CNodes are retained (`hirq`). -/
theorem utDrop_placeA {th : TypedHeapA} {ksb : U64} (h : PlaceA th ksb)
    (hirq : ∀ i : U64, i.val < 5376 → specPtr (Fl4ProofsA64.P1.irqSlotA ksb i) ∉ D) :
    PlaceA (dropThA D th) ksb where
  align := fun p k hp => h.align p k (dropThA_someA.1 hp).2
  fit := fun p k hp => h.fit p k (dropThA_someA.1 hp).2
  apart := fun p q kp kq hp hq => h.apart p q kp kq (dropThA_someA.1 hp).2 (dropThA_someA.1 hq).2
  ks := fun p k hp => h.ks p k (dropThA_someA.1 hp).2
  irq := fun i hi => dropThA_someA.2 ⟨hirq i hi, h.irq i hi⟩
  nz := fun p k hp => h.nz p k (dropThA_someA.1 hp).2

/-- `IrqRelA`: `detype` keeps the interrupt state. -/
theorem utDrop_irqRelA {mem : U64 → U64} {ksb : U64} {σ : Fl4SpecA64.State Unit} (h : IrqRelA mem ksb σ) :
    IrqRelA mem ksb (Fl4SpecA64.detype D σ) := ⟨h.st, h.node, h.nodeHi⟩

/-- `SchedRestA`. Closure: the idle-SC anchor (`hA`) and a retained TCB's SC (`hsc`) are retained. -/
theorem utDrop_schedRestA {Z : XSetsA} {s : S} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (h : SchedRestA (L := L) Z s σ m) (hA : Fl4SpecA64.idleScPtr ∉ D)
    (hsc : ∀ t ∈ Z.T, specPtr t ∉ D → L.mem s (scA t) ≠ 0#u64 → specPtr (L.mem s (scA t)) ∉ D) :
    SchedRestA (L := L) (dropZA D Z) s (Fl4SpecA64.detype D σ) (dropMA D m) where
  rq := h.rq
  rqDom := h.rqDom
  rel := h.rel
  consumed := h.consumed
  repr := h.repr
  curDom := h.curDom
  domTime := h.domTime
  prio := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.prio t ht.1
  scMem := fun t ht h0 => ⟨h.scMem t ht.1 h0, hsc t ht.1 ht.2 h0⟩
  refillMax := fun c hc => by
    show ∃ y n, (Fl4SpecA64.detype D σ).kheap (scRenA m c) = some (.schedContext y n) ∧ _
    rw [detype_keptA σ (scRen_keptA hA hc.2)]
    exact h.refillMax c hc.1

/-! ## Cap closure and the VCPU record -/

/-- **No retained slot names a removed object** (the closure fact childlessness and A64 P1's MDB invariants give). -/
def UtNoCapA (D : Set Fl4SpecA64.ObjRef) (th : TypedHeapA) (mem : U64 → U64) : Prop :=
  ∀ y, IsSlotA (dropThA D th) y → match capAtA mem y with
    | .CNode p _ _ _ => specPtr p ∉ D
    | .Thread p => specPtr p ∉ D
    | .Vcpu p => specPtr p ∉ D
    | _ => True

/-- `JAtZA.cv`. -/
theorem utDrop_capValidA {th : TypedHeapA} {mem : U64 → U64}
    (h : ∀ y, IsSlotA th y → CapValidA th (capAtA mem y)) (hn : UtNoCapA D th mem) :
    ∀ y, IsSlotA (dropThA D th) y → CapValidA (dropThA D th) (capAtA mem y) := by
  intro y hy
  have h1 := h y (isSlot_dropA hy)
  have h2 := hn y hy
  revert h1 h2
  cases capAtA mem y <;> intro h1 h2 <;> first
    | exact h1
    | exact ⟨dropThA_someA.2 ⟨h2, h1.1⟩, h1.2⟩
    | exact dropThA_someA.2 ⟨h2, h1⟩

/-- `JAtZA.thT`, `.scOffD`. -/
theorem utDrop_thTA {Z : XSetsA} {m : Fl4SpecA64.McState} (ht : ∀ t, Z.th t = some .tcb ↔ t ∈ Z.T)
    (hs : ∀ p, InDomA Z p → specPtr p ≠ m.idleScOf m.curCore → specPtr p ≠ Fl4SpecA64.idleScPtr) :
    (∀ t, (dropZA D Z).th t = some .tcb ↔ t ∈ (dropZA D Z).T) ∧
    (∀ p, InDomA (dropZA D Z) p → specPtr p ≠ (dropMA D m).idleScOf (dropMA D m).curCore →
      specPtr p ≠ Fl4SpecA64.idleScPtr) := by
  refine ⟨fun t => ?_, fun p hp => hs p ?_⟩
  · show dropThA D Z.th t = some .tcb ↔ t ∈ Z.T ∧ specPtr t ∉ D
    rw [dropThA_someA, ht t, and_comm]
  · rcases hp with h | h | h | h
    · refine Or.inl fun e => h ?_
      show dropThA D Z.th p = none
      unfold dropThA
      rw [e, ite_self]
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))

/-- `JAtZA.idleT` / `.idleC` / `.curT` / `.cscC`. Closure: no node names a removed idle or current object. -/
theorem utDrop_nodeRefsA {Z : XSetsA} {s : S} (off : U64) {X : Set U64}
    (h : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c off) ∈ X)
    (hk : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c off)) ∉ D) :
    ∀ c ∈ (dropZA D Z).Cs, L.mem s (L.nodeAt s c off) ∈ dropSetA D X := fun c hc => ⟨h c hc, hk c hc⟩

/-- `VcpuCoreA`. -/
theorem utDrop_vcpuCoreA {Z : XSetsA} {s : S} {σ : Fl4SpecA64.State Unit} (h : VcpuCoreA (L := L) Z s σ)
    (hn : UtNoCapA D Z.th (L.mem s)) : VcpuCoreA (L := L) (dropZA D Z) s (Fl4SpecA64.detype D σ) where
  obj := fun v hv => by
    rw [detype_keptA σ hv.2]
    exact h.obj v hv.1
  back := fun p x hp => by
    obtain ⟨hk, hp⟩ := detype_someA.1 hp
    obtain ⟨v, hv, e⟩ := h.back p x hp
    exact ⟨v, ⟨hv, e ▸ hk⟩, e⟩
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.tcb t ht.1
  cap := fun y hy p hc => by
    have h2 := hn y hy
    rw [hc] at h2
    exact ⟨h.cap y (isSlot_dropA hy) p hc, h2⟩

/-! ## The IPC / MCS fields that read one retained object at a time -/

/-- `ScCovA`. Closure: the idle-SC renaming does not change (`dropMA` keeps the idle SCs). -/
theorem utDrop_scCovA {C : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} (h : ScCovA C m σ)
    (hren : ∀ c ∈ C, scNameA m c ∉ D → specPtr c ∉ D) :
    ScCovA (dropSetA D C) (dropMA D m) (Fl4SpecA64.detype D σ) := by
  intro p x n hp
  obtain ⟨hk, hp⟩ := detype_someA.1 hp
  obtain ⟨c, hc, e⟩ := h p x n hp
  exact ⟨c, ⟨hc, hren c hc (e ▸ hk)⟩, e⟩

/-- `JStage3A.scSize`. -/
theorem utDrop_scSizeA {H : Heap} {C : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit}
    (h : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H.scBits c)) :
    ∀ c ∈ dropSetA D C, ∀ x n, (Fl4SpecA64.detype D σ).kheap (scNameA (dropMA D m) c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ (dropHA D H).scBits c ∧
        (NotIdleScA (dropMA D m) (scNameA (dropMA D m) c) →
          n + Fl4SpecA64.minSchedContextBits = (dropHA D H).scBits c) := fun c hc x n hk => by
  rw [dropHA_scBitsA H hc.2]
  exact h c hc.1 x n (detype_someA.1 hk).2

/-- `McpRelA`. -/
theorem utDrop_mcpA {T : Set U64} {m : Fl4SpecA64.McState} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} (h : McpRelA T m mem σ) :
    McpRelA (dropSetA D T) (dropMA D m) mem (Fl4SpecA64.detype D σ) := fun t ht => by
  obtain ⟨x, hx, e, hf⟩ := h t ht.1
  exact ⟨x, by rw [detype_keptA σ ht.2]; exact hx, e, hf⟩

/-- `BufNativeA`. -/
theorem utDrop_bufNativeA {T : Set U64} {mem : U64 → U64} (h : BufNativeA T mem) : BufNativeA (dropSetA D T) mem :=
  fun t ht => h t ht.1

/-- `IdleNoFaultA`. Closure: the idle threads are retained. -/
theorem utDrop_idleNoFaultA {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} (h : IdleNoFaultA m σ)
    (hk : ∀ c < Fl4SpecA64.fl4A64Platform.numNodes, m.idleThreadOf c ∉ D) :
    IdleNoFaultA (dropMA D m) (Fl4SpecA64.detype D σ) := fun c hc => by
  show ∃ x, (Fl4SpecA64.detype D σ).kheap (m.idleThreadOf c) = some (.tcb x) ∧ x.tcbFault = none
  rw [detype_keptA σ (hk c hc)]
  exact h c hc

/-- `DeadExtA`'s dead-TCB clause (closure item E). -/
theorem utDrop_deadTVcpuA {Z : XSetsA} {OS : Set U64} {s : S}
    (h : ∀ t ∈ Z.T, DeadA st OS .tcb s t → L.mem s (wa t 3664#u64) = 0#u64)
    (hdead : ∀ k p, specPtr p ∉ D → DeadA st (dropSetA D OS) k s p → DeadA st OS k s p) :
    ∀ t ∈ (dropZA D Z).T, DeadA st (dropSetA D OS) .tcb s t → L.mem s (wa t 3664#u64) = 0#u64 :=
  fun t ht hd => h t ht.1 (hdead _ t ht.2 hd)

/-- `JStage3A.thPos` (closure item D). -/
theorem utDrop_thPosA {th : TypedHeapA} (h : ∀ p z, th p = some (.other z) → 0 < z) :
    ∀ p z, dropThA D th p = some (.other z) → 0 < z := fun p z hp => h p z (dropThA_someA.1 hp).2

/-- `DeadExtA`'s VCPU and reply-stack clauses (the ASID clause: after the freeze). `hdead`: a retained object dead
over the retained slots was dead before (no removed slot held its only cap). -/
theorem utDrop_deadExtA {Z : XSetsA} {OS Rp : Set U64} {stack : U64 → List U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : DeadExtA st Z OS Rp stack s σ)
    (hdead : ∀ k p, specPtr p ∉ D → DeadA st (dropSetA D OS) k s p → DeadA st OS k s p) :
    (∀ v ∈ (dropZA D Z).V, DeadA st (dropSetA D OS) .vcpu s v → ∀ x,
      (Fl4SpecA64.detype D σ).kheap (specPtr v) = some (.archObj (.vcpu x)) → x.vcpuTcb = none) ∧
    (∀ r ∈ dropSetA D Rp, DeadA st (dropSetA D OS) .reply s r → ∀ c ∈ (dropZA D Z).C, r ∉ stack c) ∧
    (∀ r ∈ dropSetA D Rp, DeadA st (dropSetA D OS) .reply s r → ∀ x,
      (Fl4SpecA64.detype D σ).kheap (specPtr r) = some (.reply x) → x.replyTcb = none) :=
  ⟨fun v hv hd x hx => h.vcpu v hv.1 (hdead _ v hv.2 hd) x (detype_someA.1 hx).2,
    fun r hr hd c hc => h.reply r hr.1 (hdead _ r hr.2 hd) c hc.1,
    fun r hr hd x hx => h.replyTcb r hr.1 (hdead _ r hr.2 hd) x (detype_someA.1 hx).2⟩

/-! ## The scheduler -/

/-- **The spec's own references of retained objects are retained** (closure at `σ`): a retained TCB's SC, and the
members of the release queue and ready queues. -/
structure UtSpecClosedA (D : Set Fl4SpecA64.ObjRef) (σ : Fl4SpecA64.State Unit) : Prop where
  tcbSc : ∀ u x p, u ∉ D → σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p → p ∉ D
  rls : ∀ u ∈ σ.releaseQueue, u ∉ D
  rq : ∀ d p u, u ∈ σ.readyQueues d p → u ∉ D

/-- `ScStateRelA`. -/
theorem utDrop_scStateA {C : Set U64} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) (hA : Fl4SpecA64.idleScPtr ∉ D) :
    ScStateRelA st (dropSetA D C) (dropMA D m) s (Fl4SpecA64.detype D σ) := by
  refine ⟨fun c hc => ?_⟩
  show ∃ x n, (Fl4SpecA64.detype D σ).kheap (scNameA m c) = some (.schedContext x n) ∧ _
  rw [detype_keptA σ (scName_keptA hA hc.2)]
  exact h.sc c hc.1

/-- `ScPlacedA`. -/
theorem utDrop_scPlacedA {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState}
    {σ : Fl4SpecA64.State Unit} (h : ScPlacedA th ksb C m σ) :
    ScPlacedA (dropThA D th) ksb (dropSetA D C) (dropMA D m) (Fl4SpecA64.detype D σ) where
  inj := fun c hc c' hc' e => h.inj c hc.1 c' hc'.1 e
  disj := fun c hc c' hc' hne x n x' n' hx hx' a ha =>
    h.disj c hc.1 c' hc'.1 hne x n x' n' (detype_someA.1 hx).2 (detype_someA.1 hx').2 a ha
  out := fun c hc x n hx a ha =>
    have h1 := h.out c hc.1 x n (detype_someA.1 hx).2 a ha
    ⟨fun p k hp => h1.1 p k (dropThA_someA.1 hp).2, h1.2⟩

/-- `ScCovA`'s producer premise from `ScPlacedA`'s naming: an SC whose name is retained is retained, when the
idle SC's own address is. -/
theorem utDrop_scRenKeptA {C : Set U64} {m : Fl4SpecA64.McState}
    (h : ∀ c ∈ C, specPtr c = m.idleScOf m.curCore → specPtr c ∉ D) :
    ∀ c ∈ C, scNameA m c ∉ D → specPtr c ∉ D := by
  intro c hc hn
  unfold scNameA at hn
  split at hn
  · rename_i e
    exact h c hc e
  · exact hn

/-- `RunQA`. -/
theorem utDrop_runQA {σ : Fl4SpecA64.State Unit} (h : RunQA σ) (hc : UtSpecClosedA D σ) :
    RunQA (Fl4SpecA64.detype D σ) := by
  refine ⟨fun d p t ht => ?_, fun t ht => ?_⟩
  · rw [detype_keptA σ (hc.rq d p t ht)]
    exact h.1 d p t ht
  · rw [detype_keptA σ (hc.rls t ht)]
    exact h.2 t ht

/-- `RdA`. -/
theorem utDrop_rdA {σ : Fl4SpecA64.State Unit} (h : RdA σ) : RdA (Fl4SpecA64.detype D σ) := by
  intro u x hu hcl y scp z n hx hsc hy hact hnr
  exact h u x (detype_someA.1 hu).2 hcl y scp z n (detype_someA.1 hx).2 hsc (detype_someA.1 hy).2 hact hnr

/-- `ScInvA`. `hpos`: an active SC has a refill (`SInvXA.rpos`). -/
theorem utDrop_scInvA {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} (h : ScInvA m σ)
    (hc : UtSpecClosedA D σ)
    (hpos : ∀ p y k, σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → y.scRefills ≠ []) :
    ScInvA (dropMA D m) (Fl4SpecA64.detype D σ) := by
  have hrel : ∀ u ∈ σ.releaseQueue, ∃ x p y n, σ.kheap u = some (.tcb x) ∧ x.tcbSchedContext = some p ∧
      σ.kheap p = some (.schedContext y n) ∧ Fl4SpecA64.scActive y = true ∧ u ∉ D ∧ p ∉ D := by
    intro u hu
    obtain ⟨x, p, y, n, h1, h2, h3, h4⟩ := h.relSc u hu
    exact ⟨x, p, y, n, h1, h2, h3, h4, hc.rls u hu, hc.tcbSc u x p (hc.rls u hu) h1 h2⟩
  have hrt : ∀ u ∈ σ.releaseQueue, specRtA (Fl4SpecA64.detype D σ) u = specRtA σ u := by
    intro u hu
    obtain ⟨x, p, y, n, h1, h2, h3, h4, hu', hp'⟩ := hrel u hu
    have hne := hpos p y n h3 h4
    rw [specRtA_of h1 h2 h3 hne,
      specRtA_of (σ := Fl4SpecA64.detype D σ) (by rw [detype_keptA σ hu']; exact h1) h2
        (by rw [detype_keptA σ hp']; exact h3) hne]
  exact
    { refills := fun p y n hp => h.refills p y n (detype_someA.1 hp).2
      rr := fun p y n hp => h.rr p y n (detype_someA.1 hp).2
      ntfnIdle := fun q x hq => h.ntfnIdle q x (detype_someA.1 hq).2
      ntfnIdleOf := fun q x hq => h.ntfnIdleOf q x (detype_someA.1 hq).2
      relSc := fun u hu => by
        obtain ⟨x, p, y, n, h1, h2, h3, h4, hu', hp'⟩ := hrel u hu
        exact ⟨x, p, y, n, by rw [detype_keptA σ hu']; exact h1, h2, by rw [detype_keptA σ hp']; exact h3, h4⟩
      sorted := h.sorted.imp_of_mem fun {a b} ha hb hab => by
        rw [hrt a ha, hrt b hb]
        exact hab
      back := fun u x p hu hsc => by
        obtain ⟨hk, hu⟩ := detype_someA.1 hu
        rw [detype_keptA σ (hc.tcbSc u x p hk hu hsc)]
        exact h.back u x p hu hsc
      tcbScNotIdle := fun u x p hu hsc => h.tcbScNotIdle u x p (detype_someA.1 hu).2 hsc }

/-- `QueueRel` over a smaller set that still holds the queue's members. -/
theorem utDrop_queueRelA {mem : U64 → U64} {T : Set U64} {l : tcbqueue.Link} {q : tcbqueue.Queue} {xs : List U64}
    (h : QueueRel mem T l q xs) (hk : ∀ t ∈ xs, specPtr t ∉ D) : QueueRel mem (dropSetA D T) l q xs :=
  ⟨h.nodup, fun t ht => ⟨h.mem t ht, hk t ht⟩, h.head, h.last, h.seg⟩

/-- `SchedCoreA`. **(A64 P1 dependency, `DeadQ`)** `hQ` / `hR`: no removed TCB is in a ready or release queue. -/
theorem utDrop_schedCoreA {T Cs : Set U64} {s : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedCoreA st T Cs s Q R)
    (hQ : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Q c p, specPtr t ∉ D)
    (hR : ∀ c ∈ Cs, ∀ t ∈ R c, specPtr t ∉ D) : SchedCoreA st (dropSetA D T) Cs s Q R where
  tcbs := fun t ht => h.tcbs t ht.1
  nodes := fun c hc =>
    have n := h.nodes c hc
    ⟨n.align, n.fits, fun t ht => n.disj t ht.1⟩
  aff := fun t ht => h.aff t ht.1
  prio := fun t ht => h.prio t ht.1
  ready := fun c hc =>
    have r := h.ready c hc
    ⟨⟨fun p hp => utDrop_queueRelA (r.1.rel p hp) (hQ c hc p hp), r.1.disj⟩, r.2⟩
  release := fun c hc => utDrop_queueRelA (h.release c hc) (hR c hc)
  inQ := h.inQ
  inR := h.inR
  queued := fun t ht => h.queued t ht.1
  released := fun t ht => h.released t ht.1
  excl := fun t ht => h.excl t ht.1

/-- `SchedRelNoStA`. -/
theorem utDrop_schedNoStA {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (h : SchedRelNoStA (L := L) T C Cs curOf curScOf s σ m) (hA : Fl4SpecA64.idleScPtr ∉ D) :
    SchedRelNoStA (L := L) (dropSetA D T) (dropSetA D C) Cs curOf curScOf s (Fl4SpecA64.detype D σ) (dropMA D m) where
  core := h.core
  cpuCs := h.cpuCs
  curOfW := h.curOfW
  curScOfW := h.curScOfW
  cur := h.cur
  csc := h.csc
  idle := h.idle
  idleOf := h.idleOf
  idleScOf := h.idleScOf
  act := h.act
  time := h.time
  aff := fun t ht => by
    show (if specPtr t ∈ D then none else m.tcbAffinity (specPtr t)) = _
    rw [ite_eq_right ht.2]
    exact h.aff t ht.1
  affT := fun p c hp => by
    change (if p ∈ D then none else m.tcbAffinity p) = some c at hp
    by_cases hk : p ∈ D
    · rw [ite_eq_left hk] at hp
      cases hp
    rw [ite_eq_right hk] at hp
    obtain ⟨t, ht, e⟩ := h.affT p c hp
    exact ⟨t, ⟨ht, e ▸ hk⟩, e⟩
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.tcb t ht.1
  sc := fun c hc => by
    show ∃ y n, (Fl4SpecA64.detype D σ).kheap (scRenA m c) = some (.schedContext y n) ∧ _
    rw [detype_keptA σ (scRen_keptA hA hc.2)]
    exact h.sc c hc.1
  scOff := fun c hc => h.scOff c hc.1

/-- `JStage3A.sr`. `hQ` / `hR` **(A64 P1 dependency, `DeadQ`)**; closure: the current thread, every core's current SC (item B) and a
pending switch target are retained. -/
theorem utDrop_schedSRA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : SchedSRA st Z m κ s σ) (hA : Fl4SpecA64.idleScPtr ∉ D) (hc : UtSpecClosedA D σ)
    (hsc : ∀ t ∈ Z.T, specPtr t ∉ D → L.mem s (scA t) ≠ 0#u64 → specPtr (L.mem s (scA t)) ∉ D)
    (hirq : ∀ i : U64, i.val < 5376 → specPtr (Fl4ProofsA64.P1.irqSlotA (L.ksb s) i) ∉ D)
    (hQ : ∀ c ∈ Z.Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Z.Q c p, specPtr t ∉ D)
    (hR : ∀ c ∈ Z.Cs, ∀ t ∈ Z.R c, specPtr t ∉ D)
    (hcur : specPtr (L.curW s) ∉ D)
    (hcsc : ∀ c ∈ Z.Cs, specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ D)
    (hact : ∀ u, σ.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T → specPtr u ∉ D)
    (hpos : ∀ p y k, σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → y.scRefills ≠ []) :
    SchedSRA st (dropZA D Z) (dropMA D m) κ s (Fl4SpecA64.detype D σ) :=
  { sch := utDrop_schedNoStA h.sch hA
    rest := utDrop_schedRestA h.rest hA hsc
    scr := utDrop_scStateA h.scr hA
    scp := utDrop_scPlacedA h.scp
    thT := fun t => by
      show dropThA D Z.th t = some .tcb ↔ t ∈ Z.T ∧ specPtr t ∉ D
      rw [dropThA_someA, h.thT t, and_comm]
    place := utDrop_placeA h.place hirq
    csN := h.csN
    ksFit := h.ksFit
    curT := ⟨h.curT, hcur⟩
    core := utDrop_schedCoreA h.core hQ hR
    curOn := h.curOn
    run := utDrop_runQA h.run hc
    actOn := fun u hu => ⟨⟨(h.actOn u hu).1, hact u hu (h.actOn u hu).1⟩, (h.actOn u hu).2⟩
    cscC := ⟨h.cscC, hcsc _ h.sch.cpuCs⟩
    inv := utDrop_scInvA h.inv hc hpos
    scCore := fun c hc' => h.scCore c hc'.1
    cscAll := fun c hc' => ⟨h.cscAll c hc', hcsc c hc'⟩
    rd := utDrop_rdA h.rd }

/-! ## Endpoints, notifications, replies -/

/-- `EpStateRel`. Closure: a TCB that is not inactive (`hlive`, so every queue member) and a retained receiver's
reply (`hr`) are retained. `Bf'` is any subset of the buffers. -/
theorem utDrop_epStateA {T E R : Set U64} {Bf Bf' : Set (U64 × Fl4SpecA64.Word)} {mem : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (h : EpStateRel T E R Bf mem σ) (hBf : Bf' ⊆ Bf)
    (hlive : ∀ t ∈ T, (mem (stA t)).val ≠ 0 → specPtr t ∉ D)
    (hr : ∀ t ∈ T, specPtr t ∉ D → (mem (stA t)).val = 3 → mem (tReplyA t) ≠ 0#u64 →
      specPtr (mem (tReplyA t)) ∉ D) :
    EpStateRel (dropSetA D T) (dropSetA D E) (dropSetA D R) Bf' mem (Fl4SpecA64.detype D σ) where
  ep := fun e he => by
    rw [detype_keptA σ he.2]
    obtain ⟨x, hx, ho⟩ := h.ep e he.1
    refine ⟨x, hx, ?_⟩
    cases x with
    | idleEP => exact ⟨ho.1, utDrop_queueRelA ho.2 (fun _ h => absurd h List.not_mem_nil)⟩
    | sendEP q =>
      obtain ⟨h1, xs, h2, h3, h4, h5⟩ := ho
      exact ⟨h1, xs, h2, h3, utDrop_queueRelA h4 (fun y hy => hlive y (h4.mem y hy) (by rw [(h5 y hy).1]; decide)), h5⟩
    | recvEP q =>
      obtain ⟨h1, xs, h2, h3, h4, h5⟩ := ho
      exact ⟨h1, xs, h2, h3, utDrop_queueRelA h4 (fun y hy => hlive y (h4.mem y hy) (by rw [(h5 y hy).1]; decide)), h5⟩
  reply := fun r hr => by
    rw [detype_keptA σ hr.2]
    exact h.reply r hr.1
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    obtain ⟨x, hx, ho⟩ := h.tcb t ht.1
    refine ⟨x, hx, { ho with recv := fun e r sd hs => ?_ }⟩
    obtain ⟨h1, h2⟩ := ho.recv e r sd hs
    have h3 : (mem (stA t)).val = 3 := by rw [ho.st, hs]; rfl
    refine ⟨h1, fun hn => ⟨h2 hn, hr t ht.1 ht.2 h3 (fun h0 => hn ?_)⟩⟩
    rw [← h1, optRef, ite_eq_left h0]
  buf := fun bp hbp => h.buf bp (hBf hbp)

/-- `NtfnStateRel`. Closure: a TCB that is not inactive (`hlive`, so every waiter) and a retained notification's
bound TCB (`hb`) are retained. -/
theorem utDrop_ntfnStateA {N T : Set U64} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (h : NtfnStateRel N T mem σ)
    (hlive : ∀ t ∈ T, (mem (stA t)).val ≠ 0 → specPtr t ∉ D)
    (hb : ∀ n ∈ N, specPtr n ∉ D → mem (nBoundA n) ∈ T → specPtr (mem (nBoundA n)) ∉ D) :
    NtfnStateRel (dropSetA D N) (dropSetA D T) mem (Fl4SpecA64.detype D σ) where
  ntfn := fun n hn => by
    rw [detype_keptA σ hn.2]
    obtain ⟨x, hx, ho⟩ := h.ntfn n hn.1
    refine ⟨x, hx, { ho with obj := ?_, bound_mem := fun h0 => ⟨ho.bound_mem h0, hb n hn.1 hn.2 (ho.bound_mem h0)⟩ }⟩
    have o := ho.obj
    revert o
    cases x.ntfnObj with
    | idleNtfn => exact fun o => ⟨o.1, utDrop_queueRelA o.2 (fun _ h => absurd h List.not_mem_nil)⟩
    | activeNtfn b => exact fun o => ⟨o.1, utDrop_queueRelA o.2.1 (fun _ h => absurd h List.not_mem_nil), o.2.2⟩
    | waitingNtfn q =>
      intro o
      obtain ⟨h1, xs, h2, h3, h4, h5⟩ := o
      exact ⟨h1, xs, h2, h3, utDrop_queueRelA h4 (fun y hy => hlive y (h4.mem y hy) (by rw [(h5 y hy).1]; decide)), h5⟩
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.tcb t ht.1

/-- `ReplyStackRelA`. Closure: an SC and the replies of its stack are retained or removed together (`hstk`), and a
retained reply's non-zero links are retained (`hlk`). -/
theorem utDrop_replyStackA {mem : U64 → U64} {R C : Set U64} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {stack : U64 → List U64}
    (h : ReplyStackRelA mem R C σ (scNameA m) stack) (hA : Fl4SpecA64.idleScPtr ∉ D)
    (hstk : ∀ sc ∈ C, ∀ r ∈ stack sc, (specPtr sc ∉ D ↔ specPtr r ∉ D))
    (hlk : ∀ r ∈ R, specPtr r ∉ D → ∀ w, (w = mem (rNextA r) ∨ w = mem (rPrevA r)) → w ∈ R → specPtr w ∉ D) :
    ReplyStackRelA mem (dropSetA D R) (dropSetA D C) (Fl4SpecA64.detype D σ) (scNameA (dropMA D m)) stack where
  stackRel := fun sc hsc => by
    obtain ⟨⟨x, n, hx, hr⟩, h2, h3, h4⟩ := h.stackRel sc hsc.1
    refine ⟨⟨x, n, ?_, hr⟩, fun r hr => ⟨h2 r hr, (hstk sc hsc.1 r hr).1 hsc.2⟩, h3, h4⟩
    show (Fl4SpecA64.detype D σ).kheap (scNameA m sc) = _
    rw [detype_keptA σ (scName_keptA hA hsc.2)]
    exact hx
  unique := fun sc hsc sc' hsc' => h.unique sc hsc.1 sc' hsc'.1
  owner := fun r hr x hx p => by
    have h1 := h.owner r hr.1 x (detype_someA.1 hx).2 p
    refine h1.trans ⟨fun ⟨sc, hsc, e, hd⟩ => ?_, fun ⟨sc, hsc, e, hd⟩ => ⟨sc, hsc.1, e, hd⟩⟩
    exact ⟨sc, ⟨hsc, (hstk sc hsc r (List.mem_of_mem_head? hd)).2 hr.2⟩, e, hd⟩
  detached := fun r hr hno => by
    have hno' : ∀ sc ∈ C, r ∉ stack sc := fun sc hsc hm =>
      hno sc ⟨hsc, (hstk sc hsc r hm).2 hr.2⟩ hm
    obtain ⟨h1, h2, h3⟩ := h.detached r hr.1 hno'
    refine ⟨h1, fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨a, b, c⟩ := h2 h0
      exact ⟨⟨a, hlk r hr.1 hr.2 _ (Or.inl rfl) a⟩, fun sc hsc => b sc hsc.1, c⟩
    · obtain ⟨a, b, c⟩ := h3 h0
      exact ⟨⟨a, hlk r hr.1 hr.2 _ (Or.inr rfl) a⟩, fun sc hsc => b sc hsc.1, c⟩

/-- `YieldRelA`. Closure: a retained TCB's yield target (`hto`) and a retained SC's yielder (`hfrom`) are
retained. -/
theorem utDrop_yieldA {T C : Set U64} {m : Fl4SpecA64.McState} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (h : YieldRelA T C m mem σ) (hA : Fl4SpecA64.idleScPtr ∉ D)
    (hto : ∀ t ∈ T, specPtr t ∉ D → mem (yieldA t) ∈ C → specPtr (mem (yieldA t)) ∉ D)
    (hfrom : ∀ c ∈ C, specPtr c ∉ D → ∀ y n, σ.kheap (scNameA m c) = some (.schedContext y n) →
      ∀ p, y.scYieldFrom = some p → p ∉ D) :
    YieldRelA (dropSetA D T) (dropSetA D C) (dropMA D m) mem (Fl4SpecA64.detype D σ) where
  tcb := fun t ht => by
    rw [detype_keptA σ ht.2]
    exact h.tcb t ht.1
  toSc := fun t ht h0 => by
    obtain ⟨hc, y, n, hy, hf⟩ := h.toSc t ht.1 h0
    have hk := hto t ht.1 ht.2 hc
    refine ⟨⟨hc, hk⟩, y, n, ?_, hf⟩
    show (Fl4SpecA64.detype D σ).kheap (scNameA m _) = _
    rw [detype_keptA σ (scName_keptA hA hk)]
    exact hy
  frm := fun c hc y n hy p hp => by
    have hy' := (detype_someA.1 hy).2
    obtain ⟨t, ht, e, hm⟩ := h.frm c hc.1 y n hy' p hp
    exact ⟨t, ⟨ht, e ▸ hfrom c hc.1 hc.2 y n hy' p hp⟩, e, hm⟩

/-- `IPlacedA`. -/
theorem utDrop_iplacedA {N T E R : Set U64} {Bf Bf' : Set (U64 × Fl4SpecA64.Word)} (h : IPlacedA N T E R Bf)
    (hBf : Bf' ⊆ Bf) : IPlacedA (dropSetA D N) (dropSetA D T) (dropSetA D E) (dropSetA D R) Bf' := by
  have hw : ∀ a, BufW Bf' a → BufW Bf a := fun a ⟨bp, hbp, rest⟩ => ⟨bp, hBf hbp, rest⟩
  exact
    { n := ⟨fun t ht => h.n.tcb t ht.1, fun n hn => h.n.ntfn n hn.1, fun n hn t ht => h.n.disj n hn.1 t ht.1⟩
      e :=
        { tcb := fun t ht => h.e.tcb t ht.1
          ep := fun e he => h.e.ep e he.1
          rep := fun r hr => h.e.rep r hr.1
          et := fun e he t ht => h.e.et e he.1 t ht.1
          rt := fun r hr t ht => h.e.rt r hr.1 t ht.1
          er := fun e he r hr => h.e.er e he.1 r hr.1
          balign := fun a ha => h.e.balign a (hw a ha)
          bt := fun a ha t ht => h.e.bt a (hw a ha) t ht.1
          be := fun a ha e he => h.e.be a (hw a ha) e he.1
          br := fun a ha r hr => h.e.br a (hw a ha) r hr.1
          binj := fun bp hbp bq hbq => h.e.binj bp (hBf hbp) bq (hBf hbq) }
      ne := fun n hn e he => h.ne n hn.1 e he.1
      nr := fun n hn r hr => h.nr n hn.1 r hr.1
      nb := fun n hn a ha => h.nb n hn.1 a (hw a ha) }

/-- The IPC buffers all of whose 128 words are retained. -/
def dropBfA (D : Set Fl4SpecA64.ObjRef) (Bf : Set (U64 × Fl4SpecA64.Word)) : Set (U64 × Fl4SpecA64.Word) :=
  {bp | bp ∈ Bf ∧ ∀ k : U64, k.val < 128 → specPtr (bufW bp.1 k) ∉ D}

/-- `IpcSchedPlacementA`. `hbuf`: a retained buffer's container is retained (no object straddles `D`). -/
theorem utDrop_ipcPlaceA {th : TypedHeapA} {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    (h : IpcSchedPlacementA th N E R Bf)
    (hbuf : ∀ b, BufW (dropBfA D Bf) b → ∀ p len, th p = some (.other len) → p.val ≤ b.val → b.val < p.val + len →
      specPtr p ∉ D) :
    IpcSchedPlacementA (dropThA D th) (dropSetA D N) (dropSetA D E) (dropSetA D R) (dropBfA D Bf) where
  notification := fun n hn => dropThA_someA.2 ⟨hn.2, h.notification n hn.1⟩
  endpoint := fun e he => dropThA_someA.2 ⟨he.2, h.endpoint e he.1⟩
  reply := fun r hr => dropThA_someA.2 ⟨hr.2, h.reply r hr.1⟩
  buffer := fun b hb => by
    obtain ⟨bp, hbp, rest⟩ := hb
    obtain ⟨p, len, h1, h2, h3⟩ := h.buffer b ⟨bp, hbp.1, rest⟩
    exact ⟨p, len, dropThA_someA.2 ⟨hbuf b ⟨bp, hbp, rest⟩ p len h1 h2 h3, h1⟩, h2, h3⟩

set_option linter.unusedSectionVars false in
/-- `BufCover`. `hw`: a retained thread's IPC buffer is retained, all of its words. -/
theorem utDrop_bufCoverA {T : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : BufCover st T Bf s σ)
    (hw : ∀ t ∈ T, specPtr t ∉ D → ∀ w, msg.lookup_ipc_buffer st s false t = ok w ∨
      msg.lookup_ipc_buffer st s true t = ok w → w ≠ 0#u64 → ∀ k : U64, k.val < 128 → specPtr (bufW w k) ∉ D) :
    BufCover st (dropSetA D T) (dropBfA D Bf) s (Fl4SpecA64.detype D σ) := by
  intro t ht x b sb w hx hsb hl
  obtain ⟨h1, h2⟩ := h t ht.1 x b sb w (detype_someA.1 hx).2 hsb hl
  refine ⟨⟨h1, hw t ht.1 ht.2 w ?_ h2⟩, h2⟩
  cases b
  · exact Or.inl hl
  · exact Or.inr hl

/-! ## `SInvXA` -/

/-- `SInvXA`. Closure: the current thread and SC, the idle objects (`hcur`, `hidle`), the interrupt CNodes (`hirq`)
and the queue members are retained. -/
theorem utDrop_sinvA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SInvXA σ m n)
    (hc : UtSpecClosedA D σ) (hA : Fl4SpecA64.idleScPtr ∉ D) (hcur : σ.curThread ∉ D) (hcsc : σ.curSc ∉ D)
    (hidle : σ.idleThread ∉ D)
    (hirq : ∀ irq : Fl4SpecA64.Irq, irq.toNat < Fl4SpecA64.fl4IrqCount → σ.interruptIrqNode irq ∉ D) :
    SInvXA (Fl4SpecA64.detype D σ) (dropMA D m) n where
  mc :=
    { curCore_lt := h.mc.curCore_lt
      idleThread_inj := h.mc.idleThread_inj
      idleSc_inj := h.mc.idleSc_inj
      affinity_lt := fun t c ht => by
        change (if t ∈ D then none else m.tcbAffinity t) = some c at ht
        by_cases hk : t ∈ D
        · rw [ite_eq_left hk] at ht
          cases ht
        · rw [ite_eq_right hk] at ht
          exact h.mc.affinity_lt t c ht }
  view := h.view
  curTcb := by
    show ∃ x, (Fl4SpecA64.detype D σ).kheap σ.curThread = some (.tcb x)
    rw [detype_keptA σ hcur]
    exact h.curTcb
  idleTcb := by
    show ∃ x, (Fl4SpecA64.detype D σ).kheap σ.idleThread = some (.tcb x) ∧ _
    rw [detype_keptA σ hidle]
    exact h.idleTcb
  onlyIdle := fun t x ht => h.onlyIdle t x (detype_someA.1 ht).2
  idleSc := by
    show ∃ x y k, (Fl4SpecA64.detype D σ).kheap σ.idleThread = some (.tcb x) ∧ _ ∧
      (Fl4SpecA64.detype D σ).kheap Fl4SpecA64.idleScPtr = some (.schedContext y k) ∧ y.scTcb = some σ.idleThread
    rw [detype_keptA σ hidle, detype_keptA σ hA]
    exact h.idleSc
  curSc := by
    show ∃ y k, (Fl4SpecA64.detype D σ).kheap σ.curSc = some (.schedContext y k)
    rw [detype_keptA σ hcsc]
    exact h.curSc
  ctQ := h.ctQ
  idleQ := h.idleQ
  rq := fun d p t ht => by
    rw [detype_keptA σ (hc.rq d p t ht)]
    exact h.rq d p t ht
  rls := fun t ht => by
    rw [detype_keptA σ (hc.rls t ht)]
    exact h.rls t ht
  rpos := fun p y k hp => h.rpos p y k (detype_someA.1 hp).2
  zc := (CurFactsA.back (σ := σ) (σ' := Fl4SpecA64.detype D σ) ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun _ hq => hq) rfl rfl rfl
    (fun t x hx => ⟨x, (detype_someA.1 hx).2, rfl⟩)
    (fun t x hx hm => ⟨x, by rw [detype_keptA σ (hc.rls t hm)]; exact hx, id⟩)
    (fun y k e => ⟨y, (detype_someA.1 e).2, fun a => ⟨a, id⟩⟩)).1
  rlsRun := (CurFactsA.back (σ := σ) (σ' := Fl4SpecA64.detype D σ) ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun _ hq => hq) rfl rfl rfl
    (fun t x hx => ⟨x, (detype_someA.1 hx).2, rfl⟩)
    (fun t x hx hm => ⟨x, by rw [detype_keptA σ (hc.rls t hm)]; exact hx, id⟩)
    (fun y k e => ⟨y, (detype_someA.1 e).2, fun a => ⟨a, id⟩⟩)).2.1
  curScReady := (CurFactsA.back (σ := σ) (σ' := Fl4SpecA64.detype D σ) ⟨h.zc, h.rlsRun, h.curScReady⟩ (fun _ hq => hq) rfl rfl rfl
    (fun t x hx => ⟨x, (detype_someA.1 hx).2, rfl⟩)
    (fun t x hx hm => ⟨x, by rw [detype_keptA σ (hc.rls t hm)]; exact hx, id⟩)
    (fun y k e => ⟨y, (detype_someA.1 e).2, fun a => ⟨a, id⟩⟩)).2.2
  faultSt := fun t x hx f => h.faultSt t x (detype_someA.1 hx).2 f
  irqN :=
    { node := by
        refine ⟨⟨h.irqN.node.1.1, fun irq hi => ?_⟩, fun irq hi n' => ?_⟩
        · obtain ⟨cs, h1, h2⟩ := h.irqN.node.1.2 irq hi
          refine ⟨cs, ?_, h2⟩
          show (Fl4SpecA64.detype D σ).kheap (σ.interruptIrqNode irq) = _
          rw [detype_keptA σ (hirq irq hi)]
          exact h1
        · rintro ⟨cs, h1, h2⟩
          exact h.irqN.node.2 irq hi n' ⟨cs, (detype_someA.1 h1).2, h2⟩
      slot := fun irq hi o b a ho => h.irqN.slot irq hi o b a (detype_someA.1 ho).2
      ref := fun p o b a ho => h.irqN.ref p o b a (detype_someA.1 ho).2 }

/-! ## `sys`, the CDT tree, and the device case -/

/-- **The slots off the region** are those whose spec address is retained, when every slot lies in a heap object. -/
theorem utD_offRA {H : Heap} {OS : Set U64} {p : U64} {lo hi : Nat} (hlo : lo = p.val)
    (hmem : ∀ q : U64, specPtr q ∈ D ↔ lo ≤ q.val ∧ q.val < hi) (hin : RegionIn H lo hi)
    (hs : ∀ x ∈ OS, ∃ q k, H q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + 2 ^ k.bits) :
    dropSetA D OS = OffR lo hi OS := by
  have _ := hlo
  ext x
  show x ∈ OS ∧ specPtr x ∉ D ↔ x ∈ OS ∧ (x.val + 32 ≤ lo ∨ hi ≤ x.val)
  refine and_congr_right fun hx => ?_
  rw [hmem x]
  obtain ⟨q, k, hq, h1, h2⟩ := hs x hx
  by_cases hm : MeetsR lo hi q.val (q.val + 2 ^ k.bits)
  · obtain ⟨a, b⟩ := hin q k hq hm
    omega
  · unfold MeetsR at hm
    omega

/-- **`CdtRelA.tree`** over the retained slots, from A64 P1's tree. `hsub` / `hnul`: closure item A (the J5
instance's `FinStA.sub` / `.nul`); `hgone`: a removed object's slots are null. -/
theorem utDrop_treeA {th : TypedHeapA} {OS : Set U64} {s : S} {G : List (List U64)} {par : U64 → Option U64}
    (h : TreeA st OS G par s) (hsub : ∀ a, IsSlotA th a → a ∈ OS) (hnul : ∀ x ∈ OS, ¬ IsSlotA th x → capA st s x = .Null)
    (hgone : ∀ x ∈ OS, IsSlotA th x → ¬ IsSlotA (dropThA D th) x → capA st s x = .Null) :
    TreeA st {a | IsSlotA (dropThA D th) a} G par s :=
  cdtTree_of h (fun a ha => hsub a (isSlot_dropA ha)) fun x hx hn => by
    by_cases hs : IsSlotA th x
    · exact hgone x hx hs hn
    · exact hnul x hx hs

/-- **`sys.sysl`** (with `SymL` and `BlkOK`) over the dropped heap, A64 P1's `SysL.dropR` as a step that writes
nothing. `Y`: `SymL`, which the unified record does not carry. -/
theorem utDrop_syslA {H : Heap} {Cs Rp Nt OS : Set U64} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {x p sb fi : U64} {ia ie : Nat} {Ac : Set U64} (P : SysPlace st H Cs H.frame Rp Nt OS s extra x)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s)))) (hcx : capA st s x = .Untyped p sb fi false)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x) (hfi : fi.val ≤ 2 ^ sb.val)
    (hUZ : UtZeroA st OS s) :
    SysL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s ∧
      SymL st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs s ∧
      BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac s :=
  SysL.dropR P hb B Y DK hrun hcx hnd (WritesIn.refl _ _) (fun _ _ _ => rfl) hcx hfi
    (fun u hu => hUZ u hu.1)

/-- **`sys.ent` but its VSpace clause** (`vs : VsTy`, after the freeze): heap, block invariants, slot set and user
words over the dropped heap. -/
theorem utDrop_entA {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {p : U64} {sb : Nat}
    (h : EntryInvA3 st H Cs OS U Ac Pp Tb Lv s)
    (DK : DropOK st H (RegionD H p.val (p.val + 2 ^ sb)) Cs s) (hin : RegionIn H p.val (p.val + 2 ^ sb)) :
    HeapOK (H.drop (RegionD H p.val (p.val + 2 ^ sb))) ∧
    BXI st (H.drop (RegionD H p.val (p.val + 2 ^ sb))).tcbs Cs (H.drop (RegionD H p.val (p.val + 2 ^ sb))).omega
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))) (H.drop (RegionD H p.val (p.val + 2 ^ sb))).frame
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))).replies (H.drop (RegionD H p.val (p.val + 2 ^ sb))).scs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))).ntfns (H.drop (RegionD H p.val (p.val + 2 ^ sb))).scBits Ac s ∧
    OSOK (H.drop (RegionD H p.val (p.val + 2 ^ sb))).tcbs (H.drop (RegionD H p.val (p.val + 2 ^ sb))).omega
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))).frame (OffR p.val (p.val + 2 ^ sb) OS) ∧
    Fl4ProofsA64.P1.UserOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb))).tcbs Cs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb))) U s ∧
    (L.ksb s).val + 788736 ≤ 2 ^ 64 := by
  obtain ⟨hQ, hB, hX, hSg, hS⟩ := h.bxi
  have blk := BlkOK.drop DK (Ac := Ac) ⟨hQ, hB, hX, hS, hSg⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := blk
  have os := OSOK.dropR (lo := p.val) (hi := p.val + 2 ^ sb) h.heap h.os hin
  -- the signature words only shrink, so the slots stay outside them
  have os' : OSOK (H.drop (RegionD H p.val (p.val + 2 ^ sb))).tcbs (H.drop (RegionD H p.val (p.val + 2 ^ sb))).omega
      (H.drop (RegionD H p.val (p.val + 2 ^ sb))).frame (OffR p.val (p.val + 2 ^ sb) OS) :=
    ⟨fun x hx => ⟨(os.slot x hx).1, fun o ho h8 => ((os.slot x hx).2 o ho h8).imp id
      fun w => ⟨w.1, fun hf => w.2 (Heap.frame_drop_sub hf)⟩⟩, os.fit, os.disj, os.nz⟩
  refine ⟨HeapOK.drop h.heap, ⟨b1, b2, b3, b5, b4⟩, os', fun b hb => ?_, h.ksw⟩
  obtain ⟨u1, u2, u3⟩ := h.user b hb
  refine ⟨u1.sub Heap.tcbs_drop_sub, fun hm => u2 (Heap.omega_drop_sub hm), fun e he => u3 e ?_⟩
  exact he.imp (fun x => (Heap.drop_eq_some.1 x).2) (fun x => (Heap.drop_eq_some.1 x).2)

/-- **A region that holds nothing of the record** (a device untyped, Architect 00:06Z): the drop changes nothing. -/
theorem utDrop_deviceA {Z : XSetsA} {H : Heap} {OS : Set U64} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hth : ∀ p, Z.th p ≠ none → specPtr p ∉ D)
    (hsets : ∀ p, p ∈ Z.T ∨ p ∈ Z.C ∨ p ∈ Z.V ∨ p ∈ Z.X ∨ p ∈ Z.Y ∨ p ∈ Z.Pp ∨ p ∈ Z.S1 ∨ p ∈ Z.T2 →
      specPtr p ∉ D)
    (hH : ∀ p, H p ≠ none → specPtr p ∉ D) (hOS : ∀ x ∈ OS, specPtr x ∉ D)
    (hk : ∀ q ∈ D, σ.kheap q = none) (ha : ∀ q ∈ D, m.tcbAffinity q = none) :
    dropZA D Z = Z ∧ dropHA D H = H ∧ dropSetA D OS = OS ∧ Fl4SpecA64.detype D σ = σ ∧ dropMA D m = m := by
  have set : ∀ X : Set U64, (∀ p ∈ X, specPtr p ∉ D) → dropSetA D X = X := fun X h =>
    Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, h p hp⟩⟩
  have fn : ∀ {β : Type} (f : U64 → Option β), (∀ p, f p ≠ none → specPtr p ∉ D) →
      (fun p => if specPtr p ∈ D then none else f p) = f := by
    intro β f h
    funext p
    by_cases hd : specPtr p ∈ D
    · rw [ite_eq_left hd]
      by_contra hne
      exact h p (Ne.symm hne) hd
    · rw [ite_eq_right hd]
  refine ⟨?_, fn H hH, set OS hOS, ?_, ?_⟩
  · have e1 : dropThA D Z.th = Z.th := fn Z.th hth
    have eT := set Z.T fun p h => hsets p (Or.inl h)
    have eC := set Z.C fun p h => hsets p (Or.inr (Or.inl h))
    have eV := set Z.V fun p h => hsets p (Or.inr (Or.inr (Or.inl h)))
    have eX := set Z.X fun p h => hsets p (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have eY := set Z.Y fun p h => hsets p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have eP := set Z.Pp fun p h => hsets p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have eS := set Z.S1 fun p h => hsets p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have e2 := set Z.T2 fun p h => hsets p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    unfold dropZA
    rw [e1, eT, eC, eV, eX, eY, eP, eS, e2]
  · have : (fun x => if x ∈ D then none else σ.kheap x) = σ.kheap := by
      funext q
      by_cases hd : q ∈ D
      · rw [ite_eq_left hd, hk q hd]
      · rw [ite_eq_right hd]
    unfold Fl4SpecA64.detype
    rw [this]
  · have : (fun p => if p ∈ D then none else m.tcbAffinity p) = m.tcbAffinity := by
      funext q
      by_cases hd : q ∈ D
      · rw [ite_eq_left hd, ha q hd]
      · rw [ite_eq_right hd]
    unfold dropMA
    rw [this]

end

end

end Fl4ProofsA64.P3
