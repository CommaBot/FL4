/-
P3 (aarch64, A64-P3-MCS gen 10): **the MCS write set and spec frame as one composable bundle** (ruling 01:39Z gen-10
item 1), placed below `ScSwitchA` so that every scheduler step can state its frame.

* **`SKeepA σ σ'`** (gen 9, moved here from `P3/ScRetA`): every object that is neither an SC nor a TCB is kept, every
  TCB is kept up to its `tcbSchedContext`.
* **`SSzA σ σ'`** (new): every SC object of `σ'` was an SC object of `σ` of the same size. It is what carries the SC
  footprint `ScFootA` (sized by the spec objects) from an intermediate state back to the start state.
* **`SWrA Z s`**: the scheduler words, i.e. the kernel-state block `[ksb, ksb + ksSizeA)` and the `SC` / scheduler-queue
  link / `IN_QUEUES` words of the TCBs of `Z.T`; **`MWrA Z m σ s`** (gen 9, moved here from `P3/ScFrameA`, same
  definition) `= ScFootA Z.C m σ ∨ SWrA Z s`.
* **`MFrA Z m s s' σ σ'`** = `WritesIn s s' (MWrA Z m σ s)` ∧ `SKeepA σ σ'` ∧ `SSzA σ σ'`; **`MFrA.trans`** composes
  two steps whose views agree on `C` and `T` (only `Q` / `R` change along the MCS tails), via `mwr_back`
  (`SSzA` + the kept `ksb`).
* Embeddings into `SWrA`: **`SchedSRN.qfoot_swr`** (a scheduler-queue footprint `QFoot` of TCBs of `Z.T` on a core of
  `Z.Cs`), **`SchedSRN.enq_swr`** (`enqueue`'s), **`SchedSRN.act_wr`** (the write of the action word),
  `SchedSRN.repr_swr` (`REPROGRAM`).

No named premise.
-/
import Fl4ProofsA64.P3.ScEnqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64

/-- **The spec frame of the MCS tails** (module docstring). -/
structure SKeepA (σ σ' : State Unit) : Prop where
  obj : ∀ p o, σ.kheap p = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) → σ'.kheap p = some o
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    ∃ o, y = { x with tcbSchedContext := o }

theorem SKeepA.refl (σ : State Unit) : SKeepA σ σ :=
  ⟨fun _ _ h _ _ => h, fun _ x h => ⟨x, h, x.tcbSchedContext, rfl⟩⟩

theorem SKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : SKeepA σ1 σ2) (h2 : SKeepA σ2 σ3) : SKeepA σ1 σ3 := by
  refine ⟨fun p o hp h3 h4 => h2.obj p o (h1.obj p o hp h3 h4) h3 h4, fun p x hp => ?_⟩
  obtain ⟨y, hy, o, rfl⟩ := h1.tcb p x hp
  obtain ⟨z, hz, o', rfl⟩ := h2.tcb p _ hy
  exact ⟨_, hz, o', rfl⟩

theorem SKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : SKeepA σ σ' := by
  refine ⟨fun p o hp _ _ => by rw [h]; exact hp, fun p x hp => ⟨x, by rw [h]; exact hp, x.tcbSchedContext, rfl⟩⟩

/-- A step that keeps every object but the SCs (`UnbFrA.obj`'s shape). -/
theorem SKeepA.of_obj {σ σ' : State Unit}
    (h : ∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap q = some o) : SKeepA σ σ' :=
  ⟨fun p o hp h3 _ => h p o hp h3, fun p x hp => ⟨x, h p _ hp (fun _ _ e => by cases e), x.tcbSchedContext, rfl⟩⟩

/-- **The SC objects keep their sizes** (module docstring). -/
def SSzA (σ σ' : State Unit) : Prop :=
  ∀ p y n, σ'.kheap p = some (.schedContext y n) → ∃ x, σ.kheap p = some (.schedContext x n)

theorem SSzA.refl (σ : State Unit) : SSzA σ σ := fun _ y _ h => ⟨y, h⟩

theorem SSzA.trans {σ1 σ2 σ3 : State Unit} (h1 : SSzA σ1 σ2) (h2 : SSzA σ2 σ3) : SSzA σ1 σ3 := fun p y n h =>
  let ⟨x, hx⟩ := h2 p y n h
  h1 p x n hx

theorem SSzA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : SSzA σ σ' :=
  fun _ y _ hp => ⟨y, by rw [← h]; exact hp⟩

/-- One SC object replaced by one of the same size. -/
theorem SSzA.of_upd {σ σ' : State Unit} {q : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.schedContext x n))
    (h : σ'.kheap = Function.update σ.kheap q (some (.schedContext y n))) : SSzA σ σ' := by
  intro p y' k hp
  rw [h] at hp
  by_cases e : p = q
  · subst e; simp only [Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨x, hk⟩
  · rw [Function.update_of_ne e] at hp; exact ⟨y', hp⟩

/-- **One TCB rebound and one SC object replaced by one of the same size** (the donation's and the unbinding's spec
step): `SKeepA` and `SSzA`. -/
theorem SKeepA.two {σ σ' : State Unit} {N T : ObjRef} {xs ys : SchedContext} {ns : Nat} {xt : Tcb}
    {o : Option ObjRef}
    (hk : ∀ p, σ'.kheap p = if p = T then some (.tcb { xt with tcbSchedContext := o })
      else if p = N then some (.schedContext ys ns) else σ.kheap p)
    (hkN : σ.kheap N = some (.schedContext xs ns)) (hkT : σ.kheap T = some (.tcb xt)) :
    SKeepA σ σ' ∧ SSzA σ σ' := by
  refine ⟨⟨fun p o' hp h3 h4 => ?_, fun p x hp => ?_⟩, fun p y n hp => ?_⟩
  · rw [hk, if_neg (fun e => by subst e; rw [hkT] at hp; cases hp; exact h4 xt rfl),
      if_neg (fun e => by subst e; rw [hkN] at hp; cases hp; exact h3 xs ns rfl)]
    exact hp
  · rw [hk]
    by_cases e : p = T
    · subst e; rw [hkT] at hp; cases hp; exact ⟨_, if_pos rfl, o, rfl⟩
    · have e2 : p ≠ N := fun e' => by subst e'; rw [hkN] at hp; cases hp
      exact ⟨x, by rw [if_neg e, if_neg e2]; exact hp, x.tcbSchedContext, rfl⟩
  · rw [hk] at hp
    by_cases e : p = T
    · rw [if_pos e] at hp; cases hp
    · rw [if_neg e] at hp
      by_cases e2 : p = N
      · rw [if_pos e2] at hp; cases hp; exact ⟨xs, by rw [e2]; exact hkN⟩
      · rw [if_neg e2] at hp; exact ⟨y, hp⟩

end Spec

/-- The words `NdOKA` reads: the node count `NUM_NODES` `[0, 8)` (record edit F1), the schedule position and start
`[24, 40)`, the `KERNEL_ROOT` word `[48, 56)` (record edit F4) and the table `[192, 224)` of the kernel-state block `k` (record edit #8b-B1: moved here from
`P3/ScDomainA`). -/
def DomW (k b : U64) : Prop :=
  (k.val ≤ b.val ∧ b.val < k.val + 8) ∨ (k.val + 24 ≤ b.val ∧ b.val < k.val + 40) ∨
    (k.val + 48 ≤ b.val ∧ b.val < k.val + 56) ∨ (k.val + 192 ≤ b.val ∧ b.val < k.val + 224)

/-- **The kernel-state words a scheduler step may write** (Architect 23:50Z, G1; record edit #8b-B1 drops the
domain-schedule words `DomW`): the global words `[8, 24)`, `[40, 48)` and `[56, 192)` (domain, time, work counter; record edit F4 leaves the
`KERNEL_ROOT` word `[48, 56)` out) and the 128
per-core node blocks `[223488, 772352)` (ready / release queues, action, reprogram); strictly off the IRQ-node slots
`[43232, 215264)`, `OS`, VSpace and frames, the ASID table and the domain-schedule words `DomW` (`NdOKA`'s).
`next_domain` writes the latter and uses the broader `MWrDA` / `MFrDA`. (Record edit B2: the two IPI-pair words of every
node block, offsets 120 and 128, are no scheduler write: a queue operation on a thread of the current core
writes none, `P1.LawfulStore.QFootN`; `ipiZero` is framed by it.) -/
def SKsA (k b : U64) : Prop :=
  (k.val + 8 ≤ b.val ∧ b.val < k.val + 24) ∨ (k.val + 40 ≤ b.val ∧ b.val < k.val + 48) ∨
    (k.val + 56 ≤ b.val ∧ b.val < k.val + 192) ∨
    (k.val + 223488 ≤ b.val ∧ b.val < k.val + 772352 ∧ (b.val - k.val - 223488) % 4288 ≠ 120 ∧
      (b.val - k.val - 223488) % 4288 ≠ 128)

theorem SKsA.ks {k b : U64} (h : SKsA k b) : k.val ≤ b.val ∧ b.val < k.val + ksSizeA := by
  unfold ksSizeA; unfold SKsA at h; omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The scheduler words** (module docstring). -/
def SWrA (Z : XSetsA) (s : S) (b : U64) : Prop :=
  SKsA (L.ksb s) b ∨
    ∃ u ∈ Z.T, b = scA u ∨ b = nextA .Sched u ∨ b = prevA .Sched u ∨ b = inqA u

/-- **The MCS write set** (gen 9's definition; module docstring). -/
def MWrA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  ScFootA Z.C m σ b ∨ SWrA (st := st) Z s b

theorem swr_ksb {Z Z' : XSetsA} (hT : Z'.T = Z.T) {s s1 : S} (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : SWrA (st := st) Z' s1 b) : SWrA (st := st) Z s b := by
  unfold SWrA at h ⊢; rw [hk, hT] at h; exact h

theorem WritesIn.swr_trans {Z Z' : XSetsA} (hT : Z'.T = Z.T) {s s1 s2 : S}
    (h1 : WritesIn st s s1 (SWrA (st := st) Z s)) (h2 : WritesIn st s1 s2 (SWrA (st := st) Z' s1)) :
    WritesIn st s s2 (SWrA (st := st) Z s) :=
  (h1.trans h2).mono fun _ hb => hb.elim id (swr_ksb hT h1.1)

/-- An `MWrA` word of a later state of the same `C` / `T` (sizes kept, `ksb` kept) is one of the earlier state. -/
theorem mwr_back {Z Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {m : Fl4SpecA64.McState}
    {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} (hz : SSzA σ σ1) (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : MWrA (st := st) Z' m σ1 s1 b) : MWrA (st := st) Z m σ s b := by
  rcases h with ⟨c, hc, x, n, hx, ho⟩ | h
  · obtain ⟨x0, h0⟩ := hz _ x n hx
    exact Or.inl ⟨c, by rw [← hC]; exact hc, x0, n, h0, ho⟩
  · exact Or.inr (swr_ksb hT hk h)

/-- **The frame bundle** (module docstring). -/
structure MFrA (Z : XSetsA) (m : Fl4SpecA64.McState) (s s' : S) (σ σ' : Fl4SpecA64.State Unit) : Prop where
  wr : WritesIn st s s' (MWrA (st := st) Z m σ s)
  keep : SKeepA σ σ'
  sz : SSzA σ σ'

/-- The one constructor of `MFrA` to use at call sites (`ofParts wr keep sz`): a new field of the bundle gets a default
here, so the literal sites do not change (record-extension convention, `AGENTS.md`, "Proof records"). -/
theorem MFrA.ofParts {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (wr : WritesIn st s s' (MWrA (st := st) Z m σ s)) (keep : SKeepA σ σ') (sz : SSzA σ σ') :
    MFrA (st := st) Z m s s' σ σ' :=
  ⟨wr, keep, sz⟩

theorem MFrA.refl (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) :
    MFrA (st := st) Z m s s σ σ :=
  MFrA.ofParts (WritesIn.refl _ _) (SKeepA.refl σ) (SSzA.refl σ)

theorem MFrA.trans {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {s s1 s2 : S} {σ σ1 σ2 : Fl4SpecA64.State Unit}
    (F1 : MFrA (st := st) Z m s s1 σ σ1) (F2 : MFrA (st := st) Z' m s1 s2 σ1 σ2) (hC : Z'.C = Z.C)
    (hT : Z'.T = Z.T) : MFrA (st := st) Z m s s2 σ σ2 :=
  ⟨(F1.wr.trans F2.wr).mono fun _ hb => hb.elim id (mwr_back hC hT F1.sz F1.wr.1), F1.keep.trans F2.keep,
    F1.sz.trans F2.sz⟩

/-- A scheduler step (heap kept, writing scheduler words). -/
theorem MFrA.of_sw {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (hk : σ'.kheap = σ.kheap) (hw : WritesIn st s s' (SWrA (st := st) Z s)) : MFrA (st := st) Z m s s' σ σ' :=
  MFrA.ofParts (hw.mono fun _ h => Or.inr h) (SKeepA.of_kheap hk) (SSzA.of_kheap hk)

/-- **The write set of a scheduler step that advances the domain schedule** (`MWrA` and the words `DomW`). -/
def MWrDA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  MWrA (st := st) Z m σ s b ∨ DomW (L.ksb s) b

/-- **The frame bundle with the domain-schedule words** (sibling of `MFrA`, record edit #8b-B1). -/
structure MFrDA (Z : XSetsA) (m : Fl4SpecA64.McState) (s s' : S) (σ σ' : Fl4SpecA64.State Unit) : Prop where
  wr : WritesIn st s s' (MWrDA (st := st) Z m σ s)
  keep : SKeepA σ σ'
  sz : SSzA σ σ'

/-- The one constructor of `MFrDA` to use at call sites (see `MFrA.ofParts`). -/
theorem MFrDA.ofParts {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (wr : WritesIn st s s' (MWrDA (st := st) Z m σ s)) (keep : SKeepA σ σ') (sz : SSzA σ σ') :
    MFrDA (st := st) Z m s s' σ σ' :=
  ⟨wr, keep, sz⟩

theorem MFrA.toD {Z : XSetsA} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (F : MFrA (st := st) Z m s s' σ σ') : MFrDA (st := st) Z m s s' σ σ' :=
  MFrDA.ofParts (F.wr.mono fun _ h => Or.inl h) F.keep F.sz

theorem MFrDA.refl (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) :
    MFrDA (st := st) Z m s s σ σ :=
  (MFrA.refl Z m s σ).toD

/-- An `MWrDA` word of a later state of the same `C` / `T` is one of the earlier state. -/
theorem mwrd_back {Z Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {m : Fl4SpecA64.McState}
    {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} (hz : SSzA σ σ1) (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : MWrDA (st := st) Z' m σ1 s1 b) : MWrDA (st := st) Z m σ s b :=
  h.elim (fun h => Or.inl (mwr_back hC hT hz hk h)) (fun h => Or.inr (by rw [← hk]; exact h))

theorem MFrDA.trans {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {s s1 s2 : S} {σ σ1 σ2 : Fl4SpecA64.State Unit}
    (F1 : MFrDA (st := st) Z m s s1 σ σ1) (F2 : MFrDA (st := st) Z' m s1 s2 σ1 σ2) (hC : Z'.C = Z.C)
    (hT : Z'.T = Z.T) : MFrDA (st := st) Z m s s2 σ σ2 :=
  ⟨(F1.wr.trans F2.wr).mono fun _ hb => hb.elim id (mwrd_back hC hT F1.sz F1.wr.1), F1.keep.trans F2.keep,
    F1.sz.trans F2.sz⟩

/-- A step of the broader frame followed by a step of `MFrA`. -/
theorem MFrDA.transA {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {s s1 s2 : S} {σ σ1 σ2 : Fl4SpecA64.State Unit}
    (F1 : MFrDA (st := st) Z m s s1 σ σ1) (F2 : MFrA (st := st) Z' m s1 s2 σ1 σ2) (hC : Z'.C = Z.C)
    (hT : Z'.T = Z.T) : MFrDA (st := st) Z m s s2 σ σ2 :=
  F1.trans F2.toD hC hT

/-- An `MFrA` step followed by a step of the broader frame. -/
theorem MFrA.transD {Z Z' : XSetsA} {m : Fl4SpecA64.McState} {s s1 s2 : S} {σ σ1 σ2 : Fl4SpecA64.State Unit}
    (F1 : MFrA (st := st) Z m s s1 σ σ1) (F2 : MFrDA (st := st) Z' m s1 s2 σ1 σ2) (hC : Z'.C = Z.C)
    (hT : Z'.T = Z.T) : MFrDA (st := st) Z m s s2 σ σ2 :=
  F1.toD.trans F2 hC hT

/-- The kernel-state block holds every node word of the cores of `Z.Cs` (gen 9, moved from `P3/ScFrameA`). -/
theorem SchedSRN.node_in {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288) :
    (L.ksb s).val ≤ (L.nodeAt s c o).val ∧ (L.nodeAt s c o).val < (L.ksb s).val + ksSizeA := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
  have hv := nodeAt_valSc (s := s) H.ksFit hcl ho
  unfold ksSizeA; rw [hv]; omega

/-- The node words of a core of `Z.Cs` are in the narrow scheduler block `SKsA`. -/
theorem SchedSRN.node_sks {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288)
    (hI : o.val ≠ 120 ∧ o.val ≠ 128 := by first | omega | (simp only [global_simps]; decide) | simp [global_simps]) :
    SKsA (L.ksb s) (L.nodeAt s c o) := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
  have hv := nodeAt_valSc (s := s) H.ksFit hcl ho
  unfold SKsA; rw [hv]
  right; right; right
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> omega

/-- **A scheduler-queue footprint is in `SWrA`** (module docstring). -/
theorem SchedSRN.qfoot_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {W : List U64} {c t b : U64} {P : Nat → Prop}
    (hW : ∀ w ∈ W, w ∈ Z.T) (hc : c ∈ Z.Cs) (ht : t ∈ Z.T) (hb : L.QFootN s W c P t b)
    (hP : ∀ o, P o → o ≠ 120 ∧ o ≠ 128 := by
      intro o h; first | omega | (simp only at h; omega) | (unfold RelOffs at h; omega)) :
    SWrA (st := st) Z s b := by
  rcases hb with ⟨w, hw, e | e⟩ | ⟨o, hPo, ho, -, e⟩ | e
  · exact Or.inr ⟨w, hW w hw, Or.inr (Or.inl e)⟩
  · exact Or.inr ⟨w, hW w hw, Or.inr (Or.inr (Or.inl e))⟩
  · rw [e]; exact Or.inl (H.node_sks hc ho (hP o hPo))
  · exact Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr e))⟩

/-- **`enqueue`'s footprint is in `SWrA`.** -/
theorem SchedSRN.enq_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {t b : U64} {P : Nat → Prop} (ht : t ∈ Z.T)
    (hb : L.QFootN s (t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) P t b)
    (hP : ∀ o, P o → o ≠ 120 ∧ o ≠ 128 := by
      intro o h; first | omega | (simp only at h; omega) | (unfold RelOffs at h; omega)) :
    SWrA (st := st) Z s b := by
  refine H.qfoot_swr (fun w hw => ?_) (H.core.aff t ht) ht hb hP
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ht
  · exact H.core.memT (H.core.aff t ht) (H.core.prio t ht) hw

/-- **The write of the action word is in `SWrA`.** -/
theorem SchedSRN.act_wr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (v : U64) :
    WritesIn st s (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) v) (SWrA (st := st) Z s) := by
  refine (writesIn_wr (nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION]))).mono fun b hb => ?_
  rw [hb]
  exact Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))

/-- The `REPROGRAM` word is in `SWrA`. -/
theorem SchedSRN.repr_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) :
    SWrA (st := st) Z s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
  Or.inl (H.node_sks H.sch.cpuCs (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]))

end

end

end Fl4ProofsA64.P3.Sched
