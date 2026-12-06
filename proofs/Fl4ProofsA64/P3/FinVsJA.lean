/-
P3 (aarch64, A64-P3 S3 gen 24, ruling 21:50Z item 2 and Q3): **the `JAtZAX` lift of the VSpace finaliser leaves**
(`P3/FinVsA`'s `fin_ptVA` / `fin_frameVA`) on their **Stage-1 / no-root branch** — FL4's `unmap_page_table` /
`unmap_page` writes `0` into one word of a Stage-1 table, l4v's `unmap_page_table` / `unmap_page` changes that table
and the machine state, and the whole relation `JAtZAX` holds after both. The x86 counterpart is `JAtZ.finVsJ`
(`P3/VsFin`).

* **The pure spec frame (ruling Q3)**: `KmA σ σ'` (the states differ only in `kheap` and `machineState`), `OutKmA m`
  (every outcome of `m` is `KmA`-related to its start; closed under `bind`, the exception bind `ebind`, `liftE`,
  `catch`, `unlessE`, `throwOpt` and the read-only primitives), and the spec operations: `setObject`, `storePte`,
  `doMachineOp`, the two TLB invalidations, `findVspaceForAsid`, `ptLookupFromLevel` and **`unmapPage_kmA`** /
  **`unmapPageTable_kmA`**. `KmA.globA`: such states have the same scheduler / IRQ / domain globals, ASID table, CDT
  and original-cap map. `SpecOkA` and the unmap statements of `P3/VsUnmapA` are untouched.
* **`JAtZAX.of_s1ClearA`**: `JAtZAX` across FL4's zero write into word `i` of a Stage-1 table `p ∈ Z.S1` and a spec
  outcome `σ'` that is `KmA`- and `KeepTbA`-related, with `VsRelA` / `ExtVsRelA` at `σ'` (from `UnmapRelA` /
  `UnmapRelA.extE`), given `TabOffA` for every Stage-1 table (the decode-site hypothesis of gen 21) and the
  footprint's alignment — through `P3/VsTabJA`'s `JAtZAX.of_sameS1A` (gen 24, the core of `JAtZAX.of_tabWriteA`).
* **`FinJA`** (`FinVsA` with `JAtZAX` at the written state and the entry's arch state in place of the two VSpace
  relations), **`UnmapRelA.finJA`**, and the leaves **`fin_ptJA`** (a final mapped page table cap) and
  **`fin_frameJA`** (a mapped plain frame cap), each on the branch `hS1` (the ASID names no root or a Stage-1 root).
  The arch state is left at the entry's: FL4's flush after the write is the caller's arch step.

The Stage-2 / high branches (`ExtUnmapRelE`) are not lifted here: their write lands in a Stage-2 / window word and the
spec rewrites a root or a Stage-2 table, so the lift needs an `ExtFootE`-word twin of `TabOffA` (gen 25).

No named premise. Decode-site hypothesis: `TabOffA` (gen 21). No existing statement changed.
-/
import Fl4ProofsA64.P3.FinVsA
import Fl4ProofsA64.P3.VsTabJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec

noncomputable section

/-! ## The pure spec frame of the Stage-1 unmaps -/

/-- **Only the heap and the machine state differ** (module docstring). -/
def KmA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∃ kh ms, σ' = { σ with kheap := kh, machineState := ms }

theorem KmA.refl (σ : Fl4SpecA64.State Unit) : KmA σ σ := ⟨σ.kheap, σ.machineState, rfl⟩

theorem KmA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : KmA σ1 σ2) (h2 : KmA σ2 σ3) : KmA σ1 σ3 := by
  obtain ⟨k1, m1, rfl⟩ := h1
  obtain ⟨k2, m2, rfl⟩ := h2
  exact ⟨k2, m2, rfl⟩

/-- Such states share the globals `JAtZAX` reads outside the heap. -/
theorem KmA.globA {σ σ' : Fl4SpecA64.State Unit} (h : KmA σ σ') :
    SpecGlobA σ σ' ∧ σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap := by
  obtain ⟨kh, ms, rfl⟩ := h
  exact ⟨(by constructor <;> first | rfl | exact DomKeepA.ofKey rfl), rfl, rfl⟩

/-- **Every outcome is `KmA`-related to its start** (module docstring). -/
def OutKmA {α : Type} (m : NonDet (Fl4SpecA64.State Unit) α) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → KmA σ r.2

section out
variable {α β ε : Type}

theorem OutKmA.bind {m : NonDet (Fl4SpecA64.State Unit) α} {f : α → NonDet (Fl4SpecA64.State Unit) β}
    (hm : OutKmA m) (hf : ∀ a, OutKmA (f a)) : OutKmA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

/-- A computation with a single outcome at its start state. -/
theorem OutKmA.one {m : NonDet (Fl4SpecA64.State Unit) α} (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) :
    OutKmA m := fun σ r hr => by
  obtain ⟨v, e⟩ := h σ
  rw [e] at hr
  obtain rfl : r = (v, σ) := hr
  exact KmA.refl σ

theorem OutKmA.pure (a : α) : OutKmA (Pure.pure a : NonDet (Fl4SpecA64.State Unit) α) := OutKmA.one fun _ => ⟨a, rfl⟩

theorem OutKmA.gets (g : Fl4SpecA64.State Unit → α) : OutKmA (NonDet.gets g) := OutKmA.one fun _ => ⟨_, rfl⟩

theorem OutKmA.get : OutKmA (NonDet.get : NonDet (Fl4SpecA64.State Unit) (Fl4SpecA64.State Unit)) :=
  OutKmA.one fun _ => ⟨_, rfl⟩

theorem OutKmA.assertOpt (o : Option α) : OutKmA (NonDet.assertOpt o : NonDet (Fl4SpecA64.State Unit) α) := by
  cases o with
  | none => exact fun _ _ h => absurd h (Set.notMem_empty _)
  | some a => exact OutKmA.one fun _ => ⟨a, rfl⟩

theorem OutKmA.getsThe (g : Fl4SpecA64.State Unit → Option α) : OutKmA (NonDet.getsThe g) := fun σ r hr =>
  OutKmA.assertOpt (g σ) σ r hr

theorem OutKmA.getsMap {γ : Type} (g : Fl4SpecA64.State Unit → γ → Option α) (p : γ) :
    OutKmA (NonDet.getsMap g p) :=
  OutKmA.bind (OutKmA.gets g) fun x => OutKmA.assertOpt (x p)

theorem OutKmA.assert (P : Prop) : OutKmA (NonDet.assert P : NonDet (Fl4SpecA64.State Unit) Unit) := fun σ r hr => by
  obtain ⟨-, rfl⟩ := hr
  exact KmA.refl σ

theorem OutKmA.selectF (S : Set α × Prop) : OutKmA (NonDet.selectF S : NonDet (Fl4SpecA64.State Unit) α) :=
  fun σ r hr => by rw [hr.2]; exact KmA.refl σ

theorem OutKmA.getPut {g : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit} (hg : ∀ σ, KmA σ (g σ)) :
    OutKmA (NonDet.get >>= fun s => NonDet.put (g s)) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  obtain rfl : x = (σ, σ) := hx
  obtain rfl : r = ((), g σ) := hr
  exact hg σ

theorem OutKmA.modify {g : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit} (hg : ∀ σ, KmA σ (g σ)) :
    OutKmA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact hg σ

/-! The exception monad, through `ExceptT.run`. -/

theorem OutKmA.ebind {m : NonDetE (Fl4SpecA64.State Unit) ε α} {f : α → NonDetE (Fl4SpecA64.State Unit) ε β}
    (hm : OutKmA m.run) (hf : ∀ a, OutKmA (f a).run) : OutKmA (m >>= f).run := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · obtain rfl : r = (.error e, σ1) := hr
    exact hm σ _ hx
  · exact (hm σ _ hx).trans (hf a σ1 r hr)

theorem OutKmA.liftE {m : NonDet (Fl4SpecA64.State Unit) α} (hm : OutKmA m) :
    OutKmA (NonDetE.liftE (ε := ε) m).run := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  obtain rfl : r = (.ok x.1, x.2) := hr
  exact hm σ x hx

theorem OutKmA.ret (a : α) : OutKmA (Pure.pure a : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutKmA.one fun _ => ⟨_, rfl⟩

theorem OutKmA.retOk (a : α) : OutKmA (NonDetE.returnOk a : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutKmA.one fun _ => ⟨_, rfl⟩

theorem OutKmA.throw (e : ε) : OutKmA (NonDetE.throwError e : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutKmA.one fun _ => ⟨_, rfl⟩

theorem OutKmA.unlessE {P : Prop} [Decidable P] {m : NonDetE (Fl4SpecA64.State Unit) ε Unit} (hm : OutKmA m.run) :
    OutKmA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact OutKmA.ret ()
  · exact hm

theorem OutKmA.throwOpt (e : ε) (o : Option α) :
    OutKmA (NonDetE.throwOpt e o : NonDetE (Fl4SpecA64.State Unit) ε α).run := by
  cases o with
  | none => exact OutKmA.one fun _ => ⟨_, rfl⟩
  | some a => exact OutKmA.ret a

theorem OutKmA.catch {m : NonDetE (Fl4SpecA64.State Unit) ε α} {h : ε → NonDet (Fl4SpecA64.State Unit) α}
    (hm : OutKmA m.run) (hh : ∀ e, OutKmA (h e)) : OutKmA (NonDetE.catch m h) := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · exact (hm σ _ hx).trans (hh e σ1 r hr)
  · obtain rfl : r = (a, σ1) := hr
    exact hm σ _ hx

end out

/-! The spec operations. -/

theorem setObject_kmA (p : Fl4SpecA64.ObjRef) (o : Fl4SpecA64.KernelObject) :
    OutKmA (Fl4SpecA64.setObject (Z := Unit) p o) := by
  unfold Fl4SpecA64.setObject Fl4SpecA64.getObject
  exact OutKmA.bind (OutKmA.getsThe _) fun _ => OutKmA.bind (OutKmA.assert _) fun _ =>
    OutKmA.getPut fun σ => ⟨_, σ.machineState, rfl⟩

theorem storePte_kmA (ptT : Fl4SpecA64.PtType) (p : Fl4SpecA64.ObjRef) (pte : Fl4SpecA64.PTE) :
    OutKmA (Fl4SpecA64.storePte (Z := Unit) ptT p pte) := by
  unfold Fl4SpecA64.storePte Fl4SpecA64.setPt
  exact OutKmA.bind (OutKmA.assert _) fun _ => OutKmA.bind (OutKmA.pure _) fun _ =>
    OutKmA.bind (OutKmA.getsMap _ _) fun _ => OutKmA.bind (OutKmA.assert _) fun _ =>
      OutKmA.bind (OutKmA.getsMap _ _) fun _ => setObject_kmA _ _

theorem doMachineOp_kmA {α : Type} (mop : NonDet Fl4SpecA64.MachineState α) :
    OutKmA (Fl4SpecA64.doMachineOp (Z := Unit) mop) := by
  unfold Fl4SpecA64.doMachineOp
  exact OutKmA.bind (OutKmA.gets _) fun _ => OutKmA.bind (OutKmA.selectF _) fun ⟨_, ms'⟩ =>
    OutKmA.bind (OutKmA.modify fun σ => ⟨σ.kheap, ms', rfl⟩) fun _ => OutKmA.pure _

theorem invTlbVa_kmA (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) :
    OutKmA (Fl4SpecA64.invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold Fl4SpecA64.invalidateTlbByAsidVa Fl4SpecA64.loadVmid
  refine OutKmA.bind (OutKmA.bind (OutKmA.gets _) fun _ => OutKmA.pure _) fun o => ?_
  cases o with
  | none => exact OutKmA.pure _
  | some _ => exact doMachineOp_kmA _

theorem invTlb_kmA (asid : Fl4SpecA64.Asid) : OutKmA (Fl4SpecA64.invalidateTlbByAsid (Z := Unit) asid) := by
  unfold Fl4SpecA64.invalidateTlbByAsid Fl4SpecA64.loadVmid
  refine OutKmA.bind (OutKmA.bind (OutKmA.gets _) fun _ => OutKmA.pure _) fun o => ?_
  cases o with
  | none => exact OutKmA.pure _
  | some _ => exact doMachineOp_kmA _

theorem findVs_kmA (asid : Fl4SpecA64.Asid) : OutKmA (Fl4SpecA64.findVspaceForAsid (Z := Unit) asid).run := by
  unfold Fl4SpecA64.findVspaceForAsid
  exact OutKmA.ebind (OutKmA.liftE (OutKmA.gets _)) fun _ => OutKmA.ebind (OutKmA.liftE (OutKmA.gets _)) fun o =>
    OutKmA.throwOpt _ o

theorem ptLookupN_kmA : ∀ (n : Nat) (level : Fl4SpecA64.VmLevel) (pt : Fl4SpecA64.ObjRef)
    (v : Fl4SpecA64.VSpaceRef) (t : Fl4SpecA64.ObjRef),
    OutKmA (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) n level pt v t).run
  | 0, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    exact OutKmA.ebind (OutKmA.unlessE (OutKmA.throw _)) fun _ => OutKmA.throw _
  | n + 1, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    refine OutKmA.ebind (OutKmA.unlessE (OutKmA.throw _)) fun _ => ?_
    refine OutKmA.ebind (OutKmA.retOk _) fun _ => ?_
    refine OutKmA.ebind (OutKmA.liftE (OutKmA.getsThe _)) fun _ => ?_
    refine OutKmA.ebind (OutKmA.unlessE (OutKmA.throw _)) fun _ => ?_
    refine OutKmA.ebind (OutKmA.retOk _) fun ptr => ?_
    by_cases hp : ptr = t
    · rw [if_pos hp]; exact OutKmA.retOk _
    · rw [if_neg hp]; exact ptLookupN_kmA n _ _ _ _

/-- **l4v's `unmap_page` changes only the heap and the machine state** (ruling Q3). -/
theorem unmapPage_kmA (sz : Fl4SpecA64.VMPageSize) (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef)
    (p : Fl4SpecA64.ObjRef) : OutKmA (Fl4SpecA64.unmapPage (Z := Unit) sz asid v p) := by
  unfold Fl4SpecA64.unmapPage
  refine OutKmA.catch ?_ fun _ => OutKmA.pure _
  refine OutKmA.ebind (findVs_kmA _) fun _ => ?_
  refine OutKmA.ebind (OutKmA.liftE (OutKmA.getsThe _)) fun x => ?_
  obtain ⟨lev, slot⟩ := x
  refine OutKmA.ebind (OutKmA.unlessE (OutKmA.throw _)) fun _ => ?_
  refine OutKmA.ebind (OutKmA.liftE (OutKmA.getsMap _ _)) fun _ => ?_
  refine OutKmA.ebind (OutKmA.unlessE (OutKmA.throw _)) fun _ => ?_
  refine OutKmA.ebind (OutKmA.liftE (storePte_kmA _ _ _)) fun _ => ?_
  refine OutKmA.ebind (OutKmA.liftE (doMachineOp_kmA _)) fun _ => ?_
  exact OutKmA.liftE (invTlbVa_kmA _ _)

/-- **l4v's `unmap_page_table` changes only the heap and the machine state** (ruling Q3). -/
theorem unmapPageTable_kmA (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) (pt : Fl4SpecA64.ObjRef) :
    OutKmA (Fl4SpecA64.unmapPageTable (Z := Unit) asid v pt) := by
  unfold Fl4SpecA64.unmapPageTable Fl4SpecA64.ptLookupFromLevel
  refine OutKmA.catch ?_ fun _ => OutKmA.pure _
  refine OutKmA.ebind (findVs_kmA _) fun _ => ?_
  refine OutKmA.ebind (ptLookupN_kmA _ _ _ _ _) fun x => ?_
  obtain ⟨slot, level⟩ := x
  refine OutKmA.ebind (OutKmA.liftE (storePte_kmA _ _ _)) fun _ => ?_
  refine OutKmA.ebind (OutKmA.liftE (doMachineOp_kmA _)) fun _ => ?_
  exact OutKmA.liftE (invTlb_kmA _)

/-! ## `JAtZAX` across a Stage-1 unmap -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **`JAtZAX` across FL4's zero write into a Stage-1 table and l4v's unmap outcome** (module docstring). -/
theorem JAtZAX.of_s1ClearA (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) {p i : U64} (hp : p ∈ Z.S1) (hi : i.val < 512)
    {σ' : Fl4SpecA64.State Unit} (hkm : KmA σ σ') (hkt : KeepTbA Z.S1 σ σ')
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem (L.wr s (peAF p i) 0#u64)) (L.ksb (L.wr s (peAF p i) 0#u64)) σ')
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem (L.wr s (peAF p i) 0#u64)) σ') :
    JAtZAX (L := L) AR Z (L.wr s (peAF p i) 0#u64) a σ' m := by
  obtain ⟨HG, hcdt, horig⟩ := hkm.globA
  have hal : Aligned (peAF p i) := peAF_alignedA (VR.al_mod hp) hi
  have H : SameA (L := L) { Z with S1 := ∅ } s (L.wr s (peAF p i) 0#u64) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun w hw => by
      rw [L.mem_wr _ _ _ _ hal (hfa w (FootA.s1_monoA hw)), if_neg fun (e : peAF p i = w) => (hTO p hp).mem i hi (e ▸ hw)]⟩
  have HS : SpecSameA { Z with S1 := ∅ } m σ σ' :=
    { toSpecGlobA := HG
      kh := fun q hq => hkt q fun p' hp' => (hTO p' hp').obj q hq
      ext := fun q ko e hx => by
        by_cases hq : ∃ p' ∈ Z.S1, q = specPtr p'
        · obtain ⟨p', hp', rfl⟩ := hq
          obtain ⟨t, hk, -⟩ := VR.pt p' hp'
          rw [hk] at e
          cases e
          rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · rwa [hkt q fun p' hp' e' => hq ⟨p', hp', e'⟩] at e
      cdt := hcdt
      orig := horig }
  exact J.of_sameS1A H HS (fun _ hq hl => ⟨hq, hl⟩) VR ER
    (J.vsuShrinkS1A H HS fun q hq j hj => wrZero_shrinkA hal (peAF_alignedA (J.1.vs.al_mod hq) hj))

/-- **The finaliser leaves' post with `JAtZAX`** (module docstring). -/
def FinJA (AR : A → HwRootA → Prop) (Z : XSetsA) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (s : S)
    (a : A) (u : Result (S × A))
    (W : Set ((Fl4SpecA64.Cap × Fl4SpecA64.Cap) × Fl4SpecA64.State Unit) × Prop) : Prop :=
  (u = ok (s, a) ∧ W = ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ)}, False)) ∨
    ∃ (slot : U64) (fa : Result A), u = (do let a1 ← fa; ok (L.wr s slot 0#u64, a1)) ∧ ¬ W.2 ∧ (∃ x, x ∈ W.1) ∧
      ∀ x ∈ W.1, x.1 = (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) ∧
        JAtZAX (L := L) AR Z (L.wr s slot 0#u64) a x.2 m

/-- **The Stage-1 / no-root branch with `JAtZAX`** (module docstring). -/
theorem UnmapRelA.finJA {fl : Result A} {u : Result (S × A)} {mm : Fl4SpecA64.SMonad Unit Unit} (hmm : OutKmA mm)
    (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (h : UnmapRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y σ st s a fl u (mm σ)) :
    FinJA (L := L) AR Z σ m s a u
      ((do mm; return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) :
        Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ) := by
  obtain ⟨hf, hm⟩ := finRetA mm (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) σ
  rcases UnmapRelA.extE J.1.vs J.1.ext h with ⟨hu, hW⟩ |
      ⟨slot, ⟨p, hp, i, hi, rfl⟩, hu, ⟨h1, ⟨x0, hx0⟩, h3⟩, h4⟩
  · exact Or.inl ⟨hu, by rw [nd_bind_oneD hW]; rfl⟩
  · refine Or.inr ⟨_, fl, hu, by rw [hf]; exact h1, ⟨_, (hm _).2 ⟨x0, hx0, rfl⟩⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hm x).1 hx
    exact ⟨rfl, J.of_s1ClearA hfa hTO hp hi (hmm σ y hy) (h3 y hy).2 (h3 y hy).1 (h4 y hy)⟩

/-- The branch hypothesis excludes an FL4 root. -/
theorem s1_notExtA {asid : Fl4SpecA64.Asid} {r : Fl4SpecA64.ObjRef} {k : Fl4SpecA64.ExtRootKind}
    (hS1 : Fl4SpecA64.asidRootKind σ asid = none ∨ Fl4SpecA64.asidRootKind σ asid = some .stage1)
    (hv : Fl4SpecA64.vspaceForAsid asid σ = some r) (hk : Fl4SpecA64.rootKindAt σ r = k) (hk1 : k ≠ .stage1) :
    False := by
  have hak := asidRootKind_ofE hv
  rw [hk] at hak
  rcases hS1 with h | h <;> rw [h] at hak
  · cases hak
  · exact hk1 (Option.some.inj hak).symm

/-- **The final mapped page table cap's finaliser leaf with `JAtZAX`**, Stage-1 / no-root branch (module
docstring; x86 `JAtZ.finVsJ`). -/
theorem fin_ptJA {ar : machine.Arch A} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) {asid : U64} (h16 : asid.val < 65536)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) (va pt : U64) :
    FinJA (L := L) AR Z σ m s a (vspace.unmap_page_table st ar s a asid va pt)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ) := by
  rcases fl4FinaliseCap_pt_splitX (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv) (p := specPtr pt) with
    ⟨k, r, hv, hk, hk1, -⟩ | ⟨-, hF⟩
  · exact (s1_notExtA hS1 hv hk hk1).elim
  · rw [hF]
    exact UnmapRelA.finJA (unmapPageTable_kmA _ _ _) J hfa hTO (unmap_page_tableA J.1.vs hK
      (fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))) J.2.2.1.obj h16 (hs1_ofE hS1) va pt)

/-- **A mapped plain frame cap's finaliser leaf with `JAtZAX`**, Stage-1 / no-root branch (module docstring; x86
`JAtZ.finVsJ`). -/
theorem fin_frameJA {ar : machine.Arch A} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) {asid : U64} (h16 : asid.val < 65536)
    (hS1 : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1)
    (sz : capability.FrameSize) (va pptr : U64) (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    FinJA (L := L) AR Z σ m s a (vspace.unmap_page st ar s a sz asid va pptr)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ) := by
  rcases fl4FinaliseCap_frame_splitX (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv)
      (p := specPtr pptr) (R := Rt) (sz := frameSizeOfA sz) (dev := dev) (final := final) with
    ⟨r, hv, hk, -⟩ | ⟨r, hv, hk, -⟩ | ⟨-, hF⟩
  · exact (s1_notExtA hS1 hv hk (by decide)).elim
  · exact (s1_notExtA hS1 hv hk (by decide)).elim
  · rw [hF]
    exact UnmapRelA.finJA (unmapPage_kmA _ _ _ _) J hfa hTO (unmap_pageA J.1.vs hK
      (fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))) J.2.2.1.obj sz h16 (hs1_ofE hS1) va pptr)

end

end

end Fl4ProofsA64.P3
