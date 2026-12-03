/-
P3 (aarch64, A64-P3 VS gen 4): **Stage-1 `unmap_page` and `unmap_page_table`** — FL4's `vspace::unmap_page`
(`vspace.rs` 449–468) against l4v's `unmap_page` (`ArchVSpace_A`, ported `unmapPage` in `Fl4SpecA64/AARCH64/VSpace`),
and FL4's `vspace::unmap_page_table` (`vspace.rs` 474–517) against l4v's `unmap_page_table` (`unmapPageTable`), under
`VsRelA`, on the **Stage-1 / unmapped-ASID branch** (Architect ruling 14:37Z): the ASID names no root, or a Stage-1
root (`hS1`: l4v's `vspace_for_asid` is a `PageTable`; FL4's tag `ROOT_S1`). FL4's `ROOT_S2` / `ROOT_HIGH` branches
(Stage-2 `ept::unmap_*`, the `ArmHighVSpace` window walk) are deferred to the shared `P3/ExtVsA` after the merge.
The twins of x86's `unmap_page_rel` (`P3/VsFrameUnmapRel`) and `unmap_page_table_rel` (`P3/VsPtUnmapRel`).

* **l4v's monads at one state**: `NdOkA Q m` (no failure, an outcome, every outcome `Q`-related to the start) closed
  under `pure` / `gets` / `modify` / `selectF` / bind, `liftE`, the exception bind and `catch`; the machine operations
  (`machine_op_lift`, `ignore_failure`: never fail, always an outcome) under `do_machine_op` change only the machine
  state (`MsA`, `doMachineOp_okA`), and so do l4v's TLB invalidations (`invTlbVa_okA`, `invTlb_okA`): the cache clean
  and TLB flush that follow the store are invisible to `VsRelA`. `catch_stepA` / `catch_bind_errA` run a `catch`ed
  `do` block one deterministic step at a time.
* **FL4's words**: `psA` (`page_shift`), `isPageA` (`is_page` at depth `k`: `e & 3 = 3` at the last level, `= 1`
  above; `isPageA_iff`: valid, bit 1 iff the last level), `page_base_shA` (`page_base` is `pageBaseA`),
  `paddr_iffA` (FL4's `paddr(pptr)` against l4v's `ptrFromPAddr`, through `specPtr`), **`pageMatchA`** (l4v's
  check `is_PagePTE pte ∧ pptr_from_pte pte = pptr` is FL4's `is_page e ∧ page_base e = paddr(pptr)` for a related
  descriptor).
* **`UnmapRelA`** (the post of both): FL4 returns its inputs and l4v's run is the identity (`{((), σ)}`, no failure),
  or FL4 writes `0` to one word `slot` of a Stage-1 table of `Tb` and then runs its flush `fl` (`invalidate_page` /
  `invalidate_asid`, left to the machine-state relation), and l4v's run never fails, has an outcome, and every
  outcome is `VsRelA`-related to the written memory (`SpecOkA`).
* **`unmap_pageA`**: `unmap_root` (`find_asid_raw`, `find_asid_rawA`) ↔ `find_vspace_for_asid`; `lookup_pt_slot`
  (`lookup_pt_slotA`) ↔ `pt_lookup_slot`; `lu.shift = page_shift size` ↔ `pt_bits_left level = pageBitsForSize`;
  the descriptor check (`pageMatchA`); the zero write ↔ `store_pte … InvalidPTE` (`write_clearPteA`); the clean and
  `invalidate_tlb_by_asid_va` machine-only.
* **`unmap_page_tableA`**: `find_asid_raw` with tag `ROOT_S1` ↔ `find_vspace_for_asid`; FL4's walk from the root
  (`pt_lookup_from_levelA`) ↔ `pt_lookup_from_level max_pt_level`; the zero write ↔ `store_pte (level_type level)
  … InvalidPTE`; the clean and `invalidate_tlb_by_asid` machine-only.

**S3 gen 18.** `SpecOkA` takes the start state and adds `KeepTbA Tb σ x.2` (l4v's outcome changes no object
outside the Stage-1 tables `Tb`; from `write_storePteA` / `write_clearPteA`'s new conclusion), which
`P3/ExtVsRelA`'s `UnmapRelA.extE` uses to carry `ExtVsRelA` across both unmaps. `findVs_runA` takes
`rootKindAt σ r = .stage1` (the spec's `find_vspace_for_asid` hook hides FL4's roots; at both call sites from
`hS1`). Statements of `unmap_pageA` / `unmap_page_tableA` unchanged.

Lemma hypotheses (not premises): `hK` (the kernel-state base is aligned), `hT` (no table word is an ASID-table
word: the ASID-table / `kb` boundary of gen 4's ruling, A64 P1's `HeapOK` at integration), `hX` (`Stage2CoreA.obj`,
as `find_asid_findA`), `hS1` (the branch restriction). No named premise; no `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsLeafA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## l4v's monads: runs that cannot fail -/

section nd
open Fl4Spec
variable {σ ε α β : Type}

/-- **A run with no failure and an outcome, every outcome `Q`-related to its start** (module docstring). -/
def NdOkA (Q : σ → σ → Prop) (m : NonDet σ α) : Prop :=
  ∀ s, ¬ (m s).2 ∧ (∃ x, x ∈ (m s).1) ∧ ∀ x ∈ (m s).1, Q s x.2

theorem ndBindA (m : NonDet σ α) (f : α → NonDet σ β) (s : σ) :
    NonDet.bind m f s = ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1}, (m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) := rfl

theorem NdOkA.pure {Q : σ → σ → Prop} (hr : ∀ s, Q s s) (a : α) : NdOkA Q (pure a : NonDet σ α) := fun s =>
  ⟨fun h => h, ⟨(a, s), Set.mem_singleton _⟩, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hr s⟩

theorem NdOkA.bind {Q : σ → σ → Prop} (ht : ∀ a b c, Q a b → Q b c → Q a c) {m : NonDet σ α}
    {f : α → NonDet σ β} (hm : NdOkA Q m) (hf : ∀ a, NdOkA Q (f a)) : NdOkA Q (m >>= f) := by
  intro s
  obtain ⟨h1, ⟨x, hx⟩, h3⟩ := hm s
  obtain ⟨-, ⟨y, hy⟩, -⟩ := hf x.1 x.2
  show ¬ (NonDet.bind m f s).2 ∧ (∃ r, r ∈ (NonDet.bind m f s).1) ∧ ∀ r ∈ (NonDet.bind m f s).1, Q s r.2
  rw [ndBindA]
  refine ⟨?_, ⟨y, x, hx, hy⟩, ?_⟩
  · rintro (h | ⟨z, -, h⟩)
    · exact h1 h
    · exact (hf z.1 z.2).1 h
  · rintro r ⟨z, hz, hr⟩
    exact ht _ _ _ (h3 z hz) ((hf z.1 z.2).2.2 r hr)

theorem NdOkA.gets {Q : σ → σ → Prop} (hr : ∀ s, Q s s) (g : σ → α) : NdOkA Q (NonDet.gets g) := fun s =>
  ⟨fun h => h, ⟨(g s, s), Set.mem_singleton _⟩, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hr s⟩

theorem NdOkA.modify {Q : σ → σ → Prop} {g : σ → σ} (hg : ∀ s, Q s (g s)) : NdOkA Q (NonDet.modify g) := fun s =>
  ⟨fun h => h, ⟨((), g s), Set.mem_singleton _⟩, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hg s⟩

theorem NdOkA.selectF {Q : σ → σ → Prop} (hr : ∀ s, Q s s) {S : Set α × Prop} (h1 : ¬ S.2) (h2 : ∃ a, a ∈ S.1) :
    NdOkA Q (NonDet.selectF S : NonDet σ α) := fun s => by
  obtain ⟨a, ha⟩ := h2
  refine ⟨h1, ⟨(a, s), ha, rfl⟩, ?_⟩
  rintro x ⟨-, hx⟩
  rw [hx]; exact hr s

theorem NdOkA.liftE {Q : σ → σ → Prop} (hr : ∀ s, Q s s) (ht : ∀ a b c, Q a b → Q b c → Q a c) {m : NonDet σ α}
    (hm : NdOkA Q m) : NdOkA Q (NonDetE.liftE m : NonDetE σ ε α).run := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  show NdOkA Q (m >>= fun a => Pure.pure (Except.ok a))
  exact NdOkA.bind ht hm fun a => NdOkA.pure hr _

theorem NdOkA.runBind {Q : σ → σ → Prop} (hr : ∀ s, Q s s) (ht : ∀ a b c, Q a b → Q b c → Q a c)
    {x : NonDetE σ ε α} {f : α → NonDetE σ ε β} (hx : NdOkA Q x.run) (hf : ∀ a, NdOkA Q (f a).run) :
    NdOkA Q (x >>= f).run := by
  rw [ExceptT.run_bind]
  refine NdOkA.bind ht hx fun r => ?_
  cases r with
  | error e => exact NdOkA.pure hr _
  | ok a => exact hf a

theorem NdOkA.catch {Q : σ → σ → Prop} (hr : ∀ s, Q s s) (ht : ∀ a b c, Q a b → Q b c → Q a c)
    {m : NonDetE σ ε α} {h : ε → NonDet σ α} (hm : NdOkA Q m.run) (hh : ∀ e, NdOkA Q (h e)) :
    NdOkA Q (NonDetE.catch m h) := by
  unfold NonDetE.catch
  refine NdOkA.bind ht hm fun r => ?_
  cases r with
  | error e => exact hh e
  | ok a => exact NdOkA.pure hr a

/-- A lifted deterministic step. -/
theorem liftE_runA {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False)) :
    (NonDetE.liftE m : NonDetE σ ε α).run s = ({(.ok a, s')}, False) := by
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  show (m >>= _) s = _
  rw [lfA_bind_one h]
  rfl

theorem runA_bind_ok {m : NonDetE σ ε α} {s s' : σ} {a : α} (h : m.run s = ({(.ok a, s')}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = (f a).run s' := by
  rw [ExceptT.run_bind, lfA_bind_one h]

/-- **One deterministic step of a `catch`ed block** (module docstring). -/
theorem catch_stepA {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {h : ε → NonDet σ β} {s s' : σ} {a : α}
    (hm : m.run s = ({(.ok a, s')}, False)) : NonDetE.catch (m >>= f) h s = NonDetE.catch (f a) h s' := by
  unfold NonDetE.catch
  rw [ndBindA, ndBindA, runA_bind_ok hm]

/-- **A `catch`ed block whose first step throws** runs the handler. -/
theorem catch_bind_errA {m : NonDetE σ ε α} {f : α → NonDetE σ ε β} {h : ε → NonDet σ β} {s : σ} {e : ε}
    (hm : m.run s = ({(.error e, s)}, False)) : NonDetE.catch (m >>= f) h s = h e s := by
  unfold NonDetE.catch
  show ((m >>= f).run >>= _) s = _
  rw [lfA_bind_one (lfA_run_bind_err hm f)]

theorem unlessE_posA {P : Prop} [Decidable P] (hP : P) (x : NonDetE σ ε Unit) (s : σ) :
    (NonDetE.unlessE P x).run s = ({(.ok (), s)}, False) := by
  unfold NonDetE.unlessE; rw [if_pos hP]; rfl

theorem unlessE_negA {P : Prop} [Decidable P] (hP : ¬ P) (e : ε) (s : σ) :
    (NonDetE.unlessE P (NonDetE.throwError e : NonDetE σ ε Unit)).run s = ({(.error e, s)}, False) := by
  unfold NonDetE.unlessE; rw [if_neg hP]; rfl

theorem getsThe_runA {f : σ → Option α} {s : σ} {a : α} (h : f s = some a) :
    NonDet.getsThe f s = ({(a, s)}, False) := by
  show NonDet.assertOpt (f s) s = _
  rw [h]; rfl

end nd

/-! ## l4v's machine operations -/

/-- **Outcomes that change only the machine state** (module docstring). -/
def MsA (σ σ' : Fl4SpecA64.State Unit) : Prop := ∃ ms, σ' = { σ with machineState := ms }

theorem msA_refl (σ : Fl4SpecA64.State Unit) : MsA σ σ := ⟨σ.machineState, rfl⟩

theorem msA_trans : ∀ a b c : Fl4SpecA64.State Unit, MsA a b → MsA b c → MsA a c := by
  rintro a b c ⟨m1, rfl⟩ ⟨m2, rfl⟩
  exact ⟨m2, rfl⟩

theorem triv_trans {σ : Type} : ∀ a b c : σ, (fun _ _ : σ => True) a b → (fun _ _ : σ => True) b c →
    (fun _ _ : σ => True) a c := fun _ _ _ _ _ => trivial

theorem ignoreFailure_okA {σ : Type} (f : Fl4Spec.NonDet σ Unit) :
    NdOkA (fun _ _ => True) (Fl4SpecA64.ignoreFailure f) := by
  intro s
  unfold Fl4SpecA64.ignoreFailure
  by_cases h : (f s).1 = ∅
  · rw [if_pos h]
    exact ⟨fun h => h, ⟨((), s), Set.mem_singleton _⟩, fun _ _ => trivial⟩
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h
    exact ⟨fun h => h, ⟨x, hx⟩, fun _ _ => trivial⟩

/-- `machine_op_lift` never fails and always has an outcome. -/
theorem machineOpLift_okA (g : Fl4SpecA64.MachineRestMonad Unit) :
    NdOkA (fun _ _ => True) (Fl4SpecA64.machineOpLift g) := by
  unfold Fl4SpecA64.machineOpLift Fl4SpecA64.machineRestLift
  refine NdOkA.bind triv_trans (NdOkA.gets (fun _ => trivial) _) fun mr =>
    NdOkA.bind triv_trans (NdOkA.selectF (fun _ => trivial) ((ignoreFailure_okA g) mr).1
      ((ignoreFailure_okA g) mr).2.1) fun x => ?_
  rcases x with ⟨r, mr'⟩
  exact NdOkA.bind triv_trans (NdOkA.modify fun _ => trivial) fun _ => NdOkA.pure (fun _ => trivial) r

/-- **`do_machine_op` of a total machine operation changes only the machine state** (module docstring). -/
theorem doMachineOp_okA {α : Type} {mop : Fl4Spec.NonDet Fl4SpecA64.MachineState α}
    (h : NdOkA (fun _ _ => True) mop) : NdOkA MsA (Fl4SpecA64.doMachineOp (Z := Unit) mop) := by
  unfold Fl4SpecA64.doMachineOp
  refine NdOkA.bind msA_trans (NdOkA.gets msA_refl _) fun ms =>
    NdOkA.bind msA_trans (NdOkA.selectF msA_refl (h ms).1 (h ms).2.1) fun x => ?_
  rcases x with ⟨r, ms'⟩
  exact NdOkA.bind msA_trans (NdOkA.modify fun σ => ⟨ms', rfl⟩) fun _ => NdOkA.pure msA_refl r

theorem loadVmid_okA (asid : Fl4SpecA64.Asid) : NdOkA MsA (Fl4SpecA64.loadVmid (Z := Unit) asid) := by
  unfold Fl4SpecA64.loadVmid
  exact NdOkA.bind msA_trans (NdOkA.gets msA_refl _) fun _ => NdOkA.pure msA_refl _

/-- **`invalidate_tlb_by_asid_va` changes only the machine state.** -/
theorem invTlbVa_okA (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) :
    NdOkA MsA (Fl4SpecA64.invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold Fl4SpecA64.invalidateTlbByAsidVa
  refine NdOkA.bind msA_trans (loadVmid_okA asid) fun mv => ?_
  cases mv with
  | none => exact NdOkA.pure msA_refl _
  | some vmid => exact doMachineOp_okA (machineOpLift_okA _)

/-- **`invalidate_tlb_by_asid` changes only the machine state.** -/
theorem invTlb_okA (asid : Fl4SpecA64.Asid) : NdOkA MsA (Fl4SpecA64.invalidateTlbByAsid (Z := Unit) asid) := by
  unfold Fl4SpecA64.invalidateTlbByAsid
  refine NdOkA.bind msA_trans (loadVmid_okA asid) fun mv => ?_
  cases mv with
  | none => exact NdOkA.pure msA_refl _
  | some vmid => exact doMachineOp_okA (machineOpLift_okA _)

/-- The tail of both unmaps (cache clean, TLB flush), `catch`ed, changes only the machine state. -/
theorem tail_okA (m₁ m₂ : Fl4Spec.NonDet (Fl4SpecA64.State Unit) Unit) (h₁ : NdOkA MsA m₁) (h₂ : NdOkA MsA m₂) :
    NdOkA MsA (Fl4Spec.NonDetE.catch ((Fl4Spec.NonDetE.liftE m₁ :
      Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.LookupFailure Unit) >>=
        fun _ => Fl4Spec.NonDetE.liftE m₂) fun _ => return ()) :=
  NdOkA.catch msA_refl msA_trans (NdOkA.runBind msA_refl msA_trans (NdOkA.liftE msA_refl msA_trans h₁)
    fun _ => NdOkA.liftE msA_refl msA_trans h₂) fun _ => NdOkA.pure msA_refl _

/-! ## l4v's `find_vspace_for_asid` and `get_pte` at one state -/

/-- (S3 gen 18: the root is a Stage-1 root, `hx`: the spec's `find_vspace_for_asid` hook hides FL4's roots) -/
theorem findVs_runA {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid} {r : Fl4SpecA64.ObjRef}
    (h : Fl4SpecA64.vspaceForAsid a σ = some r) (hx : Fl4SpecA64.rootKindAt σ r = .stage1) :
    (Fl4SpecA64.findVspaceForAsid (Z := Unit) a).run σ = ({(.ok r, σ)}, False) := by
  unfold Fl4SpecA64.findVspaceForAsid
  rw [runA_bind_ok (liftE_runA (show Fl4Spec.NonDet.gets (Fl4SpecA64.vspaceForAsid (Z := Unit) a) σ =
    ({(Fl4SpecA64.vspaceForAsid a σ, σ)}, False) from rfl)), h]
  refine (runA_bind_ok (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl) _).trans ?_
  unfold Fl4SpecA64.rootKindAt Fl4SpecA64.extObjAt at hx
  simp only [Option.filter_some]
  split
  · rename_i o heq
    rw [heq] at hx
    cases o <;> simp at hx
  · rfl

theorem findVs_noneA {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid}
    (h : Fl4SpecA64.vspaceForAsid a σ = none) :
    (Fl4SpecA64.findVspaceForAsid (Z := Unit) a).run σ = ({(.error .invalidRoot, σ)}, False) := by
  unfold Fl4SpecA64.findVspaceForAsid
  rw [runA_bind_ok (liftE_runA (show Fl4Spec.NonDet.gets (Fl4SpecA64.vspaceForAsid (Z := Unit) a) σ =
    ({(Fl4SpecA64.vspaceForAsid a σ, σ)}, False) from rfl)), h]
  refine (runA_bind_ok (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl) _).trans ?_
  rfl

theorem getPte_runA {σ : Fl4SpecA64.State Unit} {ptT : Fl4SpecA64.PtType} {q : Fl4SpecA64.ObjRef}
    {pte : Fl4SpecA64.PTE} (h : Fl4SpecA64.ptesOf σ ptT q = some pte) :
    Fl4SpecA64.getPte (Z := Unit) ptT q σ = ({(pte, σ)}, False) := by
  show (Fl4Spec.NonDet.gets (fun s : Fl4SpecA64.State Unit => Fl4SpecA64.ptesOf s ptT) >>=
    fun m => Fl4Spec.NonDet.assertOpt (m q)) σ = _
  rw [lfA_bind_one (s' := σ) (a := Fl4SpecA64.ptesOf σ ptT) rfl]
  show Fl4Spec.NonDet.assertOpt (Fl4SpecA64.ptesOf σ ptT q) σ = _
  rw [h]; rfl

/-! ## FL4's words -/

/-- FL4's `page_shift` (`FrameSize::bits`). -/
def psA : capability.FrameSize → U64
  | .Small => 12#u64
  | .Large => 21#u64
  | .Huge => 30#u64

theorem page_shift_eqA (sz : capability.FrameSize) : vspace.page_shift sz = ok (psA sz) := by
  cases sz <;> rfl

theorem psA_valA (sz : capability.FrameSize) : (psA sz).val = 12 ∨ (psA sz).val = 21 ∨ (psA sz).val = 30 := by
  cases sz
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem pbfs_eqA (sz : capability.FrameSize) :
    Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) = (psA sz).val := by
  cases sz <;> simp only [frameSizeOfA, Fl4SpecA64.pageBitsForSize, ptTB9] <;> rfl

/-- **FL4's `is_page` at depth `k`** (module docstring). -/
def isPageA (w : U64) (k : Nat) : Bool :=
  if k = 3 then decide ((w &&& 3#u64) = 3#u64) else decide ((w &&& 3#u64) = 1#u64)

theorem is_page_eqA (e sh : U64) : vspace.is_page e sh =
    ok (if sh = 12#u64 then decide ((e &&& 3#u64) = 3#u64) else decide ((e &&& 3#u64) = 1#u64)) := by
  unfold vspace.is_page
  rw [eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec,
    show vspace.PAGE_BITS = 12#u64 by unfold vspace.PAGE_BITS; rfl]
  simp only [lift, bind_ok]
  have e3 : (1#u64 ||| 2#u64) = 3#u64 := by decide
  rw [e3]
  by_cases h : sh = 12#u64
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem is_page_shA {e sh : U64} {k : Nat} (hsh : sh.val = 39 - 9 * k) (hk : k ≤ 3) :
    vspace.is_page e sh = ok (isPageA e k) := by
  rw [is_page_eqA]
  unfold isPageA
  have h12 : (12#u64 : U64).val = 12 := rfl
  by_cases h3 : k = 3
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [hsh, h12, h3]) : sh = 12#u64), if_pos h3]
  · rw [if_neg (fun e => h3 (by have := congrArg UScalar.val e; rw [hsh, h12] at this; omega)), if_neg h3]

/-- `is_page` is "valid, bit 1 iff the last level". -/
theorem isPageA_iff (w : U64) (k : Nat) :
    isPageA w k = true ↔ dBitA w 0 = true ∧ (dBitA w 1 = true ↔ k = 3) := by
  have h3v := and3_valA w
  have h3 : (3#u64 : U64).val = 3 := rfl
  have h1 : (1#u64 : U64).val = 1 := rfl
  rw [dBitA_eq, dBitA_eq]
  unfold isPageA
  by_cases hk : k = 3
  · rw [if_pos hk]
    simp only [decide_eq_true_eq, hk, iff_true, Nat.pow_zero, Nat.pow_one, Nat.div_one]
    constructor
    · intro h; have := congrArg UScalar.val h; rw [h3v, h3] at this; omega
    · rintro ⟨a, b⟩; apply UScalar.eq_of_val_eq; rw [h3v, h3]; omega
  · rw [if_neg hk]
    simp only [decide_eq_true_eq, hk, iff_false, Nat.pow_zero, Nat.pow_one, Nat.div_one]
    constructor
    · intro h; have := congrArg UScalar.val h; rw [h3v, h1] at this; omega
    · rintro ⟨a, b⟩; apply UScalar.eq_of_val_eq; rw [h3v, h1]; omega

theorem page_base_eqA (e sh : U64) (hs : sh.val < 64) :
    vspace.page_base e sh = ok ⟨(dAddrA e).bv &&& ~~~(BitVec.ofNat 64 (2 ^ sh.val - 1))⟩ := by
  unfold vspace.page_base
  simp only [lift, bind_ok]
  have e63 : (sh &&& 63#u64) = sh :=
    UScalar.eq_of_val_eq (by rw [and_maskA sh 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63, CapRt.shl_u64_eq 1#u64 sh hs, bind_ok]
  have hp : 2 ^ sh.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hp1 : 1 ≤ 2 ^ sh.val := Nat.one_le_two_pow
  have hx : (⟨(1#u64 : U64).bv <<< sh.val⟩ : U64).val = 2 ^ sh.val := by
    show ((1#u64 : U64).bv <<< sh.val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    show 1 * 2 ^ sh.val % 2 ^ 64 = _
    rw [Nat.one_mul, Nat.mod_eq_of_lt hp]
  have hm : core.num.U64.wrapping_sub ⟨(1#u64 : U64).bv <<< sh.val⟩ 1#u64 =
      ⟨BitVec.ofNat 64 (2 ^ sh.val - 1)⟩ := by
    apply UScalar.eq_of_val_eq
    have e1 : (⟨BitVec.ofNat 64 (2 ^ sh.val - 1)⟩ : U64).val = 2 ^ sh.val - 1 := by
      show (BitVec.ofNat 64 (2 ^ sh.val - 1)).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1]
    generalize (⟨(1#u64 : U64).bv <<< sh.val⟩ : U64) = x at hx ⊢
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits, hx]
    omega
  rw [hm]
  unfold vspace.ADDR_MASK dAddrA
  rfl

/-- **`page_base` is `pageBaseA`** at the depth whose shift it is. -/
theorem page_base_shA {e sh : U64} {k : Nat} (hsh : sh.val = shiftA k) :
    vspace.page_base e sh = ok ⟨pageBaseA e k⟩ := by
  rw [page_base_eqA e sh (by rw [hsh]; unfold shiftA; omega)]
  unfold pageBaseA
  rw [hsh]

/-- **FL4's `paddr(pptr)` against l4v's `ptrFromPAddr`** (module docstring). -/
theorem paddr_iffA (a : BitVec 64) (pptr : U64) :
    (⟨a + fl4PptrBaseA⟩ : U64) = pptr ↔ (⟨a⟩ : U64) = core.num.U64.wrapping_sub pptr layout.PPTR_BASE := by
  have hws : (core.num.U64.wrapping_sub pptr layout.PPTR_BASE).val = (pptr.val + 140737488355328) % 2 ^ 64 := by
    rw [pptrBase_litA]
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
  have ha : (⟨a + fl4PptrBaseA⟩ : U64).val = (a.toNat + 18446603336221196288) % 2 ^ 64 := by
    show (a + fl4PptrBaseA).toNat = _
    rw [BitVec.toNat_add]; rfl
  have ha' : (⟨a⟩ : U64).val = a.toNat := rfl
  have hal : a.toNat < 2 ^ 64 := a.isLt
  have hpl : pptr.val < 2 ^ 64 := pptr.bv.isLt
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    rw [ha', hws, ← h, ha]
    omega
  · intro h
    apply UScalar.eq_of_val_eq
    have e := congrArg UScalar.val h
    rw [ha', hws] at e
    rw [ha]
    omega

/-- **l4v's mapping check is FL4's** (module docstring): for a descriptor related at depth `k`, `is_PagePTE pte ∧
pptr_from_pte pte = pptr` iff FL4's `is_page` holds and `page_base` is `paddr(pptr)`. -/
theorem pageMatchA {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (hpre : PteRelA Tb Lv k w pte) (pptr : U64) :
    (pte.isPagePTE = true ∧ Fl4SpecA64.pptrFromPte pte = specPtr pptr) ↔
      (isPageA w k = true ∧ (⟨pageBaseA w k⟩ : U64) = core.num.U64.wrapping_sub pptr layout.PPTR_BASE) := by
  rw [isPageA_iff]
  cases pte with
  | invalidPTE =>
    have h0 : dBitA w 0 = false := hpre
    constructor
    · rintro ⟨h, -⟩; exact absurd h Bool.false_ne_true
    · rintro ⟨⟨h, -⟩, -⟩; rw [h0] at h; exact absurd h Bool.false_ne_true
  | pageTablePTE ppn =>
    obtain ⟨hk3, -, hb1, -⟩ := hpre
    constructor
    · rintro ⟨h, -⟩; exact absurd h Bool.false_ne_true
    · rintro ⟨⟨-, hi⟩, -⟩; have := hi.1 hb1; omega
  | pagePTE pa sm pat prt =>
    obtain ⟨-, -, hb0, hb1, -, ha, -⟩ := hpre
    have hpp : Fl4SpecA64.pptrFromPte (.pagePTE pa sm pat prt) = specPtr ⟨pa + fl4PptrBaseA⟩ := ptrFromPAddr_eq pa
    rw [hpp, specPtr_iff, ha, paddr_iffA]
    exact ⟨fun h => ⟨⟨hb0, hb1⟩, h.2⟩, fun h => ⟨rfl, h.2⟩⟩

/-! ## FL4's root lookup on the Stage-1 branch -/

/-- **The Stage-1 branch** (module docstring): when l4v's `vspace_for_asid` names only Stage-1 roots, a raw lookup's
`Ok w` is a tag-0 root of `Tb` at depth 0, l4v's root shifted. -/
theorem raw_s1A {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {a : Fl4SpecA64.Asid}
    (hS1 : ∀ r, Fl4SpecA64.vspaceForAsid a σ = some r → Fl4SpecA64.rootKindAt σ r = .stage1)
    {w : U64} (hw : RawRelA Tb Lv X Y σ a (core.result.Result.Ok w)) :
    tagA w = 0 ∧ w ∈ Tb ∧ Lv w = 0 ∧ Fl4SpecA64.vspaceForAsid a σ = some (specPtr w) := by
  obtain ⟨hs, hw0, hk⟩ := hw
  have hk1 := hS1 _ hs
  rcases hk with h | ⟨h0, hT, hL⟩ | ⟨-, hx⟩ | ⟨-, hy⟩
  · exact absurd h hw0
  · rw [untagA_of h0] at hT hL hs
    exact ⟨h0, hT, hL, hs⟩
  · obtain ⟨es, hes⟩ := hX _ hx
    rw [rootKind_s2A hes] at hk1
    cases hk1
  · obtain ⟨l1, hl, -⟩ := R.high _ hy
    rw [rootKind_highA hl] at hk1
    cases hk1

section
variable {S : Type} {st : machine.Store S}

theorem unmap_root_s1A {s : S} {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w))
    (ht : tagA w = 0) : vspace.unmap_root st s asid = ok (some (w, false)) := by
  unfold vspace.unmap_root
  rw [h, bind_ok]
  simp only [lift, bind_ok, rtag, rs1]
  rw [(tag_iffA w).2 ht, if_pos rfl]

theorem unmap_root_errA {s : S} {asid : U64} {e : error.LookupFault}
    (h : vspace.find_asid_raw st s asid = ok (.Err e)) : vspace.unmap_root st s asid = ok none := by
  unfold vspace.unmap_root
  rw [h, bind_ok]

end

/-! ## The refinements -/

/-- (S3 gen 18) **Only Stage-1 tables changed**: every object not named by a table of `Tb` is kept (what the
Stage-2 relation `ExtVsRelA` needs across l4v's Stage-1 unmaps, `P3/ExtVsRelA` `UnmapRelA.extE`). -/
def KeepTbA (Tb : Set U64) (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∀ q, (∀ p ∈ Tb, q ≠ specPtr p) → σ'.kheap q = σ.kheap q

/-- **l4v's side of an unmap that wrote** (module docstring): no failure, an outcome, every outcome related. -/
def SpecOkA (Pp Tb : Set U64) (Lv : U64 → Nat) (X Y : Set U64) (mem : U64 → U64) (ksb : U64)
    (σ0 : Fl4SpecA64.State Unit) (W : Set (Unit × Fl4SpecA64.State Unit) × Prop) : Prop :=
  ¬ W.2 ∧ (∃ x, x ∈ W.1) ∧ ∀ x ∈ W.1, VsRelA Pp Tb Lv X Y mem ksb x.2 ∧ KeepTbA Tb σ0 x.2

/-- **The post of both unmaps** (module docstring). -/
def UnmapRelA (Pp Tb : Set U64) (Lv : U64 → Nat) (X Y : Set U64) (σ : Fl4SpecA64.State Unit) {S A : Type}
    (st : machine.Store S) [L : LawfulStore st] (s : S) (a : A) (fl : Result A) (r : Result (S × A))
    (W : Set (Unit × Fl4SpecA64.State Unit) × Prop) : Prop :=
  (r = ok (s, a) ∧ W = ({((), σ)}, False)) ∨
    ∃ slot, (∃ p ∈ Tb, ∃ i : U64, i.val < 512 ∧ slot = peAF p i) ∧
      r = (do let a1 ← fl; ok (L.wr s slot 0#u64, a1)) ∧
      SpecOkA Pp Tb Lv X Y (L.mem (L.wr s slot 0#u64)) (L.ksb (L.wr s slot 0#u64)) σ W ∧
      ∀ x ∈ W.1, x.2.archState.armAsidTable = σ.archState.armAsidTable

theorem specOk_msA {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ0 σ1 : Fl4SpecA64.State Unit} (R1 : VsRelA Pp Tb Lv X Y mem ksb σ1) (hk : KeepTbA Tb σ0 σ1)
    {m : Fl4Spec.NonDet (Fl4SpecA64.State Unit) Unit} (h : NdOkA MsA m) : SpecOkA Pp Tb Lv X Y mem ksb σ0 (m σ1) := by
  obtain ⟨h1, h2, h3⟩ := h σ1
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨ms, e⟩ := h3 x hx
  rcases x with ⟨u, σx⟩
  simp only at e
  subst e
  exact ⟨R1.of_spec rfl fun _ _ => rfl, hk⟩

theorem asidKeep_msA {σ0 σ1 : Fl4SpecA64.State Unit} (ht : σ1.archState.armAsidTable = σ0.archState.armAsidTable)
    {m : Fl4Spec.NonDet (Fl4SpecA64.State Unit) Unit} (h : NdOkA MsA m) :
    ∀ x ∈ (m σ1).1, x.2.archState.armAsidTable = σ0.archState.armAsidTable := by
  obtain ⟨-, -, h3⟩ := h σ1
  intro x hx
  obtain ⟨ms, e⟩ := h3 x hx
  rcases x with ⟨_, σx⟩
  simp only at e
  subst e
  exact ht

/-- A store into the table `p ∈ Tb` keeps every object outside `Tb`. -/
theorem keepTb_ofA {Tb : Set U64} {σ σ1 : Fl4SpecA64.State Unit} {p : U64} (hp : p ∈ Tb)
    (h : ∀ q, q ≠ specPtr p → σ1.kheap q = σ.kheap q) : KeepTbA Tb σ σ1 :=
  fun q hq => h q (hq p hp)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 4000000 in
/-- **`unmap_page` against l4v's `unmap_page`**, Stage-1 branch (module docstring). -/
theorem unmap_pageA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (hK : Aligned (L.ksb s))
    (hT : ∀ p ∈ Tb, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (sz : capability.FrameSize) {asid : U64} (h16 : asid.val < 65536)
    (hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some r →
      Fl4SpecA64.rootKindAt σ r = .stage1)
    (vaddr pptr : U64) :
    UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid vaddr)
      (vspace.unmap_page st ar s a sz asid vaddr pptr)
      (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) vaddr.bv (specPtr pptr) σ) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  unfold vspace.unmap_page Fl4SpecA64.unmapPage
  rcases r with w | e
  · obtain ⟨ht0, hwT, hw0, hvs⟩ := raw_s1A R hX hS1 hrel
    have hreachW := vsReachA_of_vspaceForAsid R hX hwT hvs
    rw [unmap_root_s1A hr ht0, bind_ok]
    show UnmapRelA _ _ _ _ _ _ _ _ _ _ (Std.bind (vspace.lookup_pt_slot st s w vaddr) _) _
    obtain ⟨lu, hlu, p, hp, l, hl3, hsh, hlv, hsl, -, hL, hreachP⟩ :=
      spec_ex_fd (lookup_pt_slotA R hwT hw0 hreachW vaddr)
    rw [hlu, bind_ok, page_shift_eqA, bind_ok]
    rw [catch_stepA (a := specPtr w) (s' := σ) ?_]; rotate_left
    · exact findVs_runA hvs (hS1 _ hvs)
    try dsimp only
    rw [catch_stepA (a := (lvA l, specPtr lu.slot)) (s' := σ) ?_]; rotate_left
    · exact liftE_runA (getsThe_runA hL)
    try dsimp only
    by_cases hs : lu.shift = psA sz
    swap
    · have hc : ¬ Fl4SpecA64.ptBitsLeft (lvA l) = Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) := by
        rw [ptBitsLeft_lvA hl3, pbfs_eqA, ← hsh]
        exact fun h => hs (UScalar.eq_of_val_eq h)
      rw [catch_bind_errA (unlessE_negA hc _ σ)]
      left
      refine ⟨?_, rfl⟩
      rw [if_pos (bne_iff_ne.2 hs)]
    have hc : Fl4SpecA64.ptBitsLeft (lvA l) = Fl4SpecA64.pageBitsForSize (frameSizeOfA sz) := by
      rw [ptBitsLeft_lvA hl3, pbfs_eqA, ← hsh, hs]
    rw [catch_stepA (unlessE_posA hc _ σ)]
    try dsimp only
    rw [if_neg (by rw [hs, bne_self_eq_false]; exact Bool.false_ne_true)]
    have hl2 : l ≤ 2 := by
      have e := congrArg UScalar.val hs
      rw [hsh] at e
      rcases psA_valA sz with h | h | h <;> omega
    obtain ⟨t, hk, hty, hrel⟩ := R.pt p hp
    have hidx := idxA_lt vaddr lu.shift
    have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA l))
      (by rw [hty, levelType_lvA hl3]; congr 1; omega) (R.al_mod hp) hidx
    have hpre := hrel hreachP _ hidx
    rw [← hsl] at hread hpre
    generalize Fl4SpecA64.ptApply t (idxA vaddr lu.shift).bv = pte at hpre hread
    rw [catch_stepA (liftE_runA (getPte_runA hread))]
    try dsimp only
    rw [L.read_eq, bind_ok, is_page_shA (k := Lv p) (by omega) (by omega), bind_ok]
    have hm := pageMatchA hpre pptr
    by_cases hb : isPageA (L.mem s lu.slot) (Lv p) = true
    swap
    · rw [if_neg hb, catch_bind_errA (unlessE_negA (fun h => hb (hm.1 h).1) _ σ)]
      exact Or.inl ⟨rfl, rfl⟩
    rw [if_pos hb, page_base_shA (k := Lv p) (by unfold shiftA; omega), bind_ok,
      show layout.paddr pptr = ok (core.num.U64.wrapping_sub pptr layout.PPTR_BASE) from rfl, bind_ok]
    by_cases hq : (⟨pageBaseA (L.mem s lu.slot) (Lv p)⟩ : U64) = core.num.U64.wrapping_sub pptr layout.PPTR_BASE
    swap
    · rw [if_pos (bne_iff_ne.2 hq), catch_bind_errA (unlessE_negA (fun h => hq (hm.1 h).2) _ σ)]
      exact Or.inl ⟨rfl, rfl⟩
    rw [if_neg (by rw [hq, bne_self_eq_false]; exact Bool.false_ne_true),
      catch_stepA (unlessE_posA (hm.2 ⟨hb, hq⟩) _ σ)]
    try dsimp only
    obtain ⟨hwr, σ1, hst, R1, hk1⟩ := write_clearPteA R hp hidx (hT p hp _ hidx) hK
    rw [← hsl] at hwr hst R1
    have hty' : Fl4SpecA64.levelType (lvA l) = ptTyA (Lv p) := by rw [levelType_lvA hl3]; congr 1; omega
    rw [← hty'] at hst
    rw [catch_stepA (a := ()) (s' := σ1) ?_]; rotate_left
    · exact liftE_runA hst
    rw [hwr, bind_ok]
    try dsimp only
    right
    have hstAsid : σ1.archState.armAsidTable = σ.archState.armAsidTable := by
      obtain ⟨t0, hkt0, hty0, -⟩ := R.pt p hp
      rw [hsl, hty'] at hst
      rw [storePte_runA hkt0 hty0 (R.al_mod hp) hidx .invalidPTE] at hst
      have e := congrArg Prod.fst hst
      simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
      subst e; rfl
    refine ⟨lu.slot, ⟨p, hp, _, hidx, hsl⟩, ?_,
      specOk_msA R1 (keepTb_ofA hp hk1) (tail_okA _ _ (doMachineOp_okA (machineOpLift_okA _)) (invTlbVa_okA _ _)),
      asidKeep_msA hstAsid (tail_okA _ _ (doMachineOp_okA (machineOpLift_okA _)) (invTlbVa_okA _ _))⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [unmap_root_errA hr, bind_ok, catch_bind_errA (findVs_noneA hrel)]
    exact Or.inl ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **`unmap_page_table` against l4v's `unmap_page_table`**, Stage-1 branch (module docstring). -/
theorem unmap_page_tableA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (hK : Aligned (L.ksb s))
    (hT : ∀ p ∈ Tb, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some r →
      Fl4SpecA64.rootKindAt σ r = .stage1)
    (vaddr pt : U64) :
    UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_asid a asid)
      (vspace.unmap_page_table st ar s a asid vaddr pt)
      (Fl4SpecA64.unmapPageTable (Z := Unit) (BitVec.ofNat 16 asid.val) vaddr.bv (specPtr pt) σ) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  unfold vspace.unmap_page_table Fl4SpecA64.unmapPageTable
  rw [hr, bind_ok]
  rcases r with w | e
  · obtain ⟨ht0, hwT, hw0, hvs⟩ := raw_s1A R hX hS1 hrel
    have hreachW := vsReachA_of_vspaceForAsid R hX hwT hvs
    have hu : w &&& 3#u64 = 0#u64 := (tag_iffA w).2 ht0
    have hn : (~~~ (3#u64 : U64)) = 18446744073709551612#u64 := by decide
    have hroot : (w &&& 18446744073709551612#u64) = w := untagA_of ht0
    have h01 : ¬ (0#u64 : U64) = 1#u64 := by decide
    have h02 : ¬ (0#u64 : U64) = 2#u64 := by decide
    simp only [lift, bind_ok, rtag, rs2, rhigh, hu, hn, hroot, h01, h02, ↓reduceIte]
    obtain ⟨fd, hfd, hpost⟩ := spec_ex_fd (pt_lookup_from_levelA R hwT hw0 hreachW vaddr pt)
    show UnmapRelA _ _ _ _ _ _ _ _ _ _
      (Std.bind (vspace.unmap_page_table_loop st s vaddr pt w vspace.TOP_LEVEL_SHIFT 0#u64) _) _
    rw [hfd, bind_ok]
    rw [catch_stepA (a := specPtr w) (s' := σ) ?_]; rotate_left
    · exact findVs_runA hvs (hS1 _ hvs)
    try dsimp only
    cases fd with
    | none =>
      rw [catch_bind_errA hpost]
      exact Or.inl ⟨rfl, rfl⟩
    | some slot =>
      obtain ⟨p, hp, l, -, hl3, hlv, ⟨sh, -, hsl⟩, -, hW, -⟩ := hpost
      rw [catch_stepA hW]
      try dsimp only
      have hidx := idxA_lt vaddr sh
      obtain ⟨hwr, σ1, hst, R1, hk1⟩ := write_clearPteA R hp hidx (hT p hp _ hidx) hK
      rw [← hsl] at hwr hst R1
      have hty' : Fl4SpecA64.levelType (lvA l) = ptTyA (Lv p) := by rw [levelType_lvA hl3]; congr 1; omega
      rw [← hty'] at hst
      rw [catch_stepA (a := ()) (s' := σ1) ?_]; rotate_left
      · exact liftE_runA hst
      rw [hwr, bind_ok]
      try dsimp only
      right
      have hstAsid : σ1.archState.armAsidTable = σ.archState.armAsidTable := by
        obtain ⟨t0, hkt0, hty0, -⟩ := R.pt p hp
        rw [hsl, hty'] at hst
        rw [storePte_runA hkt0 hty0 (R.al_mod hp) hidx .invalidPTE] at hst
        have e := congrArg Prod.fst hst
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
        subst e; rfl
      exact ⟨slot, ⟨p, hp, _, hidx, hsl⟩, rfl,
        specOk_msA R1 (keepTb_ofA hp hk1) (tail_okA _ _ (doMachineOp_okA (machineOpLift_okA _)) (invTlb_okA _)),
        asidKeep_msA hstAsid (tail_okA _ _ (doMachineOp_okA (machineOpLift_okA _)) (invTlb_okA _))⟩
  · exact Or.inl ⟨rfl, by rw [catch_bind_errA (findVs_noneA hrel)]; rfl⟩

end

end

end Fl4ProofsA64.P3
