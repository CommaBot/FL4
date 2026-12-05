/-
P3 (aarch64, A64-P3 S3 gen 29, ruling 00:45Z items 3–4): **the carried invariants across the unmap tops** —
`CarryA Z mem σ` = gen 28's `PtCapInA Z mem` (`P3/FinKeepA`) ∧ gen 27's `FinInvA Z.th mem σ Z.G` (`P3/FinDefsA`), both
standalone (ruling: not bundled into `JAtZA` / `JEntA` before the S3 + IPC + MCS join). The x86 counterparts are
`P3/FinKeep`'s `FinM.of_same` / `KTyped.of_types` at the VSpace tops and `EptCore.capTbl`'s keepers.

* **The spec side, `TyKeepA σ σ'`**: every CNode of `σ'` was a CNode of the same radix in `σ`, every TCB a TCB (what
  `KTypedA.of_typesA` reads). **`OutTyA m`**: every outcome of `m` is `TyKeepA`-related to its start; closed under the
  monad's binds (both monads, `catch`, `when`, `mapMx`) and true of the read-only primitives (the `OutKmA` library of
  `P3/FinVsJA`, for this relation). The operations: `setObject` of a non-CNode / non-TCB object (`setObject_tyA`),
  `store_pte`, `do_machine_op`, the TLB flushes, `find_vspace_for_asid`, the table walk, l4v's `unmap_page` /
  `unmap_page_table`, `get_cap`, **`set_cap`** (a CNode stays a CNode of its radix, a TCB a TCB), the Ext slot store
  and unmaps (`extUnmapPage` / `extUnmapTable`), and the performs of the unmap invocations: **`perfPgUnmap_tyA`**
  (`perform_page_invocation (PageUnmap …)`), **`perfPtUnmap_tyA`** (`perform_page_table_invocation
  (PageTableUnmap …)`), **`perfExtPgUnmap_tyA`** / **`perfExtPtUnmap_tyA`** (`performExtVSpace` `.pageUnmap` /
  `.tableUnmap`). **`TyKeepA.stUpdA`**: the restart.
* **The FL4 side**: **`setcap_frA`** (after `set_cap` of an encodable cap at an `OS` slot, the slot holds the cap and
  every other `OS` slot its old one).
* **`CarryA.of_setcapA`**: `CarryA` is kept by a step that keeps the `OS` slots (`OSKeep`) and then writes the invoked
  slot (`set_cap`) with a cap that is no mapped page-table cap and `CapFinEqA` to the old one, the spec side
  `TyKeepA`-related (`PtCapInA.of_capsA`, `FinInvA.of_keepA`; the chains' slots are in `OS` by the tree's `MdbLk`).

Gen 30 (ruling 01:13Z item 1): the spec side of the map tops — **`threadSet_tyA`**, **`setThreadState_tyA`**,
**`restart_tyA`**, **`perfPt_tyA`** / **`perfPg_tyA`** (every `perform_page_table_invocation` /
`perform_page_invocation`); **`CarryA.of_slotFrA`** (`CarryA` across a map's slot frame `SlotFrA`, at new ghosts
whose Stage-1 tables at depth ≥ 1 and Stage-2 tables include the old ones); `CapFinEqA.frame2A` / `.pt2A`.

No named premise. No existing statement changed.
-/
import Fl4ProofsA64.P3.FinKeepA
import Fl4ProofsA64.P3.SetCapJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side -/

section spec
open Fl4Spec

/-- **The CNodes and TCBs of `σ'` were CNodes (same radix) and TCBs of `σ`** (module docstring). -/
def TyKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  (∀ o r cs, σ'.kheap o = some (.cnode r cs) → ∃ cs0, σ.kheap o = some (.cnode r cs0)) ∧
    ∀ o t, σ'.kheap o = some (.tcb t) → ∃ t0, σ.kheap o = some (.tcb t0)

theorem TyKeepA.refl (σ : Fl4SpecA64.State Unit) : TyKeepA σ σ :=
  ⟨fun _ _ cs h => ⟨cs, h⟩, fun _ t h => ⟨t, h⟩⟩

theorem TyKeepA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : TyKeepA σ1 σ2) (h2 : TyKeepA σ2 σ3) :
    TyKeepA σ1 σ3 :=
  ⟨fun o r cs h => let ⟨c1, e⟩ := h2.1 o r cs h; h1.1 o r c1 e,
   fun o t h => let ⟨t1, e⟩ := h2.2 o t h; h1.2 o t1 e⟩

theorem TyKeepA.of_kheap {σ σ' : Fl4SpecA64.State Unit} (h : σ'.kheap = σ.kheap) : TyKeepA σ σ' := by
  refine ⟨fun o r cs e => ⟨cs, ?_⟩, fun o t e => ⟨t, ?_⟩⟩ <;> rw [← h] <;> exact e

/-- A heap update at `p` by an object of the old one's kind. -/
theorem TyKeepA.upd {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {o o' : Fl4SpecA64.KernelObject}
    (h : σ.kheap p = some o) (hc : ∀ r cs, o' = .cnode r cs → ∃ cs0, o = .cnode r cs0)
    (ht : ∀ t, o' = .tcb t → ∃ t0, o = .tcb t0) :
    TyKeepA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  refine ⟨fun q r cs hq => ?_, fun q t hq => ?_⟩
  · simp only [Function.update_apply] at hq
    by_cases e : q = p
    · rw [if_pos e] at hq
      obtain ⟨cs0, rfl⟩ := hc r cs (Option.some.inj hq)
      exact ⟨cs0, e ▸ h⟩
    · rw [if_neg e] at hq; exact ⟨cs, hq⟩
  · simp only [Function.update_apply] at hq
    by_cases e : q = p
    · rw [if_pos e] at hq
      obtain ⟨t0, rfl⟩ := ht t (Option.some.inj hq)
      exact ⟨t0, e ▸ h⟩
    · rw [if_neg e] at hq; exact ⟨t, hq⟩

/-- **The restart keeps the kinds** (the TCB stays a TCB). -/
theorem TyKeepA.stUpdA {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (ts : Fl4SpecA64.ThreadState) : TyKeepA σ (stUpdA σ t x ts) :=
  TyKeepA.upd hk (fun _ _ e => by cases e) fun _ _ => ⟨x, rfl⟩

/-- **Every outcome is `TyKeepA`-related to its start** (module docstring). -/
def OutTyA {α : Type} (m : NonDet (Fl4SpecA64.State Unit) α) : Prop :=
  ∀ σ r, r ∈ (m σ).1 → TyKeepA σ r.2

section out
variable {α β ε : Type}

theorem OutTyA.bind {m : NonDet (Fl4SpecA64.State Unit) α} {f : α → NonDet (Fl4SpecA64.State Unit) β}
    (hm : OutTyA m) (hf : ∀ a, OutTyA (f a)) : OutTyA (m >>= f) := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  exact (hm σ x hx).trans (hf x.1 x.2 r hr)

theorem OutTyA.one {m : NonDet (Fl4SpecA64.State Unit) α} (h : ∀ σ, ∃ v, m σ = ({(v, σ)}, False)) :
    OutTyA m := fun σ r hr => by
  obtain ⟨v, e⟩ := h σ
  rw [e] at hr
  obtain rfl : r = (v, σ) := hr
  exact TyKeepA.refl σ

theorem OutTyA.pure (a : α) : OutTyA (Pure.pure a : NonDet (Fl4SpecA64.State Unit) α) := OutTyA.one fun _ => ⟨a, rfl⟩

theorem OutTyA.gets (g : Fl4SpecA64.State Unit → α) : OutTyA (NonDet.gets g) := OutTyA.one fun _ => ⟨_, rfl⟩

theorem OutTyA.assertOpt (o : Option α) : OutTyA (NonDet.assertOpt o : NonDet (Fl4SpecA64.State Unit) α) := by
  cases o with
  | none => exact fun _ _ h => absurd h (Set.notMem_empty _)
  | some a => exact OutTyA.one fun _ => ⟨a, rfl⟩

theorem OutTyA.getsThe (g : Fl4SpecA64.State Unit → Option α) : OutTyA (NonDet.getsThe g) := fun σ r hr =>
  OutTyA.assertOpt (g σ) σ r hr

theorem OutTyA.getsMap {γ : Type} (g : Fl4SpecA64.State Unit → γ → Option α) (p : γ) :
    OutTyA (NonDet.getsMap g p) :=
  OutTyA.bind (OutTyA.gets g) fun x => OutTyA.assertOpt (x p)

theorem OutTyA.assert (P : Prop) : OutTyA (NonDet.assert P : NonDet (Fl4SpecA64.State Unit) Unit) := fun σ r hr => by
  obtain ⟨-, rfl⟩ := hr
  exact TyKeepA.refl σ

theorem OutTyA.selectF (S : Set α × Prop) : OutTyA (NonDet.selectF S : NonDet (Fl4SpecA64.State Unit) α) :=
  fun σ r hr => by rw [hr.2]; exact TyKeepA.refl σ

theorem OutTyA.modify {g : Fl4SpecA64.State Unit → Fl4SpecA64.State Unit} (hg : ∀ σ, TyKeepA σ (g σ)) :
    OutTyA (NonDet.modify g) := fun σ r hr => by
  obtain rfl : r = ((), g σ) := hr
  exact hg σ

theorem OutTyA.when {P : Prop} [Decidable P] {m : NonDet (Fl4SpecA64.State Unit) Unit} (hm : OutTyA m) :
    OutTyA (NonDet.when P m) := by
  unfold NonDet.when
  split
  · exact hm
  · exact OutTyA.one fun _ => ⟨(), rfl⟩

theorem OutTyA.mapMx {f : α → NonDet (Fl4SpecA64.State Unit) β} (hf : ∀ a, OutTyA (f a)) :
    ∀ l : List α, OutTyA (NonDet.mapMx f l)
  | [] => OutTyA.one fun _ => ⟨(), rfl⟩
  | x :: xs => OutTyA.bind (hf x) fun _ => OutTyA.mapMx hf xs

/-! The exception monad, through `ExceptT.run`. -/

theorem OutTyA.ebind {m : NonDetE (Fl4SpecA64.State Unit) ε α} {f : α → NonDetE (Fl4SpecA64.State Unit) ε β}
    (hm : OutTyA m.run) (hf : ∀ a, OutTyA (f a).run) : OutTyA (m >>= f).run := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · obtain rfl : r = (.error e, σ1) := hr
    exact hm σ _ hx
  · exact (hm σ _ hx).trans (hf a σ1 r hr)

theorem OutTyA.liftE {m : NonDet (Fl4SpecA64.State Unit) α} (hm : OutTyA m) :
    OutTyA (NonDetE.liftE (ε := ε) m).run := fun σ r hr => by
  obtain ⟨x, hx, hr⟩ := hr
  obtain rfl : r = (.ok x.1, x.2) := hr
  exact hm σ x hx

theorem OutTyA.retOk (a : α) : OutTyA (NonDetE.returnOk a : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutTyA.one fun _ => ⟨_, rfl⟩

theorem OutTyA.throw (e : ε) : OutTyA (NonDetE.throwError e : NonDetE (Fl4SpecA64.State Unit) ε α).run :=
  OutTyA.one fun _ => ⟨_, rfl⟩

theorem OutTyA.unlessE {P : Prop} [Decidable P] {m : NonDetE (Fl4SpecA64.State Unit) ε Unit} (hm : OutTyA m.run) :
    OutTyA (NonDetE.unlessE P m).run := by
  unfold NonDetE.unlessE
  split
  · exact OutTyA.one fun _ => ⟨_, rfl⟩
  · exact hm

theorem OutTyA.throwOpt (e : ε) (o : Option α) :
    OutTyA (NonDetE.throwOpt e o : NonDetE (Fl4SpecA64.State Unit) ε α).run := by
  cases o with
  | none => exact OutTyA.one fun _ => ⟨_, rfl⟩
  | some a => exact OutTyA.one fun _ => ⟨_, rfl⟩

theorem OutTyA.catch {m : NonDetE (Fl4SpecA64.State Unit) ε α} {h : ε → NonDet (Fl4SpecA64.State Unit) α}
    (hm : OutTyA m.run) (hh : ∀ e, OutTyA (h e)) : OutTyA (NonDetE.catch m h) := fun σ r hr => by
  obtain ⟨⟨e | a, σ1⟩, hx, hr⟩ := hr
  · exact (hm σ _ hx).trans (hh e σ1 r hr)
  · obtain rfl : r = (a, σ1) := hr
    exact hm σ _ hx

end out

/-! The spec operations. -/

theorem setObject_tyA (p : Fl4SpecA64.ObjRef) {o : Fl4SpecA64.KernelObject} (hc : ∀ r cs, o ≠ .cnode r cs)
    (ht : ∀ t, o ≠ .tcb t) : OutTyA (Fl4SpecA64.setObject (Z := Unit) p o) := fun σ r hr => by
  obtain ⟨o0, h0, e⟩ := setObject_mem hr
  rw [e]
  exact TyKeepA.upd h0 (fun r cs e => (hc r cs e).elim) fun t e => (ht t e).elim

theorem storePte_tyA (ptT : Fl4SpecA64.PtType) (p : Fl4SpecA64.ObjRef) (pte : Fl4SpecA64.PTE) :
    OutTyA (Fl4SpecA64.storePte (Z := Unit) ptT p pte) := by
  unfold Fl4SpecA64.storePte Fl4SpecA64.setPt
  exact OutTyA.bind (OutTyA.assert _) fun _ => OutTyA.bind (OutTyA.pure _) fun _ =>
    OutTyA.bind (OutTyA.getsMap _ _) fun _ => OutTyA.bind (OutTyA.assert _) fun _ =>
      OutTyA.bind (OutTyA.getsMap _ _) fun _ => setObject_tyA _ (fun _ _ h => by cases h) fun _ h => by cases h

theorem doMachineOp_tyA {α : Type} (mop : NonDet Fl4SpecA64.MachineState α) :
    OutTyA (Fl4SpecA64.doMachineOp (Z := Unit) mop) := by
  unfold Fl4SpecA64.doMachineOp
  exact OutTyA.bind (OutTyA.gets _) fun _ => OutTyA.bind (OutTyA.selectF _) fun ⟨_, ms'⟩ =>
    OutTyA.bind (OutTyA.modify fun σ => TyKeepA.of_kheap rfl) fun _ => OutTyA.pure _

theorem invTlbVa_tyA (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) :
    OutTyA (Fl4SpecA64.invalidateTlbByAsidVa (Z := Unit) asid v) := by
  unfold Fl4SpecA64.invalidateTlbByAsidVa Fl4SpecA64.loadVmid
  refine OutTyA.bind (OutTyA.bind (OutTyA.gets _) fun _ => OutTyA.pure _) fun o => ?_
  cases o with
  | none => exact OutTyA.pure _
  | some _ => exact doMachineOp_tyA _

theorem invTlb_tyA (asid : Fl4SpecA64.Asid) : OutTyA (Fl4SpecA64.invalidateTlbByAsid (Z := Unit) asid) := by
  unfold Fl4SpecA64.invalidateTlbByAsid Fl4SpecA64.loadVmid
  refine OutTyA.bind (OutTyA.bind (OutTyA.gets _) fun _ => OutTyA.pure _) fun o => ?_
  cases o with
  | none => exact OutTyA.pure _
  | some _ => exact doMachineOp_tyA _

theorem findVs_tyA (asid : Fl4SpecA64.Asid) : OutTyA (Fl4SpecA64.findVspaceForAsid (Z := Unit) asid).run := by
  unfold Fl4SpecA64.findVspaceForAsid
  exact OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun _ => OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun o =>
    OutTyA.throwOpt _ o

theorem ptLookupN_tyA : ∀ (n : Nat) (level : Fl4SpecA64.VmLevel) (pt : Fl4SpecA64.ObjRef)
    (v : Fl4SpecA64.VSpaceRef) (t : Fl4SpecA64.ObjRef),
    OutTyA (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) n level pt v t).run
  | 0, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    exact OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => OutTyA.throw _
  | n + 1, level, pt, v, t => by
    rw [Fl4SpecA64.ptLookupFromLevelN]
    refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
    refine OutTyA.ebind (OutTyA.retOk _) fun _ => ?_
    refine OutTyA.ebind (OutTyA.liftE (OutTyA.getsThe _)) fun _ => ?_
    refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
    refine OutTyA.ebind (OutTyA.retOk _) fun ptr => ?_
    by_cases hp : ptr = t
    · rw [if_pos hp]; exact OutTyA.retOk _
    · rw [if_neg hp]; exact ptLookupN_tyA n _ _ _ _

theorem unmapPage_tyA (sz : Fl4SpecA64.VMPageSize) (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef)
    (p : Fl4SpecA64.ObjRef) : OutTyA (Fl4SpecA64.unmapPage (Z := Unit) sz asid v p) := by
  unfold Fl4SpecA64.unmapPage
  refine OutTyA.catch ?_ fun _ => OutTyA.pure _
  refine OutTyA.ebind (findVs_tyA _) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (OutTyA.getsThe _)) fun x => ?_
  obtain ⟨lev, slot⟩ := x
  refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (OutTyA.getsMap _ _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (storePte_tyA _ _ _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (doMachineOp_tyA _)) fun _ => ?_
  exact OutTyA.liftE (invTlbVa_tyA _ _)

theorem unmapPageTable_tyA (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef) (pt : Fl4SpecA64.ObjRef) :
    OutTyA (Fl4SpecA64.unmapPageTable (Z := Unit) asid v pt) := by
  unfold Fl4SpecA64.unmapPageTable Fl4SpecA64.ptLookupFromLevel
  refine OutTyA.catch ?_ fun _ => OutTyA.pure _
  refine OutTyA.ebind (findVs_tyA _) fun _ => ?_
  refine OutTyA.ebind (ptLookupN_tyA _ _ _ _ _) fun x => ?_
  obtain ⟨slot, level⟩ := x
  refine OutTyA.ebind (OutTyA.liftE (storePte_tyA _ _ _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (doMachineOp_tyA _)) fun _ => ?_
  exact OutTyA.liftE (invTlb_tyA _)

theorem getCap_tyA (sl : Fl4SpecA64.CslotPtr) : OutTyA (Fl4SpecA64.getCap (Z := Unit) sl) := fun σ r hr => by
  rw [(getCap_memA hr).1]; exact TyKeepA.refl σ

/-- **`set_cap` keeps the kinds**: a CNode is replaced by a CNode of its radix, a TCB by a TCB. -/
theorem setCap_tyA (cap : Fl4SpecA64.Cap) (sl : Fl4SpecA64.CslotPtr) :
    OutTyA (Fl4SpecA64.setCap (Z := Unit) cap sl) := fun σ r hr => by
  obtain ⟨p, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr
  subst e1
  have key : ∀ o, (∀ r cs, o = .cnode r cs → ∃ cs0, obj = .cnode r cs0) → (∀ t, o = .tcb t → ∃ t0, obj = .tcb t0) →
      r ∈ ((Pure.pure o >>= fun o' => Fl4SpecA64.setObject (Z := Unit) p o') σ1).1 → TyKeepA σ1 r.2 := by
    intro o hc ht h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2]
    exact TyKeepA.upd e2 hc ht
  have kfail : ∀ f : Fl4SpecA64.KernelObject → NonDet (Fl4SpecA64.State Unit) Unit,
      r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    simp only at hr
    split_ifs at hr
    · exact key _ (fun r cs e => by cases e; exact ⟨cn, rfl⟩) (fun t e => by cases e) hr
    · exact (kfail _ hr).elim
  | tcb t =>
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | exact key _ (fun r cs e => by cases e) (fun _ _ => ⟨t, rfl⟩) hr
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

/-! The Ext operations (`Ext/Stage2`). -/

theorem storeExtSlot_tyA (sl : Fl4SpecA64.ExtSlot) (pte : Fl4SpecA64.PTE) :
    OutTyA (Fl4SpecA64.storeExtSlot (Z := Unit) sl pte) := by
  cases sl with
  | root r i =>
    unfold Fl4SpecA64.storeExtSlot
    exact OutTyA.bind (OutTyA.getsThe _) fun _ => setObject_tyA _ (fun _ _ h => by cases h) fun _ h => by cases h
  | pt p => exact storePte_tyA _ _ _

theorem findExtRoot_tyA (k : Fl4SpecA64.ExtRootKind) (asid : Fl4SpecA64.Asid) :
    OutTyA (Fl4SpecA64.findExtRoot (Z := Unit) k asid).run := by
  unfold Fl4SpecA64.findExtRoot Fl4SpecA64.findAnyRootForAsid
  refine OutTyA.ebind (OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun o => OutTyA.throwOpt _ o) fun _ => ?_
  exact OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun _ =>
    OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => OutTyA.retOk _

theorem extUnmapPage_tyA (k : Fl4SpecA64.ExtRootKind) (sz : Fl4SpecA64.VMPageSize) (asid : Fl4SpecA64.Asid)
    (v : Fl4SpecA64.VSpaceRef) (p : Fl4SpecA64.ObjRef) :
    OutTyA (Fl4SpecA64.extUnmapPage (Z := Unit) k sz asid v p) := by
  unfold Fl4SpecA64.extUnmapPage
  refine OutTyA.catch ?_ fun _ => OutTyA.pure _
  refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
  refine OutTyA.ebind (findExtRoot_tyA _ _) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun _ => ?_
  refine OutTyA.ebind (OutTyA.unlessE (OutTyA.throw _)) fun _ => ?_
  exact OutTyA.liftE (storeExtSlot_tyA _ _)

theorem extUnmapTable_tyA (k : Fl4SpecA64.ExtRootKind) (asid : Fl4SpecA64.Asid) (v : Fl4SpecA64.VSpaceRef)
    (p : Fl4SpecA64.ObjRef) : OutTyA (Fl4SpecA64.extUnmapTable (Z := Unit) k asid v p) := by
  unfold Fl4SpecA64.extUnmapTable
  refine OutTyA.catch ?_ fun _ => OutTyA.pure _
  refine OutTyA.ebind (findExtRoot_tyA _ _) fun _ => ?_
  refine OutTyA.ebind (OutTyA.liftE (OutTyA.gets _)) fun sl => ?_
  cases sl with
  | some sl => exact OutTyA.liftE (storeExtSlot_tyA _ _)
  | none => exact OutTyA.retOk _

/-! The performs of the unmap invocations. -/

/-- **l4v's `perform_page_invocation (PageUnmap …)` keeps the kinds.** -/
theorem perfPgUnmap_tyA (cap : Fl4SpecA64.ArchCap) (cte : Fl4SpecA64.CslotPtr) :
    OutTyA (Fl4SpecA64.performPageInvocation (Z := Unit) (.pageUnmap cap cte)) := by
  unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performPgInvUnmap
  refine OutTyA.bind ?_ fun _ => OutTyA.pure _
  refine OutTyA.bind (OutTyA.assert _) fun _ => ?_
  split
  · exact OutTyA.bind (unmapPage_tyA _ _ _ _) fun _ => OutTyA.bind (getCap_tyA _) fun _ => setCap_tyA _ _
  · exact OutTyA.bind (getCap_tyA _) fun _ => setCap_tyA _ _

/-- **l4v's `perform_page_table_invocation (PageTableUnmap …)` keeps the kinds.** -/
theorem perfPtUnmap_tyA (cap : Fl4SpecA64.ArchCap) (cte : Fl4SpecA64.CslotPtr) :
    OutTyA (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap cap cte)) := by
  unfold Fl4SpecA64.performPageTableInvocation Fl4SpecA64.performPtInvUnmap
  refine OutTyA.bind (OutTyA.assert _) fun _ => ?_
  split
  · refine OutTyA.bind (OutTyA.pure _) fun _ => OutTyA.bind (unmapPageTable_tyA _ _ _) fun _ =>
      OutTyA.bind (OutTyA.pure _) fun _ => OutTyA.bind (OutTyA.mapMx (fun _ => storePte_tyA _ _ _) _) fun _ =>
        OutTyA.bind (doMachineOp_tyA _) fun _ => ?_
    exact OutTyA.bind (OutTyA.bind (getCap_tyA _) fun _ => OutTyA.pure _) fun _ => setCap_tyA _ _
  · exact OutTyA.bind (OutTyA.bind (getCap_tyA _) fun _ => OutTyA.pure _) fun _ => setCap_tyA _ _

/-- **`performExtVSpace (.pageUnmap …)` keeps the kinds.** -/
theorem perfExtPgUnmap_tyA (k : Fl4SpecA64.ExtRootKind) (cap : Fl4SpecA64.ArchCap) (cte : Fl4SpecA64.CslotPtr) :
    OutTyA (Fl4SpecA64.performExtVSpace (Z := Unit) (.pageUnmap k cap cte)) := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  have tl : ∀ c sl, OutTyA (Fl4SpecA64.setCap (Z := Unit) c sl >>= fun _ => (Pure.pure [] : NonDet _ (List Fl4SpecA64.Data))) :=
    fun _ _ => OutTyA.bind (setCap_tyA _ _) fun _ => OutTyA.pure _
  split <;> first
    | exact OutTyA.bind (extUnmapPage_tyA _ _ _ _ _) fun _ => tl _ _
    | exact OutTyA.bind (OutTyA.when (extUnmapPage_tyA _ _ _ _ _)) fun _ => tl _ _
    | exact OutTyA.bind (OutTyA.pure _) fun _ => tl _ _
    | exact tl _ _

/-- **`performExtVSpace (.tableUnmap …)` keeps the kinds.** -/
theorem perfExtPtUnmap_tyA (k : Fl4SpecA64.ExtRootKind) (cap : Fl4SpecA64.ArchCap) (cte : Fl4SpecA64.CslotPtr) :
    OutTyA (Fl4SpecA64.performExtVSpace (Z := Unit) (.tableUnmap k cap cte)) := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  have tl : ∀ c sl, OutTyA (Fl4SpecA64.setCap (Z := Unit) c sl >>= fun _ => (Pure.pure [] : NonDet _ (List Fl4SpecA64.Data))) :=
    fun _ _ => OutTyA.bind (setCap_tyA _ _) fun _ => OutTyA.pure _
  split <;> first
    | exact OutTyA.bind (extUnmapTable_tyA _ _ _ _) fun _ =>
        OutTyA.bind (OutTyA.mapMx (fun _ => storePte_tyA _ _ _) _) fun _ => tl _ _
    | exact OutTyA.bind (OutTyA.bind (extUnmapTable_tyA _ _ _ _) fun _ =>
        OutTyA.mapMx (fun _ => storePte_tyA _ _ _) _) fun _ => tl _ _
    | exact OutTyA.bind (OutTyA.pure _) fun _ => tl _ _
    | exact tl _ _

/-! The restart and the performs of the map invocations (gen 30). -/

/-- **l4v's `thread_set` keeps the kinds** (the TCB stays a TCB). -/
theorem threadSet_tyA (f : Fl4SpecA64.Tcb → Fl4SpecA64.Tcb) (t : Fl4SpecA64.ObjRef) :
    OutTyA (Fl4SpecA64.threadSet (Z := Unit) f t) := fun σ r hr => by
  unfold Fl4SpecA64.threadSet at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have hx' : x ∈ (NonDet.assertOpt (Fl4SpecA64.getTcb (Z := Unit) t σ) σ).1 := hx
  cases hg : Fl4SpecA64.getTcb (Z := Unit) t σ with
  | none => rw [hg] at hx'; exact absurd hx' (Set.notMem_empty _)
  | some y =>
    rw [hg] at hx'
    obtain rfl : x = (y, σ) := hx'
    have hk : σ.kheap t = some (.tcb y) := by
      cases h : σ.kheap t with
      | none => simp [Fl4SpecA64.getTcb, Fl4SpecA64.readObject, h] at hg
      | some o =>
        cases o with
        | tcb z =>
          simp only [Fl4SpecA64.getTcb, Fl4SpecA64.readObject, h, Option.some.injEq] at hg
          rw [hg]
        | _ => simp [Fl4SpecA64.getTcb, Fl4SpecA64.readObject, h] at hg
    obtain ⟨-, -, e⟩ := setObject_mem hr
    rw [e]
    exact TyKeepA.upd hk (fun _ _ e => by cases e) fun _ _ => ⟨y, rfl⟩

/-- **l4v's `set_thread_state` keeps the kinds.** -/
theorem setThreadState_tyA (t : Fl4SpecA64.ObjRef) (ts : Fl4SpecA64.ThreadState) :
    OutTyA (Fl4SpecA64.setThreadState (Z := Unit) t ts) := by
  unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct Fl4SpecA64.setSchedulerAction
  exact OutTyA.bind (threadSet_tyA _ _) fun _ => OutTyA.bind (OutTyA.gets _) fun _ =>
    OutTyA.bind (OutTyA.gets _) fun _ => OutTyA.bind (OutTyA.gets _) fun _ =>
      OutTyA.when (OutTyA.modify fun _ => TyKeepA.of_kheap rfl)

/-- **The restart** (a `set_thread_state` with a single outcome) keeps the kinds. -/
theorem restart_tyA {σ σ1 : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {ts : Fl4SpecA64.ThreadState}
    (h : Fl4SpecA64.setThreadState (Z := Unit) t ts σ = ({((), σ1)}, False)) : TyKeepA σ σ1 :=
  setThreadState_tyA t ts σ ((), σ1) (by rw [h]; exact Set.mem_singleton _)

/-- **l4v's `perform_page_table_invocation` keeps the kinds** (map and unmap). -/
theorem perfPt_tyA (iv : Fl4SpecA64.PageTableInvocation) :
    OutTyA (Fl4SpecA64.performPageTableInvocation (Z := Unit) iv) := by
  cases iv with
  | pageTableMap cap cte pte slot level =>
    unfold Fl4SpecA64.performPageTableInvocation Fl4SpecA64.performPtInvMap
    exact OutTyA.bind (setCap_tyA _ _) fun _ => OutTyA.bind (storePte_tyA _ _ _) fun _ => doMachineOp_tyA _
  | pageTableUnmap cap cte => exact perfPtUnmap_tyA cap cte

/-- **l4v's `perform_page_invocation` keeps the kinds** (map, unmap, get-address, flush). -/
theorem perfPg_tyA (iv : Fl4SpecA64.PageInvocation) :
    OutTyA (Fl4SpecA64.performPageInvocation (Z := Unit) iv) := by
  cases iv with
  | pageMap cap cte e =>
    obtain ⟨pte, slot, level⟩ := e
    unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performPgInvMap
    refine OutTyA.bind ?_ fun _ => OutTyA.pure _
    exact OutTyA.bind (OutTyA.getsMap _ _) fun _ => OutTyA.bind (setCap_tyA _ _) fun _ =>
      OutTyA.bind (storePte_tyA _ _ _) fun _ => OutTyA.bind (doMachineOp_tyA _) fun _ =>
        OutTyA.when (OutTyA.bind (OutTyA.assertOpt _) fun ⟨_, _⟩ => invTlbVa_tyA _ _)
  | pageUnmap cap cte => exact perfPgUnmap_tyA cap cte
  | pageGetAddr p =>
    unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performPgInvGetAddr
    exact OutTyA.pure _
  | pageFlush ty a b c sp asid =>
    unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performFlush
    exact OutTyA.bind (OutTyA.bind (OutTyA.pure _) fun _ => OutTyA.bind (OutTyA.pure _) fun _ =>
      OutTyA.when (doMachineOp_tyA _)) fun _ => OutTyA.pure _

end spec

/-! ## The FL4 side and the keeper -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **After `set_cap`, the slot holds the cap and the other `OS` slots their old ones** (module docstring). -/
theorem setcap_frA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {slot : U64} (hos : slot ∈ OS)
    {c : capability.Cap} (hEnc : CapRt.EncWf c) {s2 s3 : S} (hsc : obj.Slot.set_cap st slot s2 c = ok s3) :
    capAtA (L.mem s3) slot = c ∧ ∀ y ∈ OS, y ≠ slot → capAtA (L.mem s3) y = capAtA (L.mem s2) y := by
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  rw [set_cap_eq hen] at hsc
  have e3 := okinj hsc
  subst e3
  refine ⟨?_, fun y hy hne => ?_⟩
  · have hd' := hd
    unfold capAtA
    rw [L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
    rw [CapRt.decode_eq] at hd'
    exact okinj hd'
  · rw [capAtA_eq, capAtA_eq]
    exact capA_wr2_other hO hos hy hne

/-- **The carried invariants** (module docstring): `PtCapInA` and `FinInvA`. -/
def CarryA (Z : XSetsA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  PtCapInA Z mem ∧ FinInvA Z.th mem σ Z.G

/-- **`CarryA` across a step keeping the `OS` slots, then the invoked slot's write** (module docstring). -/
theorem CarryA.of_setcapA {Z : XSetsA} {s s2 s3 : S} {σ σ' : Fl4SpecA64.State Unit} (C : CarryA Z (L.mem s) σ)
    {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hk : OSKeep st OS s s2) {slot : U64} (hos : slot ∈ OS)
    {c : capability.Cap} (hEnc : CapRt.EncWf c) (hsc : obj.Slot.set_cap st slot s2 c = ok s3)
    (hpt : ∀ p a v, c ≠ .PageTable p true a v) (hfe : CapFinEqA c (capAtA (L.mem s) slot))
    (hty : TyKeepA σ σ') : CarryA Z (L.mem s3) σ' := by
  obtain ⟨hc, ho⟩ := setcap_frA hO hos hEnc hsc
  have ho' : ∀ y ∈ OS, y ≠ slot → capAtA (L.mem s3) y = capAtA (L.mem s) y := fun y hy hne => by
    rw [ho y hy hne, capAtA_eq, capAtA_eq]; exact hk.capA hy
  refine ⟨C.1.of_capsA rfl (fun _ h => h) (fun _ h => h) fun y hy => ?_, C.2.of_keepA hty.1 hty.2 fun y hy => ?_⟩
  · by_cases e : y = slot
    · right; rw [e, hc]; exact hpt
    · left; exact ho' y (hsub y hy) e
  · by_cases e : y = slot
    · rw [e, hc]; exact hfe
    · rw [ho' y ((hT.lk.members y).1 hy).1 e]; exact CapFinEqA.refl _

/-- (gen 30) **`CarryA` across a map's slot frame** (`SlotFrA`, `P3/VsTabJA`): the other `OS` slots keep their caps,
the invoked slot's new cap is `CapFinEqA` to the old one and, if a mapped page-table cap, names a table of the new
ghosts at depth ≥ 1; the ghosts' Stage-1 tables at depth ≥ 1 and Stage-2 tables are kept; the spec side
`TyKeepA`-related. -/
theorem CarryA.of_slotFrA {Z Z' : XSetsA} {s s' : S} {σ σ' : Fl4SpecA64.State Unit} (C : CarryA Z (L.mem s) σ)
    {OS : Set U64} (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hT : TreeA st OS Z.G.chains Z.G.par s)
    {sl : U64} {c : capability.Cap} (F : SlotFrA (L := L) OS sl c s s') (hth : Z'.th = Z.th) (hG : Z'.G = Z.G)
    (hS : ∀ p, p ∈ Z.S1 ∧ 1 ≤ Z.Lv p → p ∈ Z'.S1 ∧ 1 ≤ Z'.Lv p) (hT2 : ∀ p ∈ Z.T2, p ∈ Z'.T2)
    (hpt : ∀ p a v, c = .PageTable p true a v → (p ∈ Z'.S1 ∧ 1 ≤ Z'.Lv p) ∨ p ∈ Z'.T2)
    (hfe : CapFinEqA c (capAtA (L.mem s) sl)) (hty : TyKeepA σ σ') : CarryA Z' (L.mem s') σ' := by
  refine ⟨fun y hy ptr asid va e => ?_, ?_⟩
  · rw [hth] at hy
    by_cases hne : y = sl
    · rw [hne, F.1] at e; exact hpt _ _ _ e
    · rw [(F.2 y (hsub y hy)).1 hne] at e
      rcases C.1 y hy ptr asid va e with h | h
      · exact Or.inl (hS _ h)
      · exact Or.inr (hT2 _ h)
  · rw [hth, hG]
    refine C.2.of_keepA hty.1 hty.2 fun y hy => ?_
    by_cases hne : y = sl
    · rw [hne, F.1]; exact hfe
    · rw [(F.2 y ((hT.lk.members y).1 hy).1).1 hne]; exact CapFinEqA.refl _

/-- (gen 30) A frame cap rewritten with new mapping data. -/
theorem CapFinEqA.frame2A (p rt asid va asid' va' : U64) (sz : capability.FrameSize) (d m m' e : Bool) :
    CapFinEqA (.Frame p sz rt d m e asid va) (.Frame p sz rt d m' e asid' va') :=
  ⟨Set.ext fun r => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩

/-- (gen 30) A page-table cap rewritten with new mapping data. -/
theorem CapFinEqA.pt2A (p asid va asid' va' : U64) (m m' : Bool) :
    CapFinEqA (.PageTable p m asid va) (.PageTable p m' asid' va') :=
  ⟨Set.ext fun r => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩

end

end

end Fl4ProofsA64.P3
