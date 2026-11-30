/-
P3 (line mmuAD, gen 42b3): **the delete of a slot holding a mapped EPT root cap at `VmEptState`** — FL4's
`cdt::delete(slot, true)` (cdt.rs l. 309-316: `finalise_slot_immediate`'s loop, l. 271-297, then `empty_slot`) of a
slot holding `Ept p 0 true asid va` against the spec's `capDeleteVF` (Ext/VirtKernelF: `recDelVF (CTEDeleteCall slot
True)`, `finaliseCapVF` of a level-0 `eptCap` is the ported `finaliseCap`). This is TCBSetEPTRoot's delete of the
old `SLOT_EPT` cap (tcb.rs l. 416: only a mapped level-0 `Ept` cap is ever installed there, l. 413) and the CNode
delete of such a cap.

* FL4's loop runs one round: the cap is not null, `finalise_cap` (objects.rs l. 266: `if fin { ept::finalise }`,
  remainder and cleanup `Null`), `cap_removable(Null)` (**`finalise_imm_rm`**, **`delete_rm`**).
* The spec's `rec_del` likewise (`rdvf_of_F`, **`rdvf_fin_removable`**, **`rdvf_cte_ok`**, **`capDeleteVF_ok`**: the
  `recDelFVF` analogues of P3/DelSpec's `rd_*` lemmas for `recDelF`; `finaliseCapVF_eptRoot`: a level-0 `eptCap`'s
  `finaliseCapVF` is `finaliseCap`; `ept_finRoot_null` / `ept_finRoot_false`: its outcomes return `(nullCap,
  nullCap)`, and do nothing when not final).
* The finalisation: **final** by P3/EptFinRoot's `VmEptState.finEptRoot`; **not final** a no-op on both sides
  (FL4 `fin = false`, `arch_finalise_cap _ False`) — `VmEptState.finEptRootAny`.
* The emptying: P3/XTopJointWJLEmpty's **`JAtZB.emptyL`** (gen 42b3: `emptyHypJL`'s step generalised in place to
  `JAtZB`) inside P3/DelEmpty's `empty_stepWR'`, the slot ready (`rdLO_noRefB`: an `Ept` cap names no container;
  `EmptyReady` / `TcbReady` from `JAtZB.ept_obj`; `VsPend.of_nokey`: an `Ept` cap has no VSpace key);
  **`VcpuCore.ofEmpty`** (the slot words miss every VCPU, the TCBs' VCPU / state words and the VCPU list head;
  `RngOne` by `mdbStep_rngOne`; the spec step `CnK`: VCPU objects, TCB states kept) and **`EptCore.ofEmpty`** (the
  slot words miss the tables of `X`: a slot lies in its CNode / TCB, a spec object apart from the tables,
  `EptCore.sep`; the emptied cap was an `Ept` cap, now null).
* **`VmEptState.delEptRoot`**: from `VmEptState V X XL` and a slot holding `Ept p 0 true asid va`: FL4's delete
  ends in `Ok ()` with an outcome of `capDeleteVF`, `VmEptState V X XL` at the new ghost, the slot null and every
  other slot's cap kept. Premise: `ArchRefines` [P] only (as `VmEptState.finEptRoot`). No named premise added.

`X` keeps `p` (its table outlives its last cap: an orphan, as the Architect's note on `UnmappedEmpty` allows).

(gen 42b4) `VcpuCore.ofEmpty` generalised in place to **`VcpuCore.ofSet`** (the slot null or an `Ept` cap after; the
original a corollary, statement unchanged); `EptCore.ofEmpty`'s apartness factored out as **`JAtZB.slotWd_ept`**.

(gen 42b10) `EptCore.ofEmpty` takes `hxl` (the emptied slot's cap, if an `Ept` cap, is a level-0 one: outside
`EptNamed`'s witnesses) and proves `EptCore.named`.

(gen 42b19, the Architect's goal 2) **`EptCore.ofEmpty`'s `hxl` generalised** (statement change, this module's own):
the emptied slot's cap, if a mapped non-root `Ept p lv true a v` cap, has its table `p` reached by no path at a nonzero
level (a final delete after `ept::finalise`) or another slot `y ≠ x` holds an `Ept` cap to `p` (a non-final delete);
the old premise (an `Ept` cap is level 0) implies it. `EptNamed` after by `EptNamed.keepW`: a path's witness that was
the emptied slot is replaced by the other slot's cap (`EptNamed.all` at the path: mapped, same ASID bits and address
bits; `EptCore.capL`: same level). **`VmEptState.delEptStep`**: `delEptRoot`'s body for any `Ept p l m asid va` cap,
the finalisation given as hypotheses (FL4 `ok ((Null, Null), s1, a1)`, the spec outcome of `finaliseCapVF`,
`VmEptState` after, slots and `ksb` kept, `hxl` at the finalised state); `delEptRoot` is `finEptRootAny` +
`delEptStep` (statement unchanged). The combined delete of every `Ept` cap is P3/EptFinAll's `VmEptState.delEpt`.

(gen 42b20, the Architect's goal 1) **`EptFinShape`** (moved here from P3/EptFinAll, unchanged) and
**`VmEptState.delEptStep` generalised** (statement change, this module's own): from an `Ept p l m asid va` cap to any
`EptFinShape c` cap (an `Ept` cap, an EPT-mapped frame cap, an unmapped frame cap); `hxl` is asked of `c = .Ept p l
true asid va` (vacuous for a frame cap). The slot's object apartness is `JAtZB.cobj`'s `FrApartH` (an `Ept` cap's
second half, a frame cap's whole), a frame cap names no container and has no VSpace key. P3/EptFinAll's
`VmEptState.delFrame` is the frame-slot delete through it.

(gen 42b33, the Architect's rulings 1-2) `EptCore.ofEmpty` takes **`hxr`** (the emptied slot's cap, if a mapped
level-0 `Ept p` cap: no tagged entry names `p`, or another slot holds an `Ept` cap to `p` — then mapped by
`UnmappedEmpty` and level 0 by `capL`, the root's new witness) and proves `EptNamed.root`; `VmEptState.delEptStep`
passes it (+ `hxr`); **`VmEptState.finEptRootAny`**'s post gains that disjunction (final: `ept_finRoot_out` with
`EptNamed.root`'s ASID half; not final: `ept_nonfinal_twin`); `delEptRoot` unchanged. `VcpuCore.ofSet` / `ofEmpty`
take `hxv` (the written slot held no `Vcpu` cap; `VcpuCore.vcap` by `VCappedM.of_update`). `shape_eq_ept`,
`soB_ept`, `ept_nonfinal_twin` moved here from P3/EptFinAll (unchanged).

(gen 42b43, the Architect's ruling item 1) **`VcpuCore.ofSetW`**: `ofSet`'s proof generalised in place (`V` shrunk to
`V' ⊆ V`, extra written words `U` none of which is a `JW` / `SW` word, a `Vcpu` cap allowed in the written slot when
every VCPU of `V'` keeps a cap elsewhere; the list, `VRel` and `RngOne` after given); `ofSet` its corollary (statement
unchanged), with **`JAtZB.vlSlot`** (the list across slot writes) out of its proof. **`JAtZB.delStep`**: `delEptStep`'s
emptying and spec delete out of its proof, for any cap naming no container, with no VSpace key and apart from `H`'s
non-`other` objects; `delEptStep` (statement unchanged) and the new **`VmEptState.delVcpuStep`** (the delete of a
`Vcpu` cap from its finalisation, `VmEptState V'` after) both use it; **`JAtZB.vcpuApart`** (a VCPU's range).
P3/EptDelVcpu's `VmEptState.delVcpu` is the `Vcpu`-slot delete through `delVcpuStep`.

(gen 42b50, the Architect's ruling item 2) **`VcpuCore.ofSlots`**: `ofSetW`'s proof generalised in place to any slot changes, the caps' facts after (`VcpuCapV` per slot, `NoIoTcb`, `VCappedM`, the bound VCPUs' thread caps) given; `ofSetW` its corollary, statement unchanged (P3/VmDelSlot's zombie write and swap use it).

(gen 42b51, ruling item 0, option (b): `VcpuCore` has no `noIoTcb` field) `VcpuCore.ofSlots` loses its hypothesis
`hio : NoIoTcb` (statement changed); `ofSetW`'s proof loses the matching branch (statement unchanged).

(gen 42b58, the Architect's order item 7a) **`VcpuCore.ofSetWT`**: `ofSetW`'s proof generalised in place, its `hxt` (no
`Thread` cap at the written slot) weakened to a `Thread` cap there having a twin in another slot; `ofSetW` its corollary,
statement unchanged. **`VmEptState.emptyCores`**: `delVcpuStep`'s emptying half out of its proof, from the
post-finalisation state (the cores after `empty_slot`, at any `V' ⊆ V`, any slot cap with `ofSetWT`'s and
`EptCore.ofEmpty`'s side facts); `delVcpuStep` (statement unchanged) uses it, as does P3/VmDelEmpty's loop emptying.
-/
import Fl4Proofs.P3.EptFinRoot
import Fl4Proofs.P3.XTopJointWJLEmpty
import Fl4Proofs.P3.DelSpec
import Fl4Spec.Ext.VirtKernelF
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-! ## The spec's `rec_del` with `finaliseCapVF` -/

section
open Fl4Spec Classical

/-- An outcome of a `recDelVF` call. -/
abbrev RDVF (c : RecDelCall) (σ : State Unit) (x : Except Unit (Bool × Cap) × State Unit) : Prop :=
  x ∈ ((recDelVF (Z := Unit) c).run σ).1

abbrev RDFVF := fun (r : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))) (c : RecDelCall) =>
  recDelFVF (Z := Unit) r c

/-- An outcome of `recDelFVF f` for every pre-fixed point `f` is one of `recDelVF` (`rd_of_F`'s analogue). -/
theorem rdvf_of_F {c : RecDelCall} {σ : State Unit} {x : Except Unit (Bool × Cap) × State Unit}
    (h : ∀ f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)),
      (∀ k t, RDFVF f k t ≤ f k t) → (∀ c' σ' y, RDVF c' σ' y → y ∈ (f c' σ').1) →
      x ∈ ((recDelFVF (Z := Unit) f c).run σ).1) : RDVF c σ x := by
  show x ∈ (NonDet.lfp RDFVF c σ).1
  exact lfp_mem _ fun f hf => h f hf fun c' σ' y hy => (lfp_le_prefixed _ f hf c' σ').1 hy

/-- `FinaliseSlotCall` on a cap whose `finaliseCapVF` remainder is removable (`rd_fin_removable`'s analogue). -/
theorem rdvf_fin_removable {sl : CslotPtr} {e : Bool} {σ σ1 : State Unit} {c rem cl : Cap}
    (hg : getCap (Z := Unit) sl σ = ({(c, σ)}, False)) (hc : c ≠ .nullCap)
    (hfc : ((rem, cl), σ1) ∈ (finaliseCapVF (Z := Unit) c (decide (isFinalCap' c σ)) σ).1)
    (hr : capRemoveable rem sl) :
    RDVF (.finaliseSlotCall sl e) σ (.ok (true, cl), σ1) := by
  refine rdvf_of_F fun f _ _ => ?_
  unfold recDelFVF withoutPreemption
  refine mem_bindE_ok (mem_of_run (run_liftE hg)) ?_
  simp only [hc, ↓reduceIte]
  refine mem_bindE_ok (mem_of_run (run_liftE (m := isFinalCap (Z := Unit) c) rfl)) ?_
  refine mem_bindE_ok (a := (rem, cl)) (s' := σ1) ?_ ?_
  · rw [liftE_run]; exact mem_bind_nd hfc rfl
  · rw [if_pos hr]
    exact mem_of_run (run_returnOk _ σ1)

/-- `CTEDeleteCall` after a successful `FinaliseSlotCall` (`rd_cte_ok`'s analogue). -/
theorem rdvf_cte_ok {sl : CslotPtr} {e : Bool} {σ σ1 σ2 : State Unit} {succ : Bool} {cl : Cap}
    (hf : RDVF (.finaliseSlotCall sl e) σ (.ok (succ, cl), σ1))
    (he : ((), σ2) ∈ ((NonDet.when (e = true ∨ succ = true) (emptySlot (Z := Unit) sl cl)) σ1).1) :
    ∃ v, RDVF (.cTEDeleteCall sl e) σ (.ok v, σ2) := by
  refine ⟨undefined, rdvf_of_F fun f _ hl => ?_⟩
  unfold recDelFVF withoutPreemption
  refine mem_bindE_ok (hl _ _ _ hf) ?_
  show (Except.ok undefined, σ2) ∈ ((NonDetE.liftE _ >>= fun _ => NonDetE.returnOk undefined).run σ1).1
  refine mem_bindE_ok (s' := σ2) (a := ()) ?_ (mem_of_run (run_returnOk _ σ2))
  rw [liftE_run]
  exact mem_bind_nd he rfl

/-- `capDeleteVF` from `CTEDeleteCall slot True` (`capDelete_ok`'s analogue). -/
theorem capDeleteVF_ok {sl : CslotPtr} {σ σ' : State Unit} {v : Bool × Cap}
    (h : RDVF (.cTEDeleteCall sl true) σ (.ok v, σ')) :
    (.ok (), σ') ∈ ((capDeleteVF (Z := Unit) sl).run σ).1 := by
  unfold capDeleteVF
  exact mem_bindE_ok h (mem_of_run (run_returnOk _ σ'))

/-- A level-0 `eptCap`'s `finaliseCapVF` is the ported `finaliseCap`. -/
theorem finaliseCapVF_eptRoot (p asid va : U64) (b : Bool) :
    finaliseCapVF (Z := Unit) (absCap (.Ept p 0#u64 true asid va)) b =
      finaliseCap (absCap (.Ept p 0#u64 true asid va)) b := by
  have h0 : (0#u64 : U64).val = 0 := rfl
  show (if b = true ∧ (0#u64 : U64).val ≠ 0 then _ else _) = _
  rw [if_neg (by rw [h0]; simp)]

/-- **A final mapped EPT root's `finaliseCap` returns `(nullCap, nullCap)`.** -/
theorem ept_finRoot_null {p asid va : U64} {σ : State Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (finaliseCap (Z := Unit) (absCap (.Ept p 0#u64 true asid va)) true σ).1) :
    x.1 = (.nullCap, .nullCap) := by
  obtain ⟨y, -, hx⟩ := hx
  rw [Set.mem_singleton_iff.1 hx]

/-- **A non-final mapped EPT root's `finaliseCap` does nothing.** -/
theorem ept_finRoot_false (p asid va : U64) (σ : State Unit) :
    finaliseCap (Z := Unit) (absCap (.Ept p 0#u64 true asid va)) false σ = ({((.nullCap, .nullCap), σ)}, False) :=
  rfl

end

/-! ## FL4's loop: one round -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **One round of `finalise_slot_immediate` on a cap whose finalisation leaves no remainder.** -/
theorem finalise_imm_rm {s : S} {a : A} {slot : obj.Slot} {c : capability.Cap} {fin : Bool} {s1 : S} {a1 : A}
    {cl : capability.Cap} (hc : capAt (L.mem s) slot = ok c) (hcn : c ≠ .Null)
    (hfin : cdt.is_final_capability st s slot = ok fin)
    (hf : objects.finalise_cap st arI s a c fin false = ok ((.Null, cl), s1, a1)) :
    cdt.finalise_slot_immediate st arI s a slot = ok (.Ok { success := true, cleanup := cl }, s1, a1) := by
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  rw [loop]
  have hf0 : layout.WALK_FUEL > 0#u64 := by simp [layout.WALK_FUEL, U64.rMax]
  obtain ⟨v, hv, -⟩ := spec_exists (U64.sub_spec (x := layout.WALK_FUEL) (y := 1#u64) (by simp [layout.WALK_FUEL, U64.rMax]))
  unfold cdt.finalise_slot_immediate_loop.body
  simp only [hf0, ↓reduceIte, hv, bind_ok, slot_cap_eq, hc]
  rw [cap_is_null_ne hcn]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [is_final_with_cap_eq _ _ _ hc]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hfin, hf, uncurry_apply_pair, cdt.cap_removable]

/-- **`delete(slot, true)` of such a cap**: the round, then `empty_slot` with its cleanup. -/
theorem delete_rm {s : S} {a : A} {slot : obj.Slot} {c : capability.Cap} {fin : Bool} {s1 : S} {a1 : A}
    {cl : capability.Cap} {Q : core.result.Result Unit error.Exc × S × A → Prop} (hc : capAt (L.mem s) slot = ok c)
    (hcn : c ≠ .Null) (hfin : cdt.is_final_capability st s slot = ok fin)
    (hf : objects.finalise_cap st arI s a c fin false = ok ((.Null, cl), s1, a1))
    (he : cdt.empty_slot st arI s1 a1 slot cl ⦃ q => Q (.Ok (), q) ⦄) :
    cdt.delete st arI s a slot true ⦃ r => Q r ⦄ := by
  obtain ⟨⟨s2, a2⟩, he2, hP⟩ := spec_exists he
  unfold cdt.delete
  simp only [↓reduceIte]
  rw [finalise_imm_rm arI hc hcn hfin hf]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
  rw [he2]
  simp only [bind_ok, uncurry_apply_pair]
  rw [WP.spec_ok]
  exact hP

end

/-! ## The spec's `CnK` steps keep the arch objects -/

section
open Fl4Spec

theorem cnK_arch {σ σ' : State Unit} (h : Ipc.CnK σ σ') {p : ObjRef} {ao : ArchKernelObj} :
    σ'.kheap p = some (.archObj ao) ↔ σ.kheap p = some (.archObj ao) := by
  rcases h.2 p with e | ⟨r, cs, cs', e1, e2⟩ | ⟨x, y, e1, e2, -⟩
  · rw [e]
  · rw [e1, e2]; simp
  · rw [e1, e2]; simp

theorem cnK_asid {σ σ' : State Unit} (h : Ipc.CnK σ σ') :
    σ'.archState.x64AsidTable = σ.archState.x64AsidTable := by
  have e := congrArg AbstractState.archState h.1
  exact congrArg ArchState.x64AsidTable e

theorem cnK_size {σ σ' : State Unit} (h : Ipc.CnK σ σ') :
    ∀ o ko', σ'.kheap o = some ko' → ∃ ko, σ.kheap o = some ko ∧ objBits ko' = objBits ko := by
  intro o ko' hk
  rcases h.2 o with e | ⟨r, cs, cs', e1, e2⟩ | ⟨x, y, e1, e2, -⟩
  · exact ⟨ko', by rw [← e]; exact hk, rfl⟩
  · rw [e2] at hk; cases hk; exact ⟨_, e1, rfl⟩
  · rw [e2] at hk; cases hk; exact ⟨_, e1, rfl⟩

theorem cnK_rv {σ σ' : State Unit} (h : Ipc.CnK σ σ') :
    ∀ o x', σ'.kheap o = some (.tcb x') → x'.tcbState = .runningVM →
      ∃ x, σ.kheap o = some (.tcb x) ∧ x.tcbState = .runningVM := by
  intro o x' hk hx
  rcases h.2 o with e | ⟨r, cs, cs', e1, e2⟩ | ⟨x, y, e1, e2, hxy⟩
  · exact ⟨x', by rw [← e]; exact hk, hx⟩
  · rw [e2] at hk; cases hk
  · rw [e2] at hk; cases hk; exact ⟨x, e1, by rw [← hxy.1]; exact hx⟩

theorem cnK_entry {σ σ' : State Unit} (h : Ipc.CnK σ σ') : ∀ e, GuestEntry σ' e → GuestEntry σ e := by
  rintro e ⟨hi, q, f, lo, h1, h2, h3⟩
  exact ⟨hi, q, f, lo, by rw [← cnK_asid h]; exact h1, (cnK_arch h).1 h2, h3⟩

end

/-! ## The VCPU and EPT records across `empty_slot` -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- A slot word misses every VCPU of `V` (`JVLay.vap`: the slot lies in its object). -/
theorem JAtZB.slotWd_vcpu (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ)
    {b : U64} (hb : SlotWd Z.th b) : ∀ u ∈ V, b.val < u.val ∨ u.val + 32768 ≤ b.val := by
  intro u hu
  have hP := B.xtop.rel.1
  obtain ⟨y, hy, h1, h2⟩ := slotWd_range hP hb
  obtain ⟨p, k, hk, g1, g2, -⟩ := slot_in_object hP hy
  rcases (B.jvLay Jv).vap u hu p k hk with h | h <;> omega

/-- A slot word is not the VCPU list head (`TopPlaced.disj`: the head is an `OObj` kernel-global word, a slot word a
`VObj` word). -/
theorem JAtZB.slotWd_head (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64} (hb : SlotWd Z.th b) :
    b ≠ P1.vHeadA st s := by
  intro e
  have hP := B.xtop.fin.1.2
  obtain ⟨y, hy, h1, h2⟩ := slotWd_range B.xtop.rel.1 hb
  have hv : VObj Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) b := vobj_of_slot B.xtop.rel.1 _ _ _ _ _ _ hy h1 h2
  have hh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  have hO : OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b := by
    refine Or.inr (Or.inl ⟨?_, ?_, Or.inl ?_⟩) <;> rw [e, hh] <;> omega
  exact hP.disj b hO hv

/-- A slot word misses the TCB words at offsets `[256, 4096)` (`SlotsApart`). -/
theorem JAtZB.slotWd_tcb (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64} (hb : SlotWd Z.th b)
    {t : U64} (ht : Z.th t = some .tcb) {w : U64} (h1 : t.val + 256 ≤ w.val) (h2 : w.val + 8 ≤ t.val + 4096) :
    b ≠ w := by
  intro e
  obtain ⟨y, hy, g1, g2⟩ := slotWd_range B.xtop.rel.1 hb
  have hb8 : b.val % 8 = 0 := by
    obtain ⟨y', hy', k, hk, rfl⟩ := hb
    exact slot_word_aligned B.xtop.rel.1 hy' hk
  rcases (B.apart y hy).1 t (B.thT t ht) with h | h <;> subst e <;> omega

/-- The VCPU list across slot-word writes (gen 42b43: out of `VcpuCore.ofSet`'s proof; any `V'' ⊆ V`). -/
theorem JAtZB.vlSlot (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ) {V'' : Set U64}
    (hV : V'' ⊆ V) (Vl : VList st V'' Z.th s) {s' : S} (hw : P1.WritesIn st s s' (SlotWd Z.th)) :
    VList st V'' Z.th s' := by
  have Ly := B.jvLay Jv
  exact Vl.writes hw fun b hb => by
    refine ⟨Vl.lw_al (fun u hu => Ly.vfit u (hV hu)) hb, fun hWb => ?_⟩
    rcases hb with rfl | ⟨u, hu, rfl | rfl⟩
    · exact B.slotWd_head hWb rfl
    · have := lay_next_val (Ly.vfit u (hV hu)).2
      rcases B.slotWd_vcpu Jv hWb u (hV hu) with h | h <;> omega
    · have := lay_prev_val (Ly.vfit u (hV hu)).2
      rcases B.slotWd_vcpu Jv hWb u (hV hu) with h | h <;> omega

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across slot-word writes and words `U` no VCPU field reads, `V` shrunk to `V'`, any slots changed**
(gen 42b50: `ofSetW`'s proof generalised in place, for the deletion loop's zombie write and swap; `ofSetW` is its
corollary). The caps after are the caller's through their facts: every slot cap typed (`hcV`), every VCPU of `V'` capped (`hvc`), every bound VCPU's TCB named by a thread cap (`htc`); a
dropped VCPU's `TCB` word is 0; the list, the field relation and `RngOne` after are the caller's. -/
theorem VcpuCore.ofSlots (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {V' : Set U64} (hV' : V' ⊆ V) {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {U : U64 → Prop}
    (hw : P1.WritesIn st s s' (fun b => SlotWd Z.th b ∨ U b))
    (hUj : ∀ b, U b → ¬ JW V Z.th b ∧ ¬ SW Z.th b)
    (hcV : ∀ y, IsSlot Z.th y → VcpuCapV V' (capV (L.mem s') y))
    (hvc : VirtVCapped.VCappedM V' Z.th (L.mem s'))
    (htc : ∀ v ∈ V', L.mem s (vTcbA v) ≠ 0#u64 → ∃ y, IsSlot Z.th y ∧ capV (L.mem s') y = .Thread (L.mem s (vTcbA v)))
    (hdead : ∀ w ∈ V, w ∉ V' → L.mem s (vTcbA w) = 0#u64)
    (hRO : VirtRngOne.RngOne (L.mem s') G') (Vl' : VList st V' Z.th s') (Vr' : VRel V' σ' (L.mem s'))
    (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V' (Z.mv G' Z.vs) H s' σ' := by
  have Ly := B.jvLay C.vm
  have Pw := B.jwPl C.vm
  have h0 : Z.th 0#u64 ≠ some .tcb := (B.detPl C.vm).h0
  have nV : ∀ u ∈ V, ∀ b, SlotWd Z.th b → b.val < u.val ∨ u.val + 32768 ≤ b.val :=
    fun u hu b hb => B.slotWd_vcpu C.vm hb u hu
  have hTc := B.ip.e.tcb
  have kTV : ∀ t, Z.th t = some .tcb → L.mem s' (tVcpuA t) = L.mem s (tVcpuA t) := fun t ht =>
    hw.mem_eq (Pw.jw _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))) fun hb => hb.elim (fun hb => B.slotWd_tcb hb ht
      (by rw [Sched.tVcpuA_val hTc (B.thT t ht)]; omega) (by rw [Sched.tVcpuA_val hTc (B.thT t ht)]; omega) rfl)
      fun hu => (hUj _ hu).1 (Or.inr (Or.inl ⟨t, ht, rfl⟩))
  have kVT : ∀ v ∈ V, L.mem s' (vTcbA v) = L.mem s (vTcbA v) := fun v hv =>
    hw.mem_eq (Pw.jw _ (Or.inr (Or.inr ⟨v, hv, rfl⟩))) fun hb => hb.elim (fun hb => by
      have e := lay_vTcb_val (Ly.vfit v hv).2
      rcases nV v hv _ hb with h | h <;> omega) fun hu => (hUj _ hu).1 (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  have kSt : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s (P1.stA t) := fun t ht =>
    hw.mem_eq (Pw.sw _ ⟨t, ht, rfl⟩) fun hb => hb.elim (fun hb => B.slotWd_tcb hb ht
      (by rw [Sched.stA_tStA, Sched.tStA_val' (hTc t (B.thT t ht))]; omega)
      (by rw [Sched.stA_tStA, Sched.tStA_val' (hTc t (B.thT t ht))]; omega) rfl)
      fun hu => (hUj _ hu).2 ⟨t, ht, rfl⟩
  have hvk : ∀ u ∈ V', σ'.kheap u.bv = σ.kheap u.bv := fun u hu => by
    obtain ⟨vs, hvs⟩ := C.vm.spec u (hV' hu)
    rw [hvs]; exact (cnK_arch hcn).2 hvs
  have E0 := C.extv
  have E' : JExtVcpu (L := L) V' Z.th s' :=
    { cap := hcV
      bnd := fun t ht => by
        rcases E0.bnd t ht with h | ⟨h1, h2⟩
        · left; rw [kTV t ht]; exact h
        · right
          rw [kTV t ht]
          refine ⟨?_, by rw [kVT _ h1]; exact h2⟩
          by_contra hn
          have e : t = 0#u64 := h2.symm.trans (hdead _ h1 hn)
          subst e
          exact h0 ht
      back := fun v hv => by
        rcases E0.back v (hV' hv) with h | ⟨h1, h2⟩
        · left; rw [kVT v (hV' hv)]; exact h
        · right; rw [kVT v (hV' hv)]; exact ⟨h1, by rw [kTV _ h1]; exact h2⟩
      nz := fun v hv => E0.nz v (hV' hv) }
  have R' : RunVmB (L := L) Z.th s' := fun t ht h8' => by
    rw [kTV t ht]; exact C.rvm t ht (by rw [← kSt t ht]; exact h8')
  have Jv' : JVm (L := L) V' H s' σ' :=
    C.vm.step hV' (fun _ _ => rfl) hw.1 (fun u hu => by rw [hvk u hu]; exact C.vm.spec u (hV' hu))
      (fun o ko' ho => Or.inl (cnK_size hcn o ko' ho))
  have Vo' : VOnly V' σ' := fun p vs hp => by
    have hp0 := (cnK_arch hcn).1 hp
    rcases C.vo p vs hp0 with ⟨w, hw', rfl⟩ | h
    · by_cases hwV : w ∈ V'
      · exact Or.inl ⟨w, hwV, rfl⟩
      · right
        obtain ⟨vs0, hk0, hb⟩ := C.vb w hw'
        rw [hp0] at hk0
        cases hk0
        rcases hb with ⟨h1, -⟩ | ⟨t, ht0, -, ht⟩
        · exact h1
        · exact absurd (ht.symm.trans (hdead w hw' hwV)) ht0
    · exact Or.inr h
  have Vb' : VBind V' σ (L.mem s) := fun v hv => C.vb v (hV' hv)
  exact ⟨E', Vo', Vr', hRO, R', Jv', Vl', Vb'.ofV hvk fun v hv => kVT v (hV' hv), hvc,
    fun v hv hn => by rw [kVT v (hV' hv)] at hn ⊢; exact htc v hv hn⟩

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a write of one slot `x` and of words `U` no VCPU field reads, `V` shrunk to `V'`, a `Thread`
cap at `x` with a twin** (gen 42b58: `ofSetW`'s proof generalised in place, `hxt` weakened to a `Thread` cap at `x` having
another slot's twin; `ofSetW` its corollary). Gen 42b43:
`ofSet`'s proof generalised in place, for the delete of a `Vcpu` cap; `ofSet` is its corollary at `V' = V`, `U = ∅`).
The slot words and the words `U` (none a `JW` / `SW` word: `vcpu::finalise`'s list-link words) are written, every other
slot's cap kept, `x` null or an `Ept` cap after; every VCPU of `V'` keeps a `Vcpu` cap in a slot other than `x`, no slot
but `x` names a VCPU dropped from `V`, and a dropped VCPU's `TCB` word is 0 (so its spec object is detached, `VOnly`).
The list, the field relation and `RngOne` after are the caller's (`Vl'`, `Vr'`, `hRO`). -/
theorem VcpuCore.ofSetWT (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {V' : Set U64} (hV' : V' ⊆ V) {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x : U64} {U : U64 → Prop}
    (hw : P1.WritesIn st s s' (fun b => SlotWd Z.th b ∨ U b))
    (hUj : ∀ b, U b → ¬ JW V Z.th b ∧ ¬ SW Z.th b)
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y)
    (hx0 : capV (L.mem s') x = .Null ∨ ∃ p l mm a v, capV (L.mem s') x = .Ept p l mm a v)
    (hxv : ∀ w ∈ V', ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ capV (L.mem s) y = .Vcpu w)
    (hdc : ∀ y, IsSlot Z.th y → y ≠ x → ∀ w ∈ V, w ∉ V' → capV (L.mem s) y ≠ .Vcpu w)
    (hdead : ∀ w ∈ V, w ∉ V' → L.mem s (vTcbA w) = 0#u64)
    (hxt : ∀ t, capV (L.mem s) x = .Thread t → ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ capV (L.mem s) y = .Thread t)
    (hRO : VirtRngOne.RngOne (L.mem s') G') (Vl' : VList st V' Z.th s') (Vr' : VRel V' σ' (L.mem s'))
    (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V' (Z.mv G' Z.vs) H s' σ' := by
  refine C.ofSlots B hV' hw hUj (fun y hy => ?_) (fun w hw' => ?_) (fun v hv hn => ?_)
    hdead hRO Vl' Vr' hcn
  · by_cases e : y = x
    · rw [e]
      rcases hx0 with h | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> trivial
    · rw [hcp y hy e]
      have h1 := C.extv.cap y hy
      generalize hcy : capV (L.mem s) y = c at h1 ⊢
      cases c <;> try trivial
      rename_i w
      by_contra hn
      exact hdc y hy e w h1 hn hcy
  · obtain ⟨y, hy, hne, hc⟩ := hxv w hw'
    exact ⟨y, hy, by rw [hcp y hy hne]; exact hc⟩
  · obtain ⟨y, hy, hc⟩ := C.tcap v (hV' hv) hn
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨y', hy', hne, hc'⟩ := hxt _ hc
      exact ⟨y', hy', by rw [hcp y' hy' hne]; exact hc'⟩
    · exact ⟨y, hy, by rw [hcp y hy hyx]; exact hc⟩

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a write of one slot `x` and of words `U` no VCPU field reads, `V` shrunk to `V'`** (gen 42b43:
`ofSet`'s proof generalised in place, for the delete of a `Vcpu` cap; `ofSet` is its corollary at `V' = V`, `U = ∅`).
The slot words and the words `U` (none a `JW` / `SW` word: `vcpu::finalise`'s list-link words) are written, every other
slot's cap kept, `x` null or an `Ept` cap after; every VCPU of `V'` keeps a `Vcpu` cap in a slot other than `x`, no slot
but `x` names a VCPU dropped from `V`, and a dropped VCPU's `TCB` word is 0 (so its spec object is detached, `VOnly`).
The list, the field relation and `RngOne` after are the caller's (`Vl'`, `Vr'`, `hRO`). -/
theorem VcpuCore.ofSetW (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {V' : Set U64} (hV' : V' ⊆ V) {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x : U64} {U : U64 → Prop}
    (hw : P1.WritesIn st s s' (fun b => SlotWd Z.th b ∨ U b))
    (hUj : ∀ b, U b → ¬ JW V Z.th b ∧ ¬ SW Z.th b)
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y)
    (hx0 : capV (L.mem s') x = .Null ∨ ∃ p l mm a v, capV (L.mem s') x = .Ept p l mm a v)
    (hxv : ∀ w ∈ V', ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ capV (L.mem s) y = .Vcpu w)
    (hdc : ∀ y, IsSlot Z.th y → y ≠ x → ∀ w ∈ V, w ∉ V' → capV (L.mem s) y ≠ .Vcpu w)
    (hdead : ∀ w ∈ V, w ∉ V' → L.mem s (vTcbA w) = 0#u64) (hxt : ∀ t, capV (L.mem s) x ≠ .Thread t)
    (hRO : VirtRngOne.RngOne (L.mem s') G') (Vl' : VList st V' Z.th s') (Vr' : VRel V' σ' (L.mem s'))
    (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V' (Z.mv G' Z.vs) H s' σ' :=
  C.ofSetWT B hV' hw hUj hcp hx0 hxv hdc hdead (fun t h => (hxt t h).elim) hRO Vl' Vr' hcn

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a write of one slot `x`** (gen 42b4: `empty_slot`, or `cdt::insert` of an `Ept` cap): the
slot words written, every other slot's cap kept, `x` null or an `Ept` cap after (gen 42b43: `ofSetW` at `V' = V`). -/
theorem VcpuCore.ofSet (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x : U64}
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y) (hx0 : capV (L.mem s') x = .Null ∨ ∃ p l mm a v, capV (L.mem s') x = .Ept p l mm a v)
    (hxv : ∀ v, capV (L.mem s) x ≠ .Vcpu v) (hxt : ∀ t, capV (L.mem s) x ≠ .Thread t)
    (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V (Z.mv G' Z.vs) H s' σ' := by
  have Ly := B.jvLay C.vm
  have nV : ∀ u ∈ V, ∀ b, SlotWd Z.th b → b.val < u.val ∨ u.val + 32768 ≤ b.val :=
    fun u hu b hb => B.slotWd_vcpu C.vm hb u hu
  refine C.ofSetW B subset_rfl (U := fun _ => False) (hw.mono fun b h => Or.inl h) (fun b h => h.elim) hcp hx0
    (fun w hw' => ?_) (fun y _ _ w hw' hn => (hn hw').elim) (fun w hw' hn => (hn hw').elim) hxt
    (VirtRngOne.mdbStep_rngOne hmS B.ut C.rngOne).2 (B.vlSlot C.vm subset_rfl C.vl hw)
    (C.vr.frame (fun u _ vs hu => (cnK_arch hcn).1 hu) (v3_agreeW (L := L) hw (fun u hu => (Ly.vfit u hu).2) nV)) hcn
  obtain ⟨y, hy, hc⟩ := C.vcap w hw'
  exact ⟨y, hy, fun e => hxv w (by rw [← e]; exact hc), hc⟩

/-- **`VcpuCore` across `empty_slot`** (module docstring). -/
theorem VcpuCore.ofEmpty (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {x : U64}
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y) (hx0 : capV (L.mem s') x = .Null)
    (hxv : ∀ v, capV (L.mem s) x ≠ .Vcpu v) (hxt : ∀ t, capV (L.mem s) x ≠ .Thread t)
    (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V (Z.mv G' Z.vs) H s' σ' :=
  C.ofSet B hw hcp (Or.inl hx0) hxv hxt hmS hcn

set_option maxHeartbeats 4000000 in
/-- A slot word misses every table of `X` (the slot lies in its CNode / TCB, a spec object apart from the tables:
`EptCore.sep`; gen 42b4, from `EptCore.ofEmpty`). -/
theorem JAtZB.slotWd_ept (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ) :
    ∀ b, SlotWd Z.th b → ∀ t ∈ X, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  have hP := B.xtop.rel.1
  have hR := B.xtop.rel.2.1.1
  intro b hb t ht
  obtain ⟨y, hy, h1, h2⟩ := slotWd_range hP hb
  obtain ⟨p, k, hk, g1, g2, g3⟩ := slot_in_object hP hy
  obtain ⟨es, hxe, -⟩ := C.rel.obj t ht
  have hpv : p.bv.toNat = p.val := rfl
  rcases B.thk p k hk with rfl | ⟨r, rfl⟩
  · obtain ⟨tcb, hkp, -⟩ := hR.tcb p hk
    have hne : p.bv ≠ t.bv := fun e => by rw [e, hxe] at hkp; cases hkp
    have := C.sep t ht _ _ hkp hne
    unfold EptApart at this
    have h11 : (2 : Nat) ^ Fl4Spec.objBits (.tcb tcb) = 2048 := by
      simp [Fl4Spec.objBits, Fl4Spec.tcbBits]
    rw [h11, hpv] at this
    have g3' := g3 rfl
    simp only [tcbSlots] at g3'
    omega
  · obtain ⟨cs, hkp, -⟩ := hR.cnode p r hk
    have hne : p.bv ≠ t.bv := fun e => by rw [e, hxe] at hkp; cases hkp
    have := C.sep t ht _ _ hkp hne
    unfold EptApart at this
    have h5 : (2 : Nat) ^ Fl4Spec.objBits (.cnode r cs) = objSize (.cnode r) := by
      simp only [Fl4Spec.objBits, objSize, Fl4Spec.cteLevelBits]
      ring_nf
    rw [h5, hpv] at this
    omega

set_option maxHeartbeats 4000000 in
/-- **`EptCore` across `empty_slot`** (module docstring; gen 42b19: `hxl` generalised). The emptied slot's cap, if a
mapped non-root `Ept p lv true a v` cap, names a table that is reached by no path at a nonzero level (a final delete
after `ept::finalise`: P3/EptUnmapCore's `EptCore.unmapUnreach`) or that another slot's `Ept` cap names (a non-final
delete: `ept_nonfinal_twin`); `EptNamed.all` and `EptCore.capL` make that cap the path's witness. A level-0, unmapped
or non-`Ept` cap needs nothing. -/
theorem EptCore.ofEmpty (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {x : U64}
    (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hcp : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s') y = capV (L.mem s) y) (hx0 : capV (L.mem s') x = .Null)
    (hcn : Ipc.CnK σ σ')
    (hxl : ∀ p lv a v, capV (L.mem s) x = .Ept p lv true a v → lv.val ≠ 0 →
      (∀ hi lo gpa l, gpa.toNat < 2 ^ 47 → l ≠ 0 → ¬ GPath σ hi lo gpa l p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s) y = .Ept p lv' mm a' v')
    (hxr : ∀ p lv a v, capV (L.mem s) x = .Ept p lv true a v → lv.val = 0 →
      (∀ hi lo e, PoolAt σ hi lo e → e &&& 1 = 1 → Fl4Spec.asidEntryRoot e ≠ p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s) y = .Ept p lv' mm a' v') :
    EptCore (L := L) X XL Z.th s' σ' := by
  have hW := B.slotWd_ept C
  have hpool : ∀ hi lo e, PoolAt σ' hi lo e → e &&& 1 = 1 → PoolAt σ hi lo e :=
    fun _ _ _ ⟨q, f, h1, h2, h3⟩ _ => ⟨q, f, by rw [← cnK_asid hcn]; exact h1, (cnK_arch hcn).1 h2, h3⟩
  refine C.frame hw hW (fun y hy p l a v mm hc => ?_) ⟨fun y hy => ?_, ⟨fun y hy p l a v hc => ?_,
    fun y hy p sz r d a v hc => ?_⟩, fun y hy p l a v hc => ?_⟩
    (fun t ht => ?_)
    (fun r l es hk => ⟨l, es, (cnK_arch hcn).1 hk⟩) (cnK_entry hcn) (cnK_size hcn) (EptSlotStep.ofOne hcp (Or.inl hx0))
    (C.named.keepW (GPath.mono' (fun hi lo e h1 h2 => Or.inl (hpool hi lo e h1 h2))
        (fun r l es hk => Or.inl ((cnK_arch hcn).1 hk)))
      (C.named.inj.mono (cnK_asid hcn) hpool) (fun hi lo gpa l u hg hp hl => ?_)
      (fun y p lv mm a v hy hc => Or.inl ?_) ?_)
  · by_cases e : y = x
    · rw [e, hx0] at hc; cases hc
    · exact ⟨hy, by rw [← hcp y hy e]; exact hc⟩
  · by_cases e : y = x
    · rw [e, hx0]; trivial
    · rw [hcp y hy e]; exact C.exte.cap y hy
  · by_cases e : y = x
    · rw [e, hx0] at hc; cases hc
    · rw [hcp y hy e] at hc; exact C.exte.vtop.1 y hy p l a v hc
  · by_cases e : y = x
    · rw [e, hx0] at hc; cases hc
    · rw [hcp y hy e] at hc; exact C.exte.vtop.2 y hy p sz r d a v hc
  · by_cases e : y = x
    · rw [e, hx0] at hc; cases hc
    · rw [hcp y hy e] at hc; exact C.exte.anz y hy p l a v hc
  · obtain ⟨es, hxe, -⟩ := C.rel.obj t ht
    rw [hxe]; exact (cnK_arch hcn).2 hxe
  · obtain ⟨y, p, lv, a', v, hy, hpu, hlv, h1, h2, h3, hc⟩ := C.named.ex hi lo gpa l u hg hp hl
    by_cases e : y = x
    · subst e
      rcases hxl p lv a' v hc (by rw [hlv]; exact hl) with hun | ⟨y', hy', hne, lv', mm, a2, v2, hc'⟩
      · exact (hun hi lo gpa l hg hl (by rw [hpu]; exact hp)).elim
      · obtain ⟨rfl, g1, g2, g3⟩ := C.named.all hi lo gpa l u hg hp hl y' p lv' mm a2 v2 hy' hpu hc'
        have e1 := C.capL y' hy' p lv' a2 v2 true hc'
        have e2 := C.capL y hy p lv a' v true hc
        exact ⟨y', p, lv', a2, v2, hy', hpu, by rw [e1, ← e2, hlv], g1, g2, g3, by rw [hcp y' hy' hne]; exact hc'⟩
    · exact ⟨y, p, lv, a', v, hy, hpu, hlv, h1, h2, h3, by rw [hcp y hy e]; exact hc⟩
  · by_cases e : y = x
    · rw [e, hx0] at hc; cases hc
    · exact ⟨y, hy, by rw [← hcp y hy e]; exact hc⟩
  · -- the root clause (gen 42b33): a root's witness at `x` is replaced by another slot's cap to it (`hxr`), mapped
    -- (`UnmappedEmpty`: an unmapped cap is its table's only one) and at level 0 (`capL`)
    refine C.named.rootK hpool (fun _ _ e _ hp0 h1 y p lv a' v hy hpe hl hc => ?_)
      (fun _ _ _ _ _ _ y p lv mm a' v hy _ hc => ?_)
    · by_cases e' : y = x
      · subst e'
        rcases hxr p lv a' v hc hl with hn | ⟨y', hy', hne, lv', mm, a2, v2, hc'⟩
        · exact absurd hpe.symm (hn _ _ e hp0 h1)
        · have e1 := C.capL y' hy' p lv' a2 v2 mm hc'
          have e2 := C.capL y hy p lv a' v true hc
          cases mm
          · exact ((C.ue y' hy' p lv' a2 v2 hc').2.2.1 y hy (fun h => hne h.symm) lv true a' v hc).elim
          · exact ⟨y', lv', a2, v2, hy', by rw [e1, ← e2]; exact hl, by rw [hcp y' hy' hne]; exact hc'⟩
      · exact ⟨y, lv, a', v, hy, hl, by rw [hcp y hy e']; exact hc⟩
    · by_cases e' : y = x
      · rw [e', hx0] at hc; cases hc
      · exact ⟨y, hy, by rw [← hcp y hy e']; exact hc⟩

end

/-- A cap of an `Ept` cap's shape is an `Ept` cap to the same table (gen 42b33: moved here from P3/EptFinAll,
unchanged). -/
theorem shape_eq_ept {u : capability.Cap} {p l a v : U64} {m : Bool} (h : shape u = shape (.Ept p l m a v)) :
    ∃ (lv' : U64) (m' : Bool) (a' v' : U64), u = .Ept p lv' m' a' v' := by
  cases u <;> simp only [shape, reduceCtorEq] at h
  rename_i q l' m' a' v'
  obtain ⟨rfl, -⟩ := capability.Cap.Ept.inj h
  exact ⟨_, _, _, _, rfl⟩

/-- `same_object_as` of an `Ept` cap, either side: an `Ept` cap to the same table (objects.rs l. 124, 137-152; gen
42b33: moved here from P3/EptFinAll, unchanged). -/
theorem soB_ept {u : capability.Cap} {p l a v : U64} {m : Bool}
    (h : soB u (.Ept p l m a v) = true ∨ soB (.Ept p l m a v) u = true) :
    ∃ (lv' : U64) (m' : Bool) (a' v' : U64), u = .Ept p lv' m' a' v' := by
  rcases h with h | h
  · have hs : isUt u = false ∧ srB u (.Ept p l m a v) = true := by
      cases u <;> simp_all [soB, isUt]
    exact shape_eq_ept (srB_ept_right hs.1 hs.2).symm
  · have hs : srB (.Ept p l m a v) u = true := by cases u <;> simpa [soB] using h
    exact shape_eq_ept (srB_ept_left hs)

/-- **A non-final `Ept` cap has another slot naming its table** (FL4's `is_final_capability`, cdt.rs l. 163-175: an
MDB neighbour holds a `same_object_as` cap, here an `Ept` cap to the same table, `soB_ept`; the neighbour is another
slot, `mdb_prev_slot` / `mdb_next_slot`). The non-final half of `EptCore.ofEmpty`'s `hxl` / `hxr` (gen 42b33: moved
here from P3/EptFinAll, unchanged). -/
theorem ept_nonfinal_twin {th : TypedHeap} {m : U64 → U64} {G : MdbGhost} (hP : Placed th) (hM : MdbLinks th m G)
    {x p l a v : U64} {mm : Bool} (hxs : IsSlot th x) (hc : capAt m x = ok (.Ept p l mm a v))
    (hf : finF m x = false) :
    ∃ y, IsSlot th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm' : Bool) (a' v' : U64), capV m y = .Ept p lv' mm' a' v' := by
  have hcv := capV_of_capAt hc
  have hxm : x ∈ G.chains.flatten := (hM.members x).2 ⟨hxs, _, hc, by intro h; cases h⟩
  unfold finF at hf
  by_cases hp : prevOf m x ≠ 0#u64 ∧ soB (capV m (prevOf m x)) (capV m x) = true
  · obtain ⟨g1, g2⟩ := VirtVCappedDel.mdb_prev_slot hP hM hxm hxs hp.1
    rw [hcv] at hp
    exact ⟨_, g1, g2, soB_ept (Or.inl hp.2)⟩
  · rw [if_neg hp] at hf
    by_cases hn : nextOf m x = 0#u64
    · rw [if_pos hn] at hf; cases hf
    · rw [if_neg hn, hcv] at hf
      obtain ⟨g1, g2⟩ := VirtVCappedDel.mdb_next_slot hM hxm hn
      exact ⟨_, g1, g2, soB_ept (Or.inr (by simpa using hf))⟩

/-! ## The finalisation, final or not -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **A mapped EPT root cap's finalisation at `VmEptState`, final or not**: FL4's `finalise_cap … fin false`
returns `(Null, Null)` at a state `s1` related to an outcome `σ1` of the spec's `finaliseCapVF` at FL4's finality
(`finalHyp_full`), `VmEptState` there, the slots kept. -/
theorem VmEptState.finEptRootAny [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {p asid va : U64} (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Ept p 0#u64 true asid va)) :
    ∃ fin s1 a1 σ1, cdt.is_final_capability st s (cslotAddr sl) = ok fin ∧
      objects.finalise_cap st arI s a (.Ept p 0#u64 true asid va) fin false = ok ((.Null, .Null), s1, a1) ∧
      ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Ept p 0#u64 true asid va))
        (decide (Fl4Spec.isFinalCap' (absCap (.Ept p 0#u64 true asid va)) σ)) σ).1 ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a1 σ1 ∧
      SlotsSame Z.th (L.mem s) (L.mem s1) ∧ L.ksb s1 = L.ksb s ∧
      ((∀ hi lo e, PoolAt σ1 hi lo e → e &&& 1 = 1 → Fl4Spec.asidEntryRoot e ≠ p.bv) ∨
        ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64),
          capV (L.mem s1) y = .Ept p lv' mm a' v') := by
  have B := J.1.1
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨fin, hfin, hNF, -⟩ := finalHyp_full Z.th B.xtop.rel.1 s σ Z.G sl _ hDS hAs hc (fun h => by cases h)
  have hfe : fin = decide (Fl4Spec.isFinalCap' (absCap (.Ept p 0#u64 true asid va)) σ) :=
    hNF (Or.inl ⟨trivial, rfl⟩)
  rw [finaliseCapVF_eptRoot]
  cases fin with
  | true =>
    rw [← hfe]
    obtain ⟨⟨⟨rem, cl⟩, s1, a1⟩, hr, h1, h2, h3, σ1, hm, J1, hSS, hks⟩ := spec_exists (J.finEptRoot hA hDS hAs hc)
    simp only at h1 h2 h3 hm J1 hSS hks
    have hn := ept_finRoot_null hm
    simp only [Prod.mk.injEq] at hn
    have hcl : cl = .Null := (absCap_eq_null h3).1 hn.2
    have hrm : rem = .Null := h1
    subst hcl hrm
    rw [show ((.nullCap, .nullCap) : Fl4Spec.Cap × Fl4Spec.Cap) = (absCap .Null, absCap .Null) from rfl]
    refine ⟨true, s1, a1, σ1, hfin, hr, hm, J1, hSS, hks, Or.inl fun hi lo e he h1 hre => ?_⟩
    -- gen 42b33: the entry naming `p` is at the cap's ASID (`EptNamed.root`), which `deleteAsid` cleared
    obtain ⟨hPs, hC⟩ := ept_finRoot_out hm
    have hall := (J.2.named.root hi lo e (hPs.poolAt hi lo e he h1) h1).2 _ p 0#u64 true asid va hAs.isSlot
      hre.symm (capV_of_capAt hc)
    obtain ⟨q, f, g1, g2, g3⟩ := he
    exact hC q f (by rw [hall.1]; exact g1) g2 e (by rw [hall.2]; exact g3) hre
  | false =>
    rw [← hfe]
    refine ⟨false, s, a, σ, hfin, ?_, ?_, J, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, Or.inr
      (ept_nonfinal_twin B.xtop.rel.1 B.xtop.rel.2.1.2.2.1 hAs.isSlot hc
        (eq_of_ok_eq ((is_final_eq (L := L) s (cslotAddr sl)).symm.trans hfin)))⟩
    · simp [objects.finalise_cap, objects.finalise_cap_object]
    · rw [ept_finRoot_false]; exact Set.mem_singleton _

end

/-- **The EPT-related caps of `finalise_cap`**: an `Ept` cap, an EPT-mapped frame cap, an unmapped frame cap. -/
inductive EptFinShape : capability.Cap → Prop
  | ept (p l : U64) (m : Bool) (asid va : U64) : EptFinShape (.Ept p l m asid va)
  | frameEpt (p : U64) (sz : capability.FrameSize) (r : U64) (d : Bool) (asid va : U64) :
      EptFinShape (.Frame p sz r d true true asid va)
  | frameOff (p : U64) (sz : capability.FrameSize) (r : U64) (d e : Bool) (asid va : U64) :
      EptFinShape (.Frame p sz r d false e asid va)

/-! ## The delete -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

variable {arI} in
/-- **A slot is ready for its emptying at `JAtZB`** (gen 42b46, out of `JAtZB.delStep`'s proof): its cap `c` names no
container, has no VSpace key, and is not physical (an IO-port cap) or its range meets no object of `H` but `other` ones. -/
theorem JAtZB.rdOf (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {x : U64} {c : capability.Cap}
    (hcv : capV (L.mem s) x = c) (hap0 : physF c = false ∨ FrApartH H c) (hn : ∀ q, ¬ RefsObj q c)
    (hk : VKey c = none) : RdLX (L := L) (A := A) Z.th H Z.vx s a σ Z.G x := by
  subst hcv
  refine ⟨rdLO_noRefB arI (Z := Z) (G := Z.G) (V := Z.vs) B B.live.1 ?_ hn ?_,
    fun h => VsPend.of_nokey (B.carry.vsNamed h) hk⟩
  · rcases hap0 with hp | hp
    · exact EmptyReady.of_nonphys hp
    · exact EmptyReady.of_apartO hp
  · rcases hap0 with hp | hp
    · exact TcbReady.of_nonphys hp
    · exact TcbReady.of_apartO hp

set_option maxHeartbeats 4000000 in
/-- **The emptying of a finalised slot at `JAtZB`, with the spec's delete** (gen 42b43: `delEptStep`'s body out of its
proof, shared by `delEptStep` and `delVcpuStep`): a cap `c` whose finalisation `finalise_cap … fin false = ok ((Null,
Null), s1, a1)` has the spec outcome `σ1` of `finaliseCapVF` at the spec's finality, `JAtZB` at `s1` / `σ1` with the slots
kept, and that names no container, has no VSpace key and whose range meets no object of `H` but `other` ones: FL4's
delete ends in `Ok ()`, an outcome of `capDeleteVF`, `JAtZB` at the new ghost, the slot null, the slot words the only
writes, a `CnK` spec step and an `MdbStep`. (gen 42b46: `hap0` widened to `physF c = false ∨ FrApartH H c`, so an
IO-port cap, a non-physical cap, also qualifies; the slot's readiness is **`JAtZB.rdOf`**.) -/
theorem JAtZB.delStep [Fl4Proofs.P1.PlainStore st]
    {sl : Fl4Spec.CslotPtr} {c : capability.Cap} (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hR : StateRel Z.th (L.mem s) σ)
    (hcn : c ≠ .Null) (hcN : absCap c ≠ .nullCap) (hap0 : physF c = false ∨ FrApartH H c) (hn : ∀ q, ¬ RefsObj q c)
    (hk : VKey c = none)
    {fin : Bool} {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}
    (hfin : cdt.is_final_capability st s (cslotAddr sl) = ok fin)
    (hf : objects.finalise_cap st arI s a c fin false = ok ((.Null, .Null), s1, a1))
    (hfc : ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c)
      (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1)
    {Ac1 : Set U64} {Lst1 : U64 → List U64} {D1 : Set U64}
    (B1 : JAtZB (L := L) arI AR Z H Cs Ac1 Lst1 D1 s1 a1 σ1) (hSS : SlotsSame Z.th (L.mem s) (L.mem s1)) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧ L.ksb r.2.1 = L.ksb s1 ∧
        P1.WritesIn st s1 r.2.1 (SlotWd Z.th) ∧ Ipc.CnK σ1 σ' ∧ MdbStep (L.mem s1) Z.G (L.mem r.2.1) G' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s1) y) ⦄ := by
  have hP := B1.xtop.rel.1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = c := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hDS1 : DState (L := L) Z.th s1 σ1 Z.G := ⟨B1.xtop.rel.2.1, B1.del, B1.xtop.rel.2.2.1⟩
  -- the slot is ready
  have hRd : RdLX (L := L) (A := A) Z.th H Z.vx s1 a1 σ1 Z.G (cslotAddr sl) := B1.rdOf hcv1 hap0 hn hk
  -- the emptying, at `JAtZB` (`JAtZB.emptyL`)
  let W : S → A → Fl4Spec.State Unit → MdbGhost → Prop := fun s2 a2 σ2 G2 =>
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      JAtZB (L := L) arI AR (Z.mv G2 Z.vs) H Cs Ac' Lst' D' s2 a2 σ2 ∧ L.ksb s2 = L.ksb s1 ∧
      P1.WritesIn st s1 s2 (SlotWd Z.th) ∧ Ipc.CnK σ1 σ2
  let Wx : S → A → Fl4Spec.State Unit → MdbGhost → Prop := fun s2 a2 σ2 G2 =>
    s2 = s1 ∧ a2 = a1 ∧ σ2 = σ1 ∧ G2 = Z.G
  have hE : EmptyHypWR (L := L) W Wx (RdLX (L := L) (A := A) Z.th H Z.vx) Z.th := by
    intro s2 s3 a2 σ2 σ3 G2 G3 sl3 hWx hRd3 hD2 hD3 hF hes hA3 hxn hx0 hoth hmS
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hWx
    obtain ⟨Ac', Lst', D', B', hks, -, -, -, -⟩ :=
      JAtZB.emptyL arI (E0 := Z.vx) (V := Z.vs) B1 B1.live.1 B1.live.2.1 B1.live.2.2 hRd3 hD2 hD3 hF hes hA3 hxn
        hx0 hoth hmS
    exact ⟨Ac', Lst', D', B', hks, SlotFrame2.writesIn hF, emptySlot_null_nkn _ _ _ hes⟩
  have hEmp := empty_stepWR' arI W Wx (RdLX (L := L) (A := A) Z.th H Z.vx) Z.th hP (cl := .Null)
    (fun h => absurd rfl h) hE s1 a1 σ1 Z.G hDS1 ⟨rfl, rfl, rfl, rfl⟩
    (fun h => absurd (hcv1.symm.trans h) hcn) hAs (fun _ => hRd) trivial trivial
  apply delete_rm arI hc hcn hfin hf
  refine WP.spec_mono hEmp ?_
  rintro ⟨s2, a2⟩ ⟨σ2, G2, hes, hDS2, hnull, hoth, -, -, -, hmS, Ac', Lst', D', B2, hks2, hw2, hcn2⟩
  simp only at hes hDS2 hnull hoth hmS B2 hks2 hw2 hcn2 ⊢
  -- the spec's delete
  obtain ⟨c0, ac, hc0, hca, hg⟩ := hR.abs_cap hAs
  rw [hc] at hc0
  obtain rfl : c = c0 := eq_of_ok_eq hc0
  rw [hca.abs] at hg
  have hfr := rdvf_fin_removable (e := true) hg hcN hfc (by simp [Fl4Spec.capRemoveable])
  obtain ⟨v, hv⟩ := rdvf_cte_ok hfr (σ2 := σ2) (by
    simp only [Fl4Spec.NonDet.when, true_or, ↓reduceIte]; exact hes)
  exact ⟨by first | trivial | rfl, σ2, G2, Ac', Lst', D', capDeleteVF_ok hv, B2, hks2, hw2, hcn2, hmS, hnull,
    fun y hy hne => hoth y hy hne⟩

set_option maxHeartbeats 4000000 in
/-- **The delete of a slot holding an EPT-related cap at `VmEptState`, from its finalisation** (gen 42b19: the body
of `delEptRoot`, generalised to any `Ept p l m asid va` cap; gen 42b20: to any `EptFinShape` cap, so also an
EPT-mapped or unmapped frame cap): given FL4's finality `fin`, a finalisation `finalise_cap … fin false = ok ((Null,
Null), s1, a1)` whose spec outcome `σ1` is one of `finaliseCapVF` at the spec's finality, `VmEptState` at `s1` / `σ1`
with the slots and `ksb` kept, and, for a mapped non-root `Ept` cap, `EptCore.ofEmpty`'s `hxl` at `s1` / `σ1` (the
table unreachable, or another slot's `Ept` cap to it), FL4's delete ends as `delEptRoot` says. The emptying is
`delEptRoot`'s; of the cap it reads only its object apartness (`JAtZB.cobj`: an `Ept` cap's `FrApartH` half, a frame
cap's `FrApartH`), that it names no container and has no VSpace key. -/
theorem VmEptState.delEptStep [Fl4Proofs.P1.PlainStore st]
    {sl : Fl4Spec.CslotPtr} {c : capability.Cap} (hSh : EptFinShape c) (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c)
    (hR : StateRel Z.th (L.mem s) σ)
    {fin : Bool} {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}
    (hfin : cdt.is_final_capability st s (cslotAddr sl) = ok fin)
    (hf : objects.finalise_cap st arI s a c fin false = ok ((.Null, .Null), s1, a1))
    (hfc : ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c)
      (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1)
    (J1 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a1 σ1)
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s1)) (hks1 : L.ksb s1 = L.ksb s)
    (hxl : ∀ p l asid va, c = .Ept p l true asid va → l.val ≠ 0 →
      (∀ hi lo gpa l', gpa.toNat < 2 ^ 47 → l' ≠ 0 → ¬ GPath σ1 hi lo gpa l' p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s1) y = .Ept p lv' mm a' v')
    (hxr : ∀ p l asid va, c = .Ept p l true asid va → l.val = 0 →
      (∀ hi lo e, PoolAt σ1 hi lo e → e &&& 1 = 1 → Fl4Spec.asidEntryRoot e ≠ p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s1) y = .Ept p lv' mm a' v') :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  obtain ⟨⟨B1, Cv1⟩, C1⟩ := J1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = c := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hap0 : physF c = false ∨ FrApartH H c := by
    have h := B1.cobj hAs.isSlot
    rw [hcv1] at h
    cases hSh with
    | ept => exact Or.inr h.2
    | frameEpt => exact Or.inr h
    | frameOff => exact Or.inr h
  refine WP.spec_mono (JAtZB.delStep arI hAs hc hR (by intro h; cases hSh <;> cases h)
    (by cases hSh <;> simp [absCap]) hap0 (fun q h => by cases hSh <;> exact h) (by cases hSh <;> rfl)
    hfin hf hfc B1 hSS) ?_
  rintro ⟨r1, s2, a2⟩ ⟨hr, σ2, G2, Ac', Lst', D', hdel, B2, hks2, hw2, hcn2, hmS, hnull, hoth⟩
  have hoth' : ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem s2) y = capV (L.mem s) y := fun y hy hne => by
    exact (hoth y hy hne).trans (hSS.capV hy)
  exact ⟨hr, σ2, G2, Ac', Lst', D', hdel,
    ⟨⟨B2, Cv1.ofEmpty B1 hw2 (fun y hy hne => hoth y hy hne) hnull
        (fun v h => by rw [hcv1] at h; cases hSh <;> cases h)
        (fun t h => by rw [hcv1] at h; cases hSh <;> cases h) hmS hcn2⟩,
      C1.ofEmpty B1 hw2 (fun y hy hne => hoth y hy hne) hnull hcn2
        (fun p' lv a' v' h hl => hxl p' lv a' v' (hcv1.symm.trans h) hl)
        (fun p' lv a' v' h hl => hxr p' lv a' v' (hcv1.symm.trans h) hl)⟩,
    hnull, hoth', hks2.trans hks1⟩

/-- **A VCPU's range meets no object of `H` but `other` ones** (gen 42b43: the VCPU is an `.other 15` object of `H`,
`JVm.heap`, and `H`'s objects are disjoint). -/
theorem JAtZB.vcpuApart (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ) {v : U64}
    (hv : v ∈ V) : FrApartH H (.Vcpu v) := by
  intro q k hq hk
  have hH := Jv.heap v hv
  have hne : q ≠ v := fun e => by
    subst e; rw [hH] at hq; exact hk 15 (Option.some.inj hq).symm
  have hfit := (B.jvLay Jv).vfit v hv
  rw [VirtLoopFrame.baseF_vcpu, VirtLoopFrame.topF_vcpu hfit.2]
  rcases B.kern.heap.disj q k v _ hq hH hne with h | h
  · exact Or.inl h
  · simp only [P1.HKind.bits, Nat.reducePow] at h
    right; omega

set_option maxHeartbeats 4000000 in
/-- **The cores across the emptying of a finalised slot `x`** (gen 42b58: `delVcpuStep`'s emptying half out of its proof,
from the post-finalisation state; for P3/VmDelEmpty's loop emptying): a state `sd` with `JAtZB` / `VcpuCore V` from
which the finalisation's last part wrote only words `U` none of which a VCPU field reads, `JAtZB` / `EptCore` /
`VList V'` / `VRel V'` at `s1`, the slots kept from `sd`; every VCPU of `V'` with a `Vcpu` cap in a slot other than `x`,
no other slot naming a VCPU dropped from `V`, a dropped VCPU's `TCB` word 0 at `sd`, a `Thread` cap at `x` with a twin,
and `EptCore.ofEmpty`'s `hxl` / `hxr` at `x`. Across `empty_slot`'s slot-word writes (the slot null after, the other
slots kept, a `CnK` spec step, an `MdbStep`): `VcpuCore V'` and `EptCore` after. -/
theorem VmEptState.emptyCores {sd s1 : S} {ad a1 : A} {σ1 : Fl4Spec.State Unit} {Acd : Set U64}
    {Lstd : U64 → List U64} {Dd : Set U64}
    (Bd : JAtZB (L := L) arI AR Z H Cs Acd Lstd Dd sd ad σ1) (Cd : VcpuCore (L := L) V Z H sd σ1)
    {V' : Set U64} (hV' : V' ⊆ V) {U : U64 → Prop} (hwU : P1.WritesIn st sd s1 U)
    (hUj : ∀ b, U b → ¬ JW V Z.th b ∧ ¬ SW Z.th b)
    (B1 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s1 a1 σ1) (E1 : EptCore (L := L) X XL Z.th s1 σ1)
    (Vl1 : VList st V' Z.th s1) (Vr1 : VRel V' σ1 (L.mem s1)) (hSSd : SlotsSame Z.th (L.mem sd) (L.mem s1))
    {x : U64} (hx : IsSlot Z.th x)
    (hxv : ∀ w ∈ V', ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ capV (L.mem s1) y = .Vcpu w)
    (hdc : ∀ y, IsSlot Z.th y → y ≠ x → ∀ w ∈ V, w ∉ V' → capV (L.mem s1) y ≠ .Vcpu w)
    (hdead : ∀ w ∈ V, w ∉ V' → L.mem sd (vTcbA w) = 0#u64)
    (hxt : ∀ t, capV (L.mem s1) x = .Thread t → ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ capV (L.mem s1) y = .Thread t)
    (hxl : ∀ p lv a v, capV (L.mem s1) x = .Ept p lv true a v → lv.val ≠ 0 →
      (∀ hi lo gpa l, gpa.toNat < 2 ^ 47 → l ≠ 0 → ¬ GPath σ1 hi lo gpa l p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s1) y = .Ept p lv' mm a' v')
    (hxr : ∀ p lv a v, capV (L.mem s1) x = .Ept p lv true a v → lv.val = 0 →
      (∀ hi lo e, PoolAt σ1 hi lo e → e &&& 1 = 1 → Fl4Spec.asidEntryRoot e ≠ p.bv) ∨
      ∃ y, IsSlot Z.th y ∧ y ≠ x ∧ ∃ (lv' : U64) (mm : Bool) (a' v' : U64), capV (L.mem s1) y = .Ept p lv' mm a' v')
    {s2 : S} {σ2 : Fl4Spec.State Unit} {G2 : MdbGhost} (hw2 : P1.WritesIn st s1 s2 (SlotWd Z.th))
    (hcn2 : Ipc.CnK σ1 σ2) (hmS : MdbStep (L.mem s1) Z.G (L.mem s2) G2) (hnull : capV (L.mem s2) x = .Null)
    (hoth : ∀ y, IsSlot Z.th y → y ≠ x → capV (L.mem s2) y = capV (L.mem s1) y) :
    VcpuCore (L := L) V' (Z.mv G2 Z.vs) H s2 σ2 ∧ EptCore (L := L) X XL Z.th s2 σ2 := by
  have Jv1 : JVm (L := L) V H s1 σ1 :=
    ⟨Cd.vm.spec, Cd.vm.heap, fun u hu => by rw [hwU.1]; exact Cd.vm.ks u hu, Cd.vm.sep⟩
  have Ly1 := B1.jvLay Jv1
  have Vl2 : VList st V' Z.th s2 := B1.vlSlot Jv1 hV' Vl1 hw2
  have Vr2 : VRel V' σ2 (L.mem s2) := Vr1.frame (fun u _ vs hu => (cnK_arch hcn2).1 hu)
    (v3_agreeW (L := L) hw2 (fun u hu => (Ly1.vfit u (hV' hu)).2) fun u hu b hb => B1.slotWd_vcpu Jv1 hb u (hV' hu))
  obtain ⟨-, ⟨-, -, hM1, -, -⟩, -⟩ := B1.xtop.rel
  have hRO : VirtRngOne.RngOne (L.mem s2) G2 :=
    (VirtRngOne.mdbStep_rngOne hmS B1.ut (VirtRngOne.rngOne_congr Cd.rngOne fun z hz _ => by
      rw [hSSd.capV ((hM1.members z).1 hz).1]; exact NoA.refl _)).2
  have Cd2 := Cd.ofSetWT Bd hV' (U := U) ((hwU.trans hw2).mono fun b h => h.elim Or.inr Or.inl) hUj
    (fun y hy hne => (hoth y hy hne).trans (hSSd.capV hy)) (Or.inl hnull)
    (fun w hw => by
      obtain ⟨y, hy, hne, hcy⟩ := hxv w hw
      exact ⟨y, hy, hne, by rw [← hSSd.capV hy]; exact hcy⟩)
    (fun y hy hne w hw hn h => hdc y hy hne w hw hn (by rw [hSSd.capV hy]; exact h))
    hdead (fun t h => by
      obtain ⟨y, hy, hne, hcy⟩ := hxt t (by rw [hSSd.capV hx]; exact h)
      exact ⟨y, hy, hne, by rw [← hSSd.capV hy]; exact hcy⟩) hRO Vl2 Vr2 hcn2
  exact ⟨Cd2, E1.ofEmpty B1 hw2 hoth hnull hcn2 hxl hxr⟩

set_option maxHeartbeats 4000000 in
/-- **The delete of a slot holding a `Vcpu v` cap at `VmEptState`, from its finalisation** (gen 42b43, beside
`delEptStep`; module docstring): FL4's finality `fin`, a finalisation `finalise_cap … (Vcpu v) fin false = ok ((Null,
Null), s1, a1)` whose spec outcome `σ1` is one of `finaliseCapVF`; a state `sd` with `JAtZB` / `VcpuCore V` at `σ1` from
which the finalisation's last part wrote only words `U` none of which a VCPU field reads (`vcpu::finalise`'s list
unlink; nothing when not final), `JAtZB` / `EptCore` / `VList V'` / `VRel V'` at `s1`, the slots kept; every VCPU of
`V'` with a `Vcpu` cap in another slot, no other slot naming a VCPU dropped from `V`, a dropped VCPU's `TCB` word 0 at
`sd`. FL4's delete ends in `Ok ()`, an outcome of `capDeleteVF`, `VmEptState V'` at the new ghost, the slot null, the
other slots and `ksb` kept. -/
theorem VmEptState.delVcpuStep [Fl4Proofs.P1.PlainStore st]
    {sl : Fl4Spec.CslotPtr} {v : U64} (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Vcpu v)) (hR : StateRel Z.th (L.mem s) σ)
    {fin : Bool} {s1 : S} {a1 : A} {σ1 : Fl4Spec.State Unit}
    (hfin : cdt.is_final_capability st s (cslotAddr sl) = ok fin)
    (hf : objects.finalise_cap st arI s a (.Vcpu v) fin false = ok ((.Null, .Null), s1, a1))
    (hfc : ((.nullCap, .nullCap), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap (.Vcpu v))
      (decide (Fl4Spec.isFinalCap' (absCap (.Vcpu v)) σ)) σ).1)
    {sd : S} {ad : A} {Acd : Set U64} {Lstd : U64 → List U64} {Dd : Set U64}
    (Bd : JAtZB (L := L) arI AR Z H Cs Acd Lstd Dd sd ad σ1) (Cd : VcpuCore (L := L) V Z H sd σ1)
    {V' : Set U64} (hV' : V' ⊆ V) {U : U64 → Prop} (hwU : P1.WritesIn st sd s1 U)
    (hUj : ∀ b, U b → ¬ JW V Z.th b ∧ ¬ SW Z.th b)
    (B1 : JAtZB (L := L) arI AR Z H Cs Ac Lst D s1 a1 σ1) (E1 : EptCore (L := L) X XL Z.th s1 σ1)
    (Vl1 : VList st V' Z.th s1) (Vr1 : VRel V' σ1 (L.mem s1))
    (hSS : SlotsSame Z.th (L.mem s) (L.mem s1)) (hSSd : SlotsSame Z.th (L.mem sd) (L.mem s1))
    (hks1 : L.ksb s1 = L.ksb s)
    (hxv : ∀ w ∈ V', ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem s) y = .Vcpu w)
    (hdc : ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → ∀ w ∈ V, w ∉ V' → capV (L.mem s) y ≠ .Vcpu w)
    (hdead : ∀ w ∈ V, w ∉ V' → L.mem sd (vTcbA w) = 0#u64) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V' X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  have Jv1 : JVm (L := L) V H s1 σ1 :=
    ⟨Cd.vm.spec, Cd.vm.heap, fun u hu => by rw [hwU.1]; exact Cd.vm.ks u hu, Cd.vm.sep⟩
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Vcpu v := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hcvd : capV (L.mem sd) (cslotAddr sl) = .Vcpu v := (hSSd.capV hAs.isSlot).symm.trans hcv1
  have hvV : v ∈ V := by
    have h := Cd.extv.cap _ hAs.isSlot
    rw [hcvd] at h; exact h
  refine WP.spec_mono (JAtZB.delStep arI hAs hc hR (by intro h; cases h) (by simp [absCap])
    (Or.inr (JAtZB.vcpuApart arI B1 Jv1 hvV)) (fun q h => h) rfl hfin hf hfc B1 hSS) ?_
  rintro ⟨r1, s2, a2⟩ ⟨hr, σ2, G2, Ac', Lst', D', hdel, B2, hks2, hw2, hcn2, hmS, hnull, hoth⟩
  obtain ⟨Cd2, E2⟩ := VmEptState.emptyCores arI Bd Cd hV' hwU hUj B1 E1 Vl1 Vr1 hSSd hAs.isSlot
    (fun w hw => by
      obtain ⟨y, hy, hne, hcy⟩ := hxv w hw
      exact ⟨y, hy, hne, by rw [hSS.capV hy]; exact hcy⟩)
    (fun y hy hne w hw hn h => hdc y hy hne w hw hn (by rw [← hSS.capV hy]; exact h))
    hdead (fun t h => by rw [hcv1] at h; cases h) (fun p lv a' v' h _ => by rw [hcv1] at h; cases h)
    (fun p lv a' v' h _ => by rw [hcv1] at h; cases h) hw2 hcn2 hmS hnull hoth
  exact ⟨hr, σ2, G2, Ac', Lst', D', hdel, ⟨⟨B2, Cd2⟩, E2⟩, hnull,
    fun y hy hne => (hoth y hy hne).trans (hSS.capV hy), hks2.trans hks1⟩

set_option maxHeartbeats 4000000 in
/-- **The delete of a slot holding a mapped EPT root cap at `VmEptState`** (module docstring). From
`ArchRefines` [P]. Gen 42b19: `delEptStep` after `finEptRootAny`. -/
theorem VmEptState.delEptRoot [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {p asid va : U64} (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Ept p 0#u64 true asid va)) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => r.1 = .Ok () ∧
      ∃ (σ' : Fl4Spec.State Unit) (G' : MdbGhost) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
        VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
        capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem r.2.1) y = capV (L.mem s) y) ∧
        L.ksb r.2.1 = L.ksb s ⦄ := by
  obtain ⟨fin, s1, a1, σ1, hfin, hf, hfc, J1, hSS, hks1, hgo⟩ := J.finEptRootAny hA hAs hc
  exact VmEptState.delEptStep arI (.ept p 0#u64 true asid va) hAs hc J.1.1.xtop.rel.2.1.1 hfin hf hfc J1 hSS hks1
    (fun _ _ _ _ h hl => by
      obtain ⟨-, h2, -⟩ := capability.Cap.Ept.inj h
      subst h2
      exact (hl rfl).elim)
    (fun _ _ _ _ h _ => by
      obtain ⟨rfl, -⟩ := capability.Cap.Ept.inj h
      exact hgo)
end

end

end Fl4Proofs.P3
