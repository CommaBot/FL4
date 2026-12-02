/-
P3 (AArch64, A64-P3 CNode wave 4): **FL4's `cdt::revoke` refines `cap_revoke`** (x86 `P3/CnodeRevoke`,
`revoke_loop_refinesWG`), against `capRevokeGA (capDeleteGA Fn)` (`fl4_cap_revoke` at `Fn = fl4FinaliseCap`).

Each round reads the slot's `NEXT`; it stops when there is none or `is_mdb_parent_of(slot, next)` fails, else deletes
`next` (`delete_exposedGA`) and runs the preemption point. The spec stops at a null cap or a slot without children and
otherwise deletes any descendant; FL4's `next` is one.

* **`ParentAdjA`** ([J], Architect ruling 20:32Z R1; x86 `ParentAdj` from `MdbInv.desc` / `.after`): at every slot of
  the tree with a nonzero `NEXT`, `is_mdb_parent_of` decides whether `NEXT` is a ghost descendant. It travels in the
  loop's invariant `W` (`hPA`); its preservation across the deletion's steps is the obligation of the `DelHypsA`
  instances (Stage-3 ledger; producer the A64 P1 MDB wave).
* The empty-tail case needs no premise: **`TreeA.desc_nextA`** (a slot with a descendant has a nonzero `NEXT`, itself
  a descendant: the chain's segments, `Mdb.MdbOK`).
* `cdt_of_parA`, **`ghost_descA`** (x86 `cdt_of_par` / `ghost_desc`): a ghost descendant is a spec `descendantsOf`.
* **`revoke_loop_refinesGA`** (`RevInvGA` → `RevPostGA`), **`revoke_refinesGA`** from `WALK_FUEL` (`muFuelA`). The
  measure is `psiDA`: deleting a non-null child lowers it (`DelPostGA`), the preemption point keeps it.

Named premises: `ParentAdjA` ([J], through `hPA`); `hCan` (P1 `DCan OS`, ledger); `DelHypsA`'s hooks; `DStateA`'s [J].
-/
import Fl4ProofsA64.P3.CnodeDelFullA
import Fl4ProofsA64.P3.NoChildA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **`is_mdb_parent_of` at `NEXT` is ghost descent** ([J], module docstring; x86 `ParentAdj`). -/
def ParentAdjA (G : List (List U64)) (par : U64 → Option U64) (s : S) : Prop :=
  ∀ u ∈ G.flatten, NxA st s u ≠ 0#u64 → ∃ b, cdt.is_mdb_parent_of st s u (NxA st s u) = ok b ∧
    (b = true ↔ Fl4Proofs.P3.Mdb.Desc par (NxA st s u) u)

/-- **A slot with a ghost descendant has a nonzero `NEXT`, itself a descendant** (module docstring). -/
theorem TreeA.desc_nextA {T Ω Sg OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G par s) {u y : U64} (hy : Fl4Proofs.P3.Mdb.Desc par y u) :
    NxA st s u ≠ 0#u64 ∧ Fl4Proofs.P3.Mdb.Desc par (NxA st s u) u := by
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 hy
  have huG : u ∈ G.flatten := (hT.tree.par_mem b u hb).2
  obtain ⟨ch, hch, huc⟩ := List.mem_flatten.1 huG
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem huc
  obtain ⟨dd, rest, hpost, hd⟩ := hT.tree.seg ch hch A u B hsplit
  have hyd := (hd y).1 hy
  cases dd with
  | nil => simp at hyd
  | cons d0 d' =>
    have e : ch = A ++ u :: d0 :: (d' ++ rest) := by rw [hsplit, hpost]; simp
    have hn := nx_split hT.lk hch e
    have hd0 : Fl4Proofs.P3.Mdb.Desc par d0 u := (hd d0).2 (by simp)
    have hd0G : d0 ∈ G.flatten := List.mem_flatten.2 ⟨ch, hch, by rw [e]; simp⟩
    rw [hn]
    exact ⟨hO.nz _ ((hT.lk.members d0).1 hd0G).1, hd0⟩

variable {th : TypedHeapA} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {s : S}

/-- A ghost parent link to a slot is a spec CDT link (x86 `cdt_of_par`). -/
theorem cdt_of_parA {kb : U64} (hP : PlaceA th kb) (hC : CdtRelA st th s σ G) {y : U64} {q : CslotPtr}
    (hq : AbsSlotA th q) (h : G.par y = some (cslotAddrA q)) :
    ∃ c, AbsSlotA th c ∧ cslotAddrA c = y ∧ σ.cdt c = some q := by
  obtain ⟨c, hcs, rfl⟩ := hC.par_slot _ _ h
  have h1 := hC.cdt c hcs
  rw [h] at h1
  obtain ⟨q', hq', hqe⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨c, hcs, rfl, by rw [hq', cslotAddrA_inj hP (hC.cdt_slot c q' hq').2 hq hqe]⟩

/-- **A ghost descendant of a slot is a spec descendant** (x86 `ghost_desc`). -/
theorem ghost_descA {kb : U64} (hP : PlaceA th kb) (hC : CdtRelA st th s σ G) {sl : CslotPtr} (hs : AbsSlotA th sl)
    {y : U64} (h : Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA sl)) :
    ∃ c, AbsSlotA th c ∧ cslotAddrA c = y ∧ c ∈ descendantsOf sl σ.cdt := by
  refine Relation.TransGen.head_induction_on (motive := fun y _ =>
    ∃ c, AbsSlotA th c ∧ cslotAddrA c = y ∧ c ∈ descendantsOf sl σ.cdt) h ?_ ?_
  · intro y hb
    obtain ⟨c, hcs, he, hcd⟩ := cdt_of_parA hP hC hs hb
    exact ⟨c, hcs, he, Relation.TransGen.single hcd⟩
  · intro y b hab _ ih
    obtain ⟨cb, hcb, rfl, hd⟩ := ih
    obtain ⟨c, hcs, he, hcd⟩ := cdt_of_parA hP hC hcb hab
    exact ⟨c, hcs, he, Relation.TransGen.tail hd hcd⟩

end

/-! ## The revoke loop -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **The revoke loop's invariant** (x86 `RevInvG`). -/
def RevInvGA (Fn : FinFnA) (W : DelWA S A) (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr)
    (σ0 : Fl4SpecA64.State Unit) (x : S × A × U64) : Prop :=
  ∃ σ G, DStateA st th OS x.1 σ G ∧ W x.1 x.2.1 σ G ∧ psiDA st x.1 G < x.2.2.val ∧
    ∀ y, y ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ).1 → y ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ0).1

variable (st) in
/-- **What the revoke loop ends with** (x86 `RevPostWG`): an outcome of `cap_revoke` of the same kind. -/
def RevPostGA (Fn : FinFnA) (W Wp : DelWA S A) (th : TypedHeapA) (OS : Set U64) (sl : CslotPtr)
    (σ0 : Fl4SpecA64.State Unit) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ σ' G', DStateA st th OS res.2.1 σ' G' ∧
    ((res.1 = .Ok () ∧ (.ok (), σ') ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ0).1) ∨
      (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ0).1)) ∧
    WPostA W Wp res.1 res.2.1 res.2.2 σ' G'

set_option maxHeartbeats 4000000 in
/-- **FL4's revoke loop refines `cap_revoke`** (module docstring; x86 `revoke_loop_refinesWG`). -/
theorem revoke_loop_refinesGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz)
    (hPA : ∀ s a σ G, DStateA st th OS s σ G → W s a σ G → ParentAdjA st G.chains G.par s)
    (sl : CslotPtr) (hA : AbsSlotA th sl) (σ0 : Fl4SpecA64.State Unit) (s : S) (a : A) (fuel : U64)
    (hinv : RevInvGA st Fn W th OS sl σ0 (s, a, fuel)) :
    cdt.revoke_loop st ar s a (cslotAddrA sl) fuel ⦃ res => RevPostGA st Fn W Wp th OS sl σ0 res ⦄ := by
  unfold cdt.revoke_loop
  refine loop.spec_decr_nat (fun x => x.2.2.val) (RevInvGA st Fn W th OS sl σ0) _ _ _ ?_ hinv
  rintro ⟨s, a, fuel⟩ ⟨σ, G, D, hW, hlt, htr⟩
  replace hlt : psiDA st s G < fuel.val := hlt
  replace hW : W s a σ G := hW
  replace htr : ∀ y, y ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ).1 →
      y ∈ ((capRevokeGA (capDeleteGA Fn) sl).run σ0).1 := htr
  unfold cdt.revoke_loop.body
  have hf : fuel > 0#u64 := by scalar_tac
  obtain ⟨fuel1, hv, hv1⟩ := spec_existsA (U64.sub_spec (x := fuel) (y := 1#u64) (by scalar_tac))
  have hv1' : fuel1.val + 1 = fuel.val := by scalar_tac
  simp only [hf, ↓reduceIte, hv, bind_ok, next_eq, obj.Slot.is_null]
  have hg := getCap_eqA (st := st) D.rel hA
  have hxO := D.mem_slot hA
  have stop : (absCapA (capA st s (cslotAddrA sl)) = .nullCap ∨ ¬ ∃ c, σ.cdt c = some sl) →
      RevPostGA st Fn W Wp th OS sl σ0 (core.result.Result.Ok (), s, a) := fun h =>
    ⟨σ, G, D, Or.inl ⟨rfl, htr _ (by rw [capRevokeGA_stop hg h]; rfl)⟩, hW⟩
  -- no ghost descendant when `NEXT` is zero or the parent test fails
  have nochild : ¬ (∃ y, Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA sl)) → ¬ ∃ c, σ.cdt c = some sl :=
    fun h hh => h (has_child_desc.1 ((D.cdt.hasChildA D.place hA).1 hh))
  by_cases h0 : NxA st s (cslotAddrA sl) = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, WP.spec_ok]
    exact stop (Or.inr (nochild fun ⟨y, hy⟩ => (TreeA.desc_nextA hO D.tree hy).1 h0))
  have hcn : capA st s (cslotAddrA sl) ≠ .Null := fun e => h0 (D.nc hxO e).2
  have hx : cslotAddrA sl ∈ G.chains.flatten := (D.lk.members _).2 ⟨hxO, hcn⟩
  obtain ⟨b, hb, hbd⟩ := hPA s a σ G D hW _ hx h0
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hb, bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact stop (Or.inr (nochild fun ⟨y, hy⟩ => by
      have := hbd.2 (TreeA.desc_nextA hO D.tree hy).2; cases this))
  | true =>
  simp only [↓reduceIte]
  have hdesc := hbd.1 rfl
  obtain ⟨cd, hcd, hcde, hcdesc⟩ := ghost_descA D.place D.cdt hA hdesc
  have hacn : absCapA (capA st s (cslotAddrA sl)) ≠ .nullCap := absCapA_ne_null hcn (D.wf hxO)
  have hnx : NxA st s (cslotAddrA sl) ∈ G.chains.flatten := by
    obtain ⟨b', hb', -⟩ := Relation.TransGen.head'_iff.1 hdesc
    exact (D.tree.tree.par_mem _ _ hb').1
  have hcdO : cslotAddrA cd ∈ OS := D.mem_slot hcd
  have hccn : capA st s (cslotAddrA cd) ≠ .Null := by
    rw [hcde]; exact ((D.lk.members _).1 hnx).2
  have hgc := getCap_eqA (st := st) D.rel hcd
  have haccn : absCapA (capA st s (cslotAddrA cd)) ≠ .nullCap := absCapA_ne_null hccn (D.wf hcdO)
  rw [← hcde]
  apply WP.spec_bind (delete_exposedGA hO hCan H cd hcd s a σ G D hW)
  rintro ⟨r1, s1, a1⟩ ⟨σd, Gd, D1, -, hps1, hres, hW1⟩
  simp only [uncurry_apply_pair] at D1 hps1 hres hW1 ⊢
  rcases hres with ⟨rfl, ⟨v, hrd⟩, -, hstr, -⟩ | ⟨rfl, hrd⟩
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨σd, Gd, D1, Or.inr ⟨rfl, htr _ (capRevokeGA_del_preempt hg hacn hcdesc hgc haccn
      (capDeleteGA_err hrd))⟩, hW1⟩
  have hdm := capDeleteGA_ok hrd
  have hlt1 := hstr hccn
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hW1' : W s1 a1 σd Gd := hW1
  apply WP.spec_bind (H.pp s1 a1 σd Gd D1 hW1')
  rintro ⟨r2, s2, a2⟩ ⟨hk2, σp, D2, hcase⟩
  simp only at hk2 D2 hcase ⊢
  have hps2 : psiDA st s2 Gd = psiDA st s1 Gd := psiDA_sameA D1.lk D2.lk hk2
  rcases hcase with ⟨rfl, hpm, hW2⟩ | ⟨rfl, hpm, hW2⟩
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
    refine ⟨⟨σp, Gd, D2, hW2, ?_, fun y hy => htr _ (capRevokeGA_step hg hacn hcdesc hgc haccn hdm hpm hy)⟩, ?_⟩
    · show psiDA st s2 Gd < fuel1.val
      rw [hps2]; omega
    · show fuel1.val < fuel.val; omega
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨σp, Gd, D2, Or.inr ⟨rfl, htr _ (capRevokeGA_pp_preempt hg hacn hcdesc hgc haccn hdm hpm)⟩, hW2⟩

/-- **FL4's `revoke` refines `cap_revoke`** from `WALK_FUEL` (the measure is below it: `muFuelA`). -/
theorem revoke_refinesGA {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA}
    (hO : OSOK T Ω Sg OS) (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz)
    (hPA : ∀ s a σ G, DStateA st th OS s σ G → W s a σ G → ParentAdjA st G.chains G.par s)
    (sl : CslotPtr) (hA : AbsSlotA th sl) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA)
    (D : DStateA st th OS s σ G) (hW : W s a σ G) :
    cdt.revoke st ar s a (cslotAddrA sl) ⦃ res => RevPostGA st Fn W Wp th OS sl σ res ⦄ := by
  unfold cdt.revoke
  have hWF : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
  refine revoke_loop_refinesGA hO hCan H hPA sl hA σ s a layout.WALK_FUEL ⟨σ, G, D, hW, ?_, fun _ h => h⟩
  show psiDA st s G < layout.WALK_FUEL.val
  rw [hWF]; exact muFuelA D

end

end

end Fl4ProofsA64.P3
