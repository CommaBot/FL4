/-
P4 (DESIGN.md §9), confidentiality **C4, `cap_revoke` reads_respects** (executions that take the non-checking branch of every preemption point and delete the
deterministically chosen descendant: **declared limits**, see below).

`cap_revoke` selects one descendant with `selectExt (nextRevokeCap slot) descendants`, which at `Z = Unit` (`selectSwitch := false`) is *any* element of the set: two runs may pick
different children, and the intermediate states then differ. Like the preemption point (`ConfInvRdLfp`), l4v mirrors this choice through the deterministic `cdt_list` (`ReadsEquiv`'s
`cdtList` view, absent at `Z = Unit`). `capRevokeB` is `capRevokeF` with the child chosen by the fixed function `π` of the descendant set (a legal choice: `π_mem`) and no
checking branch of the preemption point; its outcomes are outcomes of the real `cap_revoke` over `capDeleteGA` (`capRevokeB_sub`). **The covered executions are those that make
these two choices**; the descendants themselves are the same in both runs (`descendants_agree`: they are the subject's, hence observed).

Premises: `RdCtx` of `ConfInvRecDel` ([W] `FinOk`/`FinStable`/`fc`/`empty`, [P] `silc`). No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.ConfDerive

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

section generic
variable {ι σ α : Type}

/-- Unary induction on a least fixed point. -/
theorem lfp_induct_A (F : (ι → NonDet σ α) → ι → NonDet σ α) (P : ι → σ → α × σ → Prop)
    (hstep : ∀ i s y, y ∈ (F (fun i' s' => ({z | P i' s' z}, True)) i s).1 → P i s y) {i : ι} {s : σ} {y : α × σ}
    (hy : y ∈ (NonDet.lfp F i s).1) : P i s y :=
  (lfp_le_prefixedA F (fun i' s' => ({z | P i' s' z}, True)) (fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩) i s).1 hy

/-- Relational induction on a least fixed point of a monotone functional. -/
theorem lfp_rel_induct (F : (ι → NonDet σ α) → ι → NonDet σ α)
    (hm : ∀ f g : ι → NonDet σ α, (∀ i s, f i s ≤ g i s) → ∀ i s, F f i s ≤ F g i s)
    (R : ι → σ → σ → Prop) (Q : ι → α × σ → α × σ → Prop)
    (step : ∀ i s t, R i s t → ∀ x y,
      x ∈ (F (fun i' s' => ({z | ∀ t', R i' s' t' → ∀ y', y' ∈ (NonDet.lfp F i' t').1 → Q i' z y'}, True)) i s).1 →
      y ∈ (F (NonDet.lfp F) i t).1 → Q i x y)
    {i : ι} {s t : σ} (hR : R i s t) {x y : α × σ} (hx : x ∈ (NonDet.lfp F i s).1) (hy : y ∈ (NonDet.lfp F i t).1) : Q i x y := by
  have := lfp_induct_A F (fun i s x => ∀ t, R i s t → ∀ y, y ∈ (NonDet.lfp F i t).1 → Q i x y)
    (fun i s y h t hR y' hy' => step i s t hR y y' h ((lfp_unfold_A F hm i t).1 hy')) hx t hR y hy
  exact this

end generic

/-- A selector of the descendant to delete: any function of the descendant set that picks a member (a legal choice of `selectExt`). -/
def IsPick (π : Set CslotPtr → CslotPtr) : Prop := ∀ D : Set CslotPtr, D ≠ ∅ → π D ∈ D

/-- `capRevokeF` over the preemption-free deletion, with the fixed choice of child and no checking branch (module docstring). -/
def capRevokeFB (Fn : FinFnA) (π : Set CslotPtr → CslotPtr) (capRevoke : CslotPtr → PMonad Unit Unit) (slot : CslotPtr) : PMonad Unit Unit := do
  let cap ← withoutPreemption <| getCap slot
  let cdt ← withoutPreemption <| NonDet.gets fun s : State Unit => s.cdt
  let descendants ← NonDetE.returnOk (descendantsOf slot cdt)
  NonDetE.whenE (cap ≠ .nullCap ∧ descendants ≠ ∅) (do
    let child ← NonDetE.returnOk (π descendants)
    let cap ← withoutPreemption <| getCap child
    NonDetE.assertE (cap ≠ .nullCap)
    capDeleteB Fn child
    NonDetE.returnOk ()
    capRevoke slot)

/-- `cap_revoke` of the preemption-free executions. -/
def capRevokeB (Fn : FinFnA) (π : Set CslotPtr → CslotPtr) : CslotPtr → PMonad Unit Unit :=
  NonDet.lfp (σ := State Unit) (α := Except Unit Unit) fun r c => capRevokeFB Fn π r c

/-- The preemption-free `rec_del` is below the real one (with the failure component). -/
theorem recDelB_le_GA (Fn : FinFnA) (c : RecDelCall) (σ : State Unit) : (recDelB Fn c).run σ ≤ (recDelGA Fn c).run σ := by
  have hmF : ∀ f g : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)), (∀ i s, f i s ≤ g i s) →
      ∀ i s, RDFGA Fn f i s ≤ RDFGA Fn g i s := fun f g hfg i s => recDelFGA_mono Fn hfg i s
  have hf : ∀ k t, RDFB Fn (NonDet.lfp (RDFGA Fn)) k t ≤ NonDet.lfp (RDFGA Fn) k t :=
    fun k t => (recDelFB_le Fn _ k t).trans (lfp_prefixed_A (RDFGA Fn) hmF k t)
  exact lfp_le_prefixedA (RDFB Fn) (NonDet.lfp (RDFGA Fn)) hf c σ

theorem capDeleteB_le (Fn : FinFnA) (slot : CslotPtr) : MonoE (capDeleteB Fn slot) (capDeleteGA Fn slot) := by
  unfold capDeleteB capDeleteGA
  exact MonoE.bind (fun s => recDelB_le_GA Fn _ s) fun _ => MonoE.refl _

/-- `capRevokeFB` is monotone in its recursion argument. -/
theorem capRevokeFB_mono (Fn : FinFnA) (π : Set CslotPtr → CslotPtr) {r r' : CslotPtr → NonDet (State Unit) (Except Unit Unit)} (h : ∀ c s, r c s ≤ r' c s) (slot : CslotPtr) :
    MonoE (capRevokeFB Fn π r slot) (capRevokeFB Fn π r' slot) := by
  have hr : ∀ c', MonoE (r c' : NonDetE (State Unit) Unit Unit) (r' c') := fun c' s => h c' s
  unfold capRevokeFB
  refine MonoE.bind (MonoE.refl _) fun cap => ?_
  refine MonoE.bind (MonoE.refl _) fun cdt => ?_
  refine MonoE.bind (MonoE.refl _) fun D => ?_
  unfold NonDetE.whenE
  split
  · refine MonoE.bind (MonoE.refl _) fun child => ?_
    refine MonoE.bind (MonoE.refl _) fun c2 => ?_
    refine MonoE.bind (MonoE.refl _) fun _ => ?_
    refine MonoE.bind (MonoE.refl _) fun _ => ?_
    exact MonoE.bind (MonoE.refl _) fun _ => hr _
  · exact MonoE.refl _

/-- The real `cap_revoke` functional over `capDeleteGA` is monotone. -/
theorem capRevokeFGA_mono (Fn : FinFnA) {r r' : CslotPtr → NonDet (State Unit) (Except Unit Unit)} (h : ∀ c s, r c s ≤ r' c s) (slot : CslotPtr) :
    MonoE (capRevokeFGA (capDeleteGA Fn) r slot) (capRevokeFGA (capDeleteGA Fn) r' slot) := by
  have hr : ∀ c', MonoE (r c' : NonDetE (State Unit) Unit Unit) (r' c') := fun c' s => h c' s
  unfold capRevokeFGA
  refine MonoE.bind (MonoE.refl _) fun cap => ?_
  refine MonoE.bind (MonoE.refl _) fun cdt => ?_
  refine MonoE.bind (MonoE.refl _) fun D => ?_
  unfold NonDetE.whenE
  split
  · refine MonoE.bind (MonoE.refl _) fun child => ?_
    refine MonoE.bind (MonoE.refl _) fun c2 => ?_
    refine MonoE.bind (MonoE.refl _) fun _ => ?_
    refine MonoE.bind (MonoE.refl _) fun _ => ?_
    exact MonoE.bind (MonoE.refl _) fun _ => hr _
  · exact MonoE.refl _

/-- The preemption-free `cap_revoke` functional is below the real one. -/
theorem capRevokeFB_le (Fn : FinFnA) (π : Set CslotPtr → CslotPtr) (hπ : IsPick π) (r : CslotPtr → NonDet (State Unit) (Except Unit Unit)) (slot : CslotPtr) :
    MonoE (capRevokeFB Fn π r slot) (capRevokeFGA (capDeleteGA Fn) r slot) := by
  unfold capRevokeFB capRevokeFGA
  refine MonoE.bind (MonoE.refl _) fun cap => ?_
  refine MonoE.bind (MonoE.refl _) fun cdt => ?_
  refine MonoE.bind (MonoE.refl _) fun D => ?_
  unfold NonDetE.whenE
  split
  · rename_i hP
    refine MonoE.bind ?_ fun child => ?_
    · intro s
      refine ⟨fun z hz => ?_, fun h => h.elim⟩
      have e : z = (.ok (π D), s) := hz
      subst e
      exact mem_liftED (selectExt_memA _ (hπ D hP.2) s)
    refine MonoE.bind (MonoE.refl _) fun c2 => ?_
    refine MonoE.bind (MonoE.refl _) fun _ => ?_
    refine MonoE.bind (capDeleteB_le Fn child) fun _ => ?_
    refine MonoE.bind ?_ fun _ => MonoE.refl _
    intro s
    refine ⟨fun z hz => ?_, fun h => h.elim⟩
    have e : z = (.ok (), s) := hz
    subst e
    exact pp_okA s
  · exact MonoE.refl _

theorem capRevokeFB_monoF (Fn : FinFnA) (π : Set CslotPtr → CslotPtr) : ∀ f g : CslotPtr → NonDet (State Unit) (Except Unit Unit), (∀ i s, f i s ≤ g i s) →
    ∀ i s, capRevokeFB Fn π f i s ≤ capRevokeFB Fn π g i s := fun f g hfg i s => capRevokeFB_mono Fn π hfg i s

/-- **The preemption-free `cap_revoke` is a sub-semantics of the real one.** -/
theorem capRevokeB_sub {Fn : FinFnA} {π : Set CslotPtr → CslotPtr} (hπ : IsPick π) {slot : CslotPtr} {σ : State Unit} {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((capRevokeB Fn π slot).run σ).1) : y ∈ ((capRevokeGA (capDeleteGA Fn) slot).run σ).1 := by
  have hmF : ∀ f g : CslotPtr → NonDet (State Unit) (Except Unit Unit), (∀ i s, f i s ≤ g i s) →
      ∀ i s, capRevokeFGA (capDeleteGA Fn) f i s ≤ capRevokeFGA (capDeleteGA Fn) g i s :=
    fun f g hfg i s => capRevokeFGA_mono Fn hfg i s
  have hf : ∀ k t, capRevokeFB Fn π (NonDet.lfp (fun r c => capRevokeFGA (capDeleteGA Fn) r c)) k t ≤
      NonDet.lfp (fun r c => capRevokeFGA (capDeleteGA Fn) r c) k t :=
    fun k t => (capRevokeFB_le Fn π hπ _ k t).trans (lfp_prefixed_A (fun r c => capRevokeFGA (capDeleteGA Fn) r c) hmF k t)
  exact (lfp_le_prefixedA (fun r c => capRevokeFB Fn π r c) (NonDet.lfp (fun r c => capRevokeFGA (capDeleteGA Fn) r c)) hf slot σ).1 hy

/-- The relation between the two runs' start states. -/
structure RvR (aag : PASA L) (l : L) (K : State Unit → Prop) (slot : CslotPtr) (s t : State Unit) : Prop where
  rd : ReadsEquiv aag s t
  af : AffectsEquiv aag l s t
  ps : PasRefined aag s
  pt : PasRefined aag t
  ks : K s
  kt : K t
  pre : aag.objAbs slot.1 = aag.subject

/-- The relation between the two runs' outcomes. -/
def RvQ (aag : PASA L) (l : L) : CslotPtr → Except Unit Unit × State Unit → Except Unit Unit × State Unit → Prop :=
  fun _ x y => x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **The descendants of a slot of the subject's objects are the same in both runs.** -/
theorem descendants_agree {aag : PASA L} {s t : State Unit} (hI : ReadsEquiv aag s t) (ps : PasRefined aag s) (pt : PasRefined aag t)
    {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) : descendantsOf slot s.cdt = descendantsOf slot t.cdt := by
  ext q
  constructor
  · intro h
    have h' : Relation.TransGen (fun a b => s.cdt b = some a) slot q := h
    show Relation.TransGen (fun a b => t.cdt b = some a) slot q
    clear h
    induction h' with
    | single h1 =>
      have hco := cdt_child_owned ps h1 hown
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .single (by rw [← e]; exact h1)
    | @tail b c hprev h1 ih =>
      have hb : aag.objAbs b.1 = aag.subject := ps.descendant_owned hprev hown
      have hco := cdt_child_owned ps h1 hb
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .tail ih (by rw [← e]; exact h1)
  · intro h
    have h' : Relation.TransGen (fun a b => t.cdt b = some a) slot q := h
    show Relation.TransGen (fun a b => s.cdt b = some a) slot q
    clear h
    induction h' with
    | single h1 =>
      have hco := cdt_child_owned pt h1 hown
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .single (by rw [e]; exact h1)
    | @tail b c hprev h1 ih =>
      have hb : aag.objAbs b.1 = aag.subject := pt.descendant_owned hprev hown
      have hco := cdt_child_owned pt h1 hb
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .tail ih (by rw [e]; exact h1)

/-- **One step of `cap_revoke` (preemption-free, fixed child), two runs.** -/
theorem capRevokeB_step {aag : PASA L} {l : L} {K : State Unit → Prop} {Fn : FinFnA} {π : Set CslotPtr → CslotPtr} (hπ : IsPick π)
    (ctx : RdCtx aag l K Fn) :
    ∀ slot s t, RvR aag l K slot s t → ∀ x y,
      x ∈ ((capRevokeFB Fn π (fun c' s' => ({z | ∀ t', RvR aag l K c' s' t' → ∀ y', y' ∈ ((capRevokeB Fn π c').run t').1 →
        RvQ aag l c' z y'}, True)) slot).run s).1 →
      y ∈ ((capRevokeFB Fn π (capRevokeB Fn π) slot).run t).1 → RvQ aag l slot x y := by
  intro slot s t R x y hx hy
  have hown := R.pre
  have hsl : aag.canRead slot.1 := canRead_of_owned hown
  unfold capRevokeFB withoutPreemption at hx hy
  rcases bindE_mem hx with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  rcases bindE_mem hy with ⟨capt, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (liftE_err g1).elim
  obtain ⟨hcapeq, hs1, ht1⟩ := getCap_pair R.rd R.af hsl (liftE_okU h1) (liftE_okU g1)
  dsimp only at hcapeq hs1 ht1
  subst hcapeq
  obtain rfl : s = s1 := hs1.symm
  obtain rfl : t = t1 := ht1.symm
  rcases bindE_mem hx1 with ⟨cdt, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
  swap
  · exact (liftE_err h2).elim
  rcases bindE_mem hy1 with ⟨cdtt, t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
  swap
  · exact (liftE_err g2).elim
  have e2 : (cdt, s2) = (s.cdt, s) := liftE_okU h2
  have e2' : (cdtt, t2) = (t.cdt, t) := liftE_okU g2
  obtain ⟨rfl, es2⟩ := Prod.mk.inj e2
  obtain ⟨rfl, et2⟩ := Prod.mk.inj e2'
  obtain rfl : s = s2 := es2.symm
  obtain rfl : t = t2 := et2.symm
  rcases bindE_mem hx2 with ⟨D, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
  swap
  · cases (Prod.mk.inj (returnOkE_mem h3)).1
  rcases bindE_mem hy2 with ⟨Dt, t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
  swap
  · cases (Prod.mk.inj (returnOkE_mem g3)).1
  obtain ⟨rfl, es3⟩ := returnOk_run h3
  obtain ⟨rfl, et3⟩ := returnOk_run g3
  obtain rfl : s = s3 := es3.symm
  obtain rfl : t = t3 := et3.symm
  have hD : descendantsOf slot s.cdt = descendantsOf slot t.cdt := descendants_agree R.rd R.ps R.pt hown
  unfold NonDetE.whenE at hx3 hy3
  by_cases hP : cap ≠ .nullCap ∧ descendantsOf slot s.cdt ≠ ∅
  · have hP' : cap ≠ .nullCap ∧ descendantsOf slot t.cdt ≠ ∅ := by rw [← hD]; exact hP
    rw [if_pos hP] at hx3
    rw [if_pos hP'] at hy3
    have hmem : π (descendantsOf slot s.cdt) ∈ descendantsOf slot s.cdt := hπ _ hP.2
    have hchown : aag.objAbs (π (descendantsOf slot s.cdt)).1 = aag.subject := R.ps.descendant_owned hmem hown
    have hchild : π (descendantsOf slot t.cdt) = π (descendantsOf slot s.cdt) := by rw [hD]
    rw [hchild] at hy3
    rcases bindE_mem hx3 with ⟨ch, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · cases (Prod.mk.inj (returnOkE_mem h4)).1
    rcases bindE_mem hy3 with ⟨cht, t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · cases (Prod.mk.inj (returnOkE_mem g4)).1
    obtain ⟨rfl, es4⟩ := returnOk_run h4
    obtain ⟨rfl, et4⟩ := returnOk_run g4
    obtain rfl : s = s4 := es4.symm
    obtain rfl : t = t4 := et4.symm
    rcases bindE_mem hx4 with ⟨cp, s5, h5, hx5⟩ | ⟨e, s5, h5, -⟩
    swap
    · exact (liftE_err h5).elim
    rcases bindE_mem hy4 with ⟨cpt, t5, g5, hy5⟩ | ⟨e, t5, g5, -⟩
    swap
    · exact (liftE_err g5).elim
    obtain ⟨hcp, hs5, ht5⟩ := getCap_pair R.rd R.af (canRead_of_owned hchown) (liftE_okU h5) (liftE_okU g5)
    dsimp only at hcp hs5 ht5
    subst hcp
    obtain rfl : s = s5 := hs5.symm
    obtain rfl : t = t5 := ht5.symm
    rcases bindE_mem hx5 with ⟨u6, s6, h6, hx6⟩ | ⟨e, s6, h6, -⟩
    swap
    · unfold NonDetE.assertE at h6; exact (liftE_err h6).elim
    rcases bindE_mem hy5 with ⟨u6', t6, g6, hy6⟩ | ⟨e, t6, g6, -⟩
    swap
    · unfold NonDetE.assertE at g6; exact (liftE_err g6).elim
    obtain ⟨-, es6⟩ := assertE_ok h6
    obtain ⟨-, et6⟩ := assertE_ok g6
    obtain rfl : s = s6 := es6.symm
    obtain rfl : t = t6 := et6.symm
    have hdel : RdR aag l K (.cTEDeleteCall (π (descendantsOf slot s.cdt)) true) s t :=
      { rd := R.rd, af := R.af, ps := R.ps, pt := R.pt, ks := R.ks, kt := R.kt, pre := hchown }
    rcases bindE_mem hx6 with ⟨u7, s7, h7, hx7⟩ | ⟨e, s7, h7, rfl⟩
    · rcases bindE_mem hy6 with ⟨u7', t7, g7, hy7⟩ | ⟨e', t7, g7, rfl⟩
      · obtain ⟨hv, hI7, hA7⟩ := capDeleteB_rr ctx hdel h7 g7
        obtain ⟨-, P7, K7⟩ := capDelete_fin ctx.fin ctx.stable R.ps R.ks hchown (capDeleteB_sub h7)
        obtain ⟨-, P7', K7'⟩ := capDelete_fin ctx.fin ctx.stable R.pt R.kt hchown (capDeleteB_sub g7)
        rcases bindE_mem hx7 with ⟨u8, s8, h8, hx8⟩ | ⟨e, s8, h8, -⟩
        swap
        · cases (Prod.mk.inj (returnOkE_mem h8)).1
        rcases bindE_mem hy7 with ⟨u8', t8, g8, hy8⟩ | ⟨e, t8, g8, -⟩
        swap
        · cases (Prod.mk.inj (returnOkE_mem g8)).1
        have es8 : s8 = s7 := (Prod.mk.inj (returnOkE_mem h8)).2
        have et8 : t8 = t7 := (Prod.mk.inj (returnOkE_mem g8)).2
        rw [es8] at hx8
        rw [et8] at hy8
        have R8 : RvR aag l K slot s7 t7 :=
          { rd := hI7, af := hA7, ps := P7, pt := P7', ks := K7, kt := K7', pre := hown }
        exact hx8 t7 R8 y hy8
      · have hv := (capDeleteB_rr ctx hdel h7 g7).1
        cases hv
    · rcases bindE_mem hy6 with ⟨u7', t7, g7, hy7⟩ | ⟨e', t7, g7, rfl⟩
      · have hv := (capDeleteB_rr ctx hdel h7 g7).1
        cases hv
      · obtain ⟨hv, hI7, hA7⟩ := capDeleteB_rr ctx hdel h7 g7
        exact ⟨by cases e; cases e'; rfl, hI7, hA7⟩
  · have hP' : ¬ (cap ≠ .nullCap ∧ descendantsOf slot t.cdt ≠ ∅) := by rw [← hD]; exact hP
    rw [if_neg hP] at hx3
    rw [if_neg hP'] at hy3
    have ex := returnOkE_mem hx3
    have ey := returnOkE_mem hy3
    subst ex ey
    exact ⟨rfl, R.rd, R.af⟩

/-- **`cap_revoke` respects the equivalence** (l4v `cap_revoke_reads_respects`), for the executions of the module docstring. -/
theorem capRevokeB_rr {aag : PASA L} {l : L} {K : State Unit → Prop} {Fn : FinFnA} {π : Set CslotPtr → CslotPtr} (hπ : IsPick π)
    (ctx : RdCtx aag l K Fn) {slot : CslotPtr} {s t : State Unit}
    (R : RvR aag l K slot s t) {x y : Except Unit Unit × State Unit} (hx : x ∈ ((capRevokeB Fn π slot).run s).1)
    (hy : y ∈ ((capRevokeB Fn π slot).run t).1) : RvQ aag l slot x y :=
  lfp_rel_induct (fun r c => capRevokeFB Fn π r c) (capRevokeFB_monoF Fn π) (RvR aag l K) (RvQ aag l) (capRevokeB_step hπ ctx) R hx hy

end

end Fl4ProofsA64.P4
