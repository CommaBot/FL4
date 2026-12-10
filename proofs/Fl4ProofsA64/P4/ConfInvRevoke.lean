/-
P4 (DESIGN.md §9), confidentiality **C4, `cap_revoke` reads_respects** (the real `cap_revoke`, at `Z = DetExt`; l4v `cap_revoke_reads_respects`).

`cap_revoke` selects the next descendant with `selectExt (nextRevokeCap slot) descendants`, which at `Z = DetExt` is deterministic: the head of the child list of `slot` (`cdtList`). The slot is the
subject's, so its child list is observed (`ReadsEquiv.cdtList`) and both runs delete the same child (`selectExt_det`); the descendants themselves are the same in both runs (`descendants_agree`: they are the
subject's, hence observed). The recursion is `rv_rel_induct` (relational induction); the deletion is `capDelete_rr`, the preemption point `preemptionPoint_rr`.

Premises: `RdCtx` of `ConfInvRecDel` ([W] unary AC invariants at `DetExt`, [W] `fc`, [P] `silc`, [P] `curSc`). No sub-semantics, no `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvRecDel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `cap_delete` keeps `PasRefined` and `K` (from `ctx.good` of the `rec_del` call it makes). -/
theorem capDelete_good {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) {slot : CslotPtr} {σ s' : State DetExt} {u : Unit}
    (hp : PasRefined aag σ) (hk : K σ) (hown : aag.objAbs slot.1 = aag.subject)
    (h : (Except.ok u, s') ∈ ((capDelete slot).run σ).1) : PasRefined aag s' ∧ K s' := by
  unfold capDelete at h
  rcases bindE_mem h with ⟨v, s1, h1, hx1⟩ | ⟨e, s1, h1, he⟩
  · have ex := returnOkE_mem hx1
    have es := (Prod.mk.inj ex).2
    rw [es]
    exact (ctx.good _ _ _ h1 hp hk hown).1
  · cases (Prod.mk.inj he).1

/-- A descendant of a slot of the subject's objects is in the subject's objects. -/
theorem PasRefined.descendant_ownedD {L : Type} {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) {p q : CslotPtr}
    (h : q ∈ descendantsOf p σ.cdt) (hown : aag.objAbs p.1 = aag.subject) : aag.objAbs q.1 = aag.subject := by
  have h' : Relation.TransGen (fun a b => σ.cdt b = some a) p q := h
  induction h' with
  | single h1 => exact hp.cdt_child_owned h1 hown
  | tail _ h1 ih => exact hp.cdt_child_owned h1 (ih ‹_›)

/-- The relation between the two runs' start states. -/
structure RvR (aag : PASA L) (l : L) (K : State DetExt → Prop) (slot : CslotPtr) (s t : State DetExt) : Prop where
  rd : ReadsEquiv aag s t
  af : AffectsEquiv aag l s t
  ps : PasRefined aag s
  pt : PasRefined aag t
  ks : K s
  kt : K t
  pre : aag.objAbs slot.1 = aag.subject

/-- The relation between the two runs' outcomes. -/
def RvQ (aag : PASA L) (l : L) : CslotPtr → Except Unit Unit × State DetExt → Except Unit Unit × State DetExt → Prop :=
  fun _ x y => x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **The descendants of a slot of the subject's objects are the same in both runs.** -/
theorem descendants_agree {aag : PASA L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (ps : PasRefined aag s) (pt : PasRefined aag t)
    {slot : CslotPtr} (hown : aag.objAbs slot.1 = aag.subject) : descendantsOf slot s.cdt = descendantsOf slot t.cdt := by
  ext q
  constructor
  · intro h
    have h' : Relation.TransGen (fun a b => s.cdt b = some a) slot q := h
    show Relation.TransGen (fun a b => t.cdt b = some a) slot q
    clear h
    induction h' with
    | single h1 =>
      have hco := ps.cdt_child_owned h1 hown
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .single (by rw [← e]; exact h1)
    | @tail b c hprev h1 ih =>
      have hb : aag.objAbs b.1 = aag.subject := PasRefined.descendant_ownedD ps hprev hown
      have hco := ps.cdt_child_owned h1 hb
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .tail ih (by rw [← e]; exact h1)
  · intro h
    have h' : Relation.TransGen (fun a b => t.cdt b = some a) slot q := h
    show Relation.TransGen (fun a b => s.cdt b = some a) slot q
    clear h
    induction h' with
    | single h1 =>
      have hco := pt.cdt_child_owned h1 hown
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .single (by rw [e]; exact h1)
    | @tail b c hprev h1 ih =>
      have hb : aag.objAbs b.1 = aag.subject := PasRefined.descendant_ownedD pt hprev hown
      have hco := pt.cdt_child_owned h1 hb
      have e : s.cdt _ = t.cdt _ := (hI.states _ (canRead_of_owned hco)).cdt _ rfl
      exact .tail ih (by rw [e]; exact h1)

/-- `selectExt (nextRevokeCap slot) D` at `DetExt` is deterministic: the head of the child list. -/
theorem selectExt_det {slot : CslotPtr} {D : Set CslotPtr} {σ : State DetExt} {x : CslotPtr × State DetExt}
    (h : x ∈ ((selectExt (nextRevokeCap slot) D : SMonad DetExt CslotPtr) σ).1) : x.1 = nextRevokeCap slot σ ∧ x.1 ∈ D ∧ x.2 = σ := by
  unfold selectExt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (nextRevokeCap slot σ, σ) := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hm, e3⟩ := hy3
  subst e3
  have e := pure_mem h3
  subst e
  exact ⟨rfl, hm, rfl⟩

/-- **One step of `cap_revoke`, two runs.** -/
theorem capRevoke_step {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) :
    ∀ slot s t, RvR aag l K slot s t → ∀ x y,
      x ∈ ((capRevokeF (fun c' s' => ({z | ∀ t', RvR aag l K c' s' t' → ∀ y', y' ∈ ((capRevoke c').run t').1 →
        RvQ aag l c' z y'}, True)) slot).run s).1 →
      y ∈ ((capRevokeF capRevoke slot).run t).1 → RvQ aag l slot x y := by
  intro slot s t R x y hx hy
  have hown := R.pre
  have hsl : aag.canRead slot.1 := canRead_of_owned hown
  unfold capRevokeF withoutPreemption at hx hy
  rcases bindE_mem hx with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  rcases bindE_mem hy with ⟨capt, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (liftE_err g1).elim
  obtain ⟨hcapeq, hs1, ht1⟩ := getCap_pair R.rd R.af hsl (liftE_okD h1) (liftE_okD g1)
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
  have e2 : (cdt, s2) = (s.cdt, s) := liftE_okD h2
  have e2' : (cdtt, t2) = (t.cdt, t) := liftE_okD g2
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
    rcases bindE_mem hx3 with ⟨ch, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy3 with ⟨cht, t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    obtain ⟨hch, hmem, es4⟩ := selectExt_det (liftE_okD h4)
    obtain ⟨hcht, hmemt, et4⟩ := selectExt_det (liftE_okD g4)
    dsimp only at hch hmem es4 hcht hmemt et4
    have hcl : s.exst.cdtListInternal slot = t.exst.cdtListInternal slot := (R.rd.states _ hsl).cdtList slot rfl
    have hchh : ch = cht := by
      rw [hch, hcht]
      show the (nextChild slot s.exst.cdtListInternal) = the (nextChild slot t.exst.cdtListInternal)
      unfold nextChild
      rw [hcl]
    subst hchh
    have hchown : aag.objAbs ch.1 = aag.subject := PasRefined.descendant_ownedD R.ps hmem hown
    obtain rfl : s = s4 := es4.symm
    obtain rfl : t = t4 := et4.symm
    rcases bindE_mem hx4 with ⟨cp, s5, h5, hx5⟩ | ⟨e, s5, h5, -⟩
    swap
    · exact (liftE_err h5).elim
    rcases bindE_mem hy4 with ⟨cpt, t5, g5, hy5⟩ | ⟨e, t5, g5, -⟩
    swap
    · exact (liftE_err g5).elim
    obtain ⟨hcp, hs5, ht5⟩ := getCap_pair R.rd R.af (canRead_of_owned hchown) (liftE_okD h5) (liftE_okD g5)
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
    have hdel : RdR aag l K (.cTEDeleteCall (ch) true) s t :=
      { rd := R.rd, af := R.af, ps := R.ps, pt := R.pt, ks := R.ks, kt := R.kt, pre := hchown }
    rcases bindE_mem hx6 with ⟨u7, s7, h7, hx7⟩ | ⟨e, s7, h7, rfl⟩
    · rcases bindE_mem hy6 with ⟨u7', t7, g7, hy7⟩ | ⟨e', t7, g7, rfl⟩
      · obtain ⟨hv, hI7, hA7⟩ := capDelete_rr ctx hdel h7 g7
        obtain ⟨P7, K7⟩ := capDelete_good ctx R.ps R.ks hchown h7
        obtain ⟨P7', K7'⟩ := capDelete_good ctx R.pt R.kt hchown g7
        rcases bindE_mem hx7 with ⟨u8, s8, h8, hx8⟩ | ⟨e, s8, h8, rfl⟩
        · rcases bindE_mem hy7 with ⟨u8', t8, g8, hy8⟩ | ⟨e', t8, g8, rfl⟩
          · obtain ⟨-, hI8, hA8⟩ := preemptionPoint_rr aag l hI7 hA7 (ctx.curSc _ K7) h8 g8
            have Pp := ctx.pp _ _ P7 K7 h8
            have Pp' := ctx.pp _ _ P7' K7' g8
            have R8 : RvR aag l K slot s8 t8 :=
              { rd := hI8, af := hA8, ps := Pp.1, pt := Pp'.1, ks := Pp.2, kt := Pp'.2, pre := hown }
            exact hx8 t8 R8 y hy8
          · have hv := (preemptionPoint_rr aag l hI7 hA7 (ctx.curSc _ K7) h8 g8).1
            cases hv
        · rcases bindE_mem hy7 with ⟨u8', t8, g8, hy8⟩ | ⟨e', t8, g8, rfl⟩
          · have hv := (preemptionPoint_rr aag l hI7 hA7 (ctx.curSc _ K7) h8 g8).1
            cases hv
          · obtain ⟨-, hI8, hA8⟩ := preemptionPoint_rr aag l hI7 hA7 (ctx.curSc _ K7) h8 g8
            exact ⟨by cases e; cases e'; rfl, hI8, hA8⟩
      · have hv := (capDelete_rr ctx hdel h7 g7).1
        cases hv
    · rcases bindE_mem hy6 with ⟨u7', t7, g7, hy7⟩ | ⟨e', t7, g7, rfl⟩
      · have hv := (capDelete_rr ctx hdel h7 g7).1
        cases hv
      · obtain ⟨hv, hI7, hA7⟩ := capDelete_rr ctx hdel h7 g7
        exact ⟨by cases e; cases e'; rfl, hI7, hA7⟩
  · have hP' : ¬ (cap ≠ .nullCap ∧ descendantsOf slot t.cdt ≠ ∅) := by rw [← hD]; exact hP
    rw [if_neg hP] at hx3
    rw [if_neg hP'] at hy3
    have ex := returnOkE_mem hx3
    have ey := returnOkE_mem hy3
    subst ex ey
    exact ⟨rfl, R.rd, R.af⟩

/-- **`cap_revoke` respects the equivalence** (l4v `cap_revoke_reads_respects`). -/
theorem capRevoke_rr {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) {slot : CslotPtr} {s t : State DetExt}
    (R : RvR aag l K slot s t) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((capRevoke slot).run s).1)
    (hy : y ∈ ((capRevoke slot).run t).1) : RvQ aag l slot x y :=
  rv_rel_induct (RvR aag l K) (RvQ aag l) (capRevoke_step ctx) R hx hy

end

end Fl4ProofsA64.P4
