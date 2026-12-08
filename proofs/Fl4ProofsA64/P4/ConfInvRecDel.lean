/-
P4 (DESIGN.md §9), confidentiality **C4, `rec_del` / `cap_delete` / `finalise_slot` reads_respects** (preemption-free executions, `ConfInvRdLfp`).

The relational induction `rdB_rel_induct2` (unary `RdGood` of `AcFinRec` carried along) over the three calls of `rec_del`:
* `cTEDeleteCall`: the finalise-slot sub-call, then `emptySlot` under the same flag in both runs;
* `finaliseSlotCall`: `getCap` at an observed (owned) slot, finality (`isFinalCap_agree`, `[P] FinalObs`), the finaliser, then the zombie bookkeeping;
* `reduceZombieCall`: `capSwapForDelete` (`capSwap_rr`) or the recursive `cTEDeleteCall` on the zombie's last slot.

**Named premises** (`RdCtx`): `[W]` `FinOk`/`FinStable` (the unary loop invariants of `AcFinRec`, discharged for `fl4FinaliseCap` there), `[W] fc` (the finaliser respects the
equivalence: its final-cap arms are the scheduler loops and the arch arms), `[W] empty` (`emptySlot` with an IRQ-handler or arch cleanup cap), `[P]` `silc` (finality is observed,
`FinalObs`, in every state of the loop). Declared limit: the covered executions never take the checking branch of a preemption point (`ConfInvRdLfp`).
-/
import Fl4ProofsA64.P4.ConfInvRdLfp
import Fl4ProofsA64.P4.ConfInvDelOne
import Fl4ProofsA64.P4.AcFinRec
import Fl4ProofsA64.P4.AcConf
import Fl4ProofsA64.P4.ConfResolve

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem CdtSame.ofPas {aag : PASA L} {σ : State Unit} (hp : PasRefined aag σ) (hn : PolicyWfNI aag) (slot : CslotPtr) : CdtSame aag σ slot :=
  fun _ hx => (cdt_same_label hp hn hx).symm

/-- The premises of the `rec_del` theorem (module docstring). -/
structure RdCtx (aag : PASA L) (l : L) (K : State Unit → Prop) (Fn : FinFnA) : Prop where
  wf : PolicyWfNI aag
  fin : FinOk aag K Fn
  stable : FinStable aag K
  silc : ∀ σ q cap, K σ → capsOfState σ q = some cap → aag.canRead q.1 → FinalObs aag σ cap
  fc : ∀ (s t : State Unit) (cap : Cap) (fin : Bool) (slot : CslotPtr), ReadsEquiv aag s t → AffectsEquiv aag l s t → PasRefined aag s →
    PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ (Fn cap fin s).1, ∀ y ∈ (Fn cap fin t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2
  empty : ∀ (s t : State Unit) (slot : CslotPtr) (cl : Cap), ReadsEquiv aag s t → AffectsEquiv aag l s t → aag.canRead slot.1 →
    CdtSame aag s slot → CdtSame aag t slot → CleanupOk aag cl →
    ∀ x ∈ ((emptySlot slot cl : SMonad Unit Unit) s).1, ∀ y ∈ ((emptySlot slot cl : SMonad Unit Unit) t).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- The relation between the two runs' start states. -/
structure RdR (aag : PASA L) (l : L) (K : State Unit → Prop) (c : RecDelCall) (s t : State Unit) : Prop where
  rd : ReadsEquiv aag s t
  af : AffectsEquiv aag l s t
  ps : PasRefined aag s
  pt : PasRefined aag t
  ks : K s
  kt : K t
  pre : RdPre aag c

/-- The relation between the two runs' outcomes. -/
def RdQ (aag : PASA L) (l : L) : RecDelCall → Except Unit (Bool × Cap) × State Unit → Except Unit (Bool × Cap) × State Unit → Prop :=
  fun _ x y => x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- Relational induction on the preemption-free `rec_del`, with the unary invariant `G` carried along. -/
theorem rdB_rel_induct2 {Fn : FinFnA} (G : RecDelCall → State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (R : RecDelCall → State Unit → State Unit → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (stepG : ∀ c σ y, y ∈ ((recDelFB Fn (fun c' σ' => ({z | G c' σ' z}, True)) c).run σ).1 → G c σ y)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelFB Fn (fun c' s' => ({z | G c' s' z ∧ ∀ t', R c' s' t' → ∀ y', RDB Fn c' t' y' → Q c' z y'}, True)) c).run s).1 →
      y ∈ ((recDelFB Fn (recDelB Fn) c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State Unit} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State Unit}
    (hx : RDB Fn c s x) (hy : RDB Fn c t y) : Q c x y := by
  have := rdB_induct (Fn := Fn) (fun c s x => G c s x ∧ ∀ t, R c s t → ∀ y, RDB Fn c t y → Q c x y)
    (fun c σ y h => by
      have hG : G c σ y := by
        refine stepG c σ y ?_
        have hmono : ∀ c' s', ({z | G c' s' z ∧ ∀ t', R c' s' t' → ∀ y', RDB Fn c' t' y' → Q c' z y'}, True) ≤
            (({z | G c' s' z}, True) : Set (Except Unit (Bool × Cap) × State Unit) × Prop) :=
          fun c' s' => ⟨fun z hz => hz.1, fun h => h⟩
        exact (recDelFB_mono Fn (r := fun c' s' => ({z | G c' s' z ∧ ∀ t', R c' s' t' → ∀ y', RDB Fn c' t' y' → Q c' z y'}, True))
          (r' := fun c' s' => ({z | G c' s' z}, True)) hmono c σ).1 h
      exact ⟨hG, fun t hR y' hy' => step c σ t hR y y' h (rdB_unfold hy')⟩) hx
  exact this.2 t hR y hy

/-- `getCap` at an observed slot: the same cap, the state unchanged. -/
theorem getCap_pair {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) {x y : Cap × State Unit} (hx : x ∈ ((getCap slot : SMonad Unit Cap) s).1)
    (hy : y ∈ ((getCap slot : SMonad Unit Cap) t).1) : x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨c1, e1⟩ := getCap_memC hx
  obtain ⟨c2, e2⟩ := getCap_memC hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  rw [hcaps] at c1
  exact ⟨Option.some.inj (c1.symm.trans c2), e1, e2⟩

theorem liftE_ok {ε α : Type} {σ : State Unit} {m : SMonad Unit α} {a : α} {s' : State Unit}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State Unit) ε α) σ).1) : (a, s') ∈ (m σ).1 := by
  obtain ⟨a', s'', h', e⟩ := liftE_mem h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := Except.ok.inj e1
  subst this; subst e2
  exact h'

theorem liftE_err {ε α : Type} {σ : State Unit} {m : SMonad Unit α} {e : ε} {s' : State Unit}
    (h : (Except.error e, s') ∈ ((NonDetE.liftE m : NonDetE (State Unit) ε α) σ).1) : False := by
  obtain ⟨a', s'', h', e'⟩ := liftE_mem h
  cases (Prod.mk.inj e').1

/-- A unary `RdGood` of a preemption-free outcome (`AcFinRec`). -/
theorem rdB_good {aag : PASA L} {K : State Unit → Prop} {Fn : FinFnA} (hF : FinOk aag K Fn) (hS : FinStable aag K) {c : RecDelCall}
    {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDB Fn c σ y) : RdGood aag K c σ y :=
  recDel_fin hF hS (rdB_sub hy)

/-- The unary step for the preemption-free functional (`recDel_step` through `recDelFB_le`). -/
theorem rdB_stepG {aag : PASA L} {K : State Unit → Prop} {Fn : FinFnA} (hF : FinOk aag K Fn) (hS : FinStable aag K) (c : RecDelCall)
    (σ : State Unit) (y : Except Unit (Bool × Cap) × State Unit)
    (h : y ∈ ((recDelFB Fn (fun c' σ' => ({z | RdGood aag K c' σ' z}, True)) c).run σ).1) : RdGood aag K c σ y :=
  recDel_step hF hS c σ y ((recDelFB_le Fn _ c σ).1 h)

theorem liftE_fail {ε α : Type} {σ : State Unit} {x : Except ε α × State Unit}
    (h : x ∈ ((NonDetE.liftE NonDet.fail : NonDetE (State Unit) ε α) σ).1) : False := by
  obtain ⟨a, s', ha, -⟩ := liftE_mem h
  simp [NonDet.fail] at ha

theorem returnOk_run {ε α : Type} {σ s1 : State Unit} {a b : α}
    (h : (Except.ok a, s1) ∈ ((NonDetE.returnOk b : NonDetE (State Unit) ε α) σ).1) : a = b ∧ s1 = σ := by
  have := returnOkE_mem h
  exact ⟨Except.ok.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem assertE_ok {ε : Type} {P : Prop} {σ s' : State Unit} {u : Unit}
    (h : (Except.ok u, s') ∈ ((NonDetE.assertE P : NonDetE (State Unit) ε Unit) σ).1) : P ∧ s' = σ := by
  unfold NonDetE.assertE at h
  obtain ⟨hP, e⟩ := liftE_ok h
  exact ⟨hP, (Prod.mk.inj e).2⟩

/-- `capSwapForDelete` of two observed slots of one label. -/
theorem capSwapForDelete_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {s1 s2 : CslotPtr} (h1 : aag.canRead s1.1) (h2 : aag.canRead s2.1) (hlab : aag.objAbs s1.1 = aag.objAbs s2.1)
    {x y : Unit × State Unit} (hx : x ∈ ((capSwapForDelete s1 s2 : SMonad Unit Unit) s).1)
    (hy : y ∈ ((capSwapForDelete s1 s2 : SMonad Unit Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold capSwapForDelete at hx hy
  rcases when_memS hx with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS hy with ⟨hc', hm'⟩ | ⟨hc', e'⟩
  · obtain ⟨⟨c1, a1⟩, w1, v1⟩ := bind_mem hm
    obtain ⟨⟨c1', a1'⟩, w1', v1'⟩ := bind_mem hm'
    obtain ⟨hc1, ha1, ha1'⟩ := getCap_pair hI hA h1 w1 w1'
    dsimp only at hc1 ha1 ha1'
    subst hc1 ha1 ha1'
    obtain ⟨⟨c2, a2⟩, w2, v2⟩ := bind_mem v1
    obtain ⟨⟨c2', a2'⟩, w2', v2'⟩ := bind_mem v1'
    obtain ⟨hc2, ha2, ha2'⟩ := getCap_pair hI hA h2 w2 w2'
    dsimp only at hc2 ha2 ha2'
    subst hc2 ha2 ha2'
    exact capSwap_rr aag l hI hA h1 h2 hlab v2 v2'
  · exact absurd hc hc'
  · exact absurd hc' hc
  · have e1 : x = ((), s) := e
    have e2 : y = ((), t) := e'
    rw [e1, e2]; exact ⟨hI, hA⟩

/-- The sub-call relation: the same start states, the arguments of the sub-call. -/
theorem RdR.withPre {aag : PASA L} {l : L} {K : State Unit → Prop} {c : RecDelCall} {s t : State Unit} (R : RdR aag l K c s t) (c' : RecDelCall)
    (h : RdPre aag c') : RdR aag l K c' s t := { rd := R.rd, af := R.af, ps := R.ps, pt := R.pt, ks := R.ks, kt := R.kt, pre := h }

/-- **One step of `rec_del` (preemption-free), two runs.** -/
theorem recDelB_step {aag : PASA L} {l : L} {K : State Unit → Prop} {Fn : FinFnA} (ctx : RdCtx aag l K Fn) :
    ∀ c s t, RdR aag l K c s t → ∀ x y,
      x ∈ ((recDelFB Fn (fun c' s' => ({z | RdGood aag K c' s' z ∧ ∀ t', RdR aag l K c' s' t' → ∀ y', RDB Fn c' t' y' →
        RdQ aag l c' z y'}, True)) c).run s).1 →
      y ∈ ((recDelFB Fn (recDelB Fn) c).run t).1 → RdQ aag l c x y := by
  intro c s t R x y hx hy
  cases c with
  | cTEDeleteCall slot exposed =>
    have hown : aag.objAbs slot.1 = aag.subject := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    have Rf := R.withPre (.finaliseSlotCall slot exposed) hown
    unfold recDelFB at hx hy
    rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
    · rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
      · obtain ⟨hG1, hrel⟩ := h1
        obtain ⟨hv, hI1, hA1⟩ := hrel t Rf (.ok b, t1) g1
        have hab : a = b := Except.ok.inj hv
        subst hab
        obtain ⟨success, cl⟩ := a
        obtain ⟨F1, R1⟩ := hG1 R.ps R.ks hown
        obtain ⟨G2, -⟩ := rdB_good ctx.fin ctx.stable g1 R.pt R.kt hown
        have hcl : CleanupOk aag cl := R1
        have hcs : CdtSame aag s1 slot := CdtSame.ofPas F1.2.1 ctx.wf slot
        have hct : CdtSame aag t1 slot := CdtSame.ofPas G2.2.1 ctx.wf slot
        simp only [withoutPreemption] at hx1 hy1
        rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
        swap
        · exact (liftE_err h2).elim
        rcases bindE_mem hy1 with ⟨u', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
        swap
        · exact (liftE_err g2).elim
        have h2' := liftE_ok h2
        have g2' := liftE_ok g2
        have ex := returnOkE_mem hx2
        have ey := returnOkE_mem hy2
        subst ex ey
        refine ⟨rfl, ?_⟩
        rcases when_memS h2' with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS g2' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
        · exact ctx.empty s1 t1 slot cl hI1 hA1 hsl hcs hct hcl _ hm _ hm'
        · exact absurd hc hc'
        · exact absurd hc' hc
        · have e1 : s2 = s1 := (Prod.mk.inj e).2
          have e2 : t2 = t1 := (Prod.mk.inj e').2
          rw [e1, e2]; exact ⟨hI1, hA1⟩
      · obtain ⟨-, hrel⟩ := h1
        have hv := (hrel t Rf (.error e', t1) g1).1
        cases hv
    · obtain ⟨-, hrel⟩ := h1
      rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
      · have hv := (hrel t Rf (.ok b, t1) g1).1
        cases hv
      · exact hrel t Rf (.error e', t1) g1
  | finaliseSlotCall slot exposed =>
    have hown : aag.objAbs slot.1 = aag.subject := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    unfold recDelFB withoutPreemption at hx hy
    rcases bindE_mem hx with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
    swap
    · exact (liftE_err h1).elim
    rcases bindE_mem hy with ⟨capt, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
    swap
    · exact (liftE_err g1).elim
    have h1' := liftE_ok h1
    have g1' := liftE_ok g1
    obtain ⟨hcapeq, hs1, ht1⟩ := getCap_pair R.rd R.af hsl h1' g1'
    obtain ⟨hcap, -⟩ := getCap_memC h1'
    obtain ⟨hcapt, -⟩ := getCap_memC g1'
    have hholder := getCap_holder h1'
    have hholdert := getCap_holder g1'
    dsimp only at hcapeq hs1 ht1 hcap hcapt
    subst hcapeq
    obtain rfl : s = s1 := hs1.symm
    obtain rfl : t = t1 := ht1.symm
    by_cases hnull : cap = .nullCap
    · rw [if_pos hnull] at hx1 hy1
      have ex := returnOkE_mem hx1
      have ey := returnOkE_mem hy1
      subst ex ey
      exact ⟨rfl, R.rd, R.af⟩
    rw [if_neg hnull] at hx1 hy1
    rcases bindE_mem hx1 with ⟨fin, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (liftE_err h2).elim
    rcases bindE_mem hy1 with ⟨fint, t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (liftE_err g2).elim
    have e2 : (fin, s2) = (decide (isFinalCap' cap s), s) := liftE_ok h2
    have e2' : (fint, t2) = (decide (isFinalCap' cap t), t) := liftE_ok g2
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj e2
    obtain ⟨hf1', hf2'⟩ := Prod.mk.inj e2'
    have hag := isFinalCap_agree R.rd R.af cap (ctx.silc s _ cap R.ks hcap hsl) (ctx.silc t _ cap R.kt hcapt hsl)
    have hfin : fin = fint := by rw [hf1, hf1']; exact decide_eq_decide.mpr hag
    obtain rfl : s = s2 := hf2.symm
    obtain rfl : t = t2 := hf2'.symm
    subst hfin
    subst hf1
    rcases bindE_mem hx2 with ⟨res, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
    swap
    · exact (liftE_err h3).elim
    rcases bindE_mem hy2 with ⟨res', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
    swap
    · exact (liftE_err g3).elim
    have h3' := liftE_ok h3
    have g3' := liftE_ok g3
    obtain ⟨hres, hI3, hA3⟩ := ctx.fc s t cap _ slot R.rd R.af R.ps R.pt R.ks R.kt hown hcap _ h3' _ g3'
    dsimp only at hres hI3 hA3
    subst hres
    obtain ⟨rem, cl⟩ := res
    obtain ⟨-, P3, K3, Z3, C3, CL3⟩ := ctx.fin cap s slot R.ps R.ks hholder hcap hown _ h3'
    have hdec : decide (isFinalCap' cap s) = decide (isFinalCap' cap t) := decide_eq_decide.mpr hag
    obtain ⟨-, P3', K3', Z3', C3', CL3'⟩ := ctx.fin cap t slot R.pt R.kt hholdert hcapt hown _ (by rw [← hdec]; exact g3')
    dsimp only at Z3 C3 CL3 Z3' C3' CL3' hx3 hy3
    by_cases hrm : capRemoveable rem slot
    · rw [if_pos hrm] at hx3 hy3
      have ex := returnOkE_mem hx3
      have ey := returnOkE_mem hy3
      subst ex ey
      exact ⟨rfl, hI3, hA3⟩
    rw [if_neg hrm] at hx3 hy3
    by_cases hcy : capCyclicZombie rem slot ∧ ¬ exposed = true
    · rw [if_pos hcy] at hx3 hy3
      rcases bindE_mem hx3 with ⟨u, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
      swap
      · exact (liftE_err h4).elim
      rcases bindE_mem hy3 with ⟨u', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
      swap
      · exact (liftE_err g4).elim
      have ex := returnOkE_mem hx4
      have ey := returnOkE_mem hy4
      subst ex ey
      refine ⟨rfl, ?_⟩
      obtain ⟨p, cref⟩ := slot
      exact setCap_rr aag l hI3 hA3 hsl (liftE_ok h4) (liftE_ok g4)
    rw [if_neg hcy] at hx3 hy3
    rcases bindE_mem hx3 with ⟨u, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy3 with ⟨u', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    have h4' := liftE_ok h4
    have g4' := liftE_ok g4
    obtain ⟨-, P4, -⟩ := setCap_step P3 hown C3 h4'
    obtain ⟨-, P4', -⟩ := setCap_step P3' hown C3' g4'
    have K4 := ctx.stable.setCap _ _ _ _ P3 K3 Z3 hown h4'
    have K4' := ctx.stable.setCap _ _ _ _ P3' K3' Z3' hown g4'
    obtain ⟨hI4, hA4⟩ : ReadsEquiv aag s4 t4 ∧ AffectsEquiv aag l s4 t4 := by
      obtain ⟨p, cref⟩ := slot
      exact setCap_rr aag l hI3 hA3 hsl h4' g4'
    have hz : RdPre aag (.reduceZombieCall rem slot exposed) := ⟨hown, fun p b n e => by subst e; exact C3.zombie_owned P3 hown⟩
    have R4 : RdR aag l K (.reduceZombieCall rem slot exposed) s4 t4 :=
      { rd := hI4, af := hA4, ps := P4, pt := P4', ks := K4, kt := K4', pre := hz }
    rcases bindE_mem hx4 with ⟨v, s5, h5, hx5⟩ | ⟨e, s5, h5, rfl⟩
    · rcases bindE_mem hy4 with ⟨v', t5, g5, hy5⟩ | ⟨e', t5, g5, rfl⟩
      · obtain ⟨hG5, hrel5⟩ := h5
        obtain ⟨hv5, hI5, hA5⟩ := hrel5 t4 R4 (.ok v', t5) g5
        obtain ⟨F5, -⟩ := hG5 P4 K4 hz
        obtain ⟨G5, -⟩ := rdB_good ctx.fin ctx.stable g5 P4' K4' hz
        rcases bindE_mem hx5 with ⟨w, s6, h6, hx6⟩ | ⟨e, s6, h6, -⟩
        swap
        · cases (Prod.mk.inj (returnOkE_mem h6)).1
        rcases bindE_mem hy5 with ⟨w', t6, g6, hy6⟩ | ⟨e, t6, g6, -⟩
        swap
        · cases (Prod.mk.inj (returnOkE_mem g6)).1
        have es6 : s6 = s5 := (Prod.mk.inj (returnOkE_mem h6)).2
        have et6 : t6 = t5 := (Prod.mk.inj (returnOkE_mem g6)).2
        rw [es6] at hx6
        rw [et6] at hy6
        obtain ⟨-, hrel7⟩ := hx6
        have R7 : RdR aag l K (.finaliseSlotCall slot exposed) s5 t5 :=
          { rd := hI5, af := hA5, ps := F5.2.1, pt := G5.2.1, ks := F5.2.2, kt := G5.2.2, pre := hown }
        exact hrel7 t5 R7 y hy6
      · obtain ⟨-, hrel5⟩ := h5
        have hv5 := (hrel5 t4 R4 (.error e', t5) g5).1
        cases hv5
    · obtain ⟨-, hrel5⟩ := h5
      rcases bindE_mem hy4 with ⟨v', t5, g5, hy5⟩ | ⟨e', t5, g5, rfl⟩
      · have hv5 := (hrel5 t4 R4 (.ok v', t5) g5).1
        cases hv5
      · exact hrel5 t4 R4 (.error e', t5) g5
  | reduceZombieCall cap slot exposed =>
    obtain ⟨hown, hz⟩ := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    cases cap
    case zombie ptr bits num =>
      cases num with
      | zero => unfold recDelFB at hx; cases exposed <;> exact (liftE_fail hx).elim
      | succ n =>
        have hptr : aag.objAbs ptr = aag.subject := hz _ _ _ rfl
        have hpr : aag.canRead ptr := canRead_of_owned hptr
        cases exposed with
        | false =>
          unfold recDelFB withoutPreemption at hx hy
          rcases bindE_mem hx with ⟨es, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem h1)).1
          rcases bindE_mem hy with ⟨et, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem g1)).1
          obtain ⟨rfl, es1⟩ := returnOk_run h1
          obtain ⟨rfl, et1⟩ := returnOk_run g1
          obtain rfl : s = s1 := es1.symm
          obtain rfl : t = t1 := et1.symm
          rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
          swap
          · unfold NonDetE.assertE at h2; exact (liftE_err h2).elim
          rcases bindE_mem hy1 with ⟨u', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
          swap
          · unfold NonDetE.assertE at g2; exact (liftE_err g2).elim
          obtain ⟨-, es2⟩ := assertE_ok h2
          obtain ⟨-, et2⟩ := assertE_ok g2
          obtain rfl : s = s2 := es2.symm
          obtain rfl : t = t2 := et2.symm
          rcases bindE_mem hx2 with ⟨u3, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
          swap
          · exact (liftE_err h3).elim
          rcases bindE_mem hy2 with ⟨u3', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
          swap
          · exact (liftE_err g3).elim
          have hlab : aag.objAbs (firstCslotOf (.zombie ptr bits (n + 1))).1 = aag.objAbs slot.1 := by
            show aag.objAbs ptr = _
            rw [hptr, hown]
          obtain ⟨hI3, hA3⟩ := capSwapForDelete_rr aag l R.rd R.af hpr hsl hlab (liftE_ok h3) (liftE_ok g3)
          have ex := returnOkE_mem hx3
          have ey := returnOkE_mem hy3
          subst ex ey
          exact ⟨rfl, hI3, hA3⟩
        | true =>
          unfold recDelFB withoutPreemption at hx hy
          rcases bindE_mem hx with ⟨es, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem h1)).1
          rcases bindE_mem hy with ⟨et, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem g1)).1
          obtain ⟨rfl, es1⟩ := returnOk_run h1
          obtain ⟨rfl, et1⟩ := returnOk_run g1
          obtain rfl : s = s1 := es1.symm
          obtain rfl : t = t1 := et1.symm
          have hend : RdPre aag (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) := hptr
          have Rend := R.withPre _ hend
          rcases bindE_mem hx1 with ⟨v, s2, h2, hx2⟩ | ⟨e, s2, h2, rfl⟩
          · rcases bindE_mem hy1 with ⟨v', t2, g2, hy2⟩ | ⟨e', t2, g2, rfl⟩
            · obtain ⟨hG2, hrel2⟩ := h2
              obtain ⟨hv2, hI2, hA2⟩ := hrel2 t Rend (.ok v', t2) g2
              obtain ⟨F2, -⟩ := hG2 R.ps R.ks hend
              obtain ⟨G2, -⟩ := rdB_good ctx.fin ctx.stable g2 R.pt R.kt hend
              rcases bindE_mem hx2 with ⟨nc, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
              swap
              · exact (liftE_err h3).elim
              rcases bindE_mem hy2 with ⟨nc', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
              swap
              · exact (liftE_err g3).elim
              have h3' := liftE_ok h3
              have g3' := liftE_ok g3
              obtain ⟨hnc, hs3, ht3⟩ := getCap_pair hI2 hA2 hsl h3' g3'
              dsimp only at hnc hs3 ht3
              subst hnc
              obtain rfl : s2 = s3 := hs3.symm
              obtain rfl : t2 = t3 := ht3.symm
              dsimp only at hx3 hy3
              by_cases hn : nc = .zombie ptr bits (n + 1)
              · rw [if_pos hn] at hx3 hy3
                rcases bindE_mem hx3 with ⟨u4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
                swap
                · exact (liftE_err h4).elim
                rcases bindE_mem hy3 with ⟨u4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
                swap
                · exact (liftE_err g4).elim
                have ex := returnOkE_mem hx4
                have ey := returnOkE_mem hy4
                subst ex ey
                refine ⟨rfl, ?_⟩
                obtain ⟨p, cref⟩ := slot
                exact setCap_rr aag l hI2 hA2 hsl (liftE_ok h4) (liftE_ok g4)
              · rw [if_neg hn] at hx3 hy3
                unfold NonDetE.assertE at hx3 hy3
                rcases bindE_mem hx3 with ⟨u4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
                swap
                · exact (liftE_err h4).elim
                rcases bindE_mem hy3 with ⟨u4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
                swap
                · exact (liftE_err g4).elim
                obtain ⟨-, e4⟩ := liftE_ok h4
                obtain ⟨-, e4'⟩ := liftE_ok g4
                have ex := returnOkE_mem hx4
                have ey := returnOkE_mem hy4
                have es4 : s4 = s2 := (Prod.mk.inj e4).2
                have et4 : t4 = t2 := (Prod.mk.inj e4').2
                subst ex ey
                rw [es4, et4]
                exact ⟨rfl, hI2, hA2⟩
            · obtain ⟨-, hrel2⟩ := h2
              have hv2 := (hrel2 t Rend (.error e', t2) g2).1
              cases hv2
          · obtain ⟨-, hrel2⟩ := h2
            rcases bindE_mem hy1 with ⟨v', t2, g2, hy2⟩ | ⟨e', t2, g2, rfl⟩
            · have hv2 := (hrel2 t Rend (.ok v', t2) g2).1
              cases hv2
            · exact hrel2 t Rend (.error e', t2) g2
    all_goals (unfold recDelFB at hx; exact (liftE_fail hx).elim)

/-- **`rec_del` (preemption-free) respects the equivalence.** -/
theorem recDelB_rr {aag : PASA L} {l : L} {K : State Unit → Prop} {Fn : FinFnA} (ctx : RdCtx aag l K Fn) {c : RecDelCall} {s t : State Unit}
    (R : RdR aag l K c s t) {x y : Except Unit (Bool × Cap) × State Unit} (hx : RDB Fn c s x) (hy : RDB Fn c t y) : RdQ aag l c x y :=
  rdB_rel_induct2 (RdGood aag K) (RdR aag l K) (RdQ aag l) (rdB_stepG ctx.fin ctx.stable) (recDelB_step ctx) R hx hy

/-- `cap_delete` with the preemption-free `rec_del`. -/
def capDeleteB (Fn : FinFnA) (slot : CslotPtr) : PMonad Unit Unit := do
  let _ ← recDelB Fn (.cTEDeleteCall slot true)
  NonDetE.returnOk ()

/-- `capDeleteB` is a sub-semantics of the real `cap_delete`. -/
theorem capDeleteB_sub {Fn : FinFnA} {slot : CslotPtr} {σ : State Unit} {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((capDeleteB Fn slot).run σ).1) : y ∈ ((capDeleteGA Fn slot).run σ).1 := by
  unfold capDeleteB at hy
  unfold capDeleteGA
  rcases bindE_mem hy with ⟨v, s1, h1, hy1⟩ | ⟨e, s1, h1, rfl⟩
  · exact mem_bindE_okD (a := v) (s' := s1) (rdB_sub h1) hy1
  · exact mem_bindE_errD (rdB_sub h1)

/-- **`cap_delete` at a slot of the subject's objects** (l4v `cap_delete_reads_respects`, preemption-free executions). -/
theorem capDeleteB_rr {aag : PASA L} {l : L} {K : State Unit → Prop} {Fn : FinFnA} (ctx : RdCtx aag l K Fn) {slot : CslotPtr} {s t : State Unit}
    (R : RdR aag l K (.cTEDeleteCall slot true) s t) {x y : Except Unit Unit × State Unit} (hx : x ∈ ((capDeleteB Fn slot).run s).1)
    (hy : y ∈ ((capDeleteB Fn slot).run t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold capDeleteB at hx hy
  rcases bindE_mem hx with ⟨v, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨hv, hI, hA⟩ := recDelB_rr ctx R h1 g1
      have ex := returnOkE_mem hx1
      have ey := returnOkE_mem hy1
      subst ex ey
      exact ⟨rfl, hI, hA⟩
    · have hv := (recDelB_rr ctx R h1 g1).1
      cases hv
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · have hv := (recDelB_rr ctx R h1 g1).1
      cases hv
    · obtain ⟨hv, hI, hA⟩ := recDelB_rr ctx R h1 g1
      exact ⟨by cases e; cases e'; rfl, hI, hA⟩

end

end Fl4ProofsA64.P4
