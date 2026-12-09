/-
P4 (DESIGN.md §9), confidentiality **C4, `rec_del` / `cap_delete` / `finalise_slot` reads_respects** (the real `rec_del`, at `Z = DetExt`).

The relational induction `rd_rel_induct2` (membership in the real `rec_del` carried along, so that the unary invariant `ctx.good` applies to every recursive-call outcome) over the three calls of `rec_del`:
* `cTEDeleteCall`: the finalise-slot sub-call, then `emptySlot` under the same flag in both runs;
* `finaliseSlotCall`: `getCap` at an observed (owned) slot, finality (`isFinalCap_agree`, `[P] FinalObs`), the finaliser, then the zombie bookkeeping and the preemption point
  (`preemptionPoint_rr`: both runs are preempted together);
* `reduceZombieCall`: `capSwapForDelete` (`capSwap_rr`) or the recursive `cTEDeleteCall` on the zombie's last slot.

**Named premises** (`RdCtx`). `[W]` the unary loop invariants of the AC line at `DetExt` (`good`: `PasRefined` and the loop invariant `K` after every `rec_del` call; `fin`: the finaliser's postcondition;
`setCap`, `pp`: the cap write and the preemption point keep `PasRefined` and `K`): `AcFinRec` proves them for `State Unit` only and they are re-done for `DetExt` with the AC line's `DetExt` port;
`[W] fc` (the finaliser respects the equivalence: its final-cap arms are the scheduler loops and the arch arms; `ConfInvFinCap` splits it by cap shape); `[P]` `silc` (finality is observed, `FinalObs`, in
every state of the loop); `[P]` `curSc` (the running scheduling context is the subject's, read by the checking branch of the preemption point). No sub-semantics: the preemption point and `selectExt` are
deterministic at `DetExt`, mirrored by `ReadsEquiv.workUnits` / `cdtList`.
-/
import Fl4ProofsA64.P4.ConfInvRdLfp
import Fl4ProofsA64.P4.ConfInvPreempt
import Fl4ProofsA64.P4.ConfInvDelOne
import Fl4ProofsA64.P4.ConfInvIrq
import Fl4ProofsA64.P4.ConfInvCNodeMove
import Fl4ProofsA64.P4.AcFinRec
import Fl4ProofsA64.P4.AcConf
import Fl4ProofsA64.P4.ConfResolve

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `getCap` succeeds only in a TCB or a well-formed CNode (`getCap_holder` at `DetExt`). -/
theorem getCap_holderD {σ : State DetExt} {ptr : CslotPtr} {y : Cap × State DetExt}
    (h : y ∈ ((getCap ptr : SMonad DetExt Cap) σ).1) : HolderOkA σ ptr.1 := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, -⟩ := bind_mem h1
    exact Or.inr ⟨sz, cn, hk, hy2.1⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, -⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- A Zombie in a slot of the subject's objects may only name the subject's objects (`CapPolicyOk.zombie_owned` at `DetExt`). -/
theorem CapPolicyOk.zombie_ownedD {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) {x p : ObjRef} {b : Option Nat} {n : Nat}
    (h : CapPolicyOk aag σ x (.zombie p b n)) (hx : aag.objAbs x = aag.subject) : aag.objAbs p = aag.subject := by
  have := h.objs .control p (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred])
  rw [hx] at this
  exact (hp.wf.1 _ this).symm

/-- The premises of the `rec_del` theorem (module docstring). -/
structure RdCtx (aag : PASA L) (l : L) (K : State DetExt → Prop) : Prop where
  wf : PolicyWfNI aag
  /-- `[W]` the induction statement of `rec_del` (`AcFinRec.RdGood`, without `Integrity`) at `DetExt`. -/
  good : ∀ (c : RecDelCall) (σ : State DetExt) (y : Except Unit (Bool × Cap) × State DetExt), y ∈ ((recDel c).run σ).1 →
    PasRefined aag σ → K σ → RdPre aag c → (PasRefined aag y.2 ∧ K y.2) ∧ RdRes aag c y.1
  /-- `[W]` the finaliser keeps `PasRefined` and `K`; its remainder is null or a Zombie of the subject's, its clean-up cap names the subject's IRQs (`AcFinRec.FinOk` at `DetExt`). -/
  fin : ∀ (cap : Cap) (σ : State DetExt) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 → capsOfState σ slot = some cap →
    aag.objAbs slot.1 = aag.subject → ∀ x ∈ ((finaliseCap cap (decide (isFinalCap' cap σ)) : SMonad DetExt (Cap × Cap)) σ).1,
      PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧ CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2
  /-- `[W]` a cap write of the recursion keeps `PasRefined` and `K`. -/
  setCap : ∀ (σ : State DetExt) (c : Cap) (slot : CslotPtr) (x : Unit × State DetExt), PasRefined aag σ → K σ → ZombieOrNull c →
    CapPolicyOk aag σ slot.1 c → aag.objAbs slot.1 = aag.subject → x ∈ ((setCap c slot : SMonad DetExt Unit) σ).1 → PasRefined aag x.2 ∧ K x.2
  /-- `[W]` the preemption point keeps `PasRefined` and `K`. -/
  pp : ∀ (σ : State DetExt) (y : Except Unit Unit × State DetExt), PasRefined aag σ → K σ → y ∈ ((preemptionPoint : PMonad DetExt Unit) σ).1 →
    PasRefined aag y.2 ∧ K y.2
  /-- `[P]` finality is observed in every state of the loop. -/
  silc : ∀ σ q cap, K σ → capsOfState σ q = some cap → aag.canRead q.1 → FinalObs aag σ cap
  /-- `[P]` the running scheduling context is readable (the subject's). -/
  curSc : ∀ σ, K σ → aag.canRead σ.curSc
  /-- `[W]` the finaliser respects the equivalence. -/
  fc : ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), ReadsEquiv aag s t → AffectsEquiv aag l s t → PasRefined aag s →
    PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) s).1, ∀ y ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- The relation between the two runs' start states. -/
structure RdR (aag : PASA L) (l : L) (K : State DetExt → Prop) (c : RecDelCall) (s t : State DetExt) : Prop where
  rd : ReadsEquiv aag s t
  af : AffectsEquiv aag l s t
  ps : PasRefined aag s
  pt : PasRefined aag t
  ks : K s
  kt : K t
  pre : RdPre aag c

/-- The relation between the two runs' outcomes. -/
def RdQ (aag : PASA L) (l : L) : RecDelCall → Except Unit (Bool × Cap) × State DetExt → Except Unit (Bool × Cap) × State DetExt → Prop :=
  fun _ x y => x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- `capSwapForDelete` of two observed slots of one label. -/
theorem capSwapForDelete_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {s1 s2 : CslotPtr} (h1 : aag.canRead s1.1) (h2 : aag.canRead s2.1) (hlab : aag.objAbs s1.1 = aag.objAbs s2.1)
    (cs : CdtLab aag s) (ct : CdtLab aag t)
    {x y : Unit × State DetExt} (hx : x ∈ ((capSwapForDelete s1 s2 : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capSwapForDelete s1 s2 : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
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
    exact capSwap_rr aag l hI hA h1 h2 hlab (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _) v2 v2'
  · exact absurd hc hc'
  · exact absurd hc' hc
  · have e1 : x = ((), s) := e
    have e2 : y = ((), t) := e'
    rw [e1, e2]; exact ⟨hI, hA⟩

/-- Relational induction on the real `rec_del`, with membership in `rec_del` carried along (so that `ctx.good` applies to the recursive-call outcomes). -/
theorem rd_rel_induct2 (R : RecDelCall → State DetExt → State DetExt → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State DetExt → Except Unit (Bool × Cap) × State DetExt → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) c).run s).1 →
      y ∈ ((recDelF recDel c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State DetExt} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State DetExt}
    (hx : x ∈ ((recDel c).run s).1) (hy : y ∈ ((recDel c).run t).1) : Q c x y := by
  have hle : ∀ c' s', (({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2) : Set (Except Unit (Bool × Cap) × State DetExt) × Prop) ≤ ((recDel c').run s') :=
    fun c' s' => ⟨fun z hz => hz.1, fun h => h⟩
  have hf : ∀ k t, (recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) k).run t ≤
      (({z | z ∈ ((recDel k).run t).1 ∧ ∀ t', R k t t' → ∀ y', y' ∈ ((recDel k).run t').1 → Q k z y'}, ((recDel k).run t).2) :
        Set (Except Unit (Bool × Cap) × State DetExt) × Prop) := by
    intro k t
    have h1 := recDelF_mono (r := fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) (r' := recDel) hle k t
    have h2 := lfp_prefixed_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) k t
    have h3 := h1.trans h2
    refine ⟨fun y hy => ⟨h3.1 hy, fun t' hR y' hy' => ?_⟩, h3.2⟩
    exact step k t t' hR y y' hy ((lfp_unfold_A (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) k t').1 hy')
  have := (lfp_le_prefixedA (fun r c => recDelF r c)
    (fun k t => (({z | z ∈ ((recDel k).run t).1 ∧ ∀ t', R k t t' → ∀ y', y' ∈ ((recDel k).run t').1 → Q k z y'}, ((recDel k).run t).2) :
        Set (Except Unit (Bool × Cap) × State DetExt) × Prop)) hf c s).1 hx
  exact this.2 t hR y hy

/-- The sub-call relation: the same start states, the arguments of the sub-call. -/
theorem RdR.withPre {aag : PASA L} {l : L} {K : State DetExt → Prop} {c : RecDelCall} {s t : State DetExt} (R : RdR aag l K c s t) (c' : RecDelCall)
    (h : RdPre aag c') : RdR aag l K c' s t := { rd := R.rd, af := R.af, ps := R.ps, pt := R.pt, ks := R.ks, kt := R.kt, pre := h }

/-- **One step of `rec_del` (preemption-free), two runs.** -/
theorem recDelRr_step {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) :
    ∀ c s t, RdR aag l K c s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', RdR aag l K c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 →
        RdQ aag l c' z y'}, ((recDel c').run s').2)) c).run s).1 →
      y ∈ ((recDelF recDel c).run t).1 → RdQ aag l c x y := by
  intro c s t R x y hx hy
  cases c with
  | cTEDeleteCall slot exposed =>
    have hown : aag.objAbs slot.1 = aag.subject := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    have Rf := R.withPre (.finaliseSlotCall slot exposed) hown
    unfold recDelF at hx hy
    rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
    · rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
      · obtain ⟨hG1, hrel⟩ := h1
        obtain ⟨hv, hI1, hA1⟩ := hrel t Rf (.ok b, t1) g1
        have hab : a = b := Except.ok.inj hv
        subst hab
        obtain ⟨success, cl⟩ := a
        obtain ⟨F1, R1⟩ := ctx.good _ _ _ hG1 R.ps R.ks hown
        obtain ⟨G2, -⟩ := ctx.good _ _ _ g1 R.pt R.kt hown
        have hcs : CdtSame aag s1 slot := (CdtLab.ofPas F1.1 ctx.wf).same slot
        have hct : CdtSame aag t1 slot := (CdtLab.ofPas G2.1 ctx.wf).same slot
        simp only [withoutPreemption] at hx1 hy1
        rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
        swap
        · exact (liftE_err h2).elim
        rcases bindE_mem hy1 with ⟨u', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
        swap
        · exact (liftE_err g2).elim
        have h2' := liftE_okD h2
        have g2' := liftE_okD g2
        have ex := returnOkE_mem hx2
        have ey := returnOkE_mem hy2
        subst ex ey
        refine ⟨rfl, ?_⟩
        rcases when_memS h2' with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS g2' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
        · exact emptySlot_rr_any aag l hI1 hA1 hsl hcs hct ((CdtLab.ofPas F1.1 ctx.wf).parent slot) ((CdtLab.ofPas G2.1 ctx.wf).parent slot) hm hm'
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
    unfold recDelF withoutPreemption at hx hy
    rcases bindE_mem hx with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
    swap
    · exact (liftE_err h1).elim
    rcases bindE_mem hy with ⟨capt, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
    swap
    · exact (liftE_err g1).elim
    have h1' := liftE_okD h1
    have g1' := liftE_okD g1
    obtain ⟨hcapeq, hs1, ht1⟩ := getCap_pair R.rd R.af hsl h1' g1'
    obtain ⟨hcap, -⟩ := getCap_memC h1'
    obtain ⟨hcapt, -⟩ := getCap_memC g1'
    have hholder := getCap_holderD h1'
    have hholdert := getCap_holderD g1'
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
    have e2 : (fin, s2) = (decide (isFinalCap' cap s), s) := liftE_okD h2
    have e2' : (fint, t2) = (decide (isFinalCap' cap t), t) := liftE_okD g2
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
    have h3' := liftE_okD h3
    have g3' := liftE_okD g3
    obtain ⟨hres, hI3, hA3⟩ := ctx.fc s t cap _ slot R.rd R.af R.ps R.pt R.ks R.kt hown hcap _ h3' _ g3'
    dsimp only at hres hI3 hA3
    subst hres
    obtain ⟨rem, cl⟩ := res
    obtain ⟨P3, K3, Z3, C3, CL3⟩ := ctx.fin cap s slot R.ps R.ks hholder hcap hown _ h3'
    have hdec : decide (isFinalCap' cap s) = decide (isFinalCap' cap t) := decide_eq_decide.mpr hag
    obtain ⟨P3', K3', Z3', C3', CL3'⟩ := ctx.fin cap t slot R.pt R.kt hholdert hcapt hown _ (by rw [← hdec]; exact g3')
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
      exact setCap_rr aag l hI3 hA3 hsl (liftE_okD h4) (liftE_okD g4)
    rw [if_neg hcy] at hx3 hy3
    rcases bindE_mem hx3 with ⟨u, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy3 with ⟨u', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    have h4' := liftE_okD h4
    have g4' := liftE_okD g4
    obtain ⟨P4, K4⟩ := ctx.setCap _ _ _ _ P3 K3 Z3 C3 hown h4'
    obtain ⟨P4', K4'⟩ := ctx.setCap _ _ _ _ P3' K3' Z3' C3' hown g4'
    obtain ⟨hI4, hA4⟩ : ReadsEquiv aag s4 t4 ∧ AffectsEquiv aag l s4 t4 := by
      obtain ⟨p, cref⟩ := slot
      exact setCap_rr aag l hI3 hA3 hsl h4' g4'
    have hz : RdPre aag (.reduceZombieCall rem slot exposed) := ⟨hown, fun p b n e => by subst e; exact CapPolicyOk.zombie_ownedD P3 C3 hown⟩
    have R4 : RdR aag l K (.reduceZombieCall rem slot exposed) s4 t4 :=
      { rd := hI4, af := hA4, ps := P4, pt := P4', ks := K4, kt := K4', pre := hz }
    rcases bindE_mem hx4 with ⟨v, s5, h5, hx5⟩ | ⟨e, s5, h5, rfl⟩
    · rcases bindE_mem hy4 with ⟨v', t5, g5, hy5⟩ | ⟨e', t5, g5, rfl⟩
      · obtain ⟨hG5, hrel5⟩ := h5
        obtain ⟨hv5, hI5, hA5⟩ := hrel5 t4 R4 (.ok v', t5) g5
        obtain ⟨F5, -⟩ := ctx.good _ _ _ hG5 P4 K4 hz
        obtain ⟨G5, -⟩ := ctx.good _ _ _ g5 P4' K4' hz
        rcases bindE_mem hx5 with ⟨w, s6, h6, hx6⟩ | ⟨e, s6, h6, rfl⟩
        · rcases bindE_mem hy5 with ⟨w', t6, g6, hy6⟩ | ⟨e', t6, g6, rfl⟩
          · obtain ⟨-, hI6, hA6⟩ := preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.2) h6 g6
            have Pp := ctx.pp _ _ F5.1 F5.2 h6
            have Pp' := ctx.pp _ _ G5.1 G5.2 g6
            obtain ⟨-, hrel7⟩ := hx6
            have R7 : RdR aag l K (.finaliseSlotCall slot exposed) s6 t6 :=
              { rd := hI6, af := hA6, ps := Pp.1, pt := Pp'.1, ks := Pp.2, kt := Pp'.2, pre := hown }
            exact hrel7 t6 R7 y hy6
          · have hv := (preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.2) h6 g6).1
            cases hv
        · rcases bindE_mem hy5 with ⟨w', t6, g6, hy6⟩ | ⟨e', t6, g6, rfl⟩
          · have hv := (preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.2) h6 g6).1
            cases hv
          · obtain ⟨-, hI6, hA6⟩ := preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.2) h6 g6
            exact ⟨by cases e; cases e'; rfl, hI6, hA6⟩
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
      | zero => unfold recDelF at hx; cases exposed <;> exact (liftE_fail hx).elim
      | succ n =>
        have hptr : aag.objAbs ptr = aag.subject := hz _ _ _ rfl
        have hpr : aag.canRead ptr := canRead_of_owned hptr
        cases exposed with
        | false =>
          unfold recDelF withoutPreemption at hx hy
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
          obtain ⟨hI3, hA3⟩ := capSwapForDelete_rr aag l R.rd R.af hpr hsl hlab (CdtLab.ofPas R.ps ctx.wf) (CdtLab.ofPas R.pt ctx.wf) (liftE_okD h3) (liftE_okD g3)
          have ex := returnOkE_mem hx3
          have ey := returnOkE_mem hy3
          subst ex ey
          exact ⟨rfl, hI3, hA3⟩
        | true =>
          unfold recDelF withoutPreemption at hx hy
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
              obtain ⟨F2, -⟩ := ctx.good _ _ _ hG2 R.ps R.ks hend
              obtain ⟨G2, -⟩ := ctx.good _ _ _ g2 R.pt R.kt hend
              rcases bindE_mem hx2 with ⟨nc, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
              swap
              · exact (liftE_err h3).elim
              rcases bindE_mem hy2 with ⟨nc', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
              swap
              · exact (liftE_err g3).elim
              have h3' := liftE_okD h3
              have g3' := liftE_okD g3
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
                exact setCap_rr aag l hI2 hA2 hsl (liftE_okD h4) (liftE_okD g4)
              · rw [if_neg hn] at hx3 hy3
                unfold NonDetE.assertE at hx3 hy3
                rcases bindE_mem hx3 with ⟨u4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
                swap
                · exact (liftE_err h4).elim
                rcases bindE_mem hy3 with ⟨u4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
                swap
                · exact (liftE_err g4).elim
                obtain ⟨-, e4⟩ := liftE_okD h4
                obtain ⟨-, e4'⟩ := liftE_okD g4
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
    all_goals (unfold recDelF at hx; exact (liftE_fail hx).elim)


/-- **`rec_del` respects the equivalence.** -/
theorem recDel_rr {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) {c : RecDelCall} {s t : State DetExt}
    (R : RdR aag l K c s t) {x y : Except Unit (Bool × Cap) × State DetExt} (hx : x ∈ ((recDel c).run s).1) (hy : y ∈ ((recDel c).run t).1) :
    RdQ aag l c x y :=
  rd_rel_induct2 (RdR aag l K) (RdQ aag l) (recDelRr_step ctx) R hx hy

/-- **`cap_delete` at a slot of the subject's objects** (l4v `cap_delete_reads_respects`). -/
theorem capDelete_rr {aag : PASA L} {l : L} {K : State DetExt → Prop} (ctx : RdCtx aag l K) {slot : CslotPtr} {s t : State DetExt}
    (R : RdR aag l K (.cTEDeleteCall slot true) s t) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((capDelete slot).run s).1)
    (hy : y ∈ ((capDelete slot).run t).1) : x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold capDelete at hx hy
  rcases bindE_mem hx with ⟨v, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨hv, hI, hA⟩ := recDel_rr ctx R h1 g1
      have ex := returnOkE_mem hx1
      have ey := returnOkE_mem hy1
      subst ex ey
      exact ⟨rfl, hI, hA⟩
    · have hv := (recDel_rr ctx R h1 g1).1
      cases hv
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · have hv := (recDel_rr ctx R h1 g1).1
      cases hv
    · obtain ⟨hv, hI, hA⟩ := recDel_rr ctx R h1 g1
      exact ⟨by cases e; cases e'; rfl, hI, hA⟩

end

end Fl4ProofsA64.P4
