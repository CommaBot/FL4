/-
P3 (AArch64): the local YieldTo scheduling branches.
-/
import Fl4ProofsA64.P3.ScYieldQueueA
import Fl4ProofsA64.P3.ScYieldLinkA
import Fl4ProofsA64.P3.ScBindLinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

/-- The return-now computation of l4v YieldTo. -/
def yieldSwitchA (sc : ObjRef) : SMonad Unit Bool := do
  let bound ← getScObjRef SchedContext.scTcb sc
  let t ← NonDet.assertOpt bound
  let ready ← NonDet.gets (schedulable t)
  if ready then
    let ct ← NonDet.gets fun s : State Unit => s.curThread
    let p ← threadGet Tcb.tcbPriority t
    let q ← threadGet Tcb.tcbPriority ct
    if p < q then
      tcbSchedAction tcbSchedDequeue t
      tcbSchedAction tcbSchedEnqueue t
      pure true
    else
      setTcbObjRef tcbYieldToUpdate ct (some sc)
      setScObjRef scYieldFromUpdate sc (some ct)
      tcbSchedAction tcbSchedDequeue t
      tcbSchedAction tcbSchedEnqueue ct
      tcbSchedAction tcbSchedEnqueue t
      rescheduleRequired
      pure false
  else pure true

private theorem yieldInstall_specA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n)) :
    (do
      setTcbObjRef (Z := Unit) tcbYieldToUpdate q (some p)
      setScObjRef scYieldFromUpdate p (some q)) σ = ({((), yieldPairStA σ p q x y n true)}, False) := by
  have hpq : p ≠ q := fun e => by rw [e, hk] at hs; cases hs
  let x' := {x with tcbYieldTo := some p}
  let y' := {y with scYieldFrom := some q}
  have hs' : (updKSc σ q (.tcb x')).kheap p = some (.schedContext y n) := by
    rw [updKSc_kheap, Function.update_of_ne hpq]
    exact hs
  change (threadSet _ q >>= fun _ => updateSchedContext p _) σ = _
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  change updateSchedContext p (fun z => {z with scYieldFrom := some q}) (updKSc σ q (.tcb x')) = _
  rw [updateSchedContext_eqA hs']
  have eq : updKSc (updKSc σ q (.tcb x')) p (.schedContext y' n) =
      updKSc (updKSc σ p (.schedContext y' n)) q (.tcb x') := by
    unfold updKSc
    rw [Function.update_comm hpq.symm]
  rw [eq]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem yieldInstall_wordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) {sc ct : U64} (hc : sc ∈ Z.C)
    (hct : ct ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap (specPtr ct) = some (.tcb x)) (hs : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (hy : L.mem s (yieldA ct) = 0#u64) (hf : y.scYieldFrom = none) :
    let s' := L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct
    let σ' := yieldPairStA σ (scNameA m sc) (specPtr ct) x y n true
    YieldQueueRelA (st := st) Z m κ s' σ' ∧ SSzA σ σ' ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA ct) := by
  intro s' σ'
  let s0 := L.wr (L.wr s (scYieldFromA sc) ct) (yieldA ct) sc
  obtain ⟨H0, S0, M0, Y0, sz, w⟩ :=
    yield_pair_wordsA H.sched H.states H.mcp H.links hc hct hC0 hk hs (Or.inr ⟨hy, hf⟩) true
  have hT := H.sched.core.tcbs ct hct
  have hya : Aligned (yieldA ct) := field_aligned hT (by decide) (by decide)
  obtain ⟨z, k, h, hr⟩ := H.sched.scr.sc sc hc
  rw [hs] at h
  cases h
  have ha : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  have hs56 := hr.hdr (K := 56#u64) (by decide) (by decide)
  rw [← ha] at hs56
  have hm : MWrA (st := st) Z m σ s (scYieldFromA sc) := Or.inl ⟨sc, hc, y, n, hs, hr.in_obj (ha ▸ hs56.2)⟩
  have hn : scYieldFromA sc ≠ yieldA ct := by
    intro e
    rw [e] at hm
    exact yieldTcbNotMWrA H.sched.toSchedSRN hct (Or.inr (Or.inr rfl)) hm
  have eq : WritesIn st s0 s' (fun _ => False) := by
    refine ⟨by simp [s0, s', L.ksb_wr], by simp [s0, s', L.cpu_wr], ?_⟩
    intro b hab _
    dsimp only [s0, s']
    rw [L.mem_wr _ _ _ _ hs56.1 hab, L.mem_wr _ _ _ _ hya hab,
      L.mem_wr _ _ _ _ hya hab, L.mem_wr _ _ _ _ hs56.1 hab]
    by_cases h : scYieldFromA sc = b
    · subst b
      simp [Ne.symm hn]
    · simp [h]
  have H' : SchedSRA st Z m κ s' σ' := ⟨H0.toSchedSRN.sameWordsA eq, H0.rd⟩
  have hsF : ∀ t ∈ Z.T, L.mem s' (stA t) = L.mem s0 (stA t) := fun t ht => by
    rw [stA_eq]
    exact eq.mem_eq (field_aligned (H.sched.core.tcbs t ht) (by decide) (by decide)) id
  obtain ⟨M', Y'⟩ := yieldFrameA M0 Y0
    (fun t ht => ⟨eq.mem_eq (field_aligned (H.sched.core.tcbs t ht) (by decide) (by decide)) id,
      eq.mem_eq (field_aligned (H.sched.core.tcbs t ht) (K := 3456#u64) (by decide) (by decide)) id⟩)
    (fun t ht => eq.mem_eq (field_aligned (H.sched.core.tcbs t ht) (by decide) (by decide)) id)
    (fun _ _ x h => ⟨x, h, rfl, rfl, rfl⟩) (fun c hc => by
      obtain ⟨y, n, h, -⟩ := H0.scr.sc c hc
      exact ⟨y, n, y, h, h, rfl⟩)
  exact ⟨⟨H', S0.keep hsF (fun _ x hx => ⟨x, hx, rfl⟩), M', Y'⟩, sz,
    (w.trans eq).mono fun _ h => h.elim id False.elim⟩

theorem yield_switches_localA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    {sc t ct : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hct : ct ∈ Z.T) (hne : t ≠ ct)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (hcore : L.mem s (scCoreA sc) = L.cpu s)
    (hon : L.mem s (affA t) = L.cpu s) (hcur : L.curW s = ct)
    (hb : L.mem s (scTcbA sc) = t) (hy : L.mem s (yieldA ct) = 0#u64)
    (hf : L.mem s (scYieldFromA sc) = 0#u64)
    (hrc : ∀ x, σ.kheap (specPtr ct) = some (.tcb x) → runnable x.tcbState = true)
    (hnrc : specPtr ct ∉ σ.releaseQueue) :
    schedcontext.yield_switches st s sc ct ⦃ r => ∃ σ' Q',
      yieldSwitchA (scNameA m sc) σ = ({(!r.1, σ')}, False) ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ r.2 σ' ∧ SSzA σ σ' ∧
      (r.1 = false → σ'.kheap = σ.kheap) ∧
      WritesIn st s r.2 (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA ct) ⦄ := by
  obtain ⟨y, n, hk, hR⟩ := H.sched.scr.sc sc hc
  obtain ⟨xt, htK, -, -, htp⟩ := H.sched.rest.prio t ht
  obtain ⟨xc, hcK, -, -, hcp⟩ := H.sched.rest.prio ct hct
  have ccur : σ.curThread = specPtr ct := H.sched.sch.curThread.trans (congrArg specPtr hcur)
  have con : L.mem s (affA ct) = L.cpu s := by rw [← hcur]; exact H.sched.curOn
  have ht0 : t ≠ 0#u64 := fun e => (H.sched.core.tcbs t ht).ne0 (by rw [e]; rfl)
  have htb : y.scTcb = some (specPtr t) := by rw [hR.tcb, ← scTcbA_eqSc, hb, optRefS_ne ht0]
  have hYF : y.scYieldFrom = none := by
    have ha : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
    rw [hR.yieldFrom, ← ha, hf, optRefS_zero]
  have pri : L.mem s (prioA t) < L.mem s (prioA ct) ↔ xt.tcbPriority < xc.tcbPriority := by
    rw [UScalar.lt_equiv, BitVec.lt_def, ← htp, ← hcp]
  have pre : ∀ (k : ObjRef → Bool → SMonad Unit Bool),
      (getScObjRef (Z := Unit) SchedContext.scTcb (scNameA m sc) >>= fun b =>
      NonDet.assertOpt b >>= fun u => NonDet.gets (schedulable u) >>= k u) σ =
      k (specPtr t) (schedulable (specPtr t) σ) σ := by
    intro k
    rw [nd_bind_oneSc (getScTcb_eqSc hk), htb,
      nd_bind_oneSc (show NonDet.assertOpt (σ := State Unit) (some (specPtr t)) σ = ({(specPtr t, σ)}, False) from rfl),
      nd_gets_bindSc]
  unfold schedcontext.yield_switches
  rw [eq_of_spec_fd (obj.Sc.tcb.spec s sc), bind_ok, hb, is_schedulable_eqA, bind_ok,
    schedulable_eqA H.sched.toSchedSRN ht (H.sched.relOn ht hon) H.states]
  cases e : schedulable (specPtr t) σ
  · apply (WP.spec_ok _).2
    refine ⟨σ, Z.Q, ?_, H, SSzA.refl _, fun _ => rfl, WritesIn.refl _ _⟩
    unfold yieldSwitchA
    rw [pre, e]
    rfl
  · simp only [↓reduceIte]
    rw [eq_of_spec_fd (obj.Sc.cpu.spec s sc), bind_ok, hcore, L.cur_cpu_eq s, bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [eq_of_spec_fd (obj.Tcb.prio.spec s t), bind_ok, eq_of_spec_fd (obj.Tcb.prio.spec s ct), bind_ok]
    obtain ⟨hr, hnr⟩ := schedulable_partsA e
    by_cases hlt : L.mem s (prioA t) < L.mem s (prioA ct)
    · simp only [hlt, ↓reduceIte]
      refine WP.spec_bind (yieldDequeueA H ht hon) ?_
      rintro s1 ⟨σ1, Q1, d, k, r, H1, F1⟩
      refine WP.spec_bind (yieldEnqueueA H1 ht (yieldAffKeepA H.sched H1.sched ht ht hon)
        (fun x hx => hr x (k ▸ hx)) (r.symm ▸ hnr)) ?_
      rintro s2 ⟨σ2, Q2, en, k2, -, H2, F2⟩
      refine (WP.spec_ok _).2 ⟨σ2, Q2, ?_, H2, F1.sz.trans F2.sz, fun _ => k2.trans k,
        (F1.trans F2 rfl rfl).wr.mono (fun _ h => Or.inl h)⟩
      unfold yieldSwitchA
      rw [pre, e]
      simp only [↓reduceIte]
      rw [nd_gets_bindSc, ccur, nd_bind_oneSc (threadGet_eqSc _ htK), nd_bind_oneSc (threadGet_eqSc _ hcK),
        if_pos (pri.1 hlt), nd_bind_oneSc d, nd_bind_oneSc en]
      rfl
    · simp only [hlt, ↓reduceIte]
      rw [eq_of_spec_fd (obj.Tcb.set_yield_to.spec s ct sc), bind_ok,
        eq_of_spec_fd (obj.Sc.set_yield_from.spec _ sc ct), bind_ok]
      obtain ⟨H1, sz, w⟩ := yieldInstall_wordsA H hc hct hC0 hcK hk hy hYF
      have ep : specPtr t ≠ scNameA m sc := fun e => by rw [e, hk] at htK; cases htK
      have ec : specPtr t ≠ specPtr ct := fun h => hne (specPtr_inj h)
      let σ1 := yieldPairStA σ (scNameA m sc) (specPtr ct) xc y n true
      have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by
        simpa [σ1, yieldPairStA, Function.update_of_ne ep, Function.update_of_ne ec] using htK
      have kc1 : σ1.kheap (specPtr ct) = some (.tcb {xc with tcbYieldTo := some (scNameA m sc)}) :=
        updKSc_same _ _ _
      have d0 : σ1.releaseQueue = σ.releaseQueue := rfl
      refine WP.spec_bind (yieldDequeueA H1 ht (yieldAffKeepA H.sched H1.sched ht ht hon)) ?_
      rintro s2 ⟨σ2, Q2, d, k2, r2, H2, F2⟩
      refine WP.spec_bind (yieldEnqueueA H2 hct (yieldAffKeepA H.sched H2.sched hct hct con) ?_
        ((r2.trans d0).symm ▸ hnrc)) ?_
      · intro x hx
        rw [k2, kc1] at hx
        cases hx
        exact hrc xc hcK
      rintro s3 ⟨σ3, Q3, ec', k3, r3, H3, F3⟩
      refine WP.spec_bind (yieldEnqueueA H3 ht (yieldAffKeepA H.sched H3.sched ht ht hon) ?_
        ((r3.trans (r2.trans d0)).symm ▸ hnr)) ?_
      · intro x hx
        rw [k3, k2, kt1] at hx
        cases hx
        exact hr xt htK
      rintro s4 ⟨σ4, Q4, et, -, -, H4, F4⟩
      refine WP.spec_bind (yieldRescheduleA H4) ?_
      rintro s5 ⟨σ5, Q5, rs, -, -, H5, F5⟩
      have f := ((F2.trans F3 rfl rfl).trans F4 rfl rfl).trans F5 rfl rfl
      refine (WP.spec_ok _).2 ⟨σ5, Q5, ?_, H5, sz.trans f.sz, (fun h => by cases h), ?_⟩
      · unfold yieldSwitchA
        rw [pre, e]
        simp only [↓reduceIte]
        rw [nd_gets_bindSc, ccur, nd_bind_oneSc (threadGet_eqSc _ htK), nd_bind_oneSc (threadGet_eqSc _ hcK),
          if_neg (fun h => hlt (pri.2 h)), ← nd_bind_assocSc,
          nd_bind_oneSc (yieldInstall_specA hcK hk), nd_bind_oneSc d, nd_bind_oneSc ec', nd_bind_oneSc et, nd_bind_oneSc rs]
        rfl
      · exact (w.trans f.wr).mono fun _ h => h.elim id (fun h => Or.inl (mwr_back rfl rfl sz w.1 h))

end

end

end Fl4ProofsA64.P3.Sched
