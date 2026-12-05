/-
P3 (AArch64): local execution of YieldTo, including either previous-yielder
branch, the local switch, and the immediate or deferred return.
-/
import Fl4ProofsA64.P3.ScYieldRunA
import Fl4ProofsA64.P3.ScYieldSwitchA
import Fl4ProofsA64.P3.ScYieldResumeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

private theorem yieldSpecBodyA (p : ObjRef) :
    schedContextYieldTo (Z := Unit) p = (do
      completeScYielderA p
      schedContextResume p
      let b ← yieldSwitchA p
      if b then returnConsumed p else pure []) := by
  unfold schedContextYieldTo yieldSwitchA completeScYielderA
  have assoc {α β γ : Type} (f : SMonad Unit α) (g : α → SMonad Unit β) (k : β → SMonad Unit γ) :
      (f >>= g) >>= k = (f >>= fun x => g x >>= k) := funext (nd_bind_assocSc f g k)
  simp only [assoc]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem yieldFromReadA (s : S) (sc : U64) :
    obj.Sc.yield_from st sc s = ok (L.mem s (scYieldFromA sc)) := by
  unfold obj.Sc.yield_from
  unfold layout.sc.YIELD_FROM
  simp only [lift, bind_ok]
  rw [show wa sc 56#u64 = scYieldFromA sc by unfold scYieldFromA layout.sc.YIELD_FROM; rfl]
  exact L.read_eq _ _

/-- The common completion prefix. A zero previous yielder takes no
writes. A nonzero previous yielder receives the reply and loses its link. -/
theorem yieldPriorA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {sc t ct : U64}
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hct : ct ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hb : L.mem s (scTcbA sc) = t) (hs : L.mem s (scA t) = sc) (hy : L.mem s (yieldA ct) = 0#u64)
    {x : Tcb} (hx : σ.kheap (specPtr ct) = some (.tcb x))
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    let yf := L.mem s (scYieldFromA sc)
    (if yf = 0#u64 then ok (s, a) else schedcontext.complete_yield_to st ar s a yf) ⦃ r =>
      r.2 = a ∧ ∃ σ',
      completeScYielderA (scNameA m sc) σ = ({((), σ')}, False) ∧ YieldQueueRelA (st := st) Z m κ r.1 σ' ∧
      SSzA σ σ' ∧ σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧ σ'.kheap (specPtr ct) = some (.tcb x) ∧
      L.mem r.1 (scTcbA sc) = t ∧ L.mem r.1 (scA t) = sc ∧ L.mem r.1 (yieldA ct) = 0#u64 ∧ L.mem r.1 (scYieldFromA sc) = 0#u64 ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ (yf ≠ 0#u64 ∧ (ScConsumedRegsA yf b ∨ b = yieldA yf)))
    ⦄ := by
  let yf := L.mem s (scYieldFromA sc)
  change (if yf = 0#u64 then _ else _) ⦃ _ => _ ⦄
  obtain ⟨y, n, hk, hyR⟩ := H.sched.scr.sc sc hc
  have a56 : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  have hfrom : y.scYieldFrom = optRefS yf := by rw [hyR.yieldFrom, ← a56]
  by_cases e : yf = 0#u64
  · rw [if_pos e, WP.spec_ok]
    refine ⟨rfl, σ, ?_, H, SSzA.refl σ, rfl, rfl, hx, hb, hs, hy, e, WritesIn.refl _ _⟩
    unfold completeScYielderA
    rw [nd_bind_oneSc (getScYieldFrom_eqA hk), hfrom, e, optRefS_zero, NonDet.when, if_neg (by simp)]
    rfl
  · rw [if_neg e]
    have hf : y.scYieldFrom = some (specPtr yf) := hfrom.trans (optRefS_ne e)
    have ne : ct ≠ yf := by
      intro eq
      obtain ⟨u, _, hu, h⟩ := H.links.frm sc hc y n hk _ hf
      have e' : u = ct := (specPtr_inj hu).trans eq.symm
      rw [e', hy] at h
      exact hC0 sc hc h.symm
    refine WP.spec_mono (yield_complete_liveA H.sched H.states H.mcp H.links a hc hC0 e rfl hmax htu) ?_
    rintro ⟨s', a'⟩ ⟨ha, σ', he, H', S', M', Y', sz, hcur, hrel, tview, sview, w⟩
    obtain ⟨xc, hxc, -, ex⟩ := tview ct hct x hx
    have hxc' : σ'.kheap (specPtr ct) = some (.tcb x) := by rwa [ex ne] at hxc
    obtain ⟨y', hy', ht', hf'⟩ := sview y n hk
    obtain ⟨y'', k, hnew, hz⟩ := H'.scr.sc sc hc
    rw [hy'] at hnew
    cases hnew
    have ht0 : t ≠ 0#u64 := fun e => (H.sched.core.tcbs t ht).ne0 (by rw [e]; rfl)
    have ht' : optRefS (L.mem s' (scTcbA sc)) = some (specPtr t) := by
      rw [scTcbA_eqSc, ← hz.tcb, ht', hyR.tcb, ← scTcbA_eqSc, hb, optRefS_ne ht0]
    have htw : L.mem s' (scTcbA sc) = t := by
      by_cases e' : L.mem s' (scTcbA sc) = 0#u64
      · rw [e', optRefS_zero] at ht'; cases ht'
      · rw [optRefS_ne e'] at ht'; exact specPtr_inj (Option.some.inj ht')
    have hz0 : L.mem s' (scYieldFromA sc) = 0#u64 := by
      by_contra h
      have hn := hz.yieldFrom
      rw [← a56, hf', optRefS_ne h] at hn
      cases hn
    obtain ⟨v, hv, e1⟩ := H.sched.sch.tcb t ht
    obtain ⟨v', hv', e2, -⟩ := tview t ht v hv
    obtain ⟨v'', hv'', e3⟩ := H'.sch.tcb t ht
    rw [hv'] at hv''
    cases hv''
    have hsc' : optScA m (L.mem s' (scA t)) = some (scNameA m sc) := by rw [← e3, e2, e1, hs]; simp [optScA, hC0 _ hc, scNameA_eq]
    have hsw : L.mem s' (scA t) = sc := by
      by_cases e' : L.mem s' (scA t) = 0#u64
      · simp [e', optScA] at hsc'
      · simp only [optScA, e', ↓reduceIte] at hsc'
        exact H'.scp.inj _ (H'.rest.scMem t ht e') _ hc (Option.some.inj hsc')
    have hyc : L.mem s' (yieldA ct) = 0#u64 := by
      obtain ⟨x', hx', he⟩ := Y'.tcb ct hct
      rw [hxc'] at hx'
      cases hx'
      obtain ⟨x0, hx0, h0⟩ := H.links.tcb ct hct
      rw [hx] at hx0
      cases hx0
      rw [hy] at h0
      rw [h0] at he
      by_contra hn
      simp [optScA, hn] at he
    exact ⟨ha, σ', he, ⟨H', S', M', Y'⟩, sz, hcur, hrel, hxc', htw, hsw, hyc, hz0,
      w.mono (fun _ h => h.elim Or.inl (fun h => Or.inr ⟨e, h⟩))⟩

set_option maxHeartbeats 500000 in
/-- The local YieldTo body, from Restart through the final scheduling state. -/
theorem yieldBodyA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {sc t ct : U64}
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hct : ct ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (hne : t ≠ ct)
    (hc0 : L.mem s (scCoreA sc) = L.cpu s) (hon : L.mem s (affA t) = L.cpu s) (hcur : L.curW s = ct)
    (hb : L.mem s (scTcbA sc) = t) (hs : L.mem s (scA t) = sc) (hy : L.mem s (yieldA ct) = 0#u64)
    {x : Tcb} (hx : σ.kheap (specPtr ct) = some (.tcb x)) (hr : runnable x.tcbState = true)
    (hnr : specPtr ct ∉ σ.releaseQueue) (call : Bool)
    (hmb : sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    schedcontext.yield_to st ar s a sc call ⦃ r => r.2 = a ∧ ∃ data σ1 σ' Q',
      schedContextYieldTo (Z := Unit) (scNameA m sc) σ = ({(data, σ1)}, False) ∧
      ((data = [] ∧ σ' = σ1) ∨ ∃ tm, data = wordsFromTime tm ∧
        (do NonDet.when (call = true) (replyFromKernel (specPtr ct) (0, data))
            setThreadState (specPtr ct) .running) σ1 = ({((), σ')}, False)) ∧
      YieldQueueRelA (st := st) {Z with Q := Q'} m κ r.1 σ' ∧ SSzA σ σ' ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA ct ∨ b = stA ct ∨
        (call = true ∧ ScConsumedRegsA ct b) ∨
        (let yf := L.mem s (scYieldFromA sc); yf ≠ 0#u64 ∧ (ScConsumedRegsA yf b ∨ b = yieldA yf)))
    ⦄ := by
  unfold schedcontext.yield_to
  rw [yieldFromReadA, bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec _), bind_ok]
  simp only [decide_eq_true_eq]
  refine WP.spec_bind (yieldPriorA H a hc ht hct hC0 hb hs hy hx hmax htu) ?_
  rintro ⟨s1, a1⟩ ⟨ha, σ1, ep, H1, sz1, cur1, rel1, hx1, hb1, hs1, hy1, hf1, w1⟩
  change a1 = a at ha
  subst a1
  have hc1 : L.mem s1 (scCoreA sc) = L.cpu s1 := by
    rw [H1.sched.scCore sc hc, ← H.sched.scCore sc hc, hc0, H.sched.cpu_eq H1.sched]
  have hon1 := yieldAffKeepA H.sched H1.sched ht ht hon
  have hcur1 : L.curW s1 = ct := specPtr_inj (H1.sched.sch.curThread.symm.trans
    (cur1.trans (H.sched.sch.curThread.trans (congrArg specPtr hcur))))
  refine WP.spec_bind (yield_resume_noopA H1.sched H1.states a hc (hC0 sc hc) ht hon1 hb1 hs1 hmb) ?_
  rintro r ⟨rfl, er⟩
  change (do
    let current ← sched.cur_thread st s1
    let (waits, s2) ← schedcontext.yield_switches st s1 sc current
    if waits then ok (s2, a)
    else
      let s3 ← schedcontext.set_consumed st ar s2 a sc current call
      let s4 ← sched.set_thread_state st s3 current sched.TS_RUNNING
      ok (s4, a)) ⦃ _ => _ ⦄
  have readCur : sched.cur_thread st s1 = ok ct :=
    (eq_of_spec_fd (sched.cur_thread.spec s1)).trans (congrArg ok hcur1)
  rw [readCur, bind_ok]
  refine WP.spec_bind (yield_switches_localA H1 hc ht hct hne hC0 hc1 hon1 hcur1 hb1 hy1 hf1
    (fun x' h => by rw [hx1] at h; cases h; exact hr) (rel1.symm ▸ hnr)) ?_
  rintro ⟨waits, s2⟩ ⟨σ2, Q', es, H2, sz2, hkeep, w2⟩
  have hpre : schedContextYieldTo (Z := Unit) (scNameA m sc) σ =
      (if !waits then returnConsumed (Z := Unit) (scNameA m sc) else pure []) σ2 := by
    rw [yieldSpecBodyA, nd_bind_oneSc ep, nd_bind_oneSc er, nd_bind_oneSc es]
  change (if waits then ok (s2, a) else (do
    let s3 ← schedcontext.set_consumed st ar s2 a sc ct call
    let s4 ← sched.set_thread_state st s3 ct sched.TS_RUNNING
    ok (s4, a))) ⦃ _ => _ ⦄
  cases waits
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hx2 : σ2.kheap (specPtr ct) = some (.tcb x) := (hkeep rfl).symm ▸ hx1
    have ht' := yieldReturnA H2 a hc hct hx2 hr call hmax htu
    have assoc {α β γ : Type} (u : Result α) (f : α → Result β) (g : β → Result γ) :
        Std.bind (Std.bind u f) g = Std.bind u (fun x => Std.bind (f x) g) := by
      cases u with
      | ret x => simp only [bind_ok]
      | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
      | div => simp only [bind_div]
    rw [← assoc]
    refine WP.spec_bind ht' ?_
    rintro s3 ⟨tm, σ3, σ', ei, ef, H3, sz3, w3⟩
    refine (WP.spec_ok _).2 ⟨rfl, wordsFromTime tm, σ3, σ', Q', hpre.trans ei, Or.inr ⟨tm, rfl, ef⟩, H3,
      (sz1.trans sz2).trans sz3, ?_⟩
    refine ((w1.trans w2).trans w3).mono fun b h => ?_
    rcases h with ((h | h) | h | h) | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl (mwr_back rfl rfl sz1 w1.1 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (mwr_back rfl rfl (sz1.trans sz2) (w1.trans w2).1 h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine (WP.spec_ok _).2 ⟨rfl, [], σ2, σ2, Q', hpre, Or.inl ⟨rfl, rfl⟩, H2, sz1.trans sz2, ?_⟩
    exact (w1.trans w2).mono fun b h => by
      rcases h with (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (mwr_back rfl rfl sz1 w1.1 h)
      · exact Or.inr (Or.inl h)

end

end

end Fl4ProofsA64.P3.Sched
