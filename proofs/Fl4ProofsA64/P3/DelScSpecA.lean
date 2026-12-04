/-
P3 (AArch64, delete hooks W4, SC finaliser): **`SInvXA ∧ SIdleA ∧ SActA` and "no pending switch" across the five spec
steps of a final SC cap's finalisation**, on the spec definitions alone.

* `unbindAllTcbs_stepA` (`sched_context_unbind_all_tcbs`, an SC other than `idle_sc_ptr`),
* `scNtfnUnlink_refKA` (the state after `sched_context_unbind_ntfn`),
* `scUnbRep_invA` (the state after `sched_context_unbind_reply`),
* `completeYieldTo_refKA` (`complete_yield_to` of the yielder),
* `LoopInvA.inactScA` (the state after `sched_context_set_inactive`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.DelScInactA
import Fl4ProofsA64.P3.ScUnbRepA
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.ScYieldCompleteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-- A thread bound to an SC other than `idle_sc_ptr` is not the idle thread. -/
theorem LoopInvA.boundNotIdle {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p t : ObjRef}
    {x : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hp : p ≠ idleScPtr)
    (ht : x.scTcb = some t) : t ≠ σ.idleThread := fun e => hp (h.sidle.f5 p x k hk (e ▸ ht))

/-- **`sched_context_unbind_all_tcbs`** of an SC other than `idle_sc_ptr`. -/
theorem unbindAllTcbs_stepA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p : ObjRef}
    {x : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hp : p ≠ idleScPtr)
    {r : Unit × State Unit} (hr : r ∈ (schedContextUnbindAllTcbs (Z := Unit) p σ).1) : RStepA m n σ r.2 := by
  unfold schedContextUnbindAllTcbs at hr
  rw [nd_bind_oneSc (getSchedContext_eqA hk)] at hr
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hc
  swap
  · have : r = ((), σ) := hr
    rw [this]
    exact RStepA.refl h
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hc.1
  have hti : t ≠ σ.idleThread := h.boundNotIdle hk hp ht
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_oneSc (getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A : RStepA m n σ a.2 := by
    unfold Fl4Spec.NonDet.when at ha
    split_ifs at ha
    · exact RStepA.of_queue (h.reschedule ha) (rescheduleRequired_memA ha).1 (rescheduleRequired_memA ha).2
    · have : a = ((), σ) := ha
      rw [this]
      exact RStepA.refl h
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have B := A.trans (tcbSchedDeq_stepA t A.inv hb)
  obtain ⟨c, hc', hr⟩ := mem_bindA.1 hr
  have C := B.trans (tcbReleaseRemove_stepA t B.inv hc')
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  have D : RStepA m n σ d.2 := by
    unfold setTcbObjRef at hd
    obtain ⟨z, hz, ez⟩ := threadSet_memA _ _ hd
    rw [ez]
    exact C.trans (RStepA.tcbSc C.inv hz (by rw [C.idle]; exact hti) none (fun h0 => by cases h0))
  unfold setScObjRef at hr
  obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hr
  rw [ey]
  exact D.trans (RStepA.updSc D.inv hy hp rfl rfl rfl (Or.inr (fun h => by cases h)))

/-- The state after `sched_context_unbind_ntfn` differs from the one before in a notification and an SC link. -/
theorem scNtfnUnlink_refKA {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat} {xn : Notification}
    (hs : σ.kheap p = some (.schedContext xs ns)) (hn : σ.kheap q = some (.notification xn)) (b : Bool) :
    RefK σ (scNtfnLinkStA σ p q xs ns xn b) := by
  refine ⟨rfl, fun r => ?_, fun g => ?_⟩
  rotate_left
  · have g1 := g.updNs q (.notification { xn with ntfnSc := if b then some p else none }) (fun _ _ e => by cases e)
    have pq : p ≠ q := fun e => by rw [e] at hs; rw [hs] at hn; cases hn
    exact g1.updSc (p := p) (y := xs) (y' := { xs with scNtfn := if b then some q else none }) (n := ns)
      (by show Function.update σ.kheap q _ p = _; rw [Function.update_of_ne pq]; exact hs) rfl id
  show RefObjA (σ.kheap r) (Function.update (Function.update σ.kheap q (some (.notification
    { xn with ntfnSc := if b then some p else none }))) p (some (.schedContext
    { xs with scNtfn := if b then some q else none } ns)) r)
  by_cases e : r = p
  · subst e; rw [Function.update_self, hs]; exact .sc _ _ _ ⟨rfl, rfl, rfl, id⟩
  · rw [Function.update_of_ne e]
    by_cases e' : r = q
    · subst e'; rw [Function.update_self, hn]; exact .ntfn _ _
    · rw [Function.update_of_ne e']; exact .same _

/-- **`sched_context_unbind_reply`** of an SC other than `idle_sc_ptr` keeps the invariants. -/
theorem scUnbRep_invA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p : ObjRef}
    {xs : SchedContext} {ns : Nat} (hk : σ.kheap p = some (.schedContext xs ns)) (hp : p ≠ idleScPtr)
    (hkr : ∀ R, xs.scReplies.head? = some R → ∃ xr, σ.kheap R = some (.reply xr)) :
    LoopInvA (unbRepStA σ p xs ns) m n ∧
      (unbRepStA σ p xs ns).schedulerAction = σ.schedulerAction := by
  cases hl : xs.scReplies with
  | nil => rw [unbRepStA_nil hl]; exact ⟨h, rfl⟩
  | cons R l =>
    obtain ⟨xr, hr⟩ := hkr R (by rw [hl]; rfl)
    have ne : p ≠ R := fun e => by rw [e, hr] at hk; cases hk
    rw [unbRepStA_cons hl, rscA_of hr]
    have h1 : LoopInvA (updKSc σ R (.reply { xr with replySc := none })) m n := by
      refine h.refK ⟨rfl, fun q => ?_, fun g => g.updNs R _ fun _ _ e => by cases e⟩
      show RefObjA (σ.kheap q) (Function.update σ.kheap R (some (.reply { xr with replySc := none })) q)
      by_cases e : q = R
      · subst e; rw [Function.update_self, hr]; exact .reply _ _
      · rw [Function.update_of_ne e]; exact .same _
    have hk1 : (updKSc σ R (.reply { xr with replySc := none })).kheap p = some (.schedContext xs ns) := by
      rw [updKSc_kheap, Function.update_of_ne ne]; exact hk
    exact ⟨(RStepA.updSc h1 (y := { xs with scReplies := [] }) hk1 hp rfl rfl rfl (Or.inl rfl)).inv, rfl⟩

/-- `sched_context_update_consumed` writes the SC's consumed time. -/
theorem updateConsumed_refKA (p : ObjRef) {σ : State Unit} {r : Time × State Unit}
    (hr : r ∈ (schedContextUpdateConsumed (Z := Unit) p σ).1) : RefK σ r.2 := by
  unfold schedContextUpdateConsumed at hr
  obtain ⟨sc, -, hr⟩ := eqPres_mem (getSchedContext_eqPres p) hr
  obtain ⟨c, -, hr⟩ := eqPres_mem (PresR.pure _) hr
  have upd : ∀ (v : Ticks) {w : Unit × State Unit},
      w ∈ (setScObjRef (Z := Unit) scConsumedUpdate p v σ).1 → RefK σ w.2 := by
    intro v w hw
    unfold setScObjRef at hw
    obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hw
    rw [ey]
    exact RefK.updSc hy ⟨rfl, rfl, rfl, id⟩ id
  split_ifs at hr
  all_goals
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    have : r.2 = a.2 := by
      have e : r = (_, a.2) := hr
      rw [e]
    rw [this]
    exact upd _ ha

/-- `sched_context_cancel_yield_to` writes the two yield links. -/
theorem cancelYieldTo_refKA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (schedContextCancelYieldTo (Z := Unit) t σ).1) : RefK σ r.2 := by
  unfold schedContextCancelYieldTo at hr
  have hg : PresR (@Eq (State Unit)) (getTcbObjRef (Z := Unit) Tcb.tcbYieldTo t) := by
    unfold getTcbObjRef; exact threadGet_eqPres _ t
  obtain ⟨yt, -, hr⟩ := eqPres_mem hg hr
  cases yt with
  | none =>
    have : r = ((), σ) := hr
    rw [this]
    exact RefK.refl σ
  | some p =>
    change r ∈ ((setScObjRef scYieldFromUpdate p none >>= fun _ => setTcbObjRef tcbYieldToUpdate t none) σ).1 at hr
    obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
    have A : RefK σ a.2 := by
      unfold setScObjRef at ha
      obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ ha
      rw [ey]
      exact RefK.updSc hy ⟨rfl, rfl, rfl, id⟩ id
    unfold setTcbObjRef at hr
    obtain ⟨z, hz, ez⟩ := threadSet_memA _ _ hr
    refine A.trans ?_
    rw [ez]
    refine ⟨rfl, fun q => ?_, fun g => g.updNs t _ fun _ _ e => by cases e⟩
    show RefObjA (a.2.kheap q) (Function.update a.2.kheap t _ q)
    by_cases e : q = t
    · subst e; rw [Function.update_self, hz]; exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · rw [Function.update_of_ne e]; exact .same _

/-- **`complete_yield_to`** of a thread yielding to `p`: only the consumed time, the thread's reply registers and the
two yield links change. -/
theorem completeYieldTo_refKA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hx : σ.kheap q = some (.tcb x)) (hyt : x.tcbYieldTo = some p) (hk : σ.kheap p = some (.schedContext y n))
    {r : Unit × State Unit} (hr : r ∈ (completeYieldTo (Z := Unit) q σ).1) : RefK σ r.2 := by
  have ne : q ≠ p := fun e => by rw [e, hk] at hx; cases hx
  unfold completeYieldTo getTcbObjRef at hr
  rw [nd_bind_oneSc (threadGet_eqSc _ hx), hyt] at hr
  change r ∈ ((setConsumed p q >>= fun _ => schedContextCancelYieldTo q) σ).1 at hr
  unfold setConsumed at hr
  rw [nd_bind_assocSc] at hr
  obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
  have C : RefK σ c.2 := updateConsumed_refKA p hc
  obtain ⟨tm, y', -, hup⟩ := yieldConsumed_viewA hk
  rw [hup] at hc
  have ec : c = (tm, updKSc σ p (.schedContext y' n)) := hc
  subst ec
  dsimp only at hr C
  have hz : (updKSc σ p (.schedContext y' n)).kheap q = some (.tcb x) := by
    rw [updKSc_kheap, Function.update_of_ne ne]; exact hx
  obtain ⟨z, hz', hrep⟩ : ∃ z : Tcb, TcbEqLA x z ∧
      replyFromKernel (Z := Unit) q (0, wordsFromTime tm) (updKSc σ p (.schedContext y' n)) =
        ({((), updKSc (updKSc σ p (.schedContext y' n)) q (.tcb z))}, False) :=
    ⟨yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 (ucast 64 tm)) msg_info_register
      (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩), ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩, yield_reply_wordA hz _⟩
  rw [nd_bind_oneSc hrep] at hr
  refine C.trans (RefK.trans ?_ (cancelYieldTo_refKA q hr))
  refine ⟨rfl, fun u => ?_, fun g => g.updNs q _ fun _ _ e => by cases e⟩
  show RefObjA ((updKSc σ p (.schedContext y' n)).kheap u)
    (Function.update (updKSc σ p (.schedContext y' n)).kheap q (some (.tcb z)) u)
  by_cases e : u = q
  · subst e; rw [Function.update_self, hz]; exact .tcb _ _ hz'
  · rw [Function.update_of_ne e]; exact .same _

/-- **The invariants across `sched_context_set_inactive`**: the SC at `p` keeps its thread and replies and is no
longer active. -/
theorem LoopInvA.inactScA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p : ObjRef}
    {x : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hpi : p ≠ idleScPtr) :
    LoopInvA (updKSc σ p (.schedContext (inactScA x) k)) m n := by
  obtain ⟨σ', eσ'⟩ : ∃ σ', σ' = updKSc σ p (.schedContext (Sched.inactScA x) k) := ⟨_, rfl⟩
  rw [← eσ']
  have far : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q e => by
    rw [eσ', updKSc_kheap, Function.update_of_ne e]
  have here : σ'.kheap p = some (.schedContext (Sched.inactScA x) k) := by
    rw [eσ', updKSc_kheap, Function.update_self]
  have hcur : σ'.curThread = σ.curThread := by rw [eσ']; rfl
  have hidle : σ'.idleThread = σ.idleThread := by rw [eσ']; rfl
  have hcsc : σ'.curSc = σ.curSc := by rw [eσ']; rfl
  have hrq : σ'.readyQueues = σ.readyQueues := by rw [eσ']; rfl
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [eσ']; rfl
  have hact : σ'.schedulerAction = σ.schedulerAction := by rw [eσ']; rfl
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [eσ']; rfl
  have tcbF : ∀ q y, σ.kheap q = some (.tcb y) → σ'.kheap q = some (.tcb y) := fun q y e => by
    have : q ≠ p := fun c => by rw [c, hk] at e; cases e
    rw [far q this]; exact e
  have tcbB : ∀ q y, σ'.kheap q = some (.tcb y) → σ.kheap q = some (.tcb y) := fun q y e => by
    have : q ≠ p := fun c => by rw [c, here] at e; cases e
    rw [far q this] at e; exact e
  have scF : ∀ q a j, σ.kheap q = some (.schedContext a j) → ∃ b, σ'.kheap q = some (.schedContext b j) ∧
      b.scTcb = a.scTcb ∧ b.scReplies = a.scReplies := fun q a j e => by
    by_cases c : q = p
    · subst c; rw [hk] at e; cases e; exact ⟨_, here, rfl, rfl⟩
    · exact ⟨a, by rw [far q c]; exact e, rfl, rfl⟩
  have scB : ∀ q b j, σ'.kheap q = some (.schedContext b j) → ∃ a, σ.kheap q = some (.schedContext a j) ∧
      b.scTcb = a.scTcb ∧ b.scReplies = a.scReplies ∧ (scActive b = true → b = a) := fun q b j e => by
    by_cases c : q = p
    · subst c; rw [here] at e; cases e
      exact ⟨x, hk, rfl, rfl, fun a => by simp [scActive, activeSc, Sched.inactScA] at a⟩
    · rw [far q c] at e; exact ⟨b, e, rfl, rfl, fun _ => rfl⟩
  have hct : ∀ j q, capTableAt j q σ' ↔ capTableAt j q σ := fun j q => by
    unfold capTableAt
    by_cases c : q = p
    · subst c; rw [here, hk]; simp
    · rw [far q c]
  have capB : ∀ q o b c, σ'.kheap q = some o → capOf o b = some c →
      ∃ o0, σ.kheap q = some o0 ∧ capOf o0 b = some c := fun q o b c e hc => by
    by_cases d : q = p
    · subst d; rw [here] at e; cases e; cases hc
    · rw [far q d] at e; exact ⟨o, e, hc⟩
  have specCap : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA
    by_cases c : sl.1 = p
    · rw [c, here, hk]
    · rw [far _ c]
  have CF := CurFactsA.back (σ := σ) (σ' := σ') ⟨h.sinv.zc, h.sinv.rlsRun, h.sinv.curScReady⟩
    (fun t ht => by rw [hrls] at ht; exact ht) (by rw [eσ']; rfl) hcsc (by rw [eσ']; rfl)
    (fun q y e => ⟨y, tcbB _ _ e, rfl⟩)
    (fun q x e _ => ⟨x, tcbF _ _ e, id⟩)
    (fun y k e => by
      obtain ⟨a, ha, -, -, fa⟩ := scB _ y k e
      refine ⟨a, ha, fun act => ?_⟩
      have := fa act
      subst this
      exact ⟨act, id⟩)
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by
            obtain ⟨a, ha⟩ := S.curTcb
            exact ⟨a, by rw [hcur]; exact tcbF _ _ ha⟩
          idleTcb := by
            obtain ⟨a, ha, hs⟩ := S.idleTcb
            exact ⟨a, by rw [hidle]; exact tcbF _ _ ha, hs⟩
          onlyIdle := fun t y hy hs => S.onlyIdle t y (tcbB _ _ hy) hs
          idleSc := by
            obtain ⟨a, y, j, h1, h2, h3, h4⟩ := S.idleSc
            obtain ⟨y', h3', et, -⟩ := scF _ _ _ h3
            exact ⟨a, y', j, by rw [hidle]; exact tcbF _ _ h1, h2, h3', by rw [hidle, et]; exact h4⟩
          curSc := by
            obtain ⟨y, j, hy⟩ := S.curSc
            obtain ⟨y', h', -⟩ := scF _ _ _ hy
            exact ⟨y', j, by rw [hcsc]; exact h'⟩
          ctQ := fun ha d q => by rw [hcur, hrq]; exact S.ctQ (hact.symm.trans ha) d q
          idleQ := fun d q => by rw [hrq]; exact S.idleQ d q
          rq := fun d q t ht => by
            rw [hrq] at ht
            obtain ⟨a, ha, hr⟩ := S.rq d q t ht
            exact ⟨a, tcbF _ _ ha, hr⟩
          rls := fun t ht => by
            rw [hrls] at ht
            obtain ⟨a, ha⟩ := S.rls t ht
            exact ⟨a, tcbF _ _ ha⟩
          rpos := fun q y j hy a => by
            obtain ⟨y0, hy0, -, -, e⟩ := scB q y j hy
            have e' := e a
            subst e'
            exact S.rpos q y j hy0 a
          zc := CF.1
          rlsRun := CF.2.1
          curScReady := CF.2.2
          faultSt := fun t y hy f => S.faultSt t y (tcbB _ _ hy) f
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi j hj => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun q o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hj; exact hdom irq hi j ((hct _ _).1 hj)
            · rw [hnode] at ho
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact hsl irq hi o0 b c h0 hc0
            · rw [hnode]
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact href q o0 b c h0 hc0 }
      sidle :=
        { f3 := fun c hc => by
            obtain ⟨a, ha, hs⟩ := h.sidle.f3 c hc
            exact ⟨a, tcbF _ _ ha, hs⟩
          f4 := fun y j hy => by
            obtain ⟨a, ha, -, er, -⟩ := scB _ y j hy
            rw [er]; exact h.sidle.f4 a j ha
          f5 := fun q y j hy he => by
            obtain ⟨a, ha, et, -⟩ := scB q y j hy
            rw [hidle, et] at he
            exact h.sidle.f5 q a j ha he
          f6 := h.sidle.f6.of_eq specCap
          f7 := fun y j hy => by
            rw [far _ (Ne.symm hpi)] at hy
            rw [show σ'.curTime = σ.curTime by rw [eσ']; rfl]
            exact h.sidle.f7 y j hy
          idleSlot := fun c hc => by
            obtain ⟨a, ha, -⟩ := h.sidle.f3 c hc
            exact (idleVtSameA (by rw [ha]; exact tcbF _ _ ha) (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)).1
          idleBound := fun c hc => by
            obtain ⟨a, ha, -⟩ := h.sidle.f3 c hc
            exact (idleVtSameA (by rw [ha]; exact tcbF _ _ ha) (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)).2 }
      sact :=
        { f1 := fun u eu => by
            rw [hact] at eu; rw [hcur, hidle]; exact h.sact.f1 u eu
          f2 := by
            obtain ⟨a, ha, hs⟩ := h.sact.f2
            exact ⟨a, by rw [hcur]; exact tcbF _ _ ha, hs⟩ } }

end

end Fl4ProofsA64.P3
