/-
P3 (aarch64, A64-P3 Stage 3, record edit #8b-A): **the schedule tail keeps `idle_sc_ptr` active and ready**
(`SIdleA.f7` across `schedule`). `awaken`, `checkDomainTime`, the thread selection and the timer keep the heap;
the SC switch's refill check is `RefK`; `commit_time` skips `idle_sc_ptr`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.Stage3SchedExitFrA
import Fl4ProofsA64.P3.Stage3SchedBindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3

noncomputable section

/-- Current SC, clock and the `idle_sc_ptr` object kept. -/
def IdleObjK (σ σ' : State Unit) : Prop :=
  σ'.curSc = σ.curSc ∧ σ'.curTime = σ.curTime ∧ σ'.kheap idleScPtr = σ.kheap idleScPtr

instance : PreO IdleObjK :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun a b => ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩⟩

theorem updateSchedContext_idleObjA (p : ObjRef) (f : SchedContext → SchedContext) (hp : p ≠ idleScPtr) :
    PresR IdleObjK (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, -, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact ⟨rfl, rfl, Function.update_of_ne (Ne.symm hp) _ _⟩

macro "idlek" hp:ident : tactic => `(tactic|
  repeat' (first
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | exact updateSchedContext_idleObjA _ _ $hp
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.whileLoop (fun _ => ?_) _
    | unfold updateRefillHd
    | unfold updateRefillTl
    | unfold refillAddTail
    | unfold refillPopHead
    | unfold getRefills
    | unfold getRefillHead
    | unfold getRefillTail
    | unfold refillSingle
    | unfold refillFull
    | unfold isRoundRobin
    | unfold getSchedContext
    | unfold getObject
    | unfold scheduleUsed
    | unfold handleOverrunWith
    | unfold chargeEntireHeadRefill
    | unfold headInsufficientLoopWith
    | unfold mergeNonoverlappingHeadRefill
    | dsimp only
    | split))

/-- The periodic charge of a current SC other than `idle_sc_ptr`. -/
theorem refillBudgetCheck_idleObjA (u : Ticks) {σ : State Unit} (h : σ.curSc ≠ idleScPtr)
    {r : Unit × State Unit} (hr : r ∈ (fl4RefillBudgetCheck (Z := Unit) u σ).1) : IdleObjK σ r.2 := by
  unfold fl4RefillBudgetCheck refillBudgetCheckWith at hr
  obtain ⟨c, hc, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ec : c = σ.curSc := congrArg Prod.fst (show (c, σ) = (σ.curSc, σ) from hc)
  have hp : c ≠ idleScPtr := ec ▸ h
  refine (?_ : PresR IdleObjK _) σ r hr
  idlek hp

theorem refillRoundRobin_idleObjA (u : Ticks) {σ : State Unit} (h : σ.curSc ≠ idleScPtr)
    {r : Unit × State Unit} (hr : r ∈ (refillBudgetCheckRoundRobin (Z := Unit) u σ).1) : IdleObjK σ r.2 := by
  unfold refillBudgetCheckRoundRobin at hr
  obtain ⟨c, hc, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ec : c = σ.curSc := congrArg Prod.fst (show (c, σ) = (σ.curSc, σ) from hc)
  have hp : c ≠ idleScPtr := ec ▸ h
  refine (?_ : PresR IdleObjK _) σ r hr
  idlek hp

/-- What the schedule tail keeps of `idle_sc_ptr` (record edit #8b-C2, item 11: `rdy` is `RdyA`, the idle and the
current SC's ready-head facts). -/
structure IdleScK (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  rm : ∀ y' n, σ'.kheap idleScPtr = some (.schedContext y' n) →
    ∃ y, σ.kheap idleScPtr = some (.schedContext y n) ∧ y'.scRefillMax = y.scRefillMax
  rdy : RdyA σ → RdyA σ'
  /-- (item 11) `cur_sc_in_release_q_imp_zero_consumed` is kept. -/
  zc : ZeroConsA σ → ZeroConsA σ'

instance : PreO IdleScK :=
  ⟨fun _ => ⟨rfl, fun y _ h => ⟨y, h, rfl⟩, id, id⟩, fun a b => ⟨b.time.trans a.time, fun y'' n h => by
    obtain ⟨y', h', e'⟩ := b.rm y'' n h
    obtain ⟨y, h0, e⟩ := a.rm y' n h'
    exact ⟨y, h0, e'.trans e⟩, fun g => b.rdy (a.rdy g), fun g => b.zc (a.zc g)⟩⟩

/-- A step keeping the heap, the clock, the current SC and the consumed time. -/
theorem IdleScK.ofObj {σ σ' : State Unit} (ht : σ'.curTime = σ.curTime) (hk : σ'.kheap = σ.kheap)
    (hs : σ'.curSc = σ.curSc) (hc : σ'.consumedTime = σ.consumedTime)
    (hr : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue) : IdleScK σ σ' :=
  ⟨ht, fun y _ h => ⟨y, by rw [← hk]; exact h, rfl⟩, RdyA.ofFrameA hk ht hc hs, fun g =>
    ZeroConsA.back g hr hc hs fun t x' hx => ⟨x', by rw [← hk]; exact hx, rfl⟩⟩

/-- A step zeroing the consumed time and keeping the clock and the `idle_sc_ptr` object. -/
theorem IdleScK.ofIdleObj {σ σ' : State Unit} (ht : σ'.curTime = σ.curTime)
    (e : σ'.kheap idleScPtr = σ.kheap idleScPtr) (hc : σ'.consumedTime = 0) : IdleScK σ σ' :=
  ⟨ht, fun y _ h => ⟨y, by rw [← e]; exact h, rfl⟩, fun g =>
    ⟨fun y n h => by rw [ht]; exact g.1 y n (by rw [← e]; exact h), fun hne => absurd hc hne⟩,
    fun _ _ _ _ _ _ => hc⟩

/-- A step after `K` that keeps the heap and the clock and zeroes the consumed time. -/
theorem IdleScK.zeroCons {σ σ1 σ2 : State Unit} (K : IdleScK σ σ1) (hk : σ2.kheap = σ1.kheap)
    (ht : σ2.curTime = σ1.curTime) (hc : σ2.consumedTime = 0) : IdleScK σ σ2 :=
  PreO.trans K (IdleScK.ofIdleObj ht (by rw [hk]) hc)

theorem IdleScK.ofSf {α : Type} {m : SMonad Unit α} (h : PresR SfKeepA m) : PresR IdleScK m :=
  fun s x hx => IdleScK.ofObj (h s x hx).time (h s x hx).kh (h s x hx).csc (h s x hx).used (h s x hx).rls

theorem IdleScK.ofRefK {σ σ' : State Unit} (h : RefK σ σ') : IdleScK σ σ' := by
  refine ⟨by rw [h.1], fun y' n e => ?_, h.2.2, fun g => ZeroConsA.back g (fun t ht => by rw [h.1] at ht; exact ht)
    (by rw [h.1]) (by rw [h.1]) fun t x' hx => ?_⟩
  · obtain ⟨x, hx, g⟩ := (h.2.1 idleScPtr).scB e
    exact ⟨x, hx, g.2.2.1⟩
  · obtain ⟨x, hx0, g⟩ := (h.2.1 t).tcbB hx
    exact ⟨x, hx0, g.2.1.symm⟩

/-- `commit_time` keeps `idle_sc_ptr` and ends with no time consumed. -/
theorem fl4CommitTime_idleConsA {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (fl4CommitTime (Z := Unit) σ).1) : IdleScK σ r.2 ∧ r.2.consumedTime = 0 := by
  unfold fl4CommitTime at hr
  obtain ⟨c, hc, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ec : c = σ.curSc := congrArg Prod.fst (show (c, σ) = (σ.curSc, σ) from hc)
  obtain ⟨act, -, hr⟩ := eqPres_mem (by unfold getScActive; eqpres) hr
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  have e : r = ((), { σ1 with consumedTime := 0 }) := h2
  have K : IdleObjK σ σ1 := by
    unfold NonDet.when at h1
    split_ifs at h1 with g
    swap
    · have e : σ1 = σ := (Prod.mk.inj (show (u, σ1) = ((), σ) from h1)).2
      rw [e]; exact PreO.refl σ
    have hp : c ≠ idleScPtr := g.2
    have hs : σ.curSc ≠ idleScPtr := ec ▸ hp
    obtain ⟨used, -, h1⟩ := eqPres_mem (PresR.gets _) h1
    obtain ⟨⟨v, σ2⟩, h3, h4⟩ := mem_bindA.1 h1
    have K2 : IdleObjK σ2 σ1 := updateSchedContext_idleObjA c _ hp σ2 _ h4
    have K1 : IdleObjK σ σ2 := by
      split_ifs at h3
      swap
      · have e : σ2 = σ := (Prod.mk.inj (show (v, σ2) = ((), σ) from h3)).2
        rw [e]; exact PreO.refl σ
      obtain ⟨robin, -, h3⟩ := eqPres_mem (by unfold isRoundRobin getSchedContext getObject; eqpres) h3
      split at h3
      · exact refillRoundRobin_idleObjA _ hs h3
      · exact refillBudgetCheck_idleObjA _ hs h3
    exact PreO.trans K1 K2
  rw [e]
  exact ⟨IdleScK.ofIdleObj K.2.1 K.2.2 rfl, rfl⟩

theorem fl4CommitTime_idleScA : PresR IdleScK (fl4CommitTime (Z := Unit)) := fun _ _ hr =>
  (fl4CommitTime_idleConsA hr).1

theorem fl4SwitchSchedContext_idleScA : PresR IdleScK (fl4SwitchSchedContext (Z := Unit)) := by
  intro σ r hr
  unfold fl4SwitchSchedContext at hr
  obtain ⟨s0, h0, hr⟩ := eqPres_mem (PresR.get : PresR (@Eq (State Unit)) NonDet.get) hr
  have es : s0 = σ := congrArg Prod.fst (show (s0, σ) = (σ, σ) from h0)
  subst es
  obtain ⟨target, -, hr⟩ := eqPres_mem (by unfold getTcbObjRef threadGet; eqpres) hr
  obtain ⟨⟨u1, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
  -- the cond block: nothing, or the timer flag set and the refill check (which keeps the flag)
  have A : (target = s0.curSc ∧ σ1 = s0) ∨
      (target ≠ s0.curSc ∧ IdleScK s0 σ1 ∧ σ1.reprogramTimer = true) := by
    unfold NonDet.when at h1
    split_ifs at h1 with g
    · right
      refine ⟨g, ?_⟩
      obtain ⟨⟨u2, σm⟩, hm, h2⟩ := mem_bindA.1 h1
      have em : σm = { s0 with reprogramTimer := true } := (Prod.mk.inj (show (u2, σm) = _ from hm)).2
      have R1 : RefK σm σ1 := ifCondRefillUnblockCheck_refK _ _ _ σm _ h2
      have T1 : TmKeepA σm σ1 :=
        (inferInstance : TmInst (ifCondRefillUnblockCheck (Z := Unit) (some target) none none)).pres σm _ h2
      refine ⟨?_, T1.rep (by rw [em])⟩
      have K0 : IdleScK s0 σm := by rw [em]; exact IdleScK.ofObj rfl rfl rfl rfl (fun _ h => h)
      exact PreO.trans K0 (IdleScK.ofRefK R1)
    · left
      exact ⟨not_not.1 g, (Prod.mk.inj (show (u1, σ1) = ((), s0) from h1)).2⟩
  obtain ⟨rp, hrp, hr⟩ := eqPres_mem (PresR.gets _) hr
  have erp : rp = σ1.reprogramTimer := congrArg Prod.fst (show (rp, σ1) = (σ1.reprogramTimer, σ1) from hrp)
  obtain ⟨⟨u3, σ2⟩, h2, h3⟩ := mem_bindA.1 hr
  have e : r = ((), { σ2 with curSc := target }) := h3
  have K1 : IdleScK s0 σ1 := by
    rcases A with ⟨-, e1⟩ | ⟨-, K, -⟩
    · rw [e1]; exact PreO.refl s0
    · exact K
  unfold NonDet.when at h2
  split_ifs at h2 with g
  · obtain ⟨K2, c0⟩ := fl4CommitTime_idleConsA h2
    rw [e]
    exact IdleScK.zeroCons (PreO.trans K1 K2) rfl rfl c0
  · have e2 : σ2 = σ1 := (Prod.mk.inj (show (u3, σ2) = ((), σ1) from h2)).2
    rcases A with ⟨ht, e1⟩ | ⟨-, -, hrep⟩
    · rw [e, e2, e1]
      exact IdleScK.ofObj rfl rfl ht rfl (fun _ h => h)
    · exact absurd (erp.trans hrep) g

/-- **The schedule tail keeps `idle_sc_ptr` active and ready.** -/
theorem schedTail_idleScA (limit : Nat) (timer : State Unit → Fl4TimerView) {σ1 τ : State Unit}
    (h : ((), τ) ∈ (SchedTail limit timer σ1).1) : IdleScK σ1 τ := by
  have P : PresR IdleScK (SchedTail limit timer) := by
    unfold SchedTail
    refine PresR.bind (IdleScK.ofSf (inferInstance : SfKInst (awaken (Z := Unit))).pres) (fun _ =>
      PresR.bind (IdleScK.ofSf (inferInstance : SfKInst (checkDomainTime (Z := Unit))).pres) (fun _ =>
        PresR.bind (IdleScK.ofSf (fl4SelectThread_qkA limit)) (fun _ => ?_)))
    unfold fl4ScAndTimer
    refine PresR.bind fl4SwitchSchedContext_idleScA (fun _ =>
      PresR.bind (IdleScK.ofSf (inferInstance : SfKInst (NonDet.gets _)).pres) (fun _ => PresR.when ?_))
    exact PresR.bind (IdleScK.ofSf (inferInstance : SfKInst (fl4SetNextInterrupt (Z := Unit) timer)).pres)
      (fun _ => PresR.modify _ (fun s => IdleScK.ofObj (σ := s) rfl rfl rfl rfl (fun _ h => h)))
  exact P σ1 _ h

end

end Fl4ProofsA64.P3.Sched
