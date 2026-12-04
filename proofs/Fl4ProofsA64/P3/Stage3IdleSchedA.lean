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

/-- What the schedule tail keeps of `idle_sc_ptr`. -/
structure IdleScK (σ σ' : State Unit) : Prop where
  time : σ'.curTime = σ.curTime
  rm : ∀ y' n, σ'.kheap idleScPtr = some (.schedContext y' n) →
    ∃ y, σ.kheap idleScPtr = some (.schedContext y n) ∧ y'.scRefillMax = y.scRefillMax
  rdy : IdleRdyA σ → IdleRdyA σ'

instance : PreO IdleScK :=
  ⟨fun _ => ⟨rfl, fun y _ h => ⟨y, h, rfl⟩, id⟩, fun a b => ⟨b.time.trans a.time, fun y'' n h => by
    obtain ⟨y', h', e'⟩ := b.rm y'' n h
    obtain ⟨y, h0, e⟩ := a.rm y' n h'
    exact ⟨y, h0, e'.trans e⟩, fun g => b.rdy (a.rdy g)⟩⟩

theorem IdleScK.ofObj {σ σ' : State Unit} (ht : σ'.curTime = σ.curTime)
    (e : σ'.kheap idleScPtr = σ.kheap idleScPtr) : IdleScK σ σ' :=
  ⟨ht, fun y _ h => ⟨y, by rw [← e]; exact h, rfl⟩, fun g y n h => by
    rw [ht]; exact g y n (by rw [← e]; exact h)⟩

theorem IdleScK.ofSf {α : Type} {m : SMonad Unit α} (h : PresR SfKeepA m) : PresR IdleScK m :=
  fun s x hx => IdleScK.ofObj (h s x hx).time (by rw [(h s x hx).kh])

theorem IdleScK.ofRefK {σ σ' : State Unit} (h : RefK σ σ') : IdleScK σ σ' := by
  refine ⟨by rw [h.1], fun y' n e => ?_, h.2.2⟩
  obtain ⟨x, hx, g⟩ := (h.2.1 idleScPtr).scB e
  exact ⟨x, hx, g.2.2.1⟩

theorem fl4CommitTime_idleScA : PresR IdleScK (fl4CommitTime (Z := Unit)) := by
  intro σ r hr
  unfold fl4CommitTime at hr
  obtain ⟨c, hc, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ec : c = σ.curSc := congrArg Prod.fst (show (c, σ) = (σ.curSc, σ) from hc)
  obtain ⟨act, -, hr⟩ := eqPres_mem (by unfold getScActive; eqpres) hr
  obtain ⟨⟨u, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
  have last : IdleScK σ1 r.2 := by
    have e : r = ((), { σ1 with consumedTime := 0 }) := h2
    rw [e]; exact IdleScK.ofObj rfl rfl
  refine PreO.trans ?_ last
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
  have K := PreO.trans K1 K2
  exact IdleScK.ofObj K.2.1 K.2.2

theorem fl4SwitchSchedContext_idleScA : PresR IdleScK (fl4SwitchSchedContext (Z := Unit)) := by
  unfold fl4SwitchSchedContext
  have rd : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR IdleScK m :=
    fun h s x hx => by rw [← h s x hx]; exact PreO.refl s
  refine PresR.bind (rd (fun s x hx => by
    have e : x = (s, s) := hx
    rw [e])) (fun _ => ?_)
  refine PresR.bind (rd (by unfold getTcbObjRef threadGet; eqpres)) (fun target => ?_)
  refine PresR.bind (PresR.when ?_) (fun _ => PresR.bind (IdleScK.ofSf (inferInstance : SfKInst (NonDet.gets _)).pres)
    (fun _ => PresR.bind (PresR.when fl4CommitTime_idleScA) (fun _ =>
      PresR.modify _ (fun s => IdleScK.ofObj (σ := s) rfl rfl))))
  refine PresR.bind (PresR.modify _ (fun s => IdleScK.ofObj (σ := s) rfl rfl)) (fun _ => ?_)
  intro σ r hr
  refine IdleScK.ofRefK ?_
  unfold ifConstantBandwidthRefillUnblockCheck at hr
  exact ifCondRefillUnblockCheck_refK _ _ _ σ r hr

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
      (fun _ => PresR.modify _ (fun s => IdleScK.ofObj (σ := s) rfl rfl))
  exact P σ1 _ h

end

end Fl4ProofsA64.P3.Sched
