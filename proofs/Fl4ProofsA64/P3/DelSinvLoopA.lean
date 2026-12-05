/-
P3 (aarch64, delete hooks W3, contract §47 / §51): **`SInvXA ∧ SIdleA ∧ SActA` across the spec's
`cancel_all_signals`**, on the spec definitions alone (no concrete program).

* `RefK σ σ'`: a step that only replaces notifications, or SCs' refill lists keeping non-emptiness (the notification
  dequeue and the sporadic `refill_unblock_check`; the latter is the "refill check keeps `rpos`" lemma of §51).
* `QueueE P σ σ'`: a step that only writes the scheduler action and enqueues threads satisfying `P` into ready
  queues (`possible_switch_to`, `reschedule_required`).
* `cancelAllSignals_invA`: every outcome keeps `LoopInvA` (the three invariants), given that the queued threads are
  distinct TCBs blocked on a notification (from `NtfnStateRel` at the hook).

No named premise; new module.
-/
import Fl4ProofsA64.P3.NtfnCancelAllA
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.SpecFrameCalcA
import Fl4ProofsA64.P3.Stage3TA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## The two spec step shapes -/

/-- The TCB fields the three invariants read. -/
def TcbEqLA (x y : Tcb) : Prop :=
  y.tcbState = x.tcbState ∧ y.tcbSchedContext = x.tcbSchedContext ∧ tcbCnodeMap y = tcbCnodeMap x ∧
    y.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧ (y.tcbFault = x.tcbFault ∨ y.tcbFault = none)

/-- The SC fields the three invariants read (a non-empty refill list stays non-empty). -/
def ScEqLA (x y : SchedContext) : Prop :=
  y.scTcb = x.scTcb ∧ y.scReplies = x.scReplies ∧ y.scRefillMax = x.scRefillMax ∧
    (x.scRefills ≠ [] → y.scRefills ≠ [])

/-- The object changes of the finaliser's unlinks, dequeue and refill check. -/
inductive RefObjA : Option KernelObject → Option KernelObject → Prop
  | same (o : Option KernelObject) : RefObjA o o
  | ntfn (a b : Notification) : RefObjA (some (.notification a)) (some (.notification b))
  | tcb (x y : Tcb) (h : TcbEqLA x y) : RefObjA (some (.tcb x)) (some (.tcb y))
  | sc (x y : SchedContext) (k : Nat) (h : ScEqLA x y) :
      RefObjA (some (.schedContext x k)) (some (.schedContext y k))
  | ep (a b : Endpoint) : RefObjA (some (.endpoint a)) (some (.endpoint b))
  | reply (a b : Reply) : RefObjA (some (.reply a)) (some (.reply b))

theorem RefObjA.trans {a b c : Option KernelObject} (h1 : RefObjA a b) (h2 : RefObjA b c) : RefObjA a c := by
  cases h1 with
  | same => exact h2
  | ntfn x y =>
    cases h2 with
    | same => exact .ntfn _ _
    | ntfn _ z => exact .ntfn _ _
  | tcb x y h =>
    cases h2 with
    | same => exact .tcb _ _ h
    | tcb _ z h' =>
      exact .tcb _ _ ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
        by rcases h'.2.2.2.2 with e1 | e1
           · rcases h.2.2.2.2 with e2 | e2
             · exact Or.inl (e1.trans e2)
             · exact Or.inr (e1.trans e2)
           · exact Or.inr e1⟩
  | sc x y k h =>
    cases h2 with
    | same => exact .sc _ _ _ h
    | sc _ z _ h' =>
      exact .sc _ _ _ ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun e => h'.2.2.2 (h.2.2.2 e)⟩
  | ep a b =>
    cases h2 with
    | same => exact .ep _ _
    | ep _ z => exact .ep _ _
  | reply a b =>
    cases h2 with
    | same => exact .reply _ _
    | reply _ z => exact .reply _ _

/-- A TCB of the new state is an old TCB (or the object is unchanged). -/
theorem RefObjA.tcbF {a b : Option KernelObject} (h : RefObjA a b) {x : Tcb} (e : a = some (.tcb x)) :
    ∃ y, b = some (.tcb y) ∧ TcbEqLA x y := by
  cases h with
  | same => exact ⟨x, e, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | ntfn => cases e
  | tcb x' y h => cases e; exact ⟨y, rfl, h⟩
  | sc => cases e
  | ep => cases e
  | reply => cases e

theorem RefObjA.tcbB {a b : Option KernelObject} (h : RefObjA a b) {y : Tcb} (e : b = some (.tcb y)) :
    ∃ x, a = some (.tcb x) ∧ TcbEqLA x y := by
  cases h with
  | same => exact ⟨y, e, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | ntfn => cases e
  | tcb x y' h => cases e; exact ⟨x, rfl, h⟩
  | sc => cases e
  | ep => cases e
  | reply => cases e

theorem RefObjA.scF {a b : Option KernelObject} (h : RefObjA a b) {x : SchedContext} {k : Nat}
    (e : a = some (.schedContext x k)) : ∃ y, b = some (.schedContext y k) ∧ ScEqLA x y := by
  cases h with
  | same => exact ⟨x, e, rfl, rfl, rfl, id⟩
  | ntfn => cases e
  | tcb => cases e
  | sc x' y k' h => cases e; exact ⟨y, rfl, h⟩
  | ep => cases e
  | reply => cases e

theorem RefObjA.scB {a b : Option KernelObject} (h : RefObjA a b) {y : SchedContext} {k : Nat}
    (e : b = some (.schedContext y k)) : ∃ x, a = some (.schedContext x k) ∧ ScEqLA x y := by
  cases h with
  | same => exact ⟨y, e, rfl, rfl, rfl, id⟩
  | ntfn => cases e
  | tcb => cases e
  | sc x y' k' h => cases e; exact ⟨x, rfl, h⟩
  | ep => cases e
  | reply => cases e

/-- (record edit #8b) `idle_sc_ptr`'s head refill is ready. -/
def IdleRdyA (σ : State Unit) : Prop :=
  ∀ y n, σ.kheap idleScPtr = some (.schedContext y n) → (refillHd y).rTime ≤ σ.curTime

/-- An update of an object that leaves an SC with an unready head nowhere new at `idle_sc_ptr`. -/
theorem IdleRdyA.updA {σ : State Unit} (h : IdleRdyA σ) (p : ObjRef) (o : KernelObject)
    (ho : p = idleScPtr → ∀ y n, o = .schedContext y n → (refillHd y).rTime ≤ σ.curTime) :
    IdleRdyA { σ with kheap := Function.update σ.kheap p (some o) } := fun y n g => by
  change Function.update σ.kheap p (some o) idleScPtr = _ at g
  change (refillHd y).rTime ≤ σ.curTime
  by_cases e : idleScPtr = p
  · rw [e, Function.update_self] at g
    exact ho e.symm y n (Option.some.inj g)
  · rw [Function.update_of_ne e] at g
    exact h y n g

theorem refillReady_iffA {t : Time} {r : Refill} : refillReady t r = true ↔ r.rTime ≤ t := by
  simp [refillReady, refillReady']

/-- (record edit #8b-C2, item 11) Both ready-head facts: `idle_sc_ptr`'s and the current SC's (`CurRdyA`). -/
def RdyA (σ : State Unit) : Prop := IdleRdyA σ ∧ CurRdyA σ

/-- (item 11) The two ready-head facts at a state: the idle SC's from `SIdleA.f7`, the current SC's from `SInvXA`. -/
theorem _root_.Fl4ProofsA64.P3.SIdleA.rdyA {σ : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (g : SInvXA σ m n) : RdyA σ :=
  ⟨fun y k hy => (h.f7 y k hy).2, g.curScReady⟩

/-- An update of an object to a non-SC object keeps both. -/
theorem RdyA.updNs {σ : State Unit} (h : RdyA σ) (p : ObjRef) (o : KernelObject)
    (hn : ∀ y n, o ≠ .schedContext y n) : RdyA { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨h.1.updA p o (fun _ y n e => absurd e (hn y n)), fun hc y k hy a => ?_⟩
  change Function.update σ.kheap p (some o) σ.curSc = _ at hy
  by_cases e : σ.curSc = p
  · rw [e, Function.update_self] at hy
    exact absurd (Option.some.inj hy) (hn y k)
  · rw [Function.update_of_ne e] at hy
    exact h.2 hc y k hy a

/-- An update of an SC that keeps its activity and keeps a ready head ready keeps both. -/
theorem RdyA.updSc {σ : State Unit} (h : RdyA σ) {p : ObjRef} {y y' : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (hm : y'.scRefillMax = y.scRefillMax)
    (hr : (refillHd y).rTime ≤ σ.curTime → (refillHd y').rTime ≤ σ.curTime) :
    RdyA { σ with kheap := Function.update σ.kheap p (some (.schedContext y' n)) } := by
  refine ⟨h.1.updA p _ fun ep z k e => by cases e; exact hr (h.1 y n (by rw [← ep]; exact hk)), fun hc y1 k hy a => ?_⟩
  change Function.update σ.kheap p (some (.schedContext y' n)) σ.curSc = _ at hy
  by_cases e : σ.curSc = p
  · rw [e, Function.update_self] at hy
    obtain ⟨rfl, rfl⟩ : y' = y1 ∧ n = k := by
      have := Option.some.inj hy
      injection this with h1 h2
      exact ⟨h1, h2⟩
    have a0 : scActive y = true := by
      have : scActive y' = scActive y := by show activeSc _ = activeSc _; rw [hm]
      rw [← this]; exact a
    have h0 := h.2 hc y n (by rw [e]; exact hk) a0
    exact refillReady_iffA.2 (hr (refillReady_iffA.1 h0))
  · rw [Function.update_of_ne e] at hy
    exact h.2 hc y1 k hy a

/-- `RdyA` across a step keeping the kernel heap, the time, the consumed time and the current SC. -/
theorem RdyA.ofFrameA {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap) (ht : σ'.curTime = σ.curTime)
    (hc : σ'.consumedTime = σ.consumedTime) (hs : σ'.curSc = σ.curSc) (g : RdyA σ) : RdyA σ' :=
  ⟨fun y n h => by rw [ht]; exact g.1 y n (by rw [← hk]; exact h), fun hne y k hy a => by
    rw [hc] at hne
    rw [hs, hk] at hy
    rw [ht]
    exact g.2 hne y k hy a⟩

/-- Only notifications and refill lists change (and the timer flag); (record edit #8b) a ready `idle_sc_ptr` head
stays ready; (item 11) so does the current SC's, with time consumed. -/
def RefK (σ σ' : State Unit) : Prop :=
  σ' = { σ with kheap := σ'.kheap, reprogramTimer := σ'.reprogramTimer } ∧ (∀ p, RefObjA (σ.kheap p) (σ'.kheap p)) ∧
    (RdyA σ → RdyA σ')

theorem RefK.refl (σ : State Unit) : RefK σ σ := ⟨rfl, fun _ => .same _, id⟩

theorem RefK.trans {σ1 σ2 σ3 : State Unit} (h1 : RefK σ1 σ2) (h2 : RefK σ2 σ3) : RefK σ1 σ3 := by
  refine ⟨?_, fun p => (h1.2.1 p).trans (h2.2.1 p), fun g => h2.2.2 (h1.2.2 g)⟩
  have a := h1.1
  have b := h2.1
  rw [a] at b
  exact b

instance : PreO RefK := ⟨RefK.refl, RefK.trans⟩

instance : PreO (@Eq (State Unit)) := ⟨fun _ => rfl, fun h1 h2 => h1.trans h2⟩

/-- Only the scheduler action and the ready queues change; every new queue member is old or satisfies `P`. -/
def QueueE (P : ObjRef → Prop) (σ σ' : State Unit) : Prop :=
  σ' = { σ with readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction } ∧
    ∀ d p y, y ∈ σ'.readyQueues d p → y ∈ σ.readyQueues d p ∨ P y

/-! ## Reads -/

theorem updateSchedContext_memA (p : ObjRef) (f : SchedContext → SchedContext) {σ : State Unit}
    {r : Unit × State Unit} (hr : r ∈ (updateSchedContext (Z := Unit) p f σ).1) :
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧
      r.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext (f y) n)) } := by
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', -, hr2⟩ := setObject_memA h
      exact ⟨sc, n, rfl, hr2⟩
    | _ => exact absurd h (Set.notMem_empty _)

macro "eqpres" : tactic => `(tactic|
  repeat' (first
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | dsimp only
    | split))

theorem getObject_eqPres (p : ObjRef) : PresR (@Eq (State Unit)) (getObject (Z := Unit) p) := by
  unfold getObject; exact PresR.getsThe _

theorem getSchedContext_eqPres (p : ObjRef) : PresR (@Eq (State Unit)) (getSchedContext (Z := Unit) p) := by
  unfold getSchedContext
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem threadGet_eqPres {α : Type} (f : Tcb → α) (t : ObjRef) :
    PresR (@Eq (State Unit)) (threadGet (Z := Unit) f t) := by
  unfold threadGet; eqpres

theorem getScRefillReady_eqPres (p : ObjRef) : PresR (@Eq (State Unit)) (getScRefillReady (Z := Unit) p) := by
  unfold getScRefillReady; exact PresR.getsThe _

theorem getScRefillSufficient_eqPres (p : ObjRef) (u : Ticks) :
    PresR (@Eq (State Unit)) (getScRefillSufficient (Z := Unit) p u) := by
  unfold getScRefillSufficient; exact PresR.getsThe _

theorem eqPres_mem {α β : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m)
    {f : α → NonDet (State Unit) β} {σ : State Unit} {r : β × State Unit} (hr : r ∈ ((m >>= f) σ).1) :
    ∃ a, (a, σ) ∈ (m σ).1 ∧ r ∈ (f a σ).1 := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have e : σ = x.2 := h σ x hx
  refine ⟨x.1, ?_, ?_⟩
  · rw [show (x.1, σ) = x from Prod.ext rfl e]; exact hx
  · rw [← e] at hr; exact hr

/-! ## The refill check -/

theorem RefK.updSc {σ : State Unit} {p : ObjRef} {y y' : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (h : ScEqLA y y')
    (hr : (refillHd y).rTime ≤ σ.curTime → (refillHd y').rTime ≤ σ.curTime) :
    RefK σ { σ with kheap := Function.update σ.kheap p (some (.schedContext y' n)) } := by
  refine ⟨rfl, fun q => ?_, fun g => g.updSc hk h.2.2.1 hr⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.schedContext y' n)) q)
  by_cases e : q = p
  · subst e; rw [Function.update_self, hk]; exact .sc _ _ _ h
  · rw [Function.update_of_ne e]; exact .same _

theorem updateRefillHd_refK (p : ObjRef) (f : Refill → Refill) {σ : State Unit}
    (hf : ∀ x : Refill, x.rTime ≤ σ.curTime → (f x).rTime ≤ σ.curTime) {r : Unit × State Unit}
    (hr : r ∈ (updateRefillHd (Z := Unit) p f σ).1) : RefK σ r.2 := by
  unfold updateRefillHd at hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p _ hr
  rw [e]
  exact RefK.updSc hk ⟨rfl, rfl, rfl, fun _ => List.cons_ne_nil _ _⟩ (hf _)

/-- Popping the head and rewriting the new head keeps a non-empty refill list (it ends non-empty). -/
theorem mergeOverlappingRefills_refK (p : ObjRef) : PresR RefK (mergeOverlappingRefills (Z := Unit) p) := by
  intro σ r hr
  unfold mergeOverlappingRefills refillPopHead at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨hd, hhd, hx⟩ := mem_bindA.1 hx
  have ehd : σ = hd.2 := by
    have : PresR (@Eq (State Unit)) (getRefillHead (Z := Unit) p) := by
      unfold getRefillHead; exact PresR.getsThe _
    exact this σ hd hhd
  rw [← ehd] at hx
  obtain ⟨u, hu, hx⟩ := mem_bindA.1 hx
  have ex : x.2 = u.2 := by
    have : x = (hd.1, u.2) := hx
    rw [this]
  obtain ⟨y, n, hk, e1⟩ := updateSchedContext_memA p _ hu
  rw [ex] at hr
  unfold updateRefillHd at hr
  obtain ⟨y', n', hk', e2⟩ := updateSchedContext_memA p _ hr
  rw [e1] at hk' e2
  simp only [Function.update_self] at hk'
  injection hk' with hk'
  injection hk' with hy hn
  subst hn
  rw [e2]
  simp only [Function.update_idem]
  rw [← hy]
  have ehv : hd.1 = refillHd y := by
    by_cases ne : y.scRefills = []
    · exfalso
      have rn : readRefillHead (Z := Unit) p σ = none := by
        show Option.bind (readSchedContext p σ) (fun sc => Option.bind (Fl4Spec.Lookup.oassert (sc.scRefills ≠ []) σ)
          (fun _ => Fl4Spec.Lookup.oreturn (refillHd sc) σ)) = _
        rw [Sched.readSchedContext_eqA hk]
        simp [Fl4Spec.Lookup.oassert, ne, Fl4Spec.Lookup.ofail]
      have g := hhd
      simp [getRefillHead, Fl4Spec.NonDet.getsThe, rn, Fl4Spec.NonDet.assertOpt, Fl4Spec.NonDet.fail] at g
    · have g := hhd
      rw [Sched.getRefillHead_eqA hk ne] at g
      exact congrArg Prod.fst g
  have ex1 : x.1 = hd.1 := by
    have t : x = (hd.1, u.2) := hx
    rw [t]
  refine RefK.updSc hk ⟨rfl, rfl, rfl, fun _ => List.cons_ne_nil _ _⟩ (fun g => ?_)
  show x.1.rTime ≤ σ.curTime
  rw [ex1, ehv]; exact g

theorem refillHeadOverlappingLoop_refK (p : ObjRef) :
    PresR RefK (refillHeadOverlappingLoop (Z := Unit) p) := by
  unfold refillHeadOverlappingLoop
  exact PresR.whileLoop (fun _ => mergeOverlappingRefills_refK p) _

theorem eqPres_refK {α : Type} {m : NonDet (State Unit) α} (h : PresR (@Eq (State Unit)) m) : PresR RefK m :=
  fun s x hx => by rw [← h s x hx]; exact RefK.refl s

theorem refillUnblockCheck_refK (p : ObjRef) : PresR RefK (refillUnblockCheck (Z := Unit) p) := by
  unfold refillUnblockCheck
  refine PresR.bind (eqPres_refK ?_) (fun _ => PresR.bind (eqPres_refK (getScRefillReady_eqPres p)) (fun _ => ?_))
  · unfold isRoundRobin
    exact PresR.bind (getSchedContext_eqPres p) (fun _ => PresR.pure _)
  refine PresR.when ?_
  intro σ r hr
  obtain ⟨ct, hct, hr⟩ := eqPres_mem (PresR.gets _) hr
  have ect : ct = σ.curTime := congrArg Prod.fst (show (ct, σ) = (σ.curTime, σ) from hct)
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have R1 : RefK σ u.2 := updateRefillHd_refK _ _ (fun _ _ => by rw [ect]; exact BitVec.le_refl _) hu
  have rest : PresR RefK (NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) >>= fun _ =>
      refillHeadOverlappingLoop (Z := Unit) p) :=
    PresR.bind (PresR.modify _ (fun σ => ⟨rfl, fun _ => .same _, id⟩)) (fun _ => refillHeadOverlappingLoop_refK p)
  exact R1.trans (rest u.2 r hr)

theorem ifCondRefillUnblockCheck_refK (o : Option ObjRef) (a b : Option Bool) :
    PresR RefK (ifCondRefillUnblockCheck (Z := Unit) o a b) := by
  unfold ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    show PresR RefK (_ >>= _)
    refine PresR.bind (eqPres_refK (getSchedContext_eqPres p)) (fun _ => ?_)
    refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.pure _) (fun _ => ?_))
    exact PresR.when (PresR.when (refillUnblockCheck_refK p))

/-! ## The scheduler steps -/

theorem tcbSchedEnqueue_memA {a b : ObjRef} {q : List ObjRef} (h : b ∈ tcbSchedEnqueue a q) : b = a ∨ b ∈ q := by
  unfold tcbSchedEnqueue at h
  split_ifs at h
  · exact Or.inr h
  · exact (List.mem_cons.1 h)

theorem tcbSchedAction_enq_memA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue t σ).1) :
    QueueE (fun y => y = t) σ r.2 ∧ r.2.schedulerAction = σ.schedulerAction := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    have := congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
    exact this
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedEnqueue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedEnqueue t q else σ.readyQueues d' p }) := hr
  rw [er]
  refine ⟨⟨rfl, fun d' p y hy => ?_⟩, rfl⟩
  simp only at hy
  split_ifs at hy with h
  · rcases tcbSchedEnqueue_memA hy with e | e
    · exact Or.inr e
    · rw [eq] at e; rw [h.1, h.2]; exact Or.inl e
  · exact Or.inl hy

theorem QueueE.refl (P : ObjRef → Prop) (σ : State Unit) : QueueE P σ σ := ⟨rfl, fun _ _ _ h => Or.inl h⟩

theorem QueueE.trans {P : ObjRef → Prop} {σ1 σ2 σ3 : State Unit} (h1 : QueueE P σ1 σ2) (h2 : QueueE P σ2 σ3) :
    QueueE P σ1 σ3 := by
  refine ⟨?_, fun d p y hy => ?_⟩
  · have a := h1.1
    have b := h2.1
    rw [a] at b
    exact b
  · rcases h2.2 d p y hy with h | h
    · exact h1.2 d p y h
    · exact Or.inr h

theorem QueueE.mono {P Q : ObjRef → Prop} {σ σ' : State Unit} (h : QueueE P σ σ') (hpq : ∀ y, P y → Q y) :
    QueueE Q σ σ' :=
  ⟨h.1, fun d p y hy => (h.2 d p y hy).imp id (hpq y)⟩

theorem setSchedulerAction_memA (a : SchedulerAction) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setSchedulerAction (Z := Unit) a σ).1) :
    QueueE (fun _ => False) σ r.2 ∧ r.2.schedulerAction = a := by
  have er : r = ((), { σ with schedulerAction := a }) := hr
  rw [er]
  exact ⟨⟨rfl, fun _ _ _ h => Or.inl h⟩, rfl⟩

/-- The thread a pending `switchThread` would enqueue. -/
def PendA (σ : State Unit) (y : ObjRef) : Prop := σ.schedulerAction = .switchThread y ∧ schedulable y σ = true

/-- **`reschedule_required`** enqueues at most the pending schedulable thread and sets `chooseNewThread`. -/
theorem rescheduleRequired_memA {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (rescheduleRequired (Z := Unit) σ).1) :
    QueueE (PendA σ) σ r.2 ∧ r.2.schedulerAction = .chooseNewThread := by
  unfold rescheduleRequired at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x = (σ.schedulerAction, σ) := hx
  subst ex
  have noswitch : r ∈ (setSchedulerAction (Z := Unit) .chooseNewThread σ).1 →
      QueueE (PendA σ) σ r.2 ∧ r.2.schedulerAction = .chooseNewThread := fun h => by
    have h2 := setSchedulerAction_memA _ h
    exact ⟨h2.1.mono fun _ h => h.elim, h2.2⟩
  cases e : σ.schedulerAction with
  | resumeCurThread =>
    simp only [e] at hr
    exact noswitch hr
  | chooseNewThread =>
    simp only [e] at hr
    exact noswitch hr
  | switchThread t =>
    simp only [e] at hr
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    have ez : z = (schedulable t σ, σ) := hz
    subst ez
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    have h2 := setSchedulerAction_memA _ hr
    have h1 : QueueE (PendA σ) σ u.2 := by
      unfold NonDet.when at hu
      by_cases hs : schedulable t σ = true
      · rw [if_pos hs] at hu
        obtain ⟨o, -, hu⟩ := eqPres_mem (threadGet_eqPres _ t) hu
        obtain ⟨scp, -, hu⟩ := eqPres_mem (PresR.assertOpt o) hu
        obtain ⟨b1, -, hu⟩ := eqPres_mem (getScRefillSufficient_eqPres scp 0) hu
        obtain ⟨b2, -, hu⟩ := eqPres_mem (getScRefillReady_eqPres scp) hu
        obtain ⟨_, -, hu⟩ := eqPres_mem (PresR.assert _) hu
        exact (tcbSchedAction_enq_memA t hu).1.mono fun y ey => by subst ey; exact ⟨e, hs⟩
      · rw [if_neg hs] at hu
        have : u = ((), σ) := hu
        rw [this]; exact QueueE.refl _ _
    exact ⟨h1.trans (h2.1.mono fun _ h => h.elim), h2.2⟩

/-- **`possible_switch_to`**: enqueues at most its target and the pending thread; the new action is the old one,
`chooseNewThread`, or a switch to the target. -/
theorem possibleSwitchTo_memA (t : ObjRef) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (possibleSwitchTo (Z := Unit) t σ).1) :
    QueueE (fun y => y = t ∨ PendA σ y) σ r.2 ∧
      (r.2.schedulerAction = σ.schedulerAction ∨ r.2.schedulerAction = .chooseNewThread ∨
        r.2.schedulerAction = .switchThread t) := by
  unfold possibleSwitchTo getTcbObjRef at hr
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨inq, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  unfold NonDet.when at hr
  split_ifs at hr with hg
  swap
  · have : r = ((), σ) := hr
    rw [this]; exact ⟨QueueE.refl _ _, Or.inl rfl⟩
  obtain ⟨cd, -, hr⟩ := eqPres_mem (PresR.gets _) hr
  obtain ⟨td, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x = (σ.schedulerAction, σ) := hx
  subst ex
  simp only at hr
  by_cases h1 : td ≠ cd
  · rw [if_pos h1] at hr
    obtain ⟨q, e⟩ := tcbSchedAction_enq_memA t hr
    exact ⟨q.mono fun _ h => Or.inl h, Or.inl e⟩
  rw [if_neg h1] at hr
  by_cases h2 : σ.schedulerAction ≠ .resumeCurThread
  · rw [if_pos h2] at hr
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    obtain ⟨q1, e1⟩ := rescheduleRequired_memA hu
    obtain ⟨q2, e2⟩ := tcbSchedAction_enq_memA t hr
    exact ⟨(q1.mono fun _ h => Or.inr h).trans (q2.mono fun _ h => Or.inl h), Or.inr (Or.inl (e2.trans e1))⟩
  · rw [if_neg h2] at hr
    obtain ⟨q, e⟩ := setSchedulerAction_memA _ hr
    exact ⟨q.mono fun _ h => h.elim, Or.inr (Or.inr e)⟩

/-! ## The invariants -/

/-- The three spec invariants the notification finaliser's loop carries. -/
structure LoopInvA (σ : State Unit) (m : McState) (n : Nat) : Prop where
  sinv : SInvXA σ m n
  sidle : SIdleA σ m n
  sact : SActA σ

theorem LoopInvA.refK {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) (R : RefK σ σ') :
    LoopInvA σ' m n := by
  have e := R.1
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hrq : σ'.readyQueues = σ.readyQueues := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hact : σ'.schedulerAction = σ.schedulerAction := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have htime : σ'.curTime = σ.curTime := by rw [e]
  have tcbF : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ TcbEqLA x y :=
    fun p x hp => (R.2.1 p).tcbF hp
  have scF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
      ∃ y', σ'.kheap p = some (.schedContext y' k) ∧ ScEqLA y y' := fun p y k hp => (R.2.1 p).scF hp
  have scB : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) → ∃ y, σ.kheap p = some (.schedContext y k) ∧
      ScEqLA y y' := fun p y' k hp => (R.2.1 p).scB hp
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    have hR := R.2.1 p
    unfold capTableAt
    generalize σ.kheap p = a at hR ⊢
    generalize σ'.kheap p = b at hR ⊢
    cases hR <;> simp
  have capB : ∀ p o' b c, σ'.kheap p = some o' → capOf o' b = some c →
      ∃ o, σ.kheap p = some o ∧ capOf o b = some c := fun p o' b c hp hc => by
    have hR := R.2.1 p
    rw [hp] at hR
    generalize e : σ.kheap p = a at hR
    cases hR with
    | same => exact ⟨o', rfl, hc⟩
    | ntfn => cases hc
    | tcb x y h => exact ⟨_, rfl, by simpa [capOf, h.2.2.1] using hc⟩
    | sc => cases hc
    | ep => cases hc
    | reply => cases hc
  have specCap : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    have hR := R.2.1 sl.1
    unfold specCapAtA
    generalize σ.kheap sl.1 = a at hR ⊢
    generalize σ'.kheap sl.1 = b at hR ⊢
    cases hR with
    | same => rfl
    | ntfn => rfl
    | tcb x y h => simp only [h.2.2.1]
    | sc => rfl
    | ep => rfl
    | reply => rfl
  have RD : RdyA σ' := R.2.2 ⟨fun z j g => (h.sidle.f7 z j g).2, h.sinv.curScReady⟩
  have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by
            obtain ⟨x, hx⟩ := S.curTcb
            obtain ⟨y, hy, -⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hcur]; exact hy⟩
          idleTcb := by
            obtain ⟨x, hx, hs⟩ := S.idleTcb
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hidle]; exact hy, e.1.trans hs⟩
          onlyIdle := fun t y hy hs => by
            obtain ⟨x, hx, e⟩ := (R.2.1 t).tcbB hy
            exact S.onlyIdle t x hx (e.1.symm.trans hs)
          idleSc := by
            obtain ⟨x, y, k, h1, h2, h3, h4⟩ := S.idleSc
            obtain ⟨x', h1', ex⟩ := tcbF _ _ h1
            obtain ⟨y', h3', ey⟩ := scF _ _ _ h3
            exact ⟨x', y', k, by rw [hidle]; exact h1', ex.2.1.trans h2, h3', by rw [hidle]; exact ey.1.trans h4⟩
          curSc := by
            obtain ⟨y, k, hy⟩ := S.curSc
            obtain ⟨y', h', -⟩ := scF _ _ _ hy
            exact ⟨y', k, by rw [hcsc]; exact h'⟩
          ctQ := fun ha d p => by rw [hcur, hrq]; exact S.ctQ (hact.symm.trans ha) d p
          idleQ := fun d p => by rw [hrq]; exact S.idleQ d p
          rq := fun d p t ht => by
            rw [hrq] at ht
            obtain ⟨x, hx, hr⟩ := S.rq d p t ht
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact ⟨y, hy, by rw [e.1]; exact hr⟩
          rls := fun t ht => by
            rw [hrls] at ht
            obtain ⟨x, hx⟩ := S.rls t ht
            obtain ⟨y, hy, -⟩ := tcbF _ _ hx
            exact ⟨y, hy⟩
          rpos := fun p y k hy a => by
            obtain ⟨y0, hy0, e⟩ := scB p y k hy
            exact e.2.2.2 (S.rpos p y0 k hy0 (by unfold scActive at a ⊢; rw [← e.2.2.1]; exact a))
          zc := ZeroConsA.back S.zc (fun t ht => by rw [hrls] at ht; exact ht) hcons hcsc
            (fun t x' h0 => by obtain ⟨x, hx, ee⟩ := (R.2.1 t).tcbB h0; exact ⟨x, hx, ee.2.1.symm⟩)
          rlsRun := RlsRunA.back S.rlsRun (fun t ht => by rw [hrls] at ht; exact ht)
            (fun t x hx _ => by obtain ⟨y, hy, ee⟩ := tcbF t x hx; exact ⟨y, hy, fun r => by rw [ee.1]; exact r⟩)
          curScReady := RD.2
          faultSt := fun t x' h0 f => by
            obtain ⟨x, hx, ee⟩ := (R.2.1 t).tcbB h0
            rcases ee.2.2.2.2 with ef | ef
            · rw [ee.1]; exact S.faultSt t x hx (by rw [← ef]; exact f)
            · exact absurd ef f
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun p o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk; exact hdom irq hi k ((hct _ _).1 hk)
            · rw [hnode] at ho
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact hsl irq hi o0 b c h0 hc0
            · rw [hnode]
              obtain ⟨o0, h0, hc0⟩ := capB _ _ _ _ ho hc
              exact href p o0 b c h0 hc0 }
      sidle :=
        { f3 := fun c hc => by
            obtain ⟨x, hx, hs⟩ := h.sidle.f3 c hc
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact ⟨y, hy, e.1.trans hs⟩
          f4 := fun y k hy => by
            obtain ⟨y0, hy0, e⟩ := scB _ y k hy
            rw [e.2.1]; exact h.sidle.f4 y0 k hy0
          f5 := fun p y k hy he => by
            obtain ⟨y0, hy0, e⟩ := scB p y k hy
            rw [e.1, hidle] at he
            exact h.sidle.f5 p y0 k hy0 he
          f6 := h.sidle.f6.of_eq specCap
          f7 := fun y k hy => by
            obtain ⟨y0, hy0, e⟩ := scB _ y k hy
            have a := h.sidle.f7 y0 k hy0
            refine ⟨?_, (RD.1) y k hy⟩
            have a1 := a.1
            unfold scActive at a1 ⊢
            rw [e.2.2.1]; exact a1
          idleSlot := fun c hc => by
            obtain ⟨x, hx, -⟩ := h.sidle.f3 c hc
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact (idleVtKeepA hx hy (Option.some.inj (show some y.tcbVtable = some x.tcbVtable from
              congrFun e.2.2.1 (tcbCnodeIndex 1))) e.2.2.2.1 (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)).1
          idleBound := fun c hc => by
            obtain ⟨x, hx, -⟩ := h.sidle.f3 c hc
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact (idleVtKeepA hx hy (Option.some.inj (show some y.tcbVtable = some x.tcbVtable from
              congrFun e.2.2.1 (tcbCnodeIndex 1))) e.2.2.2.1 (h.sidle.idleSlot c hc) (h.sidle.idleBound c hc)).2 }
      sact :=
        { f1 := fun u eu => by
            rw [hact] at eu; rw [hcur, hidle]; exact h.sact.f1 u eu
          f2 := by
            obtain ⟨x, hx, hs⟩ := h.sact.f2
            obtain ⟨y, hy, e⟩ := tcbF _ _ hx
            exact ⟨y, by rw [hcur]; exact hy, by rw [e.1]; exact hs⟩ } }

/-- A thread that may be enqueued: not current, no core's idle thread, a runnable TCB. -/
def EnqOkA (σ : State Unit) (m : McState) (n : Nat) (y : ObjRef) : Prop :=
  y ≠ σ.curThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true

/-- A pending thread may be enqueued (F1 and F3). -/
theorem LoopInvA.pendOk {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {y : ObjRef}
    (p : PendA σ y) : EnqOkA σ m n y := by
  obtain ⟨ha, hs⟩ := p
  have hp := (Sched.schedulable_partsA hs).1
  have hx : ∃ x, σ.kheap y = some (.tcb x) := by
    unfold schedulable at hs
    simp only [decide_eq_true_eq] at hs
    have h1 := hs.1
    cases hk : σ.kheap y with
    | none => simp [optPred, optMapSome, optMap, tcbsOfKh, hk] at h1
    | some o =>
      cases o with
      | tcb x => exact ⟨x, rfl⟩
      | _ => simp [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hk] at h1
  obtain ⟨x, hx⟩ := hx
  refine ⟨(h.sact.f1 y ha).1, fun c hc e => ?_, x, hx, hp x hx⟩
  obtain ⟨z, hz, hz'⟩ := h.sidle.f3 c hc
  rw [e, hx] at hz
  have := KernelObject.tcb.inj (Option.some.inj hz)
  subst this
  have := hp x hx
  rw [hz'] at this
  cases this

/-- **The three invariants across a queue / action step** (`ctQ`, `idleQ`, `rq`, F1). -/
theorem LoopInvA.queueE {P : ObjRef → Prop} {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    (Q : QueueE P σ σ') (hP : ∀ y, P y → EnqOkA σ m n y)
    (hA : ∀ u, σ'.schedulerAction = .switchThread u →
      σ.schedulerAction = .switchThread u ∨ (u ≠ σ.curThread ∧ u ≠ σ.idleThread))
    (hR : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread) : LoopInvA σ' m n := by
  have e := Q.1
  have hk : σ'.kheap = σ.kheap := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    unfold capTableAt; rw [hk]
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by rw [hk, hcur]; exact S.curTcb
          idleTcb := by rw [hk, hidle]; exact S.idleTcb
          onlyIdle := by rw [hk]; exact S.onlyIdle
          idleSc := by rw [hk, hidle]; exact S.idleSc
          curSc := by rw [hk, hcsc]; exact S.curSc
          ctQ := fun hres d p hm => by
            rw [hcur] at hm
            rcases Q.2 d p _ hm with a | a
            · exact S.ctQ (hR hres) d p a
            · exact (hP _ a).1 rfl
          idleQ := fun d p c hc hm => by
            rcases Q.2 d p _ hm with a | a
            · exact S.idleQ d p c hc a
            · exact (hP _ a).2.1 c hc rfl
          rq := fun d p t hm => by
            rw [hk]
            rcases Q.2 d p t hm with a | a
            · exact S.rq d p t a
            · exact (hP _ a).2.2
          rls := fun t ht => by rw [hrls] at ht; rw [hk]; exact S.rls t ht
          rpos := by rw [hk]; exact S.rpos
          zc := ZeroConsA.back S.zc (fun t ht => by rw [hrls] at ht; exact ht) (by rw [e]) hcsc
            (fun t x' h0 => ⟨x', by rw [hk] at h0; exact h0, rfl⟩)
          rlsRun := RlsRunA.back S.rlsRun (fun t ht => by rw [hrls] at ht; exact ht)
            (fun t x hx _ => ⟨x, by rw [hk]; exact hx, id⟩)
          curScReady := fun hc y k hy a => by
            rw [hk, hcsc] at hy
            have htm : σ'.curTime = σ.curTime := by rw [e]
            have hcc : σ'.consumedTime = σ.consumedTime := by rw [e]
            rw [htm]
            exact S.curScReady (by rw [← hcc]; exact hc) y k hy a
          faultSt := fun t x h0 f => S.faultSt t x (by rw [hk] at h0; exact h0) f
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk' => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun p o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk'; exact hdom irq hi k ((hct _ _).1 hk')
            · rw [hk, hnode] at ho; exact hsl irq hi o b c ho hc
            · rw [hnode]; rw [hk] at ho; exact href p o b c ho hc }
      sidle := h.sidle.congr hk hidle (by rw [e]; exact BitVec.le_refl _)
      sact :=
        { f1 := fun u eu => by
            rw [hcur, hidle]
            rcases hA u eu with a | a
            · exact h.sact.f1 u a
            · exact a
          f2 := by rw [hk, hcur]; exact h.sact.f2 } }

theorem LoopInvA.reschedule {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    {r : Unit × State Unit} (hr : r ∈ (rescheduleRequired (Z := Unit) σ).1) : LoopInvA r.2 m n := by
  obtain ⟨q, e⟩ := rescheduleRequired_memA hr
  refine h.queueE q (fun y p => h.pendOk p) (fun u eu => ?_) (fun ha => ?_)
  · rw [e] at eu; cases eu
  · rw [e] at ha; cases ha

theorem LoopInvA.possibleSwitch {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t : ObjRef}
    (ht : EnqOkA σ m n t) (hti : t ≠ σ.idleThread)
    {r : Unit × State Unit} (hr : r ∈ (possibleSwitchTo (Z := Unit) t σ).1) :
    LoopInvA r.2 m n ∧ r.2.kheap = σ.kheap := by
  obtain ⟨q, e⟩ := possibleSwitchTo_memA t hr
  refine ⟨h.queueE q (fun y p => ?_) (fun u eu => ?_) (fun ha => ?_), by rw [q.1]⟩
  · rcases p with p | p
    · rw [p]; exact ht
    · exact h.pendOk p
  · rcases e with e | e | e
    · exact Or.inl (e.symm.trans eu)
    · rw [e] at eu; cases eu
    · rw [e] at eu; cases eu; exact Or.inr ⟨ht.1, hti⟩
  · rcases e with e | e | e
    · exact e.symm.trans ha
    · rw [e] at ha; cases ha
    · rw [e] at ha; cases ha

/-! ## One dequeue-and-restart, and the loop -/

/-- A thread blocked on a notification. -/
def NtfnBlockedA (σ : State Unit) (t : ObjRef) : Prop :=
  ∃ x o, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnNotification o

theorem tcbNtfnDequeue_memA {σ : State Unit} {t p : ObjRef} {y : Notification}
    (hk : σ.kheap p = some (.notification y)) {r : Unit × State Unit}
    (hr : r ∈ (tcbNtfnDequeue (Z := Unit) t p σ).1) :
    ∃ y', r.2 = { σ with kheap := Function.update σ.kheap p (some (.notification y')) } := by
  unfold tcbNtfnDequeue at hr
  rw [Notif.nd_bind_one (Notif.getNotification_eq hk)] at hr
  obtain ⟨q, hq, hr⟩ := mem_bindA.1 hr
  have eq : q = (ntfnQueueOf y, σ) := hq
  subst eq
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (removeAll t (ntfnQueueOf y), σ) := hq'
  subst eq'
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  have ez : z.2 = σ := by
    have : z = (_, σ) := hz
    rw [this]
  rw [ez] at hr
  unfold setNotification setSimpleKo at hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, -, e⟩ := setObject_memA hr
  exact ⟨_, e⟩

/-- **`remove_and_restart_ntfn_queued_thread` keeps the invariants**, the notification object, and every other TCB. -/
theorem LoopInvA.removeAndRestart {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {t p : ObjRef}
    {y : Notification} (hk : σ.kheap p = some (.notification y)) (hb : NtfnBlockedA σ t)
    {r : Unit × State Unit} (hr : r ∈ (removeAndRestartNtfnQueuedThread (Z := Unit) t p σ).1) :
    LoopInvA r.2 m n ∧ (∃ y', r.2.kheap p = some (.notification y')) ∧
      ∀ u, u ≠ t → NtfnBlockedA σ u → NtfnBlockedA r.2 u := by
  obtain ⟨x, o, hx, hs⟩ := hb
  unfold removeAndRestartNtfnQueuedThread at hr
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  obtain ⟨y', e1⟩ := tcbNtfnDequeue_memA hk hd
  have R1 : RefK σ d.2 := by
    rw [e1]
    refine ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
    show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.notification y')) q)
    by_cases e : q = p
    · subst e; rw [Function.update_self, hk]; exact .ntfn _ _
    · rw [Function.update_of_ne e]; exact .same _
  have h1 := h.refK R1
  have tp : t ≠ p := fun e => by rw [e, hk] at hx; cases hx
  have hx1 : d.2.kheap t = some (.tcb x) := by rw [e1]; exact (Function.update_of_ne tp _ _).trans hx
  have hk1 : d.2.kheap p = some (.notification y') := by rw [e1]; exact Function.update_self _ _ _
  have u1 : ∀ u, u ≠ t → NtfnBlockedA σ u → NtfnBlockedA d.2 u := fun u _ ⟨xu, ou, hu, su⟩ => by
    have up : u ≠ p := fun e => by rw [e, hk] at hu; cases hu
    exact ⟨xu, ou, by rw [e1]; exact (Function.update_of_ne up _ _).trans hu, su⟩
  -- the waiter is neither current nor idle
  have tcur : t ≠ d.2.curThread := fun e => by
    obtain ⟨z, hz, hz'⟩ := h1.sact.f2
    rw [← e, hx1] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    simp at hz'
  have tidle : t ≠ d.2.idleThread := fun e => by
    obtain ⟨z, hz, hz'⟩ := h1.sinv.idleTcb
    rw [← e, hx1] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  have tidles : ∀ c < n, m.idleThreadOf c ≠ t := fun c hc e => by
    obtain ⟨z, hz, hz'⟩ := h1.sidle.f3 c hc
    rw [e, hx1] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  obtain ⟨s, hsm, hr⟩ := mem_bindA.1 hr
  rw [Notif.setThreadState_eq .restart hx1] at hsm
  have es : s = ((), Notif.stsAct (Notif.updK d.2 t (.tcb { x with tcbState := .restart })) t) := hsm
  have eact : Notif.stsAct (Notif.updK d.2 t (.tcb { x with tcbState := .restart })) t =
      stUpdA d.2 t x .restart := by
    unfold Notif.stsAct
    rw [if_neg (fun h => tcur h.1)]
    rfl
  rw [es, eact] at hr
  have h2 : LoopInvA (stUpdA d.2 t x .restart) m n :=
    { sinv := h1.sinv.restartA hx1 tidle rfl (fun e => by cases e)
          (FaultStOkA.none h1.sinv.faultSt hx1 (by rw [hs]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))
      sidle := h1.sidle.stUpdA hx1 tidles
      sact :=
        { f1 := fun u e => h1.sact.f1 u e
          f2 := by
            obtain ⟨z, hz, hz'⟩ := h1.sact.f2
            exact ⟨z, (Function.update_of_ne tcur.symm _ _).trans hz, hz'⟩ } }
  have hx2 : (stUpdA d.2 t x .restart).kheap t = some (.tcb { x with tcbState := .restart }) :=
    Function.update_self _ _ _
  have pt : p ≠ t := tp.symm
  have hk2 : (stUpdA d.2 t x .restart).kheap p = some (.notification y') :=
    (Function.update_of_ne pt _ _).trans hk1
  have u2 : ∀ u, u ≠ t → NtfnBlockedA σ u → NtfnBlockedA (stUpdA d.2 t x .restart) u := fun u ut hu => by
    obtain ⟨xu, ou, hu', su⟩ := u1 u ut hu
    exact ⟨xu, ou, (Function.update_of_ne ut _ _).trans hu', su⟩
  obtain ⟨scOpt, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨c, hc, hr⟩ := mem_bindA.1 hr
  have R3 : RefK (stUpdA d.2 t x .restart) c.2 := ifCondRefillUnblockCheck_refK _ _ _ _ c hc
  have h3 := h2.refK R3
  have tcbKeep : ∀ u z, (stUpdA d.2 t x .restart).kheap u = some (.tcb z) →
      ∃ z', c.2.kheap u = some (.tcb z') ∧ TcbEqLA z z' := fun u z hu => (R3.2.1 u).tcbF hu
  obtain ⟨x3, hx3, ex3⟩ := tcbKeep _ _ hx2
  have cur3 : c.2.curThread = d.2.curThread := by rw [R3.1]; rfl
  have idle3 : c.2.idleThread = d.2.idleThread := by rw [R3.1]; rfl
  have ok3 : EnqOkA c.2 m n t := ⟨by rw [cur3]; exact tcur, tidles, x3, hx3, by rw [ex3.1]; rfl⟩
  obtain ⟨h4, hk4⟩ := h3.possibleSwitch ok3 (by rw [idle3]; exact tidle) hr
  have hk3 : ∃ y'', c.2.kheap p = some (.notification y'') := by
    have hR := R3.2.1 p
    rw [hk2] at hR
    generalize c.2.kheap p = b at hR ⊢
    cases hR with
    | same => exact ⟨y', rfl⟩
    | ntfn _ b => exact ⟨b, rfl⟩
  refine ⟨h4, by rw [hk4]; exact hk3, fun u ut hu => ?_⟩
  obtain ⟨xu, ou, hu', su⟩ := u2 u ut hu
  obtain ⟨xu', hu3, eu⟩ := tcbKeep _ _ hu'
  exact ⟨xu', ou, by rw [hk4]; exact hu3, eu.1.trans su⟩

/-- The loop over the queue. -/
theorem LoopInvA.ntfnLoop {m : McState} {n : Nat} {p : ObjRef} (q : List ObjRef) :
    ∀ {σ : State Unit} {y : Notification}, LoopInvA σ m n → σ.kheap p = some (.notification y) → q.Nodup →
      (∀ t ∈ q, NtfnBlockedA σ t) → ∀ r ∈ (NonDet.mapMx (fun t => removeAndRestartNtfnQueuedThread (Z := Unit) t p)
        q σ).1, LoopInvA r.2 m n := by
  induction q with
  | nil =>
    intro σ y h _ _ _ r hr
    have : r = ((), σ) := hr
    rw [this]; exact h
  | cons t l ih =>
    intro σ y h hk hnd hb r hr
    obtain ⟨z, hz, hr⟩ := hr
    obtain ⟨h1, ⟨y1, hk1⟩, hkeep⟩ := h.removeAndRestart hk (hb t List.mem_cons_self) hz
    obtain ⟨hnt, hnd'⟩ := List.nodup_cons.1 hnd
    exact ih h1 hk1 hnd' (fun u hu => hkeep u (fun e => hnt (e ▸ hu)) (hb u (List.mem_cons_of_mem _ hu))) r hr

/-- **`cancel_all_signals` keeps `SInvXA`, `SIdleA` and `SActA`** (module docstring). -/
theorem cancelAllSignals_invA {σ : State Unit} {m : McState} {n : Nat} {p : ObjRef} {y : Notification}
    (h : LoopInvA σ m n) (hk : σ.kheap p = some (.notification y))
    (hq : ∀ q, y.ntfnObj = .waitingNtfn q → q.Nodup ∧ ∀ t ∈ q, NtfnBlockedA σ t)
    {r : Unit × State Unit} (hr : r ∈ (cancelAllSignals (Z := Unit) p σ).1) : LoopInvA r.2 m n := by
  unfold cancelAllSignals at hr
  rw [Notif.nd_bind_one (Notif.getNotification_eq hk)] at hr
  cases e : y.ntfnObj with
  | waitingNtfn q =>
    rw [e] at hr
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    obtain ⟨hnd, hb⟩ := hq q e
    exact (LoopInvA.ntfnLoop q h hk hnd hb z hz).reschedule hr
  | idleNtfn =>
    rw [e] at hr
    have : r = ((), σ) := hr
    rw [this]; exact h
  | activeNtfn b =>
    rw [e] at hr
    have : r = ((), σ) := hr
    rw [this]; exact h

/-! ## The two unlinks and the whole finaliser -/

theorem threadSet_refK (f : Tcb → Tcb) (hf : ∀ x, TcbEqLA x (f x)) (t : ObjRef) :
    PresR RefK (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, hko, hr2⟩ := setObject_memA h
    have hx := getTcb_kheapA hg
    rw [hr2]
    refine ⟨rfl, fun q => ?_, fun g => g.updNs t _ fun _ _ e => by cases e⟩
    show RefObjA (σ.kheap q) (Function.update σ.kheap t (some (.tcb (f x))) q)
    by_cases e : q = t
    · subst e; rw [Function.update_self, hx]; exact .tcb _ _ (hf x)
    · rw [Function.update_of_ne e]; exact .same _

theorem updateSchedContext_refK (f : SchedContext → SchedContext) (hf : ∀ x, ScEqLA x (f x))
    (hrf : ∀ x, (f x).scRefills = x.scRefills) (p : ObjRef) :
    PresR RefK (updateSchedContext (Z := Unit) p f) := by
  intro σ r hr
  obtain ⟨y, n, hk, e⟩ := updateSchedContext_memA p f hr
  rw [e]
  exact RefK.updSc hk (hf y) (fun g => by unfold refillHd at g ⊢; rw [hrf]; exact g)

theorem setNotification_refK (p : ObjRef) (y' : Notification) :
    PresR RefK (setSimpleKo (Z := Unit) KernelObject.notification p y') := by
  intro σ r hr
  unfold setSimpleKo at hr
  obtain ⟨o, ho, hr⟩ := eqPres_mem (getObject_eqPres p) hr
  obtain ⟨_, -, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨_, hpi, hr⟩ := eqPres_mem (PresR.assert _) hr
  obtain ⟨ko, hko, e⟩ := setObject_memA hr
  have hgo : σ.kheap p = some o := by
    have ho' : (o, σ) ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := ho
    cases hk : σ.kheap p with
    | none => rw [hk] at ho'; exact absurd ho' (Set.notMem_empty _)
    | some o' =>
      rw [hk] at ho'
      have := congrArg Prod.fst (show (o, σ) = (o', σ) from ho')
      exact congrArg some this.symm
  have hn : ∃ a, o = .notification a := by
    have h1 := hpi.1
    unfold partialInv at h1
    split_ifs at h1 with hu
    · obtain ⟨a, ha, -⟩ := hu
      exact ⟨a, ha.symm⟩
    · exact absurd rfl h1
  obtain ⟨a, ea⟩ := hn
  rw [e]
  refine ⟨rfl, fun q => ?_, fun g => g.updNs p _ fun _ _ e => by cases e⟩
  show RefObjA (σ.kheap q) (Function.update σ.kheap p (some (.notification y')) q)
  by_cases eq : q = p
  · subst eq; rw [Function.update_self, hgo, ea]; exact .ntfn _ _
  · rw [Function.update_of_ne eq]; exact .same _

theorem getNtfnObjRef_eqPres (f : Notification → Option ObjRef) (p : ObjRef) :
    PresR (@Eq (State Unit)) (getNtfnObjRef (Z := Unit) f p) := by
  unfold getNtfnObjRef getSkObjRef getSimpleKo
  refine PresR.bind (PresR.bind (getObject_eqPres p) (fun _ => ?_)) (fun _ => PresR.pure _)
  eqpres

theorem setNtfnObjRef_refK (u : (Option ObjRef → Option ObjRef) → Notification → Notification) (p : ObjRef)
    (new : Option ObjRef) : PresR RefK (setNtfnObjRef (Z := Unit) u p new) := by
  unfold setNtfnObjRef updateSkObjRef
  refine PresR.bind (eqPres_refK ?_) (fun _ => setNotification_refK _ _)
  unfold getSimpleKo
  refine PresR.bind (getObject_eqPres p) (fun _ => ?_)
  eqpres

theorem unbindMaybeNotification_refK (p : ObjRef) : PresR RefK (unbindMaybeNotification (Z := Unit) p) := by
  unfold unbindMaybeNotification
  refine PresR.bind (eqPres_refK (getNtfnObjRef_eqPres _ p)) (fun o => ?_)
  cases o with
  | none => exact PresR.pure _
  | some t =>
    show PresR RefK (doUnbindNotification (Z := Unit) p t)
    unfold doUnbindNotification
    refine PresR.bind (setNtfnObjRef_refK _ _ _) (fun _ => ?_)
    exact threadSet_refK (tcbBoundNotificationUpdate fun _ => none) (fun _ => ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩) t

theorem schedContextMaybeUnbindNtfn_refK (p : ObjRef) :
    PresR RefK (schedContextMaybeUnbindNtfn (Z := Unit) p) := by
  unfold schedContextMaybeUnbindNtfn
  refine PresR.bind (eqPres_refK (getNtfnObjRef_eqPres _ p)) (fun o => ?_)
  cases o with
  | none => exact PresR.pure _
  | some sc =>
    show PresR RefK (doUnbindNtfnSc (Z := Unit) p sc)
    unfold doUnbindNtfnSc
    refine PresR.bind (setNtfnObjRef_refK _ _ _) (fun _ => ?_)
    exact updateSchedContext_refK (scNtfnUpdate fun _ => none) (fun _ => ⟨rfl, rfl, rfl, id⟩) (fun _ => rfl) sc

/-- The queued threads of a related notification are distinct TCBs blocked on a notification. -/
theorem ntfnQueue_blockedA {N T : Set U64} {mem : U64 → U64} {σ : State Unit}
    (hR : Notif.NtfnStateRel N T mem σ) {n : U64} (hn : n ∈ N) {y : Notification}
    (hk : σ.kheap (specPtr n) = some (.notification y)) :
    ∀ q, y.ntfnObj = .waitingNtfn q → q.Nodup ∧ ∀ t ∈ q, NtfnBlockedA σ t := by
  intro q hq
  have hobj := (hR.at_ntfn hn hk).obj
  rw [hq] at hobj
  obtain ⟨-, xs, -, hqx, hQ, hB⟩ := hobj
  rw [hqx]
  refine ⟨(List.nodup_map_iff (fun a b h => specPtr_inj h)).2 hQ.nodup, fun u hu => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  obtain ⟨x, hx, hxt⟩ := hR.tcb t (hQ.mem t ht)
  obtain ⟨o, ho⟩ : ∃ o, x.tcbState = .blockedOnNotification o := by
    have := hxt.st
    rw [(hB t ht).1] at this
    exact Notif.tsCode_six' this.symm
  exact ⟨x, o, hx, ho⟩

/-- **The notification finaliser's spec chain keeps the three invariants**: the SC unlink, the bound-TCB unlink and
`cancel_all_signals`. The relation `hR` at the state after the unlinks gives the queue's shape. -/
theorem LoopInvA.ntfnFinalise {σ σ1 σ2 σ3 : State Unit} {m : McState} {n : Nat} {N T : Set U64} {mem : U64 → U64}
    {p : U64} (h : LoopInvA σ m n) (h1 : ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1)
    (h2 : ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1)
    (hR : Notif.NtfnStateRel N T mem σ2) (hp : p ∈ N)
    (h3 : ((), σ3) ∈ (cancelAllSignals (Z := Unit) (specPtr p) σ2).1) : LoopInvA σ3 m n := by
  have a1 : LoopInvA σ1 m n := h.refK (schedContextMaybeUnbindNtfn_refK _ σ _ h1)
  have a2 : LoopInvA σ2 m n := a1.refK (unbindMaybeNotification_refK _ σ1 _ h2)
  obtain ⟨y, hk, -⟩ := hR.ntfn p hp
  exact cancelAllSignals_invA a2 hk (ntfnQueue_blockedA hR hp hk) h3

section RecA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

/-- **`of_schedWrN`'s `sinv`, `sidle` and `sact` after the notification finaliser**, from the per-step record
before it. -/
theorem JStage3TA.ntfnFin_invA {S A : Type} {st : machine.Store S} [L : LawfulStore st] {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
    {s : S} {a : A} {σ σ1 σ2 σ3 : State Unit} {m : McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {N' T : Set U64} {mem : U64 → U64} {p : U64}
    (h1 : ((), σ1) ∈ (schedContextMaybeUnbindNtfn (Z := Unit) (specPtr p) σ).1)
    (h2 : ((), σ2) ∈ (unbindMaybeNotification (Z := Unit) (specPtr p) σ1).1)
    (hR : Notif.NtfnStateRel N' T mem σ2) (hp : p ∈ N')
    (h3 : ((), σ3) ∈ (cancelAllSignals (Z := Unit) (specPtr p) σ2).1) :
    SInvXA σ3 m n ∧ SIdleA σ3 m n ∧ SActA σ3 := by
  have h := LoopInvA.ntfnFinalise (m := m) (n := n) ⟨J.sinv, J.sidle, J.sact⟩ h1 h2 hR hp h3
  exact ⟨h.sinv, h.sidle, h.sact⟩

end RecA

end

end Fl4ProofsA64.P3
