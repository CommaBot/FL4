/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, donation round 1: the scheduler and scheduling-context steps** (`schedContextDonate`,
`bindScReply`, `tcbSchedAction`, `tcbReleaseRemove`, `testReschedule`).

Every step is a state function (`rqMap`, `relDeq`, `schedUpd`, `updK`) with its outcome equation, and the state function keeps
`ReadsEquiv` / `AffectsEquiv`: a ready-queue change is the same function of the queue of an observed domain in both runs
(`rqMap_equiv`), an object write is the same object when observed (`write2_equiv`).

**Scope preconditions (named, [S]).** `NoSwitch`: the scheduler action is not `switchThread` (the reschedule then reads the refills
of the target and asserts them; removed by the scheduler line, not by round 2). No other premise; no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **[S] `NoSwitch`** (removed by the scheduler line): the scheduler action is not `switchThread`, so the reschedule steps read no
refills. -/
def NoSwitch (σ : State Unit) : Prop := ∀ p, σ.schedulerAction ≠ .switchThread p

/-! ### Ready queues -/

/-- The ready queue of domain `d` at priority `p` mapped by `f`. -/
def rqMap (σ : State Unit) (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) : State Unit :=
  rqUpd σ d p (f (σ.readyQueues d p))

theorem rqUpd_eq (σ : State Unit) (d : Domain) (p : Priority) (q : ReadyQueue) :
    rqUpd σ d p q = { σ with readyQueues := fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' } := by
  have h : Function.update σ.readyQueues d (Function.update (σ.readyQueues d) p q) =
      fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' := by
    funext d' p'
    by_cases h1 : d' = d <;> by_cases h2 : p' = p <;> simp [Function.update_apply, h1, h2]
  unfold rqUpd
  rw [h]

/-- The same function on the queue of one domain keeps the equivalences: an observed domain has equal queues, an unobserved one
may differ. -/
theorem rqMap_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    ReadsEquiv aag (rqMap s d p f) (rqMap t d p f) ∧ AffectsEquiv aag l (rqMap s d p f) (rqMap t d p f) := by
  unfold rqMap
  constructor
  · by_cases hd : aag.canReadDomain d
    · obtain ⟨l', hm, hr⟩ := hd
      have e : s.readyQueues d = t.readyQueues d := (hI.states l' hr).readyQueues d ⟨l', hm, rfl⟩
      rw [e]
      exact hI.rqUpd_same d p _
    · exact hI.rqUpd_unobs hd p p _ _
  · by_cases hd : aag.canAffectDomain l d
    · obtain ⟨hc, l', hm, hr⟩ := hd
      have e : s.readyQueues d = t.readyQueues d := (hA hc).readyQueues d ⟨l', hm, hr⟩
      rw [e]
      exact hA.rqUpd_same d p _
    · exact hA.rqUpd_unobs hd p p _ _

theorem tcbSchedAction_eq {σ : State Unit} {t : ObjRef} {x : Tcb} (act : ObjRef → List ObjRef → List ObjRef)
    (hk : σ.kheap t = some (.tcb x)) :
    tcbSchedAction (Z := Unit) act t σ = ({((), rqMap σ x.tcbDomain x.tcbPriority (act t))}, False) := by
  unfold tcbSchedAction
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_pure_bind']
  show setTcbQueue _ _ _ σ = _
  unfold rqMap
  rw [rqUpd_eq]
  rfl

/-! ### Release queue, reschedule -/

theorem np (σ : State Unit) : (NonDet.pure () : NonDet (State Unit) Unit) σ = ({((), σ)}, False) := rfl

theorem tcbReleaseRemove_eq (σ : State Unit) (t : ObjRef) :
    tcbReleaseRemove (Z := Unit) t σ = ({((), relDeq σ t (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true
      else σ.reprogramTimer))}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bind]
  unfold NonDet.when
  by_cases h : σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t
  · rw [if_pos h, if_pos h, nd_bind_one (show (NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) :
      NonDet (State Unit) Unit) σ = ({((), { σ with reprogramTimer := true })}, False) from rfl), nd_pure_bind']
    rfl
  · rw [if_neg h, if_neg h, nd_bind_one (np σ), nd_pure_bind']
    rfl

theorem rescheduleRequired_eq {σ : State Unit} (h : NoSwitch σ) :
    rescheduleRequired (Z := Unit) σ = ({((), schedUpd σ .chooseNewThread)}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bind]
  cases ha : σ.schedulerAction with
  | resumeCurThread => rfl
  | chooseNewThread => rfl
  | switchThread p => exact absurd ha (h p)

theorem testReschedule_eq {σ : State Unit} (h : NoSwitch σ) (f : ObjRef) :
    testReschedule (Z := Unit) f σ = ({((), if f = σ.curThread then schedUpd σ .chooseNewThread else σ)}, False) := by
  unfold testReschedule
  simp only [nd_gets_bind]
  cases ha : σ.schedulerAction with
  | switchThread p => exact absurd ha (h p)
  | resumeCurThread =>
    simp only [ha, nd_pure_bind']
    unfold NonDet.when
    by_cases hc : f = σ.curThread
    · simp only [hc, or_false, if_true]; exact rescheduleRequired_eq h
    · simp only [hc, or_false, if_false]; exact np σ
  | chooseNewThread =>
    simp only [ha, nd_pure_bind']
    unfold NonDet.when
    by_cases hc : f = σ.curThread
    · simp only [hc, or_false, if_true]; exact rescheduleRequired_eq h
    · simp only [hc, or_false, if_false]; exact np σ

/-! ### `schedContextDonate` -/

theorem getSchedContext_eq' {σ : State Unit} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n)) :
    getSchedContext (Z := Unit) p σ = ({(c, σ)}, False) := by
  unfold getSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  rfl

theorem updateSchedContext_eq {σ : State Unit} {p : ObjRef} {c : SchedContext} {n : Nat} (f : SchedContext → SchedContext)
    (hk : σ.kheap p = some (.schedContext c n)) :
    updateSchedContext (Z := Unit) p f σ = ({((), updK σ p (.schedContext (f c) n))}, False) := by
  unfold updateSchedContext
  rw [nd_bind_one (getObject_eq hk)]
  exact setObject_eq hk rfl

/-- The state after `schedContextDonate sc d` for the context `c` owned by `f` (TCBs `xf`, `xd`), up to the reschedule. -/
def donMid (σ : State Unit) (f : ObjRef) (xf : Tcb) : State Unit :=
  if f = σ.curThread then
    schedUpd (updK (relDeq (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) f
      (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = f then true else σ.reprogramTimer))
      f (.tcb { xf with tcbSchedContext := none })) .chooseNewThread
  else
    updK (relDeq (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) f
      (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = f then true else σ.reprogramTimer))
      f (.tcb { xf with tcbSchedContext := none })

def donStep (σ : State Unit) (sc d f : ObjRef) (c : SchedContext) (n : Nat) (xf xd : Tcb) : State Unit :=
  updK (updK (donMid σ f xf) sc (.schedContext { c with scTcb := some d } n)) d (.tcb { xd with tcbSchedContext := some sc })

theorem donMid_kheap (σ : State Unit) (f : ObjRef) (xf : Tcb) :
    (donMid σ f xf).kheap = Function.update σ.kheap f (some (.tcb { xf with tcbSchedContext := none })) := by
  unfold donMid
  split_ifs <;> rfl

theorem donInner_eq {σ : State Unit} {f : ObjRef} {xf : Tcb} (hf : σ.kheap f = some (.tcb xf)) (hq : NoSwitch σ) :
    (do let fromTptr ← NonDet.assertOpt (some f)
        tcbSchedAction tcbSchedDequeue fromTptr
        tcbReleaseRemove fromTptr
        setTcbObjRef tcbSchedContextUpdate fromTptr none
        testReschedule fromTptr : SMonad Unit Unit) σ = ({((), donMid σ f xf)}, False) := by
  rw [nd_bind_one (show NonDet.assertOpt (some f) σ = ({(f, σ)}, False) from rfl)]
  rw [nd_bind_one (tcbSchedAction_eq _ hf)]
  rw [nd_bind_one (tcbReleaseRemove_eq _ f)]
  have kf : ∀ b, (relDeq (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) f b).kheap f = some (.tcb xf) := fun b => hf
  rw [nd_bind_one (threadSet_eq _ (kf _))]
  have nq : ∀ b, NoSwitch (updK (relDeq (rqMap σ xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) f b) f
      (.tcb (tcbSchedContextUpdate (fun _ => none) xf))) := fun b => hq
  rw [testReschedule_eq (nq _)]
  rfl

theorem schedContextDonate_eq {σ : State Unit} {sc d f : ObjRef} {c : SchedContext} {n : Nat} {xf xd : Tcb}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hcf : c.scTcb = some f) (hf : σ.kheap f = some (.tcb xf))
    (hd : σ.kheap d = some (.tcb xd)) (hfd : f ≠ d) (hq : NoSwitch σ) :
    schedContextDonate (Z := Unit) sc d σ = ({((), donStep σ sc d f c n xf xd)}, False) := by
  have fsc : f ≠ sc := fun e => by rw [e, hsc] at hf; cases hf
  have dsc : d ≠ sc := fun e => by rw [e, hsc] at hd; cases hd
  unfold schedContextDonate
  rw [nd_bind_one (show getScObjRef (Z := Unit) SchedContext.scTcb sc σ = ({(some f, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (getSchedContext_eq' hsc), hcf]; rfl)]
  unfold NonDet.when
  rw [if_pos (Option.some_ne_none f), nd_bind_one (donInner_eq hf hq)]
  have ksc : (donMid σ f xf).kheap sc = some (.schedContext c n) := by
    rw [donMid_kheap, Function.update_of_ne fsc.symm]; exact hsc
  rw [nd_bind_one (updateSchedContext_eq _ ksc)]
  have kd : (updK (donMid σ f xf) sc (.schedContext (scTcbUpdate (fun _ => some d) c) n)).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne dsc, donMid_kheap, Function.update_of_ne hfd.symm]; exact hd
  refine (threadSet_eq _ kd).trans ?_
  rfl

/-- **The donation step keeps the equivalences**: the old owner `f` is the subject's own thread (`hf`); the context and the receiver `d`
are written with the same object in both runs when observed. -/
theorem donStep_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc d f : ObjRef} {cs ct : SchedContext} {n m : Nat} {xfs xft xds xdt : Tcb} (hf : aag.canRead f)
    (hfs : s.kheap f = some (.tcb xfs)) (hft : t.kheap f = some (.tcb xft))
    (hscs : s.kheap sc = some (.schedContext cs n)) (hsct : t.kheap sc = some (.schedContext ct m))
    (hds : s.kheap d = some (.tcb xds)) (hdt : t.kheap d = some (.tcb xdt)) :
    ReadsEquiv aag (donStep s sc d f cs n xfs xds) (donStep t sc d f ct m xft xdt) ∧
      AffectsEquiv aag l (donStep s sc d f cs n xfs xds) (donStep t sc d f ct m xft xdt) := by
  have exf : xfs = xft := by
    have e := kheap_eq_of_obs hI hA (Or.inl hf)
    rw [hfs, hft] at e
    simpa using e
  subst exf
  have mid : ReadsEquiv aag (donMid s f xfs) (donMid t f xfs) ∧ AffectsEquiv aag l (donMid s f xfs) (donMid t f xfs) := by
    unfold donMid
    have r1 := rqMap_equiv hI hA xfs.tcbDomain xfs.tcbPriority (tcbSchedDequeue f)
    have r2 := (⟨r1.1.relDeq f _ _, r1.2.relDeq f _ _⟩ :
      ReadsEquiv aag (relDeq (rqMap s xfs.tcbDomain xfs.tcbPriority (tcbSchedDequeue f)) f
        (if s.releaseQueue ≠ [] ∧ the s.releaseQueue.head? = f then true else s.reprogramTimer))
        (relDeq (rqMap t xfs.tcbDomain xfs.tcbPriority (tcbSchedDequeue f)) f
          (if t.releaseQueue ≠ [] ∧ the t.releaseQueue.head? = f then true else t.reprogramTimer)) ∧
      AffectsEquiv aag l (relDeq (rqMap s xfs.tcbDomain xfs.tcbPriority (tcbSchedDequeue f)) f
        (if s.releaseQueue ≠ [] ∧ the s.releaseQueue.head? = f then true else s.reprogramTimer))
        (relDeq (rqMap t xfs.tcbDomain xfs.tcbPriority (tcbSchedDequeue f)) f
          (if t.releaseQueue ≠ [] ∧ the t.releaseQueue.head? = f then true else t.reprogramTimer)))
    have r3 := write2_equiv r2.1 r2.2 f (NonArch.tcb { xfs with tcbSchedContext := none })
      (NonArch.tcb { xfs with tcbSchedContext := none }) fun _ => rfl
    rw [← hI.curThread]
    split_ifs
    · exact ⟨r3.1.schedUpd_same _, r3.2.schedUpd_any _ _⟩
    · exact r3
  have w1 := write2_equiv mid.1 mid.2 sc (NonArch.schedContext { cs with scTcb := some d } n)
    (NonArch.schedContext { ct with scTcb := some d } m) fun h => by
      have e := kheap_eq_of_obs hI hA h
      rw [hscs, hsct] at e
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
  have w2 := write2_equiv w1.1 w1.2 d (NonArch.tcb { xds with tcbSchedContext := some sc })
    (NonArch.tcb { xdt with tcbSchedContext := some sc }) fun h => by
      have e := kheap_eq_of_obs hI hA h
      rw [hds, hdt] at e
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
      rw [e]
  exact w2

end

end Fl4ProofsA64.P4
