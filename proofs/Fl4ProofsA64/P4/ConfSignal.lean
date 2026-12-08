/-
P4 (DESIGN.md §9), confidentiality **C2, the first `reads_respects`: Signal and non-blocking Send** (l4v `proof/infoflow/Ipc_IF.thy`:
`send_signal_reads_respects`, `send_ipc_reads_respects`), with the two-label witnesses.

**Scope (stated so that it is not read as more).** The covered computations are the ones that **wake no thread**:
* `sendSignal_pending_reads_respects`: `sendSignal n b` on a notification that is idle with no bound thread, idle with a bound thread
  that is not blocked receiving, or already active (`SigPending n`). The signal is *pended*: the badge is stored (combined with
  the pending one). A signal that wakes a waiter (a `waitingNtfn` queue, or a receive-blocked bound thread: `cancelIpc`,
  `maybeDonateSc`, `possibleSwitchTo`, the refill check) is the next stage (C3); those branches are excluded by the
  precondition `SigPending`, not assumed away elsewhere.
* `sendIpc_nbDrop_reads_respects`: a non-blocking send on an endpoint with no receiver queued (`idleEP` or `sendEP`) does nothing:
  the NBSend drop.
**How much this says.** `SigPending` is narrow (it is the whole Signal precondition, and it excludes every waking branch);
`AffectsEquiv` is trivially true when the subject cannot affect the observer, so `ReadsRespects` is meaningful only together
with integrity (which says what the subject may write) and with the wake-up stage. The theorems are the unit the later stages are
built on, not a statement about whole syscalls. `schedBind` is also read in the reverse direction by the return path (review
note P2-5): C3 adds it where the donation steps are covered.
No [J]/[P]/[W]; no `PasRefined`, no hook: the theorems hold for every policy. The policy enters through the **equivalences**:
* an observed notification (readable by the subject, or readable by the observer `l` when the subject can affect `l`) is equal in the
  two runs, so both runs store the same object (`write_same`);
* an unobserved one may differ between the runs, and the stored objects then differ, but no equivalence reads them (`write_unobs`).

Witnesses (`§ Witnesses`): with the policy edge `lo —notify→ hi` the two runs signal `hi`'s notification from states that differ there
(idle vs. a pending badge); the outcomes still differ at that object and are `ReadsEquiv` for `lo`
(`signal_lo_to_hi_nonvacuous`). With a read edge `lo —read→ hi` the same pair is **not** `ReadsEquiv` for `lo`
(`signal_with_read_edge_premise_fails`): the premise of the theorem excludes it. With `hi —notify→ lo` the subject `hi` affects `lo`,
and a pair differing in `lo`'s notification is excluded by `AffectsEquiv` (`signal_hi_to_lo_affects_premise`).
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-! ### Signal on a notification with no waiter -/

/-- The notification after a signal that wakes no one: the badge is stored, or combined with the pending one. -/
def sigPend (b : Badge) (n : Notification) : Notification :=
  ntfnObjUpdate (fun o => match o with
    | .activeNtfn b' => .activeNtfn (combineNtfnBadges b b')
    | _ => .activeNtfn b) n

/-- `sendSignal n` wakes no thread: the notification is active, or idle with no bound thread, or idle with a bound thread that is
not blocked on a receive. -/
def SigPending (n : ObjRef) (σ : State Z) : Prop :=
  ∃ x, σ.kheap n = some (.notification x) ∧
    ((∃ b, x.ntfnObj = .activeNtfn b) ∨
     (x.ntfnObj = .idleNtfn ∧ (x.ntfnBoundTcb = none ∨
        ∃ tcb y, x.ntfnBoundTcb = some tcb ∧ σ.kheap tcb = some (.tcb y) ∧ receiveBlocked y.tcbState = false)))

/-- The one outcome of a pending signal. -/
theorem sendSignal_pending_eq {σ : State Z} {n : ObjRef} (b : Badge) (h : SigPending n σ) :
    ∃ x, σ.kheap n = some (.notification x) ∧
      sendSignal n b σ = ({((), updK σ n (.notification (sigPend b x)))}, False) := by
  obtain ⟨x, hk, hc⟩ := h
  refine ⟨x, hk, ?_⟩
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  obtain ⟨o, bt, sc⟩ := x
  rcases hc with ⟨b', hb'⟩ | ⟨hid, hbt | ⟨tcb, y, hbt, hy, hrb⟩⟩
  · simp only at hb'
    subst hb'
    exact setNotification_eq _ hk
  · simp only at hid hbt
    subst hid; subst hbt
    exact setNotification_eq _ hk
  · simp only at hid hbt
    subst hid; subst hbt
    show (getThreadState tcb >>= _) σ = _
    rw [nd_bind_one (getThreadState_eq hy)]
    simp only [hrb, Bool.false_eq_true, ↓reduceIte]
    exact setNotification_eq _ hk

/-- **`reads_respects` of a pending Signal** (l4v `send_signal_reads_respects`, no-waiter branch). -/
theorem sendSignal_pending_reads_respects (aag : PASA L) (l : L) (n : ObjRef) (b : Badge) :
    ReadsRespects aag l (SigPending n) (sendSignal n b : SMonad Z Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨xs, hks, hes⟩ := sendSignal_pending_eq b hs
  obtain ⟨xt, hkt, het⟩ := sendSignal_pending_eq b ht
  rw [hes] at hx
  rw [het] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  refine ⟨rfl, ?_⟩
  by_cases hobs : aag.canRead n ∨ aag.canAffect l n
  · have e := kheap_eq_of_obs hI hA hobs
    rw [hks, hkt] at e
    obtain rfl : xs = xt := KernelObject.notification.inj (Option.some.inj e)
    exact ⟨hI.write_same n (NonArch.notification _), hA.write_same n (NonArch.notification _)⟩
  · push_neg at hobs
    exact ⟨hI.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.1,
      hA.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.2⟩

/-! ### Non-blocking Send with no receiver -/

theorem partialInv_endpoint (x : Endpoint) : partialInv KernelObject.endpoint (.endpoint x) = some x := by
  have hu : ∃! y, KernelObject.endpoint y = .endpoint x := ⟨x, rfl, fun y h => by cases h; rfl⟩
  unfold partialInv The
  simp only [hu, ↓reduceIte, ↓reduceDIte]
  have h := (Classical.choose_spec hu).1
  injection h with h
  rw [h]

theorem getEndpoint_eq {σ : State Z} {p : ObjRef} {x : Endpoint} (hk : σ.kheap p = some (.endpoint x)) :
    getEndpoint (Z := Z) p σ = ({(x, σ)}, False) := by
  show getSimpleKo KernelObject.endpoint p σ = _
  unfold getSimpleKo
  show (getObject p >>= _) σ = _
  rw [nd_bind_one (getObject_eq hk)]
  show (NonDet.assert _ >>= _) σ = _
  rw [nd_bind_one (show NonDet.assert (σ := State Z) (isSimpleType (.endpoint x)) σ = ({((), σ)}, False) by
    simp [NonDet.assert, isSimpleType, aType])]
  simp only [partialInv_endpoint]; rfl

/-- The endpoint has no receiver queued: a non-blocking send finds nothing to do. -/
def EpNoRecv (ep : ObjRef) (σ : State Z) : Prop :=
  ∃ e, σ.kheap ep = some (.endpoint e) ∧ (e = .idleEP ∨ ∃ q, e = .sendEP q)

theorem sendIpc_nbDrop_eq {σ : State Z} {ep : ObjRef} (call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread : ObjRef)
    (h : EpNoRecv ep σ) : sendIpc false call badge cg cgr cd thread ep σ = ({((), σ)}, False) := by
  obtain ⟨e, hk, hc⟩ := h
  unfold sendIpc
  show (getEndpoint ep >>= _) σ = _
  rw [nd_bind_one (getEndpoint_eq hk)]
  rcases hc with rfl | ⟨q, rfl⟩ <;> rfl

/-- **`reads_respects` of the NBSend drop** (l4v `send_ipc_reads_respects`, non-blocking, no receiver). -/
theorem sendIpc_nbDrop_reads_respects (aag : PASA L) (l : L) (ep : ObjRef) (call : Bool) (badge : Badge) (cg cgr cd : Bool)
    (thread : ObjRef) :
    ReadsRespects aag l (EpNoRecv ep) (sendIpc false call badge cg cgr cd thread ep : SMonad Z Unit) := by
  intro s t hI hA hs ht x hx y hy
  rw [sendIpc_nbDrop_eq call badge cg cgr cd thread hs] at hx
  rw [sendIpc_nbDrop_eq call badge cg cgr cd thread ht] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  exact ⟨rfl, hI, hA⟩

/-! ### Witnesses: two labels `lo`, `hi`

Object `0` is `hi`'s, every other object is `lo`'s (as `exAag`); the policy graph is a parameter. -/

section Witnesses

open ExL

/-- The two-label policy with graph `g` and subject `sub`. -/
def wAag (g : AuthGraph ExL) (sub : ExL) : PASA ExL where
  objAbs := fun p => if p = 0 then ExL.hi else ExL.lo
  asidAbs := fun _ => ExL.lo
  irqAbs := fun _ => ExL.lo
  policy := g
  subject := sub
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {sub}
  replyGrantLabels := ∅

/-- The state with the notification `o` at object `q` and nothing else. -/
def wS (q : ObjRef) (o : Notification) : State Unit :=
  { exS with kheap := fun x => if x = q then some (.notification o) else none }

/-- With a graph that gives `lo` nothing to read but itself, `lo` reads only `lo`. -/
theorem wReads_notify {l d : ExL} (h : SubjectReads (gOf [(ExL.lo, .notify, ExL.hi)]) l d) (hl : l = ExL.lo) : d = ExL.lo := by
  subst hl
  induction h <;> simp_all [gOf]

theorem wAffects_notify_hi {d : ExL} (h : SubjectAffects (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.hi d) : d = ExL.hi ∨ d = ExL.lo := by
  induction h <;> simp_all [gOf]

theorem wReads_notify_hi {d : ExL} (h : SubjectReads (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.lo d) : d = ExL.lo := by
  induction h <;> simp_all [gOf]

/-- The two notifications of the witness: idle, and active with badge `5`. -/
def nIdle : Notification := ⟨.idleNtfn, none, none⟩
def nAct : Notification := ⟨.activeNtfn 5, none, none⟩

theorem wS_pending (q : ObjRef) {o : Notification} (h : o = nIdle ∨ o = nAct) : SigPending q (wS q o) := by
  refine ⟨o, by simp [wS], ?_⟩
  rcases h with rfl | rfl
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨5, rfl⟩

theorem wS_ne : wS 0 nIdle ≠ wS 0 nAct := fun h => by
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [wS, nIdle, nAct] at this

/-- `lo —notify→ hi`, subject `lo`: the two states differ at `hi`'s notification, and `lo` cannot tell them apart. -/
theorem wReadsEquiv_lo : ReadsEquiv (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo) (wS 0 nIdle) (wS 0 nAct) := by
  refine
    { states := ?_
      curThread := rfl
      curDomain := rfl
      schedulerAction := rfl
      irqState := rfl
      curTime := rfl
      consumedTime := rfl
      domainTime := rfl
      domSched := rfl
      curSc := fun _ => rfl
      workUnits := rfl
      timeState := rfl
      lastMachineTime := rfl
      irqMasks := rfl
      releaseQueue := rfl }
  intro d hd
  have hd' : d = ExL.lo := wReads_notify hd rfl
  subst hd'
  have hne : ∀ x : ObjRef, (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo).objAbs x = ExL.lo → x ≠ 0 :=
    fun x hx h => by simp [wAag, h] at hx
  refine
    { kheap := fun x hx => by
        show (if x = 0 then some (KernelObject.notification nIdle) else none) = (if x = 0 then some (KernelObject.notification nAct) else none)
        rw [if_neg (hne x hx), if_neg (hne x hx)]
      machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      cdt := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun a _ _ => ⟨rfl, fun p hp => by simp [wS, exS] at hp⟩
      hyp := fun x hx => ⟨rfl, rfl, by simp [hwVcpuOf, vcpuAt, wS, hne x hx]⟩
      fpu := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      releaseQueue := rfl }

theorem wAffects_lo : AffectsEquiv (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo) ExL.lo (wS 0 nIdle) (wS 0 nAct) := by
  intro _
  have hne : ∀ x : ObjRef, SubjectReads (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo ((wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo).objAbs x)
      → x ≠ 0 := fun x hx h => by
    have := wReads_notify hx rfl
    simp [wAag, h] at this
  have hd : ∀ x : ObjRef, SubjectReads (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo ((wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo).objAbs x)
      → x ≠ 0 := hne
  refine
    { kheap := fun x hx => by
        show (if x = 0 then some (KernelObject.notification nIdle) else none) = (if x = 0 then some (KernelObject.notification nAct) else none)
        rw [if_neg (hd x hx), if_neg (hd x hx)]
      machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      cdt := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun a _ _ => ⟨rfl, fun p hp => by simp [wS, exS] at hp⟩
      hyp := fun x hx => ⟨rfl, rfl, by simp [hwVcpuOf, vcpuAt, wS, hd x hx]⟩
      fpu := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      releaseQueue := rfl }

/-- **L→H Signal, non-vacuous**: from two states `lo` cannot distinguish, the signals to `hi`'s notification leave states that
differ at that notification (idle ↦ badge `2`, active `5` ↦ `2 ||| 5`) and are still `ReadsEquiv` for `lo`. -/
theorem signal_lo_to_hi_nonvacuous :
    ∃ s t s' t' : State Unit, ReadsEquiv (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo) s t ∧
      ((sendSignal 0 2 : SMonad Unit Unit) s).1 = {((), s')} ∧ ((sendSignal 0 2 : SMonad Unit Unit) t).1 = {((), t')} ∧
      s' ≠ t' ∧ ReadsEquiv (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo) s' t' := by
  have hs := wS_pending 0 (o := nIdle) (Or.inl rfl)
  have ht := wS_pending 0 (o := nAct) (Or.inr rfl)
  obtain ⟨xs, hks, hes⟩ := sendSignal_pending_eq (Z := Unit) 2 hs
  obtain ⟨xt, hkt, het⟩ := sendSignal_pending_eq (Z := Unit) 2 ht
  refine ⟨wS 0 nIdle, wS 0 nAct, _, _, wReadsEquiv_lo, by rw [hes], by rw [het], ?_, ?_⟩
  · have e1 : xs = nIdle := by simpa [wS] using hks.symm
    have e2 : xt = nAct := by simpa [wS] using hkt.symm
    subst e1 e2
    intro h
    have := congrArg (fun σ : State Unit => σ.kheap 0) h
    simp [wS, updK, sigPend, ntfnObjUpdate, nIdle, nAct, combineNtfnBadges] at this
  · have := sendSignal_pending_reads_respects (Z := Unit) (wAag (gOf [(ExL.lo, .notify, ExL.hi)]) ExL.lo) ExL.lo 0 2
      (wS 0 nIdle) (wS 0 nAct) wReadsEquiv_lo wAffects_lo hs ht _ (by rw [hes]; rfl) _ (by rw [het]; rfl)
    exact this.2.1

/-- **The H→L read counterexample**: with a read edge `lo —read→ hi` the same pair of states is *not* `ReadsEquiv` for `lo`, so the
theorem does not apply to it: `lo` could distinguish them. -/
theorem signal_with_read_edge_premise_fails :
    ¬ ReadsEquiv (wAag (gOf [(ExL.lo, .read, ExL.hi)]) ExL.lo) (wS 0 nIdle) (wS 0 nAct) := fun h => by
  have := (h.states ExL.hi (SubjectReads.read (by simp [wAag, gOf]))).kheap 0 (by simp [wAag])
  simp [wS, nIdle, nAct] at this

/-- **The H→L affects counterexample**: with `hi —notify→ lo` the subject `hi` can affect `lo`, so two runs that differ in `lo`'s
notification are excluded by `AffectsEquiv` for the observer `lo`, although they are `ReadsEquiv` for `hi`. -/
theorem signal_hi_to_lo_affects_premise :
    ReadsEquiv (wAag (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.hi) (wS 5 nIdle) (wS 5 nAct) ∧
    ¬ AffectsEquiv (wAag (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.hi) ExL.lo (wS 5 nIdle) (wS 5 nAct) := by
  constructor
  · refine
      { states := ?_
        curThread := rfl
        curDomain := rfl
        schedulerAction := rfl
        irqState := rfl
        curTime := rfl
        consumedTime := rfl
        domainTime := rfl
        domSched := rfl
        curSc := fun _ => rfl
        workUnits := rfl
        timeState := rfl
        lastMachineTime := rfl
        irqMasks := rfl
        releaseQueue := rfl }
    intro d hd
    have hd' : d = ExL.hi := by
      induction hd <;> simp_all [gOf, wAag]
    subst hd'
    have hne : ∀ x : ObjRef, (wAag (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.hi).objAbs x = ExL.hi → x ≠ 5 :=
      fun x hx h => by simp [wAag, h] at hx
    refine
      { kheap := fun x hx => by
          show (if x = 5 then some (KernelObject.notification nIdle) else none) = (if x = 5 then some (KernelObject.notification nAct) else none)
          rw [if_neg (hne x hx), if_neg (hne x hx)]
        machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        cdt := fun _ _ => rfl
        isOriginal := fun _ _ => rfl
        irqStates := fun _ _ => rfl
        irqNode := fun _ _ => rfl
        readyQueues := fun _ _ => rfl
        asids := fun a _ _ => ⟨rfl, fun p hp => by simp [wS, exS] at hp⟩
        hyp := fun x hx => ⟨rfl, rfl, by simp [hwVcpuOf, vcpuAt, wS]⟩
        fpu := fun _ _ => rfl
        cdtList := fun _ _ => rfl
        releaseQueue := rfl }
  · intro h
    have hc : (wAag (gOf [(ExL.hi, .notify, ExL.lo)]) ExL.hi).canAffectLabel ExL.lo :=
      ⟨ExL.lo, SubjectAffects.ep (auth := .notify) (by simp [wAag, gOf]) (by decide), SubjectReads.lrefl⟩
    have := (h hc).kheap 5 (by simp [wAag]; exact SubjectReads.lrefl)
    simp [wS, nIdle, nAct] at this

end Witnesses

end

end Fl4ProofsA64.P4
