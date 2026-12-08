/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3b2: the top-level witness of `callKernel (.syscallEvent .sysNBSend)`** (`ConfTopKernel`), the two-domain policy `wAagS` on the diagonal graph `gD` (`ConfWitSched`).
State `sT o`: `ConfWitSched`'s subject thread `1` (`tLo` with the FPU disabled, context `7` = `scL`), its idle thread and domains, no release queue, and the hidden notification `3` (`o`) the two runs differ in;
the clock is set so that `updateTimeStamp` adds no consumed time (`tmF`) and `numDomains = 1` is the one configuration premise (the build configuration `kernelConfig` is opaque).
The `NBSend` finds no cap (the CSpace root is null): `when false handleFault` does nothing.
-/
import Fl4ProofsA64.P4.ConfTopKernel
import Fl4ProofsA64.P4.ConfWitSched2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The subject's thread with the FPU disabled (the scheduler's arch scope). -/
def tLf : Tcb := { tLo with tcbFlags := {TcbFlag.fpuDisabled} }

/-- The common state: no hidden object yet. -/
def u0 : State DetExt :=
  { (wtS nIdle) with
    kheap := fun p => if p = 1 then some (.tcb tLf) else if p = 7 then some (.schedContext scL 0) else none,
    idleThread := idleThreadPtr, curDomain := loD, domainList := [(0, 5), (1, 5)], domainIndex := 0, domainStartIndex := 0,
    domainTime := 3, readyQueues := fun _ _ => [], releaseQueue := [], schedulerAction := .resumeCurThread, reprogramTimer := false }

/-- The clock is the one `updateTimeStamp` will read: no time passes. -/
def tmF (σ : State DetExt) : State DetExt := { σ with curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime }

def sT (o : Notification) : State DetExt := tmF (updK u0 3 (.notification o))

theorem StatesEquivFor.tmF {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) : StatesEquivFor P Q R S (Fl4ProofsA64.P4.tmF s) (Fl4ProofsA64.P4.tmF t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem ReadsEquiv.tmF {aag : PASA ExL} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (Fl4ProofsA64.P4.tmF s) (Fl4ProofsA64.P4.tmF t) :=
  { h with states := fun d hd => (h.states d hd).tmF, curTime := by simp only [Fl4ProofsA64.P4.tmF, h.timeState, h.lastMachineTime] }

theorem AffectsEquiv.tmF {aag : PASA ExL} {l : ExL} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.tmF s) (Fl4ProofsA64.P4.tmF t) := fun hc => StatesEquivFor.tmF (h hc)

theorem sT_k1 (o : Notification) : (sT o).kheap 1 = some (.tcb tLf) := by simp [sT, tmF, u0, updK_kheap]
theorem sT_k7 (o : Notification) : (sT o).kheap 7 = some (.schedContext scL 0) := by simp [sT, tmF, u0, updK_kheap]

theorem sT_pair (o o' : Notification) (hne : o ≠ o') : ReadsEquiv wAagS (sT o) (sT o') ∧ AffectsEquiv wAagS ExL.lo (sT o) (sT o') ∧ sT o ≠ sT o' :=
  ⟨((ReadsEquiv.refl wAagS u0).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF,
    ((AffectsEquiv.refl wAagS ExL.lo u0).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF,
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [sT, tmF, u0, updK_kheap] at this
      exact this)⟩

/-! ### The budget stage on a state with the witness's time facts -/

structure TmS (σ : State DetExt) : Prop where
  k7 : σ.kheap 7 = some (.schedContext scL 0)
  k1 : σ.kheap 1 = some (.tcb tLf)
  cur : σ.curThread = 1
  sc : σ.curSc = 7
  rq : σ.releaseQueue = []
  cons : σ.consumedTime = 0
  dom : σ.domainTime ≠ 0
  act : σ.schedulerAction = .resumeCurThread
  rp : σ.reprogramTimer = false

section Eval

theorem ts_suff_eq {σ : State DetExt} (h : TmS σ) : readScRefillSufficient (Z := DetExt) σ.curSc σ.consumedTime σ = some true := by
  rw [h.sc, h.cons]
  unfold readScRefillSufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq (h.k7), if_neg (by simp [scL, scT] : scL.scRefills ≠ [])]
  simpa [Lookup.oreturn, scL, scT, scW, refillHd, the] using (refill_scW 1 0).2

theorem ts_dom {σ : State DetExt} (h : TmS σ) : isCurDomainExpired σ = false := by
  simp only [isCurDomainExpired, decide_eq_false_iff_not]; exact fun h' => h.dom h'.2

/-- **`checkBudget` on the witness state** has the one outcome `true`, the state unchanged (the budget is sufficient, the domain not expired). -/
theorem ts_cb {σ : State DetExt} (h : TmS σ) (x : Bool × State DetExt) : x ∈ ((checkBudget : SMonad DetExt Bool) σ).1 ↔ x = (true, σ) := by
  unfold checkBudget
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (σ.curSc, σ) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.consumedTime, σ) := hy2
    rw [e2] at h2
    obtain ⟨⟨b, st⟩, hy3, h3⟩ := bind_mem h2
    obtain ⟨hf, hs⟩ := getsThe_mem' hy3
    dsimp only at hf hs h3
    rw [hs] at h3
    have hb : b = true := Option.some.inj (hf.symm.trans (ts_suff_eq h))
    subst hb
    rw [if_pos rfl] at h3
    obtain ⟨z, hz, h4⟩ := bind_mem h3
    have ez : z = (isCurDomainExpired σ, σ) := hz
    rw [ez] at h4
    rw [pure_mem h4, ts_dom h]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(σ.curSc, σ), rfl, bind_mem' ⟨(σ.consumedTime, σ), rfl, bind_mem' ⟨(true, σ), getsThe_mem _ (ts_suff_eq h), ?_⟩⟩⟩
    rw [if_pos rfl]
    refine bind_mem' ⟨(isCurDomainExpired σ, σ), rfl, ?_⟩
    rw [ts_dom h]
    rfl

theorem sT_TmS (o : Notification) : TmS (sT o) := ⟨sT_k7 o, sT_k1 o, rfl, rfl, rfl, rfl, by show (3 : Word64) ≠ 0; decide, rfl, rfl⟩

theorem tsF_TmS {σ : State DetExt} (h : TmS σ) (hnd : numDomains = 1) (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) : TmS (tsF σ) where
  k7 := h.k7
  k1 := h.k1
  cur := h.cur
  sc := h.sc
  rq := h.rq
  act := h.act
  rp := h.rp
  cons := by show σ.consumedTime + (gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime) = 0; rw [h.cons, hc, BitVec.sub_self]; rfl
  dom := by show (if numDomains > 1 then (if _ then 0 else _) else σ.domainTime) ≠ 0; simp [hnd]; exact h.dom

theorem ts_cbr {σ : State DetExt} (h : TmS σ) (x : Bool × State DetExt) : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) σ).1 ↔ x = (true, σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb tLf) := by rw [h.cur]; exact h.k1
  have hg : getThreadState σ.curThread σ = ({(ThreadState.running, σ)}, False) := threadGet_eq _ hk
  unfold checkBudgetRestart
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    rw [(ts_cb h y1).1 hy1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.curThread, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    rw [hg] at hy3
    rw [Set.mem_singleton_iff.mp hy3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    rcases when_memT hy4 with ⟨hc, -⟩ | ⟨-, e4⟩
    · exact absurd rfl hc.1
    · rw [e4] at h4
      exact pure_mem h4
  · intro hx
    subst hx
    refine bind_mem' ⟨(true, σ), (ts_cb h _).2 rfl, bind_mem' ⟨(σ.curThread, σ), rfl, bind_mem' ⟨(ThreadState.running, σ), by rw [hg]; rfl, ?_⟩⟩⟩
    refine bind_mem' ⟨((), σ), ?_, rfl⟩
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl

/-! ### The event: time update, budget check, the failing `NBSend` -/

theorem gct_ex (ms : MachineState) : (gctCur ms.timeState ms.lastMachineTime,
    { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime }) ∈ (getCurrentTime ms).1 :=
  ⟨((), { ms with timeState := ms.timeState + 1 }), rfl, (timeOracle (ms.timeState + 1), _), rfl, (ms.lastMachineTime, _), rfl,
    (unat ms.lastMachineTime, _), rfl, (min (unat (-(getCurrentTimeBuffer + 1))) (unat ms.lastMachineTime + timeOracle (ms.timeState + 1)), _), rfl,
    ((), _), rfl, rfl⟩

theorem uts_ex (hnd : numDomains = 1) (σ : State DetExt) : ((), tsF σ) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
  have hg := doMachineOp_mem_rev (σ := σ) (gct_ex σ.machineState)
  unfold updateTimeStamp
  refine ⟨(σ.curTime, σ), rfl, _, hg, _, rfl, _, rfl, _, rfl, _, rfl, ?_⟩
  simp [NonDet.when, NonDet.pure, hnd, tsF, tsArgs, clkSet]

theorem runWP {α : Type} {m : SMonad DetExt α} {s s' : State DetExt} {a : α} (h : m s = ({(a, s')}, False)) :
    (withoutPreemption m : PMonad DetExt α).run s = ({(.ok a, s')}, False) := by
  unfold withoutPreemption NonDetE.liftE
  rw [ExceptT.run_lift]
  show (m >>= _) s = _
  rw [nd_bind_one h]; rfl

theorem capReg_ev {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLf)) (hc : σ.curThread = 1) (r : Register) :
    (getCapReg r : SMonad DetExt CapRef) σ = ({(dataToCptr (tLf.tcbArch.tcbContext.userRegs r), σ)}, False) := by
  unfold getCapReg
  rw [nd_bind_singleA (show (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False) from rfl)]
  rw [hc]
  unfold NonDet.liftM
  show (asUser (Z := DetExt) 1 (getRegister r) >>= fun x => (NonDet.pure (dataToCptr x) : SMonad DetExt CapRef)) σ = _
  rw [nd_bind_singleA (asUser_getRegister_eqAD hk r)]
  rfl

theorem front_fail {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLf)) (cp : CapRef) (info : MessageInfo) :
    (frontM 1 cp info : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ =
      ({(.error (.capFault (ofBl cp) false .invalidRoot), σ)}, False) := by
  unfold frontM
  refine run_bind_errorD ?_ _
  unfold capFaultOnFailure
  rw [run_handleE_errA (m := lookupCapAndSlot (Z := DetExt) 1 cp)]
  · exact run_throwErrorD _ _
  · unfold lookupCapAndSlot
    refine run_bind_errorD ?_ _
    unfold lookupSlotForThread resolveAddressBits
    rw [run_bind_okA (run_liftEA (getTcb_oneAD hk)), show tLf.tcbCtable = Cap.nullCap from rfl]
    simp only [resolveAddressBits']
    exact run_throwErrorD _ _

theorem hi_fail {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLf)) (hc : σ.curThread = 1) (cp : CapRef) :
    (handleInvocation false false false false cp : PMonad DetExt Unit).run σ = ({(.ok (), σ)}, False) := by
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False)))]
  try dsimp only
  rw [hc]
  rw [run_bind_okA (runWP (getMessageInfo_eqAD hk))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWP (m := ExceptT.run (frontM 1 cp _)) (front_fail hk cp _))]
  try dsimp only
  exact runWP rfl

theorem liftE_ok {α : Type} {n : SMonad DetExt α} {s s' : State DetExt} {a : α} (h : (a, s') ∈ (n s).1) :
    (Except.ok a, s') ∈ ((NonDetE.liftE n : PMonad DetExt α) s).1 := ⟨(a, s'), h, rfl⟩

theorem bindE_exm {α β : Type} {m : PMonad DetExt α} {f : α → PMonad DetExt β} {s s1 : State DetExt} {a : α} {x : Except Unit β × State DetExt}
    (hm : (Except.ok a, s1) ∈ (m s).1) (hx : x ∈ ((f a) s1).1) : x ∈ ((m >>= f : PMonad DetExt β) s).1 := ⟨(Except.ok a, s1), hm, hx⟩

/-- **The event stage's one outcome**: the time update, the successful budget check, the `NBSend` that finds no cap. -/
theorem ev_mem (hnd : numDomains = 1) {σ : State DetExt} (h : TmS σ)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) (x : Except Unit Unit × State DetExt) :
    x ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) σ).1 ↔ x = (.ok (), tsF σ) := by
  have h1 := tsF_TmS h hnd hc
  have hk : (tsF σ).kheap 1 = some (.tcb tLf) := h1.k1
  have hcur : (tsF σ).curThread = 1 := h1.cur
  rw [handleEvent_sys]
  constructor
  · intro hx
    rcases bindE_mem hx with ⟨a, s1, hm, hx1⟩ | ⟨e, s1, hm, rfl⟩
    · obtain ⟨a', s1', hm', e1⟩ := liftE_mem hm
      obtain rfl : s1 = tsF σ := (Prod.mk.inj e1).2.trans (Prod.mk.inj (uts_mem hm')).2
      rcases bindE_mem hx1 with ⟨r, s2, hm2, hx2⟩ | ⟨e, s2, hm2, rfl⟩
      · obtain ⟨r', s2', hm2', e2⟩ := liftE_mem hm2
        obtain ⟨hr, hs⟩ := Prod.mk.inj ((ts_cbr h1 _).1 hm2')
        obtain rfl : s2 = tsF σ := (Prod.mk.inj e2).2.trans hs
        obtain rfl : r = true := (Except.ok.inj (Prod.mk.inj e2).1).trans hr
        unfold NonDetE.whenE at hx2
        rw [if_pos rfl] at hx2
        change x ∈ ((handleSend false : PMonad DetExt Unit) (tsF σ)).1 at hx2
        unfold handleSend at hx2
        rcases bindE_mem hx2 with ⟨cp, s3, hm3, hx3⟩ | ⟨e, s3, hm3, rfl⟩
        · obtain ⟨cp', s3', hm3', e3⟩ := liftE_mem hm3
          rw [capReg_ev hk hcur] at hm3'
          obtain ⟨-, hs3⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm3')
          obtain rfl : s3 = tsF σ := (Prod.mk.inj e3).2.trans hs3
          have hx4 : x ∈ ((handleInvocation false false false false cp : PMonad DetExt Unit).run (tsF σ)).1 := hx3
          rw [hi_fail hk hcur] at hx4
          exact Set.mem_singleton_iff.mp hx4
        · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm3
          cases e3
      · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm2
        cases e3
    · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm
      cases e3
  · intro hx
    subst hx
    refine bindE_exm (liftE_ok (uts_ex hnd σ)) (bindE_exm (liftE_ok ((ts_cbr h1 _).2 rfl)) ?_)
    unfold NonDetE.whenE
    rw [if_pos rfl]
    change _ ∈ ((handleSend false : PMonad DetExt Unit) (tsF σ)).1
    unfold handleSend
    refine bindE_exm (liftE_ok (by rw [capReg_ev hk hcur]; exact Set.mem_singleton _)) ?_
    show _ ∈ ((handleInvocation false false false false _ : PMonad DetExt Unit).run (tsF σ)).1
    rw [hi_fail hk hcur]
    exact Set.mem_singleton _

/-! ### The scheduling step and `activateThread`: one outcome each -/

theorem ts_awk {σ : State DetExt} (h : TmS σ) : ¬ the (readReleaseQNonEmptyAndReady (Z := DetExt) σ) = true := cond_nil h.rq

theorem chk_iff {σ : State DetExt} (h : TmS σ) (x : Unit × State DetExt) : x ∈ ((checkDomainTime : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  unfold checkDomainTime
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (isCurDomainExpired σ, σ) := hy1
    rw [e1, ts_dom h] at h1
    unfold NonDet.when at h1
    rw [if_neg (by simp)] at h1
    exact Set.mem_singleton_iff.mp h1
  · intro hx
    subst hx
    refine bind_mem' ⟨(isCurDomainExpired σ, σ), Set.mem_singleton _, ?_⟩
    dsimp only
    rw [ts_dom h]
    unfold NonDet.when
    rw [if_neg (by simp)]
    exact Set.mem_singleton _

theorem sw_iff {σ : State DetExt} (h : TmS σ) (x : Unit × State DetExt) : x ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb tLf) := by rw [h.cur]; exact h.k1
  have hk7 : σ.kheap σ.curSc = some (.schedContext scL 0) := by rw [h.sc]; exact h.k7
  have hn : ¬ ((7 : ObjRef) ≠ σ.curSc) := not_not.mpr h.sc.symm
  have hr : ¬ (σ.reprogramTimer = true) := by rw [h.rp]; decide
  have ec : ({ σ with curSc := 7 } : State DetExt) = σ := congrArg (fun c => ({ σ with curSc := c } : State DetExt)) h.sc.symm
  unfold switchSchedContext
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (σ.curSc, σ) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.curThread, σ) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    rw [getTcbObjRef_eq hk] at hy3
    have e3 : y3 = (tLf.tcbSchedContext, σ) := Set.mem_singleton_iff.mp hy3
    rw [e3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have e4 : y4 = (7, σ) := hy4
    rw [e4] at h4
    obtain ⟨⟨c5, s5⟩, hy5, h5⟩ := bind_mem h4
    obtain ⟨n, -, hs5⟩ := getSchedContext_mem hy5
    dsimp only at hs5 h5
    rw [hs5] at h5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    rcases when_memT hy6 with ⟨hc, -⟩ | ⟨-, e6⟩
    · exact absurd hc hn
    · rw [e6] at h6
      obtain ⟨y7, hy7, h7⟩ := bind_mem h6
      have e7 : y7 = (σ.reprogramTimer, σ) := hy7
      rw [e7] at h7
      obtain ⟨y8, hy8, h8⟩ := bind_mem h7
      rcases when_memT hy8 with ⟨hc, -⟩ | ⟨-, e8⟩
      · exact absurd hc hr
      · rw [e8] at h8
        have : x = ((), { σ with curSc := 7 }) := h8
        rw [this, ec]
  · intro hx
    subst hx
    refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, bind_mem' ⟨(tLf.tcbSchedContext, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, bind_mem' ⟨(7, σ), Set.mem_singleton _, bind_mem' ⟨(scL, σ), gSc_mem hk7, bind_mem' ⟨((), σ), ?_, ?_⟩⟩⟩⟩⟩⟩
    · unfold NonDet.when
      rw [if_neg hn]
      exact Set.mem_singleton _
    · refine bind_mem' ⟨(σ.reprogramTimer, σ), Set.mem_singleton _, bind_mem' ⟨((), σ), ?_, ?_⟩⟩
      · unfold NonDet.when
        rw [if_neg hr]
        exact Set.mem_singleton _
      · show _ ∈ ({((), { σ with curSc := 7 })}, False).1
        rw [ec]
        exact Set.mem_singleton _

theorem sc_iff {σ : State DetExt} (h : TmS σ) (x : Unit × State DetExt) : x ∈ ((scAndTimer : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  have hr : ¬ (σ.reprogramTimer = true) := by rw [h.rp]; decide
  unfold scAndTimer
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    obtain rfl := (sw_iff h _).1 hy1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.reprogramTimer, σ) := hy2
    rw [e2] at h2
    unfold NonDet.when at h2
    rw [if_neg hr] at h2
    exact Set.mem_singleton_iff.mp h2
  · intro hx
    subst hx
    refine bind_mem' ⟨((), σ), (sw_iff h _).2 rfl, bind_mem' ⟨(σ.reprogramTimer, σ), Set.mem_singleton _, ?_⟩⟩
    unfold NonDet.when
    rw [if_neg hr]
    exact Set.mem_singleton _

theorem sched_iff {σ : State DetExt} (h : TmS σ) (x : Unit × State DetExt) : x ∈ ((schedule : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  unfold schedule
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    obtain rfl := (whileLoop_stop (ts_awk h)).1 hy1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    obtain rfl := (chk_iff h _).1 hy2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have e3 : y3 = (σ.curThread, σ) := hy3
    rw [e3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have e4 : y4 = (schedulable σ.curThread σ, σ) := hy4
    rw [e4] at h4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have e5 : y5 = (σ.schedulerAction, σ) := hy5
    rw [e5] at h5
    dsimp only at h5
    rw [h.act] at h5
    exact (sc_iff h _).1 h5
  · intro hx
    subst hx
    refine bind_mem' ⟨((), σ), (whileLoop_stop (ts_awk h)).2 rfl, bind_mem' ⟨((), σ), (chk_iff h _).2 rfl, bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, bind_mem' ⟨(schedulable σ.curThread σ, σ), Set.mem_singleton _, bind_mem' ⟨(σ.schedulerAction, σ), Set.mem_singleton _, ?_⟩⟩⟩⟩⟩
    dsimp only
    rw [h.act]
    exact (sc_iff h _).2 rfl

theorem act_iff {σ : State DetExt} (h : TmS σ) (x : Unit × State DetExt) : x ∈ ((activateThread : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb tLf) := by rw [h.cur]; exact h.k1
  have hy : ¬ (tLf.tcbYieldTo ≠ none) := by simp [tLf, tLo, tcbF, defaultTcb]
  unfold activateThread
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (σ.curThread, σ) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    rw [getTcbObjRef_eq hk] at hy2
    have e2 : y2 = (tLf.tcbYieldTo, σ) := Set.mem_singleton_iff.mp hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    rcases when_memT hy3 with ⟨hc, -⟩ | ⟨-, e3⟩
    · exact absurd hc hy
    · rw [e3] at h3
      obtain ⟨y4, hy4, h4⟩ := bind_mem h3
      unfold getThreadState at hy4
      rw [threadGet_eq _ hk] at hy4
      have e4 : y4 = (tLf.tcbState, σ) := Set.mem_singleton_iff.mp hy4
      rw [e4] at h4
      exact Set.mem_singleton_iff.mp h4
  · intro hx
    subst hx
    refine bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, bind_mem' ⟨(tLf.tcbYieldTo, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, bind_mem' ⟨((), σ), ?_, ?_⟩⟩⟩
    · unfold NonDet.when
      rw [if_neg hy]
      exact Set.mem_singleton _
    · refine bind_mem' ⟨(tLf.tcbState, σ), by unfold getThreadState; rw [threadGet_eq _ hk]; exact Set.mem_singleton _, ?_⟩
      exact Set.mem_singleton _

end Eval

end

end Fl4ProofsA64.P4
