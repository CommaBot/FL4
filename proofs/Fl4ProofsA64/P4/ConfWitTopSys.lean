/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3b2: the top-level witness of `callKernel (.syscallEvent .sysNBSend)`** (`ConfTopKernel`), the two-domain policy `wAagS` on the diagonal graph `gD` (`ConfWitSched`).
State `sT o`: `ConfWitSched`'s subject thread `1` (`tLo` with the FPU disabled, context `7` = `scT`), its idle thread and domains, no release queue, and the hidden notification `3` (`o`) the two runs differ in;
the clock is set so that `updateTimeStamp` adds no consumed time (`tmF`) and `numDomains = 1` is the one configuration premise (the build configuration `kernelConfig` is opaque).
The `NBSend` finds no cap (the CSpace root is null): `when false handleFault` does nothing.
-/
import Fl4ProofsA64.P4.ConfTopKernel
import Fl4ProofsA64.P4.ConfWitSched2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The message-info register of `tLo` (the thread of the older witnesses). -/
def mO : Word := tLo.tcbArch.tcbContext.userRegs msg_info_register

/-- `tLo` with the cspace root `c` and the message-info register `m` (default: the older witnesses' `mO`). -/
def tLc (c : Cap) (m : Word := mO) : Tcb :=
  { tLo with tcbCtable := c, tcbArch := { tLo.tcbArch with tcbContext := { tLo.tcbArch.tcbContext with
    userRegs := fun r => if r = msg_info_register then m else tLo.tcbArch.tcbContext.userRegs r } } }

/-- The capability pointer `handleSend` reads from the thread's `cap_register`. -/
def capCp (c : Cap) : CapRef := dataToCptr ((tLc c).tcbArch.tcbContext.userRegs cap_register)

/-- The common state: no hidden object yet. -/
def u0 (D : Word64) : State DetExt :=
  { (wtS nIdle) with
    kheap := fun p => if p = 1 then some (.tcb tLo) else if p = 7 then some (.schedContext scT 0) else none,
    idleThread := idleThreadPtr, curDomain := loD, domainList := [(0, 5), (1, 5)], domainIndex := 0, domainStartIndex := 0,
    domainTime := D, readyQueues := fun _ _ => [], releaseQueue := [], schedulerAction := .resumeCurThread, reprogramTimer := false }

/-- The clock is the one `updateTimeStamp` will read: no time passes. -/
def tmF (σ : State DetExt) : State DetExt := { σ with curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime }

def sT (D : Word64) (o : Notification) : State DetExt := tmF (updK (u0 D) 3 (.notification o))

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

theorem sT_k1 (D : Word64) (o : Notification) : (sT D o).kheap 1 = some (.tcb tLo) := by simp [sT, tmF, u0, updK_kheap]
theorem sT_k7 (D : Word64) (o : Notification) : (sT D o).kheap 7 = some (.schedContext scT 0) := by simp [sT, tmF, u0, updK_kheap]

theorem sT_pair (D : Word64) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (sT D o) (sT D o') ∧ AffectsEquiv wAagS ExL.lo (sT D o) (sT D o') ∧ sT D o ≠ sT D o' :=
  ⟨((ReadsEquiv.refl wAagS (u0 D)).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF,
    ((AffectsEquiv.refl wAagS ExL.lo (u0 D)).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF,
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [sT, tmF, u0, updK_kheap] at this
      exact this)⟩

/-! ### The budget stage on a state with the witness's time facts -/

structure TmM (c : Cap) (σ : State DetExt) (m : Word) : Prop where
  k7 : σ.kheap 7 = some (.schedContext scT 0)
  k1 : σ.kheap 1 = some (.tcb (tLc c m))
  cur : σ.curThread = 1
  sc : σ.curSc = 7
  rq : σ.releaseQueue = []
  cons : σ.consumedTime = 0
  dom : σ.domainTime ≠ 0
  act : σ.schedulerAction = .resumeCurThread
  rp : σ.reprogramTimer = false

/-- The older witnesses' state facts: the message-info register of `tLo`. -/
abbrev TmS (c : Cap) (σ : State DetExt) : Prop := TmM c σ mO

theorem tLc_null : tLc .nullCap = tLo := by
  have e : (fun r => if r = msg_info_register then mO else tLo.tcbArch.tcbContext.userRegs r) = tLo.tcbArch.tcbContext.userRegs := by
    funext r; by_cases h : r = msg_info_register
    · subst h; simp [mO]
    · simp [h]
  unfold tLc; rw [e]; rfl

theorem TmM.k1o {σ : State DetExt} (h : TmM .nullCap σ mO) : σ.kheap 1 = some (.tcb tLo) := by
  have := h.k1; rwa [tLc_null] at this

section Eval

variable {c : Cap} {m : Word}

theorem ts_suff_eq {σ : State DetExt} (h : TmM c σ m) : readScRefillSufficient (Z := DetExt) σ.curSc σ.consumedTime σ = some true := by
  rw [h.sc, h.cons]
  unfold readScRefillSufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq (h.k7), if_neg (by simp [scT, scT] : scT.scRefills ≠ [])]
  simpa [Lookup.oreturn, scT, scT, scW, refillHd, the] using (refill_scW 1 0).2

theorem ts_dom {σ : State DetExt} (h : TmM c σ m) : isCurDomainExpired σ = false := by
  simp only [isCurDomainExpired, decide_eq_false_iff_not]; exact fun h' => h.dom h'.2

/-- **`checkBudget` on the witness state** has the one outcome `true`, the state unchanged (the budget is sufficient, the domain not expired). -/
theorem ts_cb {σ : State DetExt} (h : TmM c σ m) (x : Bool × State DetExt) : x ∈ ((checkBudget : SMonad DetExt Bool) σ).1 ↔ x = (true, σ) := by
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

theorem sT_TmS (D : Word64) (hD : D ≠ 0) (o : Notification) : TmS .nullCap (sT D o) := ⟨sT_k7 D o, by rw [tLc_null]; exact sT_k1 D o, rfl, rfl, rfl, rfl, hD, rfl, rfl⟩

theorem curT_sub {σ : State DetExt} (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) :
    gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime = 0 := by rw [hc, BitVec.sub_self]; rfl

theorem tsF_TmS {σ : State DetExt} (h : TmM c σ m) (hD : MIN_BUDGET < σ.domainTime)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) : TmM c (tsF σ) m where
  k7 := h.k7
  k1 := h.k1
  cur := h.cur
  sc := h.sc
  rq := h.rq
  act := h.act
  rp := h.rp
  cons := by show σ.consumedTime + (gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime) = 0; rw [h.cons, curT_sub hc]; rfl
  dom := by
    show (if numDomains > 1 then (if (gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime) + MIN_BUDGET ≥ σ.domainTime then 0
      else σ.domainTime - (gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime)) else σ.domainTime) ≠ 0
    rw [curT_sub hc]
    have hD' : ¬ σ.domainTime ≤ MIN_BUDGET := by rw [BitVec.le_def]; rw [BitVec.lt_def] at hD; omega
    by_cases hn : numDomains > 1 <;> simp [hn, hD'] <;> exact h.dom

theorem ts_cbr {σ : State DetExt} (h : TmM c σ m) (x : Bool × State DetExt) : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) σ).1 ↔ x = (true, σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb (tLc c m)) := by rw [h.cur]; exact h.k1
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

theorem uts_ex (σ : State DetExt) (hD : MIN_BUDGET < σ.domainTime)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) : ((), tsF σ) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
  have hg := doMachineOp_mem_rev (σ := σ) (gct_ex σ.machineState)
  unfold updateTimeStamp
  refine ⟨(σ.curTime, σ), rfl, _, hg, _, rfl, _, rfl, _, rfl, _, rfl, ?_⟩
  have hD' : ¬ σ.domainTime ≤ MIN_BUDGET := by rw [BitVec.le_def]; rw [BitVec.lt_def] at hD; omega
  by_cases hn : numDomains > 1 <;> simp [NonDet.when, NonDet.pure, NonDet.modify, hn, tsF, tsArgs, clkSet, curT_sub hc, hD']

theorem runWPS {α : Type} {m : SMonad DetExt α} {s s' : State DetExt} {a : α} (h : m s = ({(a, s')}, False)) :
    (withoutPreemption m : PMonad DetExt α).run s = ({(.ok a, s')}, False) := by
  unfold withoutPreemption NonDetE.liftE
  rw [ExceptT.run_lift]
  show (m >>= _) s = _
  rw [nd_bind_one h]; rfl

theorem capReg_ev {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb (tLc c m))) (hc : σ.curThread = 1) (r : Register) :
    (getCapReg r : SMonad DetExt CapRef) σ = ({(dataToCptr ((tLc c m).tcbArch.tcbContext.userRegs r), σ)}, False) := by
  unfold getCapReg
  rw [nd_bind_singleA (show (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False) from rfl)]
  rw [hc]
  unfold NonDet.liftM
  show (asUser (Z := DetExt) 1 (getRegister r) >>= fun x => (NonDet.pure (dataToCptr x) : SMonad DetExt CapRef)) σ = _
  rw [nd_bind_singleA (asUser_getRegister_eqAD hk r)]
  rfl

theorem lcs_fail {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLo)) (cp : CapRef) :
    (lookupCapAndSlot (Z := DetExt) 1 cp : LFMonad DetExt (Cap × CslotPtr)).run σ = ({(.error .invalidRoot, σ)}, False) := by
  unfold lookupCapAndSlot
  refine run_bind_errorD ?_ _
  unfold lookupSlotForThread resolveAddressBits
  rw [run_bind_okA (run_liftEA (getTcb_oneAD hk)), show tLo.tcbCtable = Cap.nullCap from rfl]
  simp only [resolveAddressBits']
  exact run_throwErrorD _ _

theorem front_fail {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLo)) (cp : CapRef) (info : MessageInfo) :
    (frontM 1 cp info : FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ =
      ({(.error (.capFault (ofBl cp) false .invalidRoot), σ)}, False) := by
  unfold frontM
  refine run_bind_errorD ?_ _
  unfold capFaultOnFailure
  rw [run_handleE_errA (m := lookupCapAndSlot (Z := DetExt) 1 cp) (lcs_fail hk cp)]
  exact run_throwErrorD _ _

theorem hi_fail {σ : State DetExt} (hk : σ.kheap 1 = some (.tcb tLo)) (hc : σ.curThread = 1) (cp : CapRef) :
    (handleInvocation false false false false cp : PMonad DetExt Unit).run σ = ({(.ok (), σ)}, False) := by
  rw [handleInvocation_eq]
  rw [run_bind_okA (run_liftEA (rfl : (NonDet.gets fun s : State DetExt => s.curThread) σ = ({(σ.curThread, σ)}, False)))]
  try dsimp only
  rw [hc]
  rw [run_bind_okA (runWPS (getMessageInfo_eqAD hk))]
  try dsimp only
  unfold syscall
  rw [run_bind_okA (runWPS (m := ExceptT.run (frontM 1 cp _)) (front_fail hk cp _))]
  try dsimp only
  exact runWPS rfl

theorem liftE_okS {α : Type} {n : SMonad DetExt α} {s s' : State DetExt} {a : α} (h : (a, s') ∈ (n s).1) :
    (Except.ok a, s') ∈ ((NonDetE.liftE n : PMonad DetExt α) s).1 := ⟨(a, s'), h, rfl⟩

theorem bindE_exm {α β : Type} {m : PMonad DetExt α} {f : α → PMonad DetExt β} {s s1 : State DetExt} {a : α} {x : Except Unit β × State DetExt}
    (hm : (Except.ok a, s1) ∈ (m s).1) (hx : x ∈ ((f a) s1).1) : x ∈ ((m >>= f : PMonad DetExt β) s).1 := ⟨(Except.ok a, s1), hm, hx⟩

/-- **The event stage's one outcome**: the time update, the successful budget check, the `NBSend` that finds no cap. -/
theorem ev_mem {σ : State DetExt} (h : TmM c σ m) (hD : MIN_BUDGET < σ.domainTime)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime)
    (hhi : (handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ) = ({(.ok (), tsF σ)}, False)) (x : Except Unit Unit × State DetExt) :
    x ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) σ).1 ↔ x = (.ok (), tsF σ) := by
  have h1 := tsF_TmS h hD hc
  have hk : (tsF σ).kheap 1 = some (.tcb (tLc c m)) := h1.k1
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
          obtain ⟨hcp, hs3⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm3')
          obtain rfl : s3 = tsF σ := (Prod.mk.inj e3).2.trans hs3
          obtain rfl : cp = capCp c := (Except.ok.inj (Prod.mk.inj e3).1).trans hcp
          have hx4 : x ∈ ((handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ)).1 := hx3
          rw [hhi] at hx4
          exact Set.mem_singleton_iff.mp hx4
        · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm3
          cases e3
      · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm2
        cases e3
    · obtain ⟨a3, s3', -, e3⟩ := liftE_mem hm
      cases e3
  · intro hx
    subst hx
    refine bindE_exm (liftE_okS (uts_ex σ hD hc)) (bindE_exm (liftE_okS ((ts_cbr h1 _).2 rfl)) ?_)
    unfold NonDetE.whenE
    rw [if_pos rfl]
    change _ ∈ ((handleSend false : PMonad DetExt Unit) (tsF σ)).1
    unfold handleSend
    refine bindE_exm (liftE_okS (by rw [capReg_ev hk hcur]; exact Set.mem_singleton _)) ?_
    show _ ∈ ((handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ)).1
    rw [hhi]
    exact Set.mem_singleton _

/-! ### The scheduling step and `activateThread`: one outcome each -/

theorem ts_awk {σ : State DetExt} (h : TmM c σ m) : ¬ the (readReleaseQNonEmptyAndReady (Z := DetExt) σ) = true := cond_nil h.rq

theorem chk_iff {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((checkDomainTime : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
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

theorem sw_iff {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb (tLc c m)) := by rw [h.cur]; exact h.k1
  have hk7 : σ.kheap σ.curSc = some (.schedContext scT 0) := by rw [h.sc]; exact h.k7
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
    have e3 : y3 = ((tLc c m).tcbSchedContext, σ) := Set.mem_singleton_iff.mp hy3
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
    refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, bind_mem' ⟨((tLc c m).tcbSchedContext, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, bind_mem' ⟨(7, σ), Set.mem_singleton _, bind_mem' ⟨(scT, σ), gSc_mem hk7, bind_mem' ⟨((), σ), ?_, ?_⟩⟩⟩⟩⟩⟩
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

theorem sc_iff {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((scAndTimer : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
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

theorem sched_iff {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((schedule : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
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

theorem act_iff {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((activateThread : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb (tLc c m)) := by rw [h.cur]; exact h.k1
  have hy : ¬ ((tLc c m).tcbYieldTo ≠ none) := by simp [tLc, tLo, tcbF, defaultTcb]
  unfold activateThread
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (σ.curThread, σ) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    rw [getTcbObjRef_eq hk] at hy2
    have e2 : y2 = ((tLc c m).tcbYieldTo, σ) := Set.mem_singleton_iff.mp hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    rcases when_memT hy3 with ⟨hc, -⟩ | ⟨-, e3⟩
    · exact absurd hc hy
    · rw [e3] at h3
      obtain ⟨y4, hy4, h4⟩ := bind_mem h3
      unfold getThreadState at hy4
      rw [threadGet_eq _ hk] at hy4
      have e4 : y4 = ((tLc c m).tcbState, σ) := Set.mem_singleton_iff.mp hy4
      rw [e4] at h4
      exact Set.mem_singleton_iff.mp h4
  · intro hx
    subst hx
    refine bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, bind_mem' ⟨((tLc c m).tcbYieldTo, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, bind_mem' ⟨((), σ), ?_, ?_⟩⟩⟩
    · unfold NonDet.when
      rw [if_neg hy]
      exact Set.mem_singleton _
    · refine bind_mem' ⟨((tLc c m).tcbState, σ), by unfold getThreadState; rw [threadGet_eq _ hk]; exact Set.mem_singleton _, ?_⟩
      exact Set.mem_singleton _

/-! ### The scheduler's single-state premises on the witness states -/

theorem ts_sched {σ : State DetExt} (h : TmM c σ m) : schedulable σ.curThread σ = true := by
  rw [h.cur]
  have h7 : σ.kheap 7#64 = some (.schedContext scT 0) := h.k7
  simp only [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, scsOf, scsOfKh, Fl4SpecA64.scOf, h.k1, h.rq]
  simp [runnable, scActive, activeSc, scT, scT, tLc, tLo, tcbF, h7]

theorem sT_tcb {D : Word64} {o : Notification} {p : ObjRef} {x : Tcb} (hk : (tsF (sT D o)).kheap p = some (.tcb x)) : p = 1 ∧ x = tLo := by
  have hk' : (sT D o).kheap p = some (.tcb x) := hk
  simp only [sT, tmF, u0, updK_kheap, Function.update_apply] at hk'
  split_ifs at hk' <;> simp_all

theorem awInv_of {σ : State DetExt} (h : TmM c σ m) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLc c m) : AwInv wAagS ExL.lo σ where
  rqOk t hm := by rw [h.rq] at hm; cases hm
  sorted := by rw [h.rq]; exact List.Pairwise.nil
  dom p x hk := by
    obtain ⟨rfl, rfl⟩ := ht p x hk
    rw [lo_obj (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  swDom p hp := by rw [h.act] at hp; cases hp
  cls t hm := by rw [h.rq] at hm; cases hm
  scRead t x sc hk hs _ := by
    obtain ⟨rfl, rfl⟩ := ht t x hk
    obtain rfl : sc = 7 := (Option.some.inj hs).symm
    exact canRead_lo (Or.inr rfl)

theorem silent_idle : Silent wAagS ExL.lo idleThreadPtr :=
  ⟨fun h => by have := gD_reads (d := wAagS.objAbs idleThreadPtr) h; simp [wAagS] at this,
    fun h => by have := gD_reads (d := wAagS.objAbs idleThreadPtr) h.2; simp [wAagS] at this⟩

theorem chq_T {D : Word64} {o : Notification} (h : TmS .nullCap (tsF (sT D o))) : ChQ wAagS ExL.lo (tsF (sT D o)) where
  dom := (awInv_of h (fun _ _ hk => by obtain ⟨a, b⟩ := sT_tcb hk; exact ⟨a, b.trans tLc_null.symm⟩)).dom
  qdom d p t hq := absurd hq (by simp [tsF, clkSet, sT, tmF, u0, updK])
  sw := ⟨rfl, fun a x hk => by obtain ⟨rfl, rfl⟩ := sT_tcb hk; exact rfl⟩
  fpu x hx := by cases hx
  idle := silent_idle

theorem hcls_S : ∀ d, wAagS.canReadDomain d ∨ DomSil wAagS ExL.lo d := fun d => by
  by_cases hd : d = hiD
  · subst hd
    have h1 : ¬ wAagS.canReadDomain hiD := by
      rintro ⟨l, hl, hs⟩
      obtain rfl : l = ExL.hi := by simpa [wAagS] using hl
      have := gD_reads hs
      simp at this
    have h2 : ¬ wAagS.canAffectDomain ExL.lo hiD := by
      rintro ⟨-, l', hl', hs⟩
      obtain rfl : l' = ExL.hi := by simpa [wAagS] using hl'
      have := gD_reads hs
      simp at this
    exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨ExL.lo, by simp [wAagS, hd], SubjectReads.lrefl⟩

theorem evS_iff {σ : State DetExt} (h : TmM c σ m) (hD : MIN_BUDGET < σ.domainTime)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime)
    (hhi : (handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ) = ({(.ok (), tsF σ)}, False)) (x : Except Unit Unit × State DetExt) :
    x ∈ (evStage (.syscallEvent .sysNBSend) σ).1 ↔ x = (.ok (), tsF σ) := by
  unfold evStage NonDetE.handleE
  constructor
  · intro hx
    obtain ⟨⟨r, S⟩, hr, hx1⟩ := hx
    obtain ⟨hre, hs⟩ := Prod.mk.inj ((ev_mem h hD hc hhi _).1 hr)
    dsimp only at hre hs hx1
    rw [hre, hs] at hx1
    exact pure_mem hx1
  · intro hx
    subst hx
    exact ⟨(.ok (), tsF σ), (ev_mem h hD hc hhi _).2 rfl, Set.mem_singleton _⟩

theorem ts_ho {σ : State DetExt} (h : TmM c σ m) (x : Ticks × State DetExt) : x ∈ ((handleOverrun 7 0 : SMonad DetExt Ticks) σ).1 ↔ x = (0, σ) := by
  unfold handleOverrun
  refine whileLoop_stop ?_
  rw [headRefillOverrun_eq 0 (h.k7)]
  simp [refillHd, scT, the]
  exact fun h => absurd h wt_pos

theorem ts_hi {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((headInsufficientLoop 7 : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  unfold headInsufficientLoop
  refine whileLoop_stop ?_
  rw [refillHeadInsufficient_eq (h.k7)]
  simp [refillHd, scT, the, BitVec.lt_def]

theorem ts_rr {σ : State DetExt} (h : TmM c σ m) (x : Bool × State DetExt) : x ∈ ((isRoundRobin 7 : SMonad DetExt Bool) σ).1 → x = (false, σ) := by
  intro hx
  unfold isRoundRobin at hx
  obtain ⟨y, hy, h2⟩ := bind_mem hx
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hy
  have hsc : y.1 = scT := (KernelObject.schedContext.inj (Option.some.inj (hk.symm.trans (h.k7)))).1
  have e : x = (decide (y.1.scPeriod = 0), y.2) := pure_mem h2
  rw [e, hs, hsc]
  simp [scT]

theorem ts_rb {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((refillBudgetCheckAt 7 0 : SMonad DetExt Unit) σ).1 → x = ((), σ) := by
  intro hx
  unfold refillBudgetCheckAt at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := ts_rr h y1 hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := by obtain ⟨hp, e⟩ : _ ∧ y2 = ((), σ) := hy2; exact e
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (ts_ho h y3).1 hy3
  rw [e3] at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hh, hs4⟩ := getsThe_mem' hy4
  dsimp only at h4 hs4
  rw [hs4] at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  rcases when_memT hy5 with ⟨hc, -⟩ | ⟨-, e5⟩
  · exact absurd hc.1 (by simp)
  · rw [e5] at h5
    exact (ts_hi h x).1 h5

theorem ts_idle : (7 : ObjRef) ≠ idleScPtr := by decide


theorem ts_upd7 {σ : State DetExt} (h : TmM c σ m) : updK σ 7 (.schedContext scT 0) = σ := updK_same (h.k7)

/-- The refill step of `chargeBudget` on the witness state changes nothing. -/
theorem ts_cbody {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((chargeBody 7 0 : SMonad DetExt Unit) σ).1 → x = ((), σ) := by
  intro hx
  unfold chargeBody at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := ts_rr h y1 hy1
  rw [e1] at h1
  dsimp only at h1
  rw [if_neg (by simp)] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := ts_rb h y2 hy2
  rw [e2] at h2
  rw [updateSchedContext_eq _ (h.k7), scT_consumed] at h2
  rw [Set.mem_singleton_iff.mp h2, ts_upd7 h]

/-- **The prefix `chargeMid` of `chargeBudget` on the witness state** (nothing consumed, the budget sufficient) changes nothing. -/
theorem ts_cm {σ : State DetExt} (h : TmM c σ m) (x : Unit × State DetExt) : x ∈ ((chargeMid 0 : SMonad DetExt Unit) σ).1 → x = ((), σ) := by
  intro hx
  unfold chargeMid at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have ex : x = ((), { y2.2 with consumedTime := 0 }) := h2
  have e7 : σ.curSc = 7 := h.sc
  have ec : ({ σ with consumedTime := 0 } : State DetExt) = σ := congrArg (fun c => ({ σ with consumedTime := c } : State DetExt)) h.cons.symm
  rcases when_memT hy2 with ⟨-, hm⟩ | ⟨hn, -⟩
  · have := ts_cbody h y2 (by rw [← e7]; exact chargeBody_of hm)
    rw [ex, this, ec]
  · exact absurd (e7.symm.trans (not_not.mp hn)) ts_idle


theorem ts_noto {σ : State DetExt} (h : TmM c σ m) : NoTimeoutPre true σ := by
  intro _ sc n _ _ x hx _ cc hc
  have hk : σ.kheap σ.curThread = some (.tcb (tLc c m)) := by rw [h.cur]; exact h.k1
  rw [hk] at hx
  have hxe := (KernelObject.tcb.inj (Option.some.inj hx)).symm
  have hcap : capsOfState σ (getTcbTimeoutHandlerPtr σ.curThread) = some (tLc c m).tcbTimeoutHandler := by
    show (match σ.kheap σ.curThread with | some ko => capOf ko (tcbCnodeIndex 4) | none => none) = _
    rw [hk]
    exact tcbCnodeMap_field _ (by decide)
  rw [← Option.some.inj (hcap.symm.trans hc)]
  simp [tLc, tLo, tcbF, defaultTcb, isEpCap]

theorem ts_post {σ : State DetExt} (h : TmM c σ m) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLc c m) : PostponePre wAagS ExL.lo σ := by
  refine ⟨fun sc n tp hk hs => ?_, by show List.Pairwise _ σ.releaseQueue; rw [h.rq]; exact List.Pairwise.nil, fun y sc hy => ?_⟩
  · rw [h.sc, h.k7] at hk
    rw [← (KernelObject.schedContext.inj (Option.some.inj hk)).1] at hs
    obtain rfl : tp = 1 := (Option.some.inj hs).symm
    exact canRead_lo (Or.inl rfl)
  · have h' : (getTcb y σ).bind (fun a => some a.tcbSchedContext) = some (some sc) := hy
    cases hg : getTcb y σ with
    | none => simp [hg] at h'
    | some x =>
      simp [hg] at h'
      obtain ⟨rfl, rfl⟩ := ht y x (getTcb_kheapZ hg)
      obtain rfl : sc = 7 := (Option.some.inj h').symm
      exact ⟨fun _ => canRead_lo (Or.inr rfl), fun ha => ⟨ha.1, by have h2 := ha.2; rw [lo_obj (Or.inl rfl)] at h2; rw [lo_obj (Or.inr rfl)]; exact h2⟩⟩

theorem cbr_T {σ : State DetExt} (h : TmM c σ m) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLc c m) : CbrPre wAagS ExL.lo σ where
  cur :=
    { hp := by rw [h.sc]; exact canRead_lo (Or.inr rfl)
      hct := by rw [h.cur]; exact canRead_lo (Or.inl rfl)
      hSc := ⟨scT, 0, by rw [h.sc]; exact h.k7⟩
      hxt := ⟨tLc c m, by rw [h.cur]; exact h.k1⟩
      hctsc := fun xt hxt sc hsc => by
        rw [h.cur, h.k1] at hxt
        obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt)).symm
        obtain rfl : sc = 7 := (Option.some.inj hsc).symm
        exact canRead_lo (Or.inr rfl)
      hsw := swOk_of_rct h.act
      hscr := fun p _ _ hp => by rw [h.act] at hp; cases hp }
  pre u hu := by rw [h.cons] at hu; rw [ts_cm h u hu]; exact ⟨ts_noto h, ts_post h ht⟩
  post r hr := by
    rw [(ts_cb h r).1 hr]
    refine ⟨by rw [h.cur]; exact canRead_lo (Or.inl rfl), fun xt hxt sc hsc => ?_⟩
    have hxt' : σ.kheap 1 = some (.tcb xt) := by rw [← h.cur]; exact hxt
    obtain ⟨-, rfl⟩ := ht 1 xt hxt'
    obtain rfl : sc = 7 := (Option.some.inj hsc).symm
    exact canRead_lo (Or.inr rfl)

/-! ### `PasRefined` of the witness state (three objects: the thread `1`, the hidden notification `3`, the context `7`) -/

theorem sT_obj {D : Word64} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (sT D o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb tLo) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 7 ∧ ko = .schedContext scT 0) := by
  simp only [sT, tmF, u0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

theorem sT_caps {D : Word64} {o : Notification} {sl : CslotPtr} {c : Cap} (h : capsOfState (sT D o) sl = some c) : c = .nullCap := by
  unfold capsOfState at h
  rcases hk : (sT D o).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases sT_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [tLo, tcbF, defaultTcb, ExtTcb.default]
    all_goals simp [capOf] at h

theorem sT_objs {D : Word64} {o : Notification} (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (sT D o) x a y) :
    (x = 1 ∨ x = 7) ∧ (y = 1 ∨ y = 7) := by
  have tc : ∀ t (z : Tcb), tcbOf (sT D o) t = some z → t = 1 ∧ z = tLo := fun t z hz => sT_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (sT D o).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases sT_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (sT D o).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (sT D o).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', st, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · rw [sT_caps h1] at h2; simp [objRefsAc, objRefs] at h2
  · rw [sT_caps h1] at h2; simp [untypedRange] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (sT D o) x with _ | z
    · simp [hq] at h1
    · obtain ⟨-, rfl⟩ := tc _ _ hq
      obtain rfl : tLo.tcbState = st := by simpa [hq] using h1
      simp [tcbStToAuth, tLo, tcbF, defaultTcb] at h2
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tLo, tcbF, defaultTcb, defaultArchTcb] at hv
  · exact absurd rfl ((na hk).1 _)
  · obtain ⟨-, rfl⟩ := tc _ _ hz; simp [tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases sT_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ <;> cases e
    simp [scT, scT] at hs; exact ⟨Or.inr rfl, Or.inl hs.symm⟩
  · obtain ⟨rfl, rfl⟩ := tc _ _ hz
    exact ⟨by simp [tLo, tcbF, defaultTcb] at hs; exact Or.inr hs.symm, Or.inl rfl⟩
  · rcases sT_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · have := sT_caps hc; cases this
  · rcases sT_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT, scT] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases sT_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases sT_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    simp [scT, scT] at hs

theorem sT_refined (D : Word64) (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (sT D o) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    obtain ⟨rfl, rfl⟩ := sT_tcb (D := D) (o := o) hk
    rw [lo_obj (Or.inl rfl)]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := sT_objs ho h
    rw [lo_obj hx, lo_obj hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, -⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · have := sT_caps h1; cases this
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rw [sT_caps h1] at h2; simp [capIrqsControlled] at h2
  replyCapLabel sl r rr h := by have := sT_caps h; cases this
  recvReplyLabel t x ep r pl hk hs := by
    obtain ⟨-, rfl⟩ := sT_tcb (D := D) (o := o) hk
    cases hs
  replyGrantLabel sl r rr h _ := by have := sT_caps h; cases this

/-! ### The call through `syscallEvent_rr` (`K := ⊥`: no cap is ever decoded on this run) -/

theorem rdCtx_bot (l : ExL) : RdCtx wAagS l (fun _ => False) where
  wf := wAagS_wfNI
  good := by intros; simp_all
  fin := by intros; simp_all
  setCap := by intros; simp_all
  pp := by intros; simp_all
  silc := by intros; simp_all
  curSc := by intros; simp_all
  fc := by intros; simp_all

theorem hw_bot (l : ExL) : HwAll wAagS l (fun _ _ => False) := fun _ _ _ _ _ s t _ _ hs => hs.elim

theorem ffCtx_bot : FfCtx wAagS (fun _ => False) where
  ep := by intros; simp_all
  ntfn := by intros; simp_all
  reply := by intros; simp_all

theorem qcap_T {σ : State DetExt} (hc : ∀ sl c, capsOfState σ sl = some c → c = .nullCap) : AcInvQcapA σ where
  epCap sl p b r _ h1 := absurd (hc _ _ h1) (by simp)
  ntfnCap sl p b r _ h1 := absurd (hc _ _ h1) (by simp)
  replyCap sl r rr _ h1 := absurd (hc _ _ h1) (by simp)

theorem top_T {σ : State DetExt} (h : TmS .nullCap σ) (hc : ∀ sl c, capsOfState σ sl = some c → c = .nullCap) (hr : PasRefined wAagS σ) : TopInv wAagS σ where
  refined := hr
  inv := qcap_T hc
  own := by rw [h.cur]; exact lo_obj (Or.inl rfl)
  curTcb := ⟨tLo, by rw [h.cur]; exact h.k1o⟩
  swOk := swOk_of_rct h.act

theorem hi_T {σ : State DetExt} (h : TmS .nullCap σ) (ht : ∀ p x, σ.kheap p = some (.tcb x) → p = 1 ∧ x = tLo) (hc : ∀ sl c, capsOfState σ sl = some c → c = .nullCap)
    (hr : PasRefined wAagS σ) (cptr : CapRef) : HiTop wAagS (fun _ => False) (fun _ _ => False) false false false false cptr σ := by
  have hk : σ.kheap σ.curThread = some (.tcb tLo) := by rw [h.cur]; exact h.k1o
  refine ⟨dataToMessageInfo (tLo.tcbArch.tcbContext.userRegs msg_info_register), ?_⟩
  exact
    { cur := rfl
      di :=
        { refined := hr, qcap := qcap_T hc, own := by rw [h.cur]; exact lo_obj (Or.inl rfl), thread := ⟨tLo, hk⟩
          send := fun ep R cg cgr hcp _ => by obtain ⟨sl, b, hcap, -, -⟩ := hcp.cap; exact absurd (hc _ _ hcap) (by simp)
          ntfn := fun sl n b R hh _ => absurd (hc _ _ hh.cap) (by simp)
          reply := fun sl r R hh => absurd (hc _ _ hh.cap) (by simp)
          noSwitch := fun p hp => by rw [h.act] at hp; cases hp }
      tk := fun p x sc hp hs => by
        obtain ⟨-, rfl⟩ := ht p x hp
        obtain rfl : sc = 7 := (Option.some.inj hs).symm
        exact ⟨fun _ => canRead_lo (Or.inr rfl), scT, 0, h.k7, rfl⟩
      tcb := ⟨tLo, hk, rfl, fun b hb => by simp [ipcBufOfA, tLo, tcbF, defaultTcb] at hb⟩
      bound := fun sl sc scp sc' n t hh _ _ => absurd (hc _ _ hh.cap) (by simp)
      flt := fun f _ => Or.inl ⟨tLo, hk, rfl⟩
      err := fun e => ⟨tLo, hk, fun p hp => by simp [ipcBufOfA, tLo, tcbF, defaultTcb] at hp⟩
      fin := fun a oper hf _ => by
        rw [h.cur] at hf
        have hf2 : (Except.ok a, σ) ∈ ((frontM 1 cptr (dataToMessageInfo (tLo.tcbArch.tcbContext.userRegs msg_info_register)) :
          FMonad DetExt (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)).run σ).1 := hf
        rw [front_fail h.k1o] at hf2
        exact absurd (Prod.mk.inj (Set.mem_singleton_iff.mp hf2)).1 (by simp) }

theorem dr_T {σ τ : State DetExt} (h : TmS .nullCap σ) (hc : ∀ sl c, capsOfState σ sl = some c → c = .nullCap) (cptr : CapRef) : DecRel wAagS σ.curThread cptr σ τ where
  fin sl th hcp := absurd (hc _ _ hcp) (by simp)
  arch slot cap hl := by
    rw [h.cur] at hl
    have hl2 : (Except.ok (cap, slot), σ) ∈ ((lookupCapAndSlot (Z := DetExt) 1 cptr : LFMonad DetExt (Cap × CslotPtr)).run σ).1 := hl
    rw [lcs_fail h.k1o] at hl2
    exact absurd (Prod.mk.inj (Set.mem_singleton_iff.mp hl2)).1 (by simp)

/-! ### The witness -/

/-- **The `callKernel` stage after the event**, for any thread capability `c`: the event leaves `tsF σ`, the scheduler and activation keep it, and the two outputs are `ReadsEquiv`/`AffectsEquiv`. -/
theorem callKernel_gen {σ τ : State DetExt} (h : TmM c σ m) (h' : TmM c τ m) (hDs : MIN_BUDGET < σ.domainTime) (hDs' : MIN_BUDGET < τ.domainTime)
    (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime)
    (hc' : τ.curTime = gctCur τ.machineState.timeState τ.machineState.lastMachineTime)
    (ht : ∀ p x, (tsF σ).kheap p = some (.tcb x) → p = 1 ∧ x = tLc c m) (ht' : ∀ p x, (tsF τ).kheap p = some (.tcb x) → p = 1 ∧ x = tLc c m)
    (hhi : (handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ) = ({(.ok (), tsF σ)}, False))
    (hhi' : (handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF τ) = ({(.ok (), tsF τ)}, False))
    (hq1 : ChQ wAagS ExL.lo (tsF σ)) (hq2 : ChQ wAagS ExL.lo (tsF τ)) (hcd : (tsF σ).curDomain = loD) (hcd' : (tsF τ).curDomain = loD)
    (hid : (tsF σ).idleThread = (tsF τ).idleThread)
    (hE : ERun wAagS ExL.lo (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) σ τ) :
    ((), tsF σ) ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) σ).1 ∧
    ((), tsF τ) ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) τ).1 ∧
    ReadsEquiv wAagS (tsF σ) (tsF τ) ∧ AffectsEquiv wAagS ExL.lo (tsF σ) (tsF τ) := by
  have g := tsF_TmS h hDs hc
  have g' := tsF_TmS h' hDs' hc'
  have hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) σ).1 →
      (Except.error (), t1) ∈ ((handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) τ).1 → PpPre wAagS ExL.lo s1 t1 :=
    fun s1 t1 hs _ => absurd (Prod.mk.inj ((ev_mem h hDs hc hhi _).1 hs)).1 (by intro e; cases e)
  have hAw : ∀ x ∈ (evStage (.syscallEvent .sysNBSend) σ).1, AwInv wAagS ExL.lo x.2 := fun x hx => by
    rw [(evS_iff h hDs hc hhi x).1 hx]; exact awInv_of g ht
  have hAw' : ∀ y ∈ (evStage (.syscallEvent .sysNBSend) τ).1, AwInv wAagS ExL.lo y.2 := fun y hy => by
    rw [(evS_iff h' hDs' hc' hhi' y).1 hy]; exact awInv_of g' ht'
  have hq : ∀ {x y : Except Unit Unit × State DetExt} {u v : Unit × State DetExt}, x ∈ (evStage (.syscallEvent .sysNBSend) σ).1 →
      y ∈ (evStage (.syscallEvent .sysNBSend) τ).1 → u ∈ ((awaken : SMonad DetExt Unit) x.2).1 → v ∈ ((awaken : SMonad DetExt Unit) y.2).1 →
      u.2 = tsF σ ∧ v.2 = tsF τ := fun hx hy hu hv => by
    rw [(evS_iff h hDs hc hhi _).1 hx] at hu
    rw [(evS_iff h' hDs' hc' hhi' _).1 hy] at hv
    exact ⟨by rw [(whileLoop_stop (ts_awk g)).1 hu], by rw [(whileLoop_stop (ts_awk g')).1 hv]⟩
  have hArm : ∀ x ∈ (evStage (.syscallEvent .sysNBSend) σ).1, ∀ y ∈ (evStage (.syscallEvent .sysNBSend) τ).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1, ArmPreF wAagS ExL.lo u'.2 v'.2 := by
    intro x hx y hy u hu v hv u' hu' v' hv'
    obtain ⟨e1, e2⟩ := hq hx hy hu hv
    rw [e1] at hu'
    rw [e2] at hv'
    rw [(chk_iff g _).1 hu', (chk_iff g' _).1 hv']
    have bb : schedulable (tsF σ).curThread (tsF σ) = schedulable (tsF σ).curThread (tsF τ) := by
      rw [ts_sched g, g.cur, ← g'.cur, ts_sched g']
    have cd : ∀ {σ₁ : State DetExt}, TmM c σ₁ m → σ₁.curDomain = loD → CtDom σ₁ σ₁.curThread := fun hs hd => ⟨(tLc c m), by rw [hs.cur]; exact hs.k1, Or.inr (by rw [hd]; rfl)⟩
    exact ⟨by rw [g.cur, g'.cur]; exact Or.inl ⟨rfl, Or.inl (canRead_lo (Or.inl rfl))⟩, hq1, hq2, hid,
      ⟨(tLc c m), (tLc c m), by rw [g.cur]; exact g.k1, by rw [g.cur]; exact g'.k1, Or.inl ⟨by rw [g.cur]; exact canRead_lo (Or.inl rfl), bb, rfl⟩⟩, bb, cd g hcd, cd g' hcd',
      (fun p hp => by rw [g.act] at hp; cases hp), (fun p hp => by rw [g'.act] at hp; cases hp),
      (fun hh => absurd (g.act.trans g'.act.symm) (Or.elim hh id (fun ⟨p, hp⟩ => by rw [g.act] at hp; cases hp))), (fun hh => absurd (g.act.trans g'.act.symm) hh)⟩
  have hSc : ∀ x ∈ (evStage (.syscallEvent .sysNBSend) σ).1, ∀ y ∈ (evStage (.syscallEvent .sysNBSend) τ).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre wAagS ExL.lo z.2 z'.2 := by
    intro x hx y hy u hu v hv u' hu' v' hv' z hz z' hz'
    obtain ⟨e1, e2⟩ := hq hx hy hu hv
    rw [e1] at hu'
    rw [e2] at hv'
    rw [(chk_iff g _).1 hu'] at hz
    rw [(chk_iff g' _).1 hv'] at hz'
    have ha : (tsF σ).schedulerAction = .resumeCurThread := g.act
    have ha' : (tsF τ).schedulerAction = .resumeCurThread := g'.act
    simp only [ha] at hz
    simp only [ha'] at hz'
    rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hz']
    refine ⟨(tLc c m), (tLc c m), 7, 7, by rw [g.cur]; exact g.k1, by rw [g'.cur]; exact g'.k1, rfl, rfl, Or.inl ⟨by rw [g.cur, g'.cur], by rw [g.cur]; exact canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩,
      Or.inl ⟨by rw [g.sc]; exact canRead_lo (Or.inr rfl), by rw [g.sc, g'.sc]⟩, ?_⟩
    · have n1 : ¬ ((tsF σ).reprogramTimer = true ∨ (7 : ObjRef) ≠ (tsF σ).curSc) := fun hh => hh.elim (fun e => by rw [g.rp] at e; cases e) (fun e => e g.sc.symm)
      have n2 : ¬ ((tsF τ).reprogramTimer = true ∨ (7 : ObjRef) ≠ (tsF τ).curSc) := fun hh => hh.elim (fun e => by rw [g'.rp] at e; cases e) (fun e => e g'.sc.symm)
      exact ⟨fun hh => absurd hh n1, fun hh => absurd hh n2⟩
  have hAct : ∀ x ∈ (evStage (.syscallEvent .sysNBSend) σ).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne wAagS z.2 := fun x hx z hz => by
    rw [(evS_iff h hDs hc hhi _).1 hx] at hz
    rw [(sched_iff g _).1 hz]
    exact ⟨(tLc c m), by rw [g.cur]; exact g.k1, rfl, fun _ sc hs => by obtain rfl : sc = 7 := (Option.some.inj hs).symm; exact canRead_lo (Or.inr rfl)⟩
  have hAct' : ∀ y ∈ (evStage (.syscallEvent .sysNBSend) τ).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) y.2).1, ActOne wAagS z.2 := fun y hy z hz => by
    rw [(evS_iff h' hDs' hc' hhi' _).1 hy] at hz
    rw [(sched_iff g' _).1 hz]
    exact ⟨(tLc c m), by rw [g'.cur]; exact g'.k1, rfl, fun _ sc hs => by obtain rfl : sc = 7 := (Option.some.inj hs).symm; exact canRead_lo (Or.inr rfl)⟩
  have hChk : ∀ x ∈ (evStage (.syscallEvent .sysNBSend) σ).1, ∀ y ∈ (evStage (.syscallEvent .sysNBSend) τ).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1, ChkPre wAagS ExL.lo u.2 v.2 := by
    intro x hx y hy u hu v hv
    obtain ⟨e1, e2⟩ := hq hx hy hu hv
    rw [e1, e2]
    exact ⟨(awInv_of g ht).dom, (awInv_of g' ht').dom, (fun p hp => by rw [g.act] at hp; cases hp), (fun p x sc hp => by rw [g.act] at hp; cases hp)⟩
  have K := callKernel_rr wAagS ExL.lo (.syscallEvent .sysNBSend) hE hP hAw hAw' wAagS_wfNI.distinct hcls_S hChk hArm hSc hAct hAct'
  have mem : ∀ (σ : State DetExt) (hs : TmM c σ m) (hDσ : MIN_BUDGET < σ.domainTime) (hcσ : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime)
      (hh : (handleInvocation false false false false (capCp c) : PMonad DetExt Unit).run (tsF σ) = ({(.ok (), tsF σ)}, False)),
      ((), tsF σ) ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) σ).1 := fun σ hs hDσ hcσ hh => by
    have hs1 := tsF_TmS hs hDσ hcσ
    rw [callKernel_eq]
    exact ⟨(.ok (), tsF σ), (evS_iff hs hDσ hcσ hh _).2 rfl, ((), tsF σ), (sched_iff hs1 _).2 rfl, (act_iff hs1 _).2 rfl⟩
  have hK := K _ (mem _ h hDs hc hhi) _ (mem _ h' hDs' hc' hhi')
  obtain ⟨hI', hA'⟩ := KernOut.reads hK ⟨g.cur.trans g'.cur.symm, g.act.trans g'.act.symm⟩
  exact ⟨mem _ h hDs hc hhi, mem _ h' hDs' hc' hhi', hI', hA'⟩



theorem callKernel_nbsend_witness_D (D : Word64) (hD : MIN_BUDGET < D) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ ReadsEquiv wAagS (sT D o) (sT D o') ∧ AffectsEquiv wAagS ExL.lo (sT D o) (sT D o') ∧ sT D o ≠ sT D o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (sT D o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (sT D o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  obtain ⟨hI, hA, hn⟩ := sT_pair D o o' hne
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hD; simp [BitVec.lt_def] at hD
  have h := sT_TmS D hD0 o
  have h' := sT_TmS D hD0 o'
  have hc : (sT D o).curTime = gctCur (sT D o).machineState.timeState (sT D o).machineState.lastMachineTime := rfl
  have hc' : (sT D o').curTime = gctCur (sT D o').machineState.timeState (sT D o').machineState.lastMachineTime := rfl
  have hDs : MIN_BUDGET < (sT D o).domainTime := hD
  have hDs' : MIN_BUDGET < (sT D o').domainTime := hD
  have g := tsF_TmS h hDs hc
  have g' := tsF_TmS h' hDs' hc'
  have ht : ∀ {o₁ : Notification} p x, (tsF (sT D o₁)).kheap p = some (.tcb x) → p = 1 ∧ x = tLo := fun _ _ hk => sT_tcb hk
  have htc : ∀ {o₁ : Notification} p x, (tsF (sT D o₁)).kheap p = some (.tcb x) → p = 1 ∧ x = tLc .nullCap := fun _ _ hk => by
    obtain ⟨a, b⟩ := sT_tcb hk; exact ⟨a, b.trans tLc_null.symm⟩
  have hcs : ∀ sl c, capsOfState (tsF (sT D o)) sl = some c → c = .nullCap := fun sl c hh => sT_caps (D := D) (o := o) hh
  have hcs' : ∀ sl c, capsOfState (tsF (sT D o')) sl = some c → c = .nullCap := fun sl c hh => sT_caps (D := D) (o := o') hh
  have rf : ∀ o₁ : Notification, o₁.ntfnSc = none → PasRefined wAagS (tsF (sT D o₁)) := fun o₁ ho₁ =>
    (sT_refined D o₁ ho₁).of_sameHeap rfl rfl rfl (fun s s' hc => by have e : (tsF (sT D o₁)).cdt s' = none := rfl; rw [e] at hc; cases hc)
  have hrs := rf o ho
  have hrs' := rf o' ho'
  have hE : ERun wAagS ExL.lo (handleEvent (.syscallEvent .sysNBSend) : PMonad DetExt Unit) (sT D o) (sT D o') :=
    syscallEvent_rr wAagS ExL.lo (rdCtx_bot _) ffCtx_bot (hw_bot _) hI hA .sysNBSend (cbr_T g htc)
      (fun u hu => by rw [g.cons] at hu; rw [ts_cm g' u hu]; exact ts_post g' htc)
      (fun r hr r' hr' _ => by
        rw [(ts_cbr g r).1 hr, (ts_cbr g' r').1 hr']
        exact ⟨top_T g hcs hrs, fun cptr _ => ⟨hi_T g ht hcs hrs cptr, hi_T g' ht hcs' hrs' cptr, dr_T g hcs cptr⟩⟩)
  obtain ⟨m1, m2, hI', hA'⟩ := callKernel_gen h h' hDs hDs' hc hc' (fun p x hk => htc p x hk) (fun p x hk => htc p x hk)
    (hi_fail g.k1o g.cur _) (hi_fail g'.k1o g'.cur _) (chq_T g) (chq_T g') rfl rfl rfl hE
  refine ⟨wAagS_wfNI, hI, hA, hn, _, m1, _, m2, hI', hA', fun he => hne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 3) he
  simp [tsF, clkSet, sT, tmF, u0, updK_kheap] at this
  exact this

/-! ### The concrete domain time `maxTime`, `FhOk`, and the final statement -/

theorem minBudgetS_lt : MIN_BUDGET < maxTime := by
  have hb := MIN_BUDGET_bound
  have hN : 2 * (unat kernelWCETUs * unat ticksPerTimerUnit) < unat maxTime := by rw [← Nat.mul_assoc]; exact hb
  have h1 : (kernelWCETUs * ticksPerTimerUnit).toNat = unat kernelWCETUs * unat ticksPerTimerUnit % 2 ^ 64 := BitVec.toNat_mul _ _
  have hm : unat maxTime = 2 ^ 64 - 1 := by simp [maxTime]
  obtain ⟨N, hN'⟩ : ∃ N, N = unat kernelWCETUs * unat ticksPerTimerUnit := ⟨_, rfl⟩
  rw [← hN'] at hN h1
  have h2 := Nat.div_le_self (kernelWCETUs * ticksPerTimerUnit).toNat timerUnit.toNat
  unfold MIN_BUDGET kernelWCETTicks usToTicks
  rw [BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_udiv]
  have h3 : (2 : Ticks).toNat = 2 := rfl
  rw [h3]
  have s1 : (kernelWCETUs * ticksPerTimerUnit).toNat / timerUnit.toNat ≤ N := le_trans h2 (by rw [h1]; exact Nat.mod_le _ _)
  have s2 : 2 * ((kernelWCETUs * ticksPerTimerUnit).toNat / timerUnit.toNat) < unat maxTime := by omega
  have s3 : 2 * ((kernelWCETUs * ticksPerTimerUnit).toNat / timerUnit.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt s3]
  exact s2

/-- **`FhOk` is satisfiable**: the subject's thread has the null fault handler (`FhNull`), for every fault. -/
theorem wit_fhOk (D : Word64) (o : Notification) (f : Fault) : FhOk wAagS (sT D o).curThread f (sT D o) :=
  Or.inl ⟨tLo, sT_k1 D o, rfl⟩

/-- **The witness at the concrete domain time `maxTime`** (no free parameter): both states are `PasRefined`, the thread's fault handler is `FhOk`, and the two `callKernel` runs
have outcomes that are `ReadsEquiv` / `AffectsEquiv` and differ. -/
theorem callKernel_nbsend_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PasRefined wAagS (sT maxTime o) ∧ PasRefined wAagS (sT maxTime o') ∧ (∀ f, FhOk wAagS (sT maxTime o).curThread f (sT maxTime o)) ∧
    PolicyWfNI wAagS ∧ ReadsEquiv wAagS (sT maxTime o) (sT maxTime o') ∧ AffectsEquiv wAagS ExL.lo (sT maxTime o) (sT maxTime o') ∧ sT maxTime o ≠ sT maxTime o' ∧
    ∃ a ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (sT maxTime o)).1,
    ∃ b ∈ ((callKernel (.syscallEvent .sysNBSend) : SMonad DetExt Unit) (sT maxTime o')).1,
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 :=
  ⟨sT_refined _ o ho, sT_refined _ o' ho', wit_fhOk _ o, callKernel_nbsend_witness_D maxTime minBudgetS_lt o o' ho ho' hne⟩


end Eval

end

end Fl4ProofsA64.P4
