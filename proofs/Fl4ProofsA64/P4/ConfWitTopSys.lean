/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3b2: the top-level witness of `callKernel (.syscallEvent .sysNBSend)`** (`ConfTopKernel`), policy `wAag gD ExL.lo`.
State `sT o` (`o` the hidden notification `0`): `ConfWitTime`'s `wtS o` (the running thread `1` with a null CSpace bound to the context `scT`@7) with the clock set so that `updateTimeStamp`
adds no consumed time (`tmF`: `curTime := gctCur …`). The `NBSend` finds no cap (`lookupCapAndSlot` fails, `when false handleFault` does nothing).
-/
import Fl4ProofsA64.P4.ConfTopKernel
import Fl4ProofsA64.P4.ConfWitTime

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

abbrev aagT : PASA ExL := wAag gD ExL.lo

/-- The running thread of `wtS`, bound to the scheduling context `7`. -/
def tW1 : Tcb := { tcbF .running none with tcbSchedContext := some 7 }

/-- The clock is the one `updateTimeStamp` will read: no time passes. -/
def tmF (σ : State DetExt) : State DetExt := { σ with curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime, reprogramTimer := false }

def sT (o : Notification) : State DetExt := tmF (wtS o)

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

theorem sT_k0 (o : Notification) : (sT o).kheap 0 = some (.notification o) := wt_k0 o

theorem sT_pair : ReadsEquiv aagT (sT nIdle) (sT nAct) ∧ AffectsEquiv aagT ExL.lo (sT nIdle) (sT nAct) ∧ sT nIdle ≠ sT nAct := by
  obtain ⟨hI, hA⟩ := wt_equiv
  refine ⟨hI.tmF, hA.tmF, fun h => wt_ne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [sT_k0] at this
  simp [nIdle, nAct] at this

/-! ### The budget stage on a state with the witness's time facts -/

structure TmS (σ : State DetExt) : Prop where
  k7 : σ.kheap 7 = some (.schedContext scT 0)
  k1 : σ.kheap 1 = some (.tcb tW1)
  cur : σ.curThread = 1
  sc : σ.curSc = 7
  rq : σ.releaseQueue = []
  cons : σ.consumedTime = 0
  dom : σ.domainTime = 1

section Eval

theorem ts_suff_eq {σ : State DetExt} (h : TmS σ) : readScRefillSufficient (Z := DetExt) σ.curSc σ.consumedTime σ = some true := by
  rw [h.sc, h.cons]
  unfold readScRefillSufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq (h.k7), if_neg scT_refills]
  simpa [Lookup.oreturn, scT, scW, refillHd, the] using (refill_scW 1 0).2

theorem ts_dom {σ : State DetExt} (h : TmS σ) : isCurDomainExpired σ = false := by
  simp [isCurDomainExpired, h.dom, numDomains, kernelConfig]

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

theorem sT_TmS (o : Notification) : TmS (sT o) := ⟨wt_k7 o, wt_k1 o, rfl, rfl, rfl, rfl, rfl⟩

theorem tsF_TmS {σ : State DetExt} (h : TmS σ) (hnd : numDomains = 1) (hc : σ.curTime = gctCur σ.machineState.timeState σ.machineState.lastMachineTime) : TmS (tsF σ) where
  k7 := h.k7
  k1 := h.k1
  cur := h.cur
  sc := h.sc
  rq := h.rq
  cons := by show σ.consumedTime + (gctCur σ.machineState.timeState σ.machineState.lastMachineTime - σ.curTime) = 0; rw [h.cons, hc, BitVec.sub_self]; rfl
  dom := by show (if numDomains > 1 then (if _ then 0 else _) else σ.domainTime) = 1; simp [hnd, h.dom]

theorem ts_cbr {σ : State DetExt} (h : TmS σ) (x : Bool × State DetExt) : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) σ).1 ↔ x = (true, σ) := by
  have hk : σ.kheap σ.curThread = some (.tcb tW1) := by rw [h.cur]; exact h.k1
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

end Eval

end

end Fl4ProofsA64.P4
