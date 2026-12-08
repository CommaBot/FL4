/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice C, part 2** on the pair `sS true` / `sS false` of `ConfWitSched`: `scAndTimer`.

`scAndTimer_witness`: on the pair, the current context `7` is the thread's own, nothing is to be reprogrammed: both runs leave the state alone, and `scAndTimer_rr` holds there.
-/
import Fl4ProofsA64.P4.ConfWitSched
import Fl4ProofsA64.P4.ConfSchedSw

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem getObj_mem {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    (ko, σ) ∈ ((getObject p : SMonad DetExt KernelObject) σ).1 := by
  unfold getObject NonDet.getsThe readObject
  rw [hk]
  exact Set.mem_singleton _

theorem gSc_mem {σ : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext c n)) :
    (c, σ) ∈ ((getSchedContext p : SMonad DetExt SchedContext) σ).1 := by
  unfold getSchedContext
  exact bind_mem' ⟨(.schedContext c n, σ), getObj_mem hk, Set.mem_singleton _⟩

theorem bm {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ}
    (h : ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1) : x ∈ ((m >>= f) s).1 := h

/-- Every machine-op lift has an outcome (`ignoreFailure` returns the unchanged state when the op has none). -/
theorem ml_ex (f : MachineRestMonad Unit) (ms : MachineState) : ∃ y, y ∈ ((machineOpLift f : MachineMonad Unit) ms).1 := by
  unfold machineOpLift machineRestLift
  have hs : ∃ z, z ∈ ((ignoreFailure f) ms.machineStateRest).1 := by
    unfold ignoreFailure
    by_cases h : (f ms.machineStateRest).1 = ∅
    · rw [if_pos h]; exact ⟨_, Set.mem_singleton _⟩
    · rw [if_neg h]; exact Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨z, hz⟩ := hs
  exact ⟨((), { ms with machineStateRest := z.2 }), bm ⟨(ms.machineStateRest, ms), Set.mem_singleton _,
    bm ⟨(z, ms), ⟨hz, rfl⟩, bm ⟨((), { ms with machineStateRest := z.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

theorem dl_ex (d : Word64) (σ : State DetExt) : ∃ y, y ∈ ((doMachineOp (setDeadline d : MachineMonad Unit) : SMonad DetExt Unit) σ).1 := by
  obtain ⟨y0, hy0⟩ := ml_ex (setDeadlineImpl d) σ.machineState
  exact ⟨((), { σ with machineState := y0.2 }), bm ⟨(σ.machineState, σ), Set.mem_singleton _,
    bm ⟨(y0, σ), ⟨hy0, rfl⟩, bm ⟨((), { σ with machineState := y0.2 }), Set.mem_singleton _, Set.mem_singleton _⟩⟩⟩⟩

theorem gt_mem {α : Type} {σ : State DetExt} {f : State DetExt → Option α} {a : α} (h : f σ = some a) :
    (a, σ) ∈ ((NonDet.getsThe f : SMonad DetExt α) σ).1 := by
  unfold NonDet.getsThe; rw [h]; exact Set.mem_singleton _

theorem rsa_eq {σ : State DetExt} {p : ObjRef} {sc : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext sc n)) :
    readScActive (Z := DetExt) p σ = some (scActive sc) := by
  unfold readScActive
  simp only [Bind.bind, ReaderT.bind, Option.bind]
  have : readSchedContext (Z := DetExt) p σ = some sc := by
    unfold readSchedContext readObject; simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn]
  rw [this]; simp [Lookup.oreturn]

theorem act_sc : scActive scL = true := by decide

theorem ex_bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} {σ : State DetExt} (y : α × State DetExt) (hy : y ∈ (m σ).1)
    (h : ∃ z, z ∈ (f y.1 y.2).1) : ∃ z, z ∈ ((m >>= f) σ).1 := h.imp fun _ hz => bind_mem' ⟨y, hy, hz⟩

theorem idle7 : (7 : ObjRef) ≠ idleScPtr := fun h => ne4 (Or.inr rfl) (Or.inr (Or.inr (Or.inr h)))

/-- The state after `commitTime` on a state whose current context is `7` and no time was consumed. -/
def cmS (σ : State DetExt) : State DetExt :=
  { updK σ 7 (.schedContext { scL with scConsumed := scL.scConsumed + 0 } 0) with consumedTime := 0 }

theorem commit_mem {σ : State DetExt} (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hcs : σ.curSc = 7) (hcons : σ.consumedTime = 0) :
    ((), cmS σ) ∈ ((commitTime : SMonad DetExt Unit) σ).1 := by
  unfold commitTime
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcs]
  have ha : readScActive (Z := DetExt) 7 σ = some true := (rsa_eq hk7).trans (congrArg some act_sc)
  refine bind_mem' ⟨(true, σ), gt_mem ha, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), updK σ 7 (.schedContext { scL with scConsumed := scL.scConsumed + 0 } 0)), ?_, Set.mem_singleton _⟩
  unfold NonDet.when
  simp only [show (true = true ∧ (7 : ObjRef) ≠ idleScPtr) from ⟨rfl, idle7⟩, ↓reduceIte]
  refine bind_mem' ⟨(σ.consumedTime, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcons]
  refine bind_mem' ⟨((), σ), ?_, ?_⟩
  · have h0 : ¬ ((0 : Ticks) < 0) := by simp [BitVec.lt_def]
    simp only [h0, ↓reduceIte]
    exact Set.mem_singleton _
  · dsimp only
    rw [updateSchedContext_eq _ hk7]
    exact Set.mem_singleton _

def swT (σ : State DetExt) : State DetExt := { cmS σ with curSc := 7 }

theorem sw_mem2 {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hct : σ.curThread = 1)
    (hcs : σ.curSc = 7) (hr : σ.reprogramTimer = true) (hcons : σ.consumedTime = 0) :
    ((), swT σ) ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1 := by
  unfold switchSchedContext
  have hk : σ.kheap σ.curThread = some (.tcb tLo) := by rw [hct]; exact hk1
  refine bind_mem' ⟨(σ.curSc, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(σ.curThread, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(tLo.tcbSchedContext, σ), by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
  dsimp only
  refine bind_mem' ⟨(7, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [hcs]
  refine bind_mem' ⟨(scL, σ), gSc_mem hk7, ?_⟩
  dsimp only
  refine bind_mem' ⟨((), σ), ?_, ?_⟩
  · unfold NonDet.when
    simp only [show ¬ ((7 : ObjRef) ≠ 7) from not_not.mpr rfl, ↓reduceIte]
    exact Set.mem_singleton _
  · dsimp only
    refine bind_mem' ⟨(σ.reprogramTimer, σ), Set.mem_singleton _, ?_⟩
    dsimp only
    refine bind_mem' ⟨((), cmS σ), ?_, Set.mem_singleton _⟩
    unfold NonDet.when
    simp only [hr, ↓reduceIte]
    exact commit_mem hk7 hcs hcons

/-- The queue premise of `setNextInterrupt`: empty, or the hidden thread `3` with a context holding a refill. -/
def RqOk (σ : State DetExt) : Prop :=
  σ.releaseQueue = [] ∨ (σ.releaseQueue = [3] ∧ ∃ tc sc8 n8, σ.kheap 3 = some (.tcb tc) ∧ tc.tcbSchedContext = some 8 ∧
    σ.kheap 8 = some (.schedContext sc8 n8) ∧ sc8.scRefills ≠ [])

theorem sni_ex {σ : State DetExt} {sc : SchedContext} {n : Nat} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hct : σ.curThread = 1)
    (hk7 : σ.kheap 7 = some (.schedContext sc n)) (hne : sc.scRefills ≠ []) (hq : RqOk σ) :
    ∃ z, z ∈ ((setNextInterrupt : SMonad DetExt Unit) σ).1 := by
  have hh : readRefillHead (Z := DetExt) 7 σ = some (refillHd sc) := by rw [readRefillHead_eq hk7, if_neg hne]
  have hk : σ.kheap σ.curThread = some (.tcb tLo) := by rw [hct]; exact hk1
  unfold setNextInterrupt
  refine ex_bind (σ.curTime, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (σ.curThread, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (tLo.tcbSchedContext, σ) (by rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (7, σ) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (refillHd sc, σ) (gt_mem hh) ?_
  dsimp only
  refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  dsimp only
  by_cases hnd : numDomains > 1 <;> simp only [hnd, ↓reduceIte]
  on_goal 1 =>
    refine ex_bind (σ.domainTime, σ) (Set.mem_singleton _) ?_
    dsimp only
    refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  on_goal 2 => refine ex_bind (_, σ) (Set.mem_singleton _) ?_
  all_goals
    dsimp only
    refine ex_bind (σ.releaseQueue, σ) (Set.mem_singleton _) ?_
    dsimp only
    rcases hq with hq | ⟨hq, tc, sc8, n8, hk3, hs3, hk8, hne8⟩
    · simp only [hq, ↓reduceIte]
      refine ex_bind (_, σ) (Set.mem_singleton _) ?_
      exact dl_ex _ _
    · have hne3 : ¬ ([3] : List ObjRef) = [] := by simp
      simp only [hq, hne3, ↓reduceIte, List.head?_cons, the_someA]
      refine ex_bind (tc.tcbSchedContext, σ) (by rw [getTcbObjRef_eq hk3]; exact Set.mem_singleton _) ?_
      dsimp only
      refine ex_bind (8, σ) (by rw [hs3]; exact Set.mem_singleton _) ?_
      dsimp only
      refine ex_bind (refillHd sc8, σ) (gt_mem (by rw [readRefillHead_eq hk8, if_neg hne8])) ?_
      dsimp only
      refine ex_bind (_, σ) (Set.mem_singleton _) ?_
      exact dl_ex _ _

theorem swS_k {σ : State DetExt} {p : ObjRef} (hp : p ≠ 7) : (swT σ).kheap p = σ.kheap p := by
  show Function.update σ.kheap 7 _ p = σ.kheap p
  exact Function.update_of_ne hp _ _

theorem sc_ex {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scL 0)) (hct : σ.curThread = 1)
    (hcs : σ.curSc = 7) (hr : σ.reprogramTimer = true) (hcons : σ.consumedTime = 0) (hq : RqOk σ) :
    ∃ z, z ∈ ((scAndTimer : SMonad DetExt Unit) σ).1 := by
  unfold scAndTimer
  refine ex_bind ((), swT σ) (sw_mem2 hk1 hk7 hct hcs hr hcons) ?_
  dsimp only
  refine ex_bind ((swT σ).reprogramTimer, swT σ) (Set.mem_singleton _) ?_
  dsimp only
  have hr' : (swT σ).reprogramTimer = true := hr
  unfold NonDet.when
  simp only [hr', ↓reduceIte]
  obtain ⟨y, hy⟩ := sni_ex (σ := swT σ) (sc := { scL with scConsumed := scL.scConsumed + 0 }) (n := 0)
    ((swS_k (by decide)).trans hk1) hct (by simp [swT, cmS, updK_kheap]) (by simp [scL, scT])
    (hq.imp (fun h => h) fun ⟨h, tc, sc8, n8, a, b, c, d⟩ => ⟨h, tc, sc8, n8, (swS_k (by decide)).trans a, b, (swS_k (by decide)).trans c, d⟩)
  exact ⟨_, bind_mem' ⟨y, hy, Set.mem_singleton _⟩⟩

/-! ### The outcomes of `awaken` and `checkDomainTime` on the pair -/

theorem rd_out {x : Unit × State DetExt} (hx : x ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) (sS true)).1) : x = ((), sA) := by
  unfold tcbReleaseDequeue at hx
  obtain ⟨y1, h1, hx⟩ := bind_mem hx
  obtain rfl : y1 = ((sS true).releaseQueue, sS true) := h1
  obtain ⟨y2, h2, hx⟩ := bind_mem hx
  obtain rfl : y2 = ((), sS true) := h2.2
  obtain ⟨y3, h3, hx⟩ := bind_mem hx
  have e : the (sS true).releaseQueue.head? = 3 := rfl
  dsimp only at h3 hx
  rw [e] at h3 hx
  rw [tcbReleaseRemove_eq, if_pos ⟨by simp [sS_rq], rfl⟩] at h3
  obtain rfl : y3 = ((), relDeq (sS true) 3 true) := Set.mem_singleton_iff.mp h3
  have hn : NoSwitch (relDeq (sS true) 3 true) := fun p h => by
    have : (relDeq (sS true) 3 true).schedulerAction = .resumeCurThread := rfl
    rw [this] at h
    cases h
  have hk : (relDeq (sS true) 3 true).kheap 3 = some (.tcb tHi) := sS_k3 true
  rw [possibleSwitchTo_eq hk hn] at hx
  exact Set.mem_singleton_iff.mp hx

theorem aw_out_true {x : Unit × State DetExt} (hx : x ∈ ((awaken : SMonad DetExt Unit) (sS true)).1) : x = ((), sA) := by
  cases (show NonDet.WhileResults _ _ () (sS true) x from hx) with
  | done h => exact absurd sS_C h
  | step hc hb hr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rd_out hb)
    cases hr with
    | done _ => rfl
    | step hc2 _ _ => exact absurd hc2 (cond_nil sA_rq)

theorem aw_out_false {x : Unit × State DetExt} (hx : x ∈ ((awaken : SMonad DetExt Unit) (sS false)).1) : x = ((), sS false) :=
  (whileLoop_stop sS_notC).1 hx

theorem chk_mem' {σ : State DetExt} (h : isCurDomainExpired σ = false) : ((), σ) ∈ ((checkDomainTime : SMonad DetExt Unit) σ).1 := by
  unfold checkDomainTime
  refine bind_mem' ⟨(isCurDomainExpired σ, σ), Set.mem_singleton _, ?_⟩
  dsimp only
  rw [h]
  unfold NonDet.when
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Set.mem_singleton _

theorem chk_out {σ : State DetExt} (h : isCurDomainExpired σ = false) {x : Unit × State DetExt}
    (hx : x ∈ ((checkDomainTime : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  unfold checkDomainTime at hx
  obtain ⟨y, hy, hx⟩ := bind_mem hx
  obtain rfl : y = (isCurDomainExpired σ, σ) := hy
  dsimp only at hx
  rw [h] at hx
  unfold NonDet.when at hx
  simp only [Bool.false_eq_true, ↓reduceIte] at hx
  exact Set.mem_singleton_iff.mp hx

/-! ### Facts about `sA` -/

theorem sA_eq : sA = rqMap (relDeq (sS true) 3 true) tHi.tcbDomain tHi.tcbPriority (tcbSchedEnqueue 3) := by
  have c1 : tHi.tcbSchedContext ≠ none ∧ (3 : ObjRef) ∉ (relDeq (sS true) 3 true).releaseQueue :=
    ⟨by simp [tHi, tcbF], by simp [relDeq, tcbSchedDequeue, sS_rq]⟩
  have c2 : tHi.tcbDomain ≠ (relDeq (sS true) 3 true).curDomain := lo_ne_hi.symm
  unfold sA swStep
  rw [if_pos c1, if_pos c2]

theorem sA_f : sA.kheap = (sS true).kheap ∧ sA.curThread = 1 ∧ sA.curSc = 7 ∧ sA.idleThread = idleThreadPtr ∧ sA.curDomain = loD ∧
    sA.domainTime = 3 ∧ sA.archState = (sS true).archState ∧ sA.schedulerAction = .resumeCurThread ∧ sA.reprogramTimer = true ∧ sA.consumedTime = 0 := by
  rw [sA_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sA_noexp : isCurDomainExpired sA = false := by simp [isCurDomainExpired, sA_f.2.2.2.2.2.1]

theorem silentI : Silent wAagS ExL.lo idleThreadPtr :=
  have nr : ¬ wAagS.canRead idleThreadPtr := fun h => by
    have := gD_reads (d := wAagS.objAbs idleThreadPtr) h
    simp [wAagS] at this
  ⟨nr, fun h => nr (by have := gD_reads (d := wAagS.objAbs idleThreadPtr) h.2; simp [wAagS] at this)⟩

theorem chq_S (b : Bool) : ChQ wAagS ExL.lo (sS b) where
  dom := (sS_awInv b).dom
  qdom d p t h := absurd h (List.not_mem_nil)
  sw := ⟨rfl, fun a x hk => by
    rcases sS_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tLo, tHi, tcbF, defaultTcb, defaultArchTcb]⟩
  fpu x h := by cases h
  idle := silentI

theorem chq_A : ChQ wAagS ExL.lo sA := by
  rw [sA_eq]
  have h := chq_S true
  exact ChQ.rqMap (σ := relDeq (sS true) 3 true) ⟨h.dom, h.qdom, h.sw, h.fpu, h.idle⟩ (show (relDeq (sS true) 3 true).kheap 3 = some (.tcb tHi) from sS_k3 true) (tcbSchedEnqueue 3) (fun q z hz => enq_sub hz)

theorem sched1 {σ : State DetExt} (hk1 : σ.kheap 1 = some (.tcb tLo)) (hk7 : σ.kheap 7 = some (.schedContext scL 0))
    (hr : (1 : ObjRef) ∉ σ.releaseQueue) : schedulable 1 σ = true := by
  have h1 : σ.kheap 1#64 = some (.tcb tLo) := hk1
  have h7 : σ.kheap 7#64 = some (.schedContext scL 0) := hk7
  have hr' : (1#64 : ObjRef) ∉ σ.releaseQueue := hr
  unfold schedulable
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf, h1, h7, hr', tLo, tcbF, runnable, scActive, scL, scT, activeSc]

theorem sA_k : sA.kheap = (sS true).kheap := sA_f.1
theorem sA_ct : sA.curThread = 1 := sA_f.2.1
theorem sA_cs : sA.curSc = 7 := sA_f.2.2.1
theorem sA_id : sA.idleThread = idleThreadPtr := sA_f.2.2.2.1
theorem sA_cd : sA.curDomain = loD := sA_f.2.2.2.2.1
theorem sA_sa' : sA.schedulerAction = .resumeCurThread := sA_f.2.2.2.2.2.2.2.1
theorem sA_rp : sA.reprogramTimer = true := sA_f.2.2.2.2.2.2.2.2.1
theorem sA_cons : sA.consumedTime = 0 := sA_f.2.2.2.2.2.2.2.2.2

theorem hcls_w : ∀ d, wAagS.canReadDomain d ∨ DomSil wAagS ExL.lo d := fun d => by
  rcases eq_or_ne d hiD with h | h
  · have hd : wAagS.domainAbs d = {ExL.hi} := if_pos h
    refine Or.inr ⟨fun ⟨l, hl, hr⟩ => ?_, fun ⟨_, l', hl', hr⟩ => ?_⟩
    · rw [hd] at hl
      have := gD_reads hr
      rw [show l = ExL.hi from hl] at this; cases this
    · rw [hd] at hl'
      have := gD_reads hr
      rw [show l' = ExL.hi from hl'] at this; cases this
  · have hd : wAagS.domainAbs d = {ExL.lo} := if_neg h
    exact Or.inl ⟨ExL.lo, by rw [hd]; exact Set.mem_singleton _, SubjectReads.lrefl⟩

/-! ### The hooks of `schedule_rr` on the outcomes -/

theorem sch_eq : schedulable 1 sA = schedulable 1 (sS false) :=
  (sched1 (by rw [sA_k]; exact sS_k1 true) (by rw [sA_k]; exact sS_k7 true) (by rw [sA_rq]; simp)).trans
    (sched1 (sS_k1 false) (sS_k7 false) (by rw [sS_rq]; decide)).symm

theorem chk_pre : ChkPre wAagS ExL.lo sA (sS false) :=
  ⟨fun p x hk => (sS_awInv true).dom p x (by rw [sA_k] at hk; exact hk), (sS_awInv false).dom,
    (fun p h => by rw [sA_sa'] at h; cases h), (fun p x sc h => by rw [sA_sa'] at h; cases h)⟩

theorem arm_pre : ArmPreF wAagS ExL.lo sA (sS false) where
  ct := Or.inl ⟨by rw [sA_ct]; rfl, Or.inl (by rw [sA_ct]; exact canRead_lo (Or.inl rfl))⟩
  qs := chq_A
  qt := chq_S false
  idle := sA_id.trans rfl
  cur := ⟨tLo, tLo, by rw [sA_ct, sA_k]; exact sS_k1 true, by rw [sA_ct]; exact sS_k1 false,
    Or.inl ⟨by rw [sA_ct]; exact canRead_lo (Or.inl rfl), by rw [sA_ct]; exact sch_eq, rfl⟩⟩
  bb := by rw [sA_ct]; exact sch_eq
  cds := ⟨tLo, by rw [sA_ct, sA_k]; exact sS_k1 true, Or.inr (by rw [sA_cd]; rfl)⟩
  cdt := ⟨tLo, sS_k1 false, Or.inr rfl⟩
  sw p h := by rw [sA_sa'] at h; cases h
  swt p h := by rw [sS_sa] at h; cases h
  nz h := absurd (sA_sa'.trans (sS_sa false).symm) (h.elim id fun ⟨p, h⟩ => by rw [sA_sa'] at h; cases h)
  diff h := absurd (sA_sa'.trans (sS_sa false).symm) h

theorem sc_pre : ScPre wAagS ExL.lo sA (sS false) :=
  ⟨tLo, tLo, 7, 7, by rw [sA_ct, sA_k]; exact sS_k1 true, sS_k1 false, rfl, rfl,
    Or.inl ⟨by rw [sA_ct]; rfl, by rw [sA_ct]; exact canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩,
    Or.inl ⟨by rw [sA_cs]; exact canRead_lo (Or.inr rfl), by rw [sA_cs]; rfl⟩,
    fun sc n h => by rw [sA_k, sS_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl,
    fun sc n h => by rw [sS_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl,
    ⟨fun _ => Or.inl rfl, fun _ => Or.inl sA_rp⟩⟩

theorem sch_ex {σ w : State DetExt} (ha : ((), w) ∈ ((awaken : SMonad DetExt Unit) σ).1) (hc : ((), w) ∈ ((checkDomainTime : SMonad DetExt Unit) w).1)
    (hsa : w.schedulerAction = .resumeCurThread) (hs : ∃ z, z ∈ ((scAndTimer : SMonad DetExt Unit) w).1) :
    ∃ x, x ∈ ((schedule : SMonad DetExt Unit) σ).1 := by
  unfold schedule
  refine ex_bind ((), w) ha ?_
  dsimp only
  refine ex_bind ((), w) hc ?_
  dsimp only
  refine ex_bind (w.curThread, w) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (schedulable w.curThread w, w) (Set.mem_singleton _) ?_
  dsimp only
  refine ex_bind (w.schedulerAction, w) (Set.mem_singleton _) ?_
  dsimp only
  simp only [hsa]
  exact hs

/-- **`schedule_rr` on the asynchronous wake-up pair**: run `sS true` wakes the hidden thread `3` (`sA`), run `sS false` does not; both have a non-empty outcome set. -/
theorem schedule_witness : ∃ x y : Unit × State DetExt, x ∈ ((schedule : SMonad DetExt Unit) (sS true)).1 ∧ y ∈ ((schedule : SMonad DetExt Unit) (sS false)).1 ∧
    SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2.schedulerAction = .resumeCurThread ∧ y.2.schedulerAction = .resumeCurThread ∧
      CtOut wAagS ExL.lo x.2.curThread y.2.curThread := by
  have awT : ((), sA) ∈ ((awaken : SMonad DetExt Unit) (sS true)).1 :=
    NonDet.WhileResults.step sS_C rd_mem (NonDet.WhileResults.done (cond_nil sA_rq))
  have awF : ((), sS false) ∈ ((awaken : SMonad DetExt Unit) (sS false)).1 := (whileLoop_stop sS_notC).2 rfl
  obtain ⟨x, hx⟩ := sch_ex awT (chk_mem' sA_noexp) sA_sa'
    (sc_ex (by rw [sA_k]; exact sS_k1 true) (by rw [sA_k]; exact sS_k7 true) sA_ct sA_cs sA_rp sA_cons (Or.inl sA_rq))
  obtain ⟨y, hy⟩ := sch_ex awF (chk_mem' (sS_noexp false)) (sS_sa false)
    (sc_ex (sS_k1 false) (sS_k7 false) rfl rfl rfl rfl (Or.inr ⟨sS_rq false, tHi, scH false, 0, sS_k3 false, rfl, sS_k8 false, by simp [scH, scT]⟩))
  have hSc : ∀ u ∈ ((awaken : SMonad DetExt Unit) (sS true)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (sS false)).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1, ScPre wAagS ExL.lo z.2 z'.2 :=
    fun u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain rfl := aw_out_true hu
      obtain rfl := aw_out_false hv
      obtain rfl := chk_out sA_noexp hu'
      obtain rfl := chk_out (sS_noexp false) hv'
      dsimp only at hz hz'
      rw [sA_sa'] at hz
      rw [sS_sa] at hz'
      obtain rfl := Set.mem_singleton_iff.mp hz
      obtain rfl := Set.mem_singleton_iff.mp hz'
      exact sc_pre
  refine ⟨x, y, hx, hy, schedule_rr wAagS ExL.lo sS_awRel wAagS_wfNI.distinct hcls_w ?_ ?_ hSc hx hy⟩
  · intro u hu v hv
    obtain rfl := aw_out_true hu
    obtain rfl := aw_out_false hv
    exact chk_pre
  · intro u hu v hv u' hu' v' hv'
    obtain rfl := aw_out_true hu
    obtain rfl := aw_out_false hv
    obtain rfl := chk_out sA_noexp hu'
    obtain rfl := chk_out (sS_noexp false) hv'
    exact arm_pre

end

end Fl4ProofsA64.P4
