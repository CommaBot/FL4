/-
P4 (DESIGN.md §9), confidentiality **W15-S3, AArch64: the closed Call entry at the pair** (`ConfEntryCallA`, over `ConfEntrySendTopA`, `ConfEntryFinTcbA`).

The fifth closed AArch64 Rust-level two-run non-interference theorem: `witPair_call_closed` is `witPair_send_closed` for the `Call` of the root task's CNode Copy of its own
root CNode. `Call` differs from `Send` in the epilogue only: `epiSpecA true` runs `replyFromKernel t (0, [])`, which rewrites the caller's registers
(`replyFromKernel_emptyA`), so the root TCB leaves the shape `CesF` pins and the finish runs from `FinPreT` (`ConfEntryFinTcbA`). The CNode decode and perform do not look at `calling`
(`rfl`), `cest_pre` / `cest_pair` are general in `calling`.

* `cesc_sts`, `cesc_epi_run`, `cesc_epi`: the `Call` epilogue, `Restart` → `Running` with the reply; both runs end `CesQE` (`CesSm`, `FinPreT`, the idle SC).
* `cesc_fin`, `cesc_handle`: `finSpecA` / `fl4HandleInvocationR` at the calling CNode Copy.
* `cesc_run`, `cesc_core`, `witPair_call_closed`: as `cest_run`, `cest_core`, `witPair_send_closed`.

Named premises: [P] `OpaqueWA`, the witness's `WitUw` / clock / shape facts, and P3's `hI` (`irqOracle` is the VGIC maintenance interrupt: the `poll` field of the P3 scope; the invocation
never reaches it). No [J], no [W]. New module.
-/
import Fl4ProofsA64.P4.ConfEntrySendTopA
import Fl4ProofsA64.P4.ConfEntryFinTcbA
import Fl4ProofsA64.P3.Stage3EpilogueA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

section
variable {IsCn : ObjRef → Prop} {sl : U64} {A : ArchTcb} {st' : ThreadState}

/-- `cesb_schedulable` with the root TCB `tcbRW A`. -/
theorem cesc_schedulable {s : State Unit} (hst : runnable st' = true)
    (h : s.kheap (specPtr (bwv RTb)) = some (.tcb {tcbRW A with tcbState := st'}))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) (hrq : s.releaseQueue = []) :
    schedulable (specPtr (bwv RTb)) s = true := by
  have e1 : tcbsOf s (specPtr (bwv RTb)) = some {tcbRW A with tcbState := st'} := by
    simp only [tcbsOf, tcbsOfKh, optMap, h]; rfl
  have e2 : scsOf s (specPtr (bwv SCb)) = some (rootScA wNow sl) := by
    simp only [scsOf, scsOfKh, optMap, hsc]; rfl
  unfold schedulable
  rw [decide_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [optPred, optMapSome, optMap, e1]; exact hst
  · have e3 : (tcbRW A).tcbSchedContext = some (specPtr (bwv SCb)) := by
      first | rfl | simp [tcbRW, witTcbA, rootTcbA]
    simp only [optPred, optMap, e1, e3]
    rw [e2]
    simp [rootScA, scActive, activeSc]
  · simp [hrq]

/-- **`setThreadState .running` of the restarted root thread** (root TCB `tcbRW A`): the one outcome. -/
theorem cesc_sts {s : State Unit} (hrq : s.releaseQueue = []) (hact : s.schedulerAction = .resumeCurThread)
    (htcb : s.kheap (specPtr (bwv RTb)) = some (.tcb {tcbRW A with tcbState := .restart}))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) :
    Outs (setThreadState (specPtr (bwv RTb)) .running : NonDet (State Unit) Unit) s
      {((), {s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {tcbRW A with tcbState := .running}))})} := by
  unfold setThreadState
  refine Outs.bind1 (cesb_outs_threadSet (f := fun tcb => {tcb with tcbState := .running}) htcb) ?_
  unfold setThreadStateAct
  refine Outs.bind1 (Outs.gets' _ _) ?_
  refine Outs.bind1 (Outs.gets' _ _) ?_
  refine Outs.bind1 (Outs.gets' _ _) ?_
  refine Outs.when_false ?_ _
  have hs : schedulable (specPtr (bwv RTb))
      ({s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {tcbRW A with tcbState := .running}))} : State Unit) = true := by
    refine cesc_schedulable (sl := sl) (A := A) (st' := .running) rfl ?_ ?_ hrq
    · show Function.update _ _ _ _ = _; rw [Function.update_self]
    · show Function.update _ _ _ _ = _; rw [Function.update_of_ne sc_ne_rt]; exact hsc
  rintro ⟨-, -, hh⟩
  exact hh hs

/-- The root TCB's register file after the empty reply. -/
def arch1 : ArchTcb := {(witTcbA WitMsg.copy).tcbArch with tcbContext := emptyUcA (witTcbA WitMsg.copy)}

/-- **The `Call` epilogue at one state**: `epiSpecA true` of the restarted root thread has the one outcome with the root TCB `tcbRW arch1`. -/
theorem cesc_epi_run {s : State Unit} (hrq : s.releaseQueue = []) (hact : s.schedulerAction = .resumeCurThread)
    (htcb : s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := .restart}))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) :
    Outs (epiSpecA true (specPtr (bwv RTb)) [] : NonDet (State Unit) Unit) s
      {((), {s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb (tcbRW arch1)))})} := by
  have hg : Outs (getThreadState (specPtr (bwv RTb)) : NonDet (State Unit) ThreadState) s {(.restart, s)} := by
    unfold getThreadState threadGet
    have hg : getTcb (specPtr (bwv RTb)) s = some {witTcbA WitMsg.copy with tcbState := .restart} := by
      simp [getTcb, readObject, htcb]
    exact Outs.bind1 (Outs.getsThe' s hg) (Outs.pure' _ _)
  unfold epiSpecA
  refine Outs.bind1 hg ?_
  show Outs (NonDet.bind (NonDet.when true (replyFromKernel (specPtr (bwv RTb)) (0, []))) fun _ => setThreadState (specPtr (bwv RTb)) .running) _ _
  have hr : Outs (NonDet.when true (replyFromKernel (Z := Unit) (specPtr (bwv RTb)) (0, []))) s
      {((), ctxUpdA s (specPtr (bwv RTb)) {witTcbA WitMsg.copy with tcbState := .restart}
        (emptyUcA {witTcbA WitMsg.copy with tcbState := .restart}))} := by
    unfold NonDet.when; rw [if_pos rfl]
    intro x; rw [replyFromKernel_emptyA htcb]
  refine Outs.bind1 hr ?_
  have hk : (ctxUpdA s (specPtr (bwv RTb)) {witTcbA WitMsg.copy with tcbState := .restart}
        (emptyUcA {witTcbA WitMsg.copy with tcbState := .restart})).kheap (specPtr (bwv RTb)) =
      some (.tcb {tcbRW arch1 with tcbState := .restart}) := by simp only [ctxUpdA, setObjA, Function.update_self]; rfl
  have := cesc_sts (A := arch1) (sl := sl) (s := ctxUpdA s (specPtr (bwv RTb)) {witTcbA WitMsg.copy with tcbState := .restart}
        (emptyUcA {witTcbA WitMsg.copy with tcbState := .restart})) hrq hact hk
    (by simp [ctxUpdA, setObjA, Function.update_of_ne sc_ne_rt]; exact hsc)
  refine Outs.congr' this ?_
  simp only [ctxUpdA, setObjA, Function.update_idem]
  rfl

/-- The relation after the `Call` epilogue: the runs differ at the idle SC only, the first is a `FinPreT` state. -/
def CesQE (sl : U64) (s t : State Unit) : Prop :=
  CesSm s t ∧ (∃ A, FinPreT sl A s) ∧ ∃ sc n, s.kheap idleScPtr = some (.schedContext sc n)

/-- **The `Call` epilogue is a frame step** `CesQF restart → CesQE`. -/
theorem cesc_epi (reply : List Data) (hr : reply = []) :
    CesAg (CesQF IsCn sl .restart) (CesQE sl) (fun _ => True) (epiSpecA true (specPtr (bwv RTb)) reply : NonDet (State Unit) Unit) := by
  subst hr
  intro s t h x hx y hy
  obtain ⟨c1, c2, c3, c4, c5⟩ := cesb_tf h
  have hx' := (cesc_epi_run (sl := sl) h.2.rq h.2.act h.2.tcb h.2.sc x).1 hx
  have hy' := (cesc_epi_run (sl := sl) c2 c3 c4 c5 y).1 hy
  rw [Set.mem_singleton_iff] at hx' hy'
  subst hx'; subst hy'
  refine ⟨rfl, ⟨cesb_Sm_update h.1 (cesb_rt_ne h.2) _, ⟨arch1, ?_⟩, ?_⟩, trivial⟩
  · have hne := cesb_rt_ne h.2
    refine { ct := h.2.base.ct, cs := h.2.cs, rq := h.2.rq, act := h.2.act, rt := h.2.rt, cons := h.2.cons, tcb := ?_, sc := ?_, nb := ?_ }
    · show Function.update _ _ _ _ = _; rw [Function.update_self]
    · show Function.update _ _ _ _ = _; rw [Function.update_of_ne sc_ne_rt]; exact h.2.sc
    · intro p tc hp
      by_cases e : p = specPtr (bwv RTb)
      · subst e
        have hp' : (some (.tcb tc) : Option KernelObject) = some (.tcb (tcbRW arch1)) := by
          have := hp
          simp only [Function.update_self] at this
          exact this.symm
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hp')
        exact h.2.nb _ {witTcbA WitMsg.copy with tcbState := .restart} h.2.tcb
      · have := hp
        simp only [Function.update_of_ne e] at this
        exact h.2.nb p tc this
  · obtain ⟨sc, n, hi⟩ := h.2.base.idle
    exact ⟨sc, n, by show Function.update _ _ _ _ = _; rw [Function.update_of_ne (cesb_rt_ne h.2).symm]; exact hi⟩

theorem cesc_perform (blocking donate : Bool) {c : Cap} {src dst : CslotPtr} (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) :
    CesAgE (CesQF IsCn sl .restart) (CesQF IsCn sl .restart) (fun r => r = [])
      (fl4PerformInvocation blocking true donate (.invokeCNode (.insertCall c src dst)) : PMonad Unit (List Data)) := by
  rw [show (fl4PerformInvocation blocking true donate (.invokeCNode (.insertCall c src dst)) : PMonad Unit (List Data)) =
    (NonDetE.liftE (capInsert c src dst) >>= fun _ => NonDetE.returnOk []) from rfl]
  exact CesAgE.bind (R := fun _ => True) (CesAgE.lift (cesb_capInsert hc hs hd)) (fun _ _ h => h)
    fun _ _ => CesAgE.pure _ (fun _ _ h => h) rfl

theorem cesc_perform_ok (blocking donate : Bool) (c : Cap) (src dst : CslotPtr) :
    ∀ s, ∀ x ∈ (ExceptT.run (fl4PerformInvocation blocking true donate (.invokeCNode (.insertCall c src dst)) :
      PMonad Unit (List Data)) s).1, ∃ a, x.1 = .ok a :=
  cesb_perform_ok blocking donate c src dst

/-- **`finSpecA` of a calling CNode Copy**: the two runs agree and end `CesQE`. -/
theorem cesc_fin (blocking donate : Bool) {c : Cap} {src dst : CslotPtr} (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) :
    CesAgE (CesQF IsCn sl .running) (CesQE sl) (fun _ => True)
      (finSpecA blocking true donate (specPtr (bwv RTb)) (.invokeCNode (.insertCall c src dst))) := by
  unfold finSpecA
  refine CesAgE.bindOk (R := fun _ => True) (Q' := CesQF IsCn sl .restart)
    (CesAgE.lift (cesb_setThreadState (by decide))) (cesb_liftE_ok _) fun _ _ => ?_
  refine CesAgE.bindOk (R := fun r => r = []) (Q' := CesQF IsCn sl .restart)
    (cesc_perform blocking donate hc hs hd) (cesc_perform_ok blocking donate c src dst) fun reply hr => ?_
  exact CesAgE.lift (cesc_epi reply hr)

/-- **`fl4HandleInvocationR` of a calling CNode Copy**, folded as `cesb_handle`: the two runs agree and end `CesQE`. -/
theorem cesc_handle (rep blocking donate : Bool) (cptr : CapRef) {mi : MessageInfo}
    {tup : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef} {c : Cap} {src dst : CslotPtr}
    (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) {τ₁ τ₂ : State Unit} (h : CesQF IsCn sl .running τ₁ τ₂)
    (hm₁ : getMessageInfo (Z := Unit) (specPtr (bwv RTb)) τ₁ = ({(mi, τ₁)}, False))
    (hm₂ : getMessageInfo (Z := Unit) (specPtr (bwv RTb)) τ₂ = ({(mi, τ₂)}, False))
    (hf₁ : (frontSpecA (specPtr (bwv RTb)) cptr mi).run τ₁ = ({(.ok tup, τ₁)}, False))
    (hf₂ : (frontSpecA (specPtr (bwv RTb)) cptr mi).run τ₂ = ({(.ok tup, τ₂)}, False))
    (hd₁ : (decSpecA true (specPtr (bwv RTb)) cptr mi tup).run τ₁ = ({(.ok (.invokeCNode (.insertCall c src dst)), τ₁)}, False))
    (hd₂ : (decSpecA true (specPtr (bwv RTb)) cptr mi tup).run τ₂ = ({(.ok (.invokeCNode (.insertCall c src dst)), τ₂)}, False)) :
    ∀ x ∈ ((fl4HandleInvocationR (Z := Unit) rep true blocking donate false cptr).run τ₁).1,
      ∀ y ∈ ((fl4HandleInvocationR (Z := Unit) rep true blocking donate false cptr).run τ₂).1,
      x.1 = y.1 ∧ CesQE sl x.2 y.2 := by
  intro x hx y hy
  have gc : ∀ τ : State Unit, τ.curThread = specPtr (bwv RTb) →
      (NonDet.gets fun s : State Unit => s.curThread) τ = ({(specPtr (bwv RTb), τ)}, False) := fun τ e => by
    show ({(τ.curThread, τ)}, False) = _
    rw [e]
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA (gc τ₁ h.2.base.ct))] at hx
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA (gc τ₂ (cesb_tf h).1))] at hy
  unfold withoutPreemption at hx hy
  rw [run_bind_okA (run_liftEA hm₁), syscall_okA hf₁ hd₁] at hx
  rw [run_bind_okA (run_liftEA hm₂), syscall_okA hf₂ hd₂] at hy
  obtain ⟨e, hq, -⟩ := cesc_fin (sl := sl) blocking donate hc hs hd τ₁ τ₂ h x hx y hy
  exact ⟨e, hq⟩

/-- The CNode decode does not look at `calling`. -/
theorem cesc_decSpec {τ : State Unit} {cptr : CapRef} {mi : MessageInfo} {sl2 : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} {anc : Cap} {ss sd : CslotPtr} (P : CestPre τ cptr mi sl2 c excaps buffer args anc ss sd) :
    (decSpecA true (specPtr (bwv RTb)) cptr mi (sl2, c, excaps, buffer)).run τ =
      ({(.ok (.invokeCNode (.insertCall anc ss sd)), τ)}, False) := by
  obtain ⟨p, n, g, rfl⟩ := P.shape
  exact P.decSpec

end

section
variable {sl : U64} {uw : U64 → U64}

set_option maxHeartbeats 4000000 in
/-- **One run of the Call entry**: every outcome is the finish after an outcome of `fl4HandleInvocationR` from the post-budget state (`cest_run` at `calling`). -/
theorem cesc_run (O : OpaqueWA) {r mt : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (number : I64) (rep : Bool) (view : State Unit → Fl4TimerView)
    {τf : State Unit} (h : ((), τf) ∈ ((cestOp number rep .sysCall view) (witSA wNow mt sl uw)).1) :
    ∃ y ∈ ((fl4HandleInvocationR (Z := Unit) rep true true true false (toBl (2#u64 : U64).bv)).run
        (tsS (witSA wNow mt sl uw))).1,
      ((), τf) ∈ ((fl4Finish kLimitA view : SMonad Unit Unit) y.2).1 := by
  obtain ⟨mi, sl2, c, excaps, buffer, args, anc, ss, sd, hb, hcap, invOk, P⟩ := cest_pre O U hsl hr a ha
  have hev : ∀ y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent .sysCall)).run (witSA wNow mt sl uw)).1,
      y ∈ ((fl4HandleInvocationR (Z := Unit) rep true true true false (toBl (2#u64 : U64).bv)).run
        (tsS (witSA wNow mt sl uw))).1 := by
    intro y hy
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA hb] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall, fl4HandleSyscallWith] at hy
    rwa [run_bind_okA (run_liftEA hcap)] at hy
  obtain ⟨⟨u, σ'⟩, hx, hfin⟩ := mem_bindA.1 h
  have hy' : ∃ y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent .sysCall)).run (witSA wNow mt sl uw)).1, σ' = y.2 := by
    unfold kOpA at hx
    dsimp only at hx
    rw [nd_gets_bindSc, nd_bind_oneSc wit_pc] at hx
    obtain ⟨⟨v, σ1⟩, hv, hx⟩ := mem_bindA.1 hx
    obtain ⟨-, e1⟩ := Prod.mk.inj (mem_pureA hx)
    unfold Fl4Spec.NonDetE.handleE at hv
    rw [ExceptT.run_mk] at hv
    obtain ⟨y, hy, hv⟩ := mem_bindA.1 hv
    have ey : y.1 = .ok () := invOk rep true true true y (hev y hy)
    rw [ey] at hv
    obtain ⟨-, e2⟩ := Prod.mk.inj (mem_pureA hv)
    exact ⟨y, hy, e1.trans e2⟩
  obtain ⟨y, hy, eσ⟩ := hy'
  refine ⟨y, hev y hy, ?_⟩
  rw [eσ] at hfin
  exact hfin

set_option maxHeartbeats 4000000 in
/-- **The two runs of the Call entry are `ReadsEquiv` and `AffectsEquiv`.** -/
theorem cesc_core (O : OpaqueWA) {r mt mt' : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (number : I64) (rep : Bool)
    (view₁ view₂ : State Unit → Fl4TimerView) {τ₁ τ₂ : State Unit}
    (h₁ : ((), τ₁) ∈ ((cestOp number rep .sysCall view₁) (witSA wNow mt sl uw)).1)
    (h₂ : ((), τ₂) ∈ ((cestOp number rep .sysCall view₂) (witSA wNow mt' sl uw)).1) :
    ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨y₁, hy₁, hf₁⟩ := cesc_run O U hsl hr a ha number rep view₁ h₁
  obtain ⟨y₂, hy₂, hf₂⟩ := cesc_run O U hsl hr a' ha' number rep view₂ h₂
  obtain ⟨mi₁, sl₁, c₁, ex₁, bf₁, args₁, anc₁, ss₁, sd₁, -, -, -, P₁⟩ := cest_pre O U hsl hr a ha
  obtain ⟨mi₂, sl₂, c₂, ex₂, bf₂, args₂, anc₂, ss₂, sd₂, -, -, -, P₂⟩ := cest_pre O U hsl hr a' ha'
  have hQ12 : CesQF (IsCnW sl uw) sl .running (tsS (witSA wNow mt sl uw)) (tsS (witSA wNow mt' sl uw)) := cest_Q
  have hQ21 : CesQF (IsCnW sl uw) sl .running (tsS (witSA wNow mt' sl uw)) (tsS (witSA wNow mt sl uw)) := cest_Q
  obtain ⟨emi, esl, ec, eex, ebf, eargs, eanc, ess, esd, hcR, hsR, hdR⟩ := cest_pair hQ12 P₁ P₂
  subst emi esl ec eex ebf eargs eanc ess esd
  obtain ⟨-, hq12⟩ := cesc_handle (IsCn := IsCnW sl uw) (sl := sl) rep true true (toBl (2#u64 : U64).bv) hcR hsR hdR hQ12
    P₁.hmi P₂.hmi P₁.front P₂.front (cesc_decSpec P₁) (cesc_decSpec P₂) y₁ hy₁ y₂ hy₂
  obtain ⟨-, hq21⟩ := cesc_handle (IsCn := IsCnW sl uw) (sl := sl) rep true true (toBl (2#u64 : U64).bv) hcR hsR hdR hQ21
    P₂.hmi P₁.hmi P₂.front P₁.front (cesc_decSpec P₂) (cesc_decSpec P₁) y₂ hy₂ y₁ hy₁
  obtain ⟨hS12, ⟨A₁, hF₁⟩, hi₁⟩ := hq12
  obtain ⟨-, ⟨A₂, hF₂⟩, hi₂⟩ := hq21
  have hRb : ReadsEquiv aagW y₁.2 y₂.2 := cest_reads hS12 hi₁ hi₂
  have hAb : AffectsEquiv aagW Lb3.mid y₁.2 y₂.2 := cest_affects hS12 hi₁ hi₂
  obtain ⟨r₁, e₁⟩ := cest_finOut_mr ((outT_fl4Finish hF₁ O.nd kLimitA view₁ ((), τ₁)).1 hf₁)
  obtain ⟨r₂, e₂⟩ := cest_finOut_mr ((outT_fl4Finish hF₂ O.nd kLimitA view₂ ((), τ₂)).1 hf₂)
  have e₁' : τ₁ = {y₁.2 with machineState := {y₁.2.machineState with machineStateRest := r₁}, reprogramTimer := false} := e₁
  have e₂' : τ₂ = {y₂.2 with machineState := {y₂.2.machineState with machineStateRest := r₂}, reprogramTimer := false} := e₂
  refine ⟨?_, ?_⟩
  · rw [e₁', e₂']
    exact ((ReadsEquiv.of_mr aagW (emb y₁.2) r₁ false).symm.trans
      (hRb.emb.trans (ReadsEquiv.of_mr aagW (emb y₂.2) r₂ false))).trunc
  · rw [e₁', e₂']
    exact ((AffectsEquiv.of_mr aagW Lb3.mid (emb y₁.2) r₁ false).symm.trans
      (hAb.emb.trans (AffectsEquiv.of_mr aagW Lb3.mid (emb y₂.2) r₂ false))).trunc

/-- **The fifth closed AArch64 Rust-level two-run non-interference theorem** (the `Call` of the root task's CNode Copy): `witPair_send_closed` for `.sysCall`
(P3's `kernelEntrySend_recGA` via `wit_top_send` at both Rust stores, `cesc_core` for the spec outcomes). Named premises: [P] `OpaqueWA`, the witness's `WitUw` / clock / shape
facts `hsl`, `hr`, `ha`, `ha'`, and P3's `hI` (the `poll` field of the P3 scope; not removable without changing `SendScopeA`). No [J], no [W]. -/
theorem witPair_call_closed (O : OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance)
    {r mt mt' : U64} (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysCall) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysCall)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.syscall number rep .sysCall)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((cestOp number rep .sysCall (cestView r mt sl uw a number rep .sysCall)) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((cestOp number rep .sysCall (cestView r mt' sl uw a' number rep .sysCall)) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have hc3 : (Syscall.sysCall = .sysSend ∨ Syscall.sysCall = .sysNBSend ∨ Syscall.sysCall = .sysCall) := Or.inr (Or.inr rfl)
  obtain ⟨-, H₁⟩ := wit_top_send O hI U hsl hr a ha number rep .sysCall hnum hc3
  obtain ⟨-, H₂⟩ := wit_top_send O hI U hsl hr a' ha' number rep .sysCall hnum hc3
  refine WP.spec_mono H₁ fun o₁ k₁ => WP.spec_mono H₂ fun o₂ k₂ => ?_
  obtain ⟨τ₁, m₁, k₁⟩ := k₁
  obtain ⟨τ₂, m₂, k₂⟩ := k₂
  have core := cesc_core O U hsl hr a a' ha ha' number rep _ _ m₁ m₂
  exact ⟨τ₁, τ₂, m₁, m₂, k₁, k₂, core.1, core.2⟩

end

end

end Fl4ProofsA64.P4
