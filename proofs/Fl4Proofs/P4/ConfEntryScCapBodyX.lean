/-
P4 (DESIGN.md §9), x86_64 confidentiality **W22 S2 block B: the body of the SC-cap `Call`, restart → perform → reply → running** (`ConfEntryScCapBodyX`, over `ConfEntryScCapLookX`; prefix `scb_`).

**This is a body module, not a closed non-interference theorem** (the entry / `J`-`P`-`L` layer for the `cwr_` worlds is a later block). `fl4HandleInvocationR` at a state `σ` of the root thread (CSpace root `rootCnCap`, no IPC buffer, `cap_register = scl_c`,
`msg_info_register = scl_m`, slot `[true]` the SC cap, `rS` a scheduling context `c`) has **exactly one outcome** `ok ()` at `scb_out σ x c n` (`scb_run`): `setThreadState .restart`, `returnConsumed rS`
(the SC's `scConsumed` rewritten, the consumed time `consVX c` returned), `replyFromKernel rT (0, [consumed])` (badge, message register 0, message info), `setThreadState .running`.
`scb_R`: the outputs from two lockstep-related states are lockstep-related (`cewx2_R`), so the reply is the same in both worlds.
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapLookX
import Fl4Proofs.P4.ConfInvScX1
import Fl4Proofs.P4.ConfIpcEvalScX1
import Fl4Proofs.P4.ConfEntryWitIrqX4
import Fl4Proofs.P3.EpFaultNone
import Fl4Proofs.P3.ScTcbHyp

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-! ## One outcome, with a changed state -/

def scb_E {ε α : Type} (m : NonDetE (State Unit) ε α) (σ : State Unit) (a : α) (σ' : State Unit) : Prop :=
  ∀ x, x ∈ (m σ).1 ↔ x = (Except.ok a, σ')

theorem scb_E_bind {ε α β : Type} {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} {σ σ1 σ2 : State Unit}
    {a : α} {b : β} (hm : scb_E m σ a σ1) (hf : scb_E (f a) σ1 b σ2) : scb_E (m >>= f) σ b σ2 := by
  intro x
  constructor
  · intro hx
    rcases bindE_mem hx with ⟨a', s', h1, h2⟩ | ⟨e, s', h1, -⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj ((hm _).1 h1)
      have e1' := Except.ok.inj e1
      subst e1'
      subst e2
      exact (hf _).1 h2
    · exact absurd (Prod.mk.inj ((hm _).1 h1)).1 (by simp)
  · intro hx
    subst hx
    exact Fl4Proofs.P3.mem_bindE_ok ((hm _).2 rfl) ((hf _).2 rfl)

theorem scb_E_liftE {ε α : Type} {m : SMonad Unit α} {σ σ' : State Unit} {a : α}
    (h : m σ = ({(a, σ')}, False)) : scb_E (NonDetE.liftE m : NonDetE (State Unit) ε α) σ a σ' := by
  intro x
  constructor
  · intro hx
    obtain ⟨a', s', hm, e⟩ := liftE_mem hx
    rw [h] at hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hm)
    subst e1
    subst e2
    exact e
  · intro hx
    subst hx
    exact Fl4Proofs.P3.mem_bind_nd (m := m) (f := fun a => NonDet.pure (Except.ok a)) (x := (a, σ')) (by rw [h]; rfl) rfl

/-- A `r1_D` outcome of `m` is the outcome of `liftE (run m)` (`withoutPreemption <| ExceptT.run m`). -/
theorem scb_E_run {ε α : Type} {m : NonDetE (State Unit) ε α} {σ : State Unit} {a : α} (h : r1_D m σ a) :
    scb_E (NonDetE.liftE (ExceptT.run m) : NonDetE (State Unit) Unit (Except ε α)) σ (Except.ok a) σ := by
  intro x
  constructor
  · intro hx
    obtain ⟨a', s', hm, e⟩ := liftE_mem hx
    have := (h _).1 hm
    obtain ⟨e1, e2⟩ := Prod.mk.inj this
    subst e1
    subst e2
    exact e
  · intro hx
    subst hx
    exact Fl4Proofs.P3.mem_bind_nd (m := ExceptT.run m) (f := fun a => NonDet.pure (Except.ok a)) ((h _).2 rfl) rfl

/-! ## The state after each step -/

/-- `stsAct` changes no object. -/
theorem scb_sts_kheap (σ : State Unit) (t : ObjRef) : (stsAct σ t).kheap = σ.kheap := by
  unfold stsAct; split <;> rfl

theorem scb_sts_cur (σ : State Unit) (t : ObjRef) : (stsAct σ t).curThread = σ.curThread := by
  unfold stsAct; split <;> rfl

/-- The root TCB while the invocation runs. -/
def scb_xr (x : Tcb) : Tcb := { x with tcbState := .restart }

/-- The root TCB after the reply (`badge := 0`, `mr0 := consumed`, message info `⟨len, 0, 0, 0⟩`). -/
def scb_x3 (x : Tcb) (ms : List Word) : Tcb :=
  setReg (withRegs (setReg (scb_xr x) badge_register 0) (mrRegs (setReg (scb_xr x) badge_register 0).tcbArch.tcbContext.userRegs ms))
    msg_info_register (messageInfoToData { miLength := natToLen (min 4 ms.length), miExtraCaps := 0, miCapsUnwrapped := 0, miLabel := 0 })

def scb_ms (c : SchedContext) : List Word := wordsFromTime (consVX c).1

def scb_sc (c : SchedContext) : SchedContext := scConsumedUpdate (fun _ => (consVX c).2) c

/-- After `setThreadState rT .restart`. -/
def scb_a (σ : State Unit) (x : Tcb) : State Unit := stsAct (updK σ rT.bv (.tcb (scb_xr x))) rT.bv

/-- After `returnConsumed rS`. -/
def scb_b (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : State Unit := updK (scb_a σ x) rS.bv (.schedContext (scb_sc c) n)

/-- After `replyFromKernel`. -/
def scb_c (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : State Unit :=
  updK (scb_b σ x c n) rT.bv (.tcb (scb_x3 x (scb_ms c)))

/-- **The outcome** of the whole body (after `setThreadState .running`). -/
def scb_out (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : State Unit :=
  stsAct (updK (scb_c σ x c n) rT.bv (.tcb { scb_x3 x (scb_ms c) with tcbState := .running })) rT.bv

theorem scb_a_kheap (σ : State Unit) (x : Tcb) : (scb_a σ x).kheap = Function.update σ.kheap rT.bv (some (.tcb (scb_xr x))) := by
  unfold scb_a; rw [scb_sts_kheap]; rfl

theorem scb_a_rT (σ : State Unit) (x : Tcb) : (scb_a σ x).kheap rT.bv = some (.tcb (scb_xr x)) := by
  rw [scb_a_kheap, Function.update_self]

theorem scb_a_rS (σ : State Unit) (x : Tcb) : (scb_a σ x).kheap rS.bv = σ.kheap rS.bv := by
  rw [scb_a_kheap, Function.update_of_ne (by decide)]

theorem scb_b_rT (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) :
    (scb_b σ x c n).kheap rT.bv = some (.tcb (scb_xr x)) := by
  unfold scb_b; rw [updK_kheap, Function.update_of_ne (by decide)]; exact scb_a_rT σ x

theorem scb_c_rT (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) :
    (scb_c σ x c n).kheap rT.bv = some (.tcb (scb_x3 x (scb_ms c))) := by
  unfold scb_c; rw [updK_kheap, Function.update_self]

/-! ## The monad steps -/

theorem scb_restart {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) :
    setThreadState (Z := Unit) rT.bv .restart σ = ({((), scb_a σ x)}, False) :=
  setThreadState_eq' hk .restart

theorem scb_updCons {σ : State Unit} {c : SchedContext} {n : Nat} (hs : σ.kheap rS.bv = some (.schedContext c n)) :
    schedContextUpdateConsumed (Z := Unit) rS.bv σ =
      ({((consVX c).1, updK σ rS.bv (.schedContext (scb_sc c) n))}, False) := by
  unfold schedContextUpdateConsumed
  rw [Notif.nd_bind_one (xsc_getScG hs)]
  simp only [nd_pure_bind']
  unfold scb_sc consVX
  by_cases h : maxTicksToUs ≤ c.scConsumed
  · simp only [if_pos h]
    rw [Notif.nd_bind_one (xsc_updScG hs _)]
    rfl
  · simp only [if_neg h]
    rw [Notif.nd_bind_one (xsc_updScG hs _)]
    rfl

theorem scb_consumed {σ : State Unit} {c : SchedContext} {n : Nat} (hs : σ.kheap rS.bv = some (.schedContext c n)) :
    returnConsumed (Z := Unit) rS.bv σ = ({(scb_ms c, updK σ rS.bv (.schedContext (scb_sc c) n))}, False) := by
  unfold returnConsumed
  rw [Notif.nd_bind_one (scb_updCons hs)]
  rfl

/-- `scb_reply` for any message-register list `ms` (Rule R, W26 S5). -/
theorem scb_replyG {σ : State Unit} {x : Tcb} (ms : List Word)
    (hk : σ.kheap rT.bv = some (.tcb (scb_xr x))) (hb : ipcBufOf true (scb_xr x) = none) :
    replyFromKernel (Z := Unit) rT.bv (0, ms) σ = ({((), updK σ rT.bv (.tcb (scb_x3 x (ms))))}, False) := by
  unfold replyFromKernel
  try dsimp only
  rw [Notif.nd_pure_bind', Notif.nd_bind_one (lookupIpcBuffer_eq hk true), hb]
  try dsimp only
  rw [Notif.nd_bind_one (asUser_setRegister_eq _ _ hk)]
  have hk1 : (updK σ rT.bv (.tcb (setReg (scb_xr x) badge_register 0))).kheap rT.bv =
      some (.tcb (setReg (scb_xr x) badge_register 0)) := by simp
  rw [Notif.nd_bind_one (setMrs_eqN hk1 (ms))]
  unfold setMessageInfo
  have hk2 : (mrStateN (updK σ rT.bv (.tcb (setReg (scb_xr x) badge_register 0))) rT.bv (setReg (scb_xr x) badge_register 0)
      (ms)).kheap rT.bv = some (.tcb (withRegs (setReg (scb_xr x) badge_register 0)
        (mrRegs (setReg (scb_xr x) badge_register 0).tcbArch.tcbContext.userRegs (ms)))) := by
    simp [mrStateN, updK]
  rw [asUser_setRegister_eq _ _ hk2]
  simp only [scb_x3, mrStateN, updK, Function.update_idem]

theorem scb_reply {σ : State Unit} {x : Tcb} {c : SchedContext}
    (hk : σ.kheap rT.bv = some (.tcb (scb_xr x))) (hb : ipcBufOf true (scb_xr x) = none) :
    replyFromKernel (Z := Unit) rT.bv (0, scb_ms c) σ = ({((), updK σ rT.bv (.tcb (scb_x3 x (scb_ms c))))}, False) :=
  scb_replyG (scb_ms c) hk hb

/-- The final block of `handleInvocation` at the restarted root thread, for any message-register list `ms` (Rule R, W26 S5). -/
theorem scb_finG {σ : State Unit} {x : Tcb} (ms : List Word)
    (hk : σ.kheap rT.bv = some (.tcb (scb_xr x))) (hb : ipcBufOf true (scb_xr x) = none) :
    (do
      let state ← getThreadState (Z := Unit) rT.bv
      match state with
      | .restart => do
        NonDet.when true (replyFromKernel rT.bv (0, ms))
        setThreadState rT.bv .running
      | _ => return () : SMonad Unit Unit) σ =
      ({((), stsAct (updK (updK σ rT.bv (.tcb (scb_x3 x (ms)))) rT.bv (.tcb { scb_x3 x (ms) with tcbState := .running })) rT.bv)}, False) := by
  unfold getThreadState
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  show (NonDet.when true (replyFromKernel rT.bv (0, ms)) >>= fun _ => setThreadState rT.bv .running) σ = _
  have hw : NonDet.when true (replyFromKernel (Z := Unit) rT.bv (0, ms)) = replyFromKernel rT.bv (0, ms) := by
    unfold NonDet.when; rw [if_pos rfl]
  rw [hw, Notif.nd_bind_one (scb_replyG ms hk hb)]
  have hk3 : (updK σ rT.bv (.tcb (scb_x3 x (ms)))).kheap rT.bv = some (.tcb (scb_x3 x (ms))) := by simp
  rw [setThreadState_eq' hk3]

/-- The final block of `handleInvocation` at the restarted root thread. -/
theorem scb_fin {σ : State Unit} {x : Tcb} {c : SchedContext}
    (hk : σ.kheap rT.bv = some (.tcb (scb_xr x))) (hb : ipcBufOf true (scb_xr x) = none) :
    (do
      let state ← getThreadState (Z := Unit) rT.bv
      match state with
      | .restart => do
        NonDet.when true (replyFromKernel rT.bv (0, scb_ms c))
        setThreadState rT.bv .running
      | _ => return () : SMonad Unit Unit) σ =
      ({((), stsAct (updK (updK σ rT.bv (.tcb (scb_x3 x (scb_ms c)))) rT.bv (.tcb { scb_x3 x (scb_ms c) with tcbState := .running })) rT.bv)}, False) :=
  scb_finG (scb_ms c) hk hb

/-! ## The relation between the worlds -/

theorem scb_upd_R {s t : State Unit} (h : cewx2_R s t) {p : ObjRef} (hp : p ≠ idT.bv) (o : KernelObject) :
    cewx2_R (updK s p o) (updK t p o) := by
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨a, r, ?_⟩
  show ({cewx2_Ψ a r s with kheap := Function.update (cewx2_Ψ a r s).kheap p (some o)} : State Unit) =
    cewx2_Ψ a r {s with kheap := Function.update s.kheap p (some o)}
  unfold cewx2_Ψ
  simp only [cewu_arch_upd_ne hp]

theorem scb_sts_R {s t : State Unit} (h : cewx2_R s t) (p : ObjRef) : cewx2_R (stsAct s p) (stsAct t p) := by
  have hs := cewx4_sched h p
  obtain ⟨a, r, rfl⟩ := h
  unfold stsAct
  have hc : (cewx2_Ψ a r s).curThread = s.curThread := rfl
  have ha : (cewx2_Ψ a r s).schedulerAction = s.schedulerAction := rfl
  rw [hc, ha, ← hs]
  split
  · exact ⟨a, r, rfl⟩
  · exact ⟨a, r, rfl⟩

theorem scb_R {s t : State Unit} (h : cewx2_R s t) (x : Tcb) (c : SchedContext) (n : Nat) :
    cewx2_R (scb_out s x c n) (scb_out t x c n) :=
  scb_sts_R (scb_upd_R (scb_upd_R (scb_upd_R (scb_sts_R (scb_upd_R h (by decide) _) _) (by decide) _) (by decide) _) (by decide) _) _

/-! ## The whole body -/

/-- **What the body needs of the state** (named fields; the two worlds both satisfy it). -/
structure ScbH (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : Prop where
  cur : σ.curThread = rT.bv
  tcb : σ.kheap rT.bv = some (.tcb x)
  ctab : x.tcbCtable = rootCnCap
  capReg : x.tcbArch.tcbContext.userRegs cap_register = scl_c
  msgReg : x.tcbArch.tcbContext.userRegs msg_info_register = scl_m
  buf0 : ipcBufOf false x = none
  buf1 : ipcBufOf true x = none
  slot : capOpt (σ.kheap rC.bv) [true] = some (.schedContextCap rS.bv 0)
  sc : σ.kheap rS.bv = some (.schedContext c n)

theorem scb_getMrs {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) :
    getMrs (Z := Unit) rT.bv none (dataToMessageInfo scl_m) σ = ({([], σ)}, False) := by
  unfold getMrs
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  simp only [nd_pure_bind', scl_info.2.1]
  rfl

/-- **`fl4HandleInvocationR` at the SC-cap `Call` has exactly one outcome**: `ok ()` at `scb_out σ x c n`. -/
theorem scb_run {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH σ x c n) :
    scb_E (fl4HandleInvocationR (Z := Unit) true true true true false (toBl scl_c)) σ () (scb_out σ x c n) := by
  unfold fl4HandleInvocationR
  refine scb_E_bind (a := σ.curThread) (scb_E_liftE (σ' := σ) rfl) ?_
  try dsimp only
  rw [h.cur]
  refine scb_E_bind (a := dataToMessageInfo scl_m) (scb_E_liftE (σ' := σ) ?_) ?_
  · rw [getMessageInfo_eq h.tcb, h.msgReg]
  try dsimp only
  unfold syscall
  refine scb_E_bind (a := Except.ok ((rC.bv, [true]), Cap.schedContextCap rS.bv 0, ([] : List (Cap × CslotPtr)), (none : Option ObjRef)))
    (scb_E_run ?_) ?_
  · refine r1_D_bind (a := (Cap.schedContextCap rS.bv 0, (rC.bv, [true]))) (scl_look_gen h.tcb h.ctab h.slot) ?_
    try dsimp only
    refine r1_D_bind (a := (none : Option ObjRef)) (r1_D_liftE fun y => ?_) ?_
    · rw [lookupIpcBuffer_eq h.tcb, h.buf0]; exact Set.mem_singleton_iff
    refine r1_D_bind (a := ([] : List (Cap × CslotPtr))) ?_ ?_
    · unfold lookupExtraCaps
      refine r1_D_bind (a := ([] : List CapRef)) (r1_D_liftE fun y => Iff.rfl) ?_
      exact fun _ => Iff.rfl
    · exact fun _ => Iff.rfl
  try dsimp only
  refine scb_E_bind (a := Except.ok (Fl4Invocation.invokeSchedContext (.invokeSchedContextConsumed rS.bv))) (scb_E_run ?_) ?_
  · refine r1_D_bind (a := ([] : List Word)) (r1_D_liftE fun y => ?_) ?_
    · rw [scb_getMrs h.tcb]; exact Set.mem_singleton_iff
    exact scl_decode_msg [] (toBl scl_c) _ _ _ σ
  try dsimp only
  refine scb_E_bind (a := ()) (scb_E_liftE (scb_restart h.tcb)) ?_
  refine scb_E_bind (a := scb_ms c) (?_ : scb_E (fl4PerformInvocation true true true
    (Fl4Invocation.invokeSchedContext (.invokeSchedContextConsumed rS.bv)) : PMonad Unit (List Data)) (scb_a σ x) (scb_ms c)
    (scb_b σ x c n)) ?_
  · exact scb_E_liftE (scb_consumed (by rw [scb_a_rS]; exact h.sc))
  exact scb_E_liftE (scb_fin (scb_b_rT σ x c n) h.buf1)

theorem scb_capReg {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH σ x c n) :
    getCapReg (Z := Unit) cap_register σ = ({(toBl scl_c, σ)}, False) := by
  unfold getCapReg
  rw [Notif.nd_bind_one (show (NonDet.gets fun s : State Unit => s.curThread : SMonad Unit ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)]
  show (asUser σ.curThread (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad Unit CapRef)) σ = _
  rw [h.cur, Notif.nd_bind_one (asUser_getRegister_eq h.tcb _), h.capReg]
  rfl

/-- **`SysCall` (`fl4HandleSyscall`) at the SC-cap state has exactly one outcome.** -/
theorem scb_sys {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH σ x c n) :
    scb_E (fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) σ () (scb_out σ x c n) := by
  unfold fl4HandleSyscall
  refine scb_E_bind (a := toBl scl_c) (scb_E_liftE (σ' := σ) (scb_capReg h)) ?_
  exact scb_run h

/-! ## The two worlds -/

theorem scb_sc0 (c m : Word) : (cwr_s0 c m).kheap rS.bv = some (.schedContext rootScV 0) := by
  rw [cwr_s0, rwSt_kheap, Function.update_of_ne (by decide), cwr_s1, rwSt_kheap, Function.update_of_ne (by decide), σ1_kheap]
  exact kh1_rS

theorem scb_H0 : ScbH (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0 :=
  { cur := rfl, tcb := cwr_hkr _ _, ctab := scl_ctable _ _, capReg := cwr_cap_reg _ _, msgReg := cwr_msg_reg _ _,
    buf0 := by simp [ipcBufOf, cwr_xr, cwr_x1, Notif.setReg, rootTcbV, idleTcbV, initArchTcb],
    buf1 := by simp [ipcBufOf, cwr_xr, cwr_x1, Notif.setReg, rootTcbV, idleTcbV, initArchTcb],
    slot := cwr_sc _ _, sc := scb_sc0 _ _ }

theorem scb_HH : ScbH (cwr_sh scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0 :=
  { cur := rfl, tcb := scl_hkH _ _, ctab := scl_ctable _ _, capReg := cwr_cap_reg _ _, msgReg := cwr_msg_reg _ _,
    buf0 := scb_H0.buf0, buf1 := scb_H0.buf1, slot := scl_scH _ _,
    sc := by rw [cwr_sh, rwSt_kheap, Function.update_of_ne (by decide)]; exact scb_sc0 _ _ }

/-- **Block B.** The SC-cap `Call` body has exactly one outcome in each world, and the two outcomes are lockstep-related
(`cewx2_R`): the reply (badge, message register 0 = the consumed time of the same SC, message info) is the same. -/
theorem scb_body :
    scb_E (fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) (cwr_s0 scl_c scl_m) ()
        (scb_out (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) ∧
      scb_E (fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) (cwr_sh scl_c scl_m) ()
        (scb_out (cwr_sh scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) ∧
      cewx2_R (scb_out (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0)
        (scb_out (cwr_sh scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) :=
  ⟨scb_sys scb_H0, scb_sys scb_HH, scb_R (cwr_R scl_c scl_m) _ _ _⟩

end

end Fl4Proofs.P4
