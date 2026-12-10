/-
P4 (DESIGN.md §9), x86_64 confidentiality **W26 Slot 5 (1/2): the body of `SysCall` with `TCBResume` on the root thread's own Thread cap** (`ConfEntryResumeBodyX`; prefix `res_`).
The root thread, which is running, resumes itself. `handleInvocation` first sets it to `Restart`; `restart` of a runnable thread is a no-op (`res_restart`); the performed invocation returns `[]`.
**The kernel writes a constant reply**: badge 0, no message registers, message info `⟨0, 0, 0, 0⟩` (`scb_finG []`, the Rule-R generalisation of the W22 `scb_fin`), then `.running`; the thread stays schedulable, so the scheduler action is unchanged.
`res_sys`: `fl4HandleSyscall true .sysCall` has exactly one outcome `ok ()` at `res_out σ x`. `res_body`: the `CwBody` instance (entry invariant `cewu_E` and the timer flag survive), so the W23 `SysCall` entry combinators apply.
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntrySuspEventX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- The message info word: label `TCBResume`, length 0, no extra caps. -/
def res_m : Word := 13#64 <<< 12

theorem res_lab : fl4_abi.label.TCBResume.bv = 13#64 := by
  unfold fl4_abi.label.TCBResume; rfl

theorem res_gen : genInvocationType (13#64) = .tcbResume := by
  have lab : invocationType (13#64) = .genInvocationLabel .tcbResume := by
    rw [← res_lab, Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
      show fl4_abi.label.TCBResume.val = 13 by simp [fl4_abi.label.TCBResume]]
    rfl
  unfold genInvocationType
  rw [lab]

theorem res_info : (dataToMessageInfo res_m).miLabel = 13#64 ∧
    (dataToMessageInfo res_m).miLength = 0 ∧ (dataToMessageInfo res_m).miExtraCaps = 0 := by
  unfold res_m
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem res_lab_ne : (dataToMessageInfo ((cwr_xr sus_c res_m).tcbArch.tcbContext.userRegs msg_info_register)).miLabel ≠
    (fl4_abi.label.TCBSetEPTRoot).bv := by
  rw [cwr_msg_reg, res_info.1]
  unfold fl4_abi.label.TCBSetEPTRoot; decide

def res_c64 : U64 := ⟨sus_c⟩
def res_m64 : U64 := ⟨res_m⟩

/-- **`fl4DecodeInvocation` at a Thread cap with label `TCBResume`** (not the first phase). -/
theorem res_decode (args : List Data) (cp : CapRef) (slot : CslotPtr) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef)
    (σ : State Unit) :
    r1_D (fl4DecodeInvocation (Z := Unit) false (dataToMessageInfo res_m).miLabel args cp slot (.threadCap rT.bv) ex buf) σ
      (Fl4Invocation.invokeTCB (.resume rT.bv)) := by
  rw [res_info.1]
  unfold fl4DecodeInvocation
  simp only [Bool.false_eq_true, ite_false]
  unfold fl4DecodeTcbInvocation
  rw [ite_eq_right (by rw [res_gen]; decide)]
  have hx : fl4TcbExtLabelOf (13#64) = none := by
    unfold fl4TcbExtLabelOf
    rw [ite_eq_right (by rw [res_gen]; decide)]
  rw [hx]
  unfold NonDetE.liftME
  refine r1_D_bind (a := TcbInvocation.resume rT.bv) ?_ (fun _ => Iff.rfl)
  unfold decodeTcbInvocation
  simp only [res_gen]
  exact r1_D_pure _ _

/-- **`restart` of a thread already in `Restart` is a no-op** (it is runnable). -/
theorem res_restart {τ : State Unit} {x : Tcb} (h : τ.kheap rT.bv = some (.tcb (scb_xr x))) :
    restart (Z := Unit) rT.bv τ = ({((), τ)}, False) := by
  have hgs : getThreadState (Z := Unit) rT.bv τ = ({(ThreadState.restart, τ)}, False) := by
    unfold getThreadState; rw [threadGet_eq _ h]; rfl
  unfold restart
  rw [Notif.nd_bind_one hgs]
  unfold getTcbObjRef
  rw [Notif.nd_bind_one (threadGet_eq _ h)]
  unfold NonDet.when
  rw [ite_eq_right (fun c => c.1 (by decide))]
  rfl

/-- **What the body needs of the state.** -/
structure ResH (σ : State Unit) (x : Tcb) : Prop where
  cur : σ.curThread = rT.bv
  tcb : σ.kheap rT.bv = some (.tcb x)
  ctab : x.tcbCtable = rootCnCap
  capReg : x.tcbArch.tcbContext.userRegs cap_register = sus_c
  msgReg : x.tcbArch.tcbContext.userRegs msg_info_register = res_m
  buf0 : ipcBufOf false x = none
  buf1 : ipcBufOf true x = none
  slot : capOpt (σ.kheap rC.bv) [false] = some (.threadCap rT.bv)
  sc : σ.kheap rS.bv = some (.schedContext rootScV 0)

theorem res_getMrs {σ : State Unit} {x : Tcb} (hk : σ.kheap rT.bv = some (.tcb x)) :
    getMrs (Z := Unit) rT.bv none (dataToMessageInfo res_m) σ = ({([], σ)}, False) := by
  unfold getMrs
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  simp only [nd_pure_bind', res_info.2.1]
  rfl

/-- **The outcome**: `setThreadState .restart`, the constant reply, `setThreadState .running`. -/
def res_out (σ : State Unit) (x : Tcb) : State Unit :=
  stsAct (updK (updK (scb_a σ x) rT.bv (.tcb (scb_x3 x []))) rT.bv (.tcb { scb_x3 x [] with tcbState := .running })) rT.bv

/-- **`fl4HandleInvocationR` at the self-`Resume`** has exactly one outcome. -/
theorem res_run {σ : State Unit} {x : Tcb} (h : ResH σ x) :
    scb_E (fl4HandleInvocationR (Z := Unit) true true true true false (toBl sus_c)) σ () (res_out σ x) := by
  unfold fl4HandleInvocationR
  refine scb_E_bind (a := σ.curThread) (scb_E_liftE (σ' := σ) rfl) ?_
  try dsimp only
  rw [h.cur]
  refine scb_E_bind (a := dataToMessageInfo res_m) (scb_E_liftE (σ' := σ) ?_) ?_
  · rw [getMessageInfo_eq h.tcb, h.msgReg]
  unfold syscall
  refine scb_E_bind (a := Except.ok ((rC.bv, [false]), Cap.threadCap rT.bv, ([] : List (Cap × CslotPtr)), (none : Option ObjRef)))
    (scb_E_run ?_) ?_
  · refine r1_D_bind (a := (Cap.threadCap rT.bv, (rC.bv, [false]))) (sus_look_gen h.tcb h.ctab h.slot) ?_
    try dsimp only
    refine r1_D_bind (a := (none : Option ObjRef)) (r1_D_liftE fun y => ?_) ?_
    · rw [lookupIpcBuffer_eq h.tcb, h.buf0]; exact Set.mem_singleton_iff
    refine r1_D_bind (a := ([] : List (Cap × CslotPtr))) ?_ ?_
    · unfold lookupExtraCaps
      refine r1_D_bind (a := ([] : List CapRef)) (r1_D_liftE fun y => Iff.rfl) ?_
      exact fun _ => Iff.rfl
    · exact fun _ => Iff.rfl
  try dsimp only
  refine scb_E_bind (a := Except.ok (Fl4Invocation.invokeTCB (.resume rT.bv))) (scb_E_run ?_) ?_
  · refine r1_D_bind (a := ([] : List Word)) (r1_D_liftE fun y => ?_) ?_
    · rw [res_getMrs h.tcb]; exact Set.mem_singleton_iff
    exact res_decode [] (toBl sus_c) _ _ _ σ
  try dsimp only
  refine scb_E_bind (a := ()) (scb_E_liftE (scb_restart h.tcb)) ?_
  refine scb_E_bind (a := ([] : List Data)) (?_ : scb_E (fl4PerformInvocation true true true
    (Fl4Invocation.invokeTCB (.resume rT.bv)) : PMonad Unit (List Data)) (scb_a σ x) [] (scb_a σ x)) ?_
  · refine scb_E_liftE ?_
    rw [Notif.nd_bind_one (res_restart (scb_a_rT σ x))]
    rfl
  exact scb_E_liftE (scb_finG [] (scb_a_rT σ x) h.buf1)

theorem res_sys {σ : State Unit} {x : Tcb} (h : ResH σ x) :
    scb_E (fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) σ () (res_out σ x) := by
  unfold fl4HandleSyscall
  have hc : getCapReg (Z := Unit) cap_register σ = ({(toBl sus_c, σ)}, False) := by
    unfold getCapReg
    rw [Notif.nd_bind_one (show (NonDet.gets fun s : State Unit => s.curThread : SMonad Unit ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)]
    show (asUser σ.curThread (getRegister cap_register) >>= fun y => (pure (dataToCptr y) : SMonad Unit CapRef)) σ = _
    rw [h.cur, Notif.nd_bind_one (asUser_getRegister_eq h.tcb _), h.capReg]
    rfl
  refine scb_E_bind (a := toBl sus_c) (scb_E_liftE (σ' := σ) hc) ?_
  exact res_run h

/-! ## The outcome keeps the entry invariant and the timer flag -/

/-- The root TCB at the end. -/
def res_x4 (x : Tcb) : Tcb := { scb_x3 x [] with tcbState := .running }

/-- **With the root thread schedulable, the two `stsAct`s are the identity and the outcome is one object write.** -/
theorem res_out_eq {σ : State Unit} {x : Tcb} (hE : cewu_E σ) (h : ResH σ x) (hsc : x.tcbSchedContext = some rS.bv) :
    res_out σ x = { σ with kheap := Function.update σ.kheap rT.bv (some (.tcb (res_x4 x))) } := by
  have hrq : σ.releaseQueue = [] := hE.K.2.1
  have h1 : schedulable rT.bv (updK σ rT.bv (.tcb (scb_xr x))) = true :=
    schedulable_of (x := scb_xr x) (y := rootScV) (n := 0) (scp := rS.bv) (by simp) hsc rfl
      (by rw [updK_kheap, Function.update_of_ne (by decide)]; exact h.sc) (by decide) (by simp [updK, hrq])
  have h2 : schedulable rT.bv (updK (updK (scb_a σ x) rT.bv (.tcb (scb_x3 x []))) rT.bv (.tcb { scb_x3 x [] with tcbState := .running })) = true :=
    schedulable_of (x := { scb_x3 x [] with tcbState := .running }) (y := rootScV) (n := 0) (scp := rS.bv) (by simp) hsc rfl
      (by have hne : rS.bv ≠ rT.bv := by decide
          simp [scb_a, updK, scb_sts_kheap, Function.update_of_ne hne, h.sc]) (by decide) (by simp [scb_a, updK, hrq, sce_sts_rq])
  unfold res_out
  rw [sce_sts_id h2]
  unfold scb_a
  rw [sce_sts_id h1]
  refine congrArg (fun k => ({ σ with kheap := k } : State Unit)) ?_
  funext q
  simp only [updK, Function.update_apply, res_x4]
  split_ifs <;> first | rfl | (subst_vars; simp_all) | simp_all

/-- **The entry invariant `cewu_E` survives the body.** -/
theorem res_E {σ : State Unit} {x : Tcb} (hE : cewu_E σ) (h : ResH σ x) (hsc : x.tcbSchedContext = some rS.bv) :
    cewu_E (res_out σ x) := by
  rw [res_out_eq hE h hsc]
  obtain ⟨a1, a2, a3, a4, tc, hk, hy, hs⟩ := hE.K
  have hcur := hE.cur
  have hxt : tc = x := by
    rw [hcur] at hk
    exact KernelObject.tcb.inj (Option.some.inj (hk.symm.trans h.tcb))
  subst hxt
  have kT : (Function.update σ.kheap rT.bv (some (.tcb (res_x4 tc)))) rT.bv = some (.tcb (res_x4 tc)) := Function.update_self ..
  have kN : ∀ q, q ≠ rT.bv → (Function.update σ.kheap rT.bv (some (.tcb (res_x4 tc)))) q = σ.kheap q := fun q h1 =>
    Function.update_of_ne h1 _ _
  refine
    { K := ⟨a1, a2, a3, ?_, res_x4 tc, ?_, hy, rfl⟩ -- audit:anon-ok
      dt := hE.dt
      rqs := hE.rqs
      idle := hE.idle
      cur := hE.cur
      itcb := ?_
      csc := ?_
      ne := hE.ne
      root := ?_ }
  · intro q tc' hq
    dsimp only at hq
    by_cases e1 : q = rT.bv
    · rw [e1, kT] at hq
      have := KernelObject.tcb.inj (Option.some.inj hq)
      rw [← this]
      exact a4 rT.bv tc (by rw [← hcur]; exact hk)
    · rw [kN q e1] at hq; exact a4 q tc' hq
  · dsimp only
    rw [hcur]; exact kT
  · obtain ⟨itc, hit, i1, i2, i3, i4⟩ := hE.itcb
    refine ⟨itc, ?_, i1, i2, i3, i4⟩ -- audit:anon-ok
    dsimp only
    rw [kN idT.bv (by decide)]; exact hit
  · obtain ⟨sc, n', hsc'⟩ := hE.csc
    have e2 : σ.curSc ≠ rT.bv := fun e3 => by rw [e3, h.tcb] at hsc'; cases hsc'
    exact ⟨sc, n', by dsimp only; rw [kN _ e2]; exact hsc'⟩
  · obtain ⟨tc2, hk2, hfh⟩ := hE.root
    have : tc2 = tc := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans h.tcb))
    subst this
    exact ⟨res_x4 tc2, kT, hfh⟩

theorem res_R {s t : State Unit} (h : cewx2_R s t) (x : Tcb) : cewx2_R (res_out s x) (res_out t x) :=
  scb_sts_R (scb_upd_R (scb_upd_R (scb_sts_R (scb_upd_R h (by decide) _) _) (by decide) _) (by decide) _) _

/-! ## The invariant along the entry, and the two worlds -/

/-- **The root TCB of the two worlds after the entry's `FaultIP` write.** -/
def res_xF : Tcb :=
  { cwr_xr sus_c res_m with tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet (cwr_xr sus_c res_m).tcbArch)) (cwr_xr sus_c res_m).tcbArch }

theorem res_J_kc {σ σ' : State Unit} {x : Tcb} (h : ResH σ x) (hk : σ'.kheap = σ.kheap) (hc : σ'.curThread = σ.curThread) :
    ResH σ' x :=
  { cur := by rw [hc]; exact h.cur
    tcb := by rw [hk]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    buf1 := h.buf1
    slot := by rw [hk]; exact h.slot
    sc := by rw [hk]; exact h.sc }

theorem res_J_R {s t : State Unit} {x : Tcb} (hR : cewx2_R s t) (h : ResH s x) : ResH t x :=
  { cur := by obtain ⟨a, r, rfl⟩ := hR; exact h.cur
    tcb := by rw [cewxc_kh_ne hR (by decide)]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    buf1 := h.buf1
    slot := by rw [cewxc_kh_ne hR (by decide)]; exact h.slot
    sc := by rw [cewxc_kh_ne hR (by decide)]; exact h.sc }

theorem res_J_ts (hnd : numDomains = 1) {s : State Unit} {x : Tcb} (h : ResH s x) :
    ∀ y ∈ (updateTimeStamp s).1, ResH y.2 x := by
  intro y hy
  obtain ⟨ms, c', k, e⟩ := cewu_ts_out hnd s y hy
  rw [e]
  exact res_J_kc h rfl rfl

/-- **`ResH` at every outcome of the `FaultIP` write.** -/
theorem res_J_fip {s : State Unit} (h : ResH s (cwr_xr sus_c res_m)) :
    ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ResH w.2 res_xF := by
  intro w hw
  have hk : s.kheap s.curThread = some (.tcb (cwr_xr sus_c res_m)) := by rw [h.cur]; exact h.tcb
  have ew := cewk_fip_out hk w hw
  have hn1 : cap_register ≠ faultRegister := by decide
  have hn2 : msg_info_register ≠ faultRegister := by decide
  have hT : Function.update s.kheap s.curThread (some (.tcb res_xF)) rT.bv = some (.tcb res_xF) := by
    rw [h.cur, Function.update_self]
  rw [ew]
  refine { cur := h.cur, tcb := hT, ctab := h.ctab, capReg := ?_, msgReg := ?_, buf0 := h.buf0, buf1 := h.buf1, slot := ?_, sc := ?_ }
  · simpa [res_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn1] using h.capReg
  · simpa [res_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn2] using h.msgReg
  · show capOpt (Function.update s.kheap s.curThread _ rC.bv) [false] = _
    rw [h.cur, Function.update_of_ne (by decide)]; exact h.slot
  · show Function.update s.kheap s.curThread _ rS.bv = _
    rw [h.cur, Function.update_of_ne (by decide)]; exact h.sc

theorem res_H0 : ResH (cwr_sf sus_c res_m) (cwr_xr sus_c res_m) :=
  { cur := rfl, tcb := cwr_hkr _ _, ctab := rfl, capReg := cwr_cap_reg _ _, msgReg := cwr_msg_reg _ _,
    buf0 := by simp [ipcBufOf, cwr_xr, cwr_x1, Notif.setReg, rootTcbV, idleTcbV, initArchTcb],
    buf1 := by simp [ipcBufOf, cwr_xr, cwr_x1, Notif.setReg, rootTcbV, idleTcbV, initArchTcb],
    slot := cwr_thr sus_c res_m, sc := scb_sc0 sus_c res_m }

theorem res_body (hnd : numDomains = 1) : CwBody (fun σ => ResH σ res_xF) (fun σ => res_out σ res_xF) :=
  { res := fun σ h y hy => (res_sys h y).1 hy
    jR := fun hR h => res_J_R hR h
    jts := fun σ h x hx => res_J_ts hnd h x hx
    bR := fun hR h => res_R hR _
    bE := fun σ hE h => res_E hE h rfl
    bF := fun σ hE h => by rw [res_out_eq hE h rfl] }

end

end Fl4Proofs.P4
