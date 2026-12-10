/-
P4 (DESIGN.md §9), x86_64 confidentiality **W26 Slot 5 (3/3): the closed non-interference theorems for `SysSend` and `SysNBSend` on the root's SC cap with `SchedContextConsumed`** (`ConfEntryScCapSendClosedX`; prefix `scn_`).

**Scope.** At the flag-set pair `cwr_sf scl_c scl_m` / `cwr_shf scl_c scl_m` the performed invocation is `returnConsumed` on the root's scheduling context: **the SC's `scConsumed` is updated** (the consumed time is read and cleared), exactly as in the W23 `Call` theorem.
**The kernel writes no reply** (`calling = false`: `replyFromKernel` is not run, so the returned consumed time is discarded and no register of the caller changes); the thread goes `Restart` → `Running` and stays schedulable, so the tail is the W23 `cewx4_K` one.
The `SysCall` entry combinators (`CwBody`, `cwx_*`, `cwp_*`) were generalised in place over the syscall (Rule R: `CwBodyG c`, `cwx_*G`, `cwp_*G`); every original declaration keeps its statement and is a one-line corollary. `scb_run`'s send-side analogue is `scn_run` (any `blocking`; `calling`, `canDonate` false).
The `'` versions also pin the budget branch. Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (the Rust runs) and the clock premise `hSuf`. No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryResumeClosedX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The root TCB at the end: `Running`, no register written. -/
def scn_x4 (x : Tcb) : Tcb := { scb_xr x with tcbState := .running }

/-- **The outcome** of the send-side body: `setThreadState .restart`, `returnConsumed rS`, `setThreadState .running`. -/
def scn_out (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : State Unit :=
  stsAct (updK (scb_b σ x c n) rT.bv (.tcb (scn_x4 x))) rT.bv

/-- The final block of `handleInvocation` with `calling = false`: no reply, `Running`. -/
theorem scn_fin {σ : State Unit} {x : Tcb} (ms : List Word) (hk : σ.kheap rT.bv = some (.tcb (scb_xr x))) :
    (do
      let state ← getThreadState (Z := Unit) rT.bv
      match state with
      | .restart => do
        NonDet.when false (replyFromKernel rT.bv (0, ms))
        setThreadState rT.bv .running
      | _ => return () : SMonad Unit Unit) σ =
      ({((), stsAct (updK σ rT.bv (.tcb (scn_x4 x))) rT.bv)}, False) := by
  unfold getThreadState
  rw [Notif.nd_bind_one (threadGet_eq _ hk)]
  show (NonDet.when false (replyFromKernel rT.bv (0, ms)) >>= fun _ => setThreadState rT.bv .running) σ = _
  have hw : NonDet.when false (replyFromKernel (Z := Unit) rT.bv (0, ms)) = pure () := by
    unfold NonDet.when; rw [if_neg Bool.false_ne_true]; rfl
  rw [hw, Notif.nd_pure_bind', setThreadState_eq' hk]
  rfl

/-- **`fl4HandleInvocationR` at the SC-cap send** (`calling = false`, `canDonate = false`, any `blocking`): exactly one outcome. -/
theorem scn_run (bl : Bool) {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (h : ScbH σ x c n) :
    scb_E (fl4HandleInvocationR (Z := Unit) true false bl false false (toBl scl_c)) σ () (scn_out σ x c n) := by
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
  refine scb_E_bind (a := scb_ms c) (?_ : scb_E (fl4PerformInvocation bl false false
    (Fl4Invocation.invokeSchedContext (.invokeSchedContextConsumed rS.bv)) : PMonad Unit (List Data)) (scb_a σ x) (scb_ms c)
    (scb_b σ x c n)) ?_
  · exact scb_E_liftE (scb_consumed (by rw [scb_a_rS]; exact h.sc))
  exact scb_E_liftE (scn_fin (scb_ms c) (scb_b_rT σ x c n))

/-- **`SysSend` / `SysNBSend` at the SC-cap state has exactly one outcome.** -/
theorem scn_sys (c : Syscall) (hc : c = .sysSend ∨ c = .sysNBSend) {σ : State Unit} {x : Tcb} {cc : SchedContext} {n : Nat}
    (h : ScbH σ x cc n) :
    scb_E (fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) σ () (scn_out σ x cc n) := by
  rcases hc with rfl | rfl <;>
    (unfold fl4HandleSyscall
     refine scb_E_bind (a := toBl scl_c) (scb_E_liftE (σ' := σ) (scb_capReg h)) ?_
     exact scn_run _ h)

theorem scn_R {s t : State Unit} (h : cewx2_R s t) (x : Tcb) (c : SchedContext) (n : Nat) :
    cewx2_R (scn_out s x c n) (scn_out t x c n) :=
  scb_sts_R (scb_upd_R (scb_upd_R (scb_sts_R (scb_upd_R h (by decide) _) _) (by decide) _) (by decide) _) _

/-- **With the root thread schedulable, the outcome is two object writes.** -/
theorem scn_out_eq {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (hE : cewu_E σ) (h : ScbH σ x c n)
    (hsc : x.tcbSchedContext = some rS.bv) (hact : scActive c = true) :
    scn_out σ x c n = { σ with kheap := (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n)))
      rT.bv (some (.tcb (scn_x4 x)))) } := by
  have hrq : σ.releaseQueue = [] := hE.K.2.1
  have h1 : schedulable rT.bv (updK σ rT.bv (.tcb (scb_xr x))) = true :=
    schedulable_of (x := scb_xr x) (y := c) (n := n) (scp := rS.bv) (by simp) hsc rfl
      (by rw [updK_kheap, Function.update_of_ne (by decide)]; exact h.sc) hact (by simp [updK, hrq])
  have h2 : schedulable rT.bv (updK (scb_b σ x c n) rT.bv (.tcb (scn_x4 x))) = true :=
    schedulable_of (x := scn_x4 x) (y := scb_sc c) (n := n) (scp := rS.bv) (by simp) hsc rfl
      (by have hne : rS.bv ≠ rT.bv := by decide
          simp [scb_b, scb_a, updK, scb_sts_kheap, Function.update_of_ne hne]) hact (by simp [scb_b, scb_a, updK, hrq, sce_sts_rq])
  unfold scn_out
  rw [sce_sts_id h2]
  unfold scb_b scb_a
  rw [sce_sts_id h1]
  refine congrArg (fun k => ({ σ with kheap := k } : State Unit)) ?_
  funext q
  simp only [updK, Function.update_apply, scn_x4]
  split_ifs <;> first | rfl | (subst_vars; simp_all) | simp_all

/-- **The entry invariant `cewu_E` survives the whole body** (root thread schedulable). -/
theorem scn_E {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (hE : cewu_E σ) (h : ScbH σ x c n)
    (hsc : x.tcbSchedContext = some rS.bv) (hact : scActive c = true) : cewu_E (scn_out σ x c n) := by
  rw [scn_out_eq hE h hsc hact]
  obtain ⟨a1, a2, a3, a4, tc, hk, hy, hs⟩ := hE.K
  have hcur := hE.cur
  have hxt : tc = x := by
    rw [hcur] at hk
    exact KernelObject.tcb.inj (Option.some.inj (hk.symm.trans h.tcb))
  subst hxt
  have kT : (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (scn_x4 tc)))) rT.bv = some (.tcb (scn_x4 tc)) := Function.update_self ..
  have kS : (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (scn_x4 tc)))) rS.bv = some (.schedContext (scb_sc c) n) := by
    rw [Function.update_of_ne (by decide)]; exact Function.update_self ..
  have kN : ∀ q, q ≠ rT.bv → q ≠ rS.bv → (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (scn_x4 tc)))) q = σ.kheap q := by
    intro q h1 h2
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  refine
    { K := ⟨a1, a2, a3, ?_, scn_x4 tc, ?_, hy, rfl⟩ -- audit:anon-ok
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
    · by_cases e2 : q = rS.bv
      · rw [e2, kS] at hq; cases hq
      · rw [kN q e1 e2] at hq; exact a4 q tc' hq
  · dsimp only
    rw [hcur]; exact kT
  · obtain ⟨itc, hit, i1, i2, i3, i4⟩ := hE.itcb
    refine ⟨itc, ?_, i1, i2, i3, i4⟩ -- audit:anon-ok
    dsimp only
    rw [kN idT.bv (by decide) (by decide)]; exact hit
  · obtain ⟨sc, n', hsc'⟩ := hE.csc
    by_cases e : σ.curSc = rS.bv
    · exact ⟨scb_sc c, n, by dsimp only; rw [e]; exact kS⟩
    · have e2 : σ.curSc ≠ rT.bv := fun e3 => by rw [e3, h.tcb] at hsc'; cases hsc'
      exact ⟨sc, n', by dsimp only; rw [kN _ e2 e]; exact hsc'⟩
  · obtain ⟨tc2, hk2, hfh⟩ := hE.root
    have : tc2 = tc := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans h.tcb))
    subst this
    exact ⟨scn_x4 tc2, kT, hfh⟩

theorem scn_body (c : Syscall) (hc : c = .sysSend ∨ c = .sysNBSend) (hnd : numDomains = 1) :
    CwBodyG c (fun σ => ScbH σ cwr_xF rootScV 0) (fun σ => scn_out σ cwr_xF rootScV 0) :=
  { res := fun σ h y hy => (scn_sys c hc h y).1 hy
    jR := fun hR h => cwr_J_R hR h
    jts := fun σ h x hx => cwr_J_ts hnd h x hx
    bR := fun hR h => scn_R hR _ _ _
    bE := fun σ hE h => scn_E hE h cwr_sc_hsc cwr_sc_act
    bF := fun σ hE h => by rw [scn_out_eq hE h cwr_sc_hsc cwr_sc_act] }

/-- The shared statement of the two theorems. -/
def ScSendClosed (n : I64) (c : Syscall) : Prop :=
  (PasRefined aagWX (liftX (cwr_sf scl_c scl_m) xExt) ∧ PasRefined aagWX (liftX (cwr_shf scl_c scl_m) xExt) ∧
      ReadsEquivX aagWX (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      cwr_whf scl_c64 scl_m64 ≠ cwr_wf scl_c64 scl_m64) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 (cwr_wf scl_c64 scl_m64) (cwr_sf scl_c scl_m).machineState n = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 (cwr_whf scl_c64 scl_m64) (cwr_shf scl_c scl_m).machineState n = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf scl_c scl_m)).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_shf scl_c scl_m)).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf scl_c scl_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_shf scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt))

theorem scn_closedG (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (n : I64) (c : Syscall) (hc : c = .sysSend ∨ c = .sysNBSend) (hnat : NativeSys n c)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ScSendClosed n c ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf scl_c scl_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (scn_out x1.2 cwr_xF rootScV 0)).1) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_sf scl_c64 scl_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_s scl_c scl_m)
    (x := cwr_xr scl_c scl_m) (cwr_hkr scl_c scl_m) rfl scl_lab_ne _ _ hnat (cwr_hfl_s scl_c64 scl_m64)
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_hf scl_c64 scl_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_h scl_c scl_m)
    (x := cwr_xr scl_c scl_m) (scl_hkH scl_c scl_m) rfl scl_lab_ne _ _ hnat (cwr_hfl_h scl_c64 scl_m64)
  exact ⟨⟨cwr_inf scl_c scl_m |> fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cwr_wfne scl_c64 scl_m64⟩,
    ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩,
    cwx_pair_allG hnd (scn_body c hc hnd) (cwr_Rf scl_c scl_m) (cwr_E scl_c scl_m) rfl hSuf (fun _ hw => cwr_J_fip cwr_H0 _ hw)⟩,
    cwp_entryG hnd (scn_body c hc hnd) (cwr_E scl_c scl_m) hSuf (fun _ hw => cwr_J_fip cwr_H0 _ hw)⟩

/-- **`SysSend` (blocking) on the root's SC cap with `SchedContextConsumed` at the flag-set pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring: the SC's consumed time is updated, **the kernel writes no reply**). -/
theorem witPair_scConsumed_send_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ScSendClosed fl4_abi.syscall.SysSend .sysSend :=
  (scn_closedG O hFpu hFW hCfg _ _ (Or.inl rfl) (Or.inl ⟨false, true, false, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hSuf).1

/-- `witPair_scConsumed_send_closed_x` with the budget branch pinned. -/
theorem witPair_scConsumed_send_closed_x' (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    type_of% (witPair_scConsumed_send_closed_x O hFpu hFW hCfg hSuf) ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend (cwr_sf scl_c scl_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (scn_out x1.2 cwr_xF rootScV 0)).1) :=
  scn_closedG O hFpu hFW hCfg _ _ (Or.inl rfl) (Or.inl ⟨false, true, false, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hSuf

/-- **`SysNBSend` on the root's SC cap with `SchedContextConsumed` at the flag-set pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring: the SC's consumed time is updated, **the kernel writes no reply**). -/
theorem witPair_scConsumed_nbsend_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ScSendClosed fl4_abi.syscall.SysNBSend .sysNBSend :=
  (scn_closedG O hFpu hFW hCfg _ _ (Or.inr rfl) (Or.inl ⟨false, false, false, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl⟩) hSuf).1

/-- `witPair_scConsumed_nbsend_closed_x` with the budget branch pinned. -/
theorem witPair_scConsumed_nbsend_closed_x' (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    type_of% (witPair_scConsumed_nbsend_closed_x O hFpu hFW hCfg hSuf) ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend (cwr_sf scl_c scl_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (scn_out x1.2 cwr_xF rootScV 0)).1) :=
  scn_closedG O hFpu hFW hCfg _ _ (Or.inr rfl) (Or.inl ⟨false, false, false, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl⟩) hSuf

end

end Fl4Proofs.P4
