/-
P3 (aarch64, A64 P6 guest-A, A1d): **`FinishVcpuReadyA` from the record**.

`JStage3A.finishVcpuReadyA`: at a record state `J` whose current thread is `y` (the post-activation state of the guest
resume), the four fields of `FinishVcpuReadyA` (the S4 guest inputs of `ScheduleFinishInputsA.guest`) are derived, none is
a new premise:

* `links`: `JStage3A.toVcpuCoreA` (the `VcpuCoreA` of `JointA`);
* `pc`: the record's TCB register relation (`TcbRelE.regs`) at the current thread, as `JStage3A.finishInputsA` does for
  `FAULT_IP`;
* `notification`: the bound-notification projection (`TcbRelE.bound`, `J.ntfn`, `J.ipcHeapCov` and `bxi.bnd`), as
  `vcpu_check_running_vm_stage3A` derives `hNtfn`;
* `complete`: `ntfn_set_idle_stage3A` (the record after the idle write of the consumed notification) followed by
  `vcpu_complete_run_stage3A`. `VcpuXferStateA` is not needed (it needs the global `FrameMemRelA` that the record does
  not carry): the hook is discharged at `JStage3A` like label 69's `vcpu.check`.

Named premises: [P] `VcpuPlatAgreeA`, `VcpuArchKeepsA`, `VcpuVmRootA` (as `vcpu_check_running_vm_stage3A`). The record must be
at a state without a pending `switchThread` (`hNoSw`, the shape of every post-activation state).
New module.
-/
import Fl4ProofsA64.P3.Stage3T3ArmsVcpuRunA
import Fl4ProofsA64.P3.Stage3KEntryActA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

section
variable {ar : machine.Arch A} {nA : U64}

/-- A bound notification of the current thread is a record notification. -/
theorem JStage3A.boundNtfnMemA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) {nf : U64}
    (hnf : L.mem s (boundA (L.curW s)) = nf) (hnf0 : nf ≠ 0#u64) : nf ∈ N := by
  subst hnf
  have ht := J.yieldQueueA.sched.curT
  exact J.ipcHeapCov.ntfn _ (J.sys.ent.bxi.2.2.1.2.2.bnd (L.curW s) (J.tcbs.symm ▸ ht) hnf0)

/-- `FinishVcpuReadyA.pc` from the record. -/
theorem JStage3A.finishPcA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {y : Tcb} (hy : σ.kheap σ.curThread = some (.tcb y)) :
    (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)).bv = y.tcbArch.tcbContext.userRegs .nextIP := by
  have H0 := J.yieldQueueA
  obtain ⟨x, hx, R⟩ := J.ep.tcb (L.curW s) H0.sched.curT
  have hk : σ.kheap σ.curThread = some (.tcb x) := by rw [H0.sched.sch.curThread]; exact hx
  have e := hk.symm.trans hy
  cases e
  have r := R.regs .nextIP
  have e : regIdxA .nextIP = layout.reg.NEXT_IP := by
    apply UScalar.eq_of_val_eq; rw [Fl4ProofsA64.P0.Consts.layout.reg.NEXT_IP.val_eq]; rfl
  rw [e] at r
  exact r

/-- `FinishVcpuReadyA.notification` from the record. -/
theorem JStage3A.finishNtfnA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {y : Tcb} (hy : σ.kheap σ.curThread = some (.tcb y)) :
    FinishNotificationA (st := st) s σ (L.curW s) y := by
  have H0 := J.yieldQueueA
  obtain ⟨x, hx, R⟩ := J.ep.tcb (L.curW s) H0.sched.curT
  have hk : σ.kheap σ.curThread = some (.tcb x) := by rw [H0.sched.sch.curThread]; exact hx
  have e := hk.symm.trans hy
  cases e
  refine ⟨R.bound, ?_⟩
  intro nf hnf hnf0
  have hnfN := J.boundNtfnMemA hnf hnf0
  obtain ⟨ntfn, hkn, hnr⟩ := J.ntfn.ntfn nf hnfN
  refine ⟨ntfn, hkn, ?_⟩
  have hst0 := hnr.obj
  cases hno : ntfn.ntfnObj with
  | idleNtfn =>
    rw [hno] at hst0
    dsimp only
    rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; decide
  | waitingNtfn q =>
    rw [hno] at hst0
    dsimp only
    rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; decide
  | activeNtfn b =>
    rw [hno] at hst0
    dsimp only
    refine ⟨?_, hst0.2.2⟩
    rw [epState_eq, hst0.1]; unfold obj.NTFN_ACTIVE; rfl

/-- `FinishVcpuReadyA.complete` from the record (the consumed notification's idle write, then `complete_run`). -/
theorem JStage3A.finishCompleteA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR) :
    ∀ nf ntfn badge s', nf ≠ 0#u64 → L.mem s (boundA (L.curW s)) = nf →
      σ.kheap (specPtr nf) = some (.notification ntfn) → ntfn.ntfnObj = .activeNtfn badge.bv →
      obj.Ntfn.set_state st nf s obj.NTFN_IDLE = ok s' →
      S4FinishHookA (st := st) ar s' a (updKSc σ (specPtr nf) (.notification {ntfn with ntfnObj := .idleNtfn}))
        (L.curW s) badge (fun r τ => YieldQueueRelA (st := st) Z m κ r.1 τ) := by
  intro nf ntfn badge s' hnf0 hnfb hkn hact hset
  have ht := J.yieldQueueA.sched.curT
  have hnfN := J.boundNtfnMemA hnfb hnf0
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hVcP := J.vcPlacedA W
  obtain ⟨J1, hNoSw1, -, osk1⟩ := ntfn_set_idle_stage3A J hNoSw J.vcpuRec6A hVcP hnfN hkn hact
  have hs' : s' = L.wr s (epTSA nf) ((L.mem s (epTSA nf) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) :=
    ok_inj_ff (hset.symm.trans (eq_of_spec_fd (obj.Ntfn.set_state.val (st := st) s nf obj.NTFN_IDLE)))
  subst hs'
  have hstop_i : fl4_abi.consts.vcpu_run_stop.INTERRUPT.bv = RunStop.interrupt.word := by
    unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl
  unfold S4FinishHookA
  refine WP.spec_mono (vcpu_complete_run_stage3A (Clock := fun a' _ => ∃ h', AR a' h') J1 hNoSw1
    ⟨Z.hw, J1.j.1.ar⟩
    (fun s' a' _ u ⟨h', har'⟩ => WP.spec_mono (hVR.set_vm_root s' a' h' u har') (fun _ h => h.2))
    (fun a' _ vc om ⟨h', har'⟩ => WP.spec_mono (hAK.vcpu_flush_state a' h' vc om har') (fun _ h => ⟨h', h⟩))
    (fun _ _ _ h _ _ => h) hP hAK hVR ht hstop_i badge 0#u64 0#u64) ?_
  rintro ⟨s2, a2⟩ ⟨hw', σ2, hcr, J2, -, -, -, -, -, -, -, -⟩
  refine ⟨σ2, hcr, ?_⟩
  have Y := J2.yieldQueueA
  have N := Y.sched.toSchedSRN
  have R := N.rest
  have R' : SchedRestA (L := L) Z s2 σ2 m :=
    { rq := R.rq, rqDom := R.rqDom, rel := R.rel, consumed := R.consumed, repr := R.repr, curDom := R.curDom,
      domTime := R.domTime, prio := R.prio, scMem := R.scMem, refillMax := R.refillMax }
  have N' : SchedSRN st Z m κ s2 σ2 :=
    { sch := N.sch, rest := R', scr := N.scr, scp := N.scp, thT := N.thT, place := N.place, csN := N.csN,
      ksFit := N.ksFit, curT := N.curT, core := N.core, curOn := N.curOn, run := N.run, actOn := N.actOn,
      cscC := N.cscC, inv := N.inv, scCore := N.scCore, cscAll := N.cscAll }
  exact { sched := { toSchedSRN := N', rd := Y.sched.rd }, states := Y.states, mcp := Y.mcp, links := Y.links }

end

/-- **`FinishVcpuReadyA` from the record** (module docstring): the four fields. -/
theorem JStage3A.finishVcpuReadyA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    {y : Tcb} (hy : σ.kheap σ.curThread = some (.tcb y)) :
    FinishVcpuReadyA (st := st) Z m κ s a σ y ar where
  links := J.j.2.1
  pc := fun _ => J.finishPcA hy
  notification := fun _ => J.finishNtfnA hy
  complete := fun _ => J.finishCompleteA hNoSw hP hAK hVR

end

end Fl4ProofsA64.P3
