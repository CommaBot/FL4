/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`handle_recv` whose endpoint lookup fails, for a thread without a fault
handler**.

`handle_recv` reads the CAP register and looks the cap up; a failed CSpace walk (`Err (Lookup lf)`) is delivered as the
cap fault `Fault::Cap { addr = CAP register, in_recv = true, lf }` to the current thread's fault handler
(`cap_fault_recv`; spec: `capFaultOnFailure ... true (lookupCap ...)` caught by `handleFault thread`).

* **`JSyscallA.recvCapFaultNullA`**: the handler cap is `Null`: nothing is stored (`handle_fault` without a handler does
  not call `set_fault`), the thread becomes `Inactive` and the scheduler action `chooseNewThread`
  (`JSyscallA.faultNullExA`, which is `faultNullA` with its post state).

[S] the lookup fails with a lookup fault; the handler slot is `Null` (the spec's `getCap` agrees, `hgc`).
Not covered (needs `set_fault` of a cap fault, which also stores the three lookup-failure words `tLfA`, `tLf0A`, `tLf1A`
outside `FaultWA`, so the endpoint-handler arms `faultRecvA` / `faultDonateA` / `faultBlockA` do not apply): a handler
endpoint. Also not covered here: a found cap that is not a receivable endpoint / notification (same fault with
`MissingCapability 0`) and a failed REPLY lookup.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `h1`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3FaultArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

private theorem recvLookupFaultCA {m : LFMonad Unit Cap} {σ : State Unit} {e : LookupFailure}
    (h : m.run σ = ({(.error e, σ)}, False)) (p : Word) :
    (capFaultOnFailure p true m).run σ = ({(.error (.capFault p true e), σ)}, False) := by
  unfold capFaultOnFailure
  rw [run_handleE_errA h]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`handle_recv` with a failed endpoint lookup and no fault handler** (module docstring). -/
theorem RecvPreA.recvCapFaultNullA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {blocking canReply : Bool} {lf : error.LookupFault}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Err (.Lookup lf)))
    (hnull : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blocking canReply σ
      (fun σ' => ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
        σ' = stsAct (updK σ σ.curThread (.tcb { x with tcbState := .inactive })) σ.curThread) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  set cp := L.mem s (regWA t layout.reg.CAP) with hcp
  -- the spec lookup fails too
  have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ J.j.1.st J.j.1.cv t hthT cp) hcap
  obtain ⟨e, he, hrel⟩ := l
  cases e with
  | ok _ => exact hrel.elim
  | error fault =>
    obtain ⟨σ2, s2, x, hx, hσ2, hact, -, hsw, hspec, hfault, Q, Rl, J2⟩ :=
      J.faultNullExA hA hPl hCs h1 (.Cap cp true lf) (.capFault cp.bv true fault) hnull hgc
    rw [ct] at hspec
    have capReg : cp.bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [hcp, ← r.regs cap_register, regIdxA_capA]; rfl
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl cp.bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hmem : ((), σ2) ∈ (handleRecv (Z := Unit) blocking canReply σ).1 := by
      rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
      apply mem_bindA.2
      refine ⟨(.error (.capFault cp.bv true fault), σ), ?_, hspec⟩
      simp only [ofBl_toBlA]
      rw [run_bind_errorA (recvLookupFaultCA he cp.bv)]
      rfl
    have hfl : syscall.handle_recv st ar s a blocking canReply = ok (s2, a) := by
      have e1 : syscall.handle_recv st ar s a blocking canReply =
          faults.handle_fault st ar s a t (.Cap cp true lf) := by
        unfold syscall.handle_recv
        rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
        rw [show L.curW s = t from rfl, hcap]
        simp only [bind_ok]
        unfold syscall.cap_fault_recv
        rw [cur_thread_ok, bind_ok]
      rw [e1]
      exact hfault
    have fld : ∀ (π : State Unit) (u : ObjRef),
        (stsAct π u).curTime = π.curTime ∧ (stsAct π u).machineState.lastMachineTime = π.machineState.lastMachineTime ∧
        (stsAct π u).curThread = π.curThread ∧ (stsAct π u).curSc = π.curSc ∧
        (stsAct π u).consumedTime = π.consumedTime ∧ (stsAct π u).releaseQueue = π.releaseQueue := by
      intro π u
      unfold stsAct
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have fU : (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).curTime = σ.curTime ∧
        (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).machineState.lastMachineTime =
          σ.machineState.lastMachineTime ∧
        (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).curThread = σ.curThread ∧
        (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).curSc = σ.curSc ∧
        (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).consumedTime = σ.consumedTime ∧
        (updK σ σ.curThread (.tcb { x with tcbState := .inactive })).releaseQueue = σ.releaseQueue :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (updK σ σ.curThread (.tcb { x with tcbState := .inactive })) σ.curThread
    rw [← hσ2] at f1 f2 f3 f4 f5 f6
    have hthr : σ2.curThread = σ.curThread := f3.trans fU.2.2.1
    refine ⟨s2, a, σ2, hfl, hmem, ⟨x, hx, hσ2⟩, A64RelS3.ofJ J2 ?bo, curW_keptA J.toJStage3A J2 hthr, ?bo⟩
    refine J.body.stepEq hsw (f1.trans fU.1) (f2.trans fU.2.1) hthr
      (f4.trans fU.2.2.2.1) (f5.trans fU.2.2.2.2.1) (f6.trans fU.2.2.2.2.2) (fun y' k h => ?_)
      (fun h => absurd h hact)
    have ne : σ.curSc ≠ σ.curThread := fun e => by
      rw [e, hσ2, stsAct_kheap, updK_kheap, Function.update_self] at h
      simp at h
    rw [hσ2, stsAct_kheap, updK_kheap, Function.update_of_ne ne] at h
    exact ⟨y', h, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvCapFaultNullA` at a syscall entry.** -/
theorem JSyscallA.recvCapFaultNullA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {blocking canReply : Bool} {lf : error.LookupFault}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Err (.Lookup lf)))
    (hnull : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blocking canReply σ
      (fun σ' => ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
        σ' = stsAct (updK σ σ.curThread (.tcb { x with tcbState := .inactive })) σ.curThread)  :=
  RecvPreA.recvCapFaultNullA hA hPl J.toRecvPreA hCs h1 hcap hnull hgc

end

end

end Fl4ProofsA64.P3
