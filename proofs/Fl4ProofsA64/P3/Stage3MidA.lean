/-
P3 (aarch64, A64-P4 S3b, Architect option A): **the records P3 already has at the mid-points of a system call**,
exposed as corollaries of the syscall entry (strictly additive: no existing statement or record changes).

* `SysRunA`: how the spec outcome `σp` of `kBodyA (.syscall …)` decomposes: the `FAULT_IP` write, the budget gate, and,
  when the gate passes, the syscall-entry record at the post-budget state, the dispatcher run and a call-class `Mid`.
* `syscallFront_midA`: `syscallFront_refinesA` keeping that decomposition.
* `SendMidA` / `syscallSend_midA` (Send, NBSend, Call): either the invocation returned normally with `σp`, or it was
  preempted at `τ1`, where `A64RelPS3` and `PreExitA` hold, and `σp` is a result of `fl4PreemptionPathIrq` from `τ1`.
* `CombMidA` / `syscallComb_midA` (ReplyRecv, NBSendRecv, NBSendWait): the first half's result `σ3` with `RecvPreA`,
  and `σp` a result of `handleRecv` from `σ3`.

Named premises: those of `syscallSend_refinesA` and `syscallComb_refinesA`; none new. New module.
-/
import Fl4ProofsA64.P3.Stage3SysCombA
import Fl4ProofsA64.P3.Stage3PreemptMidA
import Fl4ProofsA64.P3.Stage3YieldBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}


set_option maxHeartbeats 4000000 in
/-- **`firstScopeA` keeping the current thread's word** (P4 S3b: the second half runs for the same thread). -/
theorem JSyscallA.firstScope_curA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (rep : Bool) {cptr : U64} (Sc : FirstScopeA st OS N E Rp s σ cptr) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ L.curW s3 = L.curW s ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  have hmb' : ∀ a, Fl4MinBudgetAgreeA ar a := fun a => WP.spec_mono (hmb a) (fun mb h => h.trans hag.symm)
  have hcore : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  cases Sc with
  | nbSendEp P hcap hp hk hc =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSendRecvEntryA hA hPl rep P.einfo P.ebuf P.elr P.eex hcap hp hk hc
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | nbSignalQuiet P hcap hp hk hq =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSignalRecvEntryA hA hM hPl hfm hcore hmb hmax htu rep P.einfo P.ebuf
      P.elr P.eex hcap hp hk hq
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | nbSignalWaiting P hcap hp hk hw =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSignalWaitingRecvEntryA hA hM hPl hfm hCs h1 hn hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hw
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | nbSignalBound P hcap hp hk hidle hb hkt hs =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSignalBoundRecvEntryA hA hM hPl hfm hCs h1 hn hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hidle hb hkt hs
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | nbSendDeliver P hcap hp hk hsnd hrcv hdne =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSendDeliverRecvEntryA hA hM hPl hfm hCs h1 hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hsnd hrcv hdne
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | nbSendDon P hcap hp hk hsnd hrcv hV =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, R⟩ := J.nbSendDonRecvEntryA hA hM hPl hfm hCs h1 hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hsnd hrcv hV
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, stack, R⟩
  | replyLive P hcap hr hk hcl hsnd hrcv hdsc hnt =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, st', R⟩ := J.replyRecvEntryA hA hM hPl hfm hCs h1 hag hmb' rep P.einfo P.ebuf
      P.elr P.eex hcap hr hk hcl hsnd hrcv hmax htu hconv hdsc hnt
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, st', R⟩
  | replyPassive P hcap hr hk hcl hsnd hrcv hdsc hsw hhd hnt =>
    obtain ⟨s3, σ3, e1, e2, -, hcw, -, Q, Rl, st', R⟩ := J.replyPassiveRecvEntryA hA hM hPl hfm hCs h1 hag hmb' rep
      P.einfo P.ebuf P.elr P.eex hcap hr hk hcl hsnd hrcv hmax htu hconv hdsc hsw hhd hnt
    exact ⟨s3, σ3, e1, e2, hcw, Q, Rl, st', R⟩
  | failDecode P hcap hf =>
    obtain ⟨e1, e2⟩ := J.firstFailA rep P hcap hf
    refine ⟨s, σ, e1, e2, rfl, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA
  | lookupFail hl =>
    obtain ⟨e1, e2⟩ := J.lookupFailA rep hl
    refine ⟨s, σ, e1, e2, rfl, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA
  | extraFail einfo ebuf elr hx =>
    obtain ⟨e1, e2⟩ := J.extraFailA rep einfo ebuf elr hx
    refine ⟨s, σ, e1, e2, rfl, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA

end

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
  (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
  (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64)
  (m : McState)

/-- The `FAULT_IP` write of the syscall entry. -/
abbrev faultIpWrA (s : S) : S :=
  L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)

/-- **The decomposition of a system call's spec outcome** (module docstring). -/
def SysRunA (s : S) (a : A) (σ : State Unit) (rep : Bool) (call : Syscall)
    (Mid : (U64 → U64 → List U64) → (U64 → List U64) → S → A → State Unit → State Unit → Prop)
    (σp : State Unit) : Prop :=
  ∃ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (τPC τ : State Unit) (b : Bool) (sb : S) (ab : A),
    fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) ∧
    JSyscallA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) (faultIpWrA st s) a τPC m ∧
    syscall.budget_ok st ar (faultIpWrA st s) a = ok (b, sb, ab) ∧
    fl4BudgetOk (Z := Unit) τPC = ({(b, τ)}, False) ∧
    (b = false → σp = τ) ∧
    (b = true →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar nA)) sb ab τ m ∧ CounterStepA τ ∧
      ((), σp) ∈ (NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) τ).1 ∧
      Mid Q Rl sb ab τ σp)

/-- **The mid-point of Send, NBSend and Call** (module docstring). -/
def SendMidA (Cs : Set U64) (rep : Bool) (call : Syscall) (sb : S) (τ σp : State Unit) : Prop :=
  ∃ calling blocking donate,
    DispatchInvokeAtA (L.mem sb (regWA (L.curW sb) layout.reg.CAP)) (L.mem sb (regWA (L.curW sb) layout.reg.REPLY))
      (L.mem sb (regWA (L.curW sb) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
      (L.mem sb (regWA (L.curW sb) layout.reg.CAP)) ∧
    ((.ok (), σp) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
        (Fl4SpecA64.toBl (L.mem sb (regWA (L.curW sb) layout.reg.CAP)).bv)).run τ).1 ∨
     ∃ (τ1 : State Unit) (s1 : S) (a1 : A),
      (.error (), τ1) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
        (Fl4SpecA64.toBl (L.mem sb (regWA (L.curW sb) layout.reg.CAP)).bv)).run τ).1 ∧
      A64RelPS3 st AR' ar nA fl4A64Platform.numNodes Cs s1 a1 τ1 m ∧ PreExitA τ1 ∧
      ((), σp) ∈ (fl4PreemptionPathIrq (Z := Unit) τ1).1 ∧ L.curW s1 = L.curW sb ∧
      PreemptMidA st ar AR' nA fl4A64Platform.numNodes Cs m s1 a1 τ1 (maybeHandleInterrupt true) σp)

/-- **The mid-point of ReplyRecv, NBSendRecv and NBSendWait** (module docstring). -/
def CombMidA (rep : Bool) (call : Syscall) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (sb : S) (ab : A)
    (τ σp : State Unit) : Prop :=
  ∃ (receiveReply : Bool) (s3 : S) (σ3 : State Unit), DispatchCombinedAtA call receiveReply ∧
    syscall.handle_invocation st ar sb ab false false true true (CombCptrA st sb call) = ok (.Ok (), s3, ab) ∧
    L.curW s3 = L.curW sb ∧
    (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
      (Fl4SpecA64.toBl (CombCptrA st sb call).bv)).run τ).1 ∧
    (∃ (Q' : U64 → U64 → List U64) (Rl' : U64 → List U64) (stack' : U64 → List U64),
      RecvPreA st AR' { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar nA)) s3 ab σ3 m) ∧
    ((), σp) ∈ (handleRecv (Z := Unit) true receiveReply σ3).1

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **The syscall front, keeping the decomposition** (`syscallFront_refinesA` with `SysRunA` in the post). -/
theorem syscallFront_midA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : I64) (rep : Bool) (call : Syscall)
    {Mid : (U64 → U64 → List U64) → (U64 → List U64) → S → A → State Unit → State Unit → Prop}
    (hnum : number = syscallNumberA call)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (dispatch : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (faultIpWrA st s) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      syscall.dispatch_syscall st ar sb ab (syscallNumberA call) ⦃ r =>
        StepPostA (fun s' a' τ' => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧
            Mid Q Rl sb ab τ τ')
          (NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq)) τ r ⦄) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' σp => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' σp m ∧
          SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ rep call Mid σp)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  subst hnum
  have J0 := I.J
  have ct : σ.curThread = specPtr (L.curW s) := J0.sr.sch.curThread
  have htZ : L.curW s ∈ Z.T := J0.sr.curT
  obtain ⟨xt, hkt, -⟩ := J0.ep.tcb _ htZ
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hc : m.curCore < fl4A64Platform.numNodes := by
    rw [J0.j.1.sch.core]; exact Env.hCs _ J0.j.1.sch.cpuCs
  set v : U64 := core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64 with hv
  have nreg : v.bv = xt.tcbArch.tcbContext.userRegs nextInstructionRegister - 4 := by
    have h1 : (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)).bv =
        xt.tcbArch.tcbContext.userRegs nextInstructionRegister := by
      rw [← (J0.ep.at_tcb htZ hkt).regs nextInstructionRegister,
        show regIdxA nextInstructionRegister = layout.reg.NEXT_IP from regIdxA_nextIP]
      rfl
    rw [hv, core.num.U64.wrapping_sub_bv_eq, h1]
    simp
  obtain ⟨Q1, R1, I2⟩ := KEntryFaultInA.faultIpA Env.hA hPl I hc Env.hmb Env.hmax Env.htu hkt v
  have pc : fl4SyscallFaultIP (Z := Unit) σ.curThread σ =
      ({((), updK σ (specPtr (L.curW s)) (.tcb (setReg xt faultRegister v.bv)))}, False) := by
    rw [faultIP_eqA hk', ct, nreg]
  have ew : faultIpWrA st s = L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v := by rw [hv]
  have Jw : JSyscallA st AR { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) (faultIpWrA st s) a
      (updK σ (specPtr (L.curW s)) (.tcb (setReg xt faultRegister v.bv))) m := by
    rw [ew]; exact I2.J
  simp only [kBodyA]
  rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s), bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok]
  rw [show L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = L.curW s from rfl]
  rw [← hv]
  have hset : obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP v =
      ok (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP) v) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := st) s (L.curW s) layout.reg.FAULT_IP v)
    rw [hq, e]
  rw [hset, bind_ok]
  have budget := JSyscallA.budgetOkSysA I2.J I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hC I2.hNow I2.hAr I2.hmb
    (fun s1 a1 σ1 hu e J1 En V CI R Act Cl suf => hCharge Q1 R1 _ pc I2.J s1 a1 σ1 hu e J1 En V CI R Act Cl suf)
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, Jq, tr⟩ := spec_existsA budget
  rw [eb, bind_ok]
  simp only [uncurry_apply_pair]
  have eb' : syscall.budget_ok st ar (faultIpWrA st s) a = ok (b, sb, ab) := by rw [ew]; exact eb
  cases b
  · rw [if_neg (by simp)]
    obtain ⟨Q', R', cO, cS, J3⟩ := Jq
    have bo := I2.J.bodyOKA_budgetFalse I2.hvp I2.P I2.hClock I2.hnd I2.C I2.hNow I2.hAr I2.hmb e1
    exact (WP.spec_ok _).2 ⟨τ, kopMemSysA _ rep call pc e1 (by simp), A64RelS3.ofJ J3 bo,
      Q1, R1, _, τ, false, sb, ab, pc, Jw, eb', e1, fun _ => rfl, fun h => absurd h Bool.false_ne_true⟩
  · rw [if_pos rfl]
    have Jt := tr rfl
    refine WP.spec_mono (dispatch Q1 R1 sb ab τ _ pc eb' e1 Jt.1 Jt.2) ?_
    rintro r ⟨τ2, mem2, hF, hM⟩
    exact ⟨τ2, kopMemSysA _ rep call pc e1 (by simpa using mem2), hF,
      Q1, R1, _, τ, true, sb, ab, pc, Jw, eb', e1, fun h => absurd h.symm Bool.false_ne_true,
      fun _ => ⟨Jt.1, Jt.2, mem2, hM⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Send, NBSend and Call with the mid-point record** (`syscallSend_refinesA`'s premises). -/
theorem syscallSend_midA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hIP : IrqPlatA st ar) (Env : FaultEnvA st ar Z) (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      SendScopeA st ar AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes sb ab τ m Clock hPl rep (maybeHandleInterrupt true) call) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' σp => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' σp m ∧
          SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ rep call
            (fun _ _ sb _ τ σp => SendMidA st ar AR' hPl.ipa m Z.Cs rep call sb τ σp) σp)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_midA hPl Env number rep call hnum I hCharge ?_
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have Sc := hScope Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have htZ : L.curW sb ∈ Z.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb (L.curW sb) htZ
  have regs := (Jr.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem sb (regWA (L.curW sb) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  have XP : ExitPlatA st ar { Z with Q := Q, R := Rl } :=
    ⟨⟨Env.hA, Env.hCs, Env.h1, Env.hmb, Env.hmax, Env.htu⟩, hag, hconv, I.hnd⟩
  have h := sendBody_of_invocationA (st := st) (ar := ar) (s := sb) (a := ab) (σ := τ) (rep := rep)
    (pending := maybeHandleInterrupt true)
    (InvRel := fun e s' a' τ' => match e with
      | .ok _ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧
          SendMidA st ar AR' hPl.ipa m Z.Cs rep call sb τ τ'
      | .error _ => (A64RelPS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧ PreExitA τ' ∧
            Clock a' τ'.machineState) ∧
          ∃ calling blocking donate,
            DispatchInvokeAtA (L.mem sb (regWA (L.curW sb) layout.reg.CAP))
              (L.mem sb (regWA (L.curW sb) layout.reg.REPLY))
              (L.mem sb (regWA (L.curW sb) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
              (L.mem sb (regWA (L.curW sb) layout.reg.CAP)) ∧
            (.error (), τ') ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
              (Fl4SpecA64.toBl (L.mem sb (regWA (L.curW sb) layout.reg.CAP)).bv)).run τ).1 ∧
            L.curW s' = L.curW sb)
    call hc (cur_thread_ok sb) Jr.j.1.sch.curThread hk
    (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
    (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
    (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST
      (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
    (fun calling blocking donate d => by
      refine WP.spec_mono (Jr.invocationScope_curA (hCnt := Cn) Env.hA hM hPl (A64FrameMasks.of_plain sb) hIP rep
        calling blocking donate _ (Sc.hFault calling blocking donate d) (Sc.hArm calling blocking donate d)
        (Sc.hErr calling blocking donate d)) ?_
      rintro r ⟨e, τ', mem, req, R, hcw⟩
      refine ⟨e, τ', mem, req, ?_⟩
      cases e with
      | ok u => exact ⟨R, calling, blocking, donate, d, Or.inl mem⟩
      | error u => exact ⟨R, calling, blocking, donate, d, mem, hcw req⟩)
    (fun calling blocking donate s' a' τ' d eq R => by
      obtain ⟨R, c', b', d', dd, mem, hcw⟩ := R
      refine WP.spec_mono (hPre_mid_ofEnvA Env.hA hPl XP Sc.HEnv d eq R) ?_
      rintro r ⟨hr, υ, tail, R', mid⟩
      refine ⟨hr, υ, tail, R', c', b', d', dd, Or.inr ⟨τ', s', a', mem, R.1, R.2.1, ?_, hcw, mid⟩⟩
      rwa [preemptionPath_agreeA hlimit hag Env.hmax hconv v2] at tail)
  have e : fl4SettleDispatch (maybeHandleInterrupt true)
      (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) := by
    rw [← preemptionPath_agreeA hlimit hag Env.hmax hconv v2]
    unfold fl4SettleDispatch
    rcases hc with rfl | rfl | rfl <;>
      simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith]
  rw [e] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **ReplyRecv, NBSendRecv and NBSendWait with the mid-point record** (`syscallComb_refinesA`'s premises). -/
theorem syscallComb_midA [PlainStore st] (hM : MaxSpi ar) (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysReplyRecv ∨ call = .sysNBSendRecv ∨ call = .sysNBSendWait)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      CombScopeA st ar OS N E Rp Z.T rep call sb ab τ) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' σp => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' σp m ∧
          SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ rep call
            (fun Q Rl sb ab τ σp => CombMidA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ hPl.ipa m rep call
              Q Rl sb ab τ σp) σp)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_midA hPl Env number rep call hnum I hCharge ?_
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have Sc := hScope Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  obtain ⟨rr, hcc⟩ : ∃ rr, DispatchCombinedAtA call rr := by
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, .replyRecv⟩, ⟨_, .nbsendRecv⟩, ⟨_, .nbsendWait⟩]
  obtain ⟨s3, σ3, hinv, hspec, hcw3, Q3, Rl3, stk, P3⟩ := Jr.firstScope_curA Env.hA hM hPl (A64FrameMasks.of_plain sb) Env.hCs
    Env.h1 le_rfl hag Env.hmb Env.hmax Env.htu hconv rep (cptr := CombCptrA st sb call) Sc.first
  have Sr := Sc.second rr hcc s3 σ3 hinv hspec
  have htZ : L.curW sb ∈ Z.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb (L.curW sb) htZ
  have regs := (Jr.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem sb (regWA (L.curW sb) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  have pins : ∀ calling blocking donate first (cp : U64),
      DispatchInvokeAtA (L.mem sb (regWA (L.curW sb) layout.reg.CAP)) (L.mem sb (regWA (L.curW sb) layout.reg.REPLY))
        (L.mem sb (regWA (L.curW sb) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate first cp →
      calling = false ∧ blocking = false ∧ donate = true ∧ first = true ∧ cp = CombCptrA st sb call := by
    intro calling blocking donate first cp h
    cases hcc <;> cases h <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;> simp [CombCptrA]
  have h : syscall.dispatch_syscall st ar sb ab (syscallNumberA call) ⦃ r =>
      StepPostA (fun s' a' τ' => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧
          CombMidA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ hPl.ipa m rep call Q Rl sb ab τ τ')
        (fl4SettleDispatch (maybeHandleInterrupt true)
          (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) τ r ⦄ := by
    refine dispatchSyscall_refinesA (st := st) (ar := ar) (a := ab)
      (InvRel := fun _ s' a' τ' => s' = s3 ∧ a' = ab ∧ τ' = σ3)
      call (cur_thread_ok sb) ?_ Jr.j.1.sch.curThread hk
      (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
      (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
      (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST
        (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
    refine { inv := ?_, done := ?_, preempt := ?_, combined := ?_, recv := ?_, yield := ?_ }
    · intro calling blocking donate first cp h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pins _ _ _ _ _ h
      rw [hinv, WP.spec_ok]
      exact ⟨.ok (), σ3, hspec, rfl, rfl, rfl, rfl⟩
    · intro calling blocking donate first cp s' a' τ' h hf
      exact absurd ((pins _ _ _ _ _ h).2.2.2.1.symm.trans hf) (by simp)
    · intro calling blocking donate first cp s' a' τ' h he
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pins _ _ _ _ _ h
      rw [hinv] at he
      cases (Prod.mk.inj (okinj he)).1
    · intro cp rr' s' a' τ' h hr _ _ R
      obtain ⟨rfl, rfl, rfl⟩ := R
      have er : rr' = rr := by cases hcc <;> cases hr <;> rfl
      subst er
      refine WP.spec_mono (recvDispatchA Env.hA hPl P3 Env.hCs Env.h1 Env.hmb Env.hmax Env.htu Sr) ?_
      rintro r ⟨υ, mem, R', -⟩
      exact ⟨υ, mem, R', rr', s', τ', hcc, hinv, hcw3, hspec, ⟨Q3, Rl3, stk, P3⟩, mem⟩
    · intro b rr' h
      cases hcc <;> cases h
    · intro h
      subst h
      cases hcc
  have e : fl4SettleDispatch (maybeHandleInterrupt true)
      (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) := by
    rw [← preemptionPath_agreeA hlimit hag Env.hmax hconv v2]
    unfold fl4SettleDispatch
    rcases hc with rfl | rfl | rfl <;>
      simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith]
  rw [e] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **Recv, NBRecv, Wait and NBWait with the run's decomposition** (`syscallRecv_refinesA`'s premises). -/
theorem syscallRecv_midA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (number : I64) (rep : Bool) (call : Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
        RecvScopeA st OS N E Rp Z.T sb τ blocking canReply) :
    kBodyA st ar s a (.syscall number rep call) ⦃ r =>
      StepPostA (fun s' a' σp => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' σp m ∧
          SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ rep call
            (fun _ _ _ _ _ _ => True) σp)
        (kOpA (.syscall number rep call)) σ r ⦄ := by
  refine syscallFront_midA hPl Env number rep call hnum I hCharge ?_
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have h := Jr.recvBodyScopeA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu
    (invoke := fl4HandleInvocationR (Z := Unit) rep) (pending := maybeHandleInterrupt true) call hc
    (hScope Q Rl sb ab τ τPC hpc eb e1 Jr Cn)
  rw [recvSettle_eqA (preemptionPath_agreeA hlimit hag Env.hmax hconv v2) rep call hc] at h
  refine WP.spec_mono h ?_
  rintro r ⟨τ2, mem, R, -⟩
  exact ⟨τ2, mem, R, trivial⟩

set_option maxHeartbeats 4000000 in
/-- **Yield with the run's decomposition**: the entry theorem of `SysYield` (`syscallFront_midA` and `yieldBranchA`,
its premises read from the post-budget record). [P] `hLimit` as in `HPreEnvA`. -/
theorem syscallYield_midA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME)
    (hag : fl4MinBudget = MIN_BUDGET) (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysYield)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) :
    kBodyA st ar s a (.syscall number rep .sysYield) ⦃ r =>
      StepPostA (fun s' a' σp => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' σp m ∧
          SysRunA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ rep .sysYield
            (fun _ _ _ _ _ _ => True) σp)
        (kOpA (.syscall number rep .sysYield)) σ r ⦄ := by
  refine syscallFront_midA hPl Env number rep .sysYield hnum I hCharge ?_
  intro Q Rl sb ab τ τPC hpc eb e1 Jr Cn
  have htZ : L.curW sb ∈ Z.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb (L.curW sb) htZ
  have regs := (Jr.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem sb (regWA (L.curW sb) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW sb) (regIdxA r) = regWA (L.curW sb) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  have J3 := Jr.toJStage3A
  have hCsZ : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes := Env.hCs
  have h : syscall.dispatch_syscall st ar sb ab (syscallNumberA .sysYield) ⦃ r =>
      StepPostA (fun s' a' τ' => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧ True)
        (fl4SettleDispatch (maybeHandleInterrupt true)
          (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) .sysYield)) τ r ⦄ := by
    refine dispatchSyscall_refinesA (st := st) (ar := ar) (a := ab)
      (InvRel := fun _ _ _ _ => True)
      .sysYield (cur_thread_ok sb) ?_ Jr.j.1.sch.curThread hk
      (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
      (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
      (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST
        (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
    refine { inv := ?_, done := ?_, preempt := ?_, combined := ?_, recv := ?_, yield := ?_ }
    · intro calling blocking donate first cp h
      cases h
    · intro calling blocking donate first cp s' a' τ' h
      cases h
    · intro calling blocking donate first cp s' a' τ' h
      cases h
    · intro cp rr s' a' τ' h
      cases h
    · intro b rr h
      cases h
    · intro _
      refine yieldBranchA (Rel := fun s' a' τ' =>
          A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ' m ∧ True) (fun s' a' τ' F B => ?_)
        J3 Jr.noSwitch Jr.curInv Jr.actIdle Jr.validTime (J3.curScOnCoreA hCsZ Env.h1) Jr.curScNotIdle
        (Clock := fun _ _ => True) trivial J3.entryValidA hag
        (WP.spec_mono (Env.hmb ab) (fun mb h => h.trans hag.symm)) (hLimit ab) Env.hA Jr.chargeEntryA Jr.running rfl
      obtain ⟨stk, Q', Rl', co, cs, J1⟩ := F
      exact ⟨A64RelS3.ofJ J1 B rfl, trivial⟩
  have e : fl4SettleDispatch (maybeHandleInterrupt true)
      (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) .sysYield) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep .sysYield) (fun _ => fl4PreemptionPathIrq) := by
    rw [← preemptionPath_agreeA hlimit hag Env.hmax hconv v2]
    have cap : fl4MaxConsumedTicks = maxTicksToUs := by rw [Env.hmax]; rfl
    unfold fl4SettleDispatch
    simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith,
      fl4HandleYield_eq_l4v hlimit hag cap hconv]
  rw [e] at h
  exact h

end

end

end Fl4ProofsA64.P3
