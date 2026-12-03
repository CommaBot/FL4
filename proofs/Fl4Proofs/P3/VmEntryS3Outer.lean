import Fl4Proofs.P3.VmEntryS3Entry
import Fl4Proofs.P3.VmEntryS3Fault
import Fl4Proofs.P3.VmEntryS3Finish

/-!
P3 (line mmuAD, Stage 3): **the outer top** — one theorem over the nine concrete kernel entries (`S3Ev`: user
exception, VM fault, trap, unknown syscall, VMEnter, interrupt, VM exit stalled / unstalled, native system call) from
`VEAnyX` (with that entry's `S3Pre`) to `VEAnyX`. Only the state relation is carried: the post does **not** re-establish
`S3Pre`, so every following entry must supply the whole `S3Pre` of its event again (`S3Fault`, or the scheduler / domain /
FPU / idle facts of the interrupt and VM-exit entries, or `StartS3` for a system call, and the hardware arguments).
No run of several entries is proved here. A case split over
`userExceptionEntryS3`, `vmFaultEntryS3`, `trapSyscallEntryS3`, `unknownSyscallEntryS3`, `vmEnterEntryS3`,
`interruptEntryS3`, `vcpuExitStalledS3` / `vcpuExitUnstalledS3` and `kernel_entryS3`.
Premises: the platform premises (arguments of `outerS3`) and, per entry, the fields of `S3Pre` ([J] the entry's spec
facts, [P] the hardware's arguments, [S] the entry's scope; native system call: the start record `StartS3`).
The oracle pair is fixed at the entry (`v3OnCore st s`, `v3RemCur st s`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- **The concrete kernel entries** (module docstring). -/
inductive S3Ev (A : Type) where
  | user (n c : U64)
  | vmf (ad c : U64) (ft : Fl4Spec.VMFaultType)
  | trap (v : U64)
  | unk (n : I64)
  | vmEnter
  | irq (a' : A) (w : U64)
  | vcpu (w : U64) (irq : Option Fl4Spec.Irq) (stalled : Bool)
  | sys (n : I64) (c : Fl4Spec.Syscall)

/-- The FL4 function each entry runs. -/
def S3Ev.run (st : machine.Store S) (arI : machine.Arch A) : S3Ev A → S → A → Result (S × A)
  | .user n c, s, a => syscall.handle_user_exception st arI s a n c
  | .vmf ad c _, s, a => syscall.handle_vm_fault st arI s a ad c
  | .trap v, s, a => syscall.handle_trap_syscall st arI s a v
  | .unk n, s, a => syscall.handle_syscall st arI s a n
  | .vmEnter, s, a => syscall.handle_syscall st arI s a fl4_abi.syscall.SysVMEnter
  | .irq a' w, s, _ => syscall.handle_interrupt_entry st arI s a' w
  | .vcpu w _ b, s, a => syscall.handle_vcpu_exit st arI s a w b
  | .sys n _, s, a => syscall.handle_syscall st arI s a n

variable (st) in
/-- **The extended-spec outcome of each entry**, at the oracle pair of the entry state. -/
def S3Ev.Out (e : S3Ev A) (s : S) (σ σ' : Fl4Spec.State Unit) : Prop :=
  match e with
  | .user n c => ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true
      (.userLevelFault n.bv c.bv) σ).1
  | .vmf _ _ ft => ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true
      (.vmFaultEvent ft) σ).1
  | .trap v => ∃ ev, KEvSpec (.trap v) true ev ∧ FaultIpOutVF (v3OnCore st s) (v3RemCur st s) ev σ σ'
  | .unk n => ∃ ev, KEvSpec (.sysU n) true ev ∧ FaultIpOutVF (v3OnCore st s) (v3RemCur st s) ev σ σ'
  | .vmEnter => FaultIpOutVF (v3OnCore st s) (v3RemCur st s) (.unknownSyscall Fl4Spec.fl4SysVMEnterNum) σ σ'
  | .irq _ _ => ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true .interrupt σ).1
  | .vcpu _ v b => ((), σ') ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) v b σ).1
  | .sys _ c => ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true c σ).1

/-- The spec facts of the entry state that the fault entries ask ([J]; [P] `MR`). -/
structure S3Fault (MR : A → Fl4Spec.MachineState → Prop) (a : A) (σ : Fl4Spec.State Unit) : Prop where
  dom : DomListOK σ
  fo : FpuOwnOK σ
  idle : IdleVt σ
  ni : Entered σ
  nq : ∀ d p, σ.curThread ∉ σ.readyQueues d p
  vfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler
  mr : MR a σ.machineState
  vmt : ValidMachineTime σ
  off : OffReady σ

variable (st arI AR MR) in
/-- **The premises of each entry** (module docstring). -/
def S3Pre (e : S3Ev A) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  match e with
  | .user n c => S3Fault MR a σ ∧ UserHw n c
  | .vmf ad c ft => S3Fault MR a σ ∧ VmfHw ad c ft σ
  | .trap v => S3Fault MR a σ ∧ v.val < 256
  | .unk n => S3Fault MR a σ ∧ UnkSys (L := L) n s ∧ NoDbgSys (L := L) arI n s a ∧ P1.FastFaultOK (L := L) arI s a n ∧
      (∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
        Fl4Spec.isVmEnterCall (IScalar.hcast .U64 n).val x.2 = false)
  | .vmEnter => S3Fault MR a σ ∧ (∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct) ∧
      (∀ i, arI.virtualization a = ok i → i.val = Fl4Spec.virtKind.code) ∧
      (∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
        ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) ∧
      (∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
        Fl4Spec.isVmEnterCall Fl4Spec.fl4SysVMEnterNum x.2 = true)
  | .irq a' w => σ.schedulerAction = .resumeCurThread ∧ (∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧
      ValidMachineTime σ ∧ OffReady σ ∧ ValidIrqMasks σ ∧ DomListOK σ ∧ FpuOwnOK σ ∧ IdleVt σ ∧ IrqHw AR MR a a' σ w
  | .vcpu w v true => MR a σ.machineState ∧ DomListOK σ ∧ FpuOwnOK σ ∧ IdleVt σ ∧ SavedIrqAt w v
  | .vcpu w v false => Entered σ ∧ (∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧ MR a σ.machineState ∧
      ValidMachineTime σ ∧ OffReady σ ∧ DomListOK σ ∧ FpuOwnOK σ ∧ IdleVt σ ∧ SavedIrqAt w v
  | .sys n c => MR a σ.machineState ∧ (∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct) ∧ NativeSys n c ∧
      (∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
        ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) ∧
      StartS3 (L := L) (st := st) (arI := arI) n s a σ

set_option maxHeartbeats 4000000 in
/-- **The outer top** (module docstring): every concrete entry from a `VEAnyX` state satisfying its `S3Pre` refines its extended-spec
outcome and ends in `VEAnyX`.
The post does not re-establish `S3Pre` (module docstring). -/
theorem VEAnyX.outerS3 [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hStore : P1.StoreExt st)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (h : VEAnyX (L := L) arI AR s a σ)
    (e : S3Ev A) (hE : S3Pre (L := L) st arI AR MR e s a σ) :
    e.run st arI s a ⦃ r => ∃ σ', S3Ev.Out st e s σ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, hvx, J⟩ := h
  haveI := hvx
  cases e with
  | user n c =>
    obtain ⟨F, hw⟩ := hE
    exact VmEptState.userExceptionEntryS3 (MR := MR) hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu J hFpu hFW
      F.dom F.fo F.idle F.ni F.nq F.vfh hM F.mr F.vmt F.off n c hw
  | vmf ad c ft =>
    obtain ⟨F, hw⟩ := hE
    exact VmEptState.vmFaultEntryS3 (MR := MR) hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu J hFpu hFW
      F.dom F.fo F.idle F.ni F.nq F.vfh hM F.mr F.vmt F.off ad c ft hw
  | trap v =>
    obtain ⟨F, hv⟩ := hE
    refine WP.spec_mono (VmEptState.trapSyscallEntryS3 (MR := MR) hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu J
      hFpu hFW F.dom F.fo F.idle F.ni F.nq F.vfh hM F.mr F.vmt F.off v hv) ?_
    rintro r ⟨ev, σ', h1, h2, h3⟩
    exact ⟨σ', ⟨ev, h1, h2⟩, h3⟩
  | unk n =>
    obtain ⟨F, hU, hD, hFF, hNE⟩ := hE
    refine WP.spec_mono (VmEptState.unknownSyscallEntryS3 (MR := MR) hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu J
      hFpu hFW F.dom F.fo F.idle F.ni F.nq F.vfh hM F.mr F.vmt F.off n hU hD hStore hFF hNE) ?_
    rintro r ⟨ev, σ', h1, h2, h3⟩
    exact ⟨σ', ⟨ev, h1, h2⟩, h3⟩
  | vmEnter =>
    obtain ⟨F, hRun, hCode, hFlag, hEnter⟩ := hE
    exact VmEptState.vmEnterEntryS3 (MR := MR) hARI hAT hVA hCap hnd hT hRef hDL hFpu hFW hmrt hmb hmax htu J
      F.ni F.nq hRun hM F.mr F.vmt F.off F.dom F.fo F.idle hCode hFlag hEnter
  | irq a' w =>
    obtain ⟨hres, hnq, hTime, hOff, hMask, hDom, hFo, hIdle, hw⟩ := hE
    exact VmEptState.interruptEntryS3 (MR := MR) J hARI hAT hVA hM hMK hIA hPA hnd hT hRef hDL hFpu hFW hmax htu hmrt
      hres hnq hTime hOff hMask hDom hFo hIdle hw
  | vcpu w v b =>
    cases b with
    | true =>
      obtain ⟨hMR, hDom, hFo, hIdle, hw⟩ := hE
      exact VmEptState.vcpuExitStalledS3 (MR := MR) J hARI hAT hVA hM hMK hIA hPA hnd hT hRef hDL hFpu hFW hmax htu
        hMR hDom hFo hIdle hw
    | false =>
      obtain ⟨hni, hnq, hMR, hVT, hOff, hDom, hFo, hIdle, hw⟩ := hE
      exact VmEptState.vcpuExitUnstalledS3 (MR := MR) J hARI hAT hVA hM hMK hIA hPA hnd hT hRef hDL hFpu hFW hmrt hmax
        htu hni hnq hMR hVT hOff hDom hFo hIdle hw
  | sys n c =>
    obtain ⟨hMR, hRun, hn, hflag, St⟩ := hE
    exact J.kernel_entryS3 arI AR MR hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag
      hfan hrcb hT hRef hDL hFpu hFW hStore rfl rfl hMR hRun hn hflag St

end

end Fl4Proofs.P3
