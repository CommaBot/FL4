/-
P4 (DESIGN.md §9), X2 W4, x86: **`ArmRest` for thread caps**: `DecPost` of every TCB invocation label through a held thread cap (`fl4DecodeTcbInvocation`:
FL4's `SetFlags`, the extension labels, else l4v's `decodeTcbInvocation`), joining the decoder's inversion to the performed arm
(`AcTcbRegs`, `AcDecodeTcbCapsS3b`, `AcDecodeTcbSchedS3b`, `AcPerformTcbS3b`, `AcPerformTcbArmsS3b`, `AcReplyKernelS3b`, `AcTcbFl4`).
x86 has no reply tail in the perform step (it is in the shell: `replyTail`), no `SetHighVSpace`/VCPU.
Hooks (`TcbHooks`, named premises, the W3 chain): `FinRest`/`ArchFinOk` (S2f), `susp` (the c1 triple of `suspend`, with the side invariant `G`),
`restart`, `sched` (the scheduling arm), `hG` (`G` at the perform state from `FinK''` and `Carry`). `FpuBankP`: `setFlags`.
-/
import Fl4Proofs.P4.AcArmRestNtfn
import Fl4Proofs.P4.AcDecodeTcbCapsS3b
import Fl4Proofs.P4.AcDecodeTcbSchedS3b
import Fl4Proofs.P4.AcPerformTcbArmsS3b
import Fl4Proofs.P4.AcTcbFl4
import Fl4Proofs.P4.AcTcbRegs

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- The scheduling arm of the TCB invocations (`SetPriority`/`SetMCPriority`/`SetSchedParams`). -/
def SchedHook (aag : PASX L) : Prop :=
  ∀ (σ0 σp0 : State Unit) (t00 t : ObjRef), aag.mayEditReadyQueues → FinRest aag FinK'' → ArchFinOk aag FinK'' →
    PasRefined aag σp0 → FinK'' σ0 → AcInvQA σ0 → Carry t00 σ0 σp0 → aag.objAbs t = aag.subject →
    ∀ inv, SchedOk aag t inv → ∀ (block call donate : Bool) (y : Except Unit (List Data) × State Unit),
      y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp0).1 →
      Integrity aag σp0 y.2 ∧ PasRefined aag y.2

/-- The hooks of the TCB arms (module docstring). -/
structure TcbHooks (aag : PASX L) (G : State Unit → Prop) : Prop where
  fin : FinRest aag FinK''
  archFin : ArchFinOk aag FinK''
  susp : ∀ t, aag.objAbs t = aag.subject →
    IV aag (fun s => PasRefined aag s ∧ G s) (suspend t : SMonad Unit Unit) (fun _ s => PasRefined aag s)
  restart : ∀ t, aag.objAbs t = aag.subject → PIV aag (restart t : SMonad Unit Unit)
  sched : SchedHook aag
  hG : ∀ (σ0 σp0 : State Unit) (t0 : ObjRef), FinK'' σ0 → Carry t0 σ0 σp0 → G σp0

theorem decodeFl4SetFlags_eq {σ : State Unit} {args : List Data} {t : ObjRef} {inv : Fl4TcbInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4SetFlags args t : SEMonad Unit Fl4TcbInvocation) σ).1) :
    ∃ c s, inv = .setFlags t c s := by
  unfold decodeFl4SetFlags at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, _, (returnOkE_ok h1).1⟩

theorem decodeFl4SetTimer_eq {σ : State Unit} {args : List Data} {t : ObjRef} {inv : Fl4TcbInvocation}
    {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFl4SetTimer args t : SEMonad Unit Fl4TcbInvocation) σ).1) :
    ∃ d b, inv = .setTimer t d b := by
  unfold decodeFl4SetTimer at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, _, (returnOkE_ok h1).1⟩

theorem decodeSetTlsBase_eq {σ : State Unit} {args : List Data} {cap : Cap} {inv : TcbInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeSetTlsBase args cap : SEMonad Unit TcbInvocation) σ).1) :
    ∃ b, inv = .setTLSBase (objRefOf cap) b := by
  unfold decodeSetTlsBase at h
  obtain ⟨-, h1⟩ := bindE_when h
  exact ⟨_, (returnOkE_ok h1).1⟩

theorem OkP.ite' {α : Type} {P : α → Prop} {c : Prop} {inst : Decidable c} {A B : SEMonad Unit α}
    (h1 : OkP P A) (h2 : OkP P B) : OkP P (@ite _ c inst A B) := fun σ x hx a ha => by
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1 σ x hx a ha
  · rw [if_neg hc] at hx; exact h2 σ x hx a ha

theorem decodeBp_target (buf : Option ObjRef) (t : ObjRef) :
    OkP (fun i => ∃ bp v ty sz rw, i = .setBreakpoint t bp v ty sz rw) (decodeFl4SetBreakpoint buf t : SEMonad Unit _) := by
  unfold decodeFl4SetBreakpoint
  repeat' (first
    | exact OkP.returnOk _ ⟨_, _, _, _, _, rfl⟩
    | simp only [letFun]
    | refine OkP.ite' ?_ ?_
    | refine OkP.bind (fun _ => ?_))

theorem decodeGetBp_target (buf : Option ObjRef) (t : ObjRef) :
    OkP (fun i => ∃ bp, i = .getBreakpoint t bp) (decodeFl4GetBreakpoint buf t : SEMonad Unit _) := by
  unfold decodeFl4GetBreakpoint
  repeat' (first
    | exact OkP.returnOk _ ⟨_, rfl⟩
    | refine OkP.bind (fun _ => ?_))

theorem decodeUnsetBp_target (buf : Option ObjRef) (t : ObjRef) :
    OkP (fun i => ∃ bp, i = .unsetBreakpoint t bp) (decodeFl4UnsetBreakpoint buf t : SEMonad Unit _) := by
  unfold decodeFl4UnsetBreakpoint
  repeat' (first
    | exact OkP.returnOk _ ⟨_, rfl⟩
    | refine OkP.bind (fun _ => ?_))

theorem decodeSingleStep_target (buf : Option ObjRef) (t : ObjRef) :
    OkP (fun i => ∃ bp n, i = .configureSingleStepping t bp n) (decodeFl4ConfigureSingleStepping buf t : SEMonad Unit _) := by
  unfold decodeFl4ConfigureSingleStepping
  repeat' (first
    | exact OkP.returnOk _ ⟨_, _, rfl⟩
    | refine OkP.bind (fun _ => ?_))

section tcb
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU h

/-- **A TCB invocation** through a held thread cap, every label. `hnw`: a held frame cap's range does not wrap
(`FrameNoWrapA` [J-pending, S3b]); `HK`: the hooks. -/
theorem decPost_thread [FpuBankP] (hm : aag.mayEditReadyQueues) {G : State Unit → Prop} (HK : TcbHooks aag G)
    {t0 : ObjRef} (hc : cap = .threadCap t0)
    (hnw : ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → ∀ dev p R mt sz md, a = .pageCap dev p R mt sz md →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  have hcap : HeldOwned aag σ (.threadCap t0) := HeldOwned.of_slot LU.cap.own LU.cap.cap
  have ht : aag.objAbs t0 = aag.subject := hcap.threadCap F.pas
  have ht' : aag.objAbs (objRefOf (Cap.threadCap t0)) = aag.subject := ht
  have hx : ∀ c ∈ ex, HeldOwned aag σ c.1 := fun c hcm =>
    HeldOwned.of_slot (LU.extra c hcm).own (LU.extra c hcm).cap
  have hnw' : ∀ c ∈ ex, ∀ dev base R mt sz md, c.1 = .archObjectCap (.pageCap dev base R mt sz md) →
      base.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64 := fun c hcm dev base R mt sz md e =>
    hnw c hcm _ e dev base R mt sz md rfl
  have hEx : ExHeld aag σ ex := by
    intro c hcm
    exact ⟨(LU.extra c hcm).own, (LU.extra c hcm).cap, ⟨fun dev p R mt sz md e => hnw' c hcm dev p R mt sz md e,
      F.kk.k.capVa c.1 ⟨c.2, (LU.extra c hcm).holder, (LU.extra c hcm).cap⟩⟩⟩
  have hg : G σp := HK.hG σ σp σ.curThread F.kk C
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  unfold fl4DecodeTcbInvocation at ho
  by_cases hf : genInvocationType label = .tcbSetFlags
  · rw [if_pos hf] at ho
    obtain ⟨inv, eo, hi⟩ := liftME_ok ho
    subst eo
    obtain ⟨c, s, rfl⟩ := decodeFl4SetFlags_eq hi
    unfold fl4PerformInvocation at hy
    exact invokeFl4Tcb_setFlags_pive ht' c s σp hpp y hy
  rw [if_neg hf] at ho
  rcases hxl : fl4TcbExtLabelOf label with _ | l
  · simp only [hxl] at ho
    obtain ⟨inv, eo, hi⟩ := liftME_ok ho
    subst eo
    unfold decodeTcbInvocation at hi
    cases hg' : genInvocationType label <;> rw [hg'] at hi
    case tcbReadRegisters =>
      obtain ⟨-, f, n, e, rfl⟩ := decodeReadRegisters_ok hi
      unfold fl4PerformInvocation at hy
      exact fl4InvokeTcb_readRegisters_pive ht (HK.susp t0 ht) f n e σp hpp hg y hy
    case tcbWriteRegisters =>
      obtain ⟨-, f, vs, e, rfl⟩ := decodeWriteRegisters_ok hi
      exact perform_tcb_writeRegisters hm hpp ht (HK.restart t0 ht) f vs e hy
    case tcbCopyRegisters =>
      obtain ⟨-, src, a1, b1, c1, d1, e1, rfl, hmem⟩ := decodeCopyRegisters_ok hi
      obtain ⟨x, hxm, ex'⟩ := List.mem_map.1 hmem
      have hs : aag.objAbs src = aag.subject := by
        have := hx x hxm
        rw [ex'] at this
        exact this.threadCap F.pas
      exact perform_tcb_copyRegisters hm hpp hs ht (HK.susp src hs) hg (HK.restart t0 ht) a1 b1 c1 d1 e1 hy
    case tcbSuspend =>
      have e := (returnOkE_ok hi).1
      subst e
      exact perform_tcb_suspend hpp (HK.susp t0 ht) hg hy
    case tcbResume =>
      have e := (returnOkE_ok hi).1
      subst e
      exact perform_tcb_resume hpp (HK.restart t0 ht) hy
    case tcbConfigure =>
      exact perform_tcb_caps hm HK.fin HK.archFin hpp F.kk C ht (configure_ok F.pas hEx ht' hi) hy
    case tcbSetSpace =>
      exact perform_tcb_caps hm HK.fin HK.archFin hpp F.kk C ht (setSpace_ok F.pas hEx ht' hi) hy
    case tcbSetTimeoutEndpoint =>
      exact perform_tcb_caps hm HK.fin HK.archFin hpp F.kk C ht (timeoutEp_ok F.pas hEx ht' hi) hy
    case tcbSetIPCBuffer =>
      exact perform_tcb_caps hm HK.fin HK.archFin hpp F.kk C ht (ipcBuffer_ok F.pas hEx ht' hi) hy
    case tcbSetPriority =>
      exact HK.sched σ σp σ.curThread t0 hm HK.fin HK.archFin hpp F.kk F.ipc.q C ht _ (decodeSetPriority_ok hi)
        blocking calling donate _ hy
    case tcbSetMCPriority =>
      exact HK.sched σ σp σ.curThread t0 hm HK.fin HK.archFin hpp F.kk F.ipc.q C ht _ (decodeSetMcpriority_ok hi)
        blocking calling donate _ hy
    case tcbSetSchedParams =>
      exact HK.sched σ σp σ.curThread t0 hm HK.fin HK.archFin hpp F.kk F.ipc.q C ht _
        (decodeSetSchedParams_ok F.pas hEx ht' hi) blocking calling donate _ hy
    case tcbBindNotification =>
      exact perform_tcb_bindNotification F.pas hpp hcap hx hi hy
    case tcbUnbindNotification =>
      exact perform_tcb_unbindNotification F.pas hpp hcap hi hy
    case tcbSetTLSBase =>
      obtain ⟨b, rfl⟩ := decodeSetTlsBase_eq hi
      exact perform_tcb_setTLSBase hm hpp ht b hy
    case tcbSetFlags => exact absurd hg' hf
    all_goals exact absurd hi throw_no
  · simp only [hxl] at ho
    obtain ⟨inv, eo, hi⟩ := liftME_ok ho
    subst eo
    have hy' := hy
    unfold fl4PerformInvocation at hy'
    cases l
    case setBreakpoint =>
      obtain ⟨bp, v, ty, sz, rw', rfl⟩ := decodeBp_target buffer t0 σ _ hi _ rfl
      exact invokeFl4Tcb_setBreakpoint_pive t0 bp v ty sz rw' σp hpp y hy'
    case getBreakpoint =>
      obtain ⟨bp, rfl⟩ := decodeGetBp_target buffer t0 σ _ hi _ rfl
      exact invokeFl4Tcb_getBreakpoint_pive t0 bp σp hpp y hy'
    case unsetBreakpoint =>
      obtain ⟨bp, rfl⟩ := decodeUnsetBp_target buffer t0 σ _ hi _ rfl
      exact invokeFl4Tcb_unsetBreakpoint_pive t0 bp σp hpp y hy'
    case configureSingleStepping =>
      obtain ⟨bp, n, rfl⟩ := decodeSingleStep_target buffer t0 σ _ hi _ rfl
      exact invokeFl4Tcb_singleStep_pive ht bp n σp hpp y hy'
    case readFpu =>
      exact perform_fl4Tcb_fpu F.pas hpp ht hx hnw' hi hy
    case writeFpu =>
      exact perform_fl4Tcb_fpu F.pas hpp ht hx hnw' hi hy
    case setTimer =>
      obtain ⟨d, b, rfl⟩ := decodeFl4SetTimer_eq hi
      exact invokeFl4Tcb_setTimer_pive t0 d b σp hpp y hy'

end tcb

end

end Fl4Proofs.P4
