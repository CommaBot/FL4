/-
P3 (aarch64, A64-P3 Stage 3 assembly): **`sendBodyErrA` with `hSpec` discharged by `decErrSpecA`**.

`JSyscallA.sendBodyErrAllA`: `sendBodyErrA` where the [J] premise `hSpec` (`DecErrSpecA` at every `calling` /
`blocking` / `donate`) is replaced by `JSyscallA.decErrSpecA`'s own premises (listed in that module's docstring;
none new, all taken at the reached state `s`, none `∀ state`). `hKeep` is unchanged. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrAllA
import Fl4ProofsA64.P3.Stage3ReplyErrTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu
  Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Send, NBSend and Call with the decode errors closed from `decErrSpecA`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.sendBodyErrAllA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hArm : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out)
    (K : ArchKeepsA ar AR)
    (hT : ScCfgTimeAgreeA ar a) (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (hv : ∃ vi, ar.virtualization a = ok vi ∧ (vi = 0#u64 ↔ fl4A64Virt = false))
    (hIpa : S2IpaE ar a) (hnum : numDomains = 1)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hCsN : ∀ c ∈ Z.Cs, c.val < n)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsb : ∀ x0 : U64, x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb → sb.val < 64)
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hFI : FinInvA Z.th (L.mem s) σ Z.G) (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (hPtMap : ∀ (cap : capability.Cap) (lbl ptr : U64) (mp : Bool) (asid va : U64), cap = .PageTable ptr mp asid va →
      lbl = fl4_abi.label.ARMPageTableMap →
      UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    (hFrMap : ∀ (cap : capability.Cap) (lbl fp : U64) (sz : capability.FrameSize) (rt : U64) (dev mp e : Bool)
      (asid va : U64), cap = .Frame fp sz rt dev mp e asid va → lbl = fl4_abi.label.ARMPageMap → FrPlA sz fp mp asid)
    (hFrSub : ∀ (cap : capability.Cap) (lbl : U64) (cte : CslotPtr) (fp : U64) (sz : capability.FrameSize) (rt : U64)
      (dev mp e : Bool) (asid va : U64), cap = .Frame fp sz rt dev mp e asid va →
      lbl = fl4_abi.label.ARMPageDeriveSubframe → sz = capability.FrameSize.Large → dev = false →
      (fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp) ∧
      ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
        OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s) w)) →
        isFrameA (capAtA (L.mem s) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch)
    (hAsidAssign : ∀ (cap : capability.Cap) (lbl p base : U64), cap = .AsidPool p base →
      lbl = fl4_abi.label.ARMASIDPoolAssign →
      ∀ u ∈ OS, ∀ k root oldAsid oldVa, capA st s u = assignUnmappedA k root oldAsid oldVa →
        UnmRootAssignA k (L.mem s) σ root)
    (hNoS2 : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r d mp ept asid va, capA st s (exAtA e 0) = .Frame p sz r d mp ept asid va → ept = false)
    (hAgreeWS : ∀ info buf (e : Array obj.Slot 3#usize), msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ p sz r mp ept asid va off mask, capA st s (exAtA e 0) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    (hAgreeRun : ∀ buf, msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ∀ p sz r mp ept asid va off mask, capA st s (sbWordA (L.curW s)) = .Frame p sz r false mp ept asid va →
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok off → msg.syscall_arg st s (L.curW s) buf 1#u64 = ok mask →
      mask ≠ 0#u64 → FrameInputAgreeA st s σ (wa p off))
    (hKeep : ∀ calling blocking donate,
      DecErrKeepA st ar AR Z s a blocking calling donate (L.mem s (regWA (L.curW s) layout.reg.CAP)) (fun _ => True))
    (hPre : ∀ calling blocking donate s' a' τ,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') → A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ PreExitA τ →
      syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m) (fl4PreemptionPath pending) τ r.2 ⦄) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) true) call)) σ r ⦄ :=
  J.sendBodyErrA (hCnt := hCnt) hA hM hPl hfm hIP call hc hFault hArm
    (fun _ _ _ => J.decErrSpecA hA hM hPl K hIP hT hP hAK hfm hfan hv hIpa hnum hCs hCsN h1 hsb hYAs hFI hcO hD hPtMap hFrMap
      hFrSub hAsidAssign hNoS2 hAgreeWS hAgreeRun) hKeep hPre

end

end

end Fl4ProofsA64.P3.ReplyErr
