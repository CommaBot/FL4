/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **`hScope`'s provider**, and the first closed Send / NBSend / Call bodies.

* `JSyscallA.hScopeA`: `JSyscallA.invocationA`'s `hScope` from a scope member at every invocation site (`SiteA`):
  the `InvSpecA` clause is `DispScope4A.invSpecA`. The members come from `P3/Stage3ScopeArmsA`, one theorem per
  scope constructor, whose hypotheses past `hlab` are the arm's inputs.
* `JSyscallA.invocationScopeA`: `invocationA` from such members, with `hP1` discharged (`epiP1A`).
* `JSyscallA.sendBodyScopeA`: `dispatch_syscall` for Send, NBSend and Call, from `JSyscallA` to the record at a
  body's end (`A64RelS3`).
* `JSyscallA.cnodeCopyBodyA`: that body for CNode Copy / Mint / Move / Mutate / Rotate; the arm's inputs come from
  the run and the record (`JSyscallA.cnCopy_armA`, `JSyscallA.cnodeMove_runA`, `P3/Stage3CnArmFactsA`;
  `JSyscallA.cnodeRotate_runA`, `P3/Stage3CnRotFactsA`).

Named plug-ins: `hFault`, `hErr`, `HEnv` (`HPreEnvA`) [J] (`P3/Stage3WrapA`), and for the generic bodies a scope member at each
successful or preempted decode. New module.
-/
import Fl4ProofsA64.P3.Stage3CnRotFactsA
import Fl4ProofsA64.P3.Stage3EpiP1A
import Fl4ProofsA64.P3.Stage3InvSpecL1TopA
import Fl4ProofsA64.P3.Stage3HPreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`invocationA`'s `hScope`** from a scope member at every invocation site (module docstring). -/
theorem JSyscallA.hScopeA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (calling blocking donate : Bool) (cptr : U64)
    (hArm : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out) :
    ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
          (msgLenA info buf) r1.slot blocking calling donate false buf e Out ∧
        ∀ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
          syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
            calling donate false buf e = ok (r, s', a') → Out σ' →
          ∀ (done : Bool), (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted) →
          ∀ (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
            (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
            (args : List Fl4SpecA64.Data),
            getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) →
            (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ = ({(.ok (sl, c, excaps, buffer), σ)}, False) →
            r1.slot = cslotAddrA sl → CapRelA (capA st s r1.slot) c → ExtraOKA Z.th (L.mem s) e excaps →
            AbsSlotA Z.th sl → BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer →
            getCap (Z := Unit) sl σ = ({(c, σ)}, False) →
            lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False) →
            (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False) →
            getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False) →
            InvSpecA calling blocking donate done mi.miLabel args (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer σ σ' := by
  intro info buf r1 e einfo ebuf elr eex r0 s0 a0 hdec0 hgood
  obtain ⟨mi, sl, c, excaps, buffer, argsU, Q⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨Out, h⟩ := hArm info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec0 hgood
  refine ⟨Out, h, ?_⟩
  intro r s' a' σ' hd hOut done hdone mi' sl' c' excaps' buffer' args hmi front hsl hc hok hab hBV gc eib hex gargs
  exact DispScopeA.invSpecA (hCnt := hCnt) hA hM hPl hIP J hfm h einfo r s' a' σ' hd hOut done hdone mi' sl' c' excaps' buffer' args hmi
    front hsl hc hok hab hBV gc eib hex gargs

/-- **`handle_invocation` from scope members** (module docstring). -/
theorem JSyscallA.invocationScopeA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep calling blocking donate : Bool) (cptr : U64)
    (hFault : blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hArm : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out)
    (hErr : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄) :
    syscall.handle_invocation st ar s a calling blocking donate false cptr ⦃ r =>
      ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
        r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧
        A64RelES3 st AR ar hPl.ipa n Z.Cs e r.2.1 r.2.2 τ m Clock ⦄ :=
  J.invocationA (hCnt := hCnt) hA hM hPl hfm rep calling blocking donate cptr hFault
    (J.hScopeA (hCnt := hCnt) hA hM hPl hfm hIP calling blocking donate cptr hArm) hErr (fun _ => epiP1A hA hPl calling)

/-- `invocationScopeA` keeping the current thread at a preemption (`invocation_curA`; P4 S3b). -/
theorem JSyscallA.invocationScope_curA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep calling blocking donate : Bool) (cptr : U64)
    (hFault : blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hArm : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out)
    (hErr : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄) :
    syscall.handle_invocation st ar s a calling blocking donate false cptr ⦃ r =>
      ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
        r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧
        A64RelES3 st AR ar hPl.ipa n Z.Cs e r.2.1 r.2.2 τ m Clock ∧
        (r.1 = .Err error.Exc.Preempted → L.curW r.2.1 = L.curW s) ⦄ :=
  J.invocation_curA (hCnt := hCnt) hA hM hPl hfm rep calling blocking donate cptr hFault
    (J.hScopeA (hCnt := hCnt) hA hM hPl hfm hIP calling blocking donate cptr hArm) hErr (fun _ => epiP1A hA hPl calling)

/-- **Send, NBSend and Call from the syscall-entry record** (module docstring). -/
theorem JSyscallA.sendBodyScopeA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep : Bool) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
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
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out)
    (hErr : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl (L.mem s (regWA (L.curW s) layout.reg.CAP)).bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄)
    (XP : ExitPlatA st ar Z) (HEnv : HPreEnvA st AR ar hPl n Z.Cs m Clock pending s a call) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  have regs := (J.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem s (regWA (L.curW s) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have hta := J.iplaced.n.tcb _ htZ
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  refine sendBody_of_invocationA (st := st) (ar := ar) (a := a)
    (InvRel := fun e s' a' τ => A64RelES3 st AR ar hPl.ipa n Z.Cs e s' a' τ m Clock) call hc (cur_thread_ok s) J.j.1.sch.curThread hk
    (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
    (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
    (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
    (fun calling blocking donate h => ?_) (HPreA.ofEnv hA hPl XP HEnv)
  exact J.invocationScopeA (hCnt := hCnt) hA hM hPl hfm hIP rep calling blocking donate _ (hFault calling blocking donate h)
    (hArm calling blocking donate h) (hErr calling blocking donate h)

/-- **CNode Copy / Mint / Move / Mutate / Rotate end to end** (module docstring). -/
theorem JSyscallA.cnodeCopyBodyA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep : Bool) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    -- the invoked cap is a CNode and the label is Copy, Mint, Move, Mutate or Rotate (24..28; this body's case)
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      (24 ≤ info.label.val ∧ info.label.val ≤ 28) ∧ ∃ p r gs g, capA st s r1.slot = .CNode p r gs g)
    (hErr : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl (L.mem s (regWA (L.curW s) layout.reg.CAP)).bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄)
    (XP : ExitPlatA st ar Z) (HEnv : HPreEnvA st AR ar hPl n Z.Cs m Clock pending s a call) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyScopeA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr _ Q r0 s0 a0 hdec0 hgood => by
      obtain ⟨hlb, p, r, gs, g, hslc⟩ := hSel info buf r1 einfo ebuf elr
      have hr0 : r0 = .Ok () := by
        cases r0 with
        | Ok u => cases u; rfl
        | Err x =>
          exact absurd (hgood x rfl) (J.cnCopy_notPreemptedA Q hslc hlb hdec0)
      subst hr0
      have h21 := lblA_copy; have h25 := lblA_mint; have h26 := lblA_move; have h27 := lblA_mutate
      have h28 := lblA_rotate
      by_cases hrt : info.label = fl4_abi.label.CNodeRotate
      · exact DispScopeA.of4 (J.cnodeRotate_runA hA hM hPl hfm Q hslc hrt hdec0)
      by_cases hcm : info.label = fl4_abi.label.CNodeCopy ∨ info.label = fl4_abi.label.CNodeMint
      · obtain ⟨X⟩ := J.cnCopy_armA Q hslc hcm hdec0
        exact DispScopeA.of4 (J.cnodeCopyArm_scopeA hA hM hPl hfm Q X blocking calling donate)
      · have hmm : info.label = fl4_abi.label.CNodeMove ∨ info.label = fl4_abi.label.CNodeMutate := by
          rw [u64_eq_iffA] at hrt
          rw [u64_eq_iffA, u64_eq_iffA] at hcm ⊢
          omega
        exact DispScopeA.of4 (J.cnodeMove_runA hA hM hPl hfm Q hslc hmm hdec0))
    hErr XP HEnv

end

end

end Fl4ProofsA64.P3
