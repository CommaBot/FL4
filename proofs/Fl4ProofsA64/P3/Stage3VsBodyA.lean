/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the closed Send / NBSend / Call bodies of the VSpace arm groups**, the
VSpace counterparts of `JSyscallA.cnodeCopyBodyA`. Each takes `JSyscallA`, the platform, the case selector `hSel`
and the other lines' `hFault` / `hErr` / `hPre`; the arm inputs come from the run and the record
(`P3/Stage3VsRunA`).

* `JSyscallA.sendBodyRunA`: the body from a member at each successful decode and no preempted decode.
* `frameUnmapBodyA`, `ptUnmapBodyA`, `ptMapS1BodyA`, `frameMapBodyA` (Stage-1 root and high window),
  `asidAssignBodyA`.

Named premises: [J] `JSyscallA`, `hFault`, `hErr`, `hPre`; inside `hSel`, [J] the high-window canonical cap
(`ptUnmapBodyA`), the device-frame window (`frameMapBodyA`) and `hKt` (`asidAssignBodyA`); open cases inside `hSel`:
`ptr ∉ Z.S1` (`ptMapS1BodyA`) and Stage-2 tables (`ptr ∉ Z.T2`). [P] `ArchKeepsA`, `S2IpaE`. New module.

`ptMapS1BodyA` covers no table made by `Retype` (see `P3/Stage3VsRunA`).
-/
import Fl4ProofsA64.P3.Stage3VsRunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
variable (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
  (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
  (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep : Bool) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
  (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
variable (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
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
  (hPre : ∀ calling blocking donate s' a' τ,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') → A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' τ m →
      syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m) (fl4PreemptionPath pending) τ r.2 ⦄)
  (hCnt : Sched.CounterStepA σ)
include hA hM hPl J hCnt hfm hIP hc hFault hErr hPre

set_option maxHeartbeats 1000000

/-- **Send, NBSend and Call from a scope member at each successful decode** (module docstring): the decode of this
case is never preempted. -/
theorem JSyscallA.sendBodyRunA [PlainStore st]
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
        calling donate false buf e = ok (r0, s0, a0) →
      (∀ x, r0 = .Err x → x ≠ error.Exc.Preempted) ∧
        (r0 = .Ok () → ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m hPl.ipa
          info.label (msgLenA info buf) r1.slot blocking calling donate false buf e Out)) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyScopeA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault
    (fun calling blocking donate h info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec
        hgood => by
      obtain ⟨np, mem⟩ := hArm calling blocking donate h info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
        r0 s0 a0 hdec
      refine DispScopeA.of4 (mem ?_)
      cases r0 with
      | Ok u => cases u; rfl
      | Err x => exact absurd (hgood x rfl) (np x rfl))
    hErr hPre

/-- **`ARMPageUnmap` of a frame cap end to end**, every case (module docstring). -/
theorem JSyscallA.frameUnmapBodyA [PlainStore st]    (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a)
    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMPageUnmap ∧
        ∃ fp sz rt dev mp isEpt asid va, capA st s r1.slot = .Frame fp sz rt dev mp isEpt asid va) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr hPre
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, fp, sz, rt, dev, mp, isEpt, asid, va, hcap⟩ :=
        hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      have h := hdec
      rw [hcap, decodeFrame_programA, hlab] at h
      have hr0 := frameUnmap_okA (st := st) ar s a _ _ _ _ _ _ _ _ _ _ _ _ _ h
      refine ⟨fun x hx => (?_ : False).elim, fun _ => J.frameUnmap_runA hA hM hPl hfm Q hlab K hIpa hcap⟩
      rw [hr0] at hx
      cases hx)

/-- **`ARMPageTableUnmap` end to end** (module docstring). -/
theorem JSyscallA.ptUnmapBodyA [PlainStore st]    (K : ArchKeepsA ar AR) (hIpa : S2IpaE ar a)
    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMPageTableUnmap ∧
        ∃ ptr mp asid va, capA st s r1.slot = .PageTable ptr mp asid va ∧ (mp = true → ptr ∉ Z.T2) ∧
          (mp = true → 0xffff000000000000 ≤ va.val → c = absCapA (capA st s r1.slot))) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr hPre
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, ptr, mp, asid, va, hcap, hT2, hcan⟩ :=
        hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      refine ⟨fun x hx => ?_, fun hr => ?_⟩
      · have h := hdec
        rw [hcap, decodePt_programA, hlab, hx] at h
        exact ptUnmap_npA (st := st) ar s a _ _ _ _ _ _ _ _ x _ h
      · rw [hr] at hdec
        exact J.ptUnmap_runA hA hM hPl hfm Q hlab K hIpa hcap hT2 hcan hdec)

/-- **`ARMPageTableMap` into a Stage-1 root end to end** (module docstring). -/
theorem JSyscallA.ptMapS1BodyA [PlainStore st]    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMPageTableMap ∧
        ∃ ptr mp asid va, capA st s r1.slot = .PageTable ptr mp asid va ∧ ptr ∉ Z.S1 ∧ ptr ∉ Z.T2 ∧
          (∀ p l mp asid va, capA st s (exAtA e 0) ≠ .Ept p l mp asid va) ∧
          (∀ p mp asid, capA st s (exAtA e 0) ≠ .HighVSpace p mp asid)) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr hPre
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, ptr, mp, asid, va, hcap, hnt, hT2, hS1, hHi⟩ :=
        hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      refine ⟨fun x hx => ?_, fun hr => ?_⟩
      · have h := hdec
        rw [hcap, decodePt_programA, hlab, hx] at h
        exact ptMap_npA (st := st) ar s a _ _ _ _ _ _ _ _ (exAtA_idx0 e) hS1 hHi x _ h
      · rw [hr] at hdec
        exact J.ptMapS1_recA hA hM hPl hfm Q hlab hcap (exAtA_idx0 e) hS1 hHi hnt hT2 hdec)

/-- **`ARMPageMap` into a Stage-1 root or the high window end to end** (module docstring). -/
theorem JSyscallA.frameMapBodyA [PlainStore st]    (K : ArchKeepsA ar AR)
    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMPageMap ∧
        ∃ fp sz rt dev mp asid va, capA st s r1.slot = .Frame fp sz rt dev mp false asid va ∧
          (dev = true → (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val < 2 ^ 44) ∧
          (∀ p l mp asid va, capA st s (exAtA e 0) ≠ .Ept p l mp asid va)) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr hPre
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, fp, sz, rt, dev, mp, asid, va, hcap, hdev, hS1⟩ :=
        hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      refine ⟨fun x hx => ?_, fun hr => ?_⟩
      · have h := hdec
        rw [hcap, decodeFrame_programA, hlab, hx] at h
        exact frameMap_npA (st := st) ar s a _ _ _ _ _ _ _ _ _ _ _ _ (exAtA_idx0 e) hS1 x _ h
      · rw [hr] at hdec
        by_cases hhi : ∃ p mp asid, capA st s (exAtA e 0) = .HighVSpace p mp asid
        · obtain ⟨p1, mp1, asid1, hx0c⟩ := hhi
          exact J.frameMapHi_runA hA hM hPl hfm Q hlab K hcap hdev (exAtA_idx0 e) hx0c hdec
        · exact J.frameMapS1_recA hA hM hPl hfm Q hlab K hcap hdev (exAtA_idx0 e) hS1
            (fun p mp asid h => hhi ⟨p, mp, asid, h⟩) hdec)

/-- **`ARMASIDPoolAssign` end to end** (module docstring). -/
theorem JSyscallA.asidAssignBodyA [PlainStore st]    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMASIDPoolAssign ∧
        ∃ p base, capA st s r1.slot = .AsidPool p base ∧
          -- [J] (record edit #8) assigning a high window keeps the buffers off the VSpace words
          ∀ (block calling cd : Bool) (y : U64) (mp : Bool) (asid : U64),
            capA st s (exAtA e 0) = .HighVSpace y mp asid →
            ∀ s3 : S, syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign (msgLenA info buf)
                r1.slot (.AsidPool p base) block calling cd false buf e = ok (core.result.Result.Ok (), s3, a) →
              ∀ (T : Set U64) (Lv' : U64 → Nat), VsTyR st (L.ksb s3) (PoolSet st Pp s3) ∅ (Z.S1 ∪ T) Lv' s3 →
              ∀ b, BufW Bf b → ¬ VsR (L.ksb s3) (utVsPtA st Pp (Z.S1 ∪ T) Lv' s3) b) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr hPre
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, p, base, hcap, hKt⟩ := hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      refine ⟨fun x hx => ?_, fun hr => ?_⟩
      · have h := hdec
        rw [hcap, decodePool_programA, hlab, hx] at h
        exact asidAssign_npA (st := st) ar s a _ _ _ _ _ _ _ x _ h
      · rw [hr] at hdec
        refine J.asidAssign_runA hA hM hPl hfm Q hlab hcap (fun x0 y mp asid hx0 hv => ?_) hdec
        have ex : x0 = exAtA e 0 := okinj (hx0.symm.trans (exAtA_idx0 e))
        exact hKt blocking calling donate y mp asid (ex ▸ hv))

end

end

end Fl4ProofsA64.P3
