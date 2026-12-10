/-
P1 (aarch64, A64-P1 Wave-24 slot 2, E2): **the real TCB `ReadRegisters` arm of `decode_invocation` with the VCPU typing**, wired into the
`Send` / `NBSend` and `SysCall` entry shapes (the template is S1aCTcbCrE / S1aKsbWire2).

* **`tcb.decode.readRegsT`**: MdbRegRQ's `readRegsSAt` (`ArmQIAt`, `TabKeepOrZero`, `ArmVsK`, `OSKeep`) with S1aCRrV's walk (`BlkOK`, `VcTy`, the
  state block's base) is an `ArmTPost` (S1aCTcbSusV).
* **`syscall.decode_invocation.readRegs_armT`**: the `Thread` arm of `decode_invocation` at `TCBReadRegisters`.
* **`SnArmK2`**: S1aCTcbCrE's `SnArmK` plus a `Thread` cap with the `TCBReadRegisters` label; **`SnDecK2`**: `SnDecK` over `SnArmK2`
  (**`SnDecK.toK2`**); **`syscall.decode_invocation.sendArmK2`**: the covered arms post `ArmTPost`.
* **`KDec.ofSnK2`**, **`syscall.syscall.{send,call}K2.entK`**: `S1aStepEnt` without `[S] hksb`, over S1aKsbWire's `SnPreG` / `CaPreG`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecK2` (the lookups' facts of the invoked cap, as `SnDecK`). No new kind of premise. New file only.
-/
import Fl4ProofsA64.P1.S1aCRrV
import Fl4ProofsA64.P1.S1aKsbWire2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local macro "lbl_neRR" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- **TCB ReadRegisters to `ArmTPost`** (module docstring). -/
theorem tcb.decode.readRegsT (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBReadRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s r.2.1 ⦄ := by
  have W : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧
        VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq r.2.1 ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
    rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
    try simp only [uncurry_apply_pair]
    iterate 3
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · lbl_neRR
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    exact tcb.decode_read_registers.vcty I D P B Y hks hcap h1 d1 ds1 vk1
  refine WP.spec_mono (WP.spec_and (tcb.decode.readRegsSAt hA I D P B Y hks hcap hl) W) ?_
  rintro r ⟨⟨hq, htab, avk, osk⟩, hb, hv, hk⟩
  have xv : XV st H OS Vc s r.2.1 := XV.keep avk osk
  have xc : XC st OS Vc s r.2.1 := ⟨ApMap.keep osk, ⟨fun v => v.keepO osk, CapSrc.ofOSK osk⟩, htab⟩
  have hirq : IrqN st (L.ksb r.2.1) r.2.1 := IrqN.ofK I rfl hk I.irq osk
  exact ⟨⟨hq, htab, avk, s, XferSlots.refl s, XV.refl s, Or.inl fun z hz => osk.capA hz, xv⟩,
    hb, xc, xv, fun _ => hv, hirq⟩

/-- **The Thread arm of `decode_invocation` at ReadRegisters posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.readRegs_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => tcb.decode.readRegsT hA I D P B Y hks hcap (e.trans hl)

/-- **The arms covered by the `Send` / `NBSend` / `Call` walks with TCB ReadRegisters** (module docstring). -/
def SnArmK2 (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmK cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBReadRegisters

variable (st) in
/-- **The lookups' facts of the invoked cap** (`SnDecK` over `SnArmK2`). **[S]** -/
def SnDecK2 (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmK2 cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **`SnDecK` is `SnDecK2`**. -/
theorem SnDecK.toK2 {s : S} {cptr : U64} (h : SnDecK st H Cs OS U Ac s cptr) : SnDecK2 st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨Or.inl x, y, z⟩

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmK2 (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArmK2 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.sendArmK hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact syscall.decode_invocation.readRegs_armT hA I D P B Y hks hcap a hl len blk call don fp buf

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

theorem KDec.ofSnK2 (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecK2 st H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmK2 hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the `K2` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendK2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecK2 st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecK2 st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnK2 hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the `K2` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callK2.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecK2 st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecK2 st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnK2 hA D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
