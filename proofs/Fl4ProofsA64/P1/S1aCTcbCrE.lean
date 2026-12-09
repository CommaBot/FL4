/-
P1 (aarch64, A64-P1 Wave-19 slot 3): **the real TCB `CopyRegisters` arm of `decode_invocation` with the VCPU typing** (prefix `tccr_`).

* **`tcb.decode.copyRegsT`**: S1aCCopyRegs' `copyRegsSAt` (`ArmQIAt`, `TabKeepOrZero`, `ArmVsK`, `OSKeep`) with S1aCTcbCrV's walk
  (`BlkOK`, `VcTy`, the state block's base) is an `ArmTPost` (S1aCTcbSusV).
* **`syscall.decode_invocation.copyRegs_armT`**: the `Thread` arm of `decode_invocation` at `TCBCopyRegisters`.
* **`SnArmK`**: S1aCTcbEV's `SnArmT` plus a `Thread` cap with the `TCBCopyRegisters` label; **`SnDecK`**: `SnDecT` over `SnArmK`
  (**`SnDecT.toK`**); **`syscall.decode_invocation.sendArmK`**: the covered arms post `ArmTPost`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecK` (the lookups' facts of the invoked cap). New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbCrV
import Fl4ProofsA64.P1.S1aCTcbEV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Ac Pt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local macro "lbl_neK" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- **TCB CopyRegisters to `ArmTPost`** (module docstring). -/
theorem tcb.decode.copyRegsT (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBCopyRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s r.2.1 ⦄ := by
  have W : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧
        VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq r.2.1 ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
    rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
    try simp only [uncurry_apply_pair]
    iterate 5
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · lbl_neK
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    exact tcb.decode_copy_registers.vcty hA I D P B Y h1 d1 ds1 vk1
  refine WP.spec_mono (WP.spec_and (tcb.decode.copyRegsSAt hA I D P B Y hks hcap hl) W) ?_
  rintro r ⟨⟨hq, htab, avk, osk⟩, hb, hv, hk⟩
  have xv : XV st H OS Vc s r.2.1 := XV.keep avk osk
  have xc : XC st OS Vc s r.2.1 := ⟨ApMap.keep osk, ⟨fun v => v.keepO osk, CapSrc.ofOSK osk⟩, htab⟩
  have hirq : IrqN st (L.ksb r.2.1) r.2.1 := IrqN.ofK I rfl hk I.irq osk
  exact ⟨⟨hq, htab, avk, s, XferSlots.refl s, XV.refl s, Or.inl fun z hz => osk.capA hz, xv⟩,
    hb, xc, xv, fun _ => hv, hirq⟩

/-- **The Thread arm of `decode_invocation` at CopyRegisters posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.copyRegs_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBCopyRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => tcb.decode.copyRegsT hA I D P B Y hks hcap (e.trans hl)

/-- **The arms covered by the `Send` / `NBSend` / `Call` walks with TCB CopyRegisters** (module docstring). -/
def SnArmK (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArmT cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBCopyRegisters

variable (st) in
/-- **The lookups' facts of the invoked cap** (S1aCTcbEV's `SnDecT` over `SnArmK`). **[S]** -/
def SnDecK (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmK cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **`SnDecT` is `SnDecK`**. -/
theorem SnDecT.toK {s : S} {cptr : U64} (h : SnDecT st H Cs OS U Ac s cptr) : SnDecK st H Cs OS U Ac s cptr :=
  fun r1 cap buf info e a b c d f => let ⟨x, y, z⟩ := h r1 cap buf info e a b c d f; ⟨Or.inl x, y, z⟩

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmK (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArmK cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.sendArmT hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact syscall.decode_invocation.copyRegs_armT hA I D P B Y hks hcap a hl len blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
