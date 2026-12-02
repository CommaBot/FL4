/-
P1 (aarch64, A64-S1A gen 41): the S1A sibling decode posts for deletion and SetSchedParams.
They retain the concrete deletion typing alongside the existing cap-source post, so live
HighVSpace caps are covered by the same roots at entry and exit.
Case fact: `HiDelTy`. No new named premises.
-/
import Fl4ProofsA64.P1.S1aHiDelTcb
import Fl4ProofsA64.P1.S1aHiDelIrq
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS Vc Ub Pt U Ac : Set U64}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local macro "delTyLabel" : tactic => `(tactic| exact lbl_ne_of_val (by simp [
  fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
  fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
  fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
  fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
  fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
  fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
  fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
  fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option hygiene false in
local macro "takeDelTyArm" n:num : tactic => `(tactic| (
  iterate $n:num
    refine spec_ite (fun h => absurd (hl.symm.trans h) ?_) fun _ => ?_
    · delTyLabel
  refine spec_ite (fun _ => ?_) fun h => absurd hl h))

set_option maxHeartbeats 3000000 in
private theorem tcb.decode.install_s1aTy (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64}
    {call : Bool} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s)
    (hl : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
      lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
      lbl = fl4_abi.label.TCBSetTimeoutEndpoint) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => Ty r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  rcases hl with hl | hl | hl | hl | hl
  · takeDelTyArm 1
    unfold tcb.decode_arch
    have hne : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by delTyLabel
    rw [if_neg (fun h => hne (hl.symm.trans h))]
    exact tcb.decode_set_high_vspace.s1aTy I hKZ hPI D P B Y h1 d1 ds1 vk1
  · takeDelTyArm 13
    exact tcb.decode_set_space.s1aTy I hKZ hPI D P B Y h1 d1 ds1 vk1
  · takeDelTyArm 12
    exact tcb.decode_set_ipc_buffer.s1aTy I D P B Y h1 d1 ds1 vk1
  · takeDelTyArm 8
    exact tcb.decode_configure.s1aTy I hKZ hPI D P B Y h1 d1 ds1 vk1
  · takeDelTyArm 14
    exact tcb.decode_set_timeout_endpoint.s1aTy I hKZ hPI D P B Y h1 d1 ds1 vk1

set_option maxHeartbeats 2000000 in
/-- The S1A decode sibling retains the typing on all ten deletion arms. -/
theorem syscall.decode_invocation.del_s1aTy (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64} (hc : DecArmDelQ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => Ty s' ⦄ := by
  have thread {t : U64} (e : cap = .Thread t)
      (h : lbl = fl4_abi.label.TCBSetHighVSpace ∨ lbl = fl4_abi.label.TCBSetSpace ∨
        lbl = fl4_abi.label.TCBSetIPCBuffer ∨ lbl = fl4_abi.label.TCBConfigure ∨
        lbl = fl4_abi.label.TCBSetTimeoutEndpoint) :
      syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => Ty s' ⦄ := by
    subst cap
    exact syscall.decode_invocation.tcbG (Φ := Ty) I.ty a len blk call don fp buf fun _ _ e =>
      tcb.decode.install_s1aTy hA I hKZ hPI D P B Y (by simpa only [e] using h)
  rcases hc with ⟨t, e, hl⟩ | ⟨t, e, hl⟩ | ⟨t, e, hl⟩ | ⟨t, e, hl⟩ | ⟨t, rfl, rfl⟩ |
    ⟨t, e, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨irq, rfl, hl⟩ | ⟨hf, hl⟩
  · exact thread e (Or.inl hl)
  · exact thread e (Or.inr (Or.inl hl))
  · exact thread e (Or.inr (Or.inr (Or.inl hl)))
  · exact thread e (Or.inr (Or.inr (Or.inr (Or.inl hl))))
  · exact syscall.decode_invocation.tcbG (Φ := Ty) I.ty a len blk call don fp buf fun _ _ e => by
      subst e
      exact tcb.decode.setEpt_s1aTy hA I D P B Y fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1
  · exact thread e (Or.inr (Or.inr (Or.inr (Or.inr hl))))
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    refine WP.spec_mono (interrupt.decode_irq_handler.clear_s1aTy I D P B Y a hl (hIq irq rfl (Or.inl hl))) ?_
    rintro ⟨_, _, _⟩ h
    exact h
  · unfold syscall.decode_invocation
    rw [cur_thread_ok, bind_ok]
    refine WP.spec_mono (interrupt.decode_irq_handler.set_s1aTy I D P B Y a hl (hIq irq rfl (Or.inr hl)) hSC) ?_
    rintro ⟨_, _, _⟩ h
    exact h
  · exact syscall.decode_invocation.cnodeRvDel_s1aTy I hKZ hPI D P B Y hcap hf a hl len blk call don fp buf

set_option maxHeartbeats 2000000 in
/-- SetSchedParams retains the concrete typing across deletion and its scheduler tail. -/
theorem syscall.decode_invocation.ssp_s1aTy (hA : P0.ArchTotal ar) {s : S} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    {n : U64} (Hy : ArmDecHyps st H Pt n s (.Thread t)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetSchedParams) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ => Ty s' ⦄ := by
  subst lbl
  refine syscall.decode_invocation.tcbG (Φ := Ty) I.ty a len blk call don fp buf fun _ _ eq => ?_
  subst eq
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 11
    refine spec_ite (fun hc => ?_) fun _ => ?_
    · exfalso
      first | exact hc | (apply hc; contradiction) | exact absurd hc (by delTyLabel)
  refine spec_ite (fun _ => ?_) (fun hc => absurd (by first | rfl | trivial) hc)
  exact WP.spec_mono (tcb.decode_set_sched_params.armQITyAt I hKZ hPI D P B Y hks hcap Hy h1 d1 ds1 vk1)
    fun _ d => d.2.2

set_option maxHeartbeats 2000000 in
/-- Typed deletion preserves every live HighVSpace descriptor. -/
theorem syscall.decode_invocation.delOnly_hi {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap)
    (a : A) {lbl : U64}
    (hd : DecArmDelQ cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  have J := I.forHiDel hPl W
  have z := W.finKZ (hPl := hPl) I
  refine WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.del_armQIAt hA J z hPI D P B Y hcap a hd hIq hSC len blk call don fp buf)
    (syscall.decode_invocation.del_s1aTy hA J z hPI D P B Y hcap a hd hIq hSC len blk call don fp buf)) ?_
  rintro ⟨_, s', _⟩ ⟨arm, hty⟩ hi
  exact HiCap511.ofDelTy W arm.1 hty.2 hi

set_option maxHeartbeats 2000000 in
/-- The deletion family and SetSchedParams preserve every live HighVSpace descriptor. -/
theorem syscall.decode_invocation.armDel_hi {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (Hy : ArmDecHyps st H Pt hPl.ipa s cap) (a : A) {lbl : U64}
    (hc : DecArmDelQ cap lbl ∨ (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSchedParams))
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  have J := I.forHiDel hPl W
  have z := W.finKZ (hPl := hPl) I
  rcases hc with hd | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.delOnly_hi hA hPl I W hPI D P B Y hcap a hd hIq hSC len blk call don fp buf
  · refine WP.spec_mono (WP.spec_and
      (syscall.decode_invocation.ssp_armQIAt hA J z hPI D P B Y hks hcap Hy a hl len blk call don fp buf)
      (syscall.decode_invocation.ssp_s1aTy hA J z hPI D P B Y hks hcap Hy a hl len blk call don fp buf)) ?_
    rintro ⟨_, s', _⟩ ⟨arm, hty⟩ hi
    exact HiCap511.ofDelTy W arm.1 hty.2 hi

end Fl4ProofsA64.P1.W7.R.ST
