/-
P1 (aarch64, A64-P1 completion, stage 1 (a1, a3)): **the rejected invocations** (contract F2, F3, D1, D2).

`DecArmRej`: direct `HighVSpace` invocations; unknown labels of CNode, IRQ handler, Frame, PageTable, ASIDControl,
ASIDPool and VCPU caps; `IoPortControl` and `TdxControl` (their labels are `U64::MAX` on AArch64, so a label below
`2^52`, which `MessageInfo` gives, is rejected); `IoPort`, of which no AArch64 cap exists (`SysL.ci`, `IdP`).
Each returns the state unchanged (`rejected_eq`), hence keeps the S1a step post (`rejected_s1a`).

Named premises: [P] `P0.ArchTotal` (`tdx_active`).
-/
import Fl4ProofsA64.P1.S1aCKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- The invocations `decode_invocation` rejects without writing (module docstring). -/
def DecArmRej (cap : capability.Cap) (lbl : U64) : Prop :=
  (∃ p m a, cap = .HighVSpace p m a) ∨
  (∃ p b c d, cap = .CNode p b c d ∧ (lbl < fl4_abi.label.CNodeRevoke ∨ lbl > fl4_abi.label.CNodeRotate)) ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl ≠ fl4_abi.label.IRQAckIRQ ∧ lbl ≠ fl4_abi.label.IRQSetIRQHandler ∧
    lbl ≠ fl4_abi.label.IRQClearIRQHandler) ∨
  (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧ lbl ≠ fl4_abi.label.ARMPageMap ∧
    lbl ≠ fl4_abi.label.ARMPageUnmap ∧ lbl ≠ fl4_abi.label.ARMPageClean_Data ∧
    lbl ≠ fl4_abi.label.ARMPageInvalidate_Data ∧ lbl ≠ fl4_abi.label.ARMPageCleanInvalidate_Data ∧
    lbl ≠ fl4_abi.label.ARMPageUnify_Instruction ∧ lbl ≠ fl4_abi.label.ARMPageGetAddress ∧
    lbl ≠ fl4_abi.label.ARMPageTestAndClearAccessed ∧ lbl ≠ fl4_abi.label.ARMPageDeriveSubframe) ∨
  (∃ p m a v, cap = .PageTable p m a v ∧ lbl ≠ fl4_abi.label.ARMPageTableUnmap ∧
    lbl ≠ fl4_abi.label.ARMPageTableMap) ∨
  (cap = .AsidControl ∧ lbl ≠ fl4_abi.label.ARMASIDControlMakePool) ∨
  (∃ p b, cap = .AsidPool p b ∧ lbl ≠ fl4_abi.label.ARMASIDPoolAssign) ∨
  (∃ v, cap = .Vcpu v ∧ lbl ≠ fl4_abi.label.ARMVCPUSetTCB ∧ lbl ≠ fl4_abi.label.ARMVCPUInjectIRQ ∧
    lbl ≠ fl4_abi.label.ARMVCPUReadReg ∧ lbl ≠ fl4_abi.label.ARMVCPUWriteReg ∧
    lbl ≠ fl4_abi.label.ARMVCPUAckVPPI ∧ lbl ≠ fl4_abi.label.ARMVCPUReadState ∧
    lbl ≠ fl4_abi.label.ARMVCPUWriteState ∧ lbl ≠ fl4_abi.label.ARMVCPURun) ∨
  ((cap = .IoPortControl ∨ cap = .TdxControl) ∧ lbl.val < 2 ^ 52) ∨
  (∃ f l o, cap = .IoPort f l o)

theorem label_ne_max {lbl : U64} (h : lbl.val < 2 ^ 52) : lbl ≠ core.num.U64.MAX := by
  intro e
  subst e
  simp [core.num.U64.MAX] at h
  rw [show U64.rMax = 18446744073709551615 from rfl] at h
  omega

/-- **A rejected invocation returns the state unchanged.** -/
theorem syscall.decode_invocation.rejected_eq (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hc : obj.Slot.cap st slot s = ok cap)
    (src : slot ∈ OS) (B : SysL st H Cs OS ia ie s) (a : A) {lbl : U64} (hr : DecArmRej cap lbl)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ => s' = s ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  rcases hr with ⟨p, m, x, rfl⟩ | ⟨p, b, c, d, rfl, h⟩ | ⟨irq, rfl, h1, h2, h3⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨p, m, x, v, rfl, h1, h2⟩ |
    ⟨rfl, h⟩ | ⟨p, b, rfl, h⟩ | ⟨v, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨rfl | rfl, h⟩ | ⟨f, l, o, rfl⟩
  · simp [vspace.decode, cur_thread_ok, error.illegal, WP.spec_ok]
  · cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte, cnode.decode]
      rcases h with h | h
      · simp [h, error.illegal, WP.spec_ok]
      · by_cases h' : lbl < fl4_abi.label.CNodeRevoke
        · simp [h', error.illegal, WP.spec_ok]
        · simp [h', h, error.illegal, WP.spec_ok]
    · simp [WP.spec_ok]
  · simp [interrupt.decode_irq_handler, cur_thread_ok, h1, h2, h3, error.illegal, WP.spec_ok]
  · simp [vspace.decode, vspace.decode_frame, vspace.as_frame, vspace.is_cache_label, cur_thread_ok, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, error.illegal, WP.spec_ok]
  · simp [vspace.decode, vspace.decode_page_table, cur_thread_ok, h1, h2, error.illegal, WP.spec_ok]
  · simp [vspace.decode, cur_thread_ok, h, error.illegal, WP.spec_ok]
  · simp [vspace.decode, cur_thread_ok, h, error.illegal, WP.spec_ok]
  · simp [vcpu.decode, h1, h2, h3, h4, h5, h6, h7, h8, error.illegal, WP.spec_ok]
  · have e : lbl ≠ fl4_abi.label.X86IOPortControlIssue := by
      simp only [fl4_abi.label.X86IOPortControlIssue]; exact label_ne_max h
    simp [ioport.decode_control, e, error.illegal, WP.spec_ok]
  · have e1 : lbl ≠ fl4_abi.label.X86TdxControlGetReport := by
      simp only [fl4_abi.label.X86TdxControlGetReport]; exact label_ne_max h
    have e2 : lbl ≠ fl4_abi.label.X86TdxControlExtendRTMR := by
      simp only [fl4_abi.label.X86TdxControlExtendRTMR]; exact label_ne_max h
    have e3 : lbl ≠ fl4_abi.label.X86TdxControlGetQuote := by
      simp only [fl4_abi.label.X86TdxControlGetQuote]; exact label_ne_max h
    simp only [tdx.decode]
    refine WP.spec_bind (hA.tdx_active a) fun act _ => ?_
    cases act <;> simp [e1, e2, e3, error.illegal, WP.spec_ok]
  · have bad := B.ci slot src
    rw [show capA st s slot = .IoPort f l o from okinj ((capA_eq s slot).symm.trans hc)] at bad
    exact (bad.2.2 f l o rfl).elim

/-- **A rejected invocation keeps the S1a step post.** -/
theorem syscall.decode_invocation.rejected_s1a (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hc : obj.Slot.cap st slot s = ok cap)
    (src : slot ∈ OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (fu : FrUb st Ub OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) (a : A) {lbl : U64} (hr : DecArmRej cap lbl)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.rejected_eq hA hc src B a hr len blk call don fp buf) fun r e => by
    obtain ⟨_, s', _⟩ := r
    have e' : s' = s := e
    subst e'
    exact S1aStepR2K.ofKeep ⟨ArmQIAt.refl B Y hb, TabKeepOrZero.refl s', ⟨rfl, fun _ _ _ _ => VsKeep.refl s'⟩,
      fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩ vr fu vcc C Kc Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST
