/-
P1 (aarch64, A64-P1 completion, stage 1 (a16)): **the S1a step over every decode arm proved so far**.

* **`S1aStepR2K.ofKeep'`**: S1aCKeep's `S1aStepR2K.ofKeep` with the deletion facts' frame set `Uq` (the `VrOK` /
  `FrUb` that `ArmVsK` reads) apart from the column's `Ub`, as in `s1aStepR2K`.
* **`DecArmS1aC`**: the arms added by this wave — the rejected invocations (S1aCRej), the unknown TCB / SchedContext
  labels (S1aCStall), TCB WriteFPU, SetTimer, BindNotification, Resume, WriteRegisters, CopyRegisters, CNode
  CancelBadgedSends, SchedContext Bind and YieldTo, SchedControl ConfigureFlags (S1aCSchedCtlD), the Reply cap
  (S1aCReplyA; closed by **`S1aStepR2K.ofXfer2`**: R2's image and the separation once per transfer).
  **`DecArmS1aAll`** := `DecArmS1aH ∨ DecArmS1aC`.
* **`syscall.decode_invocation.s1aStepR2All`**: `s1aStepR2K`'s statement over `DecArmS1aAll` (a sibling;
  `DecArmS1aH` and `s1aStepR2K` unchanged). The `DecArmS1aH` arms by `s1aStepR2K`; the new arms export
  `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` (a rejected arm the unchanged state), closed by `ofKeep'`.

Not covered: Frame DeriveSubframe (left out by ruling: `FrameOK`'s exact-size `FrObj`, MdbVsGaQ's `SysL.sub_false`).

Named premises: those of `s1aStepR2K` ([P] `P0.ArchTotal`, `MaxSpi`, `ArchPlat`, `KTab`). Case fact [J] `hScC` (cap
well-formedness, on the SchedControl arm only; producer: the future cap-typing column): the invoked SchedControl
cap's core is a core and a non-null extra slot's SchedContext cap carries its object's size.
-/
import Fl4ProofsA64.P1.S1aCKeep
import Fl4ProofsA64.P1.S1aCRej
import Fl4ProofsA64.P1.S1aCStall
import Fl4ProofsA64.P1.S1aCFpu
import Fl4ProofsA64.P1.S1aCTimer
import Fl4ProofsA64.P1.S1aCNtfnBind
import Fl4ProofsA64.P1.S1aCCbs
import Fl4ProofsA64.P1.S1aCRestart
import Fl4ProofsA64.P1.S1aCRegs
import Fl4ProofsA64.P1.S1aCCopyRegs
import Fl4ProofsA64.P1.S1aCScBind
import Fl4ProofsA64.P1.S1aCYieldTo
import Fl4ProofsA64.P1.S1aCSchedCtlD
import Fl4ProofsA64.P1.S1aCReplyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt Uq : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`S1aStepR2K.ofKeep` with the deletion facts' own frame set** (module docstring). -/
theorem S1aStepR2K.ofKeep' {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt) (fu : FrUb st Uq OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt vr fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    R.ofImage mem.1 vs (.ofSame R.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C))
  have kc' := S1aCapCol.ofOSK slots Kc
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact ⟨H, OS, Vc, Ub', Pt, ⟨arm.1, arm.2.1, hsub, arm.2.2.2.1 vcc, hC, hK, arm.ptCap R.pageTables,
    arm.hvPt R.hvPt, R.footprint, arm.devFr Df, R'.highHeaders, arm.eptPlaced R.eptRoots,
    arm.ptCap R.pageObjects, arm.hvObjects R.highObjects⟩, sep.keep slots, R'.ex, col⟩

/-- **The S1a step post from two transfers' slot facts** (the Reply arm: R2's image and the separation applied
per transfer, the column by `S1aColU`). -/
theorem S1aStepR2K.ofXfer2 {s q : S}
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt) (fu : FrUb st Uq OS s)
    (vcc : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s)
    (Df : DevFrAl st OS s) (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n q := by
  obtain ⟨arm, tab, mem, m, x1, v1, x2, v2⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt vr fu
  have Rm : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n m :=
    R.ofImage v1.1.1 (v1.1.2 Uq Pt vr fu) (x1.s1aImage R.capRefs.refs)
  have vr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb m) Pt := by rw [v1.1.1]; exact vr
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    Rm.ofImage v2.1.1 (v2.1.2 Uq Pt vr' (v1.2 Uq fu)) (x2.s1aImage Rm.capRefs.refs)
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C))
  have col : S1aHiK st OS Kt KLv q := KC.keep ⟨EdgeKeepOn.ofVsKeep R vs, arm.hiRoots R.highHeaders⟩
  exact ⟨H, OS, Vc, Ub', Pt, ⟨arm.1, arm.2.1, hsub, arm.2.2.2.1 vcc, hC, hK, arm.ptCap R.pageTables,
    arm.hvPt R.hvPt, R.footprint, arm.devFr Df, R'.highHeaders, arm.eptPlaced R.eptRoots,
    arm.ptCap R.pageObjects, arm.hvObjects R.highObjects⟩, x2.ktUt (x1.ktUt sep), R'.ex, col⟩

/-- **The arms added by the completion wave** (module docstring). -/
def DecArmS1aC (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmRej cap lbl ∨
  (∃ t, cap = .Thread t ∧ UnknownTcbLbl lbl) ∨
  (∃ p b, cap = .SchedContext p b ∧ UnknownScLbl lbl) ∨
  (∃ t, cap = .Thread t ∧ (lbl = fl4_abi.label.TCBWriteFPU ∨ lbl = fl4_abi.label.TCBSetTimer ∨
    lbl = fl4_abi.label.TCBBindNotification ∨ lbl = fl4_abi.label.TCBResume ∨
    lbl = fl4_abi.label.TCBWriteRegisters ∨ lbl = fl4_abi.label.TCBCopyRegisters)) ∨
  (capFam cap = .cnode ∧ lbl = fl4_abi.label.CNodeCancelBadgedSends) ∨
  (∃ p b, cap = .SchedContext p b ∧ (lbl = fl4_abi.label.SchedContextBind ∨
    lbl = fl4_abi.label.SchedContextYieldTo)) ∨
  (∃ cpu, cap = .SchedControl cpu) ∨
  (∃ p g, cap = .Reply p g)

/-- **Every arm proved to reach the S1a step post** (module docstring). -/
def DecArmS1aAll (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmS1aH cap lbl ∨ DecArmS1aC cap lbl

set_option maxHeartbeats 4000000 in
/-- **The S1a step over `DecArmS1aAll`** (module docstring): `s1aStepR2K`'s hypotheses, its post. -/
theorem syscall.decode_invocation.s1aStepR2All (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (KT : KTab ar Kt KLv) {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1aAll cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hScC : ∀ cpu, cap = .SchedControl cpu → cpu ∈ Cs ∧
      ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (sep : S1aKtUt st OS Kt s)
    (Df : DevFrAl st OS s) (KC : S1aHiK st OS Kt KLv s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ⦄ := by
  rcases hc with hc | hc
  · exact syscall.decode_invocation.s1aStepR2K hA hM hPl KT I hPI D P B Y hcap hks hfm hPN C Kc hal a hc hIq hSC
      mcp cs fh R sep Df KC len blk call don fp buf
  have keep : ∀ {m : Result ((core.result.Result Unit error.Exc) × S × A)},
      m ⦃ _ s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄ → m ⦃ _ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie hPl.ipa s' ⦄ := fun t =>
    WP.spec_mono t fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact S1aStepR2K.ofKeep' d I.del.vr I.fu I.vcc C Kc Df R sep KC
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  rcases hc with hr | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨t, rfl, hl | hl | hl | hl | hl | hl⟩ | ⟨hf, hl⟩ |
    ⟨p, b, rfl, hl | hl⟩ | ⟨cpu, rfl⟩ | ⟨p, g, rfl⟩
  · refine WP.spec_mono (syscall.decode_invocation.rejected_eq hA hcap P.src B a hr len blk call don fp buf)
      fun r e => ?_
    obtain ⟨_, s', _⟩ := r
    have e' : s' = s := e
    subst e'
    exact S1aStepR2K.ofKeep' ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s', ArmVsK.refl s', OSKeep.rfl' s'⟩
      I.del.vr I.fu I.vcc C Kc Df R sep KC
  · exact keep (syscall.decode_invocation.unknownTcb_armS hA I D P B Y a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.unknownSc_armS hA I D P B Y a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.writeFpu_armS hA I D P B Y a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.setTimer_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.bindN_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.resume_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.writeRegs_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.copyRegs_armS hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.cbs_armS I D P B Y hks hSA hcap hf a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.scBind_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · exact keep (syscall.decode_invocation.scYieldTo_armS hA I D P B Y hks hSA hcap a hl len blk call don fp buf)
  · obtain ⟨hcpu, hsz⟩ := hScC cpu rfl
    exact keep (syscall.decode_invocation.schedControl_armS hA I D P B Y hks hcpu hsz a lbl len blk call don fp buf)
  · exact WP.spec_mono (syscall.decode_invocation.reply_armS hA I D P B Y hks a lbl len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aStepR2K.ofXfer2 d I.del.vr I.fu I.vcc C Df R sep KC

end Fl4ProofsA64.P1.W7.R.ST
