/-
P1 (aarch64, A64-S1A gen 40, Architect ruling for gen 40 step 1): **R3's `HiCap511` across the non-VSpace
non-deleting arms that keep the `OS` words** (`DecArmKK3`: S1aArmZ2's `DecArmKK` and TCB SetPriority).

* a64's `…_armQIKAt` tops (MdbArmDf, MdbArmDfB, MdbArmDm, MdbMcpArm, MdbPrioArm) and `cnode_armQIKAt` (MdbCnArmQ)
  export the `ArmVsK` they build as their last conjunct (ruled in place, gen 40); S1aArmZ2's `armKKAt` passes it on.
* **`HiCap511.ofK`**: an `ArmQIAt` step whose memory is an `ArmVsK` step keeps `HiCap511`, at S1A's own placement
  (`DelIn.del.vr`, `DelIn.fu`) with S1aHvPt's `HvPt` (`HvPt.rt`: every `HighVSpace` root in `Pt`); S1aHiCap's
  `HiCap511.ofArmVsK`.
* **`syscall.decode_invocation.armKK3At`**: every `DecArmKK3` arm to `ArmQIAt ∧ TabKeep ∧ OSKeep ∧ ArmVsK`
  (`armKKAt`; SetPriority by a64's `prio_armQIKAt`); **`syscall.decode_invocation.armKK3_hi`**: on the same arms,
  `HiCap511` kept.
* **`DecArmQHK`**: the `DecArmQH` arms outside `DecArmKK3` that neither delete nor edit a VSpace — IRQ control (gen 41), Notification /
  Endpoint send, TCB Suspend / ReadRegisters, VCPU Run / AckVPPI / WriteReg / InjectIRQ / ReadState / WriteState /
  SetTCB, the cache arms (`Pml4`, page flushes, `PageDirectory` / `Pdpt`, `Ept`) and Page GetAddress; a64's tops
  (`ntfn_armQIAt` … `ept_armQIAt`) now export `ArmVsK` (the TCB arms through MdbHiVsArm's new
  `tcb.restart_caller.armVsK`, the VCPU arms through MdbRunF's `ofRunBK`). **`syscall.decode_invocation.armQHK_hi`**:
  `HiCap511` kept on them.

Named premises: none. Case facts: none new (`hmcp` / `hcs` are `ArmDecHyps.mcp` / `.cs`, as `armKQ3At`).
-/
import Fl4ProofsA64.P1.S1aArmZ2
import Fl4ProofsA64.P1.MdbArmQHD
import Fl4ProofsA64.P1.S1aHvPt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop}
  {Ty : S → Prop}

/-- **`DecArmKK` and TCB SetPriority** (module docstring). -/
def DecArmKK3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKK cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority

/-- **An `ArmQIAt` step with an `ArmVsK` memory keeps `HiCap511`** (module docstring). -/
theorem HiCap511.ofK {s s' : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (Hv : HvPt st Pt OS s)
    (h : ArmQIAt st H Cs OS Vc ia ie s s') (hK : ArmVsK st H OS Vc s s') (h0 : HiCap511 st OS s) :
    HiCap511 st OS s' :=
  HiCap511.ofArmVsK h hK I.del.vr I.fu Hv.rt h0

/-- **Every `DecArmKK3` arm to `ArmQIAt ∧ TabKeep ∧ OSKeep ∧ ArmVsK`** (module docstring). -/
theorem syscall.decode_invocation.armKK3At (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) (a : A)
    {lbl : U64} (hc : DecArmKK3 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  rcases hc with hc | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a hc len blk call don fp buf
  · exact syscall.decode_invocation.prio_armQIKAt hA D P B Y I.del.vr hks I.del.sca hcap hmcp hcs a hl len blk call
      don fp buf

/-- **`HiCap511` kept on every `DecArmKK3` arm** (module docstring). -/
theorem syscall.decode_invocation.armKK3_hi (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (Hv : HvPt st Pt OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) (a : A)
    {lbl : U64} (hc : DecArmKK3 cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armKK3At (ia := ia) (ie := ie) hA I D P B Y hcap hks hmcp hcs a hc len blk
    call don fp buf) fun _ d => HiCap511.ofK I Hv d.1 d.2.2.2

/-- **The `DecArmQH` arms outside `DecArmKK3` whose a64 tops export `ArmVsK`** (module docstring). -/
def DecArmQHK (cap : capability.Cap) (lbl : U64) : Prop :=
  cap = .IrqControl ∨ (∃ n b sd rv, cap = .Notification n b sd rv) ∨ (∃ e b sd rv g gr, cap = .Endpoint e b sd rv g gr) ∨
    (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSuspend) ∨
    (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBReadRegisters) ∨
    (∃ v, cap = .Vcpu v ∧ lbl = fl4_abi.label.ARMVCPURun) ∨
    (∃ v, cap = .Vcpu v ∧ lbl = fl4_abi.label.ARMVCPUAckVPPI) ∨
    (∃ v, cap = .Vcpu v ∧ (lbl = fl4_abi.label.ARMVCPUWriteReg ∨ lbl = fl4_abi.label.ARMVCPUInjectIRQ)) ∨
    (∃ v, cap = .Vcpu v ∧ (lbl = fl4_abi.label.ARMVCPUReadState ∨ lbl = fl4_abi.label.ARMVCPUWriteState)) ∨
    (∃ v, cap = .Vcpu v ∧ lbl = fl4_abi.label.ARMVCPUSetTCB) ∨
    (∃ p m x, cap = .Pml4 p m x) ∨
    (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧
      (lbl = fl4_abi.label.ARMPageClean_Data ∨ lbl = fl4_abi.label.ARMPageInvalidate_Data ∨
        lbl = fl4_abi.label.ARMPageCleanInvalidate_Data ∨ lbl = fl4_abi.label.ARMPageUnify_Instruction)) ∨
    ((∃ p m x v, cap = .PageDirectory p m x v) ∨ (∃ p m x v, cap = .Pdpt p m x v)) ∨
    (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧ lbl = fl4_abi.label.ARMPageGetAddress) ∨
    (∃ p l m a v, cap = .Ept p l m a v)

/-- **`HiCap511` kept on every `DecArmQHK` arm** (module docstring; a64's per-arm tops with their exported
`ArmVsK`). -/
theorem syscall.decode_invocation.armQHK_hi (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (Hv : HvPt st Pt OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQHK cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      HiCap511 st OS s → HiCap511 st OS s' ⦄ := by
  have Q : ∀ {s' : S}, ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' →
      HiCap511 st OS s → HiCap511 st OS s' := fun d => HiCap511.ofK I Hv d.1 d.2.2
  rcases hc with rfl | ⟨n, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨p, m, x, rfl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | hc | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨p, l, m, x, v, rfl⟩
  · exact WP.spec_mono (syscall.decode_invocation.irqCtl_armQIAt hA hM I D P B Y hcap a lbl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.ntfn_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp
      buf) fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.ep_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.suspend_armQIAt hA I D P B Y hks hcap a hl len blk call don fp
      buf) fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.readRegs_armQIAt hA I D P B Y hks hcap a hl len blk call don fp
      buf) fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.run_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.ackVppi_armQIAt hA I D P B Y hks hcap a hl len blk call don fp
      buf) fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.vcWr_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.vcSt_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.setTcb_armQIAt hA I D P B Y hks hcap a hl len blk call don fp
      buf) fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.vsFl_armQIAt hA I D P B Y hks a lbl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.pgFl_armQIAt hA I D P B Y hks a hl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.pdInv_armQIAt D B Y a hc lbl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.getAddr_armQIAt I D P B Y hks a hl len blk call don fp buf)
      fun _ d => Q d
  · exact WP.spec_mono (syscall.decode_invocation.ept_armQIAt hA I D P B Y hks a lbl len blk call don fp buf)
      fun _ d => Q d

end ST
end R
end W7

end

end Fl4ProofsA64.P1
