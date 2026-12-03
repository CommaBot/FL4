/-
P1 (aarch64, gen 149): **the one evolving entry-hypothesis dispatcher `armQHAt`** (Architect hygiene note 10:17Z: one
dispatcher over MdbArmQH's `ArmDecHyps`, extended in place by new arms while `par/a64-next` is local; no numbered
`DecArmQZ4` / `armQZ4At`).

* **`DecArmQH`**: MdbArmQZ2's `DecArmDelQ`, MdbArmQZ3's `DecArmKQ3` (gen 151: inlined, `DecArmQZ3` retired) and (gen 149) TCB SetSchedParams (MdbSspArm); (gen 150) IRQ control,
  every label (MdbIrqCQ's `irqCtl_armQIAt`), Notification send (MdbSigQ's `ntfn_armQIAt`) and Endpoint send
  (MdbSendQ's `ep_armQIAt`); (gen 152) TCB Suspend with `vcpu::cancel_run` (MdbSusQ's `suspend_armQIAt`) and TCB
  ReadRegisters (MdbRegRQ's `readRegs_armQIAt`); (gen 154) VCPU Run (MdbRunQ's `run_armQIAt`), VCPU
  AckVPPI / WriteReg / InjectIRQ (MdbVcArmQ's `ackVppi_armQIAt`, `vcWr_armQIAt`); (gen 155) VCPU ReadState /
  WriteState (MdbVcStQ's `vcSt_armQIAt`); (gen 156) VCPU SetTCB (MdbSetTcbQ's `setTcb_armQIAt`), the read-only page-table arms (MdbVsFlQ's
  `vsFl_armQIAt`: a `Pml4` cap; `pgFl_armQIAt`: a `Frame` cap at the page cache labels; `pdInv_armQIAt`: a
  `PageDirectory` / `Pdpt` cap); (gen 157) Page GetAddress (MdbVsGaQ's `getAddr_armQIAt`); (gen 158) Page Unmap of a Stage-1 frame
  (`is_ept = false`; MdbVsUnmQ's `pgUnmap_armQIAt`, on `ArmDecHyps.vs`); (gen 159, Architect 15:01Z) Page
  TestAndClearAccessed (MdbVsMapA's `tca_armQIAt`), Page Map and PageTable Map into a Stage-1 or `HighVSpace` VSpace
  (MdbVsMapB's `pgMap_armQIAt`, `ptMap_armQIAt`, on `ArmDecHyps.vs` / `ptKs`). (gen 159, ruling item 2) `DecArmQH`
  sees the state and the extra caps (`DecArmQH st s cap lbl extra`); the temporary Stage-2 exclusions stay inside it:
  `is_ept = false` at Page Unmap, MdbVsMapA's `Ex0NoEpt` (extra slot 0 null or not an `Ept` cap) at Page Map /
  PageTable Map. (gen 160, Architect 15:34Z, F3) PageTable Unmap (MdbVsMapC's `ptUnmap_armQIAt`, the mapped
  ASID's entry not tag 1 by MdbVsMapA's `NoS2At`; the no-wrap bound from the widened `ArmDecHyps.ptCap`). (gen 161,
  Architect 16:46Z) an `Ept` (Stage-2 VSpace) cap, every label (MdbEptQ's `ept_armQIAt`: cache maintenance). (gen 162,
  Architect 17:09Z, F4) `armQHAt` / `armQH` take QueueS2Ty's [P] **`hPl : ArchPlat ar`** and the bundle at
  `n := hPl.ipa` (`ArmDecHyps st H Pt hPl.ipa s cap`); Page Unmap of any frame (a Stage-2 one, `is_ept = true`, by
  MdbEptUnmQ's `pgUnmapE_armQIAt`) and PageTable Unmap of every pool tag (MdbEptUnmQ's `ptUnmapS_armQIAt`; `NoS2At`
  lifted); (gen 162, item 2) Page Map and PageTable Map with any extra cap (MdbEptMapQ's `pgMapS_armQIAt`,
  `ptMapS_armQIAt`: an `Ept` cap in extra slot 0 by `ept::map_frame` / `ept::map_table`; `Ex0NoEpt` lifted) — every
  Stage-2 EPT arm. (gen 163, Architect 17:28Z clean-up) `DecArmQH`'s unused binders `st` / `s` / `extra` dropped:
  back to **`DecArmQH cap lbl`** (no arm reads the state or the extra caps since gen 162); MdbVsMapC's
  `ptUnmap_armQIAt` and MdbVsMapA's `NoS2At` retired.
* Top **`syscall.decode_invocation.armQHAt`** (post `ArmQIAt ∧ TabKeepOrZero`), its `ArmQI` form **`armQH`**. Each
  case is an existing top (`armQZ2At`, `armKQ3At`, `ssp_armQIAt`, `irqCtl_armQIAt`, `ntfn_armQIAt`, `ep_armQIAt`; no
  body copied). (gen 151, Architect 11:49Z) `DecArmQZ3` / `armQZ3At` / `armQZ3` / `ArmDecHyps.armQZ3At` retired. (gen 150) `armQHAt` / `armQH` take QueueDecIrq's [P] **`MaxSpi ar`** beside `P0.ArchTotal ar` (a pure
  arch-level platform contract, ruled gen 150; read by the IRQ control arm only).

Named premises: QueueDecIrq's [P] `MaxSpi` (gen 150, as the arch hypothesis `hM`); QueueS2Ty's [P] `ArchPlat` (gen
162, existing, as `hPl`). Hypotheses: `armQZ2At`'s, with `armKQ3At`'s `hmcp` / `hcs` replaced by the bundle **`ArmDecHyps`** (its
`mcp`, `cs`, and the gen-149 `fh`; all discharged at the entry layer from QueueDecTcb's [P] `TcbPlace` / `SspHyps`).
-/
import Fl4ProofsA64.P1.MdbSspArm
import Fl4ProofsA64.P1.MdbSendQ
import Fl4ProofsA64.P1.MdbRegRQ
import Fl4ProofsA64.P1.MdbRunQ
import Fl4ProofsA64.P1.MdbVcArmQ
import Fl4ProofsA64.P1.MdbVcStQ
import Fl4ProofsA64.P1.MdbSetTcbQ
import Fl4ProofsA64.P1.MdbVsFlQ
import Fl4ProofsA64.P1.MdbVsGaQ
import Fl4ProofsA64.P1.MdbVsUnmQ
import Fl4ProofsA64.P1.MdbVsMapB
import Fl4ProofsA64.P1.MdbVsMapC
import Fl4ProofsA64.P1.MdbEptUnmQ
import Fl4ProofsA64.P1.MdbEptMapQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The arms of the entry-hypothesis dispatcher** (module docstring; extended in place). -/
def DecArmQH (cap : capability.Cap) (lbl : U64) : Prop :=
  (DecArmDelQ cap lbl ∨ DecArmKQ3 cap lbl) ∨ (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetSchedParams) ∨ cap = .IrqControl ∨
    (∃ n b sd rv, cap = .Notification n b sd rv) ∨ (∃ e b sd rv g gr, cap = .Endpoint e b sd rv g gr) ∨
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
    (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧ lbl = fl4_abi.label.ARMPageUnmap) ∨
    (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧
      lbl = fl4_abi.label.ARMPageTestAndClearAccessed) ∨
    (∃ fp fsz fr fd fm fe fa fv, cap = .Frame fp fsz fr fd fm fe fa fv ∧ lbl = fl4_abi.label.ARMPageMap) ∨
    (∃ p m a v, cap = .PageTable p m a v ∧ lbl = fl4_abi.label.ARMPageTableMap) ∨
    (∃ p m a v, cap = .PageTable p m a v ∧ lbl = fl4_abi.label.ARMPageTableUnmap) ∨
    (∃ p l m a v, cap = .Ept p l m a v)

/-- **`decode_invocation` to `ArmQIAt ∧ TabKeepOrZero` on every `DecArmQH` arm** (module docstring). -/
theorem syscall.decode_invocation.armQHAt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : ArmDecHyps st H Pt hPl.ipa s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  rcases hc with (hc | hc) | ⟨t, rfl, hl⟩ | rfl | ⟨n, b, sd, rv, rfl⟩ | ⟨e, b, sd, rv, g, gr, rfl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨p, m, x, rfl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | hc | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ | ⟨p, m, x, v, rfl, hl⟩ |
    ⟨p, l, m, x, v, rfl⟩
  · exact syscall.decode_invocation.armQZ2At hA I hKZ hPI D P B Y hcap hks a (Or.inl hc) hIq hSC len blk call don
      fp buf
  · exact syscall.decode_invocation.armKQ3At hA I D P B Y hcap hks Hy.mcp Hy.cs a hc len blk call don fp buf
  · exact syscall.decode_invocation.ssp_armQIAt hA I hKZ hPI D P B Y hks hcap Hy a hl len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.irqCtl_armQIAt hA hM I D P B Y hcap a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.ntfn_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.ep_armQIAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.suspend_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.readRegs_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.run_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.ackVppi_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.vcWr_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.vcSt_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.setTcb_armQIAt hA I D P B Y hks hcap a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.vsFl_armQIAt hA I D P B Y hks a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.pgFl_armQIAt hA I D P B Y hks a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.pdInv_armQIAt D B Y a hc lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · exact WP.spec_mono (syscall.decode_invocation.getAddr_armQIAt I D P B Y hks a hl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩
  · cases fe
    · exact syscall.decode_invocation.pgUnmap_armQIAt hA I D P B Y Hy hcap a hl len blk call don fp buf
    · exact syscall.decode_invocation.pgUnmapE_armQIAt hA hPl I D P B Y Hy.vs hcap a hl len blk call don fp buf
  · exact syscall.decode_invocation.tca_armQIAt hA I D P B Y Hy a hl len blk call don fp buf
  · exact syscall.decode_invocation.pgMapS_armQIAt hA hPl I D P B Y Hy hcap a hl len blk call don fp buf
  · exact syscall.decode_invocation.ptMapS_armQIAt hA hPl I D P B Y Hy hcap a hl len blk call don fp buf
  · exact syscall.decode_invocation.ptUnmapS_armQIAt hA hPl I D P B Y Hy Hy.vs hcap a hl len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.ept_armQIAt hA I D P B Y hks a lbl len blk call don fp buf)
      fun _ h => ⟨h.1, h.2.1⟩

/-- **`armQHAt` in `ArmQI` form** (`ArmQIAt.toQI`). -/
theorem syscall.decode_invocation.armQH (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : ArmDecHyps st H Pt hPl.ipa s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armQHAt hA hM hPl I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy len blk call don
    fp buf) fun _ h => ⟨h.1.toQI, h.2⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
