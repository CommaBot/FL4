/-
P1 (aarch64, gen 117): **IRQ handler `SetIRQHandler` on `SysL ∧ SymL`** and the extra-slot case fact `hSC`
(Architect ruling of 2026-11-29 17:09Z, items 2 and 3; handoff §118 item 1, §119).

* With `CoverR` / `CoverA` restricted to the `OS` slots off the IRQ node (MdbCov / MdbVUS, same gen), the IRQ-node slot
  needs no cover: `SetIRQHandler` (crates/fl4-core/src/interrupt.rs, `decode_irq_handler`) restarts the caller,
  deletes the IRQ-node slot's cap (MdbIrqC's **`cdt.delete_one.irqLK`**: `SysL ∧ SymL`, `JV`, `VcCap`, the slot
  `Null`, every `OS` slot off the node kept) and inserts the notification cap of `extra[0]` there (MdbInsL's
  **`cdt.insert_with_cap.sysLVN`**: the destination's cover owed only off the node; the IRQ-node slot is an `OS` slot,
  canonical, and no TCB slot — MdbDomQ's `tcb_slot_notIslN` — so off `BufS` / `EptS`).
* **`hSC`** (ruled case fact, owed at `handle_invocation`): every nonzero extra slot is `SlotCov` (a slot of a CNode
  cap held by an `OS` slot). **`cspace.lookup_slot.cov`** / **`ipc.lookup_extra_caps.cov`** give it at
  `lookup_extra_caps`' output (MdbCovL's `resolve_cov` from the thread's CSpace-root slot; MdbLook's
  `ipc.lookup_extra_caps.gen`, the generalised `inOS` proof); **`SlotCov.offs`**: a `SlotCov` slot is off the IRQ node
  (`SysL.ct`, MdbCtOff's `CtOff`) and off `EptS` / `BufS` (`SysL.cn`, `CnOmega`), so `hSC` gives gen 114's `hXE` and
  `extra[0] ≠` the IRQ-node slot (§118's second gap).
* Arm **`interrupt.decode_irq_handler.setL`**, **`syscall.decode_invocation.irqSet_sysL`**; top **`DecArmLD7`**
  (`DecArmLD6` ∨ IRQ handler SetIRQHandler) / **`syscall.decode_invocation.armLD7`** (`armLD6` byte-identical; `hSC`
  in place of `hXE`, `hIq` for both handler labels).

Named premises: none new (QueueDecIrq's [P] `MaxSpi`, QueueSignal's [J] `RunVcpuInv` as in `armLD6`). Case facts:
**`hSC`** (ruled), **`hIq`** (confirmed: the handler's IRQ below 5376, now also at SetIRQHandler).
-/
import Fl4ProofsA64.P1.MdbSigL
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

/-! ## The extra slots -/

/-- **`lookup_slot` from an `OS` CSpace-root slot finds a `SlotCov` slot of `OS`** (MdbCovL's `resolve_cov`). -/
theorem cspace.lookup_slot.cov {T Ω Sg Rp Nt : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) {t : U64}
    (ht : t ∈ OS) (cptr : U64) :
    cspace.lookup_slot st s t cptr ⦃ r => ∀ x, r = .Ok x → x.slot ∈ OS ∧ SlotCov st OS s x.slot ⦄ := by
  unfold cspace.lookup_slot
  rw [tcb_slot_ctable, bind_ok, capA_eq, bind_ok]
  exact resolve_cov hT _ (RootOK.of_slot hT ht (capA_eq s t)) ⟨t, ht, rfl⟩ cptr _

/-- **`hSC` at `lookup_extra_caps`' output**: every nonzero extra slot is a `SlotCov` slot of `OS`. -/
theorem ipc.lookup_extra_caps.cov {T Ω Sg Rp Nt : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) {t : U64}
    (ht : t ∈ OS) (buf : U64) (info : msginfo.MessageInfo) :
    ipc.lookup_extra_caps st s t buf info ⦃ r => ∀ e, r = .Ok e → ∀ x ∈ e.val, x ≠ 0#u64 →
      x ∈ OS ∧ SlotCov st OS s x ⦄ :=
  ipc.lookup_extra_caps.gen (P := fun x => x ∈ OS ∧ SlotCov st OS s x) (fun w => cspace.lookup_slot.cov hT ht w)
    buf info

/-- **A `SlotCov` slot is off the IRQ node, `EptS` and `BufS`** (`SysL.ct`, `SysL.cn`). -/
theorem SlotCov.offs (hH : HeapOK H) {s : S} (B : SysL st H Cs OS ia ie s) {y : U64} (h : SlotCov st OS s y) :
    ¬ IslN (L.ksb s) y ∧ y ∉ EptS H.tcbs ∧ y ∉ BufS H.tcbs := by
  obtain ⟨z, hz, p, r, g, b, hcz, i, hi, rfl⟩ := h
  have hcn : CnOP H (.CNode p r g b) := by rw [← hcz]; exact B.cn z hz
  have hct : CtOffP (L.ksb s) (.CNode p r g b) := by rw [← hcz]; exact B.ct z hz
  exact ⟨hct.1 p r g b rfl i hi, CnOP.slot_notEptS hH hcn hi, CnOP.slot_notBufS hH hcn hi⟩

/-- **An IRQ-node slot is off `BufS` and `EptS`** (no TCB slot is an IRQ-node slot, MdbDomQ's
`tcb_slot_notIslN`). -/
theorem islN_offs (hH : HeapOK H) {Sg : Set U64} {s : S} (hSg : SgOK st H.omega Sg s)
    (hks : (L.ksb s).val + 223488 ≤ 2 ^ 64) {y : U64} (hy : IslN (L.ksb s) y) :
    y ∉ BufS H.tcbs ∧ y ∉ EptS H.tcbs := by
  refine ⟨fun ⟨t, ht, e⟩ => ?_, fun ⟨t, ht, e⟩ => ?_⟩
  · have e2 : sbWordA t = slotIdx t 2#u64 := by
      rw [sbWordA_eq]; apply UScalar.eq_of_val_eq
      unfold slotIdx
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    exact tcb_slot_notIslN hH hSg hks ht (i := 2#u64) (by simp) (by rw [← e2, e]; exact hy)
  · exact tcb_slot_notIslN hH hSg hks ht (i := 5#u64) (by simp) (by rw [e]; exact hy)

/-! ## SetIRQHandler -/

set_option hygiene false in
/-- An error leaf at the decode's state. -/
local macro "sleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 ⟨B, Y⟩
  | (simp only [error.invalid_cap, error.truncated, bind_ok]
     exact (WP.spec_ok _).2 ⟨B, Y⟩))

set_option maxHeartbeats 4000000 in
/-- **IRQ handler `SetIRQHandler` keeps `SysL ∧ SymL`** (module docstring; `DelIn`, `hIq`'s `hi`, `hSC`). -/
theorem interrupt.decode_irq_handler.setL {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler)
    (hi : irq.val < 5376) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok]
  subst hl
  rw [if_neg (by simp [fl4_abi.label.IRQAckIRQ, fl4_abi.label.IRQSetIRQHandler]), if_pos rfl]
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x hxs => ?_
  have hmem : x ∈ extra.val := hxs ▸ List.getElem_mem hl0
  simp only [obj.Slot.is_null, bind_ok]
  split
  · sleaf
  rename_i h0
  have hx0 : x ≠ 0#u64 := by simpa using h0
  have hxO : x ∈ OS := P.ext x hmem hx0
  have hxI : ¬ IslN (L.ksb s) x := (SlotCov.offs P.heap B (hSC x hmem hx0)).1
  rw [capA_eq, bind_ok]
  have hwf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  generalize hc : capA st s x = cx at hwf
  cases cx <;> try sleaf
  rename_i n b0 b1 b2
  dsimp only
  split
  swap
  · sleaf
  rw [← er]
  have h1 := Stalled.refl0 D
  have q1 := h1.bxi.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q1.curT
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delR I D P B Y h1 (DF.refl s) (DS.refl s) (VsKeep.refl s))
    (tcb.restart_caller.sts (q1.nodes _ q1.cur) (q1.tcbs _ hct))) fun s1 ⟨⟨_, R1⟩, w1⟩ => ?_
  have k1 : OSKeep st OS s s1 := stt_osk P.os q1 hct w1
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun isl e => ?_
  rw [e, R1.jv.ksb]
  refine WP.spec_bind (cdt.delete_one.irqLK I R1 a hi) ?_
  rintro ⟨s2, a2⟩ ⟨⟨B2, Y2⟩, j2, v2, n2, k2⟩
  have hx2 : capA st s2 x = .Notification n b0 b1 b2 := by rw [k2 x hxO hxI, k1.capA hxO, hc]
  have hy : irqSlotA (L.ksb s) irq ∈ OS := I.del.irq.1 irq hi
  have hxy : x ≠ irqSlotA (L.ksb s) irq := fun e' => hxI ⟨irq, hi, e'⟩
  obtain ⟨Ac2, hb2⟩ := j2.1.parts
  have hBE := islN_offs P.heap D.bxi.blk.2.2.2.2 (by have := B.ly.ksw; omega) (y := irqSlotA (L.ksb s) irq) ⟨irq, hi, rfl⟩
  have C : InsC (.Notification n b0 b1 b2) (.Notification n b0 b1 b2) :=
    insC_of rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ h => by cases h) (by simp [kindA])
  unfold cdt.insert
  try dsimp only
  try simp only [uncurry_apply_pair]
  rw [capA_eq, bind_ok, hx2]
  refine WP.spec_bind (cdt.insert_with_cap.sysLVN I.del.heap I.del.os hb2 B2 Y2 v2 hxO hy hxy
    (P.os.canon P.win hy) hx2 n2 (Or.inl hBE.1)
    (fun hI => by rw [j2.ksb] at hI; exact absurd (show IslN (L.ksb s) (irqSlotA (L.ksb s) irq) from ⟨irq, hi, rfl⟩) hI) hwf (fun h => by cases h) C
    (Or.inl hBE.2)) fun s3 h3 => (WP.spec_ok _).2 ⟨h3.1, h3.2.1⟩

/-- **The IrqHandler arm of `decode_invocation` at SetIRQHandler keeps `SysL ∧ SymL`** (`DelIn`, `hi`, `hSC`). -/
theorem syscall.decode_invocation.irqSet_sysL {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact WP.spec_mono (interrupt.decode_irq_handler.setL I D P B Y a hl hi hSC) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-! ## The decode top -/

/-- (gen 117) The arms of `armLD6` and IRQ handler SetIRQHandler. -/
def DecArmLD7 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD6 cap lbl ∨ ∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQSetIRQHandler

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD7` arm** (module docstring): MdbSigL's `armLD6` on
the `DecArmLD6` arms (`armLD6` byte-identical; its `hXE` from `hSC` by `SlotCov.offs`), SetIRQHandler by
`irqSet_sysL`. -/
theorem syscall.decode_invocation.armLD7 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD7 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hRV : RunVcpuInv st H.tcbs s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨irq, rfl, hl⟩
  · exact syscall.decode_invocation.armLD6 hA hM D P B Y hcap hfm hSA I a hc hrv hIB
      (fun irq e h => hIq irq e (Or.inl h)) (fun x hx h0 => (SlotCov.offs P.heap B (hSC x hx h0)).2.1) hRV
      len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.irqSet_sysL I D P B Y a hl (hIq irq rfl (Or.inr hl)) hSC len blk
      call don fp buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
