/-
P1 (aarch64, A64-S1A gen 10): **the S1a column and the cap-reading facts across the deletion-family tops**
(Architect ruling for gen 10, items 2–3; a64 gen 145's `…_armQI` tops, MdbTcbArmQ / MdbCnDelArm, which post
`ArmQI ∧ TabKeepOrZero`).

**Item 3, ruled option (b).** A deletion moves and empties frame caps, so `UbFr` at the fixed `Ub` does not survive.
The post shrinks the word set to the words still covered at the end, `Ub' := Ub ∩ FrameWords OS' s'`:
* `Ub' ⊆ Ub`, and `UbFr OS' Ub' s'` holds by definition (MdbFrK's `FrameWords`);
* every `Ub`-antitone field of the column carries by `Ub' ⊆ Ub` (**`S1aArmCol.sub`**: `KsBridge.ksU`, `NtOffU`,
  `UbPoolT`; the other fields do not read `Ub`);
* `FrameOK` and `UserOffFr` hold at every `SysL` state (MdbSysZ's `SysZ.fr`, MdbFrUt's `SysL.userOffFr`).
**`S1aColU`** (def, the ruled post, not an invariant) is `∃ Ub', Ub' ⊆ Ub ∧ S1aArmCol … Ub' ∧ S1aCapCol … Ub'`,
with the column at the decode's heap / slots and the cap-reading facts at the `SysL` heap / slots of the end;
**`S1aColU.of`** builds it at any `SysL` state from the column at the fixed `Ub` (no `S1aCapCol` input is needed).

`ArmQI` names its end heap / slot set only under an `∃` (a64's `ArmQI.ofDelR` / `ArmQI.ofPR` choose the decode's own
`H`, `OS`, but the tops' statements hide that), so the decode-level form **`S1aDelU`** (def) is
`∃ H' OS', SysL H' OS' ∧ S1aColU … H' OS'`. Where the deletion's `DelR` is exposed (`cdt.delete`, by a64's
`cdt.delete.delRP`) the same-heap form `S1aColU … H OS` is proved (**`cdt.delete.s1aColU`**).

* **`S1aArmCol.ofTZU`** / **`S1aArmCol.liftTZU`**: an `ArmQI ∧ TabKeepOrZero` post gives the column at the fixed
  `Ub` (S1aArmDel's `S1aArmCol.ofTZ`, item 2) and `S1aDelU`.
* Tops, one lifter application each over a64's top with its hypotheses (items 2–3):
  `syscall.decode_invocation.{setSpace,setIpcBuf,configure,setEpt,irqClear,irqSet,cnodeRvDel,highVS}_s1aColU`,
  `cdt.revoke.s1aColU`, `cnode.decode.rvDel_s1aColU`, `cdt.delete.s1aColU`.

Named premises: none. Case facts: none new (a64's tops read MdbDelIn's `DelIn`, MdbPoolN's `PoolIdx`, the class fact
`FinKZ`, and their ruled `hXE` / `hSC` / `hi`).
-/
import Fl4ProofsA64.P1.S1aArmDel
import Fl4ProofsA64.P1.MdbCnDelArm
import Fl4ProofsA64.P1.MdbFrUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **The column at a smaller word set** (every `Ub`-reading field is antitone). -/
theorem S1aArmCol.sub {Ub' : Set U64} {s : S} (h : Ub' ⊆ Ub) (C : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc Ub' s :=
  ⟨C.case, ⟨C.kb.ks, C.kb.ksIn, C.kb.slotKs, fun b hb => C.kb.ksU b (h hb), C.kb.hT⟩,
    fun b hb => C.nt b (h hb), fun i hi b hb => C.pool i hi b (h hb), C.vh⟩

variable (st) in
/-- **The ruled deletion post** (option (b); module docstring): the column at a shrunk word set and the cap-reading
facts at the end's heap `H'` and slots `OS'`. -/
def S1aColU (H : Heap) (Cs OS Vc Ub : Set U64) (H' : Heap) (OS' : Set U64) (s : S) : Prop :=
  ∃ Ub', Ub' ⊆ Ub ∧ S1aArmCol st H Cs OS Vc Ub' s ∧ S1aCapCol st H' OS' Ub' s

/-- **`S1aColU` at any `SysL` state** (witness `Ub ∩ FrameWords OS' s`). -/
theorem S1aColU.of {H' : Heap} {OS' : Set U64} {s : S} (B : SysL st H' Cs OS' ia ie s)
    (C : S1aArmCol st H Cs OS Vc Ub s) : S1aColU st H Cs OS Vc Ub H' OS' s :=
  ⟨Ub ∩ FrameWords st OS' s, Set.inter_subset_left, C.sub Set.inter_subset_left,
    ⟨fun b hb => FrameWords.ubFr s b hb.2, B.userOffFr, B.sys.fr⟩⟩

variable (st) in
/-- **The decode-level deletion post** (module docstring): `S1aColU` at the `SysL` heap / slots of the end. -/
def S1aDelU (H : Heap) (Cs OS Vc Ub : Set U64) (ia ie : Nat) (s : S) : Prop :=
  ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s ∧ S1aColU st H Cs OS Vc Ub H' OS' s

section lift
variable {Vq : Set U64}

/-- **One deletion-family step**: `ArmQI ∧ TabKeepOrZero` gives the column at the fixed `Ub` and `S1aDelU`. -/
theorem S1aArmCol.ofTZU {s s' : S} (d : ArmQI st H Cs OS Vq ia ie s s' ∧ TabKeepOrZero st s s')
    (C : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' :=
  have C' := S1aArmCol.ofTZ d.2 C
  let ⟨H', OS', B', _⟩ := d.1
  ⟨C', H', OS', B', S1aColU.of B' C'⟩

variable {s : S} {α β : Type _} {m : Result (α × S × β)}

/-- **The deletion-family lifter with the cap-reading facts.** -/
theorem S1aArmCol.liftTZU (h : m ⦃ r s' _ => ArmQI st H Cs OS Vq ia ie s s' ∧ TabKeepOrZero st s s' ⦄) :
    m ⦃ r s' _ => S1aArmCol st H Cs OS Vc Ub s →
      S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  WP.spec_mono h fun r d => by
    obtain ⟨_, s', _⟩ := r
    exact S1aArmCol.ofTZU d

end lift

section tops
variable {Vq Uq Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {s : S}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **TCB SetSpace** (a64's `setSpace_armQI`). -/
theorem syscall.decode_invocation.setSpace_s1aColU (hA : P0.ArchTotal ar) {t : U64}
    (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU (syscall.decode_invocation.setSpace_armQI hA I hKZ hPI D P B Y a hl len blk call don fp buf)

/-- **TCB SetIPCBuffer** (a64's `setIpcBuf_armQI`). -/
theorem syscall.decode_invocation.setIpcBuf_s1aColU (hA : P0.ArchTotal ar) {t : U64}
    (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetIPCBuffer) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU (syscall.decode_invocation.setIpcBuf_armQI hA I hKZ hPI D P B Y a hl len blk call don fp buf)

/-- **TCB Configure** (a64's `configure_armQI`). -/
theorem syscall.decode_invocation.configure_s1aColU (hA : P0.ArchTotal ar) {t : U64}
    (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU (syscall.decode_invocation.configure_armQI hA I hKZ hPI D P B Y a hl len blk call don fp buf)

/-- **TCB SetEPTRoot** (a64's `setEpt_armQI`, its ruled `hXE`). -/
theorem syscall.decode_invocation.setEpt_s1aColU (hA : P0.ArchTotal ar) {t : U64}
    (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetEPTRoot) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU
    (syscall.decode_invocation.setEpt_armQI hA I hKZ hPI D P B Y hcap hXE a hl len blk call don fp buf)

/-- **IRQ ClearIRQHandler** (a64's `irqClear_armQI`). -/
theorem syscall.decode_invocation.irqClear_s1aColU {irq : U64} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler) (hi : irq.val < 5376)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU (syscall.decode_invocation.irqClear_armQI I hKZ hPI D P B Y a hl hi len blk call don fp buf)

/-- **IRQ SetIRQHandler** (a64's `irqSet_armQI`, its ruled `hSC`). -/
theorem syscall.decode_invocation.irqSet_s1aColU {irq : U64} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQSetIRQHandler) (hi : irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU
    (syscall.decode_invocation.irqSet_armQI I hKZ hPI D P B Y a hl hi hSC len blk call don fp buf)

/-- **TCB SetHighVSpace** (a64's `highVS_armQI`; the gen-9 `highVS_s1aCol` with `S1aDelU`). -/
theorem syscall.decode_invocation.highVS_s1aColU (hA : P0.ArchTotal ar) {t : U64}
    (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetHighVSpace) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU (syscall.decode_invocation.highVS_armQI hA I hKZ hPI D P B Y a hl len blk call don fp buf)

/-- **CNode Revoke / Delete at the decode** (a64's `cnodeRvDel_armQI`). -/
theorem syscall.decode_invocation.cnodeRvDel_s1aColU {cap : capability.Cap} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aDelU st H Cs OS Vc Ub ia ie s' ⦄ :=
  S1aArmCol.liftTZU
    (syscall.decode_invocation.cnodeRvDel_armQI I hKZ hPI D P B Y hcap hf a hl len blk call don fp buf)

/-- **CNode Revoke / Delete, `cnode.decode` level** (a64's `cnode.decode.rvDelQ`). -/
theorem cnode.decode.rvDel_s1aColU {cap : capability.Cap} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r => S1aArmCol st H Cs OS Vc Ub s →
      S1aArmCol st H Cs OS Vc Ub r.2.1 ∧ S1aDelU st H Cs OS Vc Ub ia ie r.2.1 ⦄ :=
  WP.spec_mono (cnode.decode.rvDelQ I hKZ hPI D P B Y hcap a hl) fun _ d => S1aArmCol.ofTZU d

/-- **`cdt.revoke` from `DelR ∧ PoolR`** (a64's `cdt.revoke.armQI`). -/
theorem cdt.revoke.s1aColU {s0 : S} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vq Uq Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => S1aArmCol st H Cs OS Vc Ub s0 →
      S1aArmCol st H Cs OS Vc Ub r.2.1 ∧ S1aDelU st H Cs OS Vc Ub ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.revoke.armQI I hKZ hPI R Q hx) fun _ d => S1aArmCol.ofTZU d

/-- **The exposed deletion at the decode's own heap and slots** (a64's `cdt.delete.delRP`: `DelR` names `H`, `OS`). -/
theorem cdt.delete.s1aColU {s0 : S} (I : DelIn st ar H Cs OS Vq Uq Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vq Uq Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => S1aArmCol st H Cs OS Vc Ub s0 →
      S1aArmCol st H Cs OS Vc Ub r.2.1 ∧ S1aColU st H Cs OS Vc Ub H OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.delRP I hKZ hPI R Q hx) fun _ d C =>
    have C' := S1aArmCol.ofTZ d.2.2.1 C
    ⟨C', S1aColU.of d.1.sys C'⟩

end tops

end ST
end R
end W7

end

end Fl4ProofsA64.P1
