/-
P1 (aarch64, A64-S1A gen 8): **the S1a column at the `decode_invocation` level across the DF / DFB / DM arms and
the CNode arm, and the cap-reading S1a facts across the DF / DFB / DM arms** (Architect ruling for gen 8, items 2
and 3; over a64 gen 143's `…_armQIK` tops, which post `ArmQI ∧ TabKeep ∧ OSKeep`, and `cnode_armQIK`, which posts
`ArmQI ∧ TabKeep`).

* **Cap-reading facts kept by `OSKeep`** (item 3). Each of them reads the state only through the four words of the
  `OS` slots (`capA` reads words 0 / 8, MdbA64's `NxA` word 24):
  * **`UbFr.ofOSK`**: MdbNHO's `UbFr` (each `Ub` word in a live non-device frame of `OS`);
  * **`FrameOK.ofOSK`**: MdbNHO's `FrameOK` (each such frame an `other` object of `H`);
  * **`FrameWords.ofOSK`**, **`UserOffUt.ofOSK`** and **`UserOffFr.ofOSK`**: S1aFrW's `UserOffFr`, i.e. S1aUser's
    `UserOffUt` at MdbFrK's `FrameWords`. Its second clause reads `InU` at the slot's `NxA`.
  * **`S1aCapCol st H OS Ub s`** bundles the three (existing facts only, no new field or case fact), and
    **`S1aCapCol.ofOSK`** keeps it. All three a64 wrappers (`ArmQI.ofDFK`, `ofDFBK`, `ofDMK`) export the same
    `OSKeep st OS s s'`, so one lemma serves the three wrappers.
* **The lifters.** **`S1aArmCol.liftK`** takes an `ArmQI ∧ TabKeep ∧ OSKeep` post and gives S1aArmCol's column
  (`S1aArmCol.ofTab`) and `S1aCapCol` (`S1aCapCol.ofOSK`) across it. **`S1aArmCol.liftT`** takes an
  `ArmQI ∧ TabKeep` post and gives the column only. The CNode arm moves caps, so the cap-reading facts are not
  claimed there.
* **Decode-level tops** (item 2), one lifter application each over a64's top, with that top's hypotheses. Each top
  is `syscall.decode_invocation.<arm>_s1aCol`, where `<arm>` is one of `domain`, `irqAck`, `tls`, `pac`, `flags`,
  `vcRead`, `readFpu`, `unbindN`, `scUnbind`, `scConsumed` or `cnode`. The column's `Vc` / `Ub` are free: a64's
  `VrOK` sets (`Vc'`, `Ub'`) are the decode's and are not tied to them.

Named premises: none. Case facts: none new (`HeapKsOff`, `ScApart` as a64's DFB / DM tops read them).
-/
import Fl4ProofsA64.P1.S1aArmCol
import Fl4ProofsA64.P1.S1aFrW
import Fl4ProofsA64.P1.MdbCnArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-! ## Item 3: the cap-reading facts across an `OSKeep` step -/

section osk
variable {s s' : S} (k : OSKeep st OS s s')
include k

/-- `UbFr` reads only the `OS` caps. -/
theorem UbFr.ofOSK (h : UbFr st OS Ub s) : UbFr st OS Ub s' := fun b hb => by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hr⟩ := h b hb
  exact ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, (OSKeep.capA k hy).trans hc, hr⟩

/-- `FrameOK` reads only the `OS` caps. -/
theorem FrameOK.ofOSK (h : FrameOK st H OS s) : FrameOK st H OS s' :=
  fun y hy ptr size rights x1 x2 x3 x4 hc => h y hy ptr size rights x1 x2 x3 x4 ((OSKeep.capA k hy).symm.trans hc)

/-- The live non-device frame words are kept. -/
theorem FrameWords.ofOSK : FrameWords st OS s' = FrameWords st OS s := by
  ext b
  constructor
  · rintro ⟨ha, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hr⟩
    exact ⟨ha, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, (OSKeep.capA k hy).symm.trans hc, hr⟩
  · rintro ⟨ha, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hr⟩
    exact ⟨ha, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, (OSKeep.capA k hy).trans hc, hr⟩

/-- `UserOffUt` reads only the `OS` caps and their `NxA` words. -/
theorem UserOffUt.ofOSK {W : Set U64} (h : UserOffUt st OS W s) : UserOffUt st OS W s' := by
  refine ⟨fun u hu p b i hc => h.1 u hu p b i ((OSKeep.capA k hu).symm.trans hc), fun u hu p b i hc hn => ?_⟩
  have e : NxA st s' u = NxA st s u := by unfold NxA; rw [(k u hu).2.2.2]
  refine h.2 u hu p b i ((OSKeep.capA k hu).symm.trans hc) fun hI => hn ?_
  rw [e]
  exact ⟨hI.1, by rw [OSKeep.capA k hI.1]; exact hI.2⟩

/-- `UserOffFr` is kept. -/
theorem UserOffFr.ofOSK (h : UserOffFr st OS s) : UserOffFr st OS s' := by
  show UserOffUt st OS (FrameWords st OS s') s'
  rw [FrameWords.ofOSK k]
  exact UserOffUt.ofOSK k h

end osk

variable (st) in
/-- **The cap-reading S1a facts** (module docstring; existing facts only). -/
structure S1aCapCol (H : Heap) (OS Ub : Set U64) (s : S) : Prop where
  uf : UbFr st OS Ub s
  uo : UserOffFr st OS s
  fo : FrameOK st H OS s

/-- **An `OSKeep` step keeps the cap-reading facts.** -/
theorem S1aCapCol.ofOSK {s s' : S} (k : OSKeep st OS s s') (C : S1aCapCol st H OS Ub s) : S1aCapCol st H OS Ub s' :=
  ⟨UbFr.ofOSK k C.uf, UserOffFr.ofOSK k C.uo, FrameOK.ofOSK k C.fo⟩

/-! ## The lifters -/

section lift
variable {s : S} {α β : Type _} {m : Result (α × S × β)} {Vq : Set U64}

/-- **From an `ArmQI ∧ TabKeep ∧ OSKeep` post** (the DF / DFB / DM tops). -/
theorem S1aArmCol.liftK
    (h : m ⦃ r s' _ => ArmQI st H Cs OS Vq ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄) :
    m ⦃ r s' _ => (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
      (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  WP.spec_mono h fun r d => by
    obtain ⟨_, s', _⟩ := r
    exact ⟨S1aArmCol.ofTab d.2.1, S1aCapCol.ofOSK d.2.2⟩

/-- **From an `ArmQI ∧ TabKeep` post** (the CNode top). -/
theorem S1aArmCol.liftT (h : m ⦃ r s' _ => ArmQI st H Cs OS Vq ia ie s s' ∧ TabKeep st s s' ⦄) :
    m ⦃ r s' _ => S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ⦄ :=
  WP.spec_mono h fun r d => by
    obtain ⟨_, s', _⟩ := r
    exact S1aArmCol.ofTab d.2

end lift

/-! ## Item 2: the decode-level tops -/

section tops
variable {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub' Pt : Set U64}
  {len buf : U64} {blk call don fp : Bool}

/-- Domain (`domain_armQIK`). -/
theorem syscall.decode_invocation.domain_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) (lbl : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.domain_armQIK (Vc := Vc) hA D P B Y hvr a lbl len blk call don fp buf)

/-- IRQ Ack (`irqAck_armQIK`). -/
theorem syscall.decode_invocation.irqAck_s1aCol (hA : P0.ArchTotal ar) {irq : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.IRQAckIRQ) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.irqAck_armQIK (Vc := Vc) hA D P B Y hvr a hl len blk call don fp buf)

section thread
variable {t : U64}

/-- TCB SetTLSBase (`tls_armQIK`). -/
theorem syscall.decode_invocation.tls_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetTLSBase) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.tls_armQIK (Vc := Vc) hA D P B Y hvr a hl len blk call don fp buf)

/-- TCB SetPACKeys (`pac_armQIK`). -/
theorem syscall.decode_invocation.pac_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetPACKeys) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.pac_armQIK (Vc := Vc) hA D P B Y hvr a hl len blk call don fp buf)

/-- TCB SetFlags (`flags_armQIK`). -/
theorem syscall.decode_invocation.flags_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetFlags) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.flags_armQIK (Vc := Vc) hA D P B Y hvr a hl len blk call don fp buf)

/-- TCB ReadFPU (`readFpu_armQIK`). -/
theorem syscall.decode_invocation.readFpu_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadFPU) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK
    (syscall.decode_invocation.readFpu_armQIK (Vc := Vc) hA D P B Y hvr hks a hl len blk call don fp buf)

/-- TCB UnbindNotification (`unbindN_armQIK`). -/
theorem syscall.decode_invocation.unbindN_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBUnbindNotification) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK
    (syscall.decode_invocation.unbindN_armQIK (Vc := Vc) hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)

end thread

/-- VCPU ReadReg (`vcRead_armQIK`). -/
theorem syscall.decode_invocation.vcRead_s1aCol (hA : P0.ArchTotal ar) {vc : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMVCPUReadReg) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK (syscall.decode_invocation.vcRead_armQIK (Vc := Vc) hA D P B Y hvr a hl len blk call don fp buf)

section sc
variable {p b : U64}

/-- SchedContext UnbindObject / Unbind (`scUnbind_armQIK`). -/
theorem syscall.decode_invocation.scUnbind_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK
    (syscall.decode_invocation.scUnbind_armQIK (Vc := Vc) hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf)

/-- SchedContext Consumed (`scConsumed_armQIK`). -/
theorem syscall.decode_invocation.scConsumed_s1aCol (hA : P0.ArchTotal ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.SchedContext p b) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.SchedContext p b)) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.SchedContextConsumed) :
    syscall.decode_invocation st ar s a lbl len slot (.SchedContext p b) blk call don fp buf extra ⦃ r s' _ =>
      (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s') ∧
        (S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s') ⦄ :=
  S1aArmCol.liftK
    (syscall.decode_invocation.scConsumed_armQIK (Vc := Vc) hA D P B Y hvr hks hSA hcap a hl len blk call don fp
      buf)

end sc

/-- CNode Copy / Mint / Move / Mutate / Rotate (`cnode_armQIK`): the column only (the caps move). -/
theorem syscall.decode_invocation.cnode_s1aCol {Sg Scs : Set U64} {Z : U64 → Nat} {cap : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s) Pt) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ⦄ :=
  S1aArmCol.liftT (syscall.decode_invocation.cnode_armQIK D P B Y hvr a len blk call don fp buf hl hf hcap)

end tops

end ST
end R
end W7

end

end Fl4ProofsA64.P1
