/-
P1 (aarch64, A64-S1A gen 41): the kernel-table column's words through the non-deleting arms (Gate-2 table, D3 C).

Each arm keeps every descriptor of the `Kt` and header words (`EdgeKeepOn (KtHdrW …)`) by its own memory fact:
`ArmVsK` (slot-keeping, IrqControl, Endpoint, CNode copy family, `DecArmKK3`) and the restart's `VsKeep` (cache).
`DelIn.withVsZ` adds `VsZ` from the entry to the deletion typing, for the deleting arms.

Named premises: none. New theorems only.
-/
import Fl4ProofsA64.P1.S1aR2Relabel

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {ia ie : Nat} {A : Type _}
  {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap} {slot : U64}

/-- **The deletion typing with `VsZ` from the entry.** -/
theorem DelIn.withVsZ {s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) :
    DelIn st ar H Cs OS Vc Ub Pt K (fun q => Ty q ∧ VsZ st (L.ksb s) Pt s q) s where
  del := I.del
  fin := fun q a c fin hy hk hc =>
    WP.spec_mono (WP.spec_and (I.fin q a c fin hy.1 hk hc) (hKZ q a c fin hy.1 hk hc))
      fun _ ⟨⟨e, w, t⟩, z⟩ => ⟨e, w, t, hy.2.trans z⟩
  tyk := fun _ _ hy k => ⟨I.tyk _ _ hy.1 k, hy.2.trans k.vsz⟩
  kl := I.kl
  kv := I.kv
  s2 := I.s2
  ts := I.ts
  vty := I.vty
  ty := ⟨I.ty, VsZ.refl s⟩
  irq := I.irq
  vcc := I.vcc
  fu := I.fu

theorem FinKZ.withVsZ {s : S} (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) :
    FinKZ st ar (L.ksb s) Pt (fun q => Ty q ∧ VsZ st (L.ksb s) Pt s q) K :=
  fun q a c fin hy => hKZ q a c fin hy.1

section arms
variable {s : S} (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
include R I

/-- An `ArmVsK` post keeps the column's words. -/
theorem EdgeKeepOn.ofArmVsK {s' : S} (mem : ArmVsK st H OS Vc s s') :
    EdgeKeepOn st (KtHdrW st OS Kt s) s s' :=
  EdgeKeepOn.ofVsKeep R (mem.vsKeep I.del.vr I.fu)

/-- **The slot-keeping invocations keep the column's words.** -/
theorem syscall.decode_invocation.keepSlots_kt (hA : P0.ArchTotal ar) {lbl : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap)
    (arm : DecArmR2Keep cap lbl) (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ := by
  have close {m : Result ((core.result.Result Unit error.Exc) × S × A)}
      (top : m ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧
        OSKeep st OS s s' ⦄) :
      m ⦃ _ s' _ => EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
    WP.spec_mono top fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact EdgeKeepOn.ofArmVsK R I d.2.2.1
  rcases arm with ⟨m, b, sd, rv, rfl⟩ | ⟨t, rfl, hl | hl⟩ |
    ⟨v, rfl, hl | hl | hl | hl | hl | hl | hl⟩ | ⟨p, sz, r, d, m, e, asid, va, rfl, hl⟩
  · exact close (syscall.decode_invocation.ntfn_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
  · exact close (syscall.decode_invocation.suspend_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.readRegs_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.run_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.ackVppi_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcWr_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inl hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a (Or.inr hl) len blk call don fp buf)
  · exact close (syscall.decode_invocation.setTcb_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
  · exact close (syscall.decode_invocation.getAddr_armSAt I D P B Y hks a hl len blk call don fp buf)

/-- **IrqControl keeps the column's words.** -/
theorem syscall.decode_invocation.irqCtl_kt (hA : P0.ArchTotal ar) (hM : MaxSpi ar)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .IrqControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok .IrqControl) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra ⦃ _ s' _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.irqCtl_armSAt hA hM I D P B Y hcap a lbl len blk call don fp buf)
    fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact EdgeKeepOn.ofArmVsK R I d.2.2.1

/-- **The endpoint invocation keeps the column's words.** -/
theorem syscall.decode_invocation.endpoint_kt (hA : P0.ArchTotal ar) {e b : U64} {sd rv g gr : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ _ s' _ => EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ep_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
    fun r d => by
      obtain ⟨_, _, _⟩ := r
      exact EdgeKeepOn.ofArmVsK R I d.2.2.1

/-- **The CNode copy family keeps the column's words.** -/
theorem syscall.decode_invocation.cnodeCopy_kt {lbl : U64} {c : capability.Cap}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (source : obj.Slot.cap st slot s = ok c) (family : capFam c = .cnode)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot c blk call don fp buf extra ⦃ _ s' _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.cnode_armQIKAt D P B Y I.del.vr a len blk call don fp buf labels family
    source) fun _ ⟨_, _, mem⟩ => EdgeKeepOn.ofVsKeep R (mem.vsKeep I.del.vr I.fu)

/-- **The `DecArmKK3` keeping arms keep the column's words.** -/
theorem syscall.decode_invocation.keeping_kt (hA : P0.ArchTotal ar) {lbl : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (source : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256)
    (sc : L.mem s (scA (L.curW s)) ≠ 0#u64) (arm : DecArmKK3 cap lbl)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armKK3At hA I D P B Y source hks mcp sc a arm len blk call don fp buf)
    fun _ ⟨_, _, _, mem⟩ => EdgeKeepOn.ofVsKeep R (mem.vsKeep I.del.vr I.fu)

/-- **The cache-only invocations keep the column's words.** -/
theorem syscall.decode_invocation.cache_kt (hA : P0.ArchTotal ar) {lbl : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (a : A) (arm : DecArmR2Cache cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      EdgeKeepOn st (KtHdrW st OS Kt s) s s' ⦄ :=
  syscall.decode_invocation.cacheInvariant (EdgeKeepOn.refl _ s)
    (WP.spec_mono (sched.set_thread_state.unmMid I D) fun _ h => EdgeKeepOn.ofVsKeep R h.2) hA a arm len slot
    blk call don fp buf

end arms

end Fl4ProofsA64.P1.W7.R.ST
