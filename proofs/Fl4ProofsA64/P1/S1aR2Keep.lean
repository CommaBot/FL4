/-
P1 (aarch64, A64-S1A): R2 across invocations with a VSpace memory frame.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Image
import Fl4ProofsA64.P1.S1aHiK

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Cs Vc Ub Pt Pp Tb Hr Te Kt U Ac : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap} {slot lbl : U64}

local notation "wa" => core.num.U64.wrapping_add

theorem UnmCap.toSlot {x p : U64} {size : Nat} (h : UnmCap (capA st s x) p size) : UnmC st x p size s := by
  rcases h with ⟨hn, a, v, e⟩ | ⟨hn, a, v, e⟩
  · exact Or.inl ⟨hn, a, v, (capA_eq s x).trans (congrArg ok e)⟩
  · exact Or.inr ⟨hn, a, v, (capA_eq s x).trans (congrArg ok e)⟩

/-- The decoder's unmapped-object case follows from R2 and the two table placements. -/
theorem VsLk.unmZPlaced (h : VsLk st H OS Pp Tb Te Kt Lv Re bits s) (heap : HeapOK H)
    (pt : PtCap st Pt OS s)
    (ept : ∀ x ∈ OS, ∀ p a v, capA st s x = .Ept p 0#u64 false a v → Gran {p} (fun _ => 13) ⊆ Pt) :
    UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s where
  pt x hx p a v cap := by
    have e := okinj ((capA_eq s x).symm.trans cap)
    have hu : UnmC st x p 4096 s := Or.inl ⟨rfl, _, _, cap⟩
    exact ⟨pt x hx p false a v e, fun _ ho al => ⟨h.unmCTZ heap hx hu ho, h.unmCZ hx hu ho al⟩⟩
  ept x hx p a v cap := by
    have e := okinj ((capA_eq s x).symm.trans cap)
    have hu : UnmC st x p 8192 s := Or.inr ⟨rfl, _, _, cap⟩
    exact ⟨ept x hx p a v e, fun _ ho al => ⟨h.unmCTZ heap hx hu ho, h.unmCZ hx hu ho al⟩⟩

/-- A keeping arm transports R2 when its unmapped objects are included in the
existing VSpace footprint. -/
theorem S1aR2Core.ofKeepingArm (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (layout : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (unmapped : UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s)
    (mem : ArmVsK st H OS Vc s s') (image : R2CapImage st OS s s') :
    S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' := by
  have keep := mem.vsKeep I.del.vr I.fu
  apply h.keepImage layout mem.1 keep image
  exact fun x hx p size cap o ho al => keep _ (unmapped.words (kb := L.ksb s) hx (UnmCap.toSlot cap) ho al).1

section
variable (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
  (layout : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
  (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
  (unmapped : UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s)
  (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
  (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
  (Y : SymL st H Cs s) (source : obj.Slot.cap st slot s = ok cap)
include h layout I unmapped D P B Y source

/-- The exact-capability keeping arms transport the R2 bundle. -/
theorem syscall.decode_invocation.keeping_r2 (hA : P0.ArchTotal ar) (hks : HeapKsOff H (L.ksb s))
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256)
    (sc : L.mem s (scA (L.curW s)) ≠ 0#u64) (arm : DecArmKK3 cap lbl)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armKK3At hA I D P B Y source hks mcp sc a arm len blk call don fp buf)
    fun _ ⟨_, _, caps, mem⟩ =>
      h.ofKeepingArm layout I unmapped mem (R2CapImage.keep (fun _ hx => caps.capA hx))

/-- Copy, mint, move, mutate, and rotate transport R2 with the same VSpace frame. -/
theorem syscall.decode_invocation.cnode_r2 (family : capFam cap = .cnode)
    (labels : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (syscall.decode_invocation.cnode_armQIKAt D P B Y I.del.vr a len blk call don fp buf labels family source)
    (syscall.decode_invocation.cnode_r2Image D P B source family labels a len blk call don fp buf))
    fun _ ⟨⟨_, _, mem⟩, caps⟩ => h.ofKeepingArm layout I unmapped mem caps

end

end Fl4ProofsA64.P1.W7.R.ST
