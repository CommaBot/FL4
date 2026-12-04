/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`J7A`'s user-frame set shrunk to its aligned words, and P1's creation top from
the record** (`utRt_p1TopA`: `untyped.decode.s1aRtV` at the record's `SysInvA` and `J7A`'s facts). A64
P1's creation tops take `hal : ∀ b ∈ Ub, Aligned b`, which `J7A`'s existential `Ub` does not give. Every clause that
mentions `Ub` is a statement about its members, so it holds at `{b ∈ Ub | Aligned b}`: no record edit is needed.

The decode-site facts (`DecPre`, `SysPlace`, `SymL` [J], `A64FrameMasks` [P], `ArchTotal` [P]) are hypotheses.
New theorems only.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P1.S1aRtV
import Fl4ProofsA64.P1.S1aRetype

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The aligned words of a set. -/
def utAlUbA (Ub : Set U64) : Set U64 := {b | b ∈ Ub ∧ Aligned b}

theorem utAlUb_alA (Ub : Set U64) : ∀ b ∈ utAlUbA Ub, Aligned b := fun _ h => h.2

theorem utAlUb_vrA {Ω Sg Scs OS Vc Ub Pt : Set U64} {Z : U64 → Nat} {kb : U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) : VrOK Ω Sg Scs Z OS Vc (utAlUbA Ub) kb Pt :=
  h.ofUb fun b hb v => h.ub b v hb.1

theorem utAlUb_colA {H : Heap} {Cs OS Vc Ub : Set U64} {s : S} (h : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc (utAlUbA Ub) s :=
  { case := h.case
    kb := ⟨h.kb.ks, h.kb.ksIn, h.kb.slotKs, fun b hb => h.kb.ksU b hb.1, h.kb.hT⟩
    nt := fun b hb => h.nt b hb.1
    pool := fun i ne b hb => h.pool i ne b hb.1
    vh := h.vh }

theorem utAlUb_frA {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS Ub : Set U64} {s : S}
    (h : FrUb st Ub OS s) : FrUb st (utAlUbA Ub) OS s :=
  fun y hy ptr size rights x1 x2 x3 x4 hc bits hb b al b1 b2 =>
    ⟨h y hy ptr size rights x1 x2 x3 x4 hc bits hb b al b1 b2, al⟩

theorem utAlUb_capA {H : Heap} {OS Ub : Set U64} {s : S} (h : S1aCapCol st H OS Ub s) :
    S1aCapCol st H OS (utAlUbA Ub) s :=
  ⟨fun b hb => h.uf b hb.1, h.uo, h.fo⟩

/-- **The creation's P1 post from the record**: at one grown `(H', OS')`, `SysL`, `SymL`, `PoolOff`, `VcCap` and the
arm and cap columns. -/
theorem utRt_p1TopA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {H : Heap}
    {Cs Rp Nt OS U Ac Pp Tb Vc Ub Pt : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S}
    (I : SysInvA st H Cs OS U Ac Pp Tb Lv ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (pools : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (K : S1aCapCol st H OS Ub s) (vc : VcCap st Vc OS s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ =>
      S1aRtVAt st H Cs OS Vc (utAlUbA Ub) ia ie s s' ⦄ :=
  untyped.decode.s1aRtV hA D P I.sysl Y hcap hfm (utAlUb_vrA vr) pools (utAlUb_colA C) (utAlUb_capA K)
    (utAlUb_alA Ub) vc a lbl len buf

/-- **The same post with `HeapKsOff` at the grown heap** (`JEntA.ko`). `hks`: the source's region is off the
kernel-state block (part of `SysL` at the source slot). -/
theorem utRt_p1KoA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {H : Heap}
    {Cs Rp Nt OS U Ac Pp Tb Vc Ub Pt : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S}
    (I : SysInvA st H Cs OS U Ac Pp Tb Lv ia ie s) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (pools : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (K : S1aCapCol st H OS Ub s) (vc : VcCap st Vc OS s)
    (hks : dev = false → (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val)
    (ko : HeapKsOff H (L.ksb s)) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' : Set U64), (ArmQIVAt st H Cs OS ia ie s H' OS' Vn s' ∧ TabKeep st s s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' (utAlUbA Ub) s' ∧
        S1aCapCol st H' OS' (utAlUbA Ub) s') ∧ HeapKsOff H' (L.ksb s) ⦄ :=
  untyped.decode.s1aRtVJH hA D P I.sysl Y hcap hfm (utAlUb_vrA vr) pools (utAlUb_colA C) (utAlUb_capA K)
    (utAlUb_alA Ub) vc a lbl len buf (fun H' _ _ => HeapKsOff H' (L.ksb s)) ko
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X _ _ _ => E.heapKsOff X hks ko

end

end Fl4ProofsA64.P3
