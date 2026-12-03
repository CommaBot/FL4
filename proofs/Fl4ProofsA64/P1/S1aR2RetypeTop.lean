/-
P1 (aarch64): full R2 at the concrete Untyped Retype dispatcher, on the returned heap and slots.
Named premises: none new. KTab is the existing architecture premise.
-/
import Fl4ProofsA64.P1.S1aR2RetypePost
import Fl4ProofsA64.P1.S1aR2Ept
import Fl4ProofsA64.P1.S1aRtV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- Retype keeps the common slot facts and returns R2 and the kernel-table separation over the same
heap and slot set, with the same kernel tables. Reset preemption and rejection are included. -/
theorem syscall.decode_invocation.untypedExactR2 (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    {U Ac Sg Scs Vq Uq Vc Ub : Set U64} {Z : U64 → Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vq Uq (L.ksb s) Pt) (pools : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (vc : VcCap st Vc OS s) (frame : DevFrAl st OS s) (hi : HiCap511 st OS s) (hks : HeapKsOff H (L.ksb s))
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' Vn Vc' Pt' Tb' Te' : Set U64) (Lv' : U64 → Nat),
        ArmQIVAt st H Cs OS ia ie s H' OS' Vn q ∧ TabKeep st s q ∧ Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' OS' q ∧
        S1aArmCol st H' Cs OS' Vc' Ub q ∧ S1aCapCol st H' OS' Ub q ∧ DevFrAl st OS' q ∧ HiCap511 st OS' q ∧
        S1aR2 st H' OS' Pt' Pp Tb' (HvRt st OS' q) Te' Kt Lv' Re bits n q ∧ S1aKtUt st OS' Kt q ⦄ := by
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  have capSource : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans source)
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.s1aRtVJH hA D P B Y source masks vr pools C Kc hal vc a lbl len buf
      (fun H' O q =>
        (KindA st O q → FrameOK st H' O q →
          (∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem q b = L.mem s b) →
          TabKeep st s q →
          (∀ asid raw, ActiveAsidRoot st Pp q asid raw ↔ ActiveAsidRoot st Pp s asid raw) →
          (∀ tag asid sh base t, S1aPath st Pp n q tag asid sh base t ↔ S1aPath st Pp n s tag asid sh base t) →
          (∀ x ∈ OS, capA st s x = .Null →
            (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
            ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st Kt q t) →
          HiCap511 st O q →
          ∃ (Pt' Tb' Te' : Set U64) (Lv' : U64 → Nat),
            S1aR2 st H' O Pt' Pp Tb' (HvRt st O q) Te' Kt Lv' Re bits n q ∧ S1aKtUt st O Kt q) ∧
        (HrW st (HvRt st OS s) s q → HiCap511 st O q) ∧ DevFrAl st O q)
      ⟨fun _ _ _ _ _ _ _ _ => ⟨Pt, Tb, Te, Lv, h.highRoots ▸ h, sep⟩, fun _ => hi, frame⟩ ?_)
    (WP.spec_and (untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf)
      (WP.spec_and (untyped.decode.tabK hA D P B source masks vr a lbl len buf)
        (WP.spec_and (untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf)
          (WP.spec_and (untyped.decode.newHighInit hA K D P B source masks a lbl len buf)
            (untyped.decode.keepOldHi hA D P B source masks vr h.footprint
              (show HvPt st Pt OS s from fun y hy t m asid cap =>
                h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩)
              a lbl len buf)))))) ?_
  · intro H1 H' OS1 s1 q lo hi' aligned nt us dest off win E X window reset init
    have rt : S1aRtIn st H Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi' aligned nt us dest off win :=
      ⟨D, P, B, source, E, X, window, reset⟩
    have ksOff : HeapKsOff H' (L.ksb s) := E.heapKsOff X offState hks
    have tables := UtEnd.ptCapHG D P B source E X window reset h.pageTables h.footprint
    refine ⟨fun kinds frames words tab roots paths fresh headers => ?_,
      fun keep => E.hiCap511 X B.ly.ksw init keep hi, UtEnd.devFrN D P B source E X window frame⟩
    exact ⟨_, _, _, _, rt.r2 h sep words tab roots paths fresh kinds frames headers ksOff tables,
      E.s1aKtUt X B.ly.ksw capSource sep⟩
  · rintro ⟨_, q, _⟩ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, record, finish, devices⟩,
      words, writes, ⟨roots, paths⟩, fresh, keep⟩
    have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ h => h
    have after : SysL st H' Cs OS' ia ie q := h1.1
    obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
    have headers := finish keep
    obtain ⟨Pt', Tb', Te', Lv', r2, separate⟩ :=
      record kinds after.sys.fr words tab roots paths fresh headers
    exact ⟨H', OS', Vn, Vc', Pt', Tb', Te', Lv', h1, h2, h3, h4, h5, h6, devices, headers, r2, separate⟩

end Fl4ProofsA64.P1.W7.R.ST
