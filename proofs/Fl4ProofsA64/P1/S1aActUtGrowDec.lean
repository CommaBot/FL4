import Fl4ProofsA64.P1.S1aActUtGrowCh
import Fl4ProofsA64.P1.S1aKtRetype

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 7): **`untyped::decode` exposes its creation record at the grown heap.**

`untypedExactR2K` (S1aKtRetype) returns R2, the column and the kernel-table column over `∃ H' OS' Vc' Pt' Tb' Te' Lv'`, so nothing links those sets to the creation's own record `S1aRtIn …`
(the creation's `UtEnd`, `UtX`, window, reset): the two would be separate existentials. `untyped.decode.s1aRtVJH` takes a creation-end hook `J` returned **at the same `(H', OS')`**; this module
instantiates it at `J := (∃ the creation record) ∨ (nothing created: H' = H, OS' = OS, q = s)` and rebuilds the post facts from the record with the lemmas the S1a tops use
(`S1aRtIn.r2`, `S1aRtIn.hiK`, `UtEnd.hiCap511`, `UtEnd.s1aKtUt`, `UtEnd.devFrN`).

* **`untyped.decode.growRec`**: after `untyped::decode` of an `Untyped` cap, either nothing was created, or there is a creation record `rt : S1aRtIn … H1 H' OS1 s1 q …` with `OS' = s1aRtSlots …`, over which
  `S1aR2` holds at the **explicit** footprint sets `s1aRtPt`, `s1aRtTb`, `s1aRtTe`, `s1aRtLv`, with the kernel-table separation, the column `S1aHiK`, `DevFrAl` and `HiCap511`.

Premises: the hypotheses of `untypedExactR2K`. No new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 8000000 in
/-- **`untyped::decode` exposes its creation record** (module docstring). -/
theorem untyped.decode.growRec (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    {U Ac Sg Scs Vq Uq Vc Ub : Set U64} {Z : U64 → Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vq Uq (L.ksb s) Pt) (pools : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (vc : VcCap st Vc OS s) (frame : DevFrAl st OS s) (hi : HiCap511 st OS s) (hks : HeapKsOff H (L.ksb s))
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (KC : S1aHiK st OS Kt KLv s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' Vn Vc' : Set U64),
        (ArmQIVAt st H Cs OS ia ie s H' OS' Vn q ∧ TabKeep st s q ∧ Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' OS' q ∧
          S1aArmCol st H' Cs OS' Vc' Ub q ∧ S1aCapCol st H' OS' Ub q) ∧
        ((∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            OS' = s1aRtSlots OS1 dev nt us aligned win ∧
            S1aR2 st H' OS' (s1aRtPt Pt lo hi aligned nt us win) Pp (s1aRtTb Tb Pt lo hi aligned nt us win)
              (HvRt st OS' q) (s1aRtTe H' Te bits lo hi) Kt (s1aRtLv Lv aligned nt us win) Re bits n q ∧
            S1aKtUt st OS' Kt q ∧ S1aHiK st OS' Kt KLv q ∧ DevFrAl st OS' q ∧ HiCap511 st OS' q) ∨
          (H' = H ∧ OS' = OS ∧ q = s)) ⦄ := by
  have R := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
  have capSource : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans source)
  have offState : dev = false →
      (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val := fun ram => by
    subst ram
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.s1aRtVJH hA D P B Y source masks vr pools C Kc hal vc a lbl len buf
      (fun H' O q =>
        (∃ (H1 : Heap) (OS1 : Set U64) (s1 : S) (lo hi : Nat) (aligned nt us dest off win : U64),
            S1aRtIn st H Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win ∧
            O = s1aRtSlots OS1 dev nt us aligned win ∧ WinHi st q aligned nt us win.val) ∨ (H' = H ∧ O = OS ∧ q = s))
      (Or.inr ⟨rfl, rfl, rfl⟩) ?_)
    (WP.spec_and (untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf)
      (WP.spec_and (untyped.decode.tabK hA D P B source masks vr a lbl len buf)
        (WP.spec_and (untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf)
          (WP.spec_and (untyped.decode.newHighInit hA K D P B source masks a lbl len buf)
            (WP.spec_and (untyped.decode.keepOldHi hA D P B source masks vr h.footprint
              (show HvPt st Pt OS s from fun y hy t m asid cap =>
                h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩)
              a lbl len buf) (untyped.decode.newHighInit hA (Kt1.ktab K) D P B source masks a lbl len buf))))))) ?_
  · intro H1 H' OS1 s1 q lo hi' aligned nt us dest off win E X window reset init
    exact Or.inl ⟨H1, OS1, s1, lo, hi', aligned, nt, us, dest, off, win, ⟨D, P, B, source, E, X, window, reset⟩, rfl, init⟩
  · rintro ⟨_, q, _⟩ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, hJ⟩,
      words, writes, ⟨roots, paths⟩, fresh, keep, fresh1⟩
    refine ⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
    rcases hJ with ⟨H1, OS1, s1, lo, hi', aligned, nt, us, dest, off, win, rt, rfl, init⟩ | none
    · refine Or.inl ⟨H1, OS1, s1, lo, hi', aligned, nt, us, dest, off, win, rt, rfl, ?_⟩
      have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ h => h
      have after : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q := h1.1
      obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
      have E := rt.creation
      have X := rt.kept
      have window := rt.window
      have reset := rt.reset
      have headers : HiCap511 st (s1aRtSlots OS1 dev nt us aligned win) q :=
        E.hiCap511 X B.ly.ksw init keep hi
      have ksOff : HeapKsOff H' (L.ksb s) := E.heapKsOff X offState hks
      have tables := UtEnd.ptCapHG D P B source E X window reset h.pageTables h.footprint
      exact ⟨rt.r2 h sep words tab roots paths fresh kinds after.sys.fr headers ksOff tables,
        E.s1aKtUt X B.ly.ksw capSource sep,
        rt.hiK h KC words fresh1 (Kt1.sub K),
        UtEnd.devFrN D P B source E X window frame, headers⟩
    · exact Or.inr none
