/-
P1 (aarch64, A64-S1A gen 41): the kernel-table column through Untyped Retype (Gate-2 table, D3 C).

* `Kt1 ar`: the targets of the kernel's level-0 table descriptors. `KTab ar (Kt1 ar) KLv` holds (`Kt1.ktab`), and
  `Kt1 ar ⊆ Kt` at level 1 (`Kt1.sub`), both by `KTab.l0`. The existing `newHighInit` at `Kt1` therefore gives the
  new roots' header descriptors at level 1, with no new initialisation lemma.
* `S1aRtIn.hiK`: the column at the creation end. Kernel-table and old header words are owned and kept
  (`keepOwnedVsWords`); a new HighVSpace cap is fresh (`S1aRtIn.capAt`, `newCapA_hv`) and initialised at `Kt1`.
* `syscall.decode_invocation.untypedExactR2K`: `untypedExactR2` with the column (same proof, one more conjunct).

Named premises: [P] `KTab` (existing). New definitions and theorems only.
-/
import Fl4ProofsA64.P1.S1aKtPoolArms

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

section kt1
variable {A : Type _}

/-- The tables the kernel's level-0 descriptors name. -/
def Kt1 (ar : machine.Arch A) : Set U64 :=
  {t | ∃ (a : A) (i e : U64), i.val < 511 ∧ ar.kernel_ttbr1_entry a 0#u64 i = ok e ∧ (e &&& 3#u64) = 3#u64 ∧
    wa (e &&& vspace.ADDR_MASK) layout.PPTR_BASE = t}

theorem Kt1.ktab {ar : machine.Arch A} {Kt : Set U64} {KLv : U64 → Nat} (K : KTab ar Kt KLv) :
    KTab ar (Kt1 ar) KLv :=
  ⟨fun a i e hi he h3 => ⟨⟨a, i, e, hi, he, h3, rfl⟩, (K.l0 a i e hi he h3).2⟩⟩

theorem Kt1.sub {ar : machine.Arch A} {Kt : Set U64} {KLv : U64 → Nat} (K : KTab ar Kt KLv) :
    ∀ t ∈ Kt1 ar, t ∈ Kt ∧ KLv t = 1 := by
  rintro _ ⟨a, i, e, hi, he, h3, rfl⟩
  exact K.l0 a i e hi he h3

end kt1

section rt
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 Pt Pp Tb Hr Te Kt Kt' U0 Ac : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
  {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The column at a Retype creation end.** -/
theorem S1aRtIn.hiK
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (K : S1aHiK st OS Kt KLv s)
    (words : ∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem q b = L.mem s b)
    (init : ∀ x ∈ OS, capA st s x = .Null →
      (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
      ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st Kt' q t)
    (sub : ∀ t ∈ Kt', t ∈ Kt ∧ KLv t = 1) :
    S1aHiK st (s1aRtSlots OS1 dev nt us aligned win) Kt KLv q := by
  refine ⟨fun t ht hl o ho al e => ?_, fun y hy R m a c o ho al e => ?_⟩
  · have found := h.kernelTables.2 t ht
    have w := words _ (Or.inl ⟨t, h.place.tables (h.kernelTables.1 ht), o, ho, al, rfl⟩)
      ⟨t, .other 12, found, inObjWord E.place.heap found ho, Or.inl ⟨ht, rfl⟩⟩
    rw [w] at e ⊢
    exact K.kt t ht hl o ho al e
  · rcases E.capAt hy c (fun e => by cases e) (fun _ _ _ _ e => by cases e) with ⟨yo, _, old⟩ | ⟨j, hj, _, new⟩
    · have found := h.highObjects y yo R m a old
      have held : R ∈ Hr := by rw [h.highRoots]; exact ⟨y, yo, m, a, old⟩
      have w := words _ (Or.inl ⟨R, h.place.tables (h.place.high.sub held), o, by omega, al, rfl⟩)
        ⟨R, .other 13, found, inObjWord E.place.heap found (by simp only [HKind.bits]; omega),
          Or.inr ⟨y, yo, by rw [old]; exact RngKeyA.hv R m a, by rw [old]; exact ptrA_hv R m a⟩⟩
      rw [w] at e ⊢
      exact K.hdr y yo R m a old o ho al e
    · obtain ⟨type, base⟩ := newCapA_hv E.creation.A.hn new.symm
      have hinit := E.highInit init hj type
      rw [← base] at hinit
      exact sub _ (hinit.1 o ho al e)

end rt

section top
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}
  {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- `untypedExactR2` with the kernel-table column. -/
theorem syscall.decode_invocation.untypedExactR2K (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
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
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ _ q _ =>
      ∃ (H' : Heap) (OS' Vn Vc' Pt' Tb' Te' : Set U64) (Lv' : U64 → Nat),
        ArmQIVAt st H Cs OS ia ie s H' OS' Vn q ∧ TabKeep st s q ∧ Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' OS' q ∧
        S1aArmCol st H' Cs OS' Vc' Ub q ∧ S1aCapCol st H' OS' Ub q ∧ DevFrAl st OS' q ∧ HiCap511 st OS' q ∧
        S1aR2 st H' OS' Pt' Pp Tb' (HvRt st OS' q) Te' Kt Lv' Re bits n q ∧ S1aKtUt st OS' Kt q ∧
        S1aHiK st OS' Kt KLv q ⦄ := by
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
        (HrW st (HvRt st OS s) s q → HiCap511 st O q) ∧ DevFrAl st O q ∧
        ((∀ x ∈ OS, capA st s x = .Null →
            (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
            ∀ t m asid, capA st q x = .HighVSpace t m asid → S1aHighInit st (Kt1 ar) q t) →
          (∀ b, VsR (L.ksb s) Pt b → S1aRetypeWordOwner st H OS Kt s b → L.mem q b = L.mem s b) →
          S1aHiK st O Kt KLv q))
      ⟨fun _ _ _ _ _ _ _ _ => ⟨Pt, Tb, Te, Lv, h.highRoots ▸ h, sep⟩, fun _ => hi, frame, fun _ _ => KC⟩ ?_)
    (WP.spec_and (untyped.decode.keepOwnedVsWords hA D P B source masks vr sep a lbl len buf)
      (WP.spec_and (untyped.decode.tabK hA D P B source masks vr a lbl len buf)
        (WP.spec_and (untyped.decode.keepActivePaths hA D P B source masks vr h sep a lbl len buf)
          (WP.spec_and (untyped.decode.newHighInit hA K D P B source masks a lbl len buf)
            (WP.spec_and (untyped.decode.keepOldHi hA D P B source masks vr h.footprint
              (show HvPt st Pt OS s from fun y hy t m asid cap =>
                h.highFootprint ⟨t, h.highRoots ▸ ⟨y, hy, m, asid, cap⟩, Or.inl rfl⟩)
              a lbl len buf) (untyped.decode.newHighInit hA (Kt1.ktab K) D P B source masks a lbl len buf))))))) ?_
  · intro H1 H' OS1 s1 q lo hi' aligned nt us dest off win E X window reset init
    have rt : S1aRtIn st H Cs OS U Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi' aligned nt us dest off win :=
      ⟨D, P, B, source, E, X, window, reset⟩
    have ksOff : HeapKsOff H' (L.ksb s) := E.heapKsOff X offState hks
    have tables := UtEnd.ptCapHG D P B source E X window reset h.pageTables h.footprint
    refine ⟨fun kinds frames words tab roots paths fresh headers => ?_,
      fun keep => E.hiCap511 X B.ly.ksw init keep hi, UtEnd.devFrN D P B source E X window frame,
      fun init1 words => rt.hiK h KC words init1 (Kt1.sub K)⟩
    exact ⟨_, _, _, _, rt.r2 h sep words tab roots paths fresh kinds frames headers ksOff tables,
      E.s1aKtUt X B.ly.ksw capSource sep⟩
  · rintro ⟨_, q, _⟩ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, record, finish, devices, column⟩,
      words, writes, ⟨roots, paths⟩, fresh, keep, fresh1⟩
    have tab : TabKeep st s q := TabKeep.ofW vr writes fun _ h => h
    have after : SysL st H' Cs OS' ia ie q := h1.1
    obtain ⟨_, _, _, kinds, _, _⟩ := after.sys.stz.1.1.mdbS
    have headers := finish keep
    obtain ⟨Pt', Tb', Te', Lv', r2, separate⟩ :=
      record kinds after.sys.fr words tab roots paths fresh headers
    exact ⟨H', OS', Vn, Vc', Pt', Tb', Te', Lv', h1, h2, h3, h4, h5, h6, devices, headers, r2, separate,
      column fresh1 words⟩

end top

end Fl4ProofsA64.P1.W7.R.ST
