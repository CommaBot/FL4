import Fl4ProofsA64.P1.S1aActUtPlace

/-!
P1 (aarch64, Wave 35 slot 3): **`SysPlace` over the grown heap after a Retype of an Endpoint or a Notification, from a fact about the invoked Untyped only.**

A Notification's words join `Ω`, so `SysPlace.win` needs the new object inside the kernel window. The chain does not say that every RAM Untyped is in the window (`UtWinCapA` is a field of P3's joint record), so it is taken for the one Untyped this run retypes.

* **`UtNtOK nt p sb`**: the object type this run created is an Endpoint (`nt = 2`), or it is a Notification (`nt = 3`) and the source Untyped `[p, p + 2^sb)` lies in the kernel window. `UtNtOK.en`: in both cases `nt ∈ {2, 3}`.
* **`S1aRtIn.sysPlace_inWin`**: `SysPlace` for `nt ∈ {2, 3}` when the source Untyped is in the window.
* **`S1aRtIn.sysPlace_nt`**: `SysPlace` from `UtNtOK` (the Endpoint case is `sysPlace_ep`, which needs no window fact).

[V?] the `nt = 3` branch of `UtNtOK`: its window fact holds at the Retype witness state (`ut_utWin`), but no witness message creates a Notification.
Premises: those of `sysPlace_ep`. No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The object type of a Retype step**: an Endpoint, or a Notification from an Untyped in the kernel window (module docstring). -/
def UtNtOK (nt p sb : U64) : Prop :=
  nt.val = 2 ∨ (nt.val = 3 ∧ layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44)

theorem UtNtOK.en (h : UtNtOK nt p sb) : nt.val = 2 ∨ nt.val = 3 := h.imp id And.left

/-- **`SysPlace` over the grown heap for an Endpoint or a Notification, when the source Untyped lies in the kernel window.** -/
theorem S1aRtIn.sysPlace_inWin
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q)
    (inWin : layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  have eOS := E.slots_en hnt h1 hsp
  have eT := E.tcbs_en hnt h1
  have omegaWin : ∀ b ∈ H'.omega, layout.PPTR_BASE.val ≤ b.val ∧ b.val < layout.PPTR_TOP.val := by
    rintro b ⟨al, t, k, obj, kind, inside⟩
    rcases E.creation.ex t k obj with old | ⟨-, j, hj, base, new⟩
    · rw [h1] at old
      exact E.place.win.omega b ⟨al, t, k, old, kind, inside⟩
    have bits := newKind_bitsA new E.creation.A.hn E.kept.us64
    have at_j := bj_facts hj (E.creation.A.aw.trans E.creation.A.pf)
    rw [← base] at at_j
    unfold InObj at inside
    rw [bits] at inside
    have low := E.creation.A.pa
    have high := E.creation.A.aw
    have top : layout.PPTR_BASE.val + 2 ^ 44 ≤ layout.PPTR_TOP.val := by
      rw [layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq]; norm_num
    omega
  have ty := E.slotTy_en hnt h1 hd hsp B
  rw [eOS] at ty ⊢
  exact
    { heap := E.heapOK
      os :=
        { slot := fun x hx => E.slotW_en hnt h1 (E.place.os.slot x hx)
          fit := E.place.os.fit
          disj := E.place.os.disj
          nz := E.place.os.nz }
      win := ⟨fun t ht => E.place.win.tcb t (by rw [eT] at ht; exact ht), omegaWin⟩
      ty := ty
      core0 := E.place.core0
      ext := E.place.ext
      src := E.place.src
      slotw := by
        rw [eT]
        exact ⟨E.place.slotw.1, fun o a b => (E.place.slotw.2 o a b).imp id fun g =>
          ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩⟩
      wu := by rw [E.ksb]; exact E.place.wu }

/-- **`SysPlace` over the grown heap after a Retype step of type `UtNtOK`.** -/
theorem S1aRtIn.sysPlace_nt
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : UtNtOK nt p sb) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  rcases hnt with two | ⟨three, inWin⟩
  · exact E.sysPlace_ep two h1 hd hsp B
  · exact E.sysPlace_inWin (Or.inr three) h1 hd hsp B inWin

end Fl4ProofsA64.P1.W7.R.ST
