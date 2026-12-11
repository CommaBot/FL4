import Fl4ProofsA64.P1.S1aActUtPlace

/-!
P1 (aarch64, Wave 35 slot 3): **`SysPlace` over the grown heap after a Retype of an Endpoint or a Notification, from a fact about the invoked Untyped only.**

A Notification's words join `Ω`, so `SysPlace.win` needs the new object inside the kernel window. The chain does not say that every RAM Untyped is in the window (`UtWinCapA` is a field of P3's joint record), so it is taken for the one Untyped this run retypes.

* **`RtWin p sb`**: the source Untyped `[p, p + 2^sb)` lies in the kernel window `[PPTR_BASE, PPTR_BASE + 2^44)` (the body of P3's `UtWinCapA` for one Untyped; `RtWin` is that body, so `UtWinCapA st OS s` gives it by `rfl`).
* **`RtEN nt p sb`** (Wave 36: was `UtNtOK`): the object type this run created is an Endpoint (`nt = 2`), or it is a Notification (`nt = 3`) and `RtWin p sb`. `RtEN.en`: in both cases `nt ∈ {2, 3}`.
* **`RtFam nt p sb`** (Wave 36): the object types a Retype step may create; today `RtFam = RtEN`, and a type joins it together with its chain/placement/`RunVcpuInv` lemmas (the dispatch module `S1aActUtFam`), as one disjunct.
* **`S1aRtIn.sysPlace_inWin`**: `SysPlace` for `nt ∈ {2, 3}` when the source Untyped is in the window.
* **`S1aRtIn.sysPlace_nt`**: `SysPlace` from `RtEN` (the Endpoint case is `sysPlace_ep`, which needs no window fact).

[V?] the `nt = 3` branch of `RtEN`: its window fact holds at the Retype witness state (`ut_utWin`), but no witness message creates a Notification.
Premises: those of `sysPlace_ep`. No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The kernel window of one Untyped** (module docstring): the body of `UtWinCapA`. -/
def RtWin (p sb : U64) : Prop :=
  layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44

/-- **The Endpoint / Notification branch of the object type of a Retype step** (module docstring; was `UtNtOK`). -/
def RtEN (nt p sb : U64) : Prop :=
  nt.val = 2 ∨ (nt.val = 3 ∧ RtWin p sb)

theorem RtEN.en (h : RtEN nt p sb) : nt.val = 2 ∨ nt.val = 3 := h.imp id And.left

/-- **The Scheduling Context branch** (Wave 36): `new_type = 5` from an Untyped in the kernel window (the new SC's words join `Ω`, so `SysPlace.win` needs the window; `S1aActUtRtG1`). -/
def RtSC (nt p sb : U64) : Prop := nt.val = 5 ∧ RtWin p sb

/-- **The Thread branch** (Wave 36): `new_type = 1` from an Untyped in the kernel window, **and the state fact the TCB creation owes the chain**: the new TCBs' `BOUND_VCPU` (`+3664`) and `RUN_VCPU` words are zero at the end state `q`
(the creation's words are pinned by the execution, not by the heap: `WinT` keeps them as "zero or `TcbInitK`"; the value comes from `create_object`'s Thread branch, P3's `factsNR` / `utRetype_vcpu0A`). The branch carries the fact, not the common hook (`S1aActUtRtG2`). -/
def RtTCB (st : machine.Store S) [L : LawfulStore st] (q : S) (aligned nt us win p sb : U64) : Prop :=
  nt.val = 1 ∧ RtWin p sb ∧ ∀ j, j < win.val →
    L.mem q (core.num.U64.wrapping_add (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
    L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64

/-- **The object types a Retype step may create** (module docstring): a disjunction, one disjunct per type with its chain / placement / `RunVcpuInv` lemmas (today Endpoint, Notification, Scheduling Context and Thread); a branch may carry facts about the end state `q` of the decode. -/
def RtFam (st : machine.Store S) [L : LawfulStore st] (q : S) (aligned nt us win p sb : U64) : Prop :=
  RtEN nt p sb ∨ RtSC nt p sb ∨ RtTCB st q aligned nt us win p sb

/-- The state-free part of `RtFam`: the Endpoint / Notification and Scheduling Context branches (what the closed witnesses of `P3/S1aActUt*N` establish). -/
def RtFam0 (nt p sb : U64) : Prop := RtEN nt p sb ∨ RtSC nt p sb

theorem RtFam0.fam (h : RtFam0 nt p sb) : RtFam st q aligned nt us win p sb := h.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem RtEN.fam (h : RtEN nt p sb) : RtFam st q aligned nt us win p sb := Or.inl h

theorem RtSC.fam (h : RtSC nt p sb) : RtFam st q aligned nt us win p sb := Or.inr (Or.inl h)

theorem RtTCB.fam (h : RtTCB st q aligned nt us win p sb) : RtFam st q aligned nt us win p sb := Or.inr (Or.inr h)

/-- **`SysPlace` over the grown heap for an Endpoint or a Notification, when the source Untyped lies in the kernel window.** -/
theorem S1aRtIn.sysPlace_inWin
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 2 ∨ nt.val = 3) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q)
    (inWin : RtWin p sb) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  unfold RtWin at inWin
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

/-- **`SysPlace` over the grown heap after a Retype step of type `RtEN`.** -/
theorem S1aRtIn.sysPlace_nt
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : RtEN nt p sb) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  rcases hnt with two | ⟨three, inWin⟩
  · exact E.sysPlace_ep two h1 hd hsp B
  · exact E.sysPlace_inWin (Or.inr three) h1 hd hsp B inWin

end Fl4ProofsA64.P1.W7.R.ST
