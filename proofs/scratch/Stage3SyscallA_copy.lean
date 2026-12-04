/-
P3 (aarch64, A64-P3 Stage 3, T3 G4): **the syscall-entry record** `JSyscallA` (Architect ruling G4, F5).

`JSyscallA` extends `JStage3EntryA` with the four facts of the previous kernel exit's `schedule` (+ `activate_thread`):

* `act`: `σ.schedulerAction = .resumeCurThread`;
* `running`: the current thread's state word is runnable;
* `curSc`: a non-zero current-thread SC word is the core's current SC (`cscW`);
* `cur`: the current thread's release-queue bit is clear and its SC word is non-zero.

Not true at `w1` (the boot state is `switchThread root`): the first syscall comes after the first `schedule`.

* `JSyscallA.noSwitch`: `JStage3TA`'s `noSwitch` (one line).
* `JSyscallA.actW`: `L.actionW s = 0#u64`, i.e. `DecPre.act`.

Named premises: none (the fields are the record's [J] facts; their producer, the schedule post, is a separate item).
-/
import Fl4ProofsA64.P3.Stage3TA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The syscall-entry record** (module docstring). -/
structure JSyscallA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) : Prop
    extends JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m where
  /-- [J] (G4) The previous exit's `schedule` left the scheduler action at `resumeCurThread`. -/
  act : σ.schedulerAction = .resumeCurThread
  /-- [J] (G4) The current thread is runnable (`activate_thread`'s post). -/
  running : Runnable (L.mem s (stA (L.curW s)))
  /-- [J] (G4) A non-zero current-thread SC word is the core's current SC. -/
  curSc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))
  /-- [J] (G4) The current thread is not in the release queue and has an SC. -/
  cur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64

variable {st} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`JStage3TA`'s `noSwitch` from the syscall-entry record.** -/
theorem JSyscallA.noSwitch (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ u, σ.schedulerAction ≠ .switchThread u := fun u => by rw [J.act]; intro h; cases h

/-- **`DecPre.act`**: the scheduler-action word is `0` (`actOfA` of the word is `resumeCurThread`). -/
theorem JSyscallA.actW (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    L.actionW s = 0#u64 := by
  have h := J.sr.sch.act
  rw [J.act] at h
  unfold actOfA at h
  by_cases h0 : L.actionW s = 0#u64
  · exact h0
  · rw [if_neg h0] at h
    by_cases h1 : L.actionW s = 1#u64
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h; cases h

end

end

end Fl4ProofsA64.P3
