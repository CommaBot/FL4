/-
P4 (DESIGN.md §9), S3a, AArch64: **`JStage3EntryA ⇒` the current thread has a scheduling context and is in no IPC
queue** (`AcInvCurA`), with non-vacuity at `w1`. The source is the record field `curInv` (P3 `CurInvA`). It gives the
IPC tops two facts: a donating send of the current thread has a context to donate, and the current thread is not a thread
blocked on an endpoint (the receiver or sender it meets). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcInvQBridgeA

namespace Fl4ProofsA64.P4

open Fl4SpecA64
open Classical

/-- The current thread: bound to a context, and not blocked in an IPC queue. -/
structure AcInvCurA {Z : Type} (σ : State Z) : Prop where
  cur : ∃ t sc, σ.kheap σ.curThread = some (.tcb t) ∧ t.tcbSchedContext = some sc ∧
    ipcQueuedThreadState t.tcbState = false

theorem AcInvCurA.hasSc {Z : Type} {σ : State Z} (h : AcInvCurA σ) {t : Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb t)) : t.tcbSchedContext ≠ none := by
  obtain ⟨t', sc, hk', hsc, _⟩ := h.cur
  rw [hk] at hk'
  cases hk'
  rw [hsc]
  simp

/-- The current thread is not a thread in an IPC-queued state. -/
theorem AcInvCurA.ne_queued {Z : Type} {σ : State Z} (h : AcInvCurA σ) {u : ObjRef} {x : Tcb}
    (hk : σ.kheap u = some (.tcb x)) (hq : ipcQueuedThreadState x.tcbState = true) : σ.curThread ≠ u := by
  intro e
  obtain ⟨t', _, hk', _, hnq⟩ := h.cur
  rw [e, hk] at hk'
  cases hk'
  rw [hq] at hnq
  cases hnq

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3EntryA ⇒ AcInvCurA`**, 0 new premises. -/
theorem AcInvCurA.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : AcInvCurA σ := by
  obtain ⟨t, hk, hsc, hq⟩ := X.curInv.tcb
  exact ⟨t, _, hk, hsc, hq⟩

end

end

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`AcInvCurA` at the `w1` boot state on a one-node platform**. -/
theorem w1_acInvCur {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    AcInvCurA (w1SUA KB IB 1 now mt sl uw) :=
  AcInvCurA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr)

end Fl4ProofsA64.P4
