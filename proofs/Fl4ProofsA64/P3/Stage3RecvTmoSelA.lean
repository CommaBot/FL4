/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the timeout selector of a waiting sender is closed by the record**.

`FaultOKA` of a timeout fault asks `tcbSchedContext = none ∧ mem (scA snd) = 0`. The record already relates the two
(`SchedRelA.tcb`: `tcbSchedContext = optScA m (mem (scA t))`, `optScA m w = none ↔ w = 0`), so a timeout fault of a thread
without an SC is `FaultOKA` and one with an SC is the `tcbSchedContext ≠ none` disjunct of `recvSendA` / `recvPushA`:

* `JStage3A.faultOK_tmoNoScA`: a timeout fault of a thread of `Z.T` without an SC is `FaultOKA`.
* `JStage3A.tmoSelA`: any timeout fault of a thread of `Z.T` is `FaultOKA` or has an SC.
* `JStage3A.sndFaultSelA`: for a fault `f`, the `hsnd` disjunct of `recvSendA` from `FaultOKA` of the non-timeout faults only.

Used by `recvSendA`, whose `hsnd` asks `FaultOKA` of the non-timeout faults only.
No new premise: the selector `timeout of a sender without SC needs mem scA = 0` of Executors 10/11 is gone.
[P] none. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvBlockA
import Fl4ProofsA64.P3.EpFaultXferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A thread of `Z.T` without an SC has the SC word `0`. -/
theorem JStage3A.scWord_zeroA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {u : U64} (hu : u ∈ Z.T) {y : Tcb} (hk : σ.kheap (specPtr u) = some (.tcb y))
    (hn : y.tcbSchedContext = none) : L.mem s (scA u) = 0#u64 := by
  obtain ⟨y', hy', hys⟩ := J.sr.sch.tcb u hu
  rw [hk] at hy'
  cases hy'
  rw [hn] at hys
  by_contra h
  unfold optScA at hys
  rw [if_neg h] at hys
  cases hys

/-- A timeout fault of a thread without an SC is `FaultOKA`. -/
theorem JStage3A.faultOK_tmoNoScA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {u : U64} (hu : u ∈ Z.T) {y : Tcb} (hk : σ.kheap (specPtr u) = some (.tcb y))
    (hn : y.tcbSchedContext = none) (rbo : Option ObjRef) (b : Data) :
    Endp.FaultOKA (L := L) s u rbo y (.timeout b) :=
  ⟨hn, J.scWord_zeroA hu hk hn⟩

/-- **Every timeout fault is `FaultOKA` or has an SC.** -/
theorem JStage3A.tmoSelA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {u : U64} (hu : u ∈ Z.T) {y : Tcb} (hk : σ.kheap (specPtr u) = some (.tcb y))
    (rbo : Option ObjRef) {b : Data} (hf : y.tcbFault = some (.timeout b)) :
    (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s u rbo y f) ∨
      ∃ b', y.tcbFault = some (.timeout b') ∧ y.tcbSchedContext ≠ none := by
  by_cases h : y.tcbSchedContext = none
  · exact Or.inl ⟨_, hf, J.faultOK_tmoNoScA hu hk h rbo b⟩
  · exact Or.inr ⟨b, hf, h⟩

/-- The sender-fault disjunct of `recvSendA` / `recvPushA` from `FaultOKA` of the non-timeout faults only. -/
theorem JStage3A.sndFaultSelA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {u : U64} (hu : u ∈ Z.T) {y : Tcb} (hk : σ.kheap (specPtr u) = some (.tcb y))
    (rbo : Option ObjRef) {f : Fault} (hf : y.tcbFault = some f)
    (hok : (∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s u rbo y f) :
    (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s u rbo y f) ∨
      ∃ b', y.tcbFault = some (.timeout b') ∧ y.tcbSchedContext ≠ none := by
  by_cases h : ∃ b, f = .timeout b
  · obtain ⟨b, rfl⟩ := h
    exact J.tmoSelA hu hk rbo hf
  · exact Or.inl ⟨f, hf, hok fun b e => h ⟨b, e⟩⟩

end

end

end Fl4ProofsA64.P3
