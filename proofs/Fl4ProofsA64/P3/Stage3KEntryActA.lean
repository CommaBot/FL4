/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A): **the activation inputs from the record**.

`JStage3A.finishInputsA`: at a record state, `ScheduleFinishInputsA` holds. `nonnull` is the record's `scNZ`; the
activation's `pc` (the stored `FAULT_IP` word is the saved `faultIP` register) is the record's TCB register relation
(`TcbRelE.regs`) at the current thread.

Named premises: [P] `Fl4TicksToUsAgreeA`; [J] `legal` (the current thread's state at activation); [J] `guest` (S4:
`FinishVcpuReadyA` on `TS_RUNNING_VM`).

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The activation inputs from the record** (module docstring). -/
theorem JStage3A.finishInputsA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (ticks : Fl4TicksToUsAgreeA ar a)
    (legal : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState)
    (guest : ∀ s1 σ1 y,
      sched.activate_thread st ar s a = ok (s1, a) →
      fl4ActivateThread (Z := Unit) σ = ({((), σ1)}, False) →
      σ1.kheap σ1.curThread = some (.tcb y) → y.tcbState = .ext .runningVM →
      FinishVcpuReadyA (st := st) Z m κ s1 a σ1 y ar) :
    ScheduleFinishInputsA (st := st) Z m κ s a σ ar := by
  have H := J.yieldQueueA
  have ht := H.sched.curT
  have hcur := H.sched.sch.curThread
  obtain ⟨x, hx, R⟩ := J.ep.tcb (L.curW s) ht
  have hk : σ.kheap σ.curThread = some (.tcb x) := by rw [hcur]; exact hx
  refine ⟨J.scNZ, ticks, ⟨x, hk, legal x hk, ?_⟩, guest⟩
  have r := R.regs .faultIP
  have e : regIdxA .faultIP = layout.reg.FAULT_IP := by unfold regIdxA layout.reg.FAULT_IP; rfl
  rw [e] at r
  exact r

end

end Fl4ProofsA64.P3.Sched
