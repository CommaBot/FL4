/-
P4 (DESIGN.md §9), S4 (VmFacts line), AArch64: **`PostSchedVm` after `fl4Schedule`**: from `SigInv` and `VmFin` at the
post-body state `τp`, every outcome `y` of `fl4Schedule` satisfies `PostSchedVm y.2`. The TCB-timer step (`fl4Awaken`) is the
named premise `hAw` (S1b's `fl4TimerFires_K`, adapted to `VmFin`), the rest of the schedule is `FrameC`
(`VmFacts.of_frameC`, `FinK.keep`), then `postSchedVm_of`. Named premise: `hAw`.
-/
import Fl4ProofsA64.P4.AcVmAct
import Fl4ProofsA64.P4.AcTimer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {S : Set ObjRef}

theorem VmFin.of_frameC {σ σ' : State Unit} (h : VmFin σ) (hf : FrameC σ σ') : VmFin σ' :=
  ⟨h.1.of_frameC hf, h.2.keep (ObjKeep.of_frameC hf) (CapKeep.of_frameC hf)⟩

/-- **`PostSchedVm` at every outcome of the schedule.** `hAw` [named]: the fired TCB timers keep `VmFin`. -/
theorem postSchedVm_schedule (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hAw : ∀ σ σ' : State Unit, VmFin σ → fl4TimerFires σ σ' → VmFin σ') (limit : Nat)
    (view : State Unit → Fl4TimerView) {τp : State Unit} (hI : SigInv aag S τp) (hV : VmFin τp) :
    ∀ y ∈ ((fl4Schedule limit view : SMonad Unit Unit) τp).1, PostSchedVm y.2 := by
  intro y hy
  unfold fl4Schedule at hy
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hy
  have hf : FrameC s1 y.2 := (inferInstance : IsFC (fl4ScheduleRest (Z := Unit) limit view)).fc s1 y h2
  obtain ⟨-, hI1⟩ := fl4Awaken_iv (S := S) hm hfire τp hI ((), s1) h1
  exact postSchedVm_of hm hact (PasRefined.of_frameC hI1.pas hf) ((hAw τp s1 hV h1).of_frameC hf)

end

end Fl4ProofsA64.P4
