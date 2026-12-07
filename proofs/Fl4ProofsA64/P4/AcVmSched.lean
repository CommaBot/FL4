/-
P4 (DESIGN.md §9), S4 (VmFacts line), AArch64: **`PostSchedVm` after `fl4Schedule`**: from `SigInv` and `VmFin` at the
post-body state `τp`, every outcome `y` of `fl4Schedule` satisfies `PostSchedVm y.2`. The TCB-timer step (`fl4Awaken`) keeps `VmFin`
(`vmFin_timerFires`, from S1b's `fl4TimerFires_K`: `hq` is `SigInv.qb` on the bound notifications), the rest of the schedule is
`FrameC` (`VmFacts.of_frameC`, `FinK.keep`), then `postSchedVm_of`. No premises.
-/
import Fl4ProofsA64.P4.AcVmAct
import Fl4ProofsA64.P4.AcTimer
import Fl4ProofsA64.P4.AcAwakenK

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {S : Set ObjRef}

theorem VmFin.of_frameC {σ σ' : State Unit} (h : VmFin σ) (hf : FrameC σ σ') : VmFin σ' :=
  ⟨h.1.of_frameC hf, h.2.keep (ObjKeep.of_frameC hf) (CapKeep.of_frameC hf)⟩

/-- **The fired TCB timers keep `VmFin`** (`hq`: the bound notifications' queues are blocked on them). -/
theorem vmFin_timerFires {σ σ' : State Unit} (h : VmFin σ)
    (hq : NtfnQueueBlockedA {n | ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n} σ)
    (hf : fl4TimerFires σ σ') : VmFin σ' := by
  obtain ⟨K, B, T, -, A, N⟩ := fl4TimerFires_K h.2 h.1.bound hq hf
  exact ⟨{ lr := by rw [A]; exact h.1.lr
           bound := B
           boundN := fun p t n y hp hb hn => by
             obtain ⟨t0, hp0, e1, -⟩ := T p t hp
             obtain ⟨y0, hn0, e⟩ := N n y hn
             rw [e]; exact h.1.boundN p t0 n y0 hp0 (e1 ▸ hb) hn0
           frame := K.frame }, K⟩

/-- **`PostSchedVm` at every outcome of the schedule.** -/
theorem postSchedVm_schedule (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (limit : Nat)
    (view : State Unit → Fl4TimerView) {τp : State Unit} (hI : SigInv aag S τp) (hV : VmFin τp) :
    ∀ y ∈ ((fl4Schedule limit view : SMonad Unit Unit) τp).1, PostSchedVm y.2 := by
  intro y hy
  unfold fl4Schedule at hy
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hy
  have hf : FrameC s1 y.2 := (inferInstance : IsFC (fl4ScheduleRest (Z := Unit) limit view)).fc s1 y h2
  obtain ⟨-, hI1⟩ := fl4Awaken_iv (S := S) hm hfire τp hI ((), s1) h1
  exact postSchedVm_of hm hact (PasRefined.of_frameC hI1.pas hf) ((vmFin_timerFires hV (fun m x q hm hk hq' t ht => hI.qb m x q (by
      obtain ⟨t', tc, e1, e2⟩ := hm; exact hI.bnd t' tc m e1 e2) hk hq' t ht) h1).of_frameC hf)

end

end Fl4ProofsA64.P4
