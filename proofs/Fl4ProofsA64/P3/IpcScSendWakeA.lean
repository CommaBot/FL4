/-
P3 (AArch64): wake the receiver after a donating reply push and preserve
the updated reply stack through the state write, refill check and switch.
-/
import Fl4ProofsA64.P3.IpcScSendRunningA
import Fl4ProofsA64.P3.IpcScSendSwitchA
import Fl4ProofsA64.P3.IpcScEndpointPushProgramA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

attribute [local irreducible] sendPushRunningStateA updK stsAct

set_option maxHeartbeats 25000 in
/-- The receiver runs after the donation, keeping the new reply stack. -/
theorem sendWakeAfterPushA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {d : U64} (hd : d ∈ Z.T) (hon : L.mem s (affA d) = L.cpu s)
    {x : Tcb} (hk : σ.kheap (specPtr d) = some (.tcb x)) (hst : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hb : RelIfBoundSc σ (specPtr d)) :
    wakeAfterReplyPushA (st := st) s a d ⦃ out => out.2 = a ∧ ∃ σ',
      (setThreadState (specPtr d) .running >>= fun _ => specSendTailA (specPtr d)) σ = ({((), σ')}, False) ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ⦄ := by
  have hp := sendPushRunningHeapA σ d x
  have hnr : runnable x.tcbState = false := hst.1
  have nq := sendPushRunningNotQueuedA x (H.notQueued hk hnr)
  have program : wakeAfterReplyPushA (st := st) s a d =
      (do
        let s1 ← sched.set_thread_state st s d sched.TS_RUNNING
        let s' ← (do
          let s2 ← endpoint.unblock_sporadic st s1 d
          sched.possible_switch_to st s2 d)
        ok (s', a)) := by
    simp only [wakeAfterReplyPushA, Std.bind_tc_eq, Std.bind_assoc]
  rw [program]
  refine WP.spec_bind (sendPushSetRunningA H P PE HE HS hd hk hst hq hb) ?_
  rintro s1 ⟨H1, E1, S1⟩
  have hon1 : L.mem s1 (affA d) = L.cpu s1 := by rw [H.aff_eq H1 hd hd, H.cpu_eq H1, hon]
  refine WP.spec_bind (sendPushSwitchA H1 P PE E1 S1 hd hon1 hp rfl nq.2) ?_
  rintro s' ⟨σ', htail, E', H', S'⟩
  rw [WP.spec_ok]
  exact ⟨rfl, σ', (nd_bind_one (sendPushRunningSpecA hk) _).trans htail, E', H', S'⟩

end
end Fl4ProofsA64.P3.Endp
