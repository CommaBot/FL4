/-
P3 (aarch64, A64-P3 Stage 3, e5b): **the frozen footprint of `cancel_ipc` of a receive-blocked thread**.

* `CancelFootA Rp T s t`: the words the cancel of the receive-blocked `t` writes (Rust `ipc.rs` `cancel_ipc`,
  RecvBlocked arm = `clear_fault` + `ep_dequeue` + `reply_unlink` + `set_thread_state Inactive`): the fault word of
  `t`, the endpoint finaliser's words `EpSigWA` (endpoint words, `Ep` links, state words and reply words of the
  threads queued on `t`'s endpoint) and the narrow scheduler block `SKsA` (the action word). No `scA`, no `nScA`,
  no reply-stack, no notification word: `set_thread_state` of a non-current thread only writes the action word
  (`schedule_tcb_refinesA`).
* `schedFootE0A_ks`: the scheduler footprint at `SKsA` only (`back` and `scheduleTcb` of `SchedFootEA`), which
  `cancel_ipc_recvF` / `cancel_ipc_recvNRF` take for `Wr`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.IpcScFootA
import Fl4ProofsA64.P3.ReplyCancelFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The footprint of the cancel of the receive-blocked `t`** (module docstring). -/
def CancelFootA (Rp T : Set U64) (s : S) (t : U64) (b : U64) : Prop :=
  b = tFaultA t ∨
    EpSigWA Rp {q | q ∈ T ∧ L.mem s (tBlockA q) = L.mem s (tBlockA t)} (L.mem s (tBlockA t)) b ∨
    SKsA (L.ksb s) b

/-- The scheduler footprint at `SKsA` only: `set_thread_state` writes the action word (`schedule_tcb_refinesA`). -/
theorem schedFootE0A_ks {Z : XSetsA} {m : McState} {κ : U64 → U64} {E R : Set U64} {Bf : Set (U64 × Word)} :
    SchedFootE0A st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun _ s b => SKsA (L.ksb s) b) := by
  refine ⟨?_, ?_⟩
  · intro σ σ1 s s1 b _ hk h
    rw [← hk]
    exact h
  · rintro s σ t hRel ⟨Q, R', H⟩ _
    refine WP.spec_mono (schedule_tcb_refinesA H t (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
    rintro s' ⟨hw, -⟩
    exact hw.mono fun b hb => hb ▸ H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])

end

end

end Fl4ProofsA64.P3.Endp
