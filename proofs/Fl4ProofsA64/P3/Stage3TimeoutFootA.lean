/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the footprint of the timeout send** (`faults.handle_timeout`,
`EntryTimeoutA.send`, the `PartFrA.wr` of the `check_budget` timeout-send frame).

`faults.handle_timeout` reads the timeout-handler slot, stores the four timeout-fault words of the TCB
(`timeoutFaultWordsA`, offsets 3376..3400: `TcbStepWA`), then runs `send_ipc` (blocking, no call) on the handler
endpoint. **`handleTimeout_footA`**: if that `send_ipc` (at the faulted state) writes inside `W`, the whole
`handle_timeout` writes inside `TcbStepWA ∪ W`. **`handleTimeout_stepNA`**: the `send_ipc` footprint is
`SchedStepNWA` of its own entry state `(s1, σ1)`; the `handle_timeout` footprint is `SchedStepNWA` of `(s, σ)` when the
spec states differ by a TCB write (`SSzA`).

No named premise.
-/
import Fl4ProofsA64.P3.Stage3IpcFootA
import Fl4ProofsA64.P3.Stage3PartialA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem handleTimeout_footA {T : Set U64} (hP : TcbPlaced T) {W : U64 → Prop} {s : S} {a : A}
    {t faultBadge ep handlerBadge slot : U64} {send recv grant grantReply : Bool} (ht : t ∈ T)
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hc : obj.Slot.cap st slot s = ok (.Endpoint ep handlerBadge send recv grant grantReply))
    (deliver : endpoint.send_ipc st ar (timeoutFaultWordsA st s t faultBadge) a true false handlerBadge
      grant grantReply false t ep ⦃ r => WritesIn st (timeoutFaultWordsA st s t faultBadge) r.1 W ⦄) :
    faults.handle_timeout st ar s a t (.Timeout faultBadge) ⦃ r =>
      WritesIn st s r.1 (fun b => TcbStepWA T b ∨ W b) ⦄ := by
  unfold faults.handle_timeout faults.send_fault_ipc
  simp only [hslot, bind_ok, hc, setTimeoutFault_exactA, uncurry_apply_pair, Std.bind_assoc]
  refine WP.spec_bind deliver ?_
  rintro ⟨s', a'⟩ hw
  simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
  exact (WritesIn.trans (timeoutFaultWordsA_wr hP ht s faultBadge) hw)

/-- The `handle_timeout` footprint as a Stage-3 write set of its entry state, from the `send_ipc` footprint at the
faulted state. -/
theorem handleTimeout_stepNA {N E Rp : Set U64} {Z : XSetsA} {m : Fl4SpecA64.McState} (hP : TcbPlaced Z.T)
    {s : S} {a : A} {σ σ1 : Fl4SpecA64.State Unit} (hz : SSzA σ σ1)
    {t faultBadge ep handlerBadge slot : U64} {send recv grant grantReply : Bool} (ht : t ∈ Z.T)
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hc : obj.Slot.cap st slot s = ok (.Endpoint ep handlerBadge send recv grant grantReply))
    (deliver : endpoint.send_ipc st ar (timeoutFaultWordsA st s t faultBadge) a true false handlerBadge
      grant grantReply false t ep ⦃ r =>
        WritesIn st (timeoutFaultWordsA st s t faultBadge) r.1
          (SchedStepNWA (st := st) N E Rp Z m σ1 (timeoutFaultWordsA st s t faultBadge)) ⦄) :
    faults.handle_timeout st ar s a t (.Timeout faultBadge) ⦃ r =>
      WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ⦄ := by
  refine WP.spec_mono (handleTimeout_footA hP ht hslot hc deliver) ?_
  intro r hw
  have hk : L.ksb (timeoutFaultWordsA st s t faultBadge) = L.ksb s := (timeoutFaultWordsA_wr hP ht s faultBadge).1
  exact hw.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h)) (fun h => schedStepN_backA hz hk h)

end

end

end Fl4ProofsA64.P3.Endp
