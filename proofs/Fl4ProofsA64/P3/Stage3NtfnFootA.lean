/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **from the notification footprint `FpNA` to the Stage-3
write set `SchedStepNWA`** (the IRQ-arm / `timer.fire` signal frames).

* **`nwrite_stepNA`**: a word the notification code writes (`NWrite`: the first 40 bytes of a notification, the TCB
  words `stA`, `tBlockA`, `badgeRegA`, the `Ep` links, the fault type) is a notification word (`IpcObjWA`) or a TCB word
  of `TcbStepWA`.
* **`FpNA.stepN`**: `FpNA … MWrA` is `WritesIn … SchedStepNWA`.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3IpcFootA
import Fl4ProofsA64.P3.SchedFootNA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A notification-code word is a Stage-3 scheduler-step word.** -/
theorem nwrite_stepNA {N E R : Set U64} {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S}
    (hP : TcbPlaced Z.T) {b : U64} (h : NWrite N Z.T b) : SchedStepNWA (st := st) N E R Z m σ s b := by
  rcases h with ⟨n, hn, h1, h2⟩ | ⟨t, ht, h⟩
  · exact Or.inr (Or.inl ⟨n, hn, h1, by omega⟩)
  · have hta := hP t ht
    have hfit := hta.fits
    have wv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := by
      intro K hK; rw [wa_valm]; omega
    refine Or.inl (Or.inr ?_)
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Endp.tcbStepWA_of_off hP ht 3328 (by omega) (by omega) (by omega) (by omega) (Endp.val_st hta)
    · exact Endp.tcbStepWA_of_off hP ht 3336 (by omega) (by omega) (by omega) (by omega) (Endp.val_blk hta)
    · refine Endp.tcbStepWA_of_off hP ht 256 (by omega) (by omega) (by omega) (by omega) ?_
      rw [badgeRegA_eq, wv _ (by simp)]; rfl
    · exact Endp.tcbStepWA_of_off hP ht 3496 (by omega) (by omega) (by omega) (by omega) (Endp.val_next hta)
    · exact Endp.tcbStepWA_of_off hP ht 3504 (by omega) (by omega) (by omega) (by omega) (Endp.val_prev hta)
    · refine Endp.tcbStepWA_of_off hP ht 3376 (by omega) (by omega) (by omega) (by omega) ?_
      rw [wv _ (by simp)]; rfl

/-- **The notification footprint is a Stage-3 write set.** -/
theorem FpNA.stepN {N E R : Set U64} {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s s' : S}
    (hP : TcbPlaced Z.T)
    (h : FpNA st N Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s s') :
    WritesIn st s s' (SchedStepNWA (st := st) N E R Z m σ s) :=
  h.mono fun _ hb => hb.elim (nwrite_stepNA hP) fun hw => Or.inl (Or.inl hw)

end

end

end Fl4ProofsA64.P3.Notif
