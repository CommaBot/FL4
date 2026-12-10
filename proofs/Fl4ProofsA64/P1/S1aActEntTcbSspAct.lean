import Fl4ProofsA64.P1.S1aActEntTcbWrAct
import Fl4ProofsA64.P1.QueueCaiFr

/-!
P1 (aarch64, Wave 36 slot 2, leaf 2): **`SchedAct` for the fault-handler install of `thread_control_sched`** (the building blocks of the `SetSchedParams` / `Configure` arms' `InvDec`).

* **`SchedAct.ofCaiFr`**: `SchedAct` follows a `CaiFr` step (QueueCaiFr: the scheduling words `cancel_all_ipc` keeps) whose scheduler action is kept or `CHOOSE_NEW`
  (`install_tcb_cap.cai` / `.delRI`'s conclusions).

Premises: none (hypotheses only). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Scs : Set U64}

/-- **`SchedAct` follows a `CaiFr` step with the action kept or `CHOOSE_NEW`** (module docstring). -/
theorem SchedAct.ofCaiFr {s s' : S} (hs : SchedAct st s) (hT : TcbPlaced T) (hct : L.curW s ∈ T)
    (F : CaiFr st T Scs 0#u64 s s') (ha : L.actionW s' = L.actionW s ∨ L.actionW s' = 1#u64) : SchedAct st s' := by
  intro h0 hn
  have h0' : L.actionW s = 0#u64 := by
    rcases ha with e | e
    · rw [← e]; exact h0
    · rw [e] at h0; exact absurd h0 (by decide)
  rw [F.idle, F.cur] at hn
  obtain ⟨hr, hq1, hq2⟩ := hs h0' hn
  have hc0 : L.curW s ≠ 0#u64 := fun e => (hT _ hct).ne0 (by rw [e]; rfl)
  have hnb : ¬ Blocked (L.mem s (stA (L.curW s))) := fun hb => not_runnable_of_blocked hb hr
  have e1 := F.nb _ hct hc0 hnb
  have e2 := F.inq _ hct hc0 hnb (by rw [h0']; exact hc0)
  rw [F.cur, e1, e2]
  exact ⟨hr, hq1, hq2⟩

end

end Fl4ProofsA64.P1
