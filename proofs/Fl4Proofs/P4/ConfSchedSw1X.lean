/-
P4 x86_64 confidentiality **X-C1, the first conditional of `switchSchedContext` (`ConfSchedSw1X`; the runs are `ConfSchedSwX`)** (A64 `ConfSchedSc` port, `sw_rr`/`scAndTimer_rr`).
The context change sets `reprogramTimer`, runs the constant-bandwidth unblock check (`ConfRefillX`: readable context, same deterministic update; silent context, invisible),
`commitTime` runs `when` the flag (`commit_rrX`), then `curSc := scp`. `setNextInterrupt` and the flag reset change only unobserved fields (`ConfSchedCtxX`).
Named premises ([S], as the A64 ruling): `hflag` (the MCS accounting channel: `reprogramTimer ∨ scp ≠ curSc` agrees in both runs), `hct`, `hcl`. [P] `X86HwP` only through `setDeadline`.
-/
import Fl4Proofs.P4.ConfSchedCtxX
import Fl4Proofs.P4.ConfRefillX
import Fl4Proofs.P4.ConfSchedAwakenX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The state after the first conditional of `switchSchedContext` (the flag is set when the context changes). -/
def sw5 (σ : State DetExt) (scp : ObjRef) : State DetExt := if scp ≠ σ.curSc then { σ with reprogramTimer := true } else σ

theorem sw5_eq (σ : State DetExt) (scp : ObjRef) :
    sw5 σ scp = updFX σ (sw5 σ scp).reprogramTimer σ.consumedTime σ.curSc := by
  unfold sw5; split_ifs <;> rfl

theorem sw5_frame (σ : State DetExt) (scp : ObjRef) : (sw5 σ scp).curThread = σ.curThread ∧ (sw5 σ scp).schedulerAction = σ.schedulerAction ∧
    (sw5 σ scp).curSc = σ.curSc ∧ (sw5 σ scp).kheap = σ.kheap := by
  unfold sw5; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sw5_flag (σ : State DetExt) (scp : ObjRef) : (sw5 σ scp).reprogramTimer = true ↔ (σ.reprogramTimer = true ∨ scp ≠ σ.curSc) := by
  unfold sw5; split_ifs with h <;> simp [h]

/-- The state after the first conditional of `switchSchedContext`: `scp ≠ curSc` sets the flag and runs the constant-bandwidth unblock check (`ConfRefill`). -/
def Sw1 (σ : State DetExt) (scp : ObjRef) (ρ : State DetExt) : Prop :=
  (scp = σ.curSc ∧ ρ = σ) ∨ (scp ≠ σ.curSc ∧ ∃ w ∈ ((ifConstantBandwidthRefillUnblockCheck (some scp) : SMonad DetExt Unit) { σ with reprogramTimer := true }).1, ρ = w.2)

theorem sw1_ex {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hsx : ∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) :
    ∃ sc n, σ.kheap scp = some (.schedContext sc n) := by
  rcases h with ⟨he, -⟩ | ⟨-, w, hw, -⟩
  · rw [he]; exact hsx
  · obtain ⟨sc, n, h⟩ := ifCB_ex hw
    exact ⟨sc, n, h⟩

theorem sw1_form {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hk : ∃ sc n, σ.kheap scp = some (.schedContext sc n)) :
    ∃ sc n sc', σ.kheap scp = some (.schedContext sc n) ∧ ρ = updK (sw5 σ scp) scp (.schedContext sc' n) ∧
      (scp ≠ σ.curSc → ubR scp σ.curTime sc sc') ∧ (scp = σ.curSc → sc' = sc) := by
  obtain ⟨sc, n, hk⟩ := hk
  rcases h with ⟨he, rfl⟩ | ⟨hne, w, hw, rfl⟩
  · refine ⟨sc, n, sc, hk, ?_, fun h => absurd he h, fun _ => rfl⟩
    unfold sw5; rw [if_neg (not_not.2 he), updK_same hk]
  · obtain ⟨sc', hR, ez⟩ := ubR_run scp σ.curTime { σ with reprogramTimer := true } sc n hk rfl rfl w hw
    refine ⟨sc, n, sc', hk, ?_, fun _ => hR, fun h => absurd h hne⟩
    unfold sw5; rw [if_pos hne]; exact ez

theorem sw1_frame {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hk : ∃ sc n, σ.kheap scp = some (.schedContext sc n))
    (hsx : ∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) :
    ρ.curThread = σ.curThread ∧ ρ.schedulerAction = σ.schedulerAction ∧ ρ.curSc = σ.curSc ∧
      (ρ.reprogramTimer = true ↔ σ.reprogramTimer = true ∨ scp ≠ σ.curSc) ∧ ∃ sc n, ρ.kheap ρ.curSc = some (.schedContext sc n) := by
  obtain ⟨sc, n, sc', hk, e, -, -⟩ := sw1_form h hk
  obtain ⟨c1, c2, c3, c4⟩ := sw5_frame σ scp
  subst e
  refine ⟨c1, c2, c3, sw5_flag σ scp, ?_⟩
  obtain ⟨sc0, n0, hq⟩ := hsx
  by_cases hq' : σ.curSc = scp
  · exact ⟨sc', n, by simp [updK, c3, c4, hq']⟩
  · exact ⟨sc0, n0, by simp [updK, c3, c4, Ne.symm hq', hq, hq']⟩

end
end Fl4Proofs.P4
