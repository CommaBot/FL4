/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **clearing the fault of an `Inactive` caller**, the program side of the
fault Reply's `clear_fault` (one word, `faultA t`) against the spec's `threadSet (tcbFault := none)`.

* `SchedSRA.clearFaultA`: `SchedSRB … t` (and `StEqA`) at the state with the fault cleared (`faultClrA`).
* `EpStateRel.clearFaultA`: the endpoint relation moves to the cleared TCB.

The TCB is `Inactive`, so `FaultRel'` only asks for the null type word. No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyFaultKeepSpecA
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
import Fl4ProofsA64.P3.TcbInactiveExA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SchedSRB … t` across the clear of `t`'s fault** (module docstring). -/
theorem SchedSRA.clearFaultA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    SchedSRB st Z m κ (L.wr s (faultA t) 0#u64) (faultClrA σ (specPtr t) x) (specPtr t) := by
  have HB := H.toB (specPtr t)
  obtain ⟨hS, hrun, hrd⟩ := faultStepExA hk none HB.run HB.rdEx
  exact HB.stableExBA (writesIn_wr (a_fault (H.core.tcbs t ht)).1)
    (fun _ hb => faultOffReadA H.toSchedSRN ht (Or.inl hb)) hS hrun hrd

/-- **`EpStateRel` across the clear of `t`'s fault** (module docstring). -/
theorem EpStateRel.clearFaultA {T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    EpStateRel T E R Bf (L.mem (L.wr s (faultA t) 0#u64)) (faultClrA σ (specPtr t) x) := by
  have hta := hP.tcb t ht
  have w : WritesIn st s (L.wr s (faultA t) 0#u64) (· = faultA t) := writesIn_wr (a_fault hta).1
  have keep : ∀ {K : U64}, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3376 →
      L.mem (L.wr s (faultA t) 0#u64) (wa t K) = L.mem s (wa t K) := fun {K} h1 h2 h3 =>
    w.mem_eq (field_aligned hta h1 h2) (fun h => field_ne hta hta h1 (K2 := 3376#u64) (by simp)
      (fun _ e => h3 (by simpa using e)) h)
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val hta hK
  have v0 : L.mem (L.wr s (faultA t) 0#u64) (tFaultA t) = 0#u64 := L.mem_wr_same (a_fault hta).1
  have hxt := hR.at_tcb ht hk
  have hx : TcbRelE R (L.mem (L.wr s (faultA t) 0#u64)) t { x with tcbFault := none } := by
    refine ⟨?_, fun e h => ?_, fun e d h => ?_, fun e r d h => ?_, fun r h => ?_, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stA_eq, keep (K := 3328#u64) (by simp) (by simp) (by simp), ← stA_eq]; exact hxt.st
    · rw [tBlockA, keep (K := 3336#u64) (by simp) (by simp) (by simp)]; exact hxt.blk e h
    · rw [tBadgeA, tFlagsA, keep (K := 3344#u64) (by simp) (by simp) (by simp),
        keep (K := 3352#u64) (by simp) (by simp) (by simp)]
      exact hxt.send e d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.recv e r d h
    · rw [tReplyA, keep (K := 3360#u64) (by simp) (by simp) (by simp)]; exact hxt.reply r h
    · rw [w.mem_eq (a_reg hta r).1 fun hb => ?_]
      · exact hxt.regs r
      · have h1 := regA_val hta (regIdxA_lt r)
        have h2 := regIdxA_lt r
        have h3 : (faultA t).val = t.val + 3376 := hv 3376#u64 (by simp)
        rw [hb, h3] at h1
        omega
    · rw [prioA, keep (K := 3448#u64) (by simp) (by simp) (by simp)]; exact hxt.prio
    · rw [v0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [v0]; exact ⟨fun h => absurd h (by decide), fun ⟨b, h⟩ => by cases h⟩
    · rw [tBoundA, keep (K := 3368#u64) (by simp) (by simp) (by simp)]; exact hxt.bound
    · exact v0
  refine hR.upd_tcb hP ht _ (fun b hb hn => w.mem_eq hb fun h => hn.2 (h ▸ (a_fault hta).2)) (Or.inr ⟨?_, ?_⟩) hx
  · rw [stA_eq]; exact keep (K := 3328#u64) (by simp) (by simp) (by simp)
  · rw [tBlockA]; exact keep (K := 3336#u64) (by simp) (by simp) (by simp)

end

end

end Fl4ProofsA64.P3.Sched
