/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **clearing the fault of an `Inactive` caller**, the program side of the
fault Reply's `clear_fault` (one word, `faultA t`) against the spec's `threadSet (tcbFault := none)`.

* `SchedSRA.clearFaultA`: `SchedSRB … t` (and `StEqA`) at the state with the fault cleared (`faultClrA`).
* `EpStateRel.clearFaultA`: the endpoint relation moves to the cleared TCB.
* `fault_stateRunA`: the state write of the fault Reply (`Restart` or `Inactive`) from the cleared TCB.
* `faultTBneA`: the fault type word against the spec fault (the SC tail's `Timeout` test).

The TCB is `Inactive`, so `FaultRel'` only asks for the null type word. No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyFaultKeepSpecA
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
import Fl4ProofsA64.P3.TcbInactiveExA
import Fl4ProofsA64.P3.ReplyRunExA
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
theorem _root_.Fl4ProofsA64.P3.Endp.EpStateRel.clearFaultA {T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : State Unit}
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

/-- The ready queues, release queue and machine state across `setThreadState`. -/
theorem setThreadState_keepQA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState}
    (hk : σ.kheap t = some (.tcb x)) (he : setThreadState (Z := Unit) t ts σ = ({((), σ')}, False)) :
    σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧
      σ'.kheap = (updKSc σ t (.tcb { x with tcbState := ts })).kheap ∧ σ'.machineState = σ.machineState := by
  have e4 : σ' = stsActA (updKSc σ t (.tcb { x with tcbState := ts })) t :=
    det_outA he (setThreadState_stsActExA hk ts)
  rw [e4]
  unfold stsActA
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The state write of the fault Reply**: `Restart` or `Inactive` for the cleared, `Inactive` TCB (module docstring). -/
theorem fault_stateRunA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t : U64} (HB : SchedSRB st Z m κ s σ (specPtr t)) (hst : StEqA Z.T (L.mem s) σ) (ht : t ∈ Z.T)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (hx : x.tcbState = .inactive)
    (hnq : (∀ d p, specPtr t ∉ σ.readyQueues d p) ∧ specPtr t ∉ σ.releaseQueue) (restart : Bool) :
    sched.set_thread_state st s t (if restart then sched.TS_RESTART else sched.TS_INACTIVE) ⦃ s' => ∃ σ',
      setThreadState (Z := Unit) (specPtr t) (if restart then .restart else .inactive) σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ s' σ' (specPtr t) ∧ StEqA Z.T (L.mem s') σ' ∧
      σ'.kheap = Function.update σ.kheap (specPtr t)
        (some (.tcb { x with tcbState := if restart then .restart else .inactive })) ∧
      σ'.machineState = σ.machineState ∧ σ'.readyQueues = σ.readyQueues ∧ σ'.releaseQueue = σ.releaseQueue ∧
      WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  have hcls : ¬ inClassRSc x.tcbState x.tcbFault := by rw [hx]; simp [inClassRSc, runnable]
  cases restart
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (set_thread_state_inactiveExA HB hst ht hk hnq) ?_
    rintro s' ⟨σ', he, hk', HA', hst', ws⟩
    obtain ⟨q1, q2, -, q3⟩ := setThreadState_keepQA hk he
    exact ⟨σ', he, HA'.toB _, hst', hk'.trans (updKSc_kheap ..), q3, q1, q2, ws⟩
  · simp only [↓reduceIte]
    refine WP.spec_mono (set_thread_state_exAnyA (HB.toA_ncA hk hcls) hst ht hk (ts := .restart) rfl
      (v := sched.TS_RESTART) (by unfold sched.TS_RESTART; rfl)) ?_
    rintro s' ⟨σ', he, hk', HB', hst', ws⟩
    obtain ⟨q1, q2, -, q3⟩ := setThreadState_keepQA hk he
    exact ⟨σ', he, HB', hst', hk'.trans (updKSc_kheap ..), q3, q1, q2, ws⟩

end

/-- **The fault type word against the spec fault**: the SC tail's `Timeout` test (module docstring). -/
theorem faultTBneA {R : Set U64} {m : U64 → U64} {t : U64} {y : Tcb} (hrel : TcbRelE R m t y) {f : Fault}
    (hf : y.tcbFault = some f) :
    (m (tFaultA t) != fl4_abi.consts.fault.Timeout) = !isTimeoutFault f := by
  have key := hrel.faultT
  rw [hf] at key
  have T : fl4_abi.consts.fault.Timeout = 5#u64 := by unfold fl4_abi.consts.fault.Timeout; rfl
  rw [T]
  by_cases h : m (tFaultA t) = 5#u64
  · obtain ⟨b, hb⟩ := key.1 h
    have e := Option.some.inj hb
    subst e
    simp [h, isTimeoutFault]
  · cases f with
    | timeout b => exact absurd (key.2 ⟨b, rfl⟩) h
    | _ => simp [isTimeoutFault, h] <;> exact h

end

end Fl4ProofsA64.P3.Sched
