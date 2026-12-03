/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **from the endpoint footprint `FpA` to the Stage-3 write set
`SchedStepNWA`** (the `PartFrA.wr` shape of the timeout-send / IRQ-arm / `fire` frames).

* **`ewrite_stepNA`**: with no IPC buffer (`Bf = ∅`), an endpoint-code word (`EWrite`) is an endpoint / reply word
  (`IpcObjWA`) or a TCB word of `TcbStepWA` (offsets 256..551, 3328..3376, 3496, 3504: all in `[224, 4096)`, none of
  the two VCPU links 3664 / 3672).
* **`FpA.stepN`**: a footprint `FpA … (MWrA)` with `Bf = ∅` is `WritesIn … (SchedStepNWA)`.

No named premise.
-/
import Fl4ProofsA64.P3.IpcScFootA
import Fl4ProofsA64.P3.Stage3SchedWrNA
import Fl4ProofsA64.P3.IpcScReplyTimeoutA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A TCB word at an offset in `[224, 4096)` other than the two VCPU links is a `TcbStepWA` word. -/
theorem tcbStepWA_of_off {T : Set U64} (hP : TcbPlaced T) {t b : U64} (ht : t ∈ T) (K : Nat)
    (h1 : 224 ≤ K) (h2 : K < 4096) (h3 : K ≠ 3664) (h4 : K ≠ 3672) (e : b.val = t.val + K) :
    TcbStepWA T b := by
  have hfit := (hP t ht).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  refine ⟨t, ht, by omega, by omega, fun c => ?_, fun c => ?_⟩
  · have := congrArg UScalar.val c
    rw [hv _ (by simp)] at this
    simp at this
    omega
  · unfold runVcpuA at c
    have := congrArg UScalar.val c
    rw [hv _ (by simp)] at this
    simp at this
    omega

/-- A TCB word of the endpoint code (no buffer) is a `TcbStepWA` word. -/
theorem tcbStepWA_of_ew {T : Set U64} (hP : TcbPlaced T) {t b : U64} (ht : t ∈ T)
    (h : TWF t b ∨ TL t b) : TcbStepWA T b := by
  have hfit := (hP t ht).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  have key : ∀ K : Nat, 224 ≤ K → K < 4096 → K ≠ 3664 → K ≠ 3672 → b.val = t.val + K →
      TcbStepWA T b := by
    intro K h1 h2 h3 h4 e
    refine ⟨t, ht, by omega, by omega, fun c => ?_, fun c => ?_⟩
    · have := congrArg UScalar.val c
      rw [hv _ (by simp)] at this
      simp at this
      omega
    · unfold runVcpuA at c
      have := congrArg UScalar.val c
      rw [hv _ (by simp)] at this
      simp at this
      omega
  rcases h with ⟨h1, h2⟩ | h
  · unfold TWOffN at h2
    rcases h2 with h2 | h2 | h2 | h2 | h2 | ⟨h2, h3⟩ | h2 <;>
      exact key (b.val - t.val) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases h with h | h <;>
      exact key _ (by omega) (by omega) (by omega) (by omega) h

/-- **An endpoint-code word, with no IPC buffer, is a Stage-3 scheduler-step word.** -/
theorem ewrite_stepNA {N E R : Set U64} {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S}
    (hP : TcbPlaced Z.T) {b : U64} (h : EWrite Z.T E R ∅ b) : SchedStepNWA (st := st) N E R Z m σ s b := by
  rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h⟩ | ⟨bp, hbp, -⟩
  · exact Or.inr (Or.inr (Or.inl ⟨e, he, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩))
  · exact Or.inl (Or.inr (tcbStepWA_of_ew hP ht h))
  · exact (Set.notMem_empty _ hbp).elim

/-- **The IPC footprint with no buffer is a Stage-3 write set.** -/
theorem FpA.stepN {N E R : Set U64} {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s s' : S}
    (hP : TcbPlaced Z.T)
    (h : FpA st Z.T E R ∅ (fun σ s => MWrA (st := st) Z m σ s) σ s s') :
    WritesIn st s s' (SchedStepNWA (st := st) N E R Z m σ s) :=
  h.mono fun _ hb => hb.elim (ewrite_stepNA hP) fun hw => Or.inl (Or.inl hw)

/-- **The four stores of the timeout fault** (`faults.set_fault … (.Timeout b)`) are `TcbStepWA` words of the TCB. -/
theorem timeoutFaultWordsA_wr {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) (s : S) (badge : U64) :
    WritesIn st s (timeoutFaultWordsA st s t badge) (TcbStepWA T) := by
  have hta := hP t ht
  have hfit := hta.fits
  have hal : Aligned t := by have := hta.align; unfold Aligned; omega
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  have hw : ∀ (K : U64) (s0 : S) (v : U64), K.val % 8 = 0 → K.val < 4096 → 224 ≤ K.val → K.val ≠ 3664 → K.val ≠ 3672 →
      WritesIn st s0 (L.wr s0 (wa t K) v) (TcbStepWA T) := fun K s0 v h8 h4 h1 h2 h3 =>
    (writesIn_wr (wa_al hal h8)).mono fun b hb => by
      subst hb
      exact tcbStepWA_of_off hP ht K.val h1 h4 h2 h3 (hv K h4)
  unfold timeoutFaultWordsA faultA tFw0A tFw1A tFw2A
  refine (((hw 3376#u64 s _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans
    (hw 3384#u64 _ _ (by simp) (by simp) (by simp) (by simp) (by simp))).trans
    ((hw 3392#u64 _ _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans
    (hw 3400#u64 _ _ (by simp) (by simp) (by simp) (by simp) (by simp)))).mono fun b hb => ?_
  rcases hb with (hb | hb) | (hb | hb) <;> exact hb

end

end

end Fl4ProofsA64.P3.Endp
