/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the write footprints of the notification scheduler
operations** (`SchedOpsA`'s twin, as `SchedFootEA` is `SchedOpsEA`'s; no ratified statement changed).

`SchedFootNA` gives each notification-side scheduler operation a `WritesIn … (Wr σ s)` with the same hypotheses as its
`SchedOpsA` field; `back` is the same backward transport along `SSzA` as `SchedFootEA.back`. `FpNA` is the notification
footprint shape `WritesIn (NWrite N T ∨ Wr σ s)`.

No named premise.
-/
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.ScSWrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

section Hyps
variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st]
  (N T : Set U64) (SR : S → Fl4SpecA64.State Unit → Prop) (donLocal : S → U64 → Prop)
  (Wr : Fl4SpecA64.State Unit → S → U64 → Prop)

/-- **The write footprints of the notification scheduler operations** (module docstring). -/
structure SchedFootNA : Prop where
  back : ∀ {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} {b : U64}, SSzA σ σ1 → L.ksb s1 = L.ksb s → Wr σ1 s1 b → Wr σ s b
  scheduleTcb : ∀ s σ (t : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  wakeTail : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    rustWakeTail st ar s a t n ⦃ r => WritesIn st s r.1 (Wr σ s) ⦄
  recvTail : ∀ s (a : A) σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    NotQueued σ (specPtr t) → (∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    rustRecvTail st ar s a t n ⦃ r => WritesIn st s r.1 (Wr σ s) ⦄
  completeTail : ∀ s (a : A) σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    NotQueued σ (specPtr t) → (∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    rustCompleteTail st ar s a t n ⦃ r => WritesIn st s r.1 (Wr σ s) ⦄
  returnSc : ∀ s σ0 σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    ActReady σ0 → BlockStep σ0 σ (specPtr t) (specPtr n) → (specPtr t) ≠ σ.idleThread →
    notification.maybe_return_sched_context st s n t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  restartTail : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .restart →
    (∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → specPtr t ∉ z.ntfnObj.ntfnQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    rustRestartTailN st s t ⦃ s' => WritesIn st s s' (Wr σ s) ⦄
  reschedule : ∀ s σ, NtfnStateRel N T (L.mem s) σ → SR s σ →
    sched.reschedule_required st s ⦃ s' => WritesIn st s s' (Wr σ s) ⦄

end Hyps

section Fp
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {N T : Set U64}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st N T Wr) in
/-- The footprint shape of the notification posts. -/
def FpNA (σ : Fl4SpecA64.State Unit) (s s' : S) : Prop :=
  WritesIn st s s' (fun b => NWrite N T b ∨ Wr σ s b)

theorem FpNA.refl (σ : Fl4SpecA64.State Unit) (s : S) : FpNA st N T Wr σ s s := WritesIn.refl _ _

theorem FpNA.of_nw {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (NWrite N T)) :
    FpNA st N T Wr σ s s' := h.mono fun _ hb => Or.inl hb

theorem FpNA.of_wr {σ : Fl4SpecA64.State Unit} {s s' : S} (h : WritesIn st s s' (Wr σ s)) :
    FpNA st N T Wr σ s s' := h.mono fun _ hb => Or.inr hb

/-- A footprint of a later segment joins the earlier one (`back` of `SchedFootNA`). -/
theorem FpNA.trans {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    (hb : ∀ {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} {b : U64}, SSzA σ σ1 → L.ksb s1 = L.ksb s →
      Wr σ1 s1 b → Wr σ s b)
    (h1 : FpNA st N T Wr σ s s1) (hz : SSzA σ σ1) (h2 : FpNA st N T Wr σ1 s1 s2) : FpNA st N T Wr σ s s2 :=
  (WritesIn.trans (st := st) h1 h2).mono fun _ h => by
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (hb hz h1.1 h)

end Fp

end

end Fl4ProofsA64.P3.Notif
