/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the write set of the live Reply joint** and its
composition lemmas.

`ReplyW N E R Bf Z m σ s` = `SchedStepNWA N E R Z m σ s ∨ BufW Bf`: the shape consumed by
`JStage3A.of_schedWrX` (`Stage3BufWrA`). The pieces of `do_reply_transfer` write

* the removal / refill test: `ReplyFootW` (`replyFootW_wA`);
* the transfer and the receiver's `Running` write: `EWrite ∨ stA t ∨ action word` (`replyNormalW_wA`);
* the SC tail: `SWrA` (switch) or the release-queue footprint plus the reprogram word (`replyPostponeW_wA`).

`ReplyW.trans` / `ReplyFootW.trans` move a later segment's footprint back to the entry state (the SC sizes are kept,
`SSzA`, and the kernel-state block is kept).

No named premise.
-/
import Fl4ProofsA64.P3.Stage3SignalFootA
import Fl4ProofsA64.P3.Stage3TimeoutFootA
import Fl4ProofsA64.P3.ReplyPopFootA
import Fl4ProofsA64.P3.IpcScPushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
  {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {Z : XSetsA} {m : Fl4SpecA64.McState}

/-- **The write set of the live Reply joint** (module docstring). -/
def ReplyW (N E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (Z : XSetsA) (m : Fl4SpecA64.McState)
    (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  SchedStepNWA (st := st) N E R Z m σ s b ∨ BufW Bf b

theorem ReplyW.back {σ σ1 : Fl4SpecA64.State Unit} {s s1 : S} (hz : SSzA σ σ1) (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : ReplyW (st := st) N E R Bf Z m σ1 s1 b) : ReplyW (st := st) N E R Bf Z m σ s b :=
  h.elim (fun h => Or.inl (schedStepN_backA hz hk h)) Or.inr

theorem ReplyW.trans {σ σ1 : Fl4SpecA64.State Unit} {s s1 s2 : S}
    (h1 : WritesIn st s s1 (ReplyW (st := st) N E R Bf Z m σ s)) (hz : SSzA σ σ1)
    (h2 : WritesIn st s1 s2 (ReplyW (st := st) N E R Bf Z m σ1 s1)) :
    WritesIn st s s2 (ReplyW (st := st) N E R Bf Z m σ s) :=
  (h1.trans h2).mono fun _ hb => hb.elim id (ReplyW.back hz h1.1)

/-- A `ReplyFootW` word of a later state (SC sizes and `ksb` kept) is one of the earlier state. -/
theorem ReplyFootW.back {Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {σ σ1 : Fl4SpecA64.State Unit}
    {s s1 : S} (hz : SSzA σ σ1) (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : ReplyFootW (st := st) Z' m σ1 s1 E R Bf b) : ReplyFootW (st := st) Z m σ s E R Bf b := by
  rcases h with h | h | h
  · rw [hT] at h; exact Or.inl h
  · exact Or.inr (Or.inl (mwr_back hC hT hz hk h))
  · exact Or.inr (Or.inr h)

theorem ReplyFootW.trans {Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {σ σ1 : Fl4SpecA64.State Unit}
    {s s1 s2 : S} (h1 : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) (hz : SSzA σ σ1)
    (h2 : WritesIn st s1 s2 (ReplyFootW (st := st) Z' m σ1 s1 E R Bf)) :
    WritesIn st s s2 (ReplyFootW (st := st) Z m σ s E R Bf) :=
  (h1.trans h2).mono fun _ hb => hb.elim id (ReplyFootW.back hC hT hz h1.1)

/-- A reply-removal word is a joint word. -/
theorem replyFootW_wA {σ : Fl4SpecA64.State Unit} {s : S} (PE : EPlaced Z.T E R Bf) {b : U64}
    (h : ReplyFootW (st := st) Z m σ s E R Bf b) : ReplyW (st := st) N E R Bf Z m σ s b := by
  rcases h with h | h | ⟨q, hq, h | h⟩
  · exact ewrite_stepNA_buf PE.tcb h
  · exact Or.inl (Or.inl (Or.inl h))
  · obtain ⟨-, v⟩ := replyNextPlaceA (Z := Z) PE hq
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q, hq, by omega, by omega⟩)))
  · obtain ⟨-, v⟩ := replyPrevPlaceA (Z := Z) PE hq
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q, hq, by omega, by omega⟩)))

/-- The TCB state word is a `TcbStepWA` word. -/
theorem stA_tcbStepWA {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) : TcbStepWA T (stA t) := by
  have hfit := (hP t ht).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  have e : (stA t).val = t.val + 3328 := by
    rw [stA_eq, hv 3328#u64 (by simp)]
    simp
  exact tcbStepWA_of_off hP ht 3328 (by omega) (by omega) (by omega) (by omega) e

/-- The words of the transfer to the receiver and its `Running` write are joint words. -/
theorem replyNormalW_wA {κ : U64 → U64} {σ : Fl4SpecA64.State Unit} {s : S} (PE : EPlaced Z.T E R Bf)
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {b : U64}
    (h : EWrite Z.T E R Bf b ∨ b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :
    ReplyW (st := st) N E R Bf Z m σ s b := by
  rcases h with h | rfl | rfl
  · exact ewrite_stepNA_buf PE.tcb h
  · exact Or.inl (Or.inl (Or.inr (stA_tcbStepWA PE.tcb ht)))
  · exact Or.inl (SchedSRN.act_stepNA H)

/-- A write set over a structure-updated `Z` (same `C`, `T`) is one over `Z`. -/
theorem ReplyW.zc {Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {σ : Fl4SpecA64.State Unit} {s : S} {b : U64}
    (h : ReplyW (st := st) N E R Bf Z' m σ s b) : ReplyW (st := st) N E R Bf Z m σ s b := by
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (mwr_back hC hT (SSzA.refl σ) rfl h)))
  · rw [hT] at h; exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem ReplyW.transZ {Z' : XSetsA} (hC : Z'.C = Z.C) (hT : Z'.T = Z.T) {σ σ1 : Fl4SpecA64.State Unit}
    {s s1 s2 : S} (h1 : WritesIn st s s1 (ReplyW (st := st) N E R Bf Z m σ s)) (hz : SSzA σ σ1)
    (h2 : WritesIn st s1 s2 (ReplyW (st := st) N E R Bf Z' m σ1 s1)) :
    WritesIn st s s2 (ReplyW (st := st) N E R Bf Z m σ s) :=
  ReplyW.trans h1 hz (h2.mono fun _ h => ReplyW.zc hC hT h)

/-- `SWrA` words are joint words. -/
theorem replySWrA_wA {σ : Fl4SpecA64.State Unit} {s : S} {b : U64} (h : SWrA (st := st) Z s b) :
    ReplyW (st := st) N E R Bf Z m σ s b :=
  Or.inl (Or.inl (Or.inl (Or.inr h)))

/-- The release-queue footprint of a postponed receiver (and the reprogram word) is in `SWrA`. -/
theorem replyPostponeW_wA {κ : U64 → U64} {σ : Fl4SpecA64.State Unit} {s : S} (H : SchedSRN st Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) {b : U64}
    (h : L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :
    ReplyW (st := st) N E R Bf Z m σ s b := by
  refine replySWrA_wA ?_
  rcases h with h | rfl
  · exact H.qfoot_swr (fun v hv => (List.mem_cons.1 hv).elim (· ▸ ht) (fun e => (H.relAct v e).1))
      H.sch.cpuCs ht h
  · exact H.repr_swr

end

end

end Fl4ProofsA64.P3.Endp
