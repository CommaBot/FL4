/-
P4 (DESIGN.md §9), confidentiality **C3x-B, the extra-cap loop with copied caps** (l4v `transfer_caps_loop_reads_respects`).

`transferCapsLoop_rr`: `ReadsRespects` of the whole loop, by induction on the caps, with the unwrap branch (a badge word stored in the receive
buffer), the copy branch (`deriveCap` + `capInsert` into the one receive slot) and the stop branch. The caps, the receive slot and the
message info are parameters (the same in both runs); the slots are the subject's (the sender's cap slots and the receive slot, as in the
integrity loop `transferCapsLoop_own`). Invariant (`LoopP`): while a receive slot is left the state is `PasRefined` (needed by `deriveCap` only,
which runs before any `capInsert`: there is at most one receive slot), and the badge words still to write are in a user frame.

Combinators: `rr_liftE`, `rr_seq`.
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDerive

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open scoped Fl4SpecA64.P3xLaws
open Classical

noncomputable section

variable {L : Type}

theorem rr_liftE {ε α : Type} (aag : PASA L) (l : L) {P : State Unit → Prop} {m : NonDet (State Unit) α} (h : ReadsRespects aag l P m) :
    ReadsRespects aag l P (ExceptT.run (NonDetE.liftE m : NonDetE (State Unit) ε α)) :=
  EquivValid.liftM (h := Except.ok) h

theorem rr_seq {α β : Type} (aag : PASA L) (l : L) {P Q : State Unit → Prop} {m : NonDet (State Unit) α} {n : NonDet (State Unit) β}
    (hm : ReadsRespects aag l P m) (hv : NonDet.Valid P m fun _ s => Q s) (hn : ReadsRespects aag l Q n) :
    ReadsRespects aag l P (m >>= fun _ => n) :=
  EquivValid.mono (EquivValid.bind (Pg := fun _ s => Q s) (fun _ => hn) hm hv) (fun s hs => ⟨hs, hs⟩)

theorem PasRefined.of_setUm {aag : PASA L} {σ : State Unit} (hp : PasRefined aag σ) (um : Word → Word8) : PasRefined aag (setUm σ um) :=
  PasRefined.of_sameHeap hp rfl rfl rfl (fun s s' h => CdtEdgeOk.old hp h rfl rfl)

theorem setExtraBadge_mem {σ : State Unit} {rb : ObjRef} {v : Word} {n : Nat} {x : Unit × State Unit}
    (hal : (bufAddr rb (bufferCptrIndex + n)).toNat % 8 = 0) (hfr : inUserFrame (bufAddr rb (bufferCptrIndex + n)) σ)
    (h : x ∈ ((setExtraBadge rb v n : SMonad Unit Unit) σ).1) :
    x = ((), setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + n)) v)) := by
  unfold setExtraBadge at h
  rw [storeWordOffs_eq σ rb _ v hal hfr] at h
  exact Set.mem_singleton_iff.mp h

theorem setExtraBadge_rr (aag : PASA L) (l : L) (rb : ObjRef) (v : Word) (n : Nat)
    (hal : (bufAddr rb (bufferCptrIndex + n)).toNat % 8 = 0) :
    ReadsRespects aag l (fun s => inUserFrame (bufAddr rb (bufferCptrIndex + n)) s) (setExtraBadge rb v n : SMonad Unit Unit) := by
  intro s t hI hA hs ht x hx y hy
  rw [setExtraBadge_mem hal hs hx, setExtraBadge_mem hal ht hy]
  refine ⟨rfl, hI.setUm_agree _ _ (fun z hz => storeMem_agree (fun y hy => mem_eq_of_obs hI hy) _ _ z hz), ?_⟩
  exact hA.setUm_agree _ _ (fun hc z hz => storeMem_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y))
    (fun y hy => by
      rcases hy with hy | hy
      · exact mem_eq_of_obs hI hy
      · exact (hA hc).machine.1 y hy) _ _ z (Or.inr hz))

theorem capInsert_rrR (aag : PASA L) (l : L) (newCap : Cap) {src dest : CslotPtr} (hsrc : aag.canRead src.1) (hdest : aag.canRead dest.1) :
    ReadsRespects aag l (fun _ => True) (capInsert newCap src dest : SMonad Unit Unit) :=
  fun s t hI hA _ _ x hx y hy => ⟨rfl, capInsert_rr aag l hI hA hsrc hdest hx hy⟩

/-- The loop invariant. -/
def LoopP (aag : PASA L) (rb : ObjRef) (n : Nat) (caps : List (Cap × CslotPtr)) (slots : List CslotPtr) (s : State Unit) : Prop :=
  (slots ≠ [] → PasRefined aag s) ∧
    ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + n + i)) s

theorem transferCapsLoop_rr (aag : PASA L) (l : L) (ep : Option ObjRef) (rb : ObjRef)
    (hbal : ∀ k, bufferCptrIndex ≤ k → k < bufferCptrIndex + 3 → (bufAddr rb k).toNat % 8 = 0) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo), n + caps.length ≤ 3 →
      (slots = [] ∨ ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject) → (∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject) →
      ReadsRespects aag l (LoopP aag rb n caps slots) (transferCapsLoop (Z := Unit) ep rb n caps slots mi) := by
  intro caps
  induction caps with
  | nil =>
    intro n slots mi hn hs hc
    unfold transferCapsLoop
    exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | cons hd more ih =>
    intro n slots mi hn hs hc
    obtain ⟨cap, slot⟩ := hd
    have hn' : n + 1 + more.length ≤ 3 := by simp only [List.length_cons] at hn; omega
    have hcm : ∀ e ∈ more, aag.objAbs e.2.1 = aag.subject := fun e he => hc e (List.mem_cons_of_mem _ he)
    have hslot : aag.objAbs slot.1 = aag.subject := hc (cap, slot) (by simp)
    simp only [transferCapsLoop, constOnFailure, NonDetE.returnOk, pure_bind]
    refine EquivValid.mono (ReadsRespects.catch aag l (P := LoopP aag rb n ((cap, slot) :: more) slots) _ ?_) (fun s hs => ⟨hs, trivial⟩)
    by_cases hcond : isEpCap cap ∧ ep = some (objRefOf cap)
    · -- unwrap
      rw [if_pos hcond, liftE_seq]
      refine rr_liftE aag l (rr_seq aag l (Q := LoopP aag rb (n + 1) more slots) ?_ ?_ ?_)
      · refine EquivValid.mono (setExtraBadge_rr aag l rb (capEpBadge cap) n (hbal _ (by omega) (by simp only [bufferCptrIndex]; omega)))
          (fun s hs => by simpa using hs.2 0 (by simp))
      · intro s hs z hz
        have hal := hbal (bufferCptrIndex + n) (by omega) (by simp only [bufferCptrIndex]; omega)
        have hfr : inUserFrame (bufAddr rb (bufferCptrIndex + n)) s := by simpa using hs.2 0 (by simp)
        rw [setExtraBadge_mem hal hfr hz]
        refine ⟨fun hne => (hs.1 hne).of_setUm _, fun i hi => ?_⟩
        have := hs.2 (i + 1) (by simpa using hi)
        have e : bufferCptrIndex + n + (i + 1) = bufferCptrIndex + (n + 1) + i := by omega
        rw [e] at this
        exact this
      · exact ih (n + 1) slots _ hn' hs hcm
    · by_cases hsl : slots ≠ []
      · rw [if_neg hcond, if_pos hsl]
        obtain ⟨d, hd, hdo⟩ : ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject := hs.resolve_left hsl
        subst hd
        have hdr : aag.canRead d.1 := canRead_of_owned hdo
        have hsr : aag.canRead slot.1 := canRead_of_owned hslot
        refine EquivValid.mono (ReadsRespects.bindE aag l (P := LoopP aag rb n ((cap, slot) :: more) [d])
          (Q := LoopP aag rb n ((cap, slot) :: more) [d]) (Pg := fun _ s => LoopP aag rb n ((cap, slot) :: more) [d] s) ?_ ?_ ?_)
          (fun s hs => ⟨hs, hs⟩)
        · exact ReadsRespects.of_ndsim aag l (fun s t hI hA hs ht =>
            deriveCap_sim aag l (hs.1 (by simp)) (ht.1 (by simp)) hI hslot cap)
        · intro s hs z hz a hza
          have hp := hs.1 (by simp)
          have hk := NdSim.keep (deriveCap_sim aag l hp hp (ReadsEquiv.refl aag s) hslot cap)
          rw [hk z hz]; exact hs
        · intro cap'
          refine EquivValid.mono (ReadsRespects.bindE aag l (P := LoopP aag rb n ((cap, slot) :: more) [d])
            (Q := LoopP aag rb n ((cap, slot) :: more) [d]) (Pg := fun _ s => LoopP aag rb n ((cap, slot) :: more) [d] s) ?_ ?_ ?_)
            (fun s hs => ⟨hs, hs⟩)
          · unfold NonDetE.whenE
            by_cases h : cap' = .nullCap
            · rw [if_pos h]; exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
            · rw [if_neg h]; exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
          · intro s hs z hz a hza
            unfold NonDetE.whenE at hz
            by_cases h : cap' = .nullCap
            · rw [if_pos h] at hz; rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hz)).2]; exact hs
            · rw [if_neg h] at hz; rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hz)).2]; exact hs
          · intro u
            rw [liftE_seq]
            refine rr_liftE aag l (rr_seq aag l (Q := LoopP aag rb (n + 1) more [d].tail) ?_ ?_ ?_)
            · exact EquivValid.mono (capInsert_rrR aag l cap' hsr hdr) (fun _ _ => trivial)
            · intro s hs z hz
              refine ⟨fun h => absurd rfl h, fun i hi => ?_⟩
              have := hs.2 (i + 1) (by simpa using hi)
              have e : bufferCptrIndex + n + (i + 1) = bufferCptrIndex + (n + 1) + i := by omega
              rw [e] at this
              exact capInsert_inUserFrame hz this
            · exact ih (n + 1) [d].tail _ hn' (Or.inl rfl) hcm
      · rw [if_neg hcond, if_neg hsl]
        exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)

end

end Fl4ProofsA64.P4
