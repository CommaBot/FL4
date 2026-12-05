/-
P3 (AArch64): the head-pop prefix changes the SC head and the two NEXT words.
The removed reply's PREV word is cleared after donation.
-/
import Fl4ProofsA64.P3.IpcScPopHeapA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

section Store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- Link equality ignores the pending PREV clear of the popped reply. -/
def PopLinkMemA (mem : U64 → U64) (r : U64) : U64 → U64 :=
  Function.update mem (rPrevA r) 0#u64

theorem popLinkMem_next (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {r d : U64} (hr : r ∈ R) (hd : d ∈ R) :
    PopLinkMemA (L.mem s) r (rNextA d) = L.mem s (rNextA d) := by
  apply Function.update_of_ne
  have hdv := (replyNextPlaceA (Z := Z) PE hd).2
  have hrv := (replyPrevPlaceA (Z := Z) PE hr).2
  intro e
  have hv := congrArg UScalar.val e
  by_cases eq : d = r
  · subst d; omega
  · have := replyWordsApartA H P hd hr eq
    omega

theorem popLinkMem_prev (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {r d : U64} (hr : r ∈ R) (hd : d ∈ R) (hne : d ≠ r) :
    PopLinkMemA (L.mem s) r (rPrevA d) = L.mem s (rPrevA d) := by
  apply Function.update_of_ne
  have hdv := (replyPrevPlaceA (Z := Z) PE hd).2
  have hrv := (replyPrevPlaceA (Z := Z) PE hr).2
  have := replyWordsApartA H P hd hr hne
  intro e
  have hv := congrArg UScalar.val e
  omega

private theorem promotePopHeadA {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (sc : U64) (rest : List U64) (hm : ∀ d ∈ rest, d ∈ R) :
    (if rest.headD 0#u64 != 0#u64 then obj.Reply.set_next_raw st (rest.headD 0#u64) s (sc ||| 1#u64) else ok s) ⦃ s' =>
      SchedSRA st Z m κ s' σ ∧ EpStateRel Z.T E R Bf (L.mem s') σ ∧
      (∀ d ∈ R, L.mem s' (rPrevA d) = L.mem s (rPrevA d)) ∧
      (∀ d ∈ R, rest.head? ≠ some d → L.mem s' (rNextA d) = L.mem s (rNextA d)) ∧
      (∀ d, rest.head? = some d → L.mem s' (rNextA d) = sc ||| 1#u64) ∧
      (∀ t ∈ Z.T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) =
        L.mem s (core.num.U64.wrapping_add t 3664#u64)) ⦄ := by
  cases rest with
  | nil =>
    exact (WP.spec_ok _).2 ⟨H, HE, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => (by cases h), fun _ _ => rfl⟩
  | cons q rest =>
    have hq := hm q (by simp)
    have hn : q ≠ 0#u64 := fun e => (PE.rep q hq).2.1 (by rw [e]; rfl)
    simp only [List.headD_cons, show (q != 0#u64) = true from by simpa using hn, ↓reduceIte,
      setNextRawEq, WP.spec_ok]
    have na := replyNextPlaceA (Z := Z) PE hq
    obtain ⟨H', FE⟩ := writeLinkFrames (v := sc ||| 1#u64) H P PE hq na.1 (by omega) (by omega)
    refine ⟨H', HE.frame PE FE (KView.refl _), ?_, ?_, ?_, ?_⟩
    · intro d hd
      have pa := replyPrevPlaceA (Z := Z) PE hd
      apply L.mem_wr_ne na.1 pa.1
      by_cases eq : q = d
      · subst d; omega
      · have := replyWordsApartA H.toSchedSRN P hq hd eq
        omega
    · intro d hd hnd
      have he : q ≠ d := fun eq => hnd (by rw [eq]; rfl)
      have da := replyNextPlaceA (Z := Z) PE hd
      have := replyWordsApartA H.toSchedSRN P hq hd he
      exact L.mem_wr_ne na.1 da.1 (by omega)
    · intro d h
      have e : q = d := Option.some.inj h
      subst d
      exact L.mem_wr_same na.1
    · intro t ht
      exact replyWriteKeepsVcpu PE hq (by omega) (by omega) na.1 ht

/-- Proof of the prefix up to the caller-SC test. The stack uses a virtual zero
for the popped reply's PREV word until the extracted program clears it. -/
theorem replyPopPrepareRefA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) :
    replyPopPrepareA (st := st) s r ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      let σ' := popStA σ (scNameA m sc) x n (specPtr r)
      replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (PopLinkMemA (L.mem s') r) R Z.C σ' (scNameA m) (Function.update stack sc rest) ∧
      ReplyIsolatedA (PopLinkMemA (L.mem s') r) Z.C (Function.update stack sc rest) r ∧
      (∀ t ∈ Z.T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) =
        L.mem s (core.num.U64.wrapping_add t 3664#u64)) ⦄ := by
  obtain ⟨ra, nx, pv⟩ := replyHeadWordsA H PE HS hc hl
  obtain ⟨⟨x, n, hk, hL⟩, hm, hn, _⟩ := HS.stackRel sc hc
  have hr : r ∈ R := hm r (by simp [hl])
  have hrRest : r ∉ rest := by rw [hl] at hn; exact (List.nodup_cons.1 hn).1
  obtain ⟨y, hky, hy, hh, hp, ht⟩ := HS.popFacts PE HE hc (by rw [hl]; rfl)
  have hPopp : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) →
      x.scReplies.tail.head? = optRefS (rest.headD 0#u64) := by
    rw [← pv]
    exact hp
  unfold replyPopPrepareA
  refine WP.spec_bind (obj.Reply.next.spec s r) ?_
  rintro a rfl
  rw [nx]
  refine WP.spec_bind (obj.Reply.prev.spec s r) ?_
  rintro a rfl
  rw [pv, nextRawEq, bind_ok, ra]
  refine WP.spec_bind (reply_pop_scA H hc hky hy hh hPopp ht) ?_
  rintro s1 ⟨z, k, hzk, hU, H1, w1, _⟩
  rw [hk] at hzk
  cases hzk
  let σ1 := popStA σ (scNameA m sc) x n (specPtr r)
  have E1 : EpStateRel Z.T E R Bf (L.mem s1) σ1 :=
    HE.frame PE (fun b hb hf => w1.mem_eq hb (endpFootOffWrite H.toSchedSRN P hf)) (popStA_epView hk _)
  have available : ∀ d ∈ rest, d ∈ R := fun d hd => hm d (by rw [hl]; exact List.mem_cons_of_mem _ hd)
  refine WP.spec_bind (promotePopHeadA H1 P PE E1 sc rest available) ?_
  rintro s2 ⟨H2, E2, pm, nm, pr, vc⟩
  rw [setNextZeroEq, WP.spec_ok]
  have na := replyNextPlaceA (Z := Z) PE hr
  obtain ⟨H3, FE⟩ := writeLinkFrames (v := 0#u64) H2 P PE hr na.1 (by omega) (by omega)
  let s3 := L.wr s2 (rNextA r) 0#u64
  obtain ⟨sc1, off, r1, tail1⟩ := popHeapWords hk (by rw [hL, hl]; rfl) (by rw [← hl]; exact hn) hky
  have rep : ∀ d ∈ R, ∃ yd, σ.kheap (specPtr d) = some (.reply yd) := fun d hd =>
    let ⟨y, hy, _⟩ := HE.reply d hd
    ⟨y, hy⟩
  have kp : ∀ d ∈ R, L.mem s1 (rPrevA d) = L.mem s (rPrevA d) := by
    intro d hd
    have h := replyPrevPlaceA (Z := Z) PE hd
    exact w1.mem_eq h.1 (replyWordOffSchedA H.toSchedSRN P hd (by omega) (by omega)).2
  have kn : ∀ d ∈ R, L.mem s1 (rNextA d) = L.mem s (rNextA d) := by
    intro d hd
    have h := replyNextPlaceA (Z := Z) PE hd
    exact w1.mem_eq h.1 (replyWordOffSchedA H.toSchedSRN P hd (by omega) (by omega)).2
  have popStack : ReplyStackRelA (PopLinkMemA (L.mem s3) r) R Z.C σ1 (scNameA m)
      (Function.update stack sc rest) ∧ ReplyIsolatedA (PopLinkMemA (L.mem s3) r) Z.C
        (Function.update stack sc rest) r := by
    refine HS.pop hc hl ?_ ?_ ?_ (Function.update_self _ _ _) ?_ hk sc1 ?_ hky r1 tail1 rep ?_
    · intro d hd hne
      have pa := replyPrevPlaceA (Z := Z) PE hd
      have := replyWordsApartA H.toSchedSRN P hr hd hne.symm
      rw [popLinkMem_prev H3.toSchedSRN P PE hr hd hne, L.mem_wr_ne na.1 pa.1 (by omega), pm d hd, kp d hd]
    · intro d hd hne hhd
      have da := replyNextPlaceA (Z := Z) PE hd
      have := replyWordsApartA H.toSchedSRN P hr hd hne.symm
      rw [popLinkMem_next H3.toSchedSRN P PE hr hd, L.mem_wr_ne na.1 da.1 (by omega), nm d hd hhd, kn d hd]
    · intro d hd
      have hdR := available d (List.mem_of_mem_head? hd)
      have hne : r ≠ d := fun e => hrRest (e ▸ List.mem_of_mem_head? hd)
      have da := replyNextPlaceA (Z := Z) PE hdR
      have := replyWordsApartA H.toSchedSRN P hr hdR hne
      rw [popLinkMem_next H3.toSchedSRN P PE hr hdR, L.mem_wr_ne na.1 da.1 (by omega), pr d hd]
    · rw [popLinkMem_next H3.toSchedSRN P PE hr hr]
      exact L.mem_wr_same na.1
    · intro c cC cne
      obtain ⟨z, k, hz, _⟩ := H.scr.sc c cC
      have non (d : U64) (hd : d ∈ R) : scNameA m c ≠ specPtr d := by
        obtain ⟨yd, hyd⟩ := rep d hd
        intro e
        rw [e, hyd] at hz
        cases hz
      exact off _ (fun e => cne (H.scp.inj c cC sc hc e)) (non r hr)
        (fun d hd => non d (available d (List.mem_of_mem_head? hd)))
    · intro d hd hne hh
      obtain ⟨yd, hyd⟩ := rep d hd
      have ne : specPtr d ≠ scNameA m sc := by intro e; rw [e, hk] at hyd; cases hyd
      exact off _ ne (fun e => hne (specPtr_inj e))
        (fun q hq e => hh (specPtr_inj e ▸ hq))
  refine ⟨x, n, hk, hU, H3, E2.frame PE FE (KView.refl _), popStack.1, popStack.2, ?_⟩
  intro t ht
  have ha := field_aligned (K := 3664#u64) (PE.tcb t ht) (by decide) (by decide)
  rw [replyWriteKeepsVcpu PE hr (by omega) (by omega) na.1 ht, vc t ht,
    w1.mem_eq ha (vcpuWordOffMcsA H.toSchedSRN ht)]

end Store
end
end Fl4ProofsA64.P3.Endp
