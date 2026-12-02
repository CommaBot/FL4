/-
P3 (AArch64): the optional SC donation at the tail of the reply pop.

[S] For an SC returned to the caller, migration is a no-op. A bound
donor is local and has no VCPU to stall.
-/
import Fl4ProofsA64.P3.IpcScPopPrepA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

private theorem unboundDonationListsA {σ σ' : State Unit} {p t q : ObjRef} {x y : SchedContext} {n k : Nat}
    {xt : Tcb} (hp : σ.kheap p = some (.schedContext x n)) (hx : x.scTcb = none)
    (ht : σ.kheap t = some (.tcb xt))
    (h : schedContextDonate (Z := Unit) p t σ = ({((), σ')}, False))
    (hq : σ.kheap q = some (.schedContext y k)) :
    ∃ y', σ'.kheap q = some (.schedContext y' k) ∧ y'.scReplies = y.scReplies := by
  have e : σ' = donStA σ p t x n xt := by
    have hs : ((), σ') ∈ (schedContextDonate (Z := Unit) p t σ).1 := by
      rw [h]
      exact Set.mem_singleton _
    rw [donate_specA hp ht hx] at hs
    exact congrArg Prod.snd (Set.mem_singleton_iff.mp hs)
  rw [e, donStA, updKSc_kheap, Function.update_of_ne (by intro e; rw [e, ht] at hq; cases hq), updKSc_kheap]
  by_cases he : q = p
  · subst q
    rw [hp] at hq
    cases hq
    rw [Function.update_self]
    exact ⟨_, rfl, rfl⟩
  · rw [Function.update_of_ne he]
    exact ⟨y, hq, rfl⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- [S] Donation preconditions when the removed reply's caller lacks an SC.
The affinity condition makes the destination's migration a no-op. -/
def ReplyPopLocalA (s : S) (σ : State Unit) (sc t : U64) : Prop :=
  NotIdleScA m (scNameA m sc) ∧ L.mem s (affA t) = L.mem s (scCoreA sc) ∧
  (L.mem s (scTcbA sc) = 0#u64 ∨ ∃ f ∈ Z.T, L.mem s (scA f) = sc ∧
    L.mem s (affA f) = L.cpu s ∧
    L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64 ∧ NotQueued σ (specPtr f))

private theorem popDonateFrameA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (PopLinkMemA (L.mem s) r) R Z.C σ (scNameA m) stack)
    (hr : r ∈ R) {s' : S} {σ' : State Unit} (F : MFrA (st := st) Z m s s' σ σ')
    (hu : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hsc : ∀ c ∈ Z.C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      ∃ y k, σ'.kheap (scNameA m c) = some (.schedContext y k) ∧ y.scReplies = x.scReplies) :
    EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (PopLinkMemA (L.mem s') r) R Z.C σ' (scNameA m) stack ∧
      (∀ q ∈ R, (PopLinkMemA (L.mem s') r) (rNextA q) = (PopLinkMemA (L.mem s) r) (rNextA q) ∧
        (PopLinkMemA (L.mem s') r) (rPrevA q) = (PopLinkMemA (L.mem s) r) (rPrevA q)) := by
  obtain ⟨FW, KW⟩ := epFrameOfMcsA H P F hu
  have hm : ∀ q ∈ R, (PopLinkMemA (L.mem s') r) (rNextA q) = (PopLinkMemA (L.mem s) r) (rNextA q) ∧
      (PopLinkMemA (L.mem s') r) (rPrevA q) = (PopLinkMemA (L.mem s) r) (rPrevA q) := by
    intro q hq
    have hn := replyNextPlaceA (Z := Z) PE hq
    have hp := replyPrevPlaceA (Z := Z) PE hq
    have next := F.wr.mem_eq hn.1 (replyWordOffSchedA H P hq (by omega) (by omega)).2
    have prev := F.wr.mem_eq hp.1 (replyWordOffSchedA H P hq (by omega) (by omega)).2
    unfold PopLinkMemA
    constructor
    · by_cases e : rNextA q = rPrevA r
      · simp [e]
      · simp only [Function.update_of_ne e, next]
    · by_cases e : rPrevA q = rPrevA r
      · simp [e]
      · simp only [Function.update_of_ne e, prev]
  refine ⟨HE.frame PE FW KW, HS.frame hm hsc ?_, hm⟩
  intro q hq x hx
  obtain ⟨y, hy, _⟩ := HE.reply q hq
  have keep := F.keep.obj _ _ hy (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)
  exact ⟨y, hy, congrArg Reply.replySc (KernelObject.reply.inj (Option.some.inj (hx.symm.trans keep)))⟩

/-- The caller-SC test and optional donation, on the state after popping the SC's list. -/
theorem replyPopDonateRefA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (PopLinkMemA (L.mem s) r) R Z.C σ (scNameA m) stack)
    (hi : ReplyIsolatedA (PopLinkMemA (L.mem s) r) Z.C stack r)
    {sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hr : r ∈ R)
    {xt : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List ObjRef} (hh : l.head? = some (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ σ', schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr t)) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ out =>
      out.2 = a ∧ ∃ σ' Q',
        Fl4Spec.NonDet.when (the l.head? = specPtr r ∧ xt.tcbSchedContext = none)
          (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with Q := Q' } m κ out.1 σ' ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
        ReplyStackRelA (PopLinkMemA (L.mem out.1) r) R Z.C σ' (scNameA m) stack ∧
        ReplyIsolatedA (PopLinkMemA (L.mem out.1) r) Z.C stack r ∧ SKeepA σ σ' ⦄ := by
  obtain ⟨y, hy, hsct⟩ := H.sch.tcb t ht
  rw [hk] at hy
  cases hy
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have hxt : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    obtain ⟨hni, hmig, hfrom⟩ := hlocal hxt
    have hwhen : the l.head? = specPtr r ∧ xt.tcbSchedContext = none :=
      ⟨by rw [hh]; rfl, hxt⟩
    obtain ⟨x, n, hx, hxrel⟩ := H.scr.sc sc hc
    have finish (out : S × A) (σ' : State Unit) (Q' : U64 → U64 → List U64)
        (harch : out.2 = a) (HL : SchedSRB st { Z with Q := Q' } m κ out.1 σ' (specPtr t))
        (F : MFrA (st := st) Z m s out.1 σ σ')
        (hD : schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False))
        (scKeep : ∀ q y k, σ.kheap q = some (.schedContext y k) →
          ∃ y', σ'.kheap q = some (.schedContext y' k) ∧ y'.scReplies = y.scReplies) :
        out.2 = a ∧ ∃ σ' Q',
          Fl4Spec.NonDet.when (the l.head? = specPtr r ∧ xt.tcbSchedContext = none)
            (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
          SchedSRA st { Z with Q := Q' } m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
          ReplyStackRelA (PopLinkMemA (L.mem out.1) r) R Z.C σ' (scNameA m) stack ∧
          ReplyIsolatedA (PopLinkMemA (L.mem out.1) r) Z.C stack r ∧ SKeepA σ σ' := by
      have hm : ((), σ') ∈ (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ).1 := by
        rw [hD]
        exact Set.mem_singleton _
      have hu := schedContextDonateKeepsUserMemory _ _ _ _ hm
      obtain ⟨HE', HS', frame⟩ := popDonateFrameA H.toSchedSRN P PE HE HS hr F hu (fun q _ y k hy => by
        obtain ⟨y', hky', hL⟩ := scKeep (scNameA m q) y k hy
        exact ⟨y', k, hky', hL⟩)
      refine ⟨harch, σ', Q', ?_, HL.toA (hpost _ hD), HE', HS', ?_, F.keep⟩
      · unfold Fl4Spec.NonDet.when
        rw [if_pos hwhen]
        exact hD
      · exact ⟨hi.1, (frame r hr).1.trans hi.2.1, (frame r hr).2.trans hi.2.2⟩
    rcases hfrom with hUnb | ⟨f, hf, hfs, hfon, hvc, hq⟩
    · refine WP.spec_mono (reply_pop_donUnbA H a hc ht hsc0 hUnb hni hmig hk hh) ?_
      rintro out ⟨harch, σ', hD, HB, F⟩
      unfold Fl4Spec.NonDet.when at hD
      rw [if_pos hwhen] at hD
      have hx0 : x.scTcb = none := by rw [hxrel.tcb, ← scTcbA_eqSc, hUnb, optRefS_zero]
      exact finish out σ' Z.Q harch HB F hD (fun _ _ _ => unboundDonationListsA hx hx0 hk hD)
    · have hstall := stall_keepA (ar := ar) a (PE.tcb f hf) hfon hvc (WritesIn.refl (st := st) s (fun _ => False))
        (fun h => h) (fun h => h)
      refine WP.spec_mono (reply_pop_donFromA H (popStateWords HE) a hc hsc0 hf hfs ht hfon hq.1 hq.2 hstall
        hmig hni hk hh) ?_
      rintro out ⟨harch, σ', Q', hD, HB, F⟩
      unfold Fl4Spec.NonDet.when at hD
      rw [if_pos hwhen] at hD
      obtain ⟨xf, hxf, esf⟩ := H.sch.tcb f hf
      have eSc : xf.tcbSchedContext = some (scNameA m sc) := by rw [esf, hfs, optScA, if_neg hsc0]; rfl
      obtain ⟨z, k, hz, zf⟩ := H.inv.back (specPtr f) xf _ hxf eSc
      rw [hx] at hz
      cases hz
      obtain ⟨xf', hx', dom, _⟩ := H.rest.prio f hf
      rw [hxf] at hx'
      cases hx'
      have hft : specPtr f ≠ specPtr t := fun e => hsc0 (by rw [← hfs, specPtr_inj e, h0])
      have hm : ((), σ') ∈ (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ).1 := by
        rw [hD]
        exact Set.mem_singleton _
      exact finish out σ' Q' harch HB F hD (fun _ _ _ => donationKeepsReplyLists hx zf hxf hk hft dom hq hm)
  · rw [if_neg h0, WP.spec_ok]
    have hn : xt.tcbSchedContext ≠ none := by rw [hsct]; simp [optScA, h0]
    refine ⟨rfl, σ, Z.Q, ?_, H, HE, HS, hi, SKeepA.refl _⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (fun e => hn e.2)]
    rfl

end Store
end
end Fl4ProofsA64.P3.Endp
