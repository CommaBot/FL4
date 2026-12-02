/-
P3 (AArch64): reply removal of a receiver blocked on the reply, without the donation premise.

The head-pop arm of `reply_remove_relA` / `reply_remove_footA` (and so
`replyRemoveUnblockJointA`) takes `hpost`: `RelIfBoundSc` of the receiver right after the
donation of the popped SC. It is needed only when the receiver is blocked on receive (in
`inClassR`); for the live Reply (the receiver is `BlockedOnReply`) the donated SC need not
be released (seL4 MCS `doReplyTransfer` tests it in the SC tail). These siblings take
`hcls : ¬ inClassRSc` of the receiver instead: the donation step then keeps `SchedSRA`
because `released_ipc_queues` says nothing of a TCB outside `inClassR`
(`SchedSRB.toA_ncA`). Statements are otherwise those of the originals (suffix `BorA`).

[S] / [J] as the originals: `hlocal` (local donation scope), `unb` (refill-test locality),
TEMPORARY [J] `hirqR` / `hirqU` (`IrqSlotsKeepA`, ruled 17:49Z, discharged at the Stage-3 merge).
-/
import Fl4ProofsA64.P3.IpcScRemoveTopA
import Fl4ProofsA64.P3.ReplyRemoveAllFootA
import Fl4ProofsA64.P3.ReplyXferFactsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

/-- `SchedSRB` at `p` is `SchedSRA` when `p` is a TCB outside `inClassR`. -/
theorem SchedSRB.toA_ncA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef}
    (H : SchedSRB st Z m κ s σ p) {y : Fl4SpecA64.Tcb}
    (hy : σ.kheap p = some (.tcb y)) (hc : ¬ inClassRSc y.tcbState y.tcbFault) :
    SchedSRA st Z m κ s σ :=
  ⟨H.toSchedSRN, fun u x hx hcx => by
    by_cases e : u = p
    · subst e
      rw [hy] at hx
      cases hx
      exact absurd hcx hc
    · exact H.rdEx u x e hx hcx⟩

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem unboundDonationListsBorA {σ σ' : State Unit} {p t q : ObjRef} {x y : SchedContext} {n k : Nat}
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

private theorem reachedBorA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem popDonateFrameBorA {s : S} {σ : State Unit} {stack : U64 → List U64}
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
theorem replyPopDonateRefBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (PopLinkMemA (L.mem s) r) R Z.C σ (scNameA m) stack)
    (hi : ReplyIsolatedA (PopLinkMemA (L.mem s) r) Z.C stack r)
    {sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hr : r ∈ R)
    {xt : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List ObjRef} (hh : l.head? = some (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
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
      obtain ⟨HE', HS', frame⟩ := popDonateFrameBorA H.toSchedSRN P PE HE HS hr F hu (fun q _ y k hy => by
        obtain ⟨y', hky', hL⟩ := scKeep (scNameA m q) y k hy
        exact ⟨y', k, hky', hL⟩)
      refine ⟨harch, σ', Q', ?_, (by obtain ⟨y, hy, o, rfl⟩ := F.keep.tcb _ _ hk; exact HL.toA_ncA hy hcls), HE', HS', ?_, F.keep⟩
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
      exact finish out σ' Z.Q harch HB F hD (fun _ _ _ => unboundDonationListsBorA hx hx0 hk hD)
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

theorem reply_pop_relBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_pop st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ',
      replyPopSpecA (scNameA m sc) (specPtr t) (specPtr r) ((stack sc).map specPtr) xt.tcbSchedContext σ =
        ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc rest) ∧
      ReplyIsolatedA (L.mem out.1) Z.C (Function.update stack sc rest) r ⦄ := by
  have hr := (HS.stackRel sc hc).2.1 r (by simp [hl])
  have nx : obj.Reply.next st r s = ok sc :=
    eq_of_spec_fd (WP.spec_mono (obj.Reply.next.spec s r) fun _ h => h.trans (replyHeadWordsA H PE HS hc hl).2.1)
  rw [reply_pop_programA (ar := ar) s a r t sc nx]
  refine WP.spec_bind (replyPopPrepareRefA H P PE HE HS hc hl) ?_
  rintro s1 ⟨x, n, hk, hU, H1, E1, S1, iso1, v1⟩
  let σ1 := popStA σ (scNameA m sc) x n (specPtr r)
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := popStA_keepsTcb hk hkt
  have h1 : ((stack sc).map specPtr).head? = some (specPtr r) := by rw [hl]; rfl
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) ?_
  rintro i rfl
  refine WP.spec_bind (replyPopDonateRefBorA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    (fun hn => popLocalAfterFA H H1 hc ht hsc0 hk v1 (hlocal hn)) hcls) ?_
  rintro ⟨s2, a2⟩ ⟨ha, σ2, Q2, hD, H2, E2, S2, iso2, keep⟩
  obtain ⟨x2, kt2, c, ex2⟩ := keep.tcb _ _ kt1
  have kp := popStA_epView hk (specPtr r)
  obtain ⟨y, kr1, yr⟩ := kp.2.1 _ _ hkr
  have kr2 := keep.obj _ _ kr1 (fun _ _ e => (by cases e)) (fun _ e => (by cases e))
  have hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨z0, hz0, _⟩ := HE.ep e he
    have hz2 := keep.obj _ _ (kp.1 _ _ hz0) (fun _ _ e => (by cases e)) (fun _ e => (by cases e))
    rw [hz] at hz2
    cases hz2
    exact hq e he _ hz0
  refine WP.spec_bind (finishPoppedReplyA H2 P PE E2 hr ht S2 iso2 kt2 kr2 (yr.trans hb)
    (by rw [ex2]; exact hst) hq2) ?_
  rintro s3 ⟨σ3, hF, H3, E3, S3, iso3⟩
  rw [WP.spec_ok]
  refine ⟨ha, σ3, ?_, ⟨Q2, Z.R, H3⟩, E3, S3, iso3⟩
  unfold replyPopSpecA
  rw [nd_bind_oneSc hU, nd_bind_oneSc hD]
  exact hF

private theorem replyRemoveAtHeadBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc rest) ∧
      ReplyIsolatedA (L.mem out.1) Z.C (Function.update stack sc rest) r ⦄ := by
  obtain ⟨rwNext, decNext, _⟩ := replyHeadWordsA H PE HS hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans (congrArg ok decNext)
  have hh := nx_head1 (L.mem s (rNextA r))
  rw [decNext, ← rwNext] at hh
  rw [replyRemoveHeadProgramA (ar := ar) s a r t sc nx hsc0 hh]
  obtain ⟨⟨x, n, hk, hL⟩, _⟩ := HS.stackRel sc hc
  have hm : r ∈ stack sc := by simp [hl]
  rw [replyRemoveSomeA hkr hb (HS.scWithReply_some hc hm cov) hk hkt, hL]
  exact reply_pop_relBorA (ar := ar) a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hcls

/-- Refine l4v reply_remove with the caller's [P] reply-specific SC coverage.
The head case takes the same [S] donation facts as reply_pop_relBorA. -/
theorem reply_remove_relBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T) (cov : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · refine WP.spec_mono (replyRemoveDetachedRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hr ht hd
      cov hkt hkr hb hst hq) ?_
    rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
    exact ⟨ha, σ', stack, hu, hS, hE, hR, hi⟩
  · have hLive : ∃ sc ∈ Z.C, r ∈ stack sc := by push_neg at hd; exact hd
    obtain ⟨sc, hc, hm⟩ := hLive
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
    cases k with
    | zero =>
        have hh : (stack sc).head? = some r := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, he]
        obtain ⟨rest, hl⟩ : ∃ rest, stack sc = r :: rest := by
          cases ee : stack sc with
          | nil => rw [ee] at hh; cases hh
          | cons d l =>
              rw [ee] at hh
              cases hh
              exact ⟨l, rfl⟩
        refine WP.spec_mono (replyRemoveAtHeadBorA (ar := ar) a H P PE HE HS hc (hsc0 sc hc hh) ht hl cov
          hkt hkr hb hst hq (hlocal sc hc hh) hcls) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc rest, hu, hS, hE, hR, hi⟩
    | succ k =>
        refine WP.spec_mono (replyRemoveCutRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hc ht hk he cov
          hkt hkr hb hst hq) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc ((stack sc).take (k + 1)), hu, hS, hE, hR, hi⟩

/-- Head arm: the pop footprint. -/
theorem replyPopFootBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_pop st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyPopSpecA (scNameA m sc) (specPtr t) (specPtr r) ((stack sc).map specPtr) xt.tcbSchedContext σ =
          ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  have hr := (HS.stackRel sc hc).2.1 r (by simp [hl])
  have nx : obj.Reply.next st r s = ok sc :=
    eq_of_spec_fd (WP.spec_mono (obj.Reply.next.spec s r) fun _ h => h.trans (replyHeadWordsA H PE HS hc hl).2.1)
  rw [reply_pop_programA (ar := ar) s a r t sc nx]
  refine WP.spec_bind (WP.spec_and (replyPopPrepareRefA H P PE HE HS hc hl)
    (replyPopPrepFootA H PE HE HS hc hl)) ?_
  rintro s1 ⟨⟨x, n, hk, hU, H1, E1, S1, iso1, v1⟩, ⟨x', n', hk', hsz, w1⟩⟩
  rw [hk] at hk'
  cases hk'
  let σ1 := popStA σ (scNameA m sc) x n (specPtr r)
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := popStA_keepsTcb hk hkt
  have h1 : ((stack sc).map specPtr).head? = some (specPtr r) := by rw [hl]; rfl
  have local1 : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s1 σ1 sc t :=
    fun hn => popLocalAfterFA H H1 hc ht hsc0 hk v1 (hlocal hn)
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) ?_
  rintro i rfl
  refine WP.spec_bind (WP.spec_and (replyPopDonateRefBorA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    local1 hcls)
    (replyPopDonateFootA (ar := ar) a H1 PE E1 hc hsc0 ht kt1 h1 local1)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨ha, σ2, Q2, hD, H2, E2, S2, iso2, keep⟩, w2⟩
  obtain ⟨x2, kt2, c, ex2⟩ := keep.tcb _ _ kt1
  have kp := popStA_epView hk (specPtr r)
  obtain ⟨y, kr1, yr⟩ := kp.2.1 _ _ hkr
  have kr2 := keep.obj _ _ kr1 (fun _ _ e => (by cases e)) (fun _ e => (by cases e))
  have hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨z0, hz0, _⟩ := HE.ep e he
    have hz2 := keep.obj _ _ (kp.1 _ _ hz0) (fun _ _ e => (by cases e)) (fun _ e => (by cases e))
    rw [hz] at hz2
    cases hz2
    exact hq e he _ hz0
  have hmem2 : σ2.machineState.underlyingMemory = σ1.machineState.underlyingMemory := by
    unfold Fl4Spec.NonDet.when at hD
    by_cases hc' : (the ((stack sc).map specPtr).head? = specPtr r ∧ xt.tcbSchedContext = none)
    · rw [if_pos hc'] at hD
      exact schedContextDonateKeepsUserMemory _ _ _ _ (by rw [hD]; exact Set.mem_singleton _)
    · rw [if_neg hc'] at hD
      have e : σ2 = σ1 := det_outA hD (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl)
      rw [e]
  have hst2 : x2.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x2.tcbState = .blockedOnReceive ep (some (specPtr r)) d := by rw [ex2]; exact hst
  refine WP.spec_bind (WP.spec_and
    (finishPoppedReplyA H2 P PE E2 hr ht S2 iso2 kt2 kr2 (yr.trans hb) hst2 hq2)
    (finishPoppedFootA H2 P PE E2 hr ht kt2 kr2 hst2 hq2)) ?_
  rintro s3 ⟨⟨σ3, hF, -⟩, w3⟩
  have w12 := w1.trans (w2.mono fun _ h => h)
  have w123 := w12.trans w3
  refine (WP.spec_ok _).2 ⟨?_, σ3, ?_, ?_⟩
  · refine w123.mono fun b hb => ?_
    rcases hb with ((h | h) | h) | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (mwr_back rfl rfl hsz w1.1 h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr (schedAction_swrA H (nodeAt_cvtA w12 h))))
    · exact Or.inr (Or.inr ⟨r, hr, Or.inr h⟩)
  · unfold replyPopSpecA
    rw [nd_bind_oneSc hU, nd_bind_oneSc hD]
    exact hF
  · have eU := unlinkTcbSpecFA kt2 kr2 (yr.trans hb) hst2
    have e3 := det_outA hF eU
    rw [e3]
    exact ((RemKeepA.of_popSt hk).trans (RemKeepA.of_skeep keep hmem2)).trans (RemKeepA.of_unlink kt2 kr2)

/-- Head arm: `reply_remove` is `reply_pop` when the NEXT word's head bit is set. -/
theorem replyRemoveHeadFootBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {rest : List U64} (hl : stack sc = r :: rest)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  obtain ⟨rwNext, decNext, _⟩ := replyHeadWordsA H PE HS hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans (congrArg ok decNext)
  have hh := nx_head1 (L.mem s (rNextA r))
  rw [decNext, ← rwNext] at hh
  rw [replyRemoveHeadProgramA (ar := ar) s a r t sc nx hsc0 hh]
  obtain ⟨⟨x, n, hk, hL⟩, _⟩ := HS.stackRel sc hc
  have hm : r ∈ stack sc := by simp [hl]
  have hSome := replyRemoveSomeA hkr hb (HS.scWithReply_some hc hm cov) hk hkt
  refine WP.spec_mono (replyPopFootBorA a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hcls) ?_
  rintro out ⟨w, σ', hpop, hkeep⟩
  refine ⟨w, σ', ?_, hkeep⟩
  rw [hSome, hL]
  exact hpop

/-- **`reply_remove` writes only `ReplyFootW`.** Same hypotheses as `reply_remove_relBorA`. -/
theorem reply_remove_footBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · exact replyRemoveDetachedFootA a H P PE HE HS hr ht hd hkt hkr hst hq hb cov
  · have hLive : ∃ sc ∈ Z.C, r ∈ stack sc := by push_neg at hd; exact hd
    obtain ⟨sc, hc, hm⟩ := hLive
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
    cases k with
    | zero =>
        have hh : (stack sc).head? = some r := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, he]
        obtain ⟨rest, hl⟩ : ∃ rest, stack sc = r :: rest := by
          cases ee : stack sc with
          | nil => rw [ee] at hh; cases hh
          | cons d l =>
              rw [ee] at hh
              cases hh
              exact ⟨l, rfl⟩
        exact replyRemoveHeadFootBorA a H P PE HE HS hc (hsc0 sc hc hh) ht hl hkt hkr hb hst hq cov
          (hlocal sc hc hh) hcls
    | succ k =>
        subst he
        exact replyRemoveCutFootA a H P PE HE HS hc ht hk hkt hkr hst hq hb cov

theorem replyRemoveUnblockJointBorA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hcls : ¬ inClassRSc xt.tcbState xt.tcbFault)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hirqR : ∀ s1 a1, ipc.reply_remove st ar s a r t = ok (s1, a1) → IrqSlotsKeepA (st := st) s s1)
    (hirqU : ∀ s1 s2, replyUnblockProgramA st s1 t = ok s2 → IrqSlotsKeepA (st := st) s1 s2)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s)) :
    (do
      let (s1, a1) ← ipc.reply_remove st ar s a r t
      let s2 ← replyUnblockProgramA st s1 t
      ok (s2, a1)) ⦃ out => ∃ Q1 R1 stack' σ1 σ2,
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ out.1 σ2 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ2 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ2 (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ∧ out.2 = a ∧ RemKeepA σ σ2 ∧
      StateRelA Z.th (L.mem out.1) σ2 ∧ SlotsValidA Z.th (L.mem out.1) ∧
      BufCover st Z.T Bf out.1 σ2 ∧ BufNativeA Z.T (L.mem out.1) ⦄ := by
  have hTcb : ∀ u ∈ Z.T, ∃ x0, σ.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := HE.tcb u hu
    exact ⟨x, hx⟩
  refine WP.spec_bind (reachedBorA (WP.spec_and
    (reply_remove_relBorA a H P PE HE HS hr ht cov hkt hkr hb hst hq hsc0 hlocal hcls)
    (reply_remove_footBorA a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal hcls))) ?_
  rintro ⟨s1, a1⟩ ⟨hreach, ⟨ha, σ1, stack', hu1, ⟨Q1, R1, H1⟩, E1, S1, iso1⟩, w1, σ1', hu1', keep1⟩
  have e1 : σ1' = σ1 := det_outA hu1' hu1
  subst e1
  have X1 := replyXferFactsA H.toSchedSRN PE P hoff w1 keep1 (hirqR s1 a1 hreach) hSt hV hC hNative hTcb
  obtain ⟨hon, hrq⟩ := unb s1 σ1' Q1 R1 H1 keep1
  obtain ⟨x1, hk1, -⟩ := E1.tcb t ht
  refine WP.spec_bind (reachedBorA (replyUnblockFrameA H1 P PE E1 S1 ht hr iso1 hk1 hon hrq)) ?_
  rintro s2 ⟨hreach2, σ2, hu2, H2, E2, S2', iso2, F, hcur, hmem, hsc⟩
  have keep2 : RemKeepA σ1' σ2 := RemKeepA.of_skeep F.keep hmem
  have w2 : WritesIn st s1 s2 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ1' s1 E R Bf) :=
    F.wr.mono fun b hb => Or.inr (Or.inl hb)
  have hTcb1 : ∀ u ∈ Z.T, ∃ x0, σ1'.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := E1.tcb u hu
    exact ⟨x, hx⟩
  have X2 := replyXferFactsA (Z := { Z with Q := Q1, R := R1 }) H1.toSchedSRN PE P hoff w2 keep2
    (hirqU s1 s2 hreach2) X1.1 X1.2.1 X1.2.2.1 X1.2.2.2 hTcb1
  refine (WP.spec_ok _).2 ⟨Q1, R1, stack', σ1', σ2, hu1, hu2, H2, E2, S2', iso2, ha,
    keep1.trans keep2, X2.1, X2.2.1, X2.2.2.1, X2.2.2.2⟩

end Store
end
end Fl4ProofsA64.P3.Endp
