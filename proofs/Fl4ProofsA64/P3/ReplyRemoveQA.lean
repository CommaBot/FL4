/-
P3 (AArch64, delete hooks W3 Reply (a)/(d)): **`reply_remove` for the delete loop's Reply finaliser** — the callee
blocked on its reply (not in `inClassR`, so `SchedSRB.toA_ncA` closes `rd`: no `hpost`), and the SC holder possibly in a
ready or release queue (`sc_donate_fromQA`).

* **`ReplyPopDonQA`** / **`ReplyPopLocalQA`**: the donation's local facts at the call / at entry (the holder's stall is
  the no-op at the state after the pop prefix; `P3/ReplyStallA`).
* `reply_pop_donFromQA`, `replyPopDonateQA`, **`reply_pop_relQA`**, **`reply_remove_relQA`**: copies of
  `P3/ScPopDonA`, `P3/IpcScPopDonateA`, `P3/IpcScPopTopA`, `P3/IpcScRemoveTopA` at those facts (their private lemmas
  copied).

No named premise ([S]-shaped hypotheses in `ReplyPopLocalQA`, discharged by the finaliser). New module.
-/
import Fl4ProofsA64.P3.IpcScRemoveTopA
import Fl4ProofsA64.P3.ScDonQueuedA
import Fl4ProofsA64.P3.ReplyRemoveBorA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- `reply_pop`'s donation branch, the SC bound to `f`, queued or not. -/
theorem reply_pop_donFromQA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc f t : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hf : f ∈ Z.T) (hfs : L.mem s (scA f) = sc)
    (ht : t ∈ Z.T) (hfon : L.mem s (affA f) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a f = ok (s, a))
    (hmig : L.mem s (affA t) = L.mem s (scCoreA sc)) (hni : NotIdleScA m (scNameA m sc))
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List Fl4SpecA64.ObjRef} {R : Fl4SpecA64.ObjRef} (hhd : l.head? = some R) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ r => r.2 = a ∧
      ∃ σ' Q' R', Fl4Spec.NonDet.when (Fl4SpecA64.the l.head? = R ∧ xt.tcbSchedContext = none)
          (Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
        SchedSRB st { Z with Q := Q', R := R' } m κ r.1 σ' (specPtr t) ∧ MFrA (st := st) Z m s r.1 σ σ' ∧
        (∀ q y k, σ.kheap q = some (Fl4SpecA64.KernelObject.schedContext y k) → ∃ y', σ'.kheap q = some (Fl4SpecA64.KernelObject.schedContext y' k) ∧ y'.scReplies = y.scReplies) ⦄ := by
  obtain ⟨xt0, hkt0, hsct⟩ := H.sch.tcb t ht
  rw [hkt] at hkt0; cases hkt0
  have hthe : Fl4SpecA64.the l.head? = R := by rw [hhd]; rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    have hxn : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    have hft : f ≠ t := fun e => hsc0 (by rw [← hfs, e, h0])
    refine WP.spec_mono (sc_donate_fromQA H hst a hsc hsc0 hf hfs ht h0 hft hfon hstall hmig hni) ?_
    rintro r ⟨h1, σ', Q', R', hD, H', F', K'⟩
    refine ⟨h1, σ', Q', R', ?_, H', F', K'⟩
    unfold Fl4Spec.NonDet.when; rw [if_pos ⟨hthe, hxn⟩]; exact hD
  · rw [if_neg h0]
    have hxn : xt.tcbSchedContext ≠ none := by rw [hsct]; simp [optScA, h0]
    refine (WP.spec_ok _).2 ⟨rfl, σ, Z.Q, Z.R, ?_, H.toB _, MFrA.refl _ _ _ _, fun _ y _ h => ⟨y, h, rfl⟩⟩
    unfold Fl4Spec.NonDet.when; rw [if_neg (fun h => hxn h.2)]; rfl

end

end

end Fl4ProofsA64.P3.Sched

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

/-- The donation's local facts at the state of the call. -/
def ReplyPopDonQA (a : A) (s : S) (_σ : State Unit) (sc t : U64) : Prop :=
  NotIdleScA m (scNameA m sc) ∧ L.mem s (affA t) = L.mem s (scCoreA sc) ∧
  (L.mem s (scTcbA sc) = 0#u64 ∨ ∃ f ∈ Z.T, L.mem s (scA f) = sc ∧ L.mem s (affA f) = L.cpu s ∧
    smp.remote_tcb_stall st ar s a f = ok (s, a))

/-- The donation's local facts at `reply_pop`'s entry: the stall at the state after the pop prefix. -/
def ReplyPopLocalQA (a : A) (s : S) (_σ : State Unit) (sc t r : U64) : Prop :=
  NotIdleScA m (scNameA m sc) ∧ L.mem s (affA t) = L.mem s (scCoreA sc) ∧
  (L.mem s (scTcbA sc) = 0#u64 ∨ ∃ f ∈ Z.T, L.mem s (scA f) = sc ∧ L.mem s (affA f) = L.cpu s ∧
    ∀ s1, replyPopPrepareA (st := st) s r = ok s1 → smp.remote_tcb_stall st ar s1 a f = ok (s1, a))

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
theorem replyPopDonateQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (PopLinkMemA (L.mem s) r) R Z.C σ (scNameA m) stack)
    (hi : ReplyIsolatedA (PopLinkMemA (L.mem s) r) Z.C stack r)
    {sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hr : r ∈ R)
    {xt : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List ObjRef} (hh : l.head? = some (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopDonQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ out =>
      out.2 = a ∧ ∃ σ' Q' R',
        Fl4Spec.NonDet.when (the l.head? = specPtr r ∧ xt.tcbSchedContext = none)
          (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ out.1 σ' ∧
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
    have finish (out : S × A) (σ' : State Unit) (Q' : U64 → U64 → List U64) (R' : U64 → List U64)
        (harch : out.2 = a) (HL : SchedSRB st { Z with Q := Q', R := R' } m κ out.1 σ' (specPtr t))
        (F : MFrA (st := st) Z m s out.1 σ σ')
        (hD : schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False))
        (scKeep : ∀ q y k, σ.kheap q = some (.schedContext y k) →
          ∃ y', σ'.kheap q = some (.schedContext y' k) ∧ y'.scReplies = y.scReplies) :
        out.2 = a ∧ ∃ σ' Q' R',
          Fl4Spec.NonDet.when (the l.head? = specPtr r ∧ xt.tcbSchedContext = none)
            (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
          SchedSRA st { Z with Q := Q', R := R' } m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
          ReplyStackRelA (PopLinkMemA (L.mem out.1) r) R Z.C σ' (scNameA m) stack ∧
          ReplyIsolatedA (PopLinkMemA (L.mem out.1) r) Z.C stack r ∧ SKeepA σ σ' := by
      have hm : ((), σ') ∈ (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ).1 := by
        rw [hD]
        exact Set.mem_singleton _
      have hu := schedContextDonateKeepsUserMemory _ _ _ _ hm
      obtain ⟨HE', HS', frame⟩ := popDonateFrameA H.toSchedSRN P PE HE HS hr F hu (fun q _ y k hy => by
        obtain ⟨y', hky', hL⟩ := scKeep (scNameA m q) y k hy
        exact ⟨y', k, hky', hL⟩)
      obtain ⟨x2, kt2, o, ex2⟩ := F.keep.tcb _ _ hk
      have H2 : SchedSRA st { Z with Q := Q', R := R' } m κ out.1 σ' :=
        HL.toA_ncA kt2 (by rw [ex2]; exact hncl)
      refine ⟨harch, σ', Q', R', ?_, H2, HE', HS', ?_, F.keep⟩
      · unfold Fl4Spec.NonDet.when
        rw [if_pos hwhen]
        exact hD
      · exact ⟨hi.1, (frame r hr).1.trans hi.2.1, (frame r hr).2.trans hi.2.2⟩
    rcases hfrom with hUnb | ⟨f, hf, hfs, hfon, hstall⟩
    · refine WP.spec_mono (reply_pop_donUnbA H a hc ht hsc0 hUnb hni hmig hk hh) ?_
      rintro out ⟨harch, σ', hD, HB, F⟩
      unfold Fl4Spec.NonDet.when at hD
      rw [if_pos hwhen] at hD
      have hx0 : x.scTcb = none := by rw [hxrel.tcb, ← scTcbA_eqSc, hUnb, optRefS_zero]
      exact finish out σ' Z.Q Z.R harch HB F hD (fun _ _ _ => unboundDonationListsA hx hx0 hk hD)
    · refine WP.spec_mono (reply_pop_donFromQA H (popStateWords HE) a hc hsc0 hf hfs ht hfon hstall
        hmig hni hk hh) ?_
      rintro out ⟨harch, σ', Q', R', hD, HB, F, K⟩
      unfold Fl4Spec.NonDet.when at hD
      rw [if_pos hwhen] at hD
      exact finish out σ' Q' R' harch HB F hD (fun q y k h => K q y k h)
  · rw [if_neg h0, WP.spec_ok]
    have hn : xt.tcbSchedContext ≠ none := by rw [hsct]; simp [optScA, h0]
    refine ⟨rfl, σ, Z.Q, Z.R, ?_, H, HE, HS, hi, SKeepA.refl _⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (fun e => hn e.2)]
    rfl

/-- The donation's local facts at the state after the pop prefix. -/
theorem popDonAfterQA (a : A) {s s' : S} {σ : State Unit} {sc r t : U64} {x : SchedContext} {n : Nat}
    (H : SchedSRA st Z m κ s σ)
    (H' : SchedSRA st Z m κ s' (popStA σ (scNameA m sc) x n (specPtr r)))
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64)
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hrun : replyPopPrepareA (st := st) s r = ok s')
    (hs : ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r) :
    ReplyPopDonQA (st := st) (ar := ar) (Z := Z) (m := m) a s' (popStA σ (scNameA m sc) x n (specPtr r)) sc t := by
  obtain ⟨ni, mig, src⟩ := hs
  refine ⟨ni, by rw [H.aff_eq H' ht ht, H'.scCore sc hc, ← H.scCore sc hc]; exact mig, ?_⟩
  rcases src with unb | ⟨f, hf, fs, fon, stall⟩
  · obtain ⟨y, k, hy, ry⟩ := H.scr.sc sc hc
    rw [hk] at hy
    cases hy
    obtain ⟨z, j, hz, rz⟩ := H'.scr.sc sc hc
    rw [popHeapScA] at hz
    cases hz
    have he := rz.tcb.symm.trans ry.tcb
    rw [← scTcbA_eqSc, unb, optRefS_zero] at he
    apply Or.inl
    by_contra h
    rw [optRefS, if_neg h] at he
    cases he
  · obtain ⟨xf, hxf, exf⟩ := H.sch.tcb f hf
    obtain ⟨yf, hyf, eyf⟩ := H'.sch.tcb f hf
    rw [popStA_keepsTcb (r := specPtr r) hk hxf] at hyf
    cases hyf
    have hfs : L.mem s' (scA f) = sc := by
      apply optScA_eq_of (m := m)
      · rw [← eyf, exf, fs]
      · rw [optScA, if_neg hsc0]
        exact fun h => ni.1 (Option.some.inj h)
    exact Or.inr ⟨f, hf, hfs, by rw [H.aff_eq H' hf hf, H.cpu_eq H']; exact fon, stall s' hrun⟩

/-- Full head pop, the caller blocked on the reply: no `hpost`, the SC holder queued or not. -/
theorem reply_pop_relQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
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
  obtain ⟨s1, hrun, x, n, hk, hU, H1, E1, S1, iso1, v1⟩ := spec_existsA (replyPopPrepareRefA H P PE HE HS hc hl)
  rw [hrun, bind_ok]
  let σ1 := popStA σ (scNameA m sc) x n (specPtr r)
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := popStA_keepsTcb hk hkt
  have h1 : ((stack sc).map specPtr).head? = some (specPtr r) := by rw [hl]; rfl
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) ?_
  rintro i rfl
  refine WP.spec_bind (replyPopDonateQA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    (fun hn => popDonAfterQA a H H1 hc ht hsc0 hk hrun (hlocal hn)) hncl) ?_
  rintro ⟨s2, a2⟩ ⟨ha, σ2, Q2, R2, hD, H2, E2, S2, iso2, keep⟩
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
  refine ⟨ha, σ3, ?_, ⟨Q2, R2, H3⟩, E3, S3, iso3⟩
  unfold replyPopSpecA
  rw [nd_bind_oneSc hU, nd_bind_oneSc hD]
  exact hF

private theorem replyRemoveAtHeadQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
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
  exact reply_pop_relQA (ar := ar) a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hncl

/-- Refine l4v `reply_remove` for a callee outside `inClassR` (blocked on its reply): `reply_remove_relA` without
`hpost`, the SC holder queued or not. -/
theorem reply_remove_relQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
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
        refine WP.spec_mono (replyRemoveAtHeadQA (ar := ar) a H P PE HE HS hc (hsc0 sc hc hh) ht hl cov
          hkt hkr hb hst hq (hlocal sc hc hh) hncl) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc rest, hu, hS, hE, hR, hi⟩
    | succ k =>
        refine WP.spec_mono (replyRemoveCutRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hc ht hk he cov
          hkt hkr hb hst hq) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        exact ⟨ha, σ', Function.update stack sc ((stack sc).take (k + 1)), hu, hS, hE, hR, hi⟩

/-- `reply_remove_relQA` with the new stacks contained in the old ones. -/
theorem reply_remove_relQA_sub {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ∧ (∀ c, ∀ q ∈ stack' c, q ∈ stack c) ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · refine WP.spec_mono (replyRemoveDetachedRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hr ht hd
      cov hkt hkr hb hst hq) ?_
    rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
    exact ⟨ha, σ', stack, hu, hS, hE, hR, hi, fun _ _ h => h⟩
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
        refine WP.spec_mono (replyRemoveAtHeadQA (ar := ar) a H P PE HE HS hc (hsc0 sc hc hh) ht hl cov
          hkt hkr hb hst hq (hlocal sc hc hh) hncl) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        refine ⟨ha, σ', Function.update stack sc rest, hu, hS, hE, hR, hi, fun c q hq => ?_⟩
        by_cases e : c = sc
        · subst e
          rw [Function.update_self] at hq
          rw [hl]; exact List.mem_cons_of_mem _ hq
        · rwa [Function.update_of_ne e] at hq
    | succ k =>
        refine WP.spec_mono (replyRemoveCutRefA (ar := ar) a ⟨Z.Q, Z.R, H⟩ P PE HE HS hc ht hk he cov
          hkt hkr hb hst hq) ?_
        rintro out ⟨ha, σ', hu, hS, hE, hR, hi⟩
        refine ⟨ha, σ', Function.update stack sc ((stack sc).take (k + 1)), hu, hS, hE, hR, hi, fun c q hq => ?_⟩
        by_cases e : c = sc
        · subst e
          rw [Function.update_self] at hq
          exact List.mem_of_mem_take hq
        · rwa [Function.update_of_ne e] at hq

end Store
end
end Fl4ProofsA64.P3.Endp
