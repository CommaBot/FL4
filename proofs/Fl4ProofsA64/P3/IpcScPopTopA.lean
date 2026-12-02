/- P3 (AArch64): compose the head-pop prefix, SC return and TCB unlink. -/
import Fl4ProofsA64.P3.IpcScPopDonateA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

/-- The three spec steps of a pop, with the list and caller SC read before unbinding. -/
def replyPopSpecA (p t r : ObjRef) (l : List ObjRef) (callerSc : Option ObjRef) : SMonad Unit Unit := do
  replyUnlinkSc p r
  Fl4Spec.NonDet.when (the l.head? = r ∧ callerSc = none) (schedContextDonate p t)
  replyUnlinkTcb t r

private theorem popKeepsQueues {σ : State Unit} {p r : ObjRef} {x : SchedContext} {n : Nat} :
    (popStA σ p x n r).readyQueues = σ.readyQueues ∧
    (popStA σ p x n r).releaseQueue = σ.releaseQueue := by
  have keep (s : State Unit) (q : ObjRef) (o : Option ObjRef) :
      (rscA s q o).readyQueues = s.readyQueues ∧ (rscA s q o).releaseQueue = s.releaseQueue := by
    rw [rscA_fields]
    exact ⟨rfl, rfl⟩
  let rep := repStA σ p x n x.scReplies.tail
  let fixed := fixHdA rep p x.scReplies.tail
  have e : popStA σ p x n r = rscA fixed r none := rfl
  have frame : fixed.readyQueues = σ.readyQueues ∧ fixed.releaseQueue = σ.releaseQueue := by
    unfold fixed
    cases h : x.scReplies.tail with
    | nil => exact ⟨rfl, rfl⟩
    | cons d l => exact keep rep d (some p)
  rw [e]
  exact ⟨(keep fixed r none).1.trans frame.1, (keep fixed r none).2.trans frame.2⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem popLocalAfter {s s' : S} {σ : State Unit} {sc r t : U64} {x : SchedContext} {n : Nat}
    (H : SchedSRA st Z m κ s σ)
    (H' : SchedSRA st Z m κ s' (popStA σ (scNameA m sc) x n (specPtr r)))
    (hc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64)
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hv : ∀ f ∈ Z.T, L.mem s' (core.num.U64.wrapping_add f 3664#u64) =
      L.mem s (core.num.U64.wrapping_add f 3664#u64))
    (hs : ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t) :
    ReplyPopLocalA (st := st) (Z := Z) (m := m) s' (popStA σ (scNameA m sc) x n (specPtr r)) sc t := by
  obtain ⟨ni, mig, src⟩ := hs
  refine ⟨ni, by rw [H.aff_eq H' ht ht, H'.scCore sc hc, ← H.scCore sc hc]; exact mig, ?_⟩
  rcases src with unb | ⟨f, hf, fs, fon, vcpu, fq⟩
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
    obtain ⟨rq, rl⟩ := popKeepsQueues (σ := σ) (p := scNameA m sc) (r := specPtr r) (x := x) (n := n)
    exact Or.inr ⟨f, hf, hfs, by rw [H.aff_eq H' hf hf, H.cpu_eq H']; exact fon, (hv f hf).trans vcpu,
      by rw [rq]; exact fq.1, by rw [rl]; exact fq.2⟩

/-- Commit the pending PREV clear and unlink the TCB. -/
theorem finishPoppedReplyA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    (HS : ReplyStackRelA (PopLinkMemA (L.mem s) r) R Z.C σ (scNameA m) stack)
    (iso : ReplyIsolatedA (PopLinkMemA (L.mem s) r) Z.C stack r)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    (obj.Reply.set_prev st r s 0#u64 >>= fun s1 => ipc.reply_unlink st s1 r t) ⦃ s' => ∃ σ',
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧ ReplyIsolatedA (L.mem s') Z.C stack r ⦄ := by
  rw [setPrevZeroEq, Std.bind_tc_ok]
  have pa := replyPrevPlaceA (Z := Z) PE hr
  obtain ⟨H1, FE⟩ := writeLinkFrames (v := 0#u64) H P PE hr pa.1 (by omega) (by omega)
  have same (b : U64) (ha : Aligned b) :
      L.mem (L.wr s (rPrevA r) 0#u64) b = PopLinkMemA (L.mem s) r b := by
    rw [L.mem_wr _ _ _ _ pa.1 ha]
    unfold PopLinkMemA
    by_cases e : b = rPrevA r
    · subst b; simp
    · simp [e, Ne.symm e]
  have links : ∀ d ∈ R, L.mem (L.wr s (rPrevA r) 0#u64) (rNextA d) = PopLinkMemA (L.mem s) r (rNextA d) ∧
      L.mem (L.wr s (rPrevA r) 0#u64) (rPrevA d) = PopLinkMemA (L.mem s) r (rPrevA d) := fun d hd =>
    ⟨same _ (replyNextPlaceA (Z := Z) PE hd).1, same _ (replyPrevPlaceA (Z := Z) PE hd).1⟩
  exact unlinkReplyRelA H1 P PE (HE.frame PE FE (KView.refl _))
    (HS.frame links (fun _ _ y k hy => ⟨y, k, hy, rfl⟩) (fun _ _ y hy => ⟨y, hy, rfl⟩)) ht hr
    ⟨iso.1, (links r hr).1.trans iso.2.1, (links r hr).2.trans iso.2.2⟩ hk hkr hb hst hq

/-- The extracted pop split at the caller's SC test. -/
theorem reply_pop_programA (s : S) (a : A) (r t sc : U64)
    (hn : obj.Reply.next st r s = ok sc) :
    ipc.reply_pop st ar s a r t = (do
      let s1 ← replyPopPrepareA (st := st) s r
      let i ← obj.Tcb.sc st t s1
      let (s2, a2) ← if i = 0#u64 then schedcontext.donate st ar s1 a sc t else ok (s1, a)
      let s3 ← obj.Reply.set_prev st r s2 0#u64 >>= fun s3 => ipc.reply_unlink st s3 r t
      ok (s3, a2)) := by
  unfold replyPopPrepareA ipc.reply_pop
  rw [hn, bind_ok, bind_ok]
  simp only [Std.bind_tc_eq, Std.bind_assoc]

/-- Full head pop. Donation follows the single-core-view [S] scope. -/
theorem reply_pop_relA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
    (hpost : ∀ σ', ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr t)) :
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
  refine WP.spec_bind (replyPopDonateRefA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    (fun hn => popLocalAfter H H1 hc ht hsc0 hk v1 (hlocal hn)) (fun σ2 hD => hpost σ2 (by rw [nd_bind_oneSc hU, hD]))) ?_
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

end Store
end
end Fl4ProofsA64.P3.Endp
