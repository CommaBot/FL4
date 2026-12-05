/-
P3 (AArch64): the concrete write footprint of the head reply pop.

The pop writes the SC's reply word, the reply link words, the optional
donation's scheduler and SC words, and the final TCB unlink. Each step
uses the relational lemma the pop already proved to reach its state, so
the footprint holds under the same hypotheses as `reply_pop_relA`.
-/
import Fl4ProofsA64.P3.ReplyRemoveFootA
import Fl4ProofsA64.P3.IpcScPopTopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-- The reply link words (`NEXT` and `PREV`) of the tracked replies. -/
def RLinkW (R : Set U64) (b : U64) : Prop := ∃ q ∈ R, b = rNextA q ∨ b = rPrevA q

private theorem popKeepsQueuesFA {σ : State Unit} {p r : ObjRef} {x : SchedContext} {n : Nat} :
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

/-- The scheduler action word lies in the scheduler-word footprint. -/
theorem schedAction_swrA {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {b : U64}
    (h : b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) : SWrA (st := st) Z s b := by
  have hcpu : L.cpu s ∈ Z.Cs := H.sch.cpuCs
  have ho : layout.node.SCHED_ACTION.val < 4288 := by unfold layout.node.SCHED_ACTION; decide
  have := H.toSchedSRN.node_sks hcpu ho
  left
  rw [h]
  exact this

/-- All words a reply removal may write. -/
def ReplyFootW (Z : XSetsA) (m : McState) (σ : State Unit) (s : S) (E R : Set U64) (Bf : Set (U64 × Word))
    (b : U64) : Prop :=
  EWrite Z.T E R Bf b ∨ MWrA (st := st) Z m σ s b ∨ RLinkW R b

theorem popLocalAfterFA {s s' : S} {σ : State Unit} {sc r t : U64} {x : SchedContext} {n : Nat}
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
    obtain ⟨rq, rl⟩ := popKeepsQueuesFA (σ := σ) (p := scNameA m sc) (r := specPtr r) (x := x) (n := n)
    exact Or.inr ⟨f, hf, hfs, by rw [H.aff_eq H' hf hf, H.cpu_eq H']; exact fon, (hv f hf).trans vcpu,
      by rw [rq]; exact fq.1, by rw [rl]; exact fq.2⟩

/-- The prefix of the head pop writes the SC reply word and reply link words. -/
theorem replyPopPrepFootA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) :
    replyPopPrepareA (st := st) s r ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      SSzA σ (popStA σ (scNameA m sc) x n (specPtr r)) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ RLinkW R b) ⦄ := by
  obtain ⟨ra, nx, pv⟩ := replyHeadWordsA H PE HS hc hl
  obtain ⟨⟨x, n, hk, hL⟩, hm, hn, _⟩ := HS.stackRel sc hc
  have hr : r ∈ R := hm r (by simp [hl])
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
  rintro s1 ⟨z, k, hzk, hU, H1, w1, hsz⟩
  rw [hk] at hzk
  cases hzk
  have available : ∀ d ∈ rest, d ∈ R := fun d hd => hm d (by rw [hl]; exact List.mem_cons_of_mem _ hd)
  have na := replyNextPlaceA (Z := Z) PE hr
  by_cases hz0 : rest.headD 0#u64 = 0#u64
  · have hb : (rest.headD 0#u64 != 0#u64) = false := by rw [hz0]; exact bne_self_eq_false _
    simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [setNextZeroEq, WP.spec_ok]
    refine ⟨x, n, hk, hsz, ?_⟩
    refine (w1.trans (writesIn_wr na.1)).mono fun b hb => ?_
    rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, Or.inl h⟩
  · have hprev : rest.headD 0#u64 ∈ R := by
      cases rest with
      | nil => exact absurd rfl hz0
      | cons d tl => exact available d (by simp)
    have pa := replyNextPlaceA (Z := Z) PE hprev
    have hb : (rest.headD 0#u64 != 0#u64) = true := bne_iff_ne.mpr hz0
    simp only [hb, ↓reduceIte, setNextRawEq, bind_ok]
    rw [setNextZeroEq, WP.spec_ok]
    refine ⟨x, n, hk, hsz, ?_⟩
    refine ((w1.trans (writesIn_wr pa.1)).trans (writesIn_wr na.1)).mono fun b hb => ?_
    rcases hb with (h | h) | h
    · exact Or.inl h
    · exact Or.inr ⟨_, hprev, Or.inl h⟩
    · exact Or.inr ⟨r, hr, Or.inl h⟩

/-- The optional SC donation writes at most the SC and scheduler words. -/
theorem replyPopDonateFootA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (ht : t ∈ Z.T) {xt : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List ObjRef} (hh : l.head? = some (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ out =>
      WritesIn st s out.1 (MWrA (st := st) Z m σ s) ⦄ := by
  obtain ⟨y, hy, hsct⟩ := H.sch.tcb t ht
  rw [hk] at hy
  cases hy
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have hxt : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    obtain ⟨hni, hmig, hfrom⟩ := hlocal hxt
    rcases hfrom with hUnb | ⟨f, hf, hfs, hfon, hvc, hq⟩
    · refine WP.spec_mono (reply_pop_donUnbA H a hc ht hsc0 hUnb hni hmig hk hh) ?_
      rintro out ⟨-, σ', -, -, F⟩
      exact F.wr
    · have hstall := stall_keepA (ar := ar) a (PE.tcb f hf) hfon hvc (WritesIn.refl (st := st) s (fun _ => False))
        (fun h => h) (fun h => h)
      refine WP.spec_mono (reply_pop_donFromA H (popStateWords HE) a hc hsc0 hf hfs ht hfon hq.1 hq.2 hstall
        hmig hni hk hh) ?_
      rintro out ⟨-, σ', Q', -, -, F⟩
      exact F.wr
  · rw [if_neg h0]
    exact (WP.spec_ok _).2 (WritesIn.refl _ _)

/-- The final PREV clear and unlink write the reply words, the state word and the action word. -/
theorem finishPoppedFootA {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hst : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    (obj.Reply.set_prev st r s 0#u64 >>= fun s1 => ipc.reply_unlink st s1 r t) ⦃ s' =>
      WritesIn st s s' (fun b => EWrite Z.T E R Bf b ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ b = rPrevA r) ⦄ := by
  rw [setPrevZeroEq, Std.bind_tc_ok]
  have pa := replyPrevPlaceA (Z := Z) PE hr
  obtain ⟨H1, FE⟩ := writeLinkFrames (v := 0#u64) H P PE hr pa.1 (by omega) (by omega)
  have wp : WritesIn st s (L.wr s (rPrevA r) 0#u64) (· = rPrevA r) := writesIn_wr pa.1
  refine WP.spec_mono (replyUnlinkFootA H1 P PE (HE.frame PE FE (KView.refl _)) ht hr hk hkr hst hq) ?_
  intro s' w
  refine (wp.trans w).mono fun b hb => ?_
  rcases hb with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · right; left
    rw [h, nodeAt_of_ksb wp.1, wp.2.1]

end Store
end
end Fl4ProofsA64.P3.Endp
