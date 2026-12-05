/-
P3 (AArch64): the concrete write footprint of the whole reply removal.

`reply_remove_footA` takes the hypotheses of `reply_remove_relA` and states
`WritesIn` over `ReplyFootW`: the endpoint words, the MCS (SC and scheduler)
words, and the reply link words. The three arms (head pop, live-stack cut,
detached splice) each reuse the relational lemma that already reached the
state in which the next concrete step runs.
-/
import Fl4ProofsA64.P3.ReplyPopFootA
import Fl4ProofsA64.P3.ReplyRemoveKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem replyMaskFA (PE : EPlaced Z.T E R Bf) (r : U64)
    (hr : r ≠ 0#u64 → r ∈ R) : r &&& ~~~1#u64 = r := by
  apply mask1_of_even
  by_cases hz : r = 0#u64
  · subst r; decide
  · exact replyPointerEvenA PE (hr hz)

theorem nodeAt_cvtA {s s' : S} {B : U64 → Prop} (w : WritesIn st s s' B) {b o : U64}
    (h : b = L.nodeAt s' (L.cpu s') o) : b = L.nodeAt s (L.cpu s) o := by
  rw [h, nodeAt_of_ksb w.1, w.2.1]

theorem cutPopSpecFA {σ σ1 : State Unit} {p t r h : ObjRef} {l : List ObjRef} {o : Option ObjRef}
    (hh : l.head? = some h) (hne : h ≠ r)
    (hu : replyUnlinkSc (Z := Unit) p r σ = ({((), σ1)}, False)) :
    replyPopSpecA p t r l o σ = replyUnlinkTcb t r σ1 := by
  unfold replyPopSpecA
  rw [nd_bind_oneSc hu, hh]
  simp only [Fl4Spec.NonDet.when, show the (some h) = h from rfl, hne, false_and, ↓reduceIte]
  exact nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl) _

/-- A copy of the link-clear step: write zero into one reply's NEXT or PREV word. -/
def clearLinkFA (s : S) (next : Bool) (r : U64) : Result S :=
  if (r != 0#u64) = true then
    if next then obj.Reply.set_next st r s 0#u64 false else obj.Reply.set_prev st r s 0#u64
  else ok s

theorem clearLinkFootA (PE : EPlaced Z.T E R Bf) (s : S) (next : Bool) {r : U64}
    (hr : r ≠ 0#u64 → r ∈ R) :
    clearLinkFA (st := st) s next r ⦃ s' => WritesIn st s s' (RLinkW R) ⦄ := by
  by_cases h0 : r = 0#u64
  · unfold clearLinkFA
    rw [show (r != 0#u64) = false by simp [h0]]
    exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  · have hR := hr h0
    unfold clearLinkFA
    rw [show (r != 0#u64) = true by simpa using h0]
    cases next
    · rw [setPrevZeroEq]
      refine (WP.spec_ok _).2 ((writesIn_wr (replyPrevPlaceA (Z := Z) PE hR).1).mono fun b hb => ?_)
      exact ⟨r, hR, Or.inr hb⟩
    · rw [setNextZeroEq]
      refine (WP.spec_ok _).2 ((writesIn_wr (replyNextPlaceA (Z := Z) PE hR).1).mono fun b hb => ?_)
      exact ⟨r, hR, Or.inl hb⟩

/-- The splice prefix writes only reply link words. -/
theorem replySplicePrepareFootA (PE : EPlaced Z.T E R Bf) (s : S) {r nx pv : U64} (hr : r ∈ R)
    (hn : nx ≠ 0#u64 → nx ∈ R) (hp : pv ≠ 0#u64 → pv ∈ R) :
    replySplicePrepareA (st := st) s r nx pv ⦃ s' => WritesIn st s s' (RLinkW R) ⦄ := by
  have hr0 : r ≠ 0#u64 := fun e => (PE.rep r hr).2.1 (by rw [e]; rfl)
  show (do
    let s1 ← clearLinkFA (st := st) s false nx
    let s2 ← clearLinkFA (st := st) s1 true pv
    let s3 ← obj.Reply.set_prev st r s2 0#u64
    obj.Reply.set_next st r s3 0#u64 false) ⦃ s' => WritesIn st s s' (RLinkW R) ⦄
  refine WP.spec_bind (clearLinkFootA PE s false hn) ?_
  intro s1 w1
  refine WP.spec_bind (clearLinkFootA PE s1 true hp) ?_
  intro s2 w2
  rw [setPrevZeroEq, bind_ok, setNextZeroEq]
  refine (WP.spec_ok _).2 ?_
  have w3 := writesIn_wr (st := st) (s := s2) (v := 0#u64) (replyPrevPlaceA (Z := Z) PE hr).1
  have w4 := writesIn_wr (st := st) (s := L.wr s2 (rPrevA r) 0#u64) (v := 0#u64)
    (replyNextPlaceA (Z := Z) PE hr).1
  refine (((w1.trans w2).trans w3).trans w4).mono fun b hb => ?_
  rcases hb with ((h | h) | h) | h
  · exact h
  · exact h
  · exact ⟨r, hr, Or.inr h⟩
  · exact ⟨r, hr, Or.inl h⟩

/-- A splice arm: prefix link clears, then the unlink at the (possibly cut) spec state. -/
theorem replySpliceArmFootA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r t nx pv : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    (hn : nx ≠ 0#u64 → nx ∈ R) (hp : pv ≠ 0#u64 → pv ∈ R)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hst : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    (do
      let s1 ← replySplicePrepareA (st := st) s r nx pv
      let s2 ← ipc.reply_unlink st s1 r t
      ok (s2, a)) ⦃ out => WritesIn st s out.1 (fun b => RLinkW R b ∨ EWrite Z.T E R Bf b ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  refine WP.spec_bind (WP.spec_and (replySplicePrepareRefA H P PE HE hr hn hp)
    (replySplicePrepareFootA PE s hr hn hp)) ?_
  rintro s1 ⟨⟨H1, E1, -⟩, w1⟩
  refine WP.spec_bind (replyUnlinkFootA H1 P PE E1 ht hr hk hkr hst hq) ?_
  intro s2 w2
  refine (WP.spec_ok _).2 ?_
  refine (w1.trans w2).mono fun b hb => ?_
  rcases hb with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (nodeAt_cvtA w1 h))

theorem footW_of_arm {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {b : U64}
    (h : RLinkW R b ∨ EWrite Z.T E R Bf b ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :
    ReplyFootW (st := st) Z m σ s E R Bf b := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inr (schedAction_swrA H h)))

/-- Detached splice arm. -/
theorem replyRemoveDetachedFootA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T) (hd : ∀ sc ∈ Z.C, r ∉ stack sc)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hb : xr.replyTcb = some (specPtr t)) (cov : ScReplyCovA Z.C m σ (specPtr r)) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ', 
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  obtain ⟨hh, hn, hp⟩ := HS.detached r hr hd
  have hnR : L.mem s (rNextA r) ≠ 0#u64 → L.mem s (rNextA r) ∈ R := fun h => (hn h).1
  have hpR : L.mem s (rPrevA r) ≠ 0#u64 → L.mem s (rPrevA r) ∈ R := fun h => (hp h).1
  have en := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans
    (congrArg ok (replyMaskFA (Z := Z) PE _ hnR))
  have ep := (eq_of_spec_fd (obj.Reply.prev.spec (L := L) s r)).trans
    (congrArg ok (replyMaskFA (Z := Z) PE _ hpR))
  rw [replyRemoveSpliceProgramA (ar := ar) s a r t _ _ en ep hh]
  obtain ⟨σ2, hu, hkeep⟩ := replyUnlinkKeepA hkt hkr hb hst
  refine WP.spec_mono (replySpliceArmFootA a H P PE HE hr ht hnR hpR hkt hkr hst hq) ?_
  intro out w
  exact ⟨w.mono fun b hb' => footW_of_arm H hb', σ2,
    (replyRemoveNoneA hkr hb (HS.scWithReply_none hd cov)).trans hu, hkeep⟩

private theorem cutReadNextFA {s : S} {l : List U64} {sc : U64}
    (hW : ReplyStackWordsA (L.mem s) sc l) (hR : ∀ d ∈ l, d ∈ R) (PE : EPlaced Z.T E R Bf)
    {k : Nat} (hk : k + 1 < l.length) :
    obj.Reply.next st l[k + 1] s = ok l[k] ∧ headBit (L.mem s (rNextA l[k + 1])) = false := by
  have hraw : L.mem s (rNextA l[k + 1]) = l.getD k 0#u64 := (hW (k + 1) hk).2
  rw [List.getD_eq_getElem _ _ (by omega)] at hraw
  have he := replyPointerEvenA (Z := Z) PE (hR _ (List.getElem_mem (by omega : k < l.length)))
  exact ⟨(eq_of_spec_fd (obj.Reply.next.spec s _)).trans (by rw [hraw, mask1_of_even he]),
    by rw [hraw]; exact headBitEvenA he⟩

private theorem cutReadPrevFA {s : S} {l : List U64} {sc : U64}
    (hW : ReplyStackWordsA (L.mem s) sc l) (hR : ∀ d ∈ l, d ∈ R) (PE : EPlaced Z.T E R Bf)
    {k : Nat} (hk : k < l.length) :
    obj.Reply.prev st l[k] s = ok (l.getD (k + 1) 0#u64) ∧
      (l.getD (k + 1) 0#u64 ≠ 0#u64 → l.getD (k + 1) 0#u64 ∈ R) := by
  have hraw := (hW k hk).1
  have hpa : l.getD (k + 1) 0#u64 ≠ 0#u64 → l.getD (k + 1) 0#u64 ∈ R := by
    intro h
    by_cases hlt : k + 1 < l.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hR _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)] at h
      exact (h rfl).elim
  refine ⟨(eq_of_spec_fd (obj.Reply.prev.spec s _)).trans ?_, hpa⟩
  rw [hraw]
  by_cases h : l.getD (k + 1) 0#u64 = 0#u64
  · rw [h, zero_or_masked]
  · rw [mask1_of_even (replyPointerEvenA (Z := Z) PE (hpa h))]

/-- Cut arm. -/
theorem replyRemoveCutFootA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T)
    {k : Nat} (hk : k + 1 < (stack sc).length)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr (stack sc)[k + 1]) = some (.reply xr))
    (hst : xt.tcbState = .blockedOnReply (specPtr (stack sc)[k + 1]) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr (stack sc)[k + 1])) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hb : xr.replyTcb = some (specPtr t)) (cov : ScReplyCovA Z.C m σ (specPtr (stack sc)[k + 1])) :
    ipc.reply_remove st ar s a (stack sc)[k + 1] t ⦃ out =>
      WritesIn st s out.1 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr (stack sc)[k + 1]) σ = ({((), σ')}, False) ∧
        RemKeepA σ σ' ⦄ := by
  obtain ⟨⟨x, n, hx, hL⟩, hR, hnd, hW⟩ := HS.stackRel sc hc
  have hrM : (stack sc)[k + 1] ∈ stack sc := List.getElem_mem hk
  have hrR := hR _ hrM
  have hprevR : (stack sc)[k] ∈ R := hR _ (List.getElem_mem (by omega : k < (stack sc).length))
  have h0 : 0 < (stack sc).length := by omega
  have hHead : (stack sc).head? = some (stack sc)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  have hne : (stack sc)[0] ≠ (stack sc)[k + 1] := by
    intro e
    have j := (List.nodup_iff_injective_get.1 hnd) (a₁ := ⟨0, h0⟩) (a₂ := ⟨k + 1, hk⟩)
      (by simpa using e)
    exact Nat.ne_of_lt (Nat.zero_lt_succ k) (congrArg Fin.val j)
  have hrs : xr.replySc = none := by
    cases ho : xr.replySc with
    | none => rfl
    | some p =>
      obtain ⟨c, hc', _, hh⟩ := (HS.owner _ hrR xr hkr p).1 ho
      have e := HS.unique c hc' sc hc _ (List.mem_of_mem_head? hh) hrM
      subst c
      exact (hne (Option.some.inj (hHead.symm.trans hh))).elim
  have hh : x.scReplies.head? = some (specPtr (stack sc)[0]) := by rw [hL, List.head?_map, hHead]; rfl
  have hnePtr : specPtr (stack sc)[0] ≠ specPtr (stack sc)[k + 1] := fun e => hne (specPtr_inj e)
  obtain ⟨hU, HS1, F⟩ := reply_remove_cutA H hc hkr hrs hx hh hnePtr
  let σ1 := repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ specPtr (stack sc)[k + 1]))
  have hof q (he : q ≠ scNameA m sc) : σ1.kheap q = σ.kheap q := repStA_ne he
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by
    rw [hof _ (by intro e; rw [e, hx] at hkt; cases hkt)]
    exact hkt
  have kr1 : σ1.kheap (specPtr (stack sc)[k + 1]) = some (.reply xr) := by
    rw [hof _ (by intro e; rw [e, hx] at hkr; cases hkr)]
    exact hkr
  have hq1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨z0, hz0, _⟩ := HE.ep e he
    rw [hof _ (by intro e'; rw [e', hx] at hz0; cases hz0), hz0] at hz
    cases hz
    exact hq e he _ hz0
  have E1 := HE.frame PE (fun _ _ _ => rfl) (epFrameOfMcsA H.toSchedSRN P F rfl).2
  obtain ⟨en, eb⟩ := cutReadNextFA (Z := Z) hW hR PE hk
  obtain ⟨ep, hp⟩ := cutReadPrevFA (Z := Z) hW hR PE hk
  rw [replyRemoveSpliceProgramA (ar := ar) s a _ t _ _ en ep eb]
  have heq : replyRemove (Z := Unit) (specPtr t) (specPtr (stack sc)[k + 1]) σ =
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr (stack sc)[k + 1]) σ1 := by
    rw [replyRemoveSomeA hkr hb (HS.scWithReply_some hc hrM cov) hx hkt, cutPopSpecFA hh hnePtr hU]
  obtain ⟨σ2, hu, hkeep⟩ := replyUnlinkKeepA kt1 kr1 hb hst
  refine WP.spec_mono (replySpliceArmFootA a HS1 P PE E1 hrR ht (fun _ => hprevR) hp kt1 kr1 hst hq1) ?_
  intro out w
  exact ⟨w.mono fun b hb' => footW_of_arm H hb', σ2, heq.trans hu,
    (RemKeepA.of_repSt _ hx).trans hkeep⟩

/-- Head arm: the pop footprint. -/
theorem replyPopFootA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
  refine WP.spec_bind (WP.spec_and (replyPopDonateRefA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    local1 (fun σ2 hD => hpost σ2 (by rw [nd_bind_oneSc hU, hD])))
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

end Store
end
end Fl4ProofsA64.P3.Endp
