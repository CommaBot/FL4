/-
P3 (AArch64, delete hooks W3 Reply): **the write footprint of `reply_remove` with the SC holder queued or not**
(`reply_remove_footQA`) and a **precise** write set `RemWrA` (`ReplyFootW` lists the buffer and TCB field words,
too coarse for the delete loop's record): `reply_remove_footA`'s arms with `ReplyPopLocalQA` and no `hpost`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyRemoveQA
import Fl4ProofsA64.P3.ReplyRemoveAllFootA
import Fl4ProofsA64.P3.CancelIpcFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The words `reply_remove` writes, precisely: reply links, the reply's `TCB` word, the caller's state word and the
scheduler words. -/
def RemWrA (Z : XSetsA) (m : McState) (σ : State Unit) (s : S) (R : Set U64) (r t b : U64) : Prop :=
  RLinkW R b ∨ b = rTcbA r ∨ b = stA t ∨ MWrA (st := st) Z m σ s b

theorem actAlignedA {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) :
    Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :=
  nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION])

/-- `reply_unlink`'s three words. -/
theorem replyUnlinkPreciseA (s : S) {r t : U64} (hra : Aligned (rTcbA r)) (hst : Aligned (stA t))
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    ipc.reply_unlink st s r t ⦃ s' => WritesIn st s s'
      (fun b => b = rTcbA r ∨ b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  unfold ipc.reply_unlink
  refine WP.spec_bind (obj.Reply.set_tcb.spec s r 0#u64) ?_
  intro s1 hs1
  rw [hs1]
  have w1 : WritesIn st s (L.wr s (rTcbA r) 0#u64) (· = rTcbA r) := writesIn_wr hra
  have hA : L.nodeAt (L.wr s (rTcbA r) 0#u64) (L.cpu (L.wr s (rTcbA r) 0#u64)) layout.node.SCHED_ACTION =
      L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by rw [nodeAt_of_ksb w1.1, w1.2.1]
  refine WP.spec_mono (sts_footA _ t sched.TS_INACTIVE hst (by rw [hA]; exact hAct)) ?_
  intro s2 w2
  refine (w1.trans w2).mono fun b h => ?_
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.trans hA))

theorem remW_of_arm {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {r t b : U64}
    (h : RLinkW R b ∨ b = rTcbA r ∨ b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) :
    RemWrA (st := st) Z m σ s R r t b := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (schedAction_swrA H h))))

theorem replySpliceArmPreciseA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r t nx pv : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    (hn : nx ≠ 0#u64 → nx ∈ R) (hp : pv ≠ 0#u64 → pv ∈ R) :
    (do
      let s1 ← replySplicePrepareA (st := st) s r nx pv
      let s2 ← ipc.reply_unlink st s1 r t
      ok (s2, a)) ⦃ out => WritesIn st s out.1 (fun b => RLinkW R b ∨ b = rTcbA r ∨ b = stA t ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  refine WP.spec_bind (replySplicePrepareFootA PE s hr hn hp) ?_
  intro s1 w1
  have hA : L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb w1.1, w1.2.1]
  refine WP.spec_bind (replyUnlinkPreciseA s1 (a_rtcb PE hr).1 (a_st (PE.tcb t ht)).1
    (by rw [hA]; exact actAlignedA H)) ?_
  intro s2 w2
  refine (WP.spec_ok _).2 ((w1.trans w2).mono fun b hb => ?_)
  rcases hb with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h.trans hA)))

theorem finishPoppedPreciseA {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T) :
    (obj.Reply.set_prev st r s 0#u64 >>= fun s1 => ipc.reply_unlink st s1 r t) ⦃ s' =>
      WritesIn st s s' (fun b => b = rPrevA r ∨ b = rTcbA r ∨ b = stA t ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  rw [setPrevZeroEq, Std.bind_tc_ok]
  have pa := replyPrevPlaceA (Z := Z) PE hr
  have wp : WritesIn st s (L.wr s (rPrevA r) 0#u64) (· = rPrevA r) := writesIn_wr pa.1
  have hA : L.nodeAt (L.wr s (rPrevA r) 0#u64) (L.cpu (L.wr s (rPrevA r) 0#u64)) layout.node.SCHED_ACTION =
      L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by rw [nodeAt_of_ksb wp.1, wp.2.1]
  refine WP.spec_mono (replyUnlinkPreciseA _ (a_rtcb PE hr).1 (a_st (PE.tcb t ht)).1
    (by rw [hA]; exact actAlignedA H)) ?_
  intro s' w
  refine (wp.trans w).mono fun b hb => ?_
  rcases hb with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h.trans hA)))

/-- Detached splice arm. -/
theorem replyRemoveDetachedPreciseA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
      WritesIn st s out.1 (RemWrA (st := st) Z m σ s R r t) ∧ ∃ σ', 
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
  refine WP.spec_mono (replySpliceArmPreciseA a H P PE HE hr ht hnR hpR) ?_
  intro out w
  exact ⟨w.mono fun b hb' => remW_of_arm H hb', σ2,
    (replyRemoveNoneA hkr hb (HS.scWithReply_none hd cov)).trans hu, hkeep⟩

private theorem cutReadNextPA {s : S} {l : List U64} {sc : U64}
    (hW : ReplyStackWordsA (L.mem s) sc l) (hR : ∀ d ∈ l, d ∈ R) (PE : EPlaced Z.T E R Bf)
    {k : Nat} (hk : k + 1 < l.length) :
    obj.Reply.next st l[k + 1] s = ok l[k] ∧ headBit (L.mem s (rNextA l[k + 1])) = false := by
  have hraw : L.mem s (rNextA l[k + 1]) = l.getD k 0#u64 := (hW (k + 1) hk).2
  rw [List.getD_eq_getElem _ _ (by omega)] at hraw
  have he := replyPointerEvenA (Z := Z) PE (hR _ (List.getElem_mem (by omega : k < l.length)))
  exact ⟨(eq_of_spec_fd (obj.Reply.next.spec s _)).trans (by rw [hraw, mask1_of_even he]),
    by rw [hraw]; exact headBitEvenA he⟩

private theorem cutReadPrevPA {s : S} {l : List U64} {sc : U64}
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
theorem replyRemoveCutPreciseA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
      WritesIn st s out.1 (RemWrA (st := st) Z m σ s R (stack sc)[k + 1] t) ∧ ∃ σ',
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
  obtain ⟨en, eb⟩ := cutReadNextPA (Z := Z) hW hR PE hk
  obtain ⟨ep, hp⟩ := cutReadPrevPA (Z := Z) hW hR PE hk
  rw [replyRemoveSpliceProgramA (ar := ar) s a _ t _ _ en ep eb]
  have heq : replyRemove (Z := Unit) (specPtr t) (specPtr (stack sc)[k + 1]) σ =
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr (stack sc)[k + 1]) σ1 := by
    rw [replyRemoveSomeA hkr hb (HS.scWithReply_some hc hrM cov) hx hkt, cutPopSpecFA hh hnePtr hU]
  obtain ⟨σ2, hu, hkeep⟩ := replyUnlinkKeepA kt1 kr1 hb hst
  refine WP.spec_mono (replySpliceArmPreciseA a HS1 P PE E1 hrR ht (fun _ => hprevR) hp) ?_
  intro out w
  refine ⟨w.mono fun b hb' => ?_, σ2, heq.trans hu,
    (RemKeepA.of_repSt _ hx).trans hkeep⟩
  rcases hb' with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · -- the action word of the state the splice starts from
    exact Or.inr (Or.inr (Or.inr (Or.inr (schedAction_swrA H h))))

/-- The donation's writes, the holder queued or not: the scheduler words. -/
theorem replyPopDonateFootQA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {r sc t : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (ht : t ∈ Z.T) {xt : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List ObjRef} (hh : l.head? = some (specPtr r))
    (hlocal : xt.tcbSchedContext = none → ReplyPopDonQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ out =>
      WritesIn st s out.1 (MWrA (st := st) Z m σ s) ⦄ := by
  obtain ⟨y, hy, hsct⟩ := H.sch.tcb t ht
  rw [hk] at hy
  cases hy
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have hxt : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    obtain ⟨hni, hmig, hfrom⟩ := hlocal hxt
    rcases hfrom with hUnb | ⟨f, hf, hfs, hfon, hstall⟩
    · refine WP.spec_mono (reply_pop_donUnbA H a hc ht hsc0 hUnb hni hmig hk hh) ?_
      rintro out ⟨-, σ', -, -, F⟩
      exact F.wr
    · refine WP.spec_mono (reply_pop_donFromQA H (popStateWords HE) a hc hsc0 hf hfs ht hfon hstall
        hmig hni hk hh) ?_
      rintro out ⟨-, σ', Q', R', -, -, F, -⟩
      exact F.wr
  · rw [if_neg h0, WP.spec_ok]
    exact WritesIn.refl _ _

theorem reply_pop_footQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
    ipc.reply_pop st ar s a r t ⦃ out =>
      WritesIn st s out.1 (RemWrA (st := st) Z m σ s R r t) ∧ ∃ σ',
        replyPopSpecA (scNameA m sc) (specPtr t) (specPtr r) ((stack sc).map specPtr) xt.tcbSchedContext σ =
          ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  have hr := (HS.stackRel sc hc).2.1 r (by simp [hl])
  have nx : obj.Reply.next st r s = ok sc :=
    eq_of_spec_fd (WP.spec_mono (obj.Reply.next.spec s r) fun _ h => h.trans (replyHeadWordsA H PE HS hc hl).2.1)
  rw [reply_pop_programA (ar := ar) s a r t sc nx]
  obtain ⟨s1, hrun, x, n, hk, hU, H1, E1, S1, iso1, v1⟩ := spec_existsA (replyPopPrepareRefA H P PE HE HS hc hl)
  obtain ⟨s1', hrun', x', n', hk', hsz, w1⟩ := spec_existsA (replyPopPrepFootA (st := st) H PE HE HS hc hl)
  rw [hrun] at hrun'
  cases ok_inj_ff hrun'
  rw [hrun, bind_ok]
  rw [hk] at hk'
  cases hk'
  let σ1 := popStA σ (scNameA m sc) x n (specPtr r)
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := popStA_keepsTcb hk hkt
  have h1 : ((stack sc).map specPtr).head? = some (specPtr r) := by rw [hl]; rfl
  have local1 : xt.tcbSchedContext = none → ReplyPopDonQA (st := st) (ar := ar) (Z := Z) (m := m) a s1 σ1 sc t :=
    fun hn => popDonAfterQA a H H1 hc ht hsc0 hk hrun (hlocal hn)
  refine WP.spec_bind (obj.Tcb.sc.spec s1 t) ?_
  rintro i rfl
  refine WP.spec_bind (WP.spec_and (replyPopDonateQA (ar := ar) a H1 P PE E1 S1 iso1 hc hsc0 ht hr kt1 h1
    local1 hncl) (replyPopDonateFootQA (ar := ar) a H1 PE E1 hc hsc0 ht kt1 h1 local1)) ?_
  rintro ⟨s2, a2⟩ ⟨⟨ha, σ2, Q2, R2, hD, H2, E2, S2, iso2, keep⟩, w2⟩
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
    (finishPoppedPreciseA H2 PE hr ht)) ?_
  rintro s3 ⟨⟨σ3, hF, -⟩, w3⟩
  have w12 := w1.trans (w2.mono fun _ h => h)
  have w123 := w12.trans w3
  refine (WP.spec_ok _).2 ⟨?_, σ3, ?_, ?_⟩
  · refine w123.mono fun b hb => ?_
    rcases hb with ((h | h) | h) | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hsz w1.1 h)))
    · exact Or.inl ⟨r, hr, Or.inr h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (schedAction_swrA H (nodeAt_cvtA w12 h)))))
  · unfold replyPopSpecA
    rw [nd_bind_oneSc hU, nd_bind_oneSc hD]
    exact hF
  · have eU := unlinkTcbSpecFA kt2 kr2 (yr.trans hb) hst2
    have e3 := det_outA hF eU
    rw [e3]
    exact ((RemKeepA.of_popSt hk).trans (RemKeepA.of_skeep keep hmem2)).trans (RemKeepA.of_unlink kt2 kr2)

/-- Head arm: `reply_remove` is `reply_pop` when the NEXT word's head bit is set. -/
theorem replyRemoveHeadFootQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
    (hlocal : xt.tcbSchedContext = none → ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (RemWrA (st := st) Z m σ s R r t) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  obtain ⟨rwNext, decNext, _⟩ := replyHeadWordsA H PE HS hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s r)).trans (congrArg ok decNext)
  have hh := nx_head1 (L.mem s (rNextA r))
  rw [decNext, ← rwNext] at hh
  rw [replyRemoveHeadProgramA (ar := ar) s a r t sc nx hsc0 hh]
  obtain ⟨⟨x, n, hk, hL⟩, _⟩ := HS.stackRel sc hc
  have hm : r ∈ stack sc := by simp [hl]
  have hSome := replyRemoveSomeA hkr hb (HS.scWithReply_some hc hm cov) hk hkt
  refine WP.spec_mono (reply_pop_footQA a H P PE HE HS hc hsc0 ht hl hkt hkr hb hst hq hlocal hncl) ?_
  rintro out ⟨w, σ', hpop, hkeep⟩
  refine ⟨w, σ', ?_, hkeep⟩
  rw [hSome, hL]
  exact hpop

/-- **`reply_remove` writes only `ReplyFootW`.** Same hypotheses as `reply_remove_relA`. -/
theorem reply_remove_footQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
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
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (hncl : ¬ inClassRSc xt.tcbState xt.tcbFault) :
    ipc.reply_remove st ar s a r t ⦃ out =>
      WritesIn st s out.1 (RemWrA (st := st) Z m σ s R r t) ∧ ∃ σ',
        replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧ RemKeepA σ σ' ⦄ := by
  classical
  by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
  · exact replyRemoveDetachedPreciseA a H P PE HE HS hr ht hd hkt hkr hst hq hb cov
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
        exact replyRemoveHeadFootQA a H P PE HE HS hc (hsc0 sc hc hh) ht hl hkt hkr hb hst hq cov
          (hlocal sc hc hh) hncl
    | succ k =>
        subst he
        exact replyRemoveCutPreciseA a H P PE HE HS hc ht hk hkt hkr hst hq hb cov

end Store
end
end Fl4ProofsA64.P3.Endp
