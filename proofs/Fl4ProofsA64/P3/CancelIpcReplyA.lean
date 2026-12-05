/-
P3 (AArch64): the `BlockedOnReply` arm of `cancel_ipc` refines l4v `cancel_ipc`
(`reply_remove_tcb`).

Rust clears the fault, then `reply_remove_tcb`: at the head of its SC's stack it clears the
SC's reply word; below the head it clears the neighbouring links; in both cases it clears the
removed reply's links and unlinks it (`reply_unlink`).

**`cancel_ipc_replyA`** gives the spec outcome, `NtfnStateRel`, `IpcSchedRelA`,
`EpStateRel`, `ReplyStackRelA` with the stack cut at the reply, `ReplyIsolatedA`, the write
footprint `CancelReplyWA` and the spec frame `CancelKeepA`.

Premises on the caller side: the reply the thread is blocked on is tracked (`r ∈ R`), points
back to it, and the SCs holding it are covered (`ScReplyCovA`); the tracked SCs are nonnull.

No named premise.
-/
import Fl4ProofsA64.P3.CancelIpcReplyProgA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-! ## The relational arm -/

/-- What the `BlockedOnReply` arm writes (module docstring). -/
def CancelReplyWA (N T C E R : Set U64) (Bf : Set (U64 × Word)) (ab : U64) (b : U64) : Prop :=
  CancelWA N T E R Bf ab b ∨ RLinkW R b ∨ ∃ sc ∈ C, b = scReplyA sc

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The final `reply_unlink` of the arm: every relation, from the state with the links cleared. -/
theorem replyUnlinkEndA (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {stack : U64 → List U64}
    (H : SchedSRA st { Z with Q := Q, R := RR } m κ s σ)
    (RN : NtfnStateRel N Z.T (L.mem s) σ) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R)
    (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (hst : x.tcbState = .blockedOnReply (specPtr r))
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    ipc.reply_unlink st s r t ⦃ s' => ∃ σ',
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      NtfnStateRel N Z.T (L.mem s') σ' ∧ IpcSchedRelA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧ ReplyIsolatedA (L.mem s') Z.C stack r ∧
      WritesIn st s s' (CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ∧
      CancelKeepA σ σ' ∧ (∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ⦄ := by
  have hblk : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rw [hst]; exact ⟨rfl, by simp⟩
  have hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue :=
    not_queued_codeA HE ht hk (by rw [hst]; simp [tsCode])
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, hk] at hkr; cases hkr
  have hSR : IpcSchedRelA st Z m κ s σ := ⟨Q, RR, H⟩
  have hN := reply_unlink_relI hSched hOE hP hSR RN HE (WritesIn.refl _ _) (EpStep.refl _) ht hk hk
    (OnlyT.refl _ _) hblk hq (by rw [hst]; simp [tsCode]) hr hkr
  have hU := unlinkReplyRelA H P hP.e HE HS ht hr hi hk hkr hback (Or.inl hst) hq
  have hW := replyUnlinkFootA H P hP.e HE ht hr hk hkr (Or.inl hst) hq
  refine WP.spec_mono (WP.spec_and hN (WP.spec_and hU hW)) ?_
  rintro s' ⟨⟨hN', hE', hS'⟩, ⟨σ', hu, H', HE', HS', hi'⟩, hw⟩
  have hfree : replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr r) σ =
      ({((), stsAct (updK (updK σ (specPtr r) (.reply { xr with replyTcb := none })) (specPtr t)
        (.tcb { x with tcbState := .inactive })) (specPtr t))}, False) := by
    have hkt' : (updK σ (specPtr r) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x) := by
      rw [updK_kheap, Function.update_of_ne hrt.symm, hk]
    unfold replyUnlinkTcb
    rw [nd_bind_one (getReply_eq hkr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hk),
      nd_bind_one (assert_true (Or.inl hst) σ), nd_bind_one (setReplyTcb_eq none hkr)]
    exact setThreadState_eq .inactive hkt'
  have hσ : σ' = stsAct (updK (updK σ (specPtr r) (.reply { xr with replyTcb := none })) (specPtr t)
        (.tcb { x with tcbState := .inactive })) (specPtr t) :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hu.symm.trans hfree)))
  subst hσ
  refine ⟨_, hu, hN', hS', hE', HS', hi', ?_, ?_,
    ⟨{ x with tcbState := .inactive }, by rw [stsAct_kheap, updK_kheap, Function.update_self], rfl⟩⟩
  · refine hw.mono fun b hb => ?_
    rcases hb with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inr h))
  · refine ((CancelKeepA.updIpc (o' := .reply { xr with replyTcb := none }) hkr (Or.inr (Or.inr ⟨xr, rfl⟩))
      ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩).trans (CancelKeepA.updTcb (x := x)
        (y := { x with tcbState := .inactive }) ?_ (by cases x; rfl))).trans (CancelKeepA.stsAct _ _)
    rw [updK_kheap, Function.update_of_ne hrt.symm, hk]

/-- What an arm of `reply_remove_tcb` establishes, from the state after the fault clear. -/
def ReplyArmPostA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (N E R : Set U64) (Bf : Set (U64 × Word)) (ab : U64) (s1 : S) (σ1 : State Unit) (t r : U64)
    (s2 : S) : Prop :=
  ∃ σ' stack', replyRemoveTcb (Z := Unit) (specPtr t) (specPtr r) σ1 = ({((), σ')}, False) ∧
    NtfnStateRel N Z.T (L.mem s2) σ' ∧ IpcSchedRelA st Z m κ s2 σ' ∧
    EpStateRel Z.T E R Bf (L.mem s2) σ' ∧ ReplyStackRelA (L.mem s2) R Z.C σ' (scNameA m) stack' ∧
    ReplyIsolatedA (L.mem s2) Z.C stack' r ∧
    WritesIn st s1 s2 (CancelReplyWA N Z.T Z.C E R Bf ab) ∧ CancelKeepA σ1 σ' ∧
    ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive

/-- A link-word write keeps the notification relation. -/
theorem ntfnLinkKeepA (hP : IPlacedA N Z.T E R Bf) {s2 s3 : S} {σ2 : State Unit}
    (h : NtfnStateRel N Z.T (L.mem s2) σ2) (w : WritesIn st s2 s3 (RLinkW R)) :
    NtfnStateRel N Z.T (L.mem s3) σ2 := by
  refine h.frame hP.n (fun b hb hf => w.mem_eq hb fun ⟨q, hq, e⟩ => ?_)
    ⟨fun _ _ h => h, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩⟩
  have n := replyNextPlaceA (Z := Z) hP.e hq
  have p := replyPrevPlaceA (Z := Z) hP.e hq
  refine replyWordOffNFootA hP hq (b := b) ?_ ?_ hf <;> rcases e with rfl | rfl <;> omega

set_option maxHeartbeats 1000000 in
/-- The detached arm: the reply is in no SC's stack. -/
theorem replyArmDetachedA
    (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf)
    {s1 : S} {σ1 : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {stack : U64 → List U64}
    (H1' : SchedSRA st { Z with Q := Q, R := RR } m κ s1 σ1)
    (RN1 : NtfnStateRel N Z.T (L.mem s1) σ1) (HE1 : EpStateRel Z.T E R Bf (L.mem s1) σ1)
    (HS1 : ReplyStackRelA (L.mem s1) R Z.C σ1 (scNameA m) stack)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R) {x1 : Tcb} {xr : Reply}
    (kt1 : σ1.kheap (specPtr t) = some (.tcb x1)) (hst1 : x1.tcbState = .blockedOnReply (specPtr r))
    (kr1 : σ1.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (cov1 : ScReplyCovA Z.C m σ1 (specPtr r))
    (hrobj : obj.Tcb.reply_obj st t s1 = ok r)
    (hAct : Aligned (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION))
    (hd : ∀ sc ∈ Z.C, r ∉ stack sc) :
    ipc.reply_remove_tcb st s1 t ⦃ s2 => ReplyArmPostA st Z m κ N E R Bf
      (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) s1 σ1 t r s2 ⦄ := by
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, kt1] at kr1; cases kr1
  obtain ⟨hh, hn, hp⟩ := HS1.detached r hr hd
  have hnR : L.mem s1 (rNextA r) ≠ 0#u64 → L.mem s1 (rNextA r) ∈ R := fun h => (hn h).1
  have hpR : L.mem s1 (rPrevA r) ≠ 0#u64 → L.mem s1 (rPrevA r) ∈ R := fun h => (hp h).1
  have en := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s1 r)).trans
    (congrArg ok (replyMaskFA (Z := Z) hPE _ hnR))
  have ep := (eq_of_spec_fd (obj.Reply.prev.spec (L := L) s1 r)).trans
    (congrArg ok (replyMaskFA (Z := Z) hPE _ hpR))
  rw [replyRemoveTcbSpliceProgramA s1 t r _ _ hrobj en ep (fun _ => hh)]
  refine WP.spec_bind (WP.spec_and (replySplicePrepareRefA H1' P hPE HE1 hr hnR hpR)
    (replySplicePrepareFootA (Z := Z) hPE s1 hr hnR hpR)) ?_
  rintro s2 ⟨⟨H2, E2, mP, mN, mPn, mNp, mPr, mNr⟩, w2⟩
  obtain ⟨S2, i2⟩ := HS1.detachedSplice (fun _ hd => replyPointerNonzeroA (Z := Z) hPE hd) hr hd
    mP mN mPn mNp mPr mNr
  have hA2 : L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb w2.1, w2.2.1]
  refine WP.spec_mono (replyUnlinkEndA hSched hOE hP P H2 (ntfnLinkKeepA hP RN1 w2) E2 S2 ht hr i2 kt1 kr1
    hback hst1 (by rw [hA2]; exact hAct)) ?_
  rintro s3 ⟨σ3, hu, N3, I3, E3, S3, i3, w3, K3, hin⟩
  rw [hA2] at w3
  refine ⟨σ3, stack, ?_, N3, I3, E3, S3, i3, ?_, K3, hin⟩
  · rw [replyRemoveTcb_noneA kt1 hst1 (HS1.scWithReply_none hd cov1)]; exact hu
  exact ((WritesIn.mono w2
    fun b hb => (Or.inr (Or.inl hb) : CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) b)).trans w3).mono fun b hb => hb.elim id id

set_option maxHeartbeats 1000000 in
/-- The head arm: the reply heads its SC's stack. -/
theorem replyArmHeadA
    (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf)
    {s1 : S} {σ1 : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {stack : U64 → List U64}
    (H1' : SchedSRA st { Z with Q := Q, R := RR } m κ s1 σ1)
    (RN1 : NtfnStateRel N Z.T (L.mem s1) σ1) (HE1 : EpStateRel Z.T E R Bf (L.mem s1) σ1)
    (HS1 : ReplyStackRelA (L.mem s1) R Z.C σ1 (scNameA m) stack)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R) {x1 : Tcb} {xr : Reply}
    (kt1 : σ1.kheap (specPtr t) = some (.tcb x1)) (hst1 : x1.tcbState = .blockedOnReply (specPtr r))
    (kr1 : σ1.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (cov1 : ScReplyCovA Z.C m σ1 (specPtr r))
    (hrobj : obj.Tcb.reply_obj st t s1 = ok r)
    (hAct : Aligned (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION))
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) {sc : U64} (hc : sc ∈ Z.C) {rest : List U64} (hl : stack sc = r :: rest) :
    ipc.reply_remove_tcb st s1 t ⦃ s2 => ReplyArmPostA st Z m κ N E R Bf
      (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) s1 σ1 t r s2 ⦄ := by
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, kt1] at kr1; cases kr1
  have hm : r ∈ stack sc := by rw [hl]; simp
  have hh0 : (stack sc).head? = some r := by rw [hl]; rfl
  obtain ⟨⟨y, n, hy, hL⟩, hR, hnd, hW⟩ := HS1.stackRel sc hc
  have hsf := HS1.scWithReply_some hc hm cov1
  have kt1ne : specPtr t ≠ scNameA m sc := fun e => by rw [e, hy] at kt1; cases kt1
  have kr1ne : specPtr r ≠ scNameA m sc := fun e => by rw [e, hy] at kr1; cases kr1
  obtain ⟨rwNext, decNext, decPrev⟩ := replyHeadWordsA H1' hPE HS1 hc hl
  have nx := (eq_of_spec_fd (obj.Reply.next.spec (L := L) s1 r)).trans (congrArg ok decNext)
  have hhb := nx_head1 (L.mem s1 (rNextA r))
  rw [decNext, ← rwNext] at hhb
  have hprev : L.mem s1 (rPrevA r) = rest.headD 0#u64 := by
    have hv := (hW 0 (by rw [hl]; simp)).1
    simp only [hl, List.getElem_cons_zero] at hv
    rw [hv]
    cases rest <;> rfl
  have hpR : L.mem s1 (rPrevA r) ≠ 0#u64 → L.mem s1 (rPrevA r) ∈ R := by
    rw [hprev]
    cases rest with
    | nil => intro h; exact absurd rfl h
    | cons d l => intro _; exact hR d (by rw [hl]; simp)
  have ep := (eq_of_spec_fd (obj.Reply.prev.spec (L := L) s1 r)).trans
    (congrArg ok (replyMaskFA (Z := Z) hPE _ hpR))
  have hsc0 := hC0 sc hc
  rw [replyRemoveTcbHeadProgramA s1 t r sc _ hrobj nx ep hsc0 hhb]
  have hhd : ∀ y' k', σ1.kheap (scNameA m sc) = some (.schedContext y' k') →
      y'.scReplies.head? = some (specPtr r) := by
    intro y' k' h
    rw [hy] at h
    cases h
    rw [hL, hl]
    rfl
  have hrsc : xr.replySc = some (scNameA m sc) := (HS1.owner r hr xr kr1 _).2 ⟨sc, hc, rfl, hh0⟩
  have hpl : Aligned (scReplyA sc) := by
    obtain ⟨y', k', -, hx'⟩ := H1'.scr.sc sc hc
    have v : (scReplyA sc).val = sc.val + 32 := by
      unfold scReplyA
      rw [sc_word_val hx'.pl (by unfold Fl4SpecA64.minSchedContextBits; omega) (by simp [layout.sc.REPLY])]
      simp [layout.sc.REPLY]
    have h8 : sc.val % 8 = 0 := by
      have hb : 8 ∣ 2 ^ (k' + Fl4SpecA64.minSchedContextBits) :=
        (show 8 ∣ 2 ^ 3 by decide).trans (pow_dvd_pow 2 (by unfold Fl4SpecA64.minSchedContextBits; omega))
      exact Nat.mod_eq_zero_of_dvd (hb.trans (Nat.dvd_of_mod_eq_zero hx'.pl.align))
    unfold Aligned
    rw [v]
    omega
  have hSet : obj.Sc.set_reply st sc s1 0#u64 ⦃ s2 => s2 = L.wr s1 (scReplyA sc) 0#u64 ⦄ :=
    obj.Sc.set_reply.spec s1 sc 0#u64
  refine WP.spec_bind (WP.spec_and (reply_remove_tcb_scA H1' hc kr1 hhd) hSet) ?_
  rintro s2 ⟨⟨y', k', hy', hu, H2, wm, -⟩, hs2⟩
  rw [hy] at hy'
  cases hy'
  have wsc : WritesIn st s1 s2 (· = scReplyA sc) := by rw [hs2]; exact writesIn_wr hpl
  set σa := repStA σ1 (scNameA m sc) y n [] with hσa
  set σm := rscA σa (specPtr r) none with hσm
  have kra : σa.kheap (specPtr r) = some (.reply xr) := by rw [hσa, repStA_ne kr1ne]; exact kr1
  have hm1 : σm = updK σa (specPtr r) (.reply { xr with replySc := none }) := by
    rw [hσm, rscA_of kra]; rfl
  have ktm : σm.kheap (specPtr t) = some (.tcb x1) := by
    rw [hm1, updK_kheap, Function.update_of_ne hrt.symm, hσa, repStA_ne kt1ne]; exact kt1
  have krm : σm.kheap (specPtr r) = some (.reply { xr with replySc := none }) := by
    rw [hm1, updK_kheap, Function.update_self]
  have Ka : CancelKeepA σ1 σa := CancelKeepA.updSc hy []
  have Km : CancelKeepA σa σm := by
    rw [hm1]
    exact CancelKeepA.updIpc kra (Or.inr (Or.inr ⟨xr, rfl⟩)) ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  have N2 : NtfnStateRel N Z.T (L.mem s2) σm := by
    refine RN1.frame hP.n (fun b hb hf => ?_) ?_
    · exact wm.mem_eq hb fun h => notifFootOffMWrA H1'.toSchedSRN P.notification hf h
    · refine ⟨fun p z h => ?_, fun p z h => ?_⟩
      · have e1 : p ≠ scNameA m sc := fun e => by rw [e, hy] at h; cases h
        have e2 : p ≠ specPtr r := fun e => by rw [e, kr1] at h; cases h
        rw [hm1, updK_kheap, Function.update_of_ne e2, hσa, repStA_ne e1]; exact h
      · have e1 : p ≠ scNameA m sc := fun e => by rw [e, hy] at h; cases h
        have e2 : p ≠ specPtr r := fun e => by rw [e, kr1] at h; cases h
        exact ⟨z, by rw [hm1, updK_kheap, Function.update_of_ne e2, hσa, repStA_ne e1]; exact h, rfl, rfl, rfl⟩
  -- the endpoint relation across the SC word and the spec updates
  have hscOff : FootEq Z.T E R Bf (L.mem s1) (L.mem s2) :=
    (epFrameOfMcsA H1'.toSchedSRN P (σ := σ1) (σ' := σ1) (MFrA.ofParts wm (SKeepA.refl _) (SSzA.refl _)) rfl).1
  have E2 : EpStateRel Z.T E R Bf (L.mem s2) σm := by
    have Ea : EpStateRel Z.T E R Bf (L.mem s2) σa := by
      refine HE1.frame hPE hscOff ?_
      refine ⟨fun p z h => ?_, fun p z h => ⟨z, ?_, rfl⟩, fun p z h => ⟨z, ?_, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      all_goals
        have e1 : p ≠ scNameA m sc := fun e => by rw [e, hy] at h; cases h
        rw [hσa, repStA_ne e1]; exact h
    rw [hm1]
    obtain ⟨xr', hkr', hrt'⟩ := Ea.reply r hr
    rw [kra] at hkr'
    cases hkr'
    exact Ea.upd_reply hPE hr { xr with replySc := none } (fun _ _ _ => rfl) hrt'
  -- the link clears
  have hmem2 : ∀ d ∈ R, L.mem s2 (rNextA d) = L.mem s1 (rNextA d) ∧ L.mem s2 (rPrevA d) = L.mem s1 (rPrevA d) := by
    intro d hd'
    have n' := replyNextPlaceA (Z := Z) hPE hd'
    have p' := replyPrevPlaceA (Z := Z) hPE hd'
    have off : ∀ b : U64, d.val ≤ b.val → b.val < d.val + 32 → b ≠ scReplyA sc := by
      intro b h1 h2 e
      have hdR := P.reply d hd'
      have hsc := H1'.scp.th_out (a := b) ?_ hdR
      · change b.val < d.val ∨ d.val + 32 ≤ b.val at hsc
        omega
      · obtain ⟨y2, k2, hk2, hx2⟩ := H1'.scr.sc sc hc
        refine ⟨sc, hc, y2, k2, hk2, ?_⟩
        rw [e]
        have h32 := hx2.hdr (K := 32#u64) (by simp) (by simp)
        have ee : scReplyA sc = scWA sc 32#u64 := by unfold scReplyA scWA layout.sc.REPLY; rfl
        rw [ee]
        exact hx2.in_obj h32.2
    exact ⟨wsc.mem_eq n'.1 (off _ (by omega) (by omega)), wsc.mem_eq p'.1 (off _ (by omega) (by omega))⟩
  have hpR2 : L.mem s1 (rPrevA r) ≠ 0#u64 → L.mem s1 (rPrevA r) ∈ R := hpR
  refine WP.spec_bind (WP.spec_and
    (replySplicePrepareRefA H2 P hPE E2 hr (fun h => absurd rfl h) hpR2)
    (replySplicePrepareFootA (Z := Z) hPE s2 hr (fun h => absurd rfl h) hpR2)) ?_
  rintro s3 ⟨⟨H3, E3, mP, mN, -, mNp, mPr, mNr⟩, w3⟩
  have S3 := HS1.popAll (fun _ hd => replyPointerNonzeroA (Z := Z) hPE hd)
    (fun _ hd => replyPointerEvenA (Z := Z) hPE hd) hc hl
    (mem' := L.mem s3) (σ' := σm)
    (fun d hd hne => by
      rw [mP d hd hne (replyPointerNonzeroA (Z := Z) hPE hd), (hmem2 d hd).2])
    (fun d hd hne hne' => by
      rw [mN d hd hne (by rw [← hprev] at hne'; exact hne'), (hmem2 d hd).1])
    (fun h => by
      have e : L.mem s1 (rPrevA r) = rest.headD 0#u64 := hprev
      rw [← e]
      exact mNp (by rw [e]; exact h))
    mPr mNr (y := y) (n := n) hy
    (by
      have e1 : scNameA m sc ≠ specPtr r := fun e => kr1ne e.symm
      rw [hm1, updK_kheap, Function.update_of_ne e1, hσa]
      exact updKSc_same _ _ _)
    (fun q hq hne => by
      obtain ⟨⟨yq, nq, hkq, -⟩, -⟩ := HS1.stackRel q hq
      have e1 : scNameA m q ≠ scNameA m sc := fun e => hne (H1'.scp.inj q hq sc hc e)
      have e2 : scNameA m q ≠ specPtr r := fun e => by rw [e, kr1] at hkq; cases hkq
      rw [hm1, updK_kheap, Function.update_of_ne e2, hσa, repStA_ne e1])
    (xr := xr) kr1 krm
    (fun d hd => let ⟨z, hz, _⟩ := HE1.reply d hd; ⟨z, hz⟩)
    (fun d hd hne => by
      obtain ⟨z, hz, -⟩ := HE1.reply d hd
      have e1 : specPtr d ≠ scNameA m sc := fun e => by rw [e, hy] at hz; cases hz
      have e2 : specPtr d ≠ specPtr r := fun e => hne (specPtr_inj e)
      rw [hm1, updK_kheap, Function.update_of_ne e2, hσa, repStA_ne e1])
  have N3 := ntfnLinkKeepA hP N2 w3
  have hA3 : L.nodeAt s3 (L.cpu s3) layout.node.SCHED_ACTION = L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb w3.1, w3.2.1, nodeAt_of_ksb wsc.1, wsc.2.1]
  have hrs' : if Fl4SpecA64.the y.scReplies.head? = specPtr r then xr.replySc = some (scNameA m sc)
      else xr.replySc = none := by
    rw [if_pos (show Fl4SpecA64.the y.scReplies.head? = specPtr r by rw [hhd y n hy]; rfl)]; exact hrsc
  refine WP.spec_mono (replyUnlinkEndA hSched hOE hP P H3 N3 E3 S3.1 ht hr S3.2 ktm krm
    hback hst1 (by rw [hA3]; exact hAct)) ?_
  rintro s4 ⟨σ4, hu4, N4, I4, E4, S4, i4, w4, K4, hin⟩
  rw [hA3] at w4
  refine ⟨σ4, _, ?_, N4, I4, E4, S4, i4, ?_, (Ka.trans Km).trans K4, hin⟩
  · rw [replyRemoveTcb_someA kt1 hst1 hsf hy kr1 hrs' hu]; exact hu4
  have wsc' : WritesIn st s1 s2 (CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION)) :=
    wsc.mono fun b hb => Or.inr (Or.inr ⟨sc, hc, hb⟩)
  exact ((wsc'.trans (WritesIn.mono w3
    fun b hb => (Or.inr (Or.inl hb) : CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) b))).trans w4).mono fun b hb => by
    rcases hb with (h | h) | h <;> exact h

set_option maxHeartbeats 1000000 in
/-- The cut arm: the reply is below the head of its SC's stack. -/
theorem replyArmCutA
    (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf)
    {s1 : S} {σ1 : State Unit} {Q : U64 → U64 → List U64} {RR : U64 → List U64} {stack : U64 → List U64}
    (H1' : SchedSRA st { Z with Q := Q, R := RR } m κ s1 σ1)
    (RN1 : NtfnStateRel N Z.T (L.mem s1) σ1) (HE1 : EpStateRel Z.T E R Bf (L.mem s1) σ1)
    (HS1 : ReplyStackRelA (L.mem s1) R Z.C σ1 (scNameA m) stack)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R) {x1 : Tcb} {xr : Reply}
    (kt1 : σ1.kheap (specPtr t) = some (.tcb x1)) (hst1 : x1.tcbState = .blockedOnReply (specPtr r))
    (kr1 : σ1.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (cov1 : ScReplyCovA Z.C m σ1 (specPtr r))
    (hrobj : obj.Tcb.reply_obj st t s1 = ok r)
    (hAct : Aligned (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION))
    {sc : U64} (hc : sc ∈ Z.C) {k : Nat} (hk' : k + 1 < (stack sc).length) (he : (stack sc)[k + 1] = r) :
    ipc.reply_remove_tcb st s1 t ⦃ s2 => ReplyArmPostA st Z m κ N E R Bf
      (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) s1 σ1 t r s2 ⦄ := by
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, kt1] at kr1; cases kr1
  have hm : r ∈ stack sc := by rw [← he]; exact List.getElem_mem hk'
  obtain ⟨⟨y, n, hy, hL⟩, hR, hnd, hW⟩ := HS1.stackRel sc hc
  have hsf := HS1.scWithReply_some hc hm cov1
  have kt1ne : specPtr t ≠ scNameA m sc := fun e => by rw [e, hy] at kt1; cases kt1
  have kr1ne : specPtr r ≠ scNameA m sc := fun e => by rw [e, hy] at kr1; cases kr1
  subst he
  have hprevR : (stack sc)[k] ∈ R := hR _ (List.getElem_mem (by omega : k < (stack sc).length))
  have h0 : 0 < (stack sc).length := by omega
  have hHead : (stack sc).head? = some (stack sc)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  have hne : (stack sc)[0] ≠ (stack sc)[k + 1] := by
    intro e
    have j := (List.nodup_iff_injective_get.1 hnd) (a₁ := ⟨0, h0⟩) (a₂ := ⟨k + 1, hk'⟩)
      (by simpa using e)
    exact Nat.ne_of_lt (Nat.zero_lt_succ k) (congrArg Fin.val j)
  have hrs : xr.replySc = none := by
    cases ho : xr.replySc with
    | none => rfl
    | some p =>
      obtain ⟨c, hc', _, hh⟩ := (HS1.owner _ hr xr kr1 p).1 ho
      have e := HS1.unique c hc' sc hc _ (List.mem_of_mem_head? hh) hm
      subst c
      exact (hne (Option.some.inj (hHead.symm.trans hh))).elim
  have hh : y.scReplies.head? = some (specPtr (stack sc)[0]) := by rw [hL, List.head?_map, hHead]; rfl
  have hnePtr : specPtr (stack sc)[0] ≠ specPtr (stack sc)[k + 1] := fun e => hne (specPtr_inj e)
  obtain ⟨-, H2, F⟩ := reply_remove_cutA H1' hc kr1 hrs hy hh hnePtr
  obtain ⟨hu, -, -⟩ := reply_remove_tcb_cutA H1' hc kr1 hy hh hnePtr
  set σa := repStA σ1 (scNameA m sc) y n
    (y.scReplies.takeWhile fun d => decide (d ≠ specPtr (stack sc)[k + 1])) with hσa
  have hof q (e : q ≠ scNameA m sc) : σa.kheap q = σ1.kheap q := repStA_ne e
  have kta : σa.kheap (specPtr t) = some (.tcb x1) := by rw [hof _ kt1ne]; exact kt1
  have kra : σa.kheap (specPtr (stack sc)[k + 1]) = some (.reply xr) := by rw [hof _ kr1ne]; exact kr1
  have hsame : rscA σa (specPtr (stack sc)[k + 1]) none = σa := by
    rw [rscA_of kra]
    have e : ({ xr with replySc := none } : Reply) = xr := by
      rw [← hrs]
    rw [e]
    unfold updKSc
    rw [← kra, Function.update_eq_self]
  rw [hsame] at hu
  have Ka : CancelKeepA σ1 σa := CancelKeepA.updSc hy _
  have E2 := HE1.frame hPE (fun _ _ _ => rfl) (epFrameOfMcsA H1'.toSchedSRN P F rfl).2
  have N2 : NtfnStateRel N Z.T (L.mem s1) σa := by
    refine RN1.frame hP.n (fun _ _ _ => rfl) ⟨fun p z h => ?_, fun p z h => ⟨z, ?_, rfl, rfl, rfl⟩⟩
    all_goals
      have e1 : p ≠ scNameA m sc := fun e => by rw [e, hy] at h; cases h
      rw [hof _ e1]; exact h
  have hEq : (y.scReplies.takeWhile fun d => decide (d ≠ specPtr (stack sc)[k + 1])) =
      ((stack sc).take (k + 1)).map specPtr := by rw [hL]; exact takeWhileSpecPtrPA _ hnd _ hk'
  have hxa : σa.kheap (scNameA m sc) =
      some (.schedContext { y with scReplies := ((stack sc).take (k + 1)).map specPtr } n) := by
    rw [hσa]
    unfold repStA
    rw [hEq, updKSc_same]
  have hraw : L.mem s1 (rNextA (stack sc)[k + 1]) = (stack sc)[k] := by
    have h := (hW (k + 1) hk').2
    rw [h]
    exact List.getD_eq_getElem _ _ (by omega)
  have hev := replyPointerEvenA (Z := Z) hPE hprevR
  have en : obj.Reply.next st (stack sc)[k + 1] s1 = ok (stack sc)[k] :=
    (eq_of_spec_fd (obj.Reply.next.spec s1 _)).trans (by rw [hraw, mask1_of_even hev])
  have eb : headBit (L.mem s1 (rNextA (stack sc)[k + 1])) = false := by rw [hraw]; exact headBitEvenA hev
  have hpraw := (hW (k + 1) hk').1
  have hp : (stack sc).getD (k + 1 + 1) 0#u64 ≠ 0#u64 → (stack sc).getD (k + 1 + 1) 0#u64 ∈ R := by
    intro h
    by_cases hlt : k + 1 + 1 < (stack sc).length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hR _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)] at h
      exact (h rfl).elim
  have ep : obj.Reply.prev st (stack sc)[k + 1] s1 = ok ((stack sc).getD (k + 1 + 1) 0#u64) := by
    refine (eq_of_spec_fd (obj.Reply.prev.spec s1 _)).trans ?_
    rw [hpraw, replyMaskFA (Z := Z) hPE _ hp]
  rw [replyRemoveTcbSpliceProgramA s1 t _ _ _ hrobj en ep (fun _ => eb)]
  refine WP.spec_bind (WP.spec_and (replySplicePrepareRefA H2 P hPE E2 hr (fun _ => hprevR) hp)
    (replySplicePrepareFootA (Z := Z) hPE s1 hr (fun _ => hprevR) hp)) ?_
  rintro s2 ⟨⟨H3, E3, mP, mN, mPn, mNp, mPr, mNr⟩, w2⟩
  have ev d (hd : d ∈ R) := replyPointerEvenA (Z := Z) hPE hd
  have hn d (hd : d ∈ R) (hd1 : d ≠ (stack sc)[k + 1])
      (hd2 : ∀ h : k + 1 + 1 < (stack sc).length, d ≠ (stack sc)[k + 1 + 1]) :=
    mN d hd hd1 (by
      by_cases h : k + 1 + 1 < (stack sc).length
      · rw [List.getD_eq_getElem _ _ h]; exact hd2 h
      · rw [List.getD_eq_default _ _ (by omega)]; exact replyPointerNonzeroA (Z := Z) hPE hd)
  have hp1 (h : k + 1 + 1 < (stack sc).length) :
      L.mem s2 (rNextA (stack sc)[k + 1 + 1]) = 0#u64 := by
    have e := List.getD_eq_getElem (stack sc) (0#u64) h
    have hnz := replyPointerNonzeroA (Z := Z) hPE (hR _ (List.getElem_mem h))
    exact e ▸ mNp (fun z => hnz (e.symm.trans z))
  obtain ⟨S3, i3⟩ := HS1.cut ev hc (k := k + 1) (by omega) hk' mP hn
    (mPn (replyPointerNonzeroA (Z := Z) hPE hprevR)) hp1 mPr mNr hy hxa
    (fun c hc' hne e => hne (H1'.scp.inj c hc' sc hc e))
    (fun d hd => let ⟨z, hz, _⟩ := HE1.reply d hd; ⟨z, hz⟩) hof
  have hrs' : if Fl4SpecA64.the y.scReplies.head? = specPtr (stack sc)[k + 1]
      then xr.replySc = some (scNameA m sc) else xr.replySc = none := by
    rw [if_neg (show ¬ Fl4SpecA64.the y.scReplies.head? = specPtr (stack sc)[k + 1] by rw [hh]; exact hnePtr)]
    exact hrs
  have hA2 : L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb w2.1, w2.2.1]
  refine WP.spec_mono (replyUnlinkEndA hSched hOE hP P H3 (ntfnLinkKeepA hP N2 w2) E3 S3 ht hr i3 kta kra
    hback hst1 (by rw [hA2]; exact hAct)) ?_
  rintro s3 ⟨σ3, hu3, N3, I3, E4, S4, i4, w3, K3, hin⟩
  rw [hA2] at w3
  refine ⟨σ3, _, ?_, N3, I3, E4, S4, i4, ?_, Ka.trans K3, hin⟩
  · rw [replyRemoveTcb_someA kt1 hst1 hsf hy kr1 hrs' hu]; exact hu3
  exact ((WritesIn.mono w2
    fun b hb => (Or.inr (Or.inl hb) : CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) b)).trans w3).mono fun b hb => hb.elim id id

/-- **The `BlockedOnReply` arm of `cancel_ipc`** (module docstring). -/
theorem cancel_ipc_replyA (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R) {x : Tcb} {xr : Reply}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hst : x.tcbState = .blockedOnReply (specPtr r))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (cov : ScReplyCovA Z.C m σ (specPtr r)) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    ipc.cancel_ipc st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ∧
      WritesIn st s out.1 (CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ∧
      CancelKeepA σ σ' ∧ (∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ⦄ := by
  classical
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, hk] at hkr; cases hkr
  -- the fault clear
  obtain ⟨RN1, HE1, W1, S1, hag⟩ := clear_both hP s σ RN HE ht hk
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = L.wr s (tFaultA t) 0#u64 := ⟨_, rfl⟩
  rw [← hs1] at RN1 HE1 W1 hag
  set x1 : Tcb := { x with tcbFault := none } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have H1 : IpcSchedRelA st Z m κ s1 σ1 := by
    refine hOE.stable _ _ _ _ H W1 S1 (NoBlockE.updT hk _ (Or.inl ⟨rfl, fun hc => ?_⟩))
    rcases hc with h | h | ⟨e, d, h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [show x1.tcbState = x.tcbState from rfl, hst] at h; cases h
    · exact Or.inr (Or.inr (Or.inr h))
  have kt1 : σ1.kheap (specPtr t) = some (.tcb x1) := by rw [hσ1, updK_kheap, Function.update_self]
  have kr1 : σ1.kheap (specPtr r) = some (.reply xr) := by
    rw [hσ1, updK_kheap, Function.update_of_ne hrt, hkr]
  have hst1 : x1.tcbState = .blockedOnReply (specPtr r) := hst
  have hq1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue :=
    not_queued_codeA HE1 ht kt1 (by rw [hst1]; simp [tsCode])
  have K1 : CancelKeepA σ σ1 := CancelKeepA.updTcb (x := x) (y := x1) hk (by cases x; rfl)
  have far1 : ∀ q, q ≠ specPtr t → σ1.kheap q = σ.kheap q := fun q hq => by
    rw [hσ1, updK_kheap, Function.update_of_ne hq]
  -- the reply words are off the fault word
  have hfw : ∀ d ∈ R, L.mem s1 (rNextA d) = L.mem s (rNextA d) ∧ L.mem s1 (rPrevA d) = L.mem s (rPrevA d) := by
    intro d hd
    have h := hPE.rt d hd t ht
    have n := replyNextPlaceA (Z := Z) hPE hd
    have p := replyPrevPlaceA (Z := Z) hPE hd
    have vf := val_fault hta
    exact ⟨hag _ n.1 (by dsimp only; rw [n.2, vf]; omega), hag _ p.1 (by dsimp only; rw [p.2, vf]; omega)⟩
  have HS1 : ReplyStackRelA (L.mem s1) R Z.C σ1 (scNameA m) stack := by
    refine HS.frame hfw (fun c _ y k hy => ⟨y, k, ?_, rfl⟩) (fun d _ y hy => ⟨y, ?_, rfl⟩)
    · rw [far1 _ (fun e => by rw [e, hk] at hy; cases hy)]; exact hy
    · by_cases e : specPtr d = specPtr t
      · rw [e, kt1] at hy; cases hy
      · rw [far1 _ e] at hy; exact hy
  have cov1 : ScReplyCovA Z.C m σ1 (specPtr r) := by
    intro p y k hy hm
    refine cov p y k ?_ hm
    by_cases e : p = specPtr t
    · rw [e, kt1] at hy; cases hy
    · rw [far1 _ e] at hy; exact hy
  have W1' : WritesIn st s s1 (CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :=
    W1.mono fun b hb => Or.inl (Or.inl hb)
  have hA1 : L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb W1.1, W1.2.1]
  -- the program up to the state read
  have hrw : L.mem s1 (tReplyA t) = r := specPtr_inj ((HE1.at_tcb ht kt1).reply _ hst1)
  have hrobj : obj.Tcb.reply_obj st t s1 = ok r :=
    (eq_of_spec_fd (obj.Tcb.reply_obj.spec (st := st) s1 t)).trans (congrArg ok hrw)
  have hprog : ipc.cancel_ipc st ar s a t = (do
      let s2 ← ipc.reply_remove_tcb st s1 t
      ok (s2, a)) := by
    have e1 : faults.clear_fault st s t = ok s1 := by
      unfold faults.clear_fault
      rw [eq_of_spec_fd (obj.Tcb.set_fault_type.spec (st := st) s t _), hs1]
      unfold fl4_abi.consts.fault.NullFault
      rfl
    have e2 : obj.Tcb.state st t s1 = ok sched.TS_BLOCKED_ON_REPLY := by
      refine (eq_of_spec_fd (obj.Tcb.state.spec (st := st) s1 t)).trans (congrArg ok ?_)
      apply UScalar.eq_of_val_eq
      have h := (HE1.at_tcb ht kt1).st
      rw [hst1] at h
      rw [show sched.TS_BLOCKED_ON_REPLY.val = tsCode (.blockedOnReply (specPtr r)) by
        unfold sched.TS_BLOCKED_ON_REPLY; rfl]
      exact h
    have n1 : sched.TS_BLOCKED_ON_REPLY ≠ sched.TS_BLOCKED_ON_SEND := by
      unfold sched.TS_BLOCKED_ON_REPLY sched.TS_BLOCKED_ON_SEND; decide
    have n2 : sched.TS_BLOCKED_ON_REPLY ≠ sched.TS_BLOCKED_ON_RECV := by
      unfold sched.TS_BLOCKED_ON_REPLY sched.TS_BLOCKED_ON_RECV; decide
    have n3 : sched.TS_BLOCKED_ON_REPLY ≠ sched.TS_BLOCKED_ON_NTFN := by
      unfold sched.TS_BLOCKED_ON_REPLY sched.TS_BLOCKED_ON_NTFN; decide
    unfold ipc.cancel_ipc
    rw [e1, bind_ok, e2, bind_ok, if_neg n1, if_neg n2, if_neg n3, if_pos rfl]
  rw [hprog, cancelIpc_replyEqA hk hst]
  obtain ⟨Q, RR, H1'⟩ := H1
  have hAct1 : Aligned (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) := by rw [hA1]; exact hAct
  have arm : ipc.reply_remove_tcb st s1 t ⦃ s2 => ReplyArmPostA st Z m κ N E R Bf
      (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) s1 σ1 t r s2 ⦄ := by
    by_cases hd : ∀ sc ∈ Z.C, r ∉ stack sc
    · exact replyArmDetachedA hSched hOE hP P H1' RN1 HE1 HS1 ht hr kt1 hst1 kr1 hback cov1 hrobj hAct1 hd
    have hLive : ∃ sc ∈ Z.C, r ∈ stack sc := by push_neg at hd; exact hd
    obtain ⟨sc, hc, hm⟩ := hLive
    obtain ⟨k, hk', he⟩ := List.getElem_of_mem hm
    cases k with
    | zero =>
      obtain ⟨rest, hl⟩ : ∃ rest, stack sc = r :: rest := by
        cases ee : stack sc with
        | nil => rw [ee] at hk'; cases hk'
        | cons d l =>
          simp only [ee, List.getElem_cons_zero] at he
          exact ⟨l, by rw [he]⟩
      exact replyArmHeadA hSched hOE hP P H1' RN1 HE1 HS1 ht hr kt1 hst1 kr1 hback cov1 hrobj hAct1 hC0 hc hl
    | succ k =>
      exact replyArmCutA hSched hOE hP P H1' RN1 HE1 HS1 ht hr kt1 hst1 kr1 hback cov1 hrobj hAct1 hc hk' he
  refine WP.spec_bind arm ?_
  rintro s2 ⟨σ', stack', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [WP.spec_ok]
  rw [hσ1, hx1] at h1
  rw [hA1] at h7
  exact ⟨rfl, σ', stack', h1, h2, h3, h4, h5, h6, (W1'.trans h7).mono fun _ hb => hb.elim id id,
    K1.trans h8, h9⟩

end Store
end
end Fl4ProofsA64.P3.Endp
