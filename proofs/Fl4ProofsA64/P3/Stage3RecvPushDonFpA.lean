/-
P3 (aarch64, A64-P3 Stage 3): **`receive_ipc` from a waiting call sender with a reply object, donating to a passive
receiver**: the FL4 side with the narrow write set.

* `JStage3A.replyIsolatedUnlA`: an unlinked reply (`rTcb = 0`) is isolated.
* `relIfBoundSc_pushDonA`: the donating `reply_push` leaves the receiver's SC (the sender's) released.
* **`receive_from_sender_pushDon_fpA`**: FL4's `receive_from_sender` runs the spec's `receive_ipc` `SendEP` arm (one
  outcome, `reply_push` donating the sender's SC to the receiver), writes only `RecvPushFpA`, and the reply goes on
  the sender SC's stack.

[S] the sender has no fault and no extra caps (or a non-timeout `FaultOKA` fault), and holds an SC; the receiver holds
none; call with grant or grant-reply; donating push arm covers VCPU-less senders; VCPU-bound sender is a separate
scope case (same as sendDonPlainA). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPushFpA
import Fl4ProofsA64.P3.Stage3SendRecvFactsA
import Fl4ProofsA64.P3.IpcScPushTopA
import Fl4ProofsA64.P3.IpcScPushBlockA
import Fl4ProofsA64.P3.IpcScRecvPushA
import Fl4ProofsA64.P3.Stage3SendDonateKeepA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **An unlinked reply is isolated** (`replyIsolatedA` for a reply no thread holds). -/
theorem JStage3A.replyIsolatedUnlA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {r : U64} (hr : r ∈ Rp)
    (hfree : L.mem s (Endp.rTcbA r) = 0#u64) :
    ReplyIsolatedA (L.mem s) Z.C stack r := by
  have VR : ValidReplies st H s := J.sys.sysl.vr
  have R : ReplyInv st H.tcbs H.replies H.scs s := J.sys.ent.bxi.2.2.1.2.1
  have nR : ¬ RBlk st s r := fun h => h.tcb hfree
  have inH : ∀ q ∈ Rp, q ∈ H.replies := fun q hq => J.utIpc.reply q hq
  have ev : ∀ q ∈ Rp, q &&& ~~~1#u64 = q ∧ headBit q = false := fun q hq =>
    ut_even_maskA (by have := (J.iplaced.e.rep q hq).1; omega)
  have r0 : r ≠ 0#u64 := fun e => (J.iplaced.e.rep r hr).2.1 (by rw [e]; rfl)
  have notin : ∀ c ∈ Z.C, r ∉ stack c := by
    intro c hc hm
    obtain ⟨-, hmem, -, hw⟩ := J.reply.stackRel c hc
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    cases i with
    | zero =>
      have w := (hw 0 hi).2
      rw [e] at w
      simp only at w
      have cal : c.val % 8 = 0 := J.toJEntA.scAl c hc
      have ce : c.val % 2 = 0 := by omega
      have hb : headBit (L.mem s (rNextA r)) = true := by
        rw [w, ← mask1_of_even ce]; exact Fl4ProofsA64.P1.nx_head1 c
      have hp : L.mem s (rNextA r) &&& ~~~1#u64 = c := by rw [w]; exact replyHeadMaskA ce
      have c0 : c ≠ 0#u64 := J.scNZ c hc
      have hh := R.head r (inH r hr) hb (by rw [hp]; exact c0)
      rw [hp] at hh
      have cS : c ∈ H.scs := by rw [J.scs]; exact hc
      have := VR.screp c cS (by rw [hh]; exact r0)
      rw [hh] at this
      exact nR this
    | succ j =>
      have hj : j < (stack c).length := by omega
      have w := (hw j hj).1
      rw [List.getD_eq_getElem _ _ hi, e] at w
      have qR : (stack c)[j] ∈ Rp := hmem _ (List.getElem_mem hj)
      have := VR.rprev _ (inH _ qR) (by rw [w, (ev r hr).1]; exact r0)
      rw [w, (ev r hr).1] at this
      exact nR this
  obtain ⟨-, hn, hp⟩ := J.reply.detached r hr notin
  refine ⟨notin, ?_, ?_⟩
  · by_contra h
    obtain ⟨qR, -, hq⟩ := hn h
    have := VR.rprev _ (inH _ qR) (by rw [hq, (ev r hr).1]; exact r0)
    rw [hq, (ev r hr).1] at this
    exact nR this
  · by_contra h
    obtain ⟨qR, -, hq⟩ := hp h
    have := VR.rnext _ (inH _ qR) (by rw [hq, (ev r hr).1]; exact r0) (by rw [hq]; exact (ev r hr).2)
    rw [hq, (ev r hr).1] at this
    exact nR this

end
end
end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched
noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The donating `reply_push` leaves the receiver's SC released**: the SC is the sender's, released at the push
(`RelIfBound` of the runnable sender) with the same refills and clock. -/
theorem relIfBoundSc_pushDonA {σ σ' : State Unit} {t d r sc : ObjRef} {x y : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hsc : x.tcbSchedContext = some sc) (hkd : σ.kheap d = some (.tcb y)) (hd0 : y.tcbSchedContext = none)
    (hrl : t ∉ σ.releaseQueue) (hRB : RelIfBound σ t)
    (hP : replyPush (Z := Unit) t d r true σ = ({((), σ')}, False)) : RelIfBoundSc σ' d := by
  have m0 : ((), σ') ∈ (replyPush (Z := Unit) t d r true σ).1 := by rw [hP]; exact Set.mem_singleton _
  have RF : RfKA σ σ' := replyPush_rfA t d r true σ _ m0
  have bound : ∀ z, σ'.kheap d = some (.tcb z) → z.tcbSchedContext = some sc := by
    unfold replyPush at m0
    rw [nd_bind_one (getTcbObjRef_eq _ hk), nd_bind_one (getTcbObjRef_eq _ hkd), hsc, hd0] at m0
    obtain ⟨u1, -, m1⟩ := mem_bindA.1 m0
    obtain ⟨u2, -, m2⟩ := mem_bindA.1 m1
    unfold NonDet.when at m2
    rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩] at m2
    obtain ⟨u3, -, m3⟩ := mem_bindA.1 m2
    exact donate_bindsA sc d u3.2 trivial _ m3
  intro z scp w n hz hscp hw ha _
  have e1 : scp = sc := Option.some.inj (hscp.symm.trans (bound z hz))
  subst e1
  obtain ⟨y0, hy0, er, em⟩ := RF.2.2 _ _ _ hw
  have a0 : scActive y0 = true := by unfold scActive at ha ⊢; rw [← em]; exact ha
  have rel := hRB x scp y0 n hk hsc hy0 a0 hrl
  unfold releasedSc
  unfold released at rel
  have eh : refillHd w = refillHd y0 := by unfold refillHd; rw [er]
  rw [RF.1, eh]
  exact rel

set_option maxHeartbeats 400000 in
/-- **`receive_from_sender` from a waiting call sender, the reply push donating to a passive receiver** (module
docstring). [S] donating push arm covers VCPU-less senders; VCPU-bound sender is a separate scope case (same as
sendDonPlainA). -/
theorem receive_from_sender_pushDon_fpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4) (ht0 : L.mem s (scA t) = 0#u64)
    {e f : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr f :: q))))
    (hf : f ∈ Z.T) {xs : Tcb} (hks : σ.kheap (specPtr f) = some (.tcb xs))
    (hssc : xs.tcbSchedContext ≠ none)
    (hc : L.mem s (scA f) ∈ Z.C) (hni : NotIdleScA m (scNameA m (L.mem s (scA f))))
    (hfon : L.mem s (affA f) = L.cpu s) (hmig : L.mem s (affA t) = L.mem s (scCoreA (L.mem s (scA f))))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ g, xs.tcbFault = some g ∧ FaultOKA (L := L) s f (ipcBufOfA true xt) xs g)
    {r : U64} (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hbranch : ∀ e' d, xs.tcbState = .blockedOnSend e' d →
      (d.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧ (d.senderCanGrant = true ∨ d.senderCanGrantReply = true))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread) :
    endpoint.receive_from_sender st ar s a t e r ⦃ out => out.2 = a ∧
      ∃ σ', specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m)
          (Function.update stack (L.mem s (scA f)) (r :: stack (L.mem s (scA f)))) ∧
        WritesIn st s out.1 (RecvPushFpA st Z m R Bf σ s t e f) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  refine receive_from_senderCont2A O PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩ hSt hVld hC hNative hoff ht
    ((H.thT t).2 ht) hkt hnb he hk ((H.thT f).2 hf) hks hu r
    hcase ?_
  intro s2 σ2 dd _ htf hfe hst E2 hS2 hW hE hk2 hq2 hT hfp
  obtain ⟨Q2, R2, H2⟩ := hS2
  obtain ⟨xt2, hkt2, _⟩ := E2.tcb t ht
  have htSpec : xt.tcbSchedContext = none := by
    rw [schedTcbScA H ht hkt, ht0, optScA, if_pos (show (0#u64 : U64) = 0#u64 from rfl)]
  have htSpec2 : xt2.tcbSchedContext = none := (epStepTcbScA hE hkt hkt2).trans htSpec
  set sc : U64 := L.mem s (scA f) with hscdef
  have hsc0 : sc ≠ 0#u64 := fun h => hssc (by rw [schedTcbScA H hf hks, ← hscdef, h, optScA, if_pos rfl])
  have hsSpec : xs.tcbSchedContext = some (scNameA m sc) := by
    rw [schedTcbScA H hf hks, ← hscdef, optScA, if_neg hsc0]; rfl
  have hi2 := endpointKeepsIsolatedA H.toSchedSRN P PE hr hi hW
  have hon2 : L.mem s2 (affA f) = L.cpu s2 := by rw [H.aff_eq H2 hf hf, H.cpu_eq H2, hfon]
  have hmig2 : L.mem s2 (affA t) = L.mem s2 (scCoreA sc) := by
    rw [H.aff_eq H2 ht ht, H2.scCore sc hc, ← H.scCore sc hc, hmig]
  have hv2 := (endpointKeepsVcpuA (Z := Z) PE hf hW).trans hV
  have HS2 := endpointStackFrameA H.toSchedSRN P PE HE HS hW hE
  obtain ⟨hcall, hgrant⟩ := hbranch _ dd hst
  have hnr : runnable xs.tcbState = false := by rw [hst]; rfl
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have htmo : ∀ b, xs.tcbFault ≠ some (.timeout b) := fun b h => by
    rcases hcase _ _ hst with ⟨hn, -⟩ | ⟨g, hg, hok⟩
    · rw [hn] at h; cases h
    · rw [h] at hg
      cases hg
      exact hssc (show xs.tcbSchedContext = none ∧ _ from hok).1
  unfold recvSendAfterTransferA
  refine WP.spec_bind (WP.spec_and (recvPushSporadicA H2 P PE E2 HS2 hf hk2 hnr)
    (endpointPushSporadicA H2 P PE E2 HS2 hf hr hi2 hk2 hnr)) ?_
  rintro s1 ⟨⟨σ1, hA, H1, E1, S1, w1, keep, hact, hidle⟩, σ1', hA', -, -, -, I1, V1, -⟩
  have eσ : σ1' = σ1 := by
    have h : ((), σ1') ∈ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ2).1 := by
      rw [hA']; exact Set.mem_singleton _
    rw [hA] at h
    exact congrArg Prod.snd (Set.mem_singleton_iff.1 h)
  subst σ1'
  have hk1 := keep (specPtr f) (.tcb xs) hk2 (fun _ _ e' => by cases e')
  have ht1 := keep (specPtr t) (.tcb xt2) hkt2 (fun _ _ e' => by cases e')
  have hEp1 : ∀ e' ∈ E, ∀ z, σ1.kheap (specPtr e') = some (.endpoint z) → specPtr f ∉ z.epQueue := by
    intro e' he' z hz
    obtain ⟨x, hx, _⟩ := E2.ep e' he'
    have hx' := keep (specPtr e') (.endpoint x) hx (fun _ _ e'' => by cases e'')
    have hEq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans hx'))
    exact hq2 e' he' z (hEq.symm ▸ hx)
  have hE1 := E1.at_tcb hf hk1
  have hftT : L.mem s1 (tFaultA f) ≠ fl4_abi.consts.fault.Timeout := fun c => by
    obtain ⟨b, hb⟩ := hE1.faultT.1 (c.trans (by unfold fl4_abi.consts.fault.Timeout; rfl))
    exact htmo b hb
  have hcf : dd.senderIsCall = true ∨ L.mem s1 (tFaultA f) ≠ fl4_abi.consts.fault.NullFault :=
    hcall.imp id fun h c => h (hE1.fault0.1 (c.trans (by unfold fl4_abi.consts.fault.NullFault; rfl)))
  obtain ⟨hsf1, hst1⟩ := pushAfterBlockScWordsA H1 hf ht hsc0 hni hk1 ht1 hsSpec htSpec2
  have hword : L.mem s1 (scA f) ≠ 0#u64 := fun h => hsc0 (hsf1.symm.trans h)
  have act2 : σ2.schedulerAction = σ.schedulerAction := by
    have eq := congrArg AbstractState.schedulerAction hE.2.1
    exact eq
  have idle2 : σ2.idleThread = σ.idleThread := (SchedKeepA.step hE).2.2.1
  rw [recvSendSelectedDonateA (ar := ar) s1 a t f r dd hr0 hgrant hcf hword hftT]
  have hRB : RelIfBound σ1 (specPtr f) :=
    H1.rd _ _ hk1 (Or.inr (Or.inr (Or.inl ⟨_, _, hst, htmo⟩)))
  have hnq := H1.notQueued hk1 hnr
  have hfon1 : L.mem s1 (affA f) = L.cpu s1 := by rw [H2.aff_eq H1 hf hf, H2.cpu_eq H1, hon2]
  have hmig1 : L.mem s1 (affA t) = L.mem s1 (scCoreA sc) := by
    rw [H2.aff_eq H1 ht ht, H1.scCore sc hc, ← H2.scCore sc hc, hmig2]
  refine WP.spec_mono (reply_push_donateFpA a H1 P PE E1 S1 (sc := sc) hc hsc0 hr I1 hf ht htf.symm hsf1 hst1
    hfon1 hmig1 (V1.trans hv2) hni hEp1 hnq hRB (fun u hu => hAct u (act2.symm.trans (hact.symm.trans hu)))
    (fun h => hIdle (h.trans (hidle.trans idle2)))
    (fun σ' hp => relIfBoundSc_pushDonA hk1 hsSpec ht1 htSpec2 hnq.2 hRB hp)) ?_
  rintro out ⟨ha, σ', hD, H', E', S', -, w2⟩
  have hflag : decide (xs.tcbSchedContext ≠ none ∧ ¬ (xs.tcbFault.elim false isTimeoutFault = true)) = true :=
    decide_eq_true ⟨hssc, by
      cases h : xs.tcbFault with
      | none => exact Bool.false_ne_true
      | some g =>
        cases g
        case timeout b => exact absurd h (htmo b)
        all_goals exact Bool.false_ne_true⟩
  have hspec : specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) := by
    rw [recvSend_pushSpecA hk hks hfe hst hT hk2 hA hk1 hcall hgrant, hflag]
    exact hD
  refine ⟨ha, σ', hspec, E', H', S', ?_⟩
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  have hz1 : SSzA σ σ1 := hz2.trans (F.unblockSz _ _ _ hA)
  have w01 : WritesIn st s s2 (RecvPushFpA st Z m R Bf σ s t e f) := hfp.mono fun _ h => Or.inl (Or.inl h)
  have w12 : WritesIn st s2 s1 (RecvPushFpA st Z m R Bf σ s t e f) :=
    w1.mono fun _ h => Or.inl (Or.inr (Or.inr (F.back hz2 hfp.1 h)))
  have ks1 : L.ksb s1 = L.ksb s := w1.1.trans hfp.1
  have w23 : WritesIn st s1 out.1 (RecvPushFpA st Z m R Bf σ s t e f) := w2.mono fun b h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (Or.inr (F.back hz1 ks1 h)))
  exact (WritesIn.trans (st := st) (WritesIn.trans (st := st) w01 w12) w23).mono fun _ h =>
    h.elim (fun h => h.elim id id) id


end
end Fl4ProofsA64.P3.Endp
