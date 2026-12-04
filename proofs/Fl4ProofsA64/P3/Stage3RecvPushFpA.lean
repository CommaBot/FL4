/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`receive_ipc` from a waiting call sender with a reply object, the receiver
having its own SC** (the reply is pushed, nothing is donated), with the narrow write set.

* `recvPushSporadicA`: the sender's sporadic check, keeping the reply stacks, with its scheduler write set
  (`endpointPushSporadicA` without the isolated-reply selector).
* **`receive_from_sender_pushNoDon_fpA`**: FL4's `receive_from_sender` runs the spec's `receive_ipc` `SendEP` arm
  (one outcome) and writes only `RecvPushFpA`: the dequeue's and the transfer's words, the sender's state and reply
  words, reply objects' words and scheduler words.

[S] the sender has no fault and no extra caps, and holds an SC; the receiver holds an SC; call with grant or
grant-reply. No named premise. New module.
-/
import Fl4ProofsA64.P3.IpcScRecvPushA
import Fl4ProofsA64.P3.Stage3RecvSendFpA
import Fl4ProofsA64.P3.IpcScFootA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

variable (st Z m R Bf) in
/-- The write set of the pushing receive (module docstring). -/
def RecvPushFpA (σ : State Unit) (s : S) (t e f b : U64) : Prop :=
  RecvSFpA st Z.T Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e f b ∨
    (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ b = tReplyA f

/-- The sender's sporadic check before `reply_push`. -/
theorem recvPushSporadicA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {f : U64} (hf : f ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr f) = some (.tcb x))
    (hnr : runnable x.tcbState = false) :
    endpoint.unblock_sporadic st s f ⦃ s' => ∃ σ',
      ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b) ∧
      (∀ q o, σ.kheap q = some o → (∀ y n, o ≠ .schedContext y n) → σ'.kheap q = some o) ∧
      σ'.schedulerAction = σ.schedulerAction ∧ σ'.idleThread = σ.idleThread ⦄ := by
  obtain ⟨x', hk', hSC⟩ := H.sch.tcb f hf
  have hSCeq := congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hk')))
  have hsct := hSCeq.trans hSC
  rw [endpoint_unblock_sporadic_eqA]
  refine WP.spec_mono (unblock_sporadic_SRA H hf true (fun h => absurd h (H.notQueued hk hnr).2)) ?_
  rintro s' ⟨σ', eq, H', F⟩
  have hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) := by
    rw [hsct]
    exact eq
  have hres : ((), σ') ∈ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ).1 := by
    rw [hA]
    exact Set.mem_singleton _
  have preserve := condUnblockReplyListsA true (fun p hp => by
    obtain ⟨y, n, hy, _⟩ := H.inv.back (specPtr f) x p hk hp
    exact ⟨y, n, hy⟩) hres
  have fm := F.mfr H.toSchedSRN
  obtain ⟨FE, VIEW⟩ := epFrameOfMcsA H.toSchedSRN P fm preserve.mem
  exact ⟨σ', hA, H', HE.frame PE FE VIEW, mcsReplyFrameA H.toSchedSRN P PE HE HS fm preserve.sc, fm.wr,
    F.obj, F.act, preserve.idle⟩

set_option maxHeartbeats 400000 in
/-- **`receive_from_sender` from a waiting call sender, pushing the reply, the receiver holding an SC** (module
docstring). -/
theorem receive_from_sender_pushNoDon_fpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4) (htsc : xt.tcbSchedContext ≠ none)
    {e f : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr f :: q))))
    (hf : f ∈ Z.T) {xs : Tcb} (hks : σ.kheap (specPtr f) = some (.tcb xs))
    (hssc : xs.tcbSchedContext ≠ none)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ g, xs.tcbFault = some g ∧ FaultOKA (L := L) s f (ipcBufOfA true xt) xs g)
    {r : U64} (hr : r ∈ R)
    (hbranch : ∀ e' d, xs.tcbState = .blockedOnSend e' d →
      (d.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧ (d.senderCanGrant = true ∨ d.senderCanGrantReply = true))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread) :
    endpoint.receive_from_sender st ar s a t e r ⦃ out => out.2 = a ∧
      ∃ σ', specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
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
  have htsc2 : xt2.tcbSchedContext ≠ none := by rw [epStepTcbScA hE hkt hkt2]; exact htsc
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
  refine WP.spec_bind (recvPushSporadicA H2 P PE E2 HS2 hf hk2 hnr) ?_
  rintro s1 ⟨σ1, hA, H1, E1, S1, w1, keep, hact, hidle⟩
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
  have hword : L.mem s1 (scA f) ≠ 0#u64 := fun h0 => by
    have h := schedTcbScA H1 hf hk1
    rw [h0, optScA, if_pos rfl] at h
    exact hssc h
  have act2 : σ2.schedulerAction = σ.schedulerAction := by
    have eq := congrArg AbstractState.schedulerAction hE.2.1
    exact eq
  have idle2 : σ2.idleThread = σ.idleThread := (SchedKeepA.step hE).2.2.1
  rw [recvSendSelectedDonateA (ar := ar) s1 a t f r dd hr0 hgrant hcf hword hftT]
  have hRB : RelIfBound σ1 (specPtr f) :=
    H1.rd _ _ hk1 (Or.inr (Or.inr (Or.inl ⟨_, _, hst, htmo⟩)))
  refine WP.spec_mono (reply_push_calleeScFpA a H1 P PE E1 S1 (sc := L.mem s1 (scA f)) hword hr hf ht htf.symm rfl
    ht1 htsc2 hEp1 (H1.notQueued hk1 hnr) hRB (fun u hu => hAct u (act2.symm.trans (hact.symm.trans hu)))
    (fun h => hIdle (h.trans (hidle.trans idle2)))) ?_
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
