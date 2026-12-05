/-
P3 (AArch64): receive from a queued caller or faulted sender with a reply object
and a live donation selector. The sender's sporadic check precedes reply_push.
[S] The donor is local, the receiver already has the SC's affinity, and the
donor has no bound VCPU. The joint caller supplies the released-SC fact.
-/
import Fl4ProofsA64.P3.IpcScEndpointRefillA
import Fl4ProofsA64.P3.IpcScEndpointPushProgramA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem faultNotTimeoutA {o : Option Fault} (hn : ∀ b, o ≠ some (.timeout b)) :
    o.elim false isTimeoutFault = false := by
  cases h : o with
  | none => rfl
  | some f =>
    cases f
    all_goals first | rfl | exact (hn _ h).elim

set_option maxHeartbeats 200000 in
private theorem recvSendDonateTailA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f t e : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (ht : t ∈ Z.T) (hft : f ≠ t) {xs xt : Tcb}
    (hk : σ.kheap (specPtr f) = some (.tcb xs)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsf : xs.tcbSchedContext = some (scNameA m sc)) (hst : xt.tcbSchedContext = none)
    (hfon : L.mem s (affA f) = L.cpu s) (hmig : L.mem s (affA t) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {dd : SenderPayload}
    (hstd : xs.tcbState = .blockedOnSend (specPtr e) dd)
    (hcall : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hgrant : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ∀ b, xs.tcbFault ≠ some (.timeout b))
    (hEp : ∀ e' ∈ E, ∀ z, σ.kheap (specPtr e') = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread)
    (hpost : ∀ σ1 σ', ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ = ({((), σ1)}, False) →
      σ1.kheap (specPtr f) = some (.tcb xs) →
      replyPush (Z := Unit) (specPtr f) (specPtr t) (specPtr r) true σ1 = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr t)) :
    recvSendAfterTransferA (st := st) (ar := ar) s a t f r dd ⦃ out => out.2 = a ∧
      ∃ σ1 σ', ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ = ({((), σ1)}, False) ∧
        σ1.kheap (specPtr f) = some (.tcb xs) ∧
        replyPush (Z := Unit) (specPtr f) (specPtr t) (specPtr r) true σ1 = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ⦄ := by
  have hnr : runnable xs.tcbState = false := by rw [hstd]; rfl
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  unfold recvSendAfterTransferA
  refine WP.spec_bind (endpointPushSporadicA H P PE HE HS hf hr hi hk hnr) ?_
  rintro s1 ⟨σ1, hA, H1, E1, S1, I1, V1, keep, ha, hi'⟩
  have hk1 := keep (specPtr f) (.tcb xs) hk (fun _ _ e' => by cases e')
  have ht1 := keep (specPtr t) (.tcb xt) hkt (fun _ _ e' => by cases e')
  have hEp1 : ∀ e' ∈ E, ∀ z, σ1.kheap (specPtr e') = some (.endpoint z) → specPtr f ∉ z.epQueue := by
    intro e' he' z hz
    obtain ⟨x, hx, _⟩ := HE.ep e' he'
    have hx' := keep (specPtr e') (.endpoint x) hx (fun _ _ e'' => by cases e'')
    have hEq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans hx'))
    exact hEp e' he' z (hEq.symm ▸ hx)
  obtain ⟨hsf1, hst1⟩ := pushAfterBlockScWordsA H1 hf ht hsc0 hni hk1 ht1 hsf hst
  have hfon1 : L.mem s1 (affA f) = L.cpu s1 := by rw [H.aff_eq H1 hf hf, H.cpu_eq H1, hfon]
  have hmig1 : L.mem s1 (affA t) = L.mem s1 (scCoreA sc) := by
    rw [H.aff_eq H1 ht ht, H1.scCore sc hc, ← H.scCore sc hc, hmig]
  have hE := E1.at_tcb hf hk1
  have hft0 : dd.senderIsCall = true ∨ L.mem s1 (tFaultA f) ≠ fl4_abi.consts.fault.NullFault :=
    hcall.imp id (fun hn he => by
      unfold fl4_abi.consts.fault.NullFault at he
      exact hn (hE.fault0.mp he))
  have hftT : L.mem s1 (tFaultA f) ≠ fl4_abi.consts.fault.Timeout := by
    intro eq
    unfold fl4_abi.consts.fault.Timeout at eq
    obtain ⟨b, hb⟩ := hE.faultT.mp eq
    exact htmo b hb
  have hword : L.mem s1 (scA f) ≠ 0#u64 := fun e => hsc0 (hsf1.symm.trans e)
  rw [recvSendSelectedDonateA (ar := ar) s1 a t f r dd hr0 hgrant hft0 hword hftT]
  have hRB : RelIfBound σ1 (specPtr f) :=
    H1.rd _ _ hk1 (Or.inr (Or.inr (Or.inl ⟨_, _, hstd, htmo⟩)))
  refine WP.spec_mono (reply_push_donateA a H1 P PE E1 S1 hc hsc0 hr I1 hf ht hft hsf1 hst1
    hfon1 hmig1 (V1.trans hV) hni hEp1 (H1.notQueued hk1 hnr) hRB
    (fun u hu => hAct u (ha.symm.trans hu)) (fun e => hIdle (e.trans hi')) (fun σ' hp => hpost σ1 σ' hA hk1 hp)) ?_
  rintro out ⟨ha', σ', hD, H', E', S'⟩
  exact ⟨ha', σ1, σ', hA, hk1, hD, E', H', S'⟩

set_option maxHeartbeats 300000 in
/-- Receive from a waiting caller or faulted sender and push the reply onto its donated SC.

[S] The sender is on the current core, has no bound VCPU, and the receiver
already has the SC's affinity. See FL4 `endpoint.rs:167–182`, `ipc.rs:167–181`,
`schedcontext.rs:65–78` and seL4 `schedcontext.c:331–349`.
-/
theorem receive_from_sender_pushDonateA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e f : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr f :: q))))
    (hf : f ∈ Z.T) {xs : Tcb} (hks : σ.kheap (specPtr f) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ fault, xs.tcbFault = some fault ∧ FaultOKA (L := L) s f (ipcBufOfA true xt) xs fault)
    {sc r : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hfs : L.mem s (scA f) = sc) (ht0 : L.mem s (scA t) = 0#u64)
    (hfon : L.mem s (affA f) = L.cpu s) (hmig : L.mem s (affA t) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc))
    (hbranch : ∀ d, xs.tcbState = .blockedOnSend (specPtr e) d →
      (d.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧ (d.senderCanGrant = true ∨ d.senderCanGrantReply = true))
    (htmo : ∀ b, xs.tcbFault ≠ some (.timeout b))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread)
    (hReleased : ∀ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e)
        (some (specPtr r)) (specPtr f :: q) σ).1 → RelIfBoundSc σ' (specPtr t)) :
    endpoint.receive_from_sender st ar s a t e r ⦃ out => out.2 = a ∧
      ∃ σ', specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hsSpec : xs.tcbSchedContext = some (scNameA m sc) := by
    rw [schedTcbScA H hf hks, hfs, optScA, if_neg hsc0]
    rfl
  have htSpec : xt.tcbSchedContext = none := by
    rw [schedTcbScA H ht hkt, ht0, optScA, if_pos (show (0#u64 : U64) = 0#u64 from rfl)]
  refine receive_from_senderContA O PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩ hSt hVld hC hNative hoff ht
    ((H.thT t).2 ht) hkt hnb he hk ((H.thT f).2 hf) hks hu r hcase ?_
  intro s2 σ2 dd _ htf hfe hst E2 hS2 hW hE hk2 hq2 hT
  obtain ⟨Q2, R2, H2⟩ := hS2
  obtain ⟨xt2, hkt2, _⟩ := E2.tcb t ht
  have htSpec2 := (epStepTcbScA hE hkt hkt2).trans htSpec
  have HS2 := endpointStackFrameA H.toSchedSRN P PE HE HS hW hE
  have hi2 := endpointKeepsIsolatedA H.toSchedSRN P PE hr hi hW
  obtain ⟨hcall, hgrant⟩ := hbranch dd hst
  have hnt := faultNotTimeoutA htmo
  have hflag : decide (xs.tcbSchedContext ≠ none ∧ ¬ (xs.tcbFault.elim false isTimeoutFault = true)) = true :=
    decide_eq_true ⟨by rw [hsSpec]; exact Option.some_ne_none _, by rw [hnt]; exact Bool.false_ne_true⟩
  have exactArm (σ1 : State Unit)
      (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs.tcbSchedContext σ2 = ({((), σ1)}, False))
      (hx1 : σ1.kheap (specPtr f) = some (.tcb xs)) :
      specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ =
        replyPush (Z := Unit) (specPtr f) (specPtr t) (specPtr r) true σ1 := by
    rw [recvSend_pushSpecA hk hks hfe hst hT hk2 hA hx1 hcall hgrant, hflag]
  have act2 : σ2.schedulerAction = σ.schedulerAction := by
    have eq := congrArg AbstractState.schedulerAction hE.2.1
    exact eq
  have idle2 : σ2.idleThread = σ.idleThread := (SchedKeepA.step hE).2.2.1
  have hon2 : L.mem s2 (affA f) = L.cpu s2 := by rw [H.aff_eq H2 hf hf, H.cpu_eq H2, hfon]
  have hmig2 : L.mem s2 (affA t) = L.mem s2 (scCoreA sc) := by
    rw [H.aff_eq H2 ht ht, H2.scCore sc hc, ← H.scCore sc hc, hmig]
  have hv2 := (endpointKeepsVcpuA (Z := Z) PE hf hW).trans hV
  refine WP.spec_mono (recvSendDonateTailA a H2 P PE E2 HS2 hc hsc0 hr hi2 hf ht htf.symm hk2 hkt2 hsSpec
    htSpec2 hon2 hmig2 hv2 hni hst hcall hgrant htmo hq2 (fun u hu' => hAct u (act2.symm.trans hu'))
    (fun e => hIdle (e.trans idle2)) ?_) ?_
  · intro σ1 σ' hA hx1 hD
    have hm : ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ).1 := by
      rw [exactArm σ1 hA hx1, hD]
      exact Set.mem_singleton _
    exact hReleased σ' hm
  · rintro out ⟨hv, σ1, σ', hA, hx1, hD, E', H', S'⟩
    exact ⟨hv, σ', (exactArm σ1 hA hx1).trans hD, E', H', S'⟩

end
end Fl4ProofsA64.P3.Endp
