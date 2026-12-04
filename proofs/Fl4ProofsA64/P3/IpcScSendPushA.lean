/-
P3 (AArch64): send to a waiting receiver in the selected donating reply-push
arm. After transfer and unlink, push the reply, then wake the receiver.
[S] Local donor, unchanged receiver affinity and no bound donor VCPU.
The joint caller supplies the released-SC fact at the reply-push result.
`send_ipc_recv_pushDonate_fpA` also gives the write set (`DonFpA`).
-/
import Fl4ProofsA64.P3.IpcScSendWakeA
import Fl4ProofsA64.P3.IpcScFootA
import Fl4ProofsA64.P3.EpSendFpA
import Fl4ProofsA64.P3.SpecFrameIpcA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem sendUnlinkFactsA {σ σ' : State Unit} {t d r : U64} {xt xd : Tcb} {xr : Reply}
    (htd : t ≠ d) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr d))
    {e : ObjRef} {dd : ReceiverPayload} (hst : xd.tcbState = .blockedOnReceive e (some (specPtr r)) dd)
    (hq : ∀ p ∈ E, ∀ z, σ.kheap (specPtr p) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hu : replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ = ({((), σ')}, False)) :
    σ'.kheap (specPtr t) = some (.tcb xt) ∧
    σ'.kheap (specPtr d) = some (.tcb { xd with tcbState := .inactive }) ∧
    (∀ p ∈ E, ∀ z, σ'.kheap (specPtr p) = some (.endpoint z) → specPtr d ∉ z.epQueue) ∧ SchedKeepA σ σ' := by
  have eq := (nd_one_injA (hu.symm.trans (replyUnlinkTcb_eq hkr hback hkd hst))).2
  subst σ'
  have htr : specPtr t ≠ specPtr r :=
    kheap_ne hkt hkr (fun _ h1 h2 => by subst h1; cases h2)
  refine ⟨?_, ?_, ?_, (SchedKeepA.upd _ _ _).trans ((SchedKeepA.upd _ _ _).trans (SchedKeepA.sts _ _))⟩
  · rw [stsAct_kheap, updK_kheap, Function.update_of_ne (fun h => htd (specPtr_inj h)),
      updK_kheap, Function.update_of_ne htr, hkt]
  · rw [stsAct_kheap, updK_kheap, Function.update_self]
  · intro p hp z hz
    rw [stsAct_kheap, updK_kheap] at hz
    have hpd : specPtr p ≠ specPtr d := by intro h; rw [h, Function.update_self] at hz; cases hz
    rw [Function.update_of_ne hpd] at hz
    exact notq_updR hq r { xr with replyTcb := none } p hp z hz

/-- A spec step with one outcome keeps the SC sizes. -/
theorem sszRunA {n : SMonad Unit Unit} [SPresInst n] {σ σ' : State Unit}
    (h : n σ = ({((), σ')}, False)) : SSzA σ σ' :=
  (SPresInst.pres (m := n) σ ((), σ') (by rw [h]; exact Set.mem_singleton _)).2.1

/-- An `Inactive` thread is a wake target of `sendWakeAfterPushA`. -/
theorem nrInactiveA {ts : ThreadState} (h : ts = .inactive) : runnable ts = false ∧ ts ≠ .idleThreadState := by
  subst h; exact ⟨rfl, by decide⟩

/-- `sendWakeAfterPushA`'s write set: the receiver's state word and scheduler words. -/
theorem sendWakeFpA {s : S} {σ : State Unit} (a : A)
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {d : U64} (hd : d ∈ Z.T) (hon : L.mem s (affA d) = L.cpu s)
    {x : Tcb} (hk : σ.kheap (specPtr d) = some (.tcb x))
    (hst : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (hb : RelIfBoundSc σ (specPtr d)) :
    wakeAfterReplyPushA (st := st) s a d ⦃ out =>
      WritesIn st s out.1 (fun b => b = stA d ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hS : IpcSchedRelA st Z m κ s σ := ⟨Z.Q, Z.R, H⟩
  have hnr : runnable x.tcbState = false := hst.1
  have nIdle : x.tcbState ≠ .idleThreadState := hst.2
  have hNB := NoBlockE.updT hk { x with tcbState := .running } (Or.inr (Or.inl ⟨rfl, nIdle, Or.inr hb⟩))
  unfold wakeAfterReplyPushA
  refine WP.spec_bind (WP.spec_and
    (set_thread_state_relF O F PE s σ HE hS hd hk hq .running (by decide) sched.TS_RUNNING
      (by unfold sched.TS_RUNNING; rfl) hNB)
    (set_thread_state_fpA O.to0 F.to0 PE hS s σ HE (WritesIn.refl _ _) (EpStep.refl _) hd hk hq .running (by decide)
      sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
  rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
  refine WP.spec_mono (send_tail_fpA O F a hS hd hon hS hk hnr hq hR5 hS5) fun r hr => ?_
  exact WritesIn.schedA F hw5 ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)) (B := fun _ => False)
    (hr.mono fun _ h => Or.inr h) (fun _ h => h.elim) (fun _ h => Or.inr h)

set_option maxHeartbeats 250000 in
private theorem sendRecvDonateAfterUnlinkA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t d : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (ht : t ∈ Z.T) (hd : d ∈ Z.T) (htd : t ≠ d) {xt xd : Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hsf : L.mem s (scA t) = sc) (hsd : L.mem s (scA d) = 0#u64)
    (hfon : L.mem s (affA t) = L.cpu s) (hon : L.mem s (affA d) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hRun : SndRunA σ (specPtr t) xt)
    (hInact : xd.tcbState = .inactive)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (call g gr : Bool) (hcf : call = true ∨ xt.tcbFault ≠ none) (hg : g = true ∨ gr = true)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    sendRecvAfterUnlinkA (st := st) (ar := ar) s a t d r call g gr true ⦃ out => out.2 = a ∧
      ∃ σ', (do
        replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true
        setThreadState (specPtr d) .running
        specSendTailA (specPtr d)) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        WritesIn st s out.1 (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ b = stA t ∨
          b = tReplyA t ∨ b = stA d ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have hFault : call = true ∨ L.mem s (tFaultA t) ≠ fl4_abi.consts.fault.NullFault :=
    hcf.imp id (fun hn he => by
      unfold fl4_abi.consts.fault.NullFault at he
      exact hn ((HE.at_tcb ht hkt).fault0.mp he))
  rw [sendRecvSelectedPushA s a t d r call g gr true hr0 hg hFault]
  have hEp := not_queued_codeA HE ht hkt (runnable_codeA hRun.1)
  have hRB : RelIfBound σ (specPtr t) := H.rd _ _ hkt (Or.inl hRun.1)
  refine WP.spec_bind (reply_push_donateFpA a H P PE HE HS hc hsc0 hr hi ht hd htd hsf hsd hfon hmig
    hV hni hEp hRun.2.1 hRB hRun.2.2.1 hRun.2.2.2 hpost) ?_
  rintro ⟨s4, a4⟩ ⟨rfl, σ4, hp, ⟨Q4, R4, H4⟩, E4, S4, V4, w4⟩
  obtain ⟨x4, hk4, hs4⟩ := V4.tcb (specPtr d) (fun eq => htd (specPtr_inj eq).symm) xd hkd
  have hq4 : ∀ e ∈ E, ∀ z, σ4.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨y, hy, _⟩ := HE.ep e he
    have eq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans (V4.ep _ _ hy)))
    exact hq e he z (eq.symm ▸ hy)
  have hon4 : L.mem s4 (affA d) = L.cpu s4 := by rw [H.aff_eq H4 hd hd, H.cpu_eq H4, hon]
  refine WP.spec_mono (WP.spec_and
    (sendWakeAfterPushA a4 H4 P PE E4 S4 hd hon4 hk4 (nrInactiveA (hs4.trans hInact)) hq4 (hpost _ hp))
    (sendWakeFpA a4 H4 P PE E4 hd hon4 hk4 (nrInactiveA (hs4.trans hInact)) hq4 (hpost _ hp))) ?_
  rintro out ⟨⟨ha, σ', hW, E', H', S'⟩, w5⟩
  refine ⟨ha, σ', (nd_bind_one hp _).trans hW, E', H', S', (WritesIn.trans (st := st) w4 w5).mono fun b h => ?_⟩
  rcases h with (h | h | h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl (sszRunA hp) w4.1 h))))

set_option maxHeartbeats 250000 in
private theorem sendRecvNoDonAfterUnlinkA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t d : U64} (hsc0 : sc ≠ 0#u64) (hr : r ∈ R)
    (ht : t ∈ Z.T) (hd : d ∈ Z.T) (htd : t ≠ d) {xt xd : Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hsf : L.mem s (scA t) = sc) (hdsc : xd.tcbSchedContext ≠ none)
    (hon : L.mem s (affA d) = L.cpu s) (hRun : SndRunA σ (specPtr t) xt)
    (hInact : xd.tcbState = .inactive)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (call g gr : Bool) (hcf : call = true ∨ xt.tcbFault ≠ none) (hg : g = true ∨ gr = true)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    sendRecvAfterUnlinkA (st := st) (ar := ar) s a t d r call g gr true ⦃ out => out.2 = a ∧
      ∃ σ', (do
        replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true
        setThreadState (specPtr d) .running
        specSendTailA (specPtr d)) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ b = stA t ∨
          b = tReplyA t ∨ b = stA d ∨ MWrA (st := st) Z m σ s b) ⦄ := by
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have hFault : call = true ∨ L.mem s (tFaultA t) ≠ fl4_abi.consts.fault.NullFault :=
    hcf.imp id (fun hn he => by
      unfold fl4_abi.consts.fault.NullFault at he
      exact hn ((HE.at_tcb ht hkt).fault0.mp he))
  rw [sendRecvSelectedPushA s a t d r call g gr true hr0 hg hFault]
  have hEp := not_queued_codeA HE ht hkt (runnable_codeA hRun.1)
  have hRB : RelIfBound σ (specPtr t) := H.rd _ _ hkt (Or.inl hRun.1)
  refine WP.spec_bind (reply_push_calleeScFpA a H P PE HE HS hsc0 hr ht hd htd hsf hkd hdsc hEp hRun.2.1 hRB
    hRun.2.2.1 hRun.2.2.2) ?_
  rintro ⟨s4, a4⟩ ⟨rfl, σ4, hp, ⟨Q4, R4, H4⟩, E4, S4, V4, w4⟩
  obtain ⟨x4, hk4, hs4⟩ := V4.tcb (specPtr d) (fun eq => htd (specPtr_inj eq).symm) xd hkd
  have hq4 : ∀ e ∈ E, ∀ z, σ4.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨y, hy, _⟩ := HE.ep e he
    have eq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans (V4.ep _ _ hy)))
    exact hq e he z (eq.symm ▸ hy)
  have hon4 : L.mem s4 (affA d) = L.cpu s4 := by rw [H.aff_eq H4 hd hd, H.cpu_eq H4, hon]
  refine WP.spec_mono (WP.spec_and
    (sendWakeAfterPushA a4 H4 P PE E4 S4 hd hon4 hk4 (nrInactiveA (hs4.trans hInact)) hq4 (hpost _ hp))
    (sendWakeFpA a4 H4 P PE E4 hd hon4 hk4 (nrInactiveA (hs4.trans hInact)) hq4 (hpost _ hp))) ?_
  rintro out ⟨⟨ha, σ', hW, E', H', S'⟩, w5⟩
  refine ⟨ha, σ', (nd_bind_one hp _).trans hW, E', H', S', (WritesIn.trans (st := st) w4 w5).mono fun b h => ?_⟩
  rcases h with (h | h | h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl (sszRunA hp) w4.1 h))))

variable (st Z m R Bf) in
/-- The write set of the donating send: `send_ipc_recv_fpA`'s (`SendFpA`), reply objects' words and the sender's
reply word. -/
def DonFpA (σ : State Unit) (s : S) (t e d b : U64) : Prop :=
  SendFpA st Z.T R Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d True b ∨
    (∃ r ∈ R, r.val ≤ b.val ∧ b.val < r.val + 32) ∨ b = tReplyA t

set_option maxHeartbeats 400000 in
/-- Send to a waiting receiver, push the reply with SC donation, and wake the receiver.

[S] The donor is on the current core with no bound VCPU, and the receiver
is already on the SC's core. See FL4 `endpoint.rs:92–112`, `ipc.rs:167–181`,
`schedcontext.rs:65–78` and seL4 `schedcontext.c:331–349`.
-/
theorem send_ipc_recv_pushDonate_fpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (badge : U64) (g gr blk call : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ fault, xt.tcbFault = some fault ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt fault)
    {sc r : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hfs : L.mem s (scA t) = sc) (hd0 : L.mem s (scA d) = 0#u64)
    (hfon : L.mem s (affA t) = L.cpu s) (hon : L.mem s (affA d) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {dd : ReceiverPayload}
    (hRecv : xd.tcbState = .blockedOnReceive (specPtr e) (some (specPtr r)) dd)
    (hcf : call = true ∨ xt.tcbFault ≠ none) (hg : g = true ∨ gr = true)
    (hReleased : ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d)
        (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d)) :
    endpoint.send_ipc st ar s a blk call badge g gr true t e ⦃ out => out.2 = a ∧
      ∃ σ', sendIpc (Z := Unit) blk call badge.bv g gr true (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have htSpec : xt.tcbSchedContext = some (scNameA m sc) := by
    rw [schedTcbScA H ht hkt, hfs, optScA, if_neg hsc0]
    rfl
  have hdSpec : xd.tcbSchedContext = none := by
    rw [schedTcbScA H hd hkd, hd0, optScA, if_pos (show (0#u64 : U64) = 0#u64 from rfl)]
  refine send_ipc_recvContA O PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩ hSt hVld hC hNative hoff ht
    ((H.thT t).2 ht) hkt (runnable_codeA hRun.1).1 he hk ((H.thT d).2 hd) hkd hu hrep
    badge g gr blk call true hcase ?_
  intro s1' s2 σ2 x2 rep dd' σ1' _ htd hde hS1 E2 hS2 hW hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2 hrr hq2 hT hfp
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hrep' : rep = some (specPtr r) := by
    have eq := hstd.symm.trans hRecv
    injection eq
  subst rep
  obtain ⟨Q2, R2, H2⟩ := hS2
  obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
  have HS2 := endpointStackFrameA H.toSchedSRN P PE HE HS hW hE
  have hi2 := endpointKeepsIsolatedA H.toSchedSRN P PE hr hi hW
  have hv2 := (endpointKeepsVcpuA (Z := Z) PE ht hW).trans hV
  have hdSpec2 := (epStepTcbScA hE hkd hkd2).trans hdSpec
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have hword : L.mem s2 (tReplyA d) = r := by
    obtain ⟨_, eq⟩ := optRef_some ((E2.at_tcb hd hkd2).recv _ _ _ hst2).1
    exact specPtr_inj eq
  unfold sendRecvAfterTransferA
  rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec (L := L) s2 d), bind_ok, hword, if_pos (bne_iff_ne.mpr hr0)]
  have wu : ipc.reply_unlink st s2 r d ⦃ s3 => WritesIn st s2 s3
      (fun b => (∃ q ∈ R, b = rTcbA q) ∨ b = stA d ∨ MWrA (st := st) Z m σ2 s2 b) ⦄ := by
    have h := send_recv_reply_fpA O.to0 F.to0 PE hS1 E2 hW2 hE2 hd hfr2 (fun h => htd (specPtr_inj h)) hkd1 hkd2 hstd hst2
      hrr hq2 r hword.symm
    rwa [if_pos (bne_iff_ne.mpr hr0)] at h
  refine WP.spec_bind (WP.spec_and (unlinkReplyRelFrameA H2 P PE E2 HS2 hd hr hi2 hkd2 hkr hback
    (Or.inr ⟨_, _, hst2⟩) hq2) wu) ?_
  rintro s3 ⟨⟨σ3, hU, H3, E3, S3, I3, V3⟩, w3⟩
  obtain ⟨hkt3, hkd3, hq3, keep3⟩ := sendUnlinkFactsA htd hkt2 hkd2 hkr hback hst2 hq2 hU
  obtain ⟨hsf3, hsd3⟩ := pushAfterBlockScWordsA H3 ht hd hsc0 hni hkt3 hkd3 htSpec hdSpec2
  have hfon3 : L.mem s3 (affA t) = L.cpu s3 := by rw [H.aff_eq H3 ht ht, H.cpu_eq H3, hfon]
  have hon3 : L.mem s3 (affA d) = L.cpu s3 := by rw [H.aff_eq H3 hd hd, H.cpu_eq H3, hon]
  have hmig3 : L.mem s3 (affA d) = L.mem s3 (scCoreA sc) := by
    rw [H.aff_eq H3 hd hd, H3.scCore sc hc, ← H.scCore sc hc, hmig]
  have hRun3 := hRun.keep ((SchedKeepA.step hE).trans keep3)
  have spec := sendIpc_recv_pushSpecA hk hkd hde hstd blk call badge.bv g gr true hT hU hkt3 hkd3 hcf hg
  refine WP.spec_mono (sendRecvDonateAfterUnlinkA a H3 P PE E3 S3 hc hsc0 hr I3 ht hd htd hkt3 hkd3
    hsf3 hsd3 hfon3 hon3 hmig3 ((V3 t ht).trans hv2) hni hRun3 rfl hq3 call g gr hcf hg
    (fun σ4 hp => hReleased σ2 σ3 σ4 hT hU hp)) ?_
  rintro out ⟨ha, σ', hP, E', H', S', w4⟩
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  have hz3 : SSzA σ σ3 := hz2.trans (sszRunA hU)
  have w03 : WritesIn st s s3 (DonFpA st Z m R Bf σ s t e d) :=
    (WritesIn.trans (st := st) hfp w3).mono fun b h => by
      rcases h with h | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz2 hfp.1 h)))))
  refine ⟨ha, σ', spec.trans hP, E', H', S', (WritesIn.trans (st := st) w03 w4).mono fun b h => ?_⟩
  rcases h with h | (h | h | h | h | h)
  · exact h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz3 w03.1 h)))))

/-- `send_ipc_recv_pushDonate_fpA` without the write set. -/
theorem send_ipc_recv_pushDonateA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (badge : U64) (g gr blk call : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ fault, xt.tcbFault = some fault ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt fault)
    {sc r : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hfs : L.mem s (scA t) = sc) (hd0 : L.mem s (scA d) = 0#u64)
    (hfon : L.mem s (affA t) = L.cpu s) (hon : L.mem s (affA d) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {dd : ReceiverPayload}
    (hRecv : xd.tcbState = .blockedOnReceive (specPtr e) (some (specPtr r)) dd)
    (hcf : call = true ∨ xt.tcbFault ≠ none) (hg : g = true ∨ gr = true)
    (hReleased : ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d)
        (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d)) :
    endpoint.send_ipc st ar s a blk call badge g gr true t e ⦃ out => out.2 = a ∧
      ∃ σ', sendIpc (Z := Unit) blk call badge.bv g gr true (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ⦄ :=
  WP.spec_mono (send_ipc_recv_pushDonate_fpA a H P PE HE HS hPl hSt hVld hC hNative hoff ht hkt hRun he hk hd hkd hu hrep badge g gr blk call
    hcase hc hsc0 hr hi hfs hd0 hfon hon hmig hV hni hRecv hcf hg hReleased)
    fun _ ⟨ha, σ', hs, E', H', S', _⟩ => ⟨ha, σ', hs, E', H', S'⟩

set_option maxHeartbeats 400000 in
/-- Send to a waiting receiver with a reply object **that has its own SC** (a call with grant or grant-reply):
the reply is pushed without a donation (`canDonate` is set but the receiver has an SC), the receiver is woken, and
the reply stacks are unchanged. Write set: `DonFpA`. -/
theorem send_ipc_recv_pushNoDon_fpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (badge : U64) (g gr blk call : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ fault, xt.tcbFault = some fault ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt fault)
    {sc r : U64} (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hfs : L.mem s (scA t) = sc) (hdsc : xd.tcbSchedContext ≠ none)
    (hon : L.mem s (affA d) = L.cpu s) (hni : NotIdleScA m (scNameA m sc)) {dd : ReceiverPayload}
    (hRecv : xd.tcbState = .blockedOnReceive (specPtr e) (some (specPtr r)) dd)
    (hcf : call = true ∨ xt.tcbFault ≠ none) (hg : g = true ∨ gr = true)
    (hReleased : ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d)
        (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d)) :
    endpoint.send_ipc st ar s a blk call badge g gr true t e ⦃ out => out.2 = a ∧
      ∃ σ', sendIpc (Z := Unit) blk call badge.bv g gr true (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (DonFpA st Z m R Bf σ s t e d) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have htSpec : xt.tcbSchedContext = some (scNameA m sc) := by
    rw [schedTcbScA H ht hkt, hfs, optScA, if_neg hsc0]
    rfl
  refine send_ipc_recvContA O PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩ hSt hVld hC hNative hoff ht
    ((H.thT t).2 ht) hkt (runnable_codeA hRun.1).1 he hk ((H.thT d).2 hd) hkd hu hrep
    badge g gr blk call true hcase ?_
  intro s1' s2 σ2 x2 rep dd' σ1' _ htd hde hS1 E2 hS2 hW hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2 hrr hq2 hT hfp
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hrep' : rep = some (specPtr r) := by
    have eq := hstd.symm.trans hRecv
    injection eq
  subst rep
  obtain ⟨Q2, R2, H2⟩ := hS2
  obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
  have HS2 := endpointStackFrameA H.toSchedSRN P PE HE HS hW hE
  have hdsc2 : x2.tcbSchedContext ≠ none := by
    rw [epStepTcbScA hE hkd hkd2]; exact hdsc
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have hword : L.mem s2 (tReplyA d) = r := by
    obtain ⟨_, eq⟩ := optRef_some ((E2.at_tcb hd hkd2).recv _ _ _ hst2).1
    exact specPtr_inj eq
  unfold sendRecvAfterTransferA
  rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec (L := L) s2 d), bind_ok, hword, if_pos (bne_iff_ne.mpr hr0)]
  have wu : ipc.reply_unlink st s2 r d ⦃ s3 => WritesIn st s2 s3
      (fun b => (∃ q ∈ R, b = rTcbA q) ∨ b = stA d ∨ MWrA (st := st) Z m σ2 s2 b) ⦄ := by
    have h := send_recv_reply_fpA O.to0 F.to0 PE hS1 E2 hW2 hE2 hd hfr2 (fun h => htd (specPtr_inj h)) hkd1 hkd2 hstd hst2
      hrr hq2 r hword.symm
    rwa [if_pos (bne_iff_ne.mpr hr0)] at h
  have hi2 := endpointKeepsIsolatedA H.toSchedSRN P PE hr hi hW
  refine WP.spec_bind (WP.spec_and (unlinkReplyRelFrameA H2 P PE E2 HS2 hd hr hi2 hkd2 hkr hback
    (Or.inr ⟨_, _, hst2⟩) hq2) wu) ?_
  rintro s3 ⟨⟨σ3, hU, H3, E3, S3, I3, V3⟩, w3⟩
  obtain ⟨hkt3, hkd3, hq3, keep3⟩ := sendUnlinkFactsA htd hkt2 hkd2 hkr hback hst2 hq2 hU
  have hsf3 : L.mem s3 (scA t) = sc := by
    exact pushAfterBlockScWordFA H3 ht hsc0 hni hkt3 htSpec
  have hon3 : L.mem s3 (affA d) = L.cpu s3 := by rw [H.aff_eq H3 hd hd, H.cpu_eq H3, hon]
  have hRun3 := hRun.keep ((SchedKeepA.step hE).trans keep3)
  have spec := sendIpc_recv_pushSpecA hk hkd hde hstd blk call badge.bv g gr true hT hU hkt3 hkd3 hcf hg
  refine WP.spec_mono (sendRecvNoDonAfterUnlinkA a H3 P PE E3 S3 hsc0 hr ht hd htd hkt3 hkd3
    hsf3 hdsc2 hon3 hRun3 rfl hq3 call g gr hcf hg
    (fun σ4 hp => hReleased σ2 σ3 σ4 hT hU hp)) ?_
  rintro out ⟨ha, σ', hP, E', H', S', w4⟩
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  have hz3 : SSzA σ σ3 := hz2.trans (sszRunA hU)
  have w03 : WritesIn st s s3 (DonFpA st Z m R Bf σ s t e d) :=
    (WritesIn.trans (st := st) hfp w3).mono fun b h => by
      rcases h with h | (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz2 hfp.1 h)))))
  refine ⟨ha, σ', spec.trans hP, E', H', S', (WritesIn.trans (st := st) w03 w4).mono fun b h => ?_⟩
  rcases h with h | (h | h | h | h | h)
  · exact h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨trivial, h⟩)))
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz3 w03.1 h)))))

end
end Fl4ProofsA64.P3.Endp
