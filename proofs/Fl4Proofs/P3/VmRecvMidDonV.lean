/-
P3 (line mmuAD, Stage 3 step 3.2 order step 1): **the SC-donating active-notification cells at `VmEptState`** and the
notification arm of the receive over all of them. `VMidF.inv_or_N` (a resumed or choose mid state has `CurInv`, or is
a choose state with an SC-less current thread: the native `MidN`); `VmEptState.recvSigDonMVE` / `recvIpcActDMVE`
(P3/VmRecvMidDon's `JAtZB.recvSigDonMB` / `recvIpcActDMB` through `VmEptState.ofNat`, donating or not);
`VmEptState.recvNtfnMVE`: the notification arm at a resumed or choose mid state (SC return iff `ntfnSc = tcbSc ≠ none`),
no `CurInv` hypothesis any more. No named premise beyond `P0.ArchTotal` and the platform's `MIN_BUDGET` (`hmb`, [P]).
-/
import Fl4Proofs.P3.VmRecvMidDon
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- A resumed or choose mid state has `CurInv`, or is a choose state with an SC-less current thread (native `MidN`). -/
theorem VMidF.inv_or_N {σ : Fl4Spec.State Unit} (hF : VMidF σ)
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread) :
    CurInv σ ∨ (σ.schedulerAction = .chooseNewThread ∧
      ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none) := by
  rcases hsa with h | h
  · exact Or.inl (J.curInv (by rw [h]; intro e; cases e))
  · rcases hF.cho h with hC | h0
    · exact Or.inl hC
    · exact Or.inr ⟨h, h0⟩

/-- **The active-notification receive donating to an SC-less current thread at a choose mid state** (`VmEptState`). -/
theorem VmEptState.recvSigDonMVE (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ) (hch : σ.schedulerAction = .chooseNewThread)
    (hN : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    {b0 : Fl4Spec.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blocking : Bool) (cb : Fl4Spec.Badge) (cr : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb cr) blocking σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.recvSigDonMB hAT hmb ht hcur hF hch hN hn hk hact blocking cb cr)
    fun _ ⟨z, hz, B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩

/-- **The endpoint receive completing an active bound notification, donating to an SC-less current thread at a choose
mid state** (`VmEptState`). -/
theorem VmEptState.recvIpcActDMVE (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ) (hch : σ.schedulerAction = .chooseNewThread)
    (hN : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = none)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt))
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (hbn : xt.tcbBoundNotification = some n.bv) {b0 : Fl4Spec.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blk : Bool) {e : U64} {xe : Fl4Spec.Endpoint} (hke : σ.kheap e.bv = some (.endpoint xe))
    (cb : U64) (c1 c2 c3 c4 : Bool)
    {rc : capability.Cap} {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) blk rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) blk rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.recvIpcActDMB hAT hmb ht hcur hF hch hN hkt hn hk hbn hact blk hke cb c1 c2 c3 c4 hrc b rights)
    fun _ ⟨z, hz, B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩

set_option maxHeartbeats 8000000 in
/-- **The notification arm of the receive at a resumed or choose mid state.** The SC return is taken exactly when the
notification's SC is the receiver's own (`ntfnSc = tcbSc ≠ none`); an active notification is received keeping the
current SC (`CurInv`) or, for an SC-less current thread at choose, by the donating cell. -/
theorem VmEptState.recvNtfnMVE (hAT : P0.ArchTotal arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ)
    (hsa : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (blocking : Bool)
    (hcov : blocking = true → (∀ b, x.ntfnObj ≠ .activeNtfn b) →
      (∀ k, Z.th n = some k → Covered (L.mem s) Z.G n.val (n.val + max (objSize k) 1)) ∧
      (∀ k, H n = some k → Covered (L.mem s) Z.G n.val (n.val + 2 ^ k.bits)))
    (cb : Fl4Spec.Badge) (rt : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb rt) blocking σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  by_cases hs : ∃ badge, x.ntfnObj = .activeNtfn badge
  · obtain ⟨badge, hactive⟩ := hs
    rcases hF.inv_or_N B hsa with hC | ⟨hch, hN⟩
    · exact (J.recvActiveMidVE hAT ht hcur hC hF.ni hF.run hF.nsw hnq hn hk hactive blocking cb rt).1
    · exact J.recvSigDonMVE hAT hmb ht hcur hF hch hN hn hk hactive blocking cb rt
  have hna : ∀ badge, x.ntfnObj ≠ .activeNtfn badge := fun badge h => hs ⟨badge, h⟩
  cases blocking
  · exact J.recvSigPollVE ht hn hk hna cb rt
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [hcur]; exact hkt
  by_cases hret : x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none
  · have hC : CurInv σ := by
      rcases hF.inv_or_noSc B hsa hk' with hC | h0
      · exact hC
      · exact absurd (hret.1.trans h0) hret.2
    have hsc : x.ntfnSc = some σ.curSc := by
      obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
      rw [hk'] at hkc
      cases hkc
      exact hret.1.trans hscc
    exact J.recvSigReturnMVE ht hcur hF hC hsa hnq hn hk hna hsc (hcov rfl hna) cb rt
  · refine J.recvSigBlockMVE hAT ht hcur hF hsa hnq hn hk hna (fun xt' hkt' => ?_) (hcov rfl hna) cb rt
    rw [hkt] at hkt'
    cases hkt'
    exact hret

end

end

end Fl4Proofs.P3
