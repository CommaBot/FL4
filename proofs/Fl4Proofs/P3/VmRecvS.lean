/-
P3 (line mmuAD, Stage 3 step 3.2 order step 2): **`handle_recv` at a pending-switch state at `VmEptState`**
(`VmEptState.handleRecvS`): the copy of VmRecvMidTop's `handleRecvMidV` and its endpoint / notification cells at
`switchThread u` (`CurInv` holds, so there are no N cells), with the post `VEAnyS = VEAnyX ∨ VEAnyR`: the V leaves
(P3/VmEntryS3Recv, VmRecvMidAsm's cells, `recvSigReturnSVE`, `recvIpcWaitReturnSVE`, `recvSendingReturnSV`,
`VmFaultSw`) post `VEAnyX`, the four R cells of P3/VmSwitchRTop post `VEAnyR`; the case hypotheses `hnoret` / "the handler
endpoint has no waiting receiver" are discharged by the case split against the V-post cells. No named premise beyond
`P0.ArchTotal`.
-/
import Fl4Proofs.P3.VmRecvMidTop
import Fl4Proofs.P3.VmSwitchRTop
import Fl4Proofs.P3.VmFaultSw
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **Some `VmEptState` or some `VmEptStateR`** (the post of the cells of a pending switch). -/
def VEAnyS (AR : A → Fl4Spec.Cr3 → Prop) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  VEAnyX (L := L) arI AR s a σ ∨ VEAnyR (L := L) arI AR s a σ

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

theorem VEAny_toS {m : Result (S × A)} {Y : Set (Unit × Fl4Spec.State Unit)}
    (h : m ⦃ r => ∃ z ∈ Y, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) :
    m ⦃ r => ∃ z ∈ Y, VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono h fun _ ⟨z, hz, h⟩ => ⟨z, hz, Or.inl h⟩

theorem VEAnyR_toS {m : Result (S × A)} {Y : Set (Unit × Fl4Spec.State Unit)}
    (h : m ⦃ r => ∃ z ∈ Y, VEAnyR (L := L) arI AR r.1 r.2 z.2 ⦄) :
    m ⦃ r => ∃ z ∈ Y, VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono h fun _ ⟨z, hz, h⟩ => ⟨z, hz, Or.inr h⟩

theorem VMidF.curInv_sw (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hsw : ∃ u, σ.schedulerAction = .switchThread u) : CurInv σ :=
  J.curInv (by obtain ⟨u, h⟩ := hsw; rw [h]; intro e; cases e)

/-- Resolve an endpoint receive that completes its active bound notification, with a null or free reply (pending switch). -/
theorem VmEptState.recvIpcActCaseSVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hF : VMidF σ) (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (blocking : Bool)
    (p b : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hAct : RecvIpcActCase (L := L) ct s σ rc) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  apply VEAny_toS
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xe, hke⟩ := hEp
  obtain ⟨⟨xt, np, xn, badge, hkt, hbn, hkn, hactive⟩, hrr⟩ := hAct
  obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
  obtain ⟨rv, hra⟩ := B.recvReplyArg hRc hrr
  have hC : CurInv σ := B.curInv (by obtain ⟨u, h⟩ := hsw; rw [h]; intro e; cases e)
  have hxt := hI.1.toE.at_tcb ht hkt
  have hb : optRef (L.mem s (tBoundA ct)) = some n.bv := hxt.bound.symm.trans hbn
  have hb0 : L.mem s (tBoundA ct) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hb; cases hb
  have hbound : L.mem s (tBoundA ct) = n := by
    rw [Notif.optRef_ne hb0] at hb
    exact P1.eq_of_bv (Option.some.inj hb)
  have hst : stOf (L.mem s) n = obj.NTFN_ACTIVE :=
    stOf_active (T := Z.T) (hactive ▸ (hI.1.toN.at_ntfn hn hkn).obj) rfl
  let rights := rightsOf sd true g gr
  rw [show absCap (.Endpoint p b sd true g gr) = .endpointCap p.bv b.bv rights from rfl,
    receiveIpc_active b.bv rights blocking (replyArg_spec B.ip.e hI.1.toE hra) hkt hbn hke hkn hactive]
  exact receive_ipc_preA s a ct p b sd true g gr blocking rc rc' rv hra hbound
    (by rw [← hbound]; exact hb0) hst (J.recvActiveMidVE hAT ht hcur hC hF.ni hF.run hF.nsw hnq hn hkn hactive blocking b.bv rights).2

set_option maxHeartbeats 16000000 in
/-- The blocking endpoint receive at a pending switch: an SC return ends in `VEAnyX`, the others in `VEAnyR`. -/
theorem VmEptState.recvIpcWaitCaseSV
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hF : VMidF σ) (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (blocking : Bool)
    (p b : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHeld : JHeld (L := L) Z.th s (.Endpoint p b sd true g gr))
    (hReply : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hWait : RecvIpcBlockCase (L := L) ct blocking s σ p rc ∨ RecvIpcBoundCase (L := L) ct blocking s σ p rc) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  by_cases hret : ∃ xt np xn, σ.kheap ct.bv = some (.tcb xt) ∧ xt.tcbBoundNotification = some np ∧
      σ.kheap np = some (.notification xn) ∧ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none)
  · obtain ⟨xt, np, xn, hkt, hb, hkn, hr⟩ := hret
    rcases hWait with hBl | hBd
    · exfalso
      have := hBl.2.1 xt hkt
      rw [this] at hb; cases hb
    · refine VEAny_toS (J.recvIpcWaitReturnSVE hF hsw hnq ht hcur blocking p b sd g gr rc rc' hEp hRc hHeld hReply hBd
        (fun xt' np' xn' h1 h2 h3 => ?_))
      rw [hkt] at h1; cases h1
      rw [hb] at h2; cases h2
      rw [hkn] at h3; cases h3
      exact hr
  · exact VEAnyR_toS (J.recvIpcWaitCaseSVE hF hsw hnq ht hcur blocking p b sd g gr rc rc' hEp hRc hHeld hReply hWait
      (fun xt np xn h1 h2 h3 h => hret ⟨xt, np, xn, h1, h2, h3, h⟩))

set_option maxHeartbeats 8000000 in
/-- The free-reply endpoint receive at a pending switch. -/
theorem VmEptState.recvFreeEndpointSV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hF : VMidF σ)
    (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (blocking : Bool) (e cb : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap e.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hFree : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64)
    (hSender : ∀ s' σ' Z' [VxE Z'] Ac' Lst',
      RecvCtxReached (L := L) ct blocking s σ s' σ' →
      VmEptState (L := L) arI V X XL AR Z' H Cs Ac' Lst' D s' a σ' →
      RecvSenderLeaves (L := L) arI AR Z' s' a σ' ct e cb sd g gr blocking rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  by_cases hPoll : RecvIpcPollCase (L := L) ct blocking s σ e rc
  · exact VEAny_toS (J.recvIpcPollCaseVE ht blocking e cb sd g gr rc rc' hEp hRc hPoll)
  by_cases hAct : RecvIpcActCase (L := L) ct s σ rc
  · exact J.recvIpcActCaseSVE hAT hF hsw hnq ht hcur blocking e cb sd g gr rc rc' hEp hRc hAct
  by_cases hWait : RecvIpcBlockCase (L := L) ct blocking s σ e rc ∨ RecvIpcBoundCase (L := L) ct blocking s σ e rc
  · exact J.recvIpcWaitCaseSV hF hsw hnq ht hcur blocking e cb sd g gr rc rc' hEp hRc hHd hHr hWait
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb ct ht
  have hrun := hF.run xt (by rw [hcur]; exact hkt)
  have hq : ∀ d p, ct.bv ∉ σ.readyQueues d p := by rw [← hcur]; exact hnq
  have hC : CurInv σ := B.curInv (by obtain ⟨u, h⟩ := hsw; rw [h]; intro e; cases e)
  have hrl : ct.bv ∉ σ.releaseQueue := by rw [← hcur]; exact hC.notRel
  have hbN : xt.tcbBoundNotification = none ∨ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ Fl4Spec.isActive xn = false := by
    cases hbn : xt.tcbBoundNotification with
    | none => exact Or.inl rfl
    | some n =>
      obtain ⟨xn, hkn⟩ := B.sv.tcbNtfn ct.bv xt n hkt hbn
      refine Or.inr ⟨n, xn, rfl, hkn, ?_⟩
      cases hxo : xn.ntfnObj with
      | activeNtfn b => exact (hAct ⟨⟨xt, n, xn, b, hkt, hbn, hkn, hxo⟩, hFree⟩).elim
      | idleNtfn => simp [Fl4Spec.isActive, hxo]
      | waitingNtfn q => simp [Fl4Spec.isActive, hxo]
  have hkSend : ∃ queue, σ.kheap e.bv = some (.endpoint (.sendEP queue)) := by
    by_contra hSend
    have hn : ∀ x, σ.kheap e.bv = some (.endpoint x) → ∀ queue, x ≠ .sendEP queue := by
      rintro x hx q rfl
      exact hSend ⟨q, hx⟩
    cases blocking
    · refine hPoll ⟨rfl, ?_, hn, hFree⟩
      intro xt' hkt'
      rw [hkt] at hkt'
      cases hkt'
      exact hbN
    · rcases hbN with hb | ⟨n, xn, hb, hkn, hna⟩
      · refine hWait (Or.inl ⟨rfl, ?_, hn, hFree⟩)
        intro xt' hkt'
        rw [hkt] at hkt'
        cases hkt'
        exact hb
      · exact hWait (Or.inr ⟨rfl, ⟨xt, n, xn, hkt, hb, hkn, hna⟩, hn, hFree⟩)
  obtain ⟨queue, hk⟩ := hkSend
  obtain ⟨ee, he, eq⟩ := B.obj.ep _ (.sendEP queue) hk
  rw [Sched.bv_inj eq] at he
  obtain ⟨rv, hra⟩ := B.checkedFreeArg hRc hFree
  by_cases hReturn : blocking = true ∧ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none
  · obtain ⟨rfl, np, xn, hb, hkn, hsc⟩ := hReturn
    have hna : Fl4Spec.isActive xn = false := by
      rcases hbN with h | ⟨n', xn', hb', hkn', h⟩
      · rw [hb] at h
        cases h
      · rw [hb] at hb'
        cases hb'
        rw [hkn] at hkn'
        cases hkn'
        exact h
    obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
    exact VEAny_toS (J.recvSendingReturnSV ht he hcur hF hC hsw hnq hkt hn hkn hb hna hsc hk hra hHd hHr
      (fun s' σ' Ac' Lst' hread hc hs J' =>
        hSender s' σ' (Z.mv Z.G Z.vs) Ac' Lst' (Or.inr ⟨n, rfl, hread, hc, hs⟩) J'))
  · have hno : RecvNoReturn ct blocking σ := by
      intro xt' hkt'
      rw [hkt] at hkt'
      cases hkt'
      rcases hbN with hb | ⟨n, xn, hb, hkn, hna⟩
      · exact Or.inl hb
      · exact Or.inr ⟨n, xn, hb, hkn, hna, fun hbl hsc => hReturn ⟨hbl, n, xn, hb, hkn, hsc⟩⟩
    obtain ⟨u, hu⟩ := hsw
    exact VEAny_toS (J.recvSendingNoReturnV ht he hcur hkt hrun
      (Or.inr (Or.inr ⟨u, hu, fun h => hF.nsw (by rw [hu, hcur, h])⟩)) hq hrl hk hno
      hra hHd hHr
      (hSender s σ Z Ac Lst (Or.inl ⟨rfl, rfl⟩) J))

set_option maxHeartbeats 8000000 in
/-- The endpoint leaf of receive at a pending switch. -/
theorem VmEptState.recvEndpointReachedSV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hF : VMidF σ)
    (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (blocking : Bool) (e cb : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap e.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hSender : RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e cb sd g gr blocking rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  by_cases hFree : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64
  · exact J.recvFreeEndpointSV hAT ht hcur hF hsw hnq blocking e cb sd g gr rc rc' hEp hRc hHd hHr hFree
      (fun s' σ' Z' [VxE Z'] Ac' Lst' hCtx J' =>
        hSender V X XL Z' Ac' Lst' D s' a σ' ⟨s, σ, Or.inl ⟨rfl, rfl, rfl⟩, hCtx⟩ J')
  rcases hRc with ⟨hr, -⟩ | ⟨hcr, q, g', rfl, xr, hkr⟩
  · exact (hFree (Or.inl hr)).elim
  · have hne : L.mem s (Endp.rTcbA q) ≠ 0#u64 := fun h => hFree (Or.inr ⟨q, g', rfl, h⟩)
    refine J.recvIpcLinkedS (P := VEAnyS (L := L) arI AR) ht hcur hF hsw hnq blocking e cb sd g gr q g' rc' hcr hEp hkr hHd
      (hHr q g' rfl) hne ?_
    intro i V' Ac' Lst' s' a' σ' hread hi0 hiNe hc hs J' hcur' hF' hsw' hnq' hEp' hx h0' hHd' hHr'
    obtain ⟨xr', hkr', -⟩ := hx
    exact J'.recvFreeEndpointSV hAT ht hcur' hF' hsw' hnq' blocking e cb sd g gr (.Reply q g') rc' hEp'
      (Or.inr ⟨hcr, q, g', rfl, xr', hkr'⟩) hHd' (fun _ _ _ => hHr') (Or.inr ⟨q, g', rfl, h0'⟩)
      (fun s2 σ2 Z2 [VxE Z2] Ac2 Lst2 hCtx J2 =>
        hSender V X XL Z2 Ac2 Lst2 D s2 a' σ2
          ⟨s', σ', Or.inr ⟨q, g', i, rfl, hread, hi0, hiNe, hc, hs⟩, hCtx⟩ J2)

set_option maxHeartbeats 8000000 in
/-- **The notification arm of receive at a pending switch.** -/
theorem VmEptState.recvNtfnSVE (hAT : P0.ArchTotal arI)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hF : VMidF σ)
    (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {n : U64} (hn : n ∈ Z.N) {x : Fl4Spec.Notification} (hk : σ.kheap n.bv = some (.notification x))
    (blocking : Bool)
    (hcov : blocking = true → (∀ b, x.ntfnObj ≠ .activeNtfn b) →
      (∀ k, Z.th n = some k → Covered (L.mem s) Z.G n.val (n.val + max (objSize k) 1)) ∧
      (∀ k, H n = some k → Covered (L.mem s) Z.G n.val (n.val + 2 ^ k.bits)))
    (cb : Fl4Spec.Badge) (rt : Fl4Spec.CapRights) :
    notification.receive_signal st arI s a t n blocking ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveSignal (Z := Unit) t.bv (.notificationCap n.bv cb rt) blocking σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hC : CurInv σ := B.curInv (by obtain ⟨u, h⟩ := hsw; rw [h]; intro e; cases e)
  by_cases hs : ∃ badge, x.ntfnObj = .activeNtfn badge
  · obtain ⟨badge, hactive⟩ := hs
    exact VEAny_toS (J.recvActiveMidVE hAT ht hcur hC hF.ni hF.run hF.nsw hnq hn hk hactive blocking cb rt).1
  have hna : ∀ badge, x.ntfnObj ≠ .activeNtfn badge := fun badge h => hs ⟨badge, h⟩
  cases blocking
  · exact VEAny_toS (J.recvSigPollVE ht hn hk hna cb rt)
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb t ht
  have hk' : σ.kheap σ.curThread = some (.tcb xt) := by rw [hcur]; exact hkt
  by_cases hret : x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none
  · have hsc : x.ntfnSc = some σ.curSc := by
      obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
      rw [hk'] at hkc
      cases hkc
      exact hret.1.trans hscc
    exact VEAny_toS (J.recvSigReturnSVE ht hcur hF hsw hnq hn hk hna hsc (hcov rfl hna) cb rt)
  · exact VEAnyR_toS (J.recvSigBlockSVE hAT ht hcur hF hsw hnq hn hk hna (fun xt' hkt' => by
      rw [hkt] at hkt'
      cases hkt'
      exact hret) (hcov rfl hna) cb rt)

set_option maxHeartbeats 4000000 in
/-- **`handle_recv` at a pending-switch state.** -/
theorem VmEptState.handleRecvS [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hF : VMidF σ)
    (hsw : ∃ u, σ.schedulerAction = .switchThread u)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (blocking canReply : Bool)
    (hSender : ∀ e b sd g gr rc rc',
      (∃ x, σ.kheap e.bv = some (.endpoint x)) →
      ((rc = .Null ∧ rc' = .nullCap) ∨
        (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x))) →
      JHeld (L := L) Z.th s (.Endpoint e b sd true g gr) →
      (∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) →
      RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e b sd g gr blocking rc rc') :
    syscall.handle_recv st arI s a blocking canReply ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) blocking canReply σ).1,
        VEAnyS (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hnq := hF.nq
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨htcb, xs, hks⟩ := B.xtop.curTcb hcur
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  have hxs := hI.1.toE.at_tcb hctT hks
  have hR := B.xtop.rel.2.1.1
  have hV := B.xtop.rel.2.1.2.1
  refine handle_recv_refinesH (VEAnyS (L := L) arI AR) (JHeld (L := L) Z.th s) s a σ
    blocking canReply ct hct hcur hks
    (by rw [← regIdx_cap]; exact hxs.regs _)
    (by rw [← regIdx_reply]; exact hxs.regs _)
    (fun cptr => lookup_cap_refines Z.th s σ hR hV ct htcb cptr)
    (fun cptr => WP.spec_mono (lookup_cap_held Z.th s σ hR hV ct htcb cptr) fun r hr c hc => ⟨?_, hr c hc⟩)
    ⟨?_, ?_, recv_bound_leaf hI.1 B.obj, ?_⟩
  · obtain ⟨y, hy, hcv⟩ := hr c hc
    obtain ⟨Tr, Cq, hJ⟩ := B.jpl
    cases c with
    | Endpoint p b x1 x2 x3 x4 =>
      obtain ⟨xe, hke, -⟩ := hI.1.ep p (B.hset.1 p ((hJ.typed _ hy).1 p b x1 x2 x3 x4 hcv))
      exact ⟨xe, hke⟩
    | Reply p g =>
      obtain ⟨xr, hkr, -⟩ := hI.1.reply p (B.hset.2.2 p ((hJ.typed _ hy).2.2 p g hcv))
      exact ⟨xr, hkr⟩
    | Notification p b w r =>
      obtain ⟨xn, hkn, -⟩ := hI.1.ntfn p (B.capN ⟨y, b, w, r, hy, hcv⟩).1
      exact ⟨xn, hkn⟩
    | _ => trivial
  · intro p b sd g gr rc rc' hEp hRc hHeld hReply
    by_cases hPoll : RecvIpcPollCase (L := L) ct blocking s σ p rc
    · exact VEAny_toS (J.recvIpcPollCaseVE hctT blocking p b sd g gr rc rc' hEp hRc hPoll)
    · by_cases hAct : RecvIpcActCase (L := L) ct s σ rc
      · exact J.recvIpcActCaseSVE hAT hF hsw hnq hctT hcur blocking p b sd g gr rc rc' hEp hRc hAct
      · exact J.recvEndpointReachedSV hAT hctT hcur hF hsw hnq blocking p b sd g gr rc rc' hEp hRc hHeld hReply
          (hSender p b sd g gr rc rc' hEp hRc hHeld hReply)
  · rintro p b w rd ac hcr ⟨x, hk⟩ hh
    obtain ⟨n, hn, h⟩ := B.obj.ntfn _ x hk
    rw [Sched.bv_inj h] at hn
    rw [hcr.abs]
    refine J.recvNtfnSVE hAT hctT hcur hF hsw hnq hn hk blocking (fun _ _ => ?_) b.bv (rightsOf w rd false false)
    obtain ⟨y, hy, hcv⟩ := hh
    have hHn : H p = some .ntfn := B.zH.2.2.2 p hn
    have hfit := B.kern.heap.fits p _ hHn
    simp only [P1.HKind.bits] at hfit
    exact B.cover_cap (P1.WritesIn.refl s _) hy (by rw [capAt_capV, hcv]) (fun h => by cases h)
      (ok_inj (phys_eq _).symm) rfl (range_ntfn p b w rd hfit) fun k hk' => by
        rw [hHn] at hk'; cases hk'
        exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
  · intro cptr lf lf' h
    obtain ⟨u0, hu0⟩ := hsw
    exact WP.spec_mono (J.handleFaultSV hAT hF hu0 hct (fun e => hF.nsw (by rw [hu0, hcur, e])) (f := .Cap cptr true lf)
      (f' := .capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) true lf')
      (FaultCorrG.cap ⟨cptr, true, lf, lf', rfl, by rw [ofBl_toBl64], h⟩))
      fun _ ⟨z, hz, _, hJ⟩ => ⟨z, hz, hJ⟩

end

end

end Fl4Proofs.P3
