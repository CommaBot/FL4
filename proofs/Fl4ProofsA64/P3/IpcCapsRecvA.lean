/-
P3 (aarch64, Stage-3 `hcaps` drop, ruling (b), contract §13.4): **`receive_from_sender` with an extra-cap
transfer** (the `SendEP` arm of `receive_ipc` for a granting, fault-free sender whose message carries extra caps).
`EpRecvSendA.receive_from_senderA` excludes this case (`hcase`); as for the send side (`IpcCapsSendA`), the caps
joint is a new module downstream of `do_ipc_transfer_capsA`. No existing statement changed.

* Spec: **`recvSend_runMemA`** / **`recvSend_inactMemA`** (`recvSend_runA` / `recvSend_inactA` by membership).
* **`receive_from_senderCapsA`**: dequeue, the sender's payload words, `do_ipc_transfer_capsA`, then the tails of
  `receive_from_senderA` from the transfer's post-state (the sender's TCB is kept up to its caps, `XcKhFrA.tcbA`).

Case hypotheses (no named premise): those of `receive_from_senderA` without `hcase` (the sender has no fault) and
those of `do_ipc_transfer_capsA` at the entry state. The post gives an outcome by membership and the footprint
`XcJointFootA`.
-/
import Fl4ProofsA64.P3.IpcCapsSendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Spec
open Fl4Spec
open Classical

/-- `recvSend_runA` by membership (the sender's TCB after the transfer equal up to caps: any `xs2`). -/
theorem recvSend_runMemA {σ : State Unit} {t e sd : ObjRef} {q : List ObjRef} (rep : Option ObjRef)
    (hk : σ.kheap e = some (.endpoint (.sendEP (sd :: q)))) {xs : Tcb} (hks : σ.kheap sd = some (.tcb xs))
    (hse : sd ≠ e) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    {σ2 σ3 σ' : State Unit}
    (hT : ((), σ2) ∈ (doIpcTransfer (Z := Unit) sd (some e) dd.senderBadge dd.senderCanGrant t
      (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd)))).1)
    {xs2 : Tcb} (hks2 : σ2.kheap sd = some (.tcb xs2))
    (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs2.tcbSchedContext σ2 = ({((), σ3)}, False))
    {xs3 : Tcb} (hks3 : σ3.kheap sd = some (.tcb xs3)) (hcall : dd.senderIsCall = false)
    (hf3 : xs3.tcbFault = none)
    (hτ : ((), σ') ∈ (possibleSwitchTo (Z := Unit) sd
      (stsAct (updK σ3 sd (.tcb { xs3 with tcbState := .running })) sd)).1) :
    ((), σ') ∈ (specRecvSendA t e rep (sd :: q) σ).1 := by
  have hks1 : (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))).kheap sd = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hse, hks]
  unfold specRecvSendA
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind']
  rw [show the (sd :: q).head? = sd from rfl, nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])),
    nd_bind_one (getThreadState_eq hks1), hst]
  dsimp only
  rw [nd_pure_bind']
  refine mem_bindA.2 ⟨((), σ2), hT, ?_⟩
  try dsimp only
  rw [nd_bind_one (getTcbObjRef_eq _ hks2), nd_bind_one hA,
    nd_bind_one (threadGet_eq _ hks3), if_neg (by rw [hcall, hf3]; simp), nd_bind_one (setThreadState_eq _ hks3)]
  exact hτ

/-- `recvSend_inactA` by membership. -/
theorem recvSend_inactMemA {σ : State Unit} {t e sd : ObjRef} {q : List ObjRef} (rep : Option ObjRef)
    (hk : σ.kheap e = some (.endpoint (.sendEP (sd :: q)))) {xs : Tcb} (hks : σ.kheap sd = some (.tcb xs))
    (hse : sd ≠ e) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    {σ2 σ3 : State Unit}
    (hT : ((), σ2) ∈ (doIpcTransfer (Z := Unit) sd (some e) dd.senderBadge dd.senderCanGrant t
      (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd)))).1)
    {xs2 : Tcb} (hks2 : σ2.kheap sd = some (.tcb xs2))
    (hA : ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) xs2.tcbSchedContext σ2 = ({((), σ3)}, False))
    {xs3 : Tcb} (hks3 : σ3.kheap sd = some (.tcb xs3))
    (hcf : dd.senderIsCall = true ∨ xs3.tcbFault ≠ none)
    (hnp : (dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none) :
    ((), stsAct (updK σ3 sd (.tcb { xs3 with tcbState := .inactive })) sd) ∈
      (specRecvSendA t e rep (sd :: q) σ).1 := by
  have hks1 : (updK σ e (.endpoint (epDeq (.sendEP (sd :: q)) sd))).kheap sd = some (.tcb xs) := by
    rw [updK_kheap, Function.update_of_ne hse, hks]
  have hn : ¬ ((dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) ∧ rep ≠ none) := by
    rintro ⟨h1, h2⟩
    rcases hnp with ⟨h3, h4⟩ | h3
    · rw [h3, h4] at h1; simp at h1
    · exact h2 h3
  unfold specRecvSendA
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind']
  rw [show the (sd :: q).head? = sd from rfl, nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])),
    nd_bind_one (getThreadState_eq hks1), hst]
  dsimp only
  rw [nd_pure_bind']
  refine mem_bindA.2 ⟨((), σ2), hT, ?_⟩
  try dsimp only
  rw [nd_bind_one (getTcbObjRef_eq _ hks2), nd_bind_one hA,
    nd_bind_one (threadGet_eq _ hks3), if_pos hcf, if_neg hn, setThreadState_eq _ hks3]
  exact Set.mem_singleton _

end Spec

section Fl4
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}
variable {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
variable {Wr : State Unit → S → U64 → Prop}

/-- **`receive_from_sender` with an extra-cap transfer** (module docstring). -/
theorem receive_from_senderCapsA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (hF : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) Wr)
    {s : S} {a : A} {σ : State Unit} (hPl : PlaceA Z.th (L.ksb s))
    (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hC : BufCover st Z.T Bf s σ)
    (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) (hth : Z.th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : Z.th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs)) (hfs : xs.tcbFault = none)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64) {rep : Option ObjRef} (hrv : optRef rv = rep)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ L.mem s (affA sd) = L.cpu s) ∨
      (dd.senderIsCall = true ∧ ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none)))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (EWrite Z.T E R Bf) → EpStep σ σ1 →
      InsBaseA (L := L) AR Z H OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA e (capA st s1 x) ↔ SUnwA (some (specPtr e)) c))
    (hE : ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ r => r.2 = a ∧
      ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) rep (specPtr sd :: q) σ).1 ∧
        EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
        XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1 ⦄ := by
  have hO := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  obtain ⟨-, xs0, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : sd = sd' := specPtr_inj hd'
  subst hdd
  have hsT : sd ∈ Z.T := hQ.mem sd (by simp)
  have hsa := PE.tcb sd hsT
  have hxs := hR.at_tcb hsT hks
  have hxt := hR.at_tcb ht hkt
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd (by simp)).1
  have hsb : L.mem s (tBlockA sd) = e := (hB sd (by simp)).2
  obtain ⟨e', dd, hstd⟩ := tsCode_four (hxs.st.symm.trans hs4)
  have he' : e' = specPtr e := by
    have := hxs.blk e' (by rw [hstd]; rfl); rw [hsb] at this; exact this.symm
  subst he'
  obtain ⟨hbadge, hflags⟩ := hxs.send _ _ hstd
  have hts : t ≠ sd := by intro h; subst h; exact hnb (hxt.st.symm.trans hs4)
  have hse : specPtr sd ≠ specPtr e := kheap_ne hks hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have hts' : specPtr t ≠ specPtr sd := fun h => hts (specPtr_inj h)
  -- FL4: the queue's head and the dequeue
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = sd := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  have hd : specPtr sd ∈ (Endpoint.sendEP (specPtr sd :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (ep_dequeue_raw PE s σ hR he hk hd) ?_
  rintro s1 ⟨-, hR1, hW1, hE1, hA1⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  have hkt1 : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr t) =
      some (.tcb xt) := by rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hks1 : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr sd) =
      some (.tcb xs) := by rw [updK_kheap, Function.update_of_ne hse, hks]
  -- the sender's payload words
  have hbw : L.mem s1 (tBadgeA sd) = L.mem s (tBadgeA sd) := hA1 _ (a_badge hsa).1 ⟨sd, hsT, (a_badge hsa).2⟩
  have hfw : L.mem s1 (tFlagsA sd) = L.mem s (tFlagsA sd) := hA1 _ (a_flags hsa).1 ⟨sd, hsT, (a_flags hsa).2⟩
  step with obj.Tcb.block_badge.spec as ⟨bdg, hbdg⟩
  step with obj.Tcb.block_flags.spec as ⟨fl, hfl⟩
  simp only [lift, bind_ok]
  have hg : (fl &&& endpoint.FLAG_GRANT != 0#u64) = dd.senderCanGrant := by
    rw [hfl, hfw, hflags]; exact flags_grantA dd
  have hgr : (fl &&& endpoint.FLAG_GRANT_REPLY != 0#u64) = dd.senderCanGrantReply := by
    rw [hfl, hfw, hflags]; exact flags_grantReplyA dd
  have hc : (fl &&& endpoint.FLAG_CALL != 0#u64) = dd.senderIsCall := by
    rw [hfl, hfw, hflags]; exact flags_callA dd
  have hbb : bdg.bv = dd.senderBadge := by rw [hbdg, hbw]; exact hbadge
  rw [hg, hgr, hc]
  have hmem : ∀ y, IsSlotA Z.th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hW1.2.2 y hal (hoff y hy).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff y hy).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))
  have hV1 : SlotsValidA Z.th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st Z.T Bf s1
      (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    BufCover.ewA PE hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, updK_kheap, Function.update_self] at hx; cases hx
      rwa [updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  have hPl1 : PlaceA Z.th (L.ksb s1) := by rw [hW1.1]; exact hPl
  -- the transfer with extra caps
  refine WP.spec_bind (do_ipc_transfer_capsA (AR := AR) (H := H) (OS := OS) P PE hPl1 hR1 hS1 hSt1 hV1 hC1
    (hNative.ewA PE hW1) hsT ht (Ne.symm hts) hsh hth hks1 hkt1 hfs hu1 hoff e bdg dd.senderCanGrant hsub
    (fun s2 σ2 hR2 hS2 hW2 hE2 => hJ s2 σ2 hR2 hS2 (WritesIn.ew hW1 hW2) (hE1.trans hE2)) hep hE
    (fun s2 σ2 h hS => hRd s2 σ2 (h.trans hW1.1) hS)) ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨sa, σa, sb, σb, G', hWa, hEa, J, Tr, SI, hWb, hEb⟩, hfr, -, x2, hkt2, -⟩
  rw [hbb] at hT
  obtain ⟨xs2, hks2, hxs2⟩ := XcKhFrA.tcbA hfr (Ne.symm hts') hks1
  have hk1e : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr e) =
      some (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) := by rw [updK_kheap, Function.update_self]
  have hsb1 : L.mem s1 (tBlockA sd) = e := by rw [hA1 _ (a_blk hsa).1 ⟨sd, hsT, (a_blk hsa).2⟩, hsb]
  have hq1 := dequeued_not_queued hR1 he hsb1 hk1e
    (epDeq_not_mem (z := .sendEP (specPtr sd :: q)) (xs := sd :: xs') (by rw [hq']; rfl) hQ.nodup sd)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr t := by intro h; rw [h, hkt2] at hz; cases hz
    exact hq1 e'' he'' z (hfr.backA hne hz (fun _ _ h => by cases h) (fun _ h => by cases h))
  have hpre : ∀ s', FpA st Z.T E R Bf Wr σ2 s2 s' →
      XcJointFootA st AR Z OS m E R Bf Wr s a σ s' := fun s' hfp =>
    ⟨sa, σa, sb, σb, G', WritesIn.ew hW1 hWa, hE1.trans hEa, J, Tr, SI,
      FpA.trans hF (FpA.of_ew hWb) (ssz_of_epStep hEb) hfp⟩
  have hst2 : xs2.tcbState = .blockedOnSend (specPtr e) dd := by
    have := congrArg Tcb.tcbState hxs2; exact this.trans hstd
  have hfs2 : xs2.tcbFault = none := by
    have := congrArg Tcb.tcbFault hxs2; exact this.trans hfs
  have hsc2 : xs2.tcbSchedContext = xs.tcbSchedContext := by
    have := congrArg Tcb.tcbSchedContext hxs2; exact this
  -- the tails of `receive_from_senderA`, from the transfer's post-state
  have hnr : runnable xs2.tcbState = false := by rw [hst2]; rfl
  have hnq2 := hO.notQueued _ _ sd xs2 hS2 hks2 hnr
  refine WP.spec_bind (WP.spec_and (hO.unblockSporadic s2 σ2 sd xs2 hR2 hS2 hsT hks2 hnr hnq2)
    (hF.unblockSporadic s2 σ2 sd xs2 hR2 hS2 hsT hks2 hnr hnq2)) ?_
  rintro s3 ⟨⟨σ3, hA, hf3, hv3, hS3⟩, hw3⟩
  have hz3 : SSzA σ2 σ3 := hF.unblockSz _ _ _ hA
  have hpre3 : FpA st Z.T E R Bf Wr σ2 s2 s3 := FpA.of_wr hw3
  have hR3 := hR2.frame PE hf3 hv3
  obtain ⟨xs3, hks3, hs3st, -, -, hs3f, -⟩ := hv3.2.2.1 _ _ hks2
  have hq3 : ∀ e'' ∈ E, ∀ z, σ3.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    obtain ⟨z2, hz2, -⟩ := hR2.ep e'' he''
    rw [hv3.1 _ _ hz2] at hz
    injection hz with hz; injection hz with hz; subst hz
    exact hq2 e'' he'' z2 hz2
  have hxs3 := hR3.at_tcb hsT hks3
  have hst3 : xs3.tcbState = .blockedOnSend (specPtr e) dd := hs3st.trans hst2
  have hf3' : xs3.tcbFault = none := hs3f.trans hfs2
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ft = fl4_abi.consts.fault.NullFault := by
    rw [hft, hxs3.fault0.2 hf3']; unfold fl4_abi.consts.fault.NullFault; rfl
  rcases hbr _ _ hstd with ⟨hcall, hon⟩ | ⟨hcall, hnp⟩
  · -- a non-call sender runs
    simp only [hcall, hft0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (recv_run_tailA hO hF PE a hSR hsT hon hR3 hS3 hks3 hst3 hf3' hq3 hpre3 hz3) ?_
    rintro r ⟨ha, -, σ', hm, hR', hS', hfp'⟩
    exact ⟨ha, σ', recvSend_runMemA rep hk hks hse hstd hT hks2 hA hks3 hcall hf3' hm, hR', hS', hpre _ hfp'⟩
  · -- a call without a reply push: the sender becomes inactive
    have hI := set_thread_state_relF hO hF PE s3 σ3 hR3 hS3 hsT hks3 hq3 .inactive (by decide) sched.TS_INACTIVE
      (by unfold sched.TS_INACTIVE; rfl)
      (NoBlockE.updT hks3 _ (Or.inr (Or.inr ⟨rfl, (by rw [hst3]; rfl), (by rw [hst3]; exact fun h => by cases h)⟩)))
    have hmem' := recvSend_inactMemA rep hk hks hse hstd hT hks2 hA hks3 (Or.inl hcall) hnp
    have htail : (do
        let s4 ← sched.set_thread_state st s3 sd sched.TS_INACTIVE
        ok (s4, a)) ⦃ r => r.2 = a ∧
        ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) rep (specPtr sd :: q) σ).1 ∧
          EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
          XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1 ⦄ :=
      WP.spec_bind hI fun s4 h4 => by
        rw [WP.spec_ok]
        obtain ⟨h4a, h4b, h4c⟩ := h4
        exact ⟨rfl, _, hmem', h4a, h4b, hpre _ (FpA.trans hF hpre3 hz3 h4c)⟩
    have hrv0 : rep = none → rv = 0#u64 := fun h => optRef_none (hrv.trans h)
    simp only [hcall, ↓reduceIte]
    rcases hnp with ⟨hg0, hgr0⟩ | hrn
    · simp only [hg0, hgr0, Bool.false_eq_true, ↓reduceIte]
      exact htail
    · simp only [hrv0 hrn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact htail

end Fl4

end

end Fl4ProofsA64.P3.Endp
