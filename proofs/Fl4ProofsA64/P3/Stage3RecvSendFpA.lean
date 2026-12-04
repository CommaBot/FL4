/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the narrow write set of `receive_ipc` from a waiting sender without a reply push**, the twin of `EpSendFpA.send_ipc_recv_fpA` (`receive_from_senderA`'s `FpA` covers the links and block word of
every TCB).

* `receive_from_senderCont2A`: `receive_from_senderContA` passing on the narrow write set of the dequeue and the
  transfer (a new declaration; the old one is unchanged).
* **`receive_from_sender_fpA`**: FL4 writes only `RecvSFpA`: the dequeue's and the transfer's words (`RecvFpA` with
  the receiver `t`), the sender's state word and scheduler words. The sender is a non-call sender without a fault on the
  current core (it runs and is switched to), or a call or faulted sender (`FaultOKA`) and `rv = 0` (it becomes
  `Inactive`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpRecvSendA
import Fl4ProofsA64.P3.EpSendFpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st T Bf Wr) in
/-- The write set of `receive_ipc`'s `SendEP` arm for the receiver `t` and the non-call sender `sd` (module
docstring). -/
def RecvSFpA (σ : Fl4SpecA64.State Unit) (s : S) (t e sd : U64) (b : U64) : Prop :=
  RecvFpA st T Bf s e t b ∨ b = stA sd ∨ Wr σ s b

open Fl4SpecA64 in
/-- `receive_from_senderContA` with the narrow write set of the dequeue and the transfer (`RecvFpA`, the receiver
`t`) passed on. -/
theorem receive_from_senderCont2A (hO : SchedOpsEA st T E R Bf SR)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    {Post : S × A → Prop}
    (hFinish : ∀ {s2 : S} {σ2 : State Unit} {dd : SenderPayload},
      sd ∈ T → t ≠ sd → specPtr sd ≠ specPtr e →
      xs.tcbState = .blockedOnSend (specPtr e) dd →
      EpStateRel T E R Bf (L.mem s2) σ2 → SR s2 σ2 →
      WritesIn st s s2 (EWrite T E R Bf) → EpStep σ σ2 →
      σ2.kheap (specPtr sd) = some (.tcb xs) →
      (∀ e' ∈ E, ∀ z, σ2.kheap (specPtr e') = some (.endpoint z) → specPtr sd ∉ z.epQueue) →
      (doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) dd.senderBadge dd.senderCanGrant (specPtr t)
        (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) =
        ({((), σ2)}, False)) →
      WritesIn st s s2 (RecvFpA st T Bf s e t) →
      recvSendAfterTransferA (st := st) (ar := ar) s2 a t sd rv dd ⦃ Post ⦄) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ Post ⦄ := by
  obtain ⟨-, xs0, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : sd = sd' := specPtr_inj hd'
  subst hdd
  have hsT : sd ∈ T := hQ.mem sd (by simp)
  have hsa := hP.tcb sd hsT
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
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw hP s σ hR he hk hd)
    (ep_dequeue_full hP s he sd (sd :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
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
  -- the transfer's placement at the dequeued state
  have hmem : ∀ y, IsSlotA th y → L.mem s1 y = L.mem s y ∧
      L.mem s1 (core.num.U64.wrapping_add y 8#u64) = L.mem s (core.num.U64.wrapping_add y 8#u64) := by
    intro y hy
    have hal : Aligned y := by have := (IsSlotA.al32 hPl hy).1; unfold Aligned; omega
    exact ⟨hW1.2.2 y hal (hoff y hy).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff y hy).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))
  have hV1 : SlotsValidA th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st T Bf s1 (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    BufCover.ewA hP hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, updK_kheap, Function.update_self] at hx; cases hx
      rwa [updK_kheap, Function.update_of_ne hne] at hx
  have hu1 : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) :=
    fun rp hrp k hk' => inUserFrame_updK hk (fun _ h => by cases h) _ (hu rp hrp k hk')
  -- the transfer
  refine WP.spec_bind (do_ipc_transfer_anyA hO hP hPl s1 a _ hR1 hS1 hSt1 hV1 hC1 (hNative.ewA hP hW1) hsT ht (Ne.symm hts) hsh hth hks1
    hkt1 hu1 hoff e bdg dd.senderCanGrant
    ((hcase _ _ hstd).imp id fun ⟨f, hf, hok⟩ => ⟨f, hf, FaultOKA.ewA hP hW1 hsT hok⟩) (some (specPtr e))) ?_
  rintro s2 ⟨σ2, hT, hpost⟩
  obtain ⟨hR2, hS2, hag2, hW2, hE2, hfr2, x2, hkt2, -⟩ := hpost
  have hfp : WritesIn st s s2 (RecvFpA st T Bf s e t) :=
    ⟨hW2.1.trans hW1.1, hW2.2.1.trans hW1.2.1, fun b hb hn =>
      (hag2 b hb ⟨fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩).trans
        (hQA b hb ⟨fun h => hn (Or.inl h), fun ⟨w, hw, hl⟩ =>
          hn (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩))⟩)⟩
  rw [hbb] at hT
  have hks2 : σ2.kheap (specPtr sd) = some (.tcb xs) := by rw [hfr2 _ (Ne.symm hts'), hks1]
  have hk1e : (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))).kheap (specPtr e) =
      some (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) := by rw [updK_kheap, Function.update_self]
  have hsb1 : L.mem s1 (tBlockA sd) = e := by rw [hA1 _ (a_blk hsa).1 ⟨sd, hsT, (a_blk hsa).2⟩, hsb]
  have hq1 := dequeued_not_queued hR1 he hsb1 hk1e
    (epDeq_not_mem (z := .sendEP (specPtr sd :: q)) (xs := sd :: xs') (by rw [hq']; rfl) hQ.nodup sd)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr t := by intro h; rw [h, hkt2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne] at hz)
  exact hFinish hsT hts hse hstd hR2 hS2 (WritesIn.ew hW1 hW2) (hE1.trans hE2) hks2 hq2 hT hfp


open Fl4SpecA64 in
/-- **The narrow write set of `receive_from_sender`** without a reply push (module docstring): a non-call sender
without a fault, or a call / faulted sender and `rv = 0` or no grant and no grant-reply. -/
theorem receive_from_sender_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        (rv = 0#u64 ∨ (dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false)))) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ r => WritesIn st s r.1 (RecvSFpA st T Bf Wr σ s t e sd) ⦄ := by
  refine receive_from_senderCont2A hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hsh hks hu rv hcase ?_
  intro s2 σ2 dd hsT hts hse hstd hR2 hS2 hWf hE hks2 hq2 hT hfp
  unfold recvSendAfterTransferA recvSendAfterCheckA
  have hnr : runnable xs.tcbState = false := by rw [hstd]; rfl
  have hnq2 := hO.notQueued _ _ sd xs hS2 hks2 hnr
  refine WP.spec_bind (WP.spec_and (hO.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)
    (hF.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)) ?_
  rintro s3 ⟨⟨σ3, hA, hf3, hv3, hS3⟩, hw3⟩
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  have hz3 : SSzA σ σ3 := hz2.trans (hF.unblockSz _ _ _ hA)
  have h3 : WritesIn st s s3 (RecvSFpA st T Bf Wr σ s t e sd) :=
    WritesIn.schedA hF (hfp.mono fun _ h => Or.inl h) hz2 (B := fun _ => False) (hw3.mono fun _ h => Or.inr h)
      (fun _ h => h.elim) (fun _ h => Or.inr (Or.inr h))
  have hR3 := hR2.frame hP hf3 hv3
  obtain ⟨xs3, hks3, hs3st, -, -, hs3f, -⟩ := hv3.2.2.1 _ _ hks2
  have hq3 : ∀ e'' ∈ E, ∀ z, σ3.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    obtain ⟨z2, hz2', -⟩ := hR2.ep e'' he''
    rw [hv3.1 _ _ hz2'] at hz
    injection hz with hz; injection hz with hz; subst hz
    exact hq2 e'' he'' z2 hz2'
  have hxs3 := hR3.at_tcb hsT hks3
  have hst3 : xs3.tcbState = .blockedOnSend (specPtr e) dd := hs3st.trans hstd
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  rcases hbr _ _ hstd with ⟨hc0, hfn, hon⟩ | ⟨hcf, hrv0⟩
  swap
  · -- a call or faulted sender without a reply object becomes inactive
    have htail : (dd.senderIsCall || (ft != fl4_abi.consts.fault.NullFault)) = true := by
      rcases hcf with h | h
      · rw [h]; rfl
      · have hne : (ft != fl4_abi.consts.fault.NullFault) = true := by
          rw [bne_iff_ne, hft]
          intro c
          exact h (hs3f.symm.trans (hxs3.fault0.1 (c.trans (by unfold fl4_abi.consts.fault.NullFault; rfl))))
        rw [hne, Bool.or_true]
    have hred : ∀ {α : Type} (x y : α), (if dd.senderIsCall = true then x
        else if (ft != fl4_abi.consts.fault.NullFault) = true then x else y) = x := by
      intro α x y
      rcases Bool.or_eq_true_iff.1 htail with h | h
      · rw [if_pos h]
      · by_cases c : dd.senderIsCall = true
        · rw [if_pos c]
        · rw [if_neg c, if_pos h]
    rcases hrv0 with hrv0 | ⟨hng, hngr⟩ <;>
      [simp only [hred, show (rv != 0#u64) = false by rw [hrv0]; simp, Bool.false_eq_true, ↓reduceIte, ite_self];
       simp only [hred, hng, hngr, Bool.false_eq_true, ↓reduceIte, ite_self]]
    all_goals
      have hNBI := NoBlockE.updT hks3 { xs3 with tcbState := .inactive }
        (Or.inr (Or.inr ⟨rfl, (by rw [hst3]; rfl), (by rw [hst3]; exact fun h => by cases h)⟩))
      refine WP.spec_bind (set_thread_state_fpA hO.to0 hF.to0 hP hS3 s3 σ3 hR3 (WritesIn.refl _ _) (EpStep.refl _) hsT
        hks3 hq3 .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl) hNBI) fun s4 hw4 => ?_
      rw [WP.spec_ok]
      exact WritesIn.schedA hF h3 hz3 hw4 (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
  have hf3' : xs3.tcbFault = none := hs3f.trans hfn
  have hft0 : ft = fl4_abi.consts.fault.NullFault := by
    rw [hft, hxs3.fault0.2 hf3']; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hc0, hft0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hcls : inClassR xs3.tcbState xs3.tcbFault :=
    Or.inr (Or.inr (Or.inl ⟨specPtr e, dd, hst3, fun b h => by rw [hf3'] at h; cases h⟩))
  have hNB := NoBlockE.updT hks3 { xs3 with tcbState := .running }
    (Or.inr (Or.inl ⟨rfl, (by rw [hst3]; exact fun h => by cases h), Or.inl hcls⟩))
  refine WP.spec_bind (WP.spec_and
    (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hsT hks3 hq3 .running (by decide) sched.TS_RUNNING
      (by unfold sched.TS_RUNNING; rfl) hNB)
    (set_thread_state_fpA hO.to0 hF.to0 hP hS3 s3 σ3 hR3 (WritesIn.refl _ _) (EpStep.refl _) hsT hks3 hq3 .running
      (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
  rintro s4 ⟨⟨hR4, hS4, -⟩, hw4⟩
  have h4 : WritesIn st s s4 (RecvSFpA st T Bf Wr σ s t e sd) :=
    WritesIn.schedA hF h3 hz3 hw4 (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hks3 hq3 .running
  have hcore := (hO.coreKeep _ _ _ _ hSR hS4).onCore hsT hon
  have hnq : NotQueued (stsAct (updK σ3 (specPtr sd) (.tcb { xs3 with tcbState := .running })) (specPtr sd))
      (specPtr sd) := (hO.notQueued _ _ sd xs3 hS3 hks3 (by rw [hst3]; rfl)).sts _ _ _
  refine WP.spec_bind (hF.switchTo s4 _ sd _ hR4 hS4 hsT hk4 rfl hq4 hcore hnq) fun s5 hw5 => ?_
  rw [WP.spec_ok]
  exact WritesIn.schedA hF h4 (hz3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _))) (B := fun _ => False)
    (hw5.mono fun _ h => Or.inr h) (fun _ h => h.elim) (fun _ h => Or.inr (Or.inr h))

end

end

end Fl4ProofsA64.P3.Endp
