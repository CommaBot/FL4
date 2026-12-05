/-
P3 (aarch64, A64-P3 line RecvPreA): **`can_donate` is irrelevant for a plain send to a receiver with its own SC.**
The first phase of `NBSendRecv` / `NBSendWait` sends with `can_donate = true`; these are the `can_donate = true`
siblings of `EpSendRecvA.send_ipc_recvA` / `EpSendFpA.send_ipc_recv_fpA` for a non-call, fault-free sender.

* `sendIpc_recv_runDonA`: the spec's outcome of a plain send, any `canDonate`, receiver with an SC.
* **`send_ipc_recvDonA`**: FL4 refines it; also the spec programs with and without donation are equal.
* `send_ipc_recv_fpDonA`: the narrow write set.

Case hypotheses: the receiver has an SC (`hdsc`) and the state relation ties it to the SC word (`hscw`). New module.
-/
import Fl4ProofsA64.P3.EpSendFpA
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section Spec
open Fl4SpecA64 Fl4Spec

theorem sendIpc_recv_runDonA {σ : State Unit} {t e d : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk : Bool) (badge : Badge) (g gr cd : Bool)
    {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hf3 : xt3.tcbFault = none)
    (hkd3 : σ3.kheap d = some (.tcb x3)) (hsc : x3.tcbSchedContext ≠ none) :
    sendIpc (Z := Unit) blk false badge g gr cd t e σ =
      specSendTailA d (stsAct (updK σ3 d (.tcb { x3 with tcbState := .running })) d) := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind', nd_bind_one hT, nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3), hf3]
    simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte, false_and]
    rw [nd_when_false_bindA (by simp [hsc]), nd_bind_one (setThreadState_eq _ hkd3)]
    rfl

end Spec

section Keep
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

open Fl4SpecA64 Fl4Spec in
/-- The receiver keeps its SC across the dequeue, the transfer and the reply unlink. -/
theorem recvScKeepA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} (hdh : th d = some .tcb)
    {e : ObjRef} {q : List ObjRef} (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hft : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (badge : Badge) (g : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {σ2 σ3 : State Unit} {rep : Option ObjRef}
    (hT : doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d)
      (updK σ e (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) = ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) (specPtr d)) rep σ2 = ({((), σ3)}, False))
    {x3 : Tcb} (hkd3 : σ3.kheap (specPtr d) = some (.tcb x3)) (hsc : xd.tcbSchedContext ≠ none) :
    x3.tcbSchedContext ≠ none := by
  have hde : specPtr d ≠ e := fun h => by rw [h, hk] at hkd; cases hkd
  have hte : specPtr t ≠ e := fun h => by rw [h, hk] at hkt; cases hkt
  have hdq := tcbEpDequeue_eq hk (t := specPtr d) (by simp [Endpoint.epQueue])
  have hSF : SchedFrameA σ (updK σ e (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) :=
    SPresInst.pres (m := tcbEpDequeue (Z := Unit) (specPtr d) e) σ ((), _) (by rw [hdq]; exact Set.mem_singleton _)
  have hks1 : (updK σ e (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr t) =
      some (.tcb xt) := by rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))).kheap (specPtr d) =
      some (.tcb xd) := by rw [updK_kheap, Function.update_of_ne hde, hkd]
  have k12 := (doIpcTransfer_tkA hPl sf (hR.specSchedA hSF.1) hV hdh hks1 hkd1 hft hal (some e) badge g hcaps
    ((), σ2) (by rw [hT]; exact Set.mem_singleton _)).1
  obtain ⟨-, -, -, -, -, -, f12, -⟩ := k12
  obtain ⟨y2, hy2, e2⟩ := f12 _ xd hkd1
  change σ2.kheap (specPtr d) = some (.tcb y2) at hy2
  cases rep with
  | none =>
    have h : (((), σ3) : Unit × State Unit) = ((), σ2) := by
      have : ((), σ3) ∈ (NonDet.maybeM (replyUnlinkTcb (Z := Unit) (specPtr d)) none σ2).1 := by
        rw [hU]; exact Set.mem_singleton _
      exact this
    rw [(Prod.mk.inj h).2, hy2] at hkd3
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hkd3)
    rw [e2]; exact hsc
  | some r =>
    have K : SIKA σ2.idleThread (· = specPtr d) (· = specPtr d) false σ2 σ3 :=
      replyUnlinkTcb_sikA (i := σ2.idleThread) (M := (· = specPtr d)) (N := (· = specPtr d)) (don := false)
        (specPtr d) r rfl σ2 ((), σ3) (by
          have : ((), σ3) ∈ (NonDet.maybeM (replyUnlinkTcb (Z := Unit) (specPtr d)) (some r) σ2).1 := by
            rw [hU]; exact Set.mem_singleton _
          exact this)
    have o := K.obj (specPtr d)
    rw [hy2, hkd3] at o
    cases o with
    | same => rw [e2]; exact hsc
    | tcb _ _ g' =>
      rcases g'.sc with c | c
      · rw [c, e2]; exact hsc
      · exact absurd c.1 (by simp)

end Keep

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}


open Fl4SpecA64 Fl4Spec in
/-- **A plain send with donation allowed to a receiver with its own SC** (module docstring). -/
theorem send_ipc_recvDonA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    (hft : xt.tcbFault = none) (hdsc : xd.tcbSchedContext ≠ none)
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hscw : ∀ s' σ', SR s' σ' → ∀ y : Tcb, σ'.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none →
      L.mem s' (scA d) ≠ 0#u64) :
    endpoint.send_ipc st ar s a blk false badge g gr true t e ⦃ r => r.2 = a ∧
      ¬ (sendIpc (Z := Unit) blk false badge.bv g gr true (specPtr t) (specPtr e) σ).2 ∧
      sendIpc (Z := Unit) blk false badge.bv g gr true (specPtr t) (specPtr e) σ =
        sendIpc (Z := Unit) blk false badge.bv g gr false (specPtr t) (specPtr e) σ ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk false badge.bv g gr true (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  refine send_ipc_recvContA hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hdh hkd hu hrep badge g gr blk false true hcase ?_
  intro s1 s2 σ2 x2 rep dd σ1 hdT htd hde hS1 hR2 hS2 hWf hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2' hrr hq2 hT _
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  have hK2 := SchedKeepA.step hE
  unfold sendRecvAfterTransferA sendRecvAfterUnlinkA
  -- the reply word and the unlink
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hdT hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (send_recv_replyA hO.to0 hF.to0 hP hS1 hR2 hS2 hW2 hE2 hdT hfr2 htd' hkt2 hkd1 hkd2 hstd hst2' hrr hq2 i hi)
    ?_
  rintro s3 ⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, hfp3⟩
  have hzσ3 : SSzA σ σ3 := (ssz_of_epStep hE).trans hz3
  have hpre3 := FpA.trans hF (FpA.of_ew hWf) (ssz_of_epStep hE) hfp3
  have hxt3 := hR3.at_tcb ht hkt3
  -- the receiver keeps its SC through the transfer and the reply unlink
  have hsc3 : x3.tcbSchedContext ≠ none :=
    recvScKeepA hPl s hSt hV hdh hk hkt hkd hft hal badge.bv g
      (hcase.resolve_right (by rintro ⟨f, hf, -⟩; rw [hft] at hf; cases hf)).2 hT hU hkd3 hdsc
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
  have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
    rw [hi1, hxt3.fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.sc.spec as ⟨i2, hi2⟩
  have hi20 : i2 ≠ 0#u64 := by rw [hi2]; exact hscw s3 σ3 hS3 x3 hkd3 hsc3
  rw [if_neg hi20]
  apply ok_bind_specA
  -- the receiver runs
  refine WP.spec_bind (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
    sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) (NoBlockE.updT hkd3 _ (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩))))
    ?_
  rintro s5 ⟨hR5, hS5, hfp5⟩
  have eqD := sendIpc_recv_runDonA hk hkd hde hstd blk badge.bv g gr true hT hU hkt3 hft hkd3 hsc3
  have eqF := sendIpc_recv_runDonA hk hkd hde hstd blk badge.bv g gr false hT hU hkt3 hft hkd3 hsc3
  rw [eqF, eqD]
  refine WP.spec_mono (send_tail_fromA hO hF hP a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5 (FpA.trans hF hpre3 hzσ3 hfp5)
    (hzσ3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))) fun r h => ⟨h.1, h.2.1, rfl, h.2.2⟩

open Fl4SpecA64 Fl4Spec in
/-- **Its narrow write set** (module docstring). -/
theorem send_ipc_recv_fpDonA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk : Bool)
    (hcase : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    (hft : xt.tcbFault = none) (hdsc : xd.tcbSchedContext ≠ none)
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hscw : ∀ s' σ', SR s' σ' → ∀ y : Tcb, σ'.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none →
      L.mem s' (scA d) ≠ 0#u64) :
    endpoint.send_ipc st ar s a blk false badge g gr true t e
      ⦃ r => WritesIn st s r.1 (SendFpA st T R Bf Wr σ s t e d False) ⦄ := by
  refine send_ipc_recvContA hO hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb
    he hk hdh hkd hu hrep badge g gr blk false true hcase ?_
  intro s1 s2 σ2 x2 rep dd σ1 hdT htd hde hS1 hR2 hS2 hWf hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2' hrr hq2 hT hfp
  have htd' : specPtr t ≠ specPtr d := fun h => htd (specPtr_inj h)
  have hK2 := SchedKeepA.step hE
  have h2 : WritesIn st s s2 (SendFpA st T R Bf Wr σ s t e d False) := hfp.mono fun _ h => Or.inl h
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  unfold sendRecvAfterTransferA sendRecvAfterUnlinkA
  step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
  have hi0 : rep = none → i = 0#u64 := fun h => by
    rw [hi]; exact optRef_none (((hR2.at_tcb hdT hkd2).recv _ _ _ hst2').1.trans h)
  refine WP.spec_bind (WP.spec_and
    (send_recv_replyA hO.to0 hF.to0 hP hS1 hR2 hS2 hW2 hE2 hdT hfr2 htd' hkt2 hkd1 hkd2 hstd hst2' hrr hq2 i hi)
    (send_recv_reply_fpA hO.to0 hF.to0 hP hS1 hR2 hW2 hE2 hdT hfr2 htd' hkd1 hkd2 hstd hst2' hrr hq2 i hi)) ?_
  rintro s3 ⟨⟨⟨σ3, x3, hR3, hS3, hU, hkt3, hkd3, hnr3, hni3, hcls3, hq3, hK3, hz3⟩, -⟩, hw3⟩
  have hzσ3 : SSzA σ σ3 := (ssz_of_epStep hE).trans hz3
  have h3 : WritesIn st s s3 (SendFpA st T R Bf Wr σ s t e d False) :=
    WritesIn.schedA hF h2 hz2 (B := fun b => (∃ r ∈ R, b = rTcbA r) ∨ b = stA d)
      (hw3.mono fun _ h => or_assoc.mpr h)
      (fun _ h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hxt3 := hR3.at_tcb ht hkt3
  -- the receiver keeps its SC through the transfer and the reply unlink
  have hsc3 : x3.tcbSchedContext ≠ none :=
    recvScKeepA hPl s hSt hV hdh hk hkt hkd hft hal badge.bv g
      (hcase.resolve_right (by rintro ⟨f, hf, -⟩; rw [hft] at hf; cases hf)).2 hT hU hkd3 hdsc
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
  have hf0 : i1 = fl4_abi.consts.fault.NullFault := by
    rw [hi1, hxt3.fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.sc.spec as ⟨i2, hi2⟩
  have hi20 : i2 ≠ 0#u64 := by rw [hi2]; exact hscw s3 σ3 hS3 x3 hkd3 hsc3
  rw [if_neg hi20]
  apply ok_bind_specA
  have hNB := NoBlockE.updT (σ := σ3) hkd3 { x3 with tcbState := .running } (Or.inr (Or.inl ⟨rfl, hni3, hcls3⟩))
  refine WP.spec_bind (WP.spec_and
    (set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hdT hkd3 hq3 .running (by decide)
      sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)
    (set_thread_state_fpA hO.to0 hF.to0 hP hS3 s3 σ3 hR3 (WritesIn.refl _ _) (EpStep.refl _) hdT hkd3 hq3 .running
      (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl) hNB)) ?_
  rintro s5 ⟨⟨hR5, hS5, -⟩, hw5⟩
  have h5 : WritesIn st s s5 (SendFpA st T R Bf Wr σ s t e d False) :=
    WritesIn.schedA hF h3 hzσ3 hw5 (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  refine WP.spec_mono (send_tail_fpA hO hF a hSR hdT hon hS3 hkd3 hnr3 hq3 hR5 hS5) fun r hr => ?_
  exact WritesIn.schedA hF h5 (hzσ3.trans ((ssz_updK_tcb _ _ _).trans (ssz_stsAct _ _)))
    (B := fun _ => False) (hr.mono fun _ h => Or.inr h) (fun _ h => h.elim)
    (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))

end

end

end Fl4ProofsA64.P3.Endp
