import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmDisp
import Fl4Proofs.P3.XTopJointIpcJ
import Fl4Proofs.P3.XTopJointSendRecv

/-!
Normal reply continuations for the actual linked receiver after the reply
removal and sporadic check. The remaining [J] input is precisely the paired
no-endpoint IPC transfer from the selected replier, including its receiver
register update and the heap alternatives for a grant or sender timeout.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D VX X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- [J] Matched no-endpoint IPC at the reached, unfaulted receiver. The
replier may be faulted, and granted caps may update destination CNodes.
The heap frame excludes the precise receiver TCB and the replier's SC. -/
def ReplyMessageTransferV (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop)
    (Z : XSets) (H : P1.Heap) (Cs D VX X : Set U64) (XL : U64 → Nat)
    (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (ct i : U64) (g : Bool) (xs xi : Fl4Spec.Tcb) : Prop :=
    ipc.do_ipc_transfer st arI s a ct 0#u64 0#u64 g i ⦃ s' => ∃ σ',
      Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none (U64.bv 0#u64) g i.bv σ = ({((), σ')}, False) ∧
      (∀ p, p ≠ i.bv → (∀ sc, xs.tcbSchedContext = some sc → p ≠ sc) → σ'.kheap p = σ.kheap p ∨
        ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∧
      (∃ x', σ'.kheap i.bv = some (.tcb x') ∧ x' = { xi with tcbArch := x'.tcbArch }) ∧
      ∃ (G : MdbGhost) (V : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
        VmEptState (L := L) arI VX X XL AR (Z.mv G V) H Cs Ac' Lst' D s' a σ' ⦄

set_option maxHeartbeats 16000000 in
theorem replyCopyMrsV_loop0 (J : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ) {snd rcv : U64} (hs : snd ∈ Z.T)
    (hr : rcv ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb} (hks : σ.kheap snd.bv = some (.tcb xs))
    (hkr : σ.kheap rcv.bv = some (.tcb xr)) (n : U64) :
    msg.copy_mrs_loop0 st s snd rcv n 0#u64 ⦃ r => r.2.val = min n.val 4 ∧
      ∃ V, VmEptState (L := L) arI VX X XL AR (Z.mv Z.G V) H Cs Ac Lst D r.1 a
        (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
          (Fl4Spec.msgRegisters.take n.val)))) ⦄ := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  unfold msg.copy_mrs_loop0
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun x => x.2.val ≤ 4 ∧ x.2.val ≤ n.val ∧
      ∃ V, VmEptState (L := L) arI VX X XL AR (Z.mv Z.G V) H Cs Ac Lst D x.1 a
        (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
          (Fl4Spec.msgRegisters.take x.2.val)))))
  · rintro ⟨s', i⟩ ⟨hi4, hin, V', J'⟩
    unfold msg.copy_mrs_loop0.body
    simp only at hi4 hin J' ⊢
    have hks' : (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
        (Fl4Spec.msgRegisters.take i.val)))).kheap snd.bv = some (.tcb xs) := by
      simp [Notif.updK, hne, hks]
    have hkr' : (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
        (Fl4Spec.msgRegisters.take i.val)))).kheap rcv.bv = some (.tcb (Endp.copyRegsTcb xr
          xs.tcbArch.tcbContext.userRegs (Fl4Spec.msgRegisters.take i.val))) := by
      simp [Notif.updK]
    by_cases h1 : i < n
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < msg.N_MSG_REGISTERS
      · have hi : i.val < 4 := by have := (P1.gt_iff_val).1 h2; omega
        simp only [h2, ↓reduceIte]
        refine WP.spec_bind (Endp.msg_register_spec i hi) ?_
        rintro r rfl
        refine WP.spec_bind (Endp.obj.Tcb.reg.spec s' snd _) ?_
        rintro v rfl
        refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s' rcv _ _) ?_
        rintro s2 rfl
        obtain ⟨i2, h2e, h2v⟩ := spec_exists (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
        rw [h2e, bind_ok, WP.spec_ok]
        have hi2 : i2.val = i.val + 1 := by simpa using h2v
        have B := J'.1.1
        have hX := reg_wr_irel B.ip (B.xtop.irelK B.ks B.buf) hr hkr' (Endp.mrIdx i.val)
          (mrIdx_ne_badge _) (L.mem s' (Endp.regA snd (regIdx (Endp.mrIdx i.val))))
        obtain ⟨V2, B2, F2⟩ := B.regWrJ hr hkr' (Endp.mrIdx i.val) _ hX
        have J2 := J'.ofNat (V' := V2) B2 F2
        have hv := ((B.xtop.irelK B.ks B.buf).1.toE.at_tcb hs hks').regs (Endp.mrIdx i.val)
        refine ⟨⟨show i2.val ≤ 4 by omega, show i2.val ≤ n.val by have := (P1.gt_iff_val).1 h1; omega, V2, ?_⟩, by show 4 - i2.val < 4 - i.val; omega⟩
        simp only
        rw [hi2, copyRegs_take_succ _ _ _ hi]
        have e : Notif.updK (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
            (Fl4Spec.msgRegisters.take i.val)))) rcv.bv (.tcb (Notif.setReg (Endp.copyRegsTcb xr
              xs.tcbArch.tcbContext.userRegs (Fl4Spec.msgRegisters.take i.val)) (Endp.mrIdx i.val)
              (L.mem s' (Endp.regA snd (regIdx (Endp.mrIdx i.val)))).bv)) =
            Notif.updK σ rcv.bv (.tcb (Notif.setReg (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
              (Fl4Spec.msgRegisters.take i.val)) (Endp.mrIdx i.val)
              (xs.tcbArch.tcbContext.userRegs (Endp.mrIdx i.val)))) := by
          rw [hv]; simp only [Notif.updK, Function.update_idem]
        rw [← e]; exact J2
      · simp only [h2, ↓reduceIte, WP.spec_ok]
        have hi : i.val = 4 := by
          have h2' : ¬ i.val < 4 := fun h => h2 ((P1.gt_iff_val).2 (by rw [hN]; exact h))
          omega
        have hn4 : 4 ≤ n.val := by have := (P1.gt_iff_val).1 h1; omega
        refine ⟨by omega, V', ?_⟩
        have e : Fl4Spec.msgRegisters.take n.val = Fl4Spec.msgRegisters.take i.val := by
          rw [Endp.take_four n.val hn4, Endp.take_four i.val (by omega)]
        rw [e]; exact J'
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have hni : i.val = n.val := by
        have : ¬ i.val < n.val := fun h => h1 ((P1.gt_iff_val).2 h)
        omega
      refine ⟨by omega, V', ?_⟩
      rw [← hni]; exact J'
  · refine ⟨by simp, by simp, Z.vs, ?_⟩
    show VmEptState (L := L) arI VX X XL AR (Z.mv Z.G Z.vs) H Cs Ac Lst D s a (Notif.updK σ rcv.bv (.tcb xr))
    rw [Endp.updK_self hkr]; simpa using J

set_option maxHeartbeats 16000000 in
theorem replyCopyMrsV_norecv (J : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ) {snd rcv : U64} (hs : snd ∈ Z.T)
    (hr : rcv ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb} (hks : σ.kheap snd.bv = some (.tcb xs))
    (hkr : σ.kheap rcv.bv = some (.tcb xr)) (sb n : U64) :
    msg.copy_mrs st s snd sb rcv 0#u64 n ⦃ r => r.1.val = min n.val 4 ∧
      ∃ V, VmEptState (L := L) arI VX X XL AR (Z.mv Z.G V) H Cs Ac Lst D r.2 a
        (Notif.updK σ rcv.bv (.tcb (Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
          (Fl4Spec.msgRegisters.take n.val)))) ⦄ := by
  unfold msg.copy_mrs
  refine WP.spec_bind (replyCopyMrsV_loop0 J hs hr hne hks hkr n) ?_
  rintro ⟨s1, i⟩ h
  simp only [↓reduceIte]
  show (ok (i, s1)) ⦃ _ ⦄
  simp only [WP.spec_ok]
  exact h

set_option maxHeartbeats 16000000 in
theorem VmEptState.replyRegsV (Jv : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ) (hOK : Endp.IpcBufCapOK σ)
    (hBC : Endp.BufCover Z.T Z.B σ)
    {snd rcv : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hrb : Endp.ipcBufOf true xr = none) (epo : Option Fl4Spec.ObjRef) (ep badge : U64) (grant : Bool) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' =>
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv epo badge.bv grant rcv.bv σ =
        ({((), Notif.updK σ rcv.bv (.tcb (Endp.xferTcb xr xs badge.bv)))}, False) ∧
      ∃ V, VmEptState (L := L) arI VX X XL AR (Z.mv Z.G V) H Cs Ac Lst D s' a
        (Notif.updK σ rcv.bv (.tcb (Endp.xferTcb xr xs badge.bv))) ⦄ := by
  have J := Jv.1.1
  have hne' : snd.bv ≠ rcv.bv := fun e => hne (P1.eq_of_bv e)
  have hI := J.xtop.irelK J.ks J.buf
  have hxs := hI.1.toE.at_tcb hs hks
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have thT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (hJ.tcb t).2 (J.zH.1 t ht)
  have hwmi : (L.mem s (Endp.regA snd layout.reg.MSG_INFO)).bv =
      xs.tcbArch.tcbContext.userRegs Fl4Spec.msg_info_register := by
    rw [← regIdx_msgInfo]; exact hxs.regs _
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT rcv hr) hkr hOK true) ?_
  rintro rb ⟨hrb0, -⟩
  have hrb' : rb = 0#u64 := hrb0.2 hrb
  subst hrb'
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
  rintro ft rfl
  have hft0 : L.mem s (tFaultA snd) = fl4_abi.consts.fault.NullFault := by
    rw [hxs.fault0.2 hf]; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hft0, ↓reduceIte]
  refine WP.spec_bind (lookup_buf_full s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT snd hs) hks hOK false) ?_
  rintro sb ⟨hsb, hsbp⟩
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (Endp.msg_info_spec (L := L) s snd) ?_
  rintro tag ⟨hlab, hlen, hext, hle⟩
  obtain ⟨xs', hks', hws⟩ := J.buf snd hs
  rw [hks] at hks'; cases hks'
  have hsm : ∀ sp, Endp.ipcBufOf false xs = some sp → Endp.BufMap Z.B sb sp :=
    fun sp h => hBC snd hs xs false sp hks h sb (hsbp hws sp h)
  have hlkF := Ipc.lookup_extra_top J.ip J.xtop.rel hI.1 (thT snd hs) sb (Endp.ipcBufOf false xs)
    ⟨hsb.1, hsb.2⟩ hsm tag (Fl4Spec.dataToMessageInfo (xs.tcbArch.tcbContext.userRegs Fl4Spec.msg_info_register))
    (by show tag.extra_caps.bv.toNat = _; rw [hext, hwmi])
    (by show tag.extra_caps.bv.toNat ≤ 3; rw [hext, hwmi]; exact Endp.extra_le3 _)
  have hspec := Endp.doIpcTransfer_regsG hne' hks hkr hf hrb epo badge.bv grant (fun _ => by
    obtain ⟨r, caps, hc, -⟩ := WP.spec_exists hlkF; exact ⟨caps, hc⟩)
  have hex : (if grant = true then (do
        let r ← ipc.lookup_extra_caps st s snd sb tag
        match r with
        | core.result.Result.Ok e => ok e
        | core.result.Result.Err _ => ok ipc.NO_EXTRA_CAPS)
      else ok ipc.NO_EXTRA_CAPS) ⦃ _ => True ⦄ := by
    cases grant with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      refine WP.spec_bind hlkF ?_
      rintro r -
      split <;> simp
  refine WP.spec_bind hex ?_
  rintro extra -
  refine WP.spec_bind (replyCopyMrsV_norecv Jv hs hr hne' hks hkr sb tag.length) ?_
  rintro ⟨i, s1⟩ ⟨hi, V1, J1⟩
  refine WP.spec_bind (Endp.transfer_caps_norecv (L := L) s1 tag extra ep rcv) ?_
  rintro ⟨out, s2⟩ hout
  simp only [Prod.mk.injEq] at hout
  obtain ⟨rfl, h2⟩ := hout
  subst s2
  show (do
    let s3 ← msg.set_msg_info st s1 rcv
      { label := tag.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := i }
    obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ _ ⦄
  have hi4 : i.val ≤ 4 := by rw [hi]; omega
  refine WP.spec_bind (Endp.set_msg_info_spec (L := L) s1 rcv tag.label i (by omega)) ?_
  rintro s3 ⟨v, rfl, hv⟩
  refine WP.spec_mono (Endp.obj.Tcb.set_reg.spec _ rcv _ badge) ?_
  rintro s4 rfl
  -- the spec's message info
  set w := xs.tcbArch.tcbContext.userRegs Fl4Spec.msg_info_register with hwdef
  have hLv : Fl4Spec.unat (Fl4Spec.dataToMessageInfo w).miLength = tag.length.val := by
    show _ = tag.length.bv.toNat
    rw [hlen, hwmi]
  have hvx : v.bv = Fl4Spec.messageInfoToData (Endp.xferInfo w) := by
    rw [hv]
    unfold Endp.xferInfo
    congr 1
    congr 1
    · exact Endp.xfer_len (by rw [hi]; show _ = min (Fl4Spec.unat _) 4; rw [hLv])
    · rw [hlab, hwmi]; rfl
  set x1 := Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs (Fl4Spec.msg_registers.take
    (Fl4Spec.unat (Fl4Spec.dataToMessageInfo w).miLength)) with hx1
  rw [← hLv] at J1
  change VmEptState (L := L) arI VX X XL AR (Z.mv Z.G V1) H Cs Ac Lst D s1 a (Notif.updK σ rcv.bv (.tcb x1)) at J1
  have hkr1 : (Notif.updK σ rcv.bv (.tcb x1)).kheap rcv.bv = some (.tcb x1) := by simp [Notif.updK]
  -- the message info
  have B1 := J1.1.1
  have hX2 := reg_wr_irel B1.ip (B1.xtop.irelK B1.ks B1.buf) hr hkr1 Fl4Spec.msg_info_register (by decide) v
  obtain ⟨V2, B2, F2⟩ := B1.regWrJ hr hkr1 Fl4Spec.msg_info_register v hX2
  rw [regIdx_msgInfo] at B2 F2
  have J2 := J1.ofNat (V' := V2) B2 F2
  have hkr2 : (Notif.updK (Notif.updK σ rcv.bv (.tcb x1)) rcv.bv
      (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))).kheap rcv.bv =
      some (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv)) := by simp [Notif.updK]
  -- the badge
  have hX3 := badge_wr_irel B2.ip (B2.xtop.irelK B2.ks B2.buf) hr hkr2 badge
  rw [badgeRegA_eq_regA] at hX3
  obtain ⟨V3, B3, F3⟩ := B2.regWrJ hr hkr2 Fl4Spec.badge_register badge hX3
  rw [regIdx_badge] at B3 F3
  have J3 := J2.ofNat (V' := V3) B3 F3
  have hfin : Notif.updK (Notif.updK (Notif.updK σ rcv.bv (.tcb x1)) rcv.bv
      (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))) rcv.bv
      (.tcb (Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register v.bv) Fl4Spec.badge_register badge.bv)) =
      Notif.updK σ rcv.bv (.tcb (Endp.xferTcb xr xs badge.bv)) := by
    simp only [Notif.updK, Function.update_idem]
    rw [hvx]; rfl
  refine ⟨hspec, V3, ?_⟩
  rw [← hfin]; exact J3

/-- Real register-only reply transfer. Extra caps may be looked up.
With no receive buffer the paired operation drops them. -/
theorem VmEptState.replyMessageNoBufV
    (J : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ)
    {ct i : U64} (hct : ct ∈ Z.T) (hi : i ∈ Z.T) (hne : ct ≠ i)
    {xs xi : Fl4Spec.Tcb} (hks : σ.kheap ct.bv = some (.tcb xs))
    (hki : σ.kheap i.bv = some (.tcb xi)) (hf : xs.tcbFault = none)
    (hrb : Endp.ipcBufOf true xi = none) (g : Bool) :
    ReplyMessageTransferV (L := L) arI AR Z H Cs D VX X XL s a σ ct i g xs xi := by
  obtain ⟨hOK, hBC, -⟩ := J.1.1.xferH
  unfold ReplyMessageTransferV
  refine WP.spec_mono (J.replyRegsV hOK hBC hct hi hne hks hki hf hrb none 0#u64 0#u64 g) ?_
  rintro s' ⟨he, V, J'⟩
  refine ⟨_, he, fun p hp _ => Or.inl (by simp [Notif.updK, hp]), ?_, Z.G, V, Ac, Lst, J'⟩
  refine ⟨Endp.xferTcb xi xs (U64.bv 0#u64), by simp only [Notif.updK_kheap, Function.update_self], ?_⟩
  simp only [Endp.xferTcb]
  rw [Endp.copyRegsTcb_other]
  rfl

private theorem VmEptState.replyRunV
    (J : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (htD : t ∉ D) {x : Fl4Spec.Tcb}
    (hk : σ.kheap t.bv = some (.tcb x)) (hi : x.tcbState = .inactive)
    (hrel : RelIfBound σ t.bv) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' => ∃ Lst',
      VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst' D s' a
        (stsAct (updK σ t.bv (.tcb { x with tcbState := .running })) t.bv) ⦄ := by
  have B := J.1.1
  have htH := B.zH.1 t ht
  have htR := (B.xtop.irelK B.ks B.buf).1.toE.at_tcb ht hk
  have hr0 : L.mem s (P1.stA t) = sched.TS_INACTIVE := by
    apply UScalar.eq_of_val_eq
    rw [P1.stA_eq, ← tStA_eq, htR.st, hi]
    unfold sched.TS_INACTIVE
    rfl
  refine WP.spec_mono (B.stsIJ ht htD hk hi .running (by decide) sched.TS_RUNNING (by unfold sched.TS_RUNNING; rfl)
    (fun _ => hrel) (P1.sched.set_thread_state.running_blkI (Es := P1.EH H) s t B.blk htH hr0)) ?_
  rintro s' ⟨Lst', B', hw⟩
  have hk' := natK_tcbW (t := t.bv)
    (σ' := stsAct (updK σ t.bv (.tcb { x with tcbState := .running })) t.bv)
    (y := { x with tcbState := .running }) hk (stsAct_kheap _ _) (fun e => by cases e)
  refine ⟨Lst', ?_⟩
  simpa using J.ofNat (V' := Z.vs) (by simpa using B') (NatFoot.ofT B.xtop hw (fun _ h => B.tfoot_nh h) hk')

private theorem VmEptState.replyPostV
    (J : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (htD : t ∉ D)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hi : x.tcbState = .inactive)
    (htc : t.bv ≠ σ.curThread) {sc : U64} (hs : sc ∈ Z.C) (hxsc : x.tcbSchedContext = some sc.bv)
    {y : Fl4Spec.SchedContext} {n : Nat} (hky : σ.kheap sc.bv = some (.schedContext y n))
    (ha : Fl4Spec.scActive y = true)
    (hnr : ¬ (Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true ∧
      Fl4Spec.refillSufficient 0 (Fl4Spec.refillHd y) = true)) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s6 =>
      XTopAt (L := L) AR Z s6 a (stsAct (updK σ t.bv (.tcb { x with tcbState := .running })) t.bv) ∧
      sched.postpone st s6 sc ⦃ s7 => ∃ σ7, Fl4Spec.postpone (Z := Unit) sc.bv
          (stsAct (updK σ t.bv (.tcb { x with tcbState := .running })) t.bv) = ({((), σ7)}, False) ∧
        ∃ Lst', VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst' D s7 a σ7 ⦄ ⦄ := by
  have B := J.1.1
  refine WP.spec_mono (B.runPostJV ht htD hk hi htc hs hxsc hky ha hnr) ?_
  rintro s6 ⟨hX, -, hpost⟩
  refine ⟨hX, WP.spec_mono hpost ?_⟩
  rintro s7 ⟨σ7, hpp, hw, hk7, ho, Lst', B'⟩
  have hh : σ7.kheap = (updK σ t.bv (.tcb { x with tcbState := .running })).kheap := by
    funext p
    by_cases e : p = t.bv
    · subst p; simpa only [updK_kheap, Function.update_self] using hk7
    · simpa only [updK_kheap, Function.update_of_ne e] using ho p e
  have hk' := natK_tcbW hk hh (fun e => by cases e)
  refine ⟨σ7, hpp, Lst', ?_⟩
  simpa using J.ofNat (V' := Z.vs) (by simpa using B') (NatFoot.ofT B.xtop hw (fun _ h => B.tfoot_nh h) hk')

set_option maxHeartbeats 12000000 in
/-- Match the native NoSc reply continuation after paired IPC. -/
theorem replyRestNoScV

    {s2 : S} {ar : A} {σ1 σ0 σ2 : Fl4Spec.State Unit}
    [VxE Z] (Jv : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s2 ar σ2)
    {ct i p : U64} (g : Bool) (hiD : i ∉ D)
    {xr : Fl4Spec.Reply} (hkr : σ1.kheap p.bv = some (.reply xr)) (hrep : xr.replyTcb = some i.bv)
    {x : Fl4Spec.Tcb} (hkx : σ1.kheap i.bv = some (.tcb x)) (hst : x.tcbState = .blockedOnReply p.bv)
    (hrm : Fl4Spec.replyRemove (Z := Unit) i.bv p.bv σ1 = ({((), σ0)}, False))
    (hub : (Fl4Spec.getTcbObjRef (Z := Unit) Fl4Spec.Tcb.tcbSchedContext i.bv >>=
      Fl4Spec.ifSporadicCurScTestRefillUnblockCheck) σ0 = ({((), σ2)}, False))
    (hin : ∃ x', σ2.kheap i.bv = some (.tcb x') ∧ x'.tcbState = .inactive)
    (hC : ReplyRestNoSc σ2 ct i g)

    (hTransfer : ∀ xs xi, σ2.kheap ct.bv = some (.tcb xs) → σ2.kheap i.bv = some (.tcb xi) →
      xi.tcbFault = none →
      ReplyMessageTransferV (L := L) arI AR Z H Cs D VX X XL s2 ar σ2 ct i g xs xi) :
    fl4ReplyRest2 st arI s2 ar ct i g ⦃ res => ∃ z ∈ (Fl4Spec.doReplyTransfer (Z := Unit) ct.bv p.bv g σ1).1,
      VEAnyX (L := L) arI AR res.1 res.2 z.2 ⦄ := by
  have J2 := Jv.1.1
  obtain ⟨xs, xi, hks, hki, hnsc, hfi⟩ := hC
  obtain ⟨xi', hki', hin⟩ := hin
  rw [hki] at hki'; cases hki'
  have hI := J2.xtop.irelK J2.ks J2.buf
  have hiT : i ∈ Z.T := by
    obtain ⟨t, ht, h⟩ := J2.obj.tcb _ xi hki
    rw [Sched.bv_inj h] at ht; exact ht
  obtain ⟨Q, R0, hc, hsp⟩ := J2.xtop.fin.1.1.1.lists
  obtain ⟨x0, hk0, -, -, hscw, -⟩ := hsp.tcb i hiT
  rw [hki] at hk0; cases hk0
  obtain ⟨x0', hk0', hTR⟩ := hI.1.tcb i hiT
  rw [hki] at hk0'; cases hk0'
  unfold fl4ReplyRest2
  step with Fl4Proofs.P3.Endp.obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ft = 0#u64 := by rw [hft]; exact hTR.fault0.2 hfi
  rw [if_pos (by rw [hft0]; unfold fl4_abi.consts.fault.NullFault; rfl)]
  have e0 : U64.bv 0#u64 = (0 : Fl4Spec.Word) := rfl
  refine WP.spec_bind (Pₘ := fun res => res.2 = ar ∧ ∃ (σ3 : Fl4Spec.State Unit) (x3 : Fl4Spec.Tcb) (G : MdbGhost) (V : XVs)
      (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2 = ({((), σ3)}, False) ∧
      σ3.kheap i.bv = some (.tcb x3) ∧ x3.tcbSchedContext = none ∧
      VmEptState (L := L) arI VX X XL AR (Z.mv G V) H Cs Ac' Lst' D res.1 ar
        (stsAct (updK σ3 i.bv (.tcb { x3 with tcbState := .running })) i.bv)) ?_ ?_
  · refine WP.spec_bind (hTransfer xs xi hks hki hfi) ?_
    rintro s4 ⟨σ3, htr, -, ⟨x3, hk3, hx3⟩, G, V, Ac', Lst3, J3⟩
    rw [e0] at htr
    have hs3 : x3.tcbState = .inactive := (congrArg Fl4Spec.Tcb.tcbState hx3).trans hin
    have hsc3 : x3.tcbSchedContext = none := (congrArg Fl4Spec.Tcb.tcbSchedContext hx3).trans hnsc
    refine WP.spec_bind (J3.replyRunV hiT hiD hk3 hs3 (relIfBound_noSc hk3 hsc3)) ?_
    rintro s5 ⟨Lst', J5⟩
    exact (WP.spec_ok _).2 ⟨rfl, σ3, x3, G, V, Ac', Lst', htr, hk3, hsc3, J5⟩
  rintro ⟨s5, a2⟩ ⟨ha, σ3, x3, G, V, Ac', Lst', htr, hk3, hsc3, J5⟩
  simp only at ha
  subst ha
  have B5 := J5.1.1
  set σ5 := stsAct (updK σ3 i.bv (.tcb { x3 with tcbState := .running })) i.bv with hσ5
  have hk5 : σ5.kheap i.bv = some (.tcb { x3 with tcbState := .running }) := by
    rw [hσ5, stsAct_kheap]; simp [updK]
  obtain ⟨Q5, R5, hc5, hsp5⟩ := B5.xtop.fin.1.1.1.lists
  obtain ⟨x5, hk5', -, -, hscw5, -⟩ := hsp5.tcb i hiT
  rw [hk5] at hk5'; cases hk5'
  step with Fl4Proofs.P1.obj.Tcb.sc.spec as ⟨i3, hi3⟩
  have h3 : i3 = 0#u64 := by
    by_contra h
    have e := hscw5
    rw [← hi3, Notif.optRef_ne h] at e
    rw [hsc3] at e
    cases e
  step with Fl4Proofs.P3.Sched.obj.Sc.is_null.spec' as ⟨b2, hb2⟩
  rw [hb2, if_pos (by simp [h3]), WP.spec_ok]
  have hz1 : ((), σ5) ∈ ((Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv >>= fun _ =>
      Fl4Spec.setThreadState i.bv .running) σ2).1 := by
    rw [nd_bind_one htr, Notif.setThreadState_eq _ hk3]; rfl
  have hz : ((), σ5) ∈ (specReplyTail i.bv xi.tcbFault σ5).1 := by
    rw [specReplyTail_skip hk5 (Or.inl hsc3)]; rfl
  exact ⟨((), σ5), mem_doReplyTransfer hkr hrep hkx hst g hrm hub hki (Or.inl ⟨hfi, hz1⟩) hz,
    J5.anyX arI⟩

set_option maxHeartbeats 12000000 in
/-- Match the native Sw reply continuation after paired IPC. -/
theorem replyRestSwV (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)

    {s2 : S} {ar : A} {σ1 σ0 σ2 : Fl4Spec.State Unit}
    [VxE Z] (Jv : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s2 ar σ2)
    {ct i p : U64} (g : Bool) (hne : ct ≠ i) (hiD : i ∉ D) (hct2 : σ2.curThread = ct.bv)
    {xr : Fl4Spec.Reply} (hkr : σ1.kheap p.bv = some (.reply xr)) (hrep : xr.replyTcb = some i.bv)
    {x : Fl4Spec.Tcb} (hkx : σ1.kheap i.bv = some (.tcb x)) (hst : x.tcbState = .blockedOnReply p.bv)
    (hrm : Fl4Spec.replyRemove (Z := Unit) i.bv p.bv σ1 = ({((), σ0)}, False))
    (hub : (Fl4Spec.getTcbObjRef (Z := Unit) Fl4Spec.Tcb.tcbSchedContext i.bv >>=
      Fl4Spec.ifSporadicCurScTestRefillUnblockCheck) σ0 = ({((), σ2)}, False))
    (hin : ∃ x', σ2.kheap i.bv = some (.tcb x') ∧ x'.tcbState = .inactive)
    (hC : ReplyRestSw σ2 ct i g)

    (hTransfer : ∀ xs xi, σ2.kheap ct.bv = some (.tcb xs) → σ2.kheap i.bv = some (.tcb xi) →
      xi.tcbFault = none →
      ReplyMessageTransferV (L := L) arI AR Z H Cs D VX X XL s2 ar σ2 ct i g xs xi) :
    fl4ReplyRest2 st arI s2 ar ct i g ⦃ res => ∃ z ∈ (Fl4Spec.doReplyTransfer (Z := Unit) ct.bv p.bv g σ1).1,
      VEAnyX (L := L) arI AR res.1 res.2 z.2 ⦄ := by
  have J2 := Jv.1.1
  obtain ⟨xs, xi, sp, y, n, hks, hki, hxsc, hky, hya, hrdy, hsuf, hfi⟩ := hC
  obtain ⟨xi', hki', hin⟩ := hin
  rw [hki] at hki'; cases hki'
  have hI := J2.xtop.irelK J2.ks J2.buf
  have hiT : i ∈ Z.T := by
    obtain ⟨t, ht, h⟩ := J2.obj.tcb _ xi hki
    rw [Sched.bv_inj h] at ht; exact ht
  have hnr2 : i.bv ∉ σ2.releaseQueue := fun hm => by
    obtain ⟨x', -, -, -, h1, -, h3, -⟩ := J2.inv.rel _ hm
    rw [hki] at h1; cases h1; rw [hin] at h3; cases h3
  obtain ⟨Q, R0, hc, hsp⟩ := J2.xtop.fin.1.1.1.lists
  obtain ⟨x0, hk0, -, -, hscw, -⟩ := hsp.tcb i hiT
  rw [hki] at hk0; cases hk0
  obtain ⟨x0', hk0', hTR⟩ := hI.1.tcb i hiT
  rw [hki] at hk0'; cases hk0'
  unfold fl4ReplyRest2
  obtain ⟨i2, hi2⟩ : ∃ i2 : U64, i2 = L.mem s2 (P1.scA i) := ⟨_, rfl⟩
  rw [← hi2] at hscw
  have h0 : i2 ≠ 0#u64 := by
    intro e; rw [e, optRef_zero, hxsc] at hscw; cases hscw
  have esp : sp = i2.bv := by rw [Notif.optRef_ne h0, hxsc] at hscw; exact Option.some.inj hscw
  subst esp
  have hi2C : i2 ∈ Z.C := by rw [hi2]; exact hsp.scMem i hiT (by rw [← hi2]; exact h0)
  obtain ⟨y', n', hky', hy⟩ := hsp.scs i2 hi2C
  rw [hky] at hky'; cases hky'
  step with Fl4Proofs.P3.Endp.obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ft = 0#u64 := by rw [hft]; exact hTR.fault0.2 hfi
  rw [if_pos (by rw [hft0]; unfold fl4_abi.consts.fault.NullFault; rfl)]
  have e0 : U64.bv 0#u64 = (0 : Fl4Spec.Word) := rfl
  refine WP.spec_bind (Pₘ := fun res => res.2 = ar ∧ ∃ (σ3 : Fl4Spec.State Unit) (x3 : Fl4Spec.Tcb) (G : MdbGhost) (V : XVs)
      (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2 = ({((), σ3)}, False) ∧
      σ3.kheap i.bv = some (.tcb x3) ∧ x3.tcbSchedContext = some i2.bv ∧ x3.tcbFault = none ∧
      σ3.kheap i2.bv = σ2.kheap i2.bv ∧
      VmEptState (L := L) arI VX X XL AR (Z.mv G V) H Cs Ac' Lst' D res.1 ar
        (stsAct (updK σ3 i.bv (.tcb { x3 with tcbState := .running })) i.bv)) ?_ ?_
  · refine WP.spec_bind (hTransfer xs xi hks hki hfi) ?_
    rintro s4 ⟨σ3, htr, hkp3, ⟨x3, hk3, hx3⟩, G, V, Ac', Lst3, J3⟩
    rw [e0] at htr
    have mem3 : ((), σ3) ∈ (Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2).1 := by
      rw [htr]; exact Set.mem_singleton _
    have hs3 : x3.tcbState = .inactive := (congrArg Fl4Spec.Tcb.tcbState hx3).trans hin
    have hsc3 : x3.tcbSchedContext = some i2.bv := (congrArg Fl4Spec.Tcb.tcbSchedContext hx3).trans hxsc
    have hf3 : x3.tcbFault = none := (congrArg Fl4Spec.Tcb.tcbFault hx3).trans hfi
    have hti : i2.bv ≠ i.bv := fun e => by rw [e, hki] at hky; cases hky
    have hsd : ∀ sc, xs.tcbSchedContext = some sc → i2.bv ≠ sc := by
      rintro sc hsc rfl
      obtain ⟨y1, n1, hk1, hb1⟩ := J2.inv.back _ _ _ hks hsc
      obtain ⟨y2, n2, hk2, hb2⟩ := J2.inv.back _ _ _ hki hxsc
      rw [hk1] at hk2; cases hk2; rw [hb1] at hb2
      exact hne (P1.eq_of_bv (Option.some.inj hb2))
    have hkp3 : σ3.kheap i2.bv = σ2.kheap i2.bv := (hkp3 _ hti hsd).elim id
      (fun h => by obtain ⟨r, cs, cs', h1, _⟩ := h; rw [hky] at h1; cases h1)
    have hky3 : σ3.kheap i2.bv = some (.schedContext y n) := by rw [hkp3]; exact hky
    have htm3 : σ3.curTime = σ2.curTime := (SVK.sv_doIpcTransfer' _ _ _ _ _ σ2 _ mem3).2.1
    have hrel : RelIfBound σ3 i.bv := by
      intro x' scp y' n' h1 h2 h3 _ _
      rw [hk3] at h1; cases h1; rw [hsc3] at h2; cases h2; rw [hky3] at h3; cases h3
      exact ⟨by rw [htm3]; exact hrdy, hsuf⟩
    refine WP.spec_bind (J3.replyRunV hiT hiD hk3 hs3 hrel) ?_
    rintro s5 ⟨Lst', J5⟩
    exact (WP.spec_ok _).2 ⟨rfl, σ3, x3, G, V, Ac', Lst', htr, hk3, hsc3, hf3, hkp3, J5⟩
  rintro ⟨s5, a2⟩ ⟨ha, σ3, x3, G, V, Ac', Lst', htr, hk3, hsc3, hf3, hkp3, J5⟩
  simp only at ha
  subst ha
  have B5 := J5.1.1
  have mem3 : ((), σ3) ∈ (Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2).1 := by
    rw [htr]; exact Set.mem_singleton _
  set x5 : Fl4Spec.Tcb := { x3 with tcbState := .running } with hx5
  set σ4 := updK σ3 i.bv (.tcb x5) with hσ4
  set σ5 := stsAct σ4 i.bv with hσ5
  have hrec : σ5 = { σ4 with schedulerAction := σ5.schedulerAction } := stsAct_rec σ4 i.bv
  have hk5 : σ5.kheap i.bv = some (.tcb x5) := by rw [hσ5, stsAct_kheap]; simp [hσ4, updK]
  have hti : i2.bv ≠ i.bv := fun e => by rw [e, hki] at hky; cases hky
  have hky5 : σ5.kheap i2.bv = some (.schedContext y n) := by
    rw [hσ5, stsAct_kheap, hσ4]; simp only [updK, Function.update_of_ne hti]; rw [hkp3]; exact hky
  have htm5 : σ5.curTime = σ2.curTime := by
    rw [hrec]; exact (SVK.sv_doIpcTransfer' _ _ _ _ _ σ2 _ mem3).2.1
  have hct5 : σ5.curThread = ct.bv := by
    rw [hrec]; show σ3.curThread = _; rw [(dk_doIpcTransfer' _ _ _ _ _).ct mem3, hct2]
  have hnr5 : i.bv ∉ σ5.releaseQueue := fun hm => by
    rw [hrec] at hm
    exact hnr2 (RelQ.rq_doIpcTransfer' _ _ _ _ _ σ2 _ mem3 _ hm)
  have hti5 : i.bv ≠ σ5.idleThread := by
    intro e
    obtain ⟨yi, h1, -, h3, -⟩ := B5.act.2
    rw [← e, hk5] at h1; cases h1; cases h3
  have htc5 : i.bv ≠ σ5.curThread := by
    rw [hct5]; intro e; exact hne (P1.eq_of_bv e).symm
  obtain ⟨Q5, R5, hc5, hsp5⟩ := B5.xtop.fin.1.1.1.lists
  obtain ⟨x6, hk6, -, -, hscw5, -⟩ := hsp5.tcb i hiT
  rw [hk5] at hk6; cases hk6
  obtain ⟨x6', hk6', hTR5⟩ := (B5.xtop.irelK B5.ks B5.buf).1.tcb i hiT
  rw [hk5] at hk6'; cases hk6'
  step with Fl4Proofs.P1.obj.Tcb.sc.spec as ⟨i3, hi3⟩
  rw [← hi3] at hscw5
  have h3 : i3 ≠ 0#u64 := by
    intro e; rw [e, optRef_zero] at hscw5; rw [hsc3] at hscw5; cases hscw5
  have e3 : i3 = i2 := by
    rw [Notif.optRef_ne h3] at hscw5; rw [hsc3] at hscw5
    exact P1.eq_of_bv (Option.some.inj hscw5).symm
  subst e3
  step with Fl4Proofs.P3.Sched.obj.Sc.is_null.spec' as ⟨b2, hb2⟩
  rw [hb2, if_neg (by simp [h3])]
  refine WP.spec_bind (Fl4Proofs.P3.Sched.is_runnable_spec s5 i) ?_
  rintro b3 rfl
  have hrw : L.mem s5 (tStA i) = sched.TS_RUNNING := by
    apply UScalar.eq_of_val_eq; rw [hTR5.st]; unfold sched.TS_RUNNING; rfl
  rw [if_pos (by simp [hrw])]
  have hS5 := B5.xtop.fin.1.1.1
  have hne5 : y.scRefills ≠ [] := B5.inv.ne _ y n hky5 hya
  refine WP.spec_bind (Fl4Proofs.P3.Sched.ready_refines s5 σ5 hS5 hi2C hky5 hya) ?_
  rintro b4 hb4
  rw [Fl4Proofs.P3.Sched.getScRefillReady_eq hky5 hne5] at hb4
  have hb4' : b4 = Fl4Spec.refillReady σ5.curTime (Fl4Spec.refillHd y) := by
    have := congrArg (fun q => (b4, σ5) ∈ q.1) hb4; simpa using this.symm
  rw [if_pos (by rw [hb4', htm5]; exact hrdy)]
  refine WP.spec_bind (Fl4Proofs.P3.Sched.sufficient_refines s5 _ σ5 hS5 hi2C hky5 hya 0#u64 (hmb _)) ?_
  rintro b5 hb5
  rw [Fl4Proofs.P3.Sched.getScRefillSufficient_eq hky5 hne5] at hb5
  have hb5' : b5 = Fl4Spec.refillSufficient (U64.bv 0#u64) (Fl4Spec.refillHd y) := by
    have := congrArg (fun q => (b5, σ5) ∈ q.1) hb5; simpa using this.symm
  rw [if_pos (by rw [hb5', e0]; exact hsuf)]
  have hactive : ∀ p y' n', x5.tcbSchedContext = some p →
      σ5.kheap p = some (.schedContext y' n') → Fl4Spec.scActive y' = true := by
    intro p y' n' hp hk
    change x3.tcbSchedContext = some p at hp
    rw [hsc3] at hp
    cases hp
    rw [hky5] at hk
    cases hk
    exact hya
  refine WP.spec_bind (B5.sendSwitchJ hiT hk5 (by rfl) hnr5 hactive hti5 htc5) ?_
  rintro s6 ⟨σ6, hps, Lst6, B6, F6⟩
  have J6 := J5.ofNat (V' := V) B6 F6
  apply (WP.spec_ok _).2
  have hz1 : ((), σ5) ∈ ((Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv >>= fun _ =>
      Fl4Spec.setThreadState i.bv .running) σ2).1 := by
    rw [nd_bind_one htr, Notif.setThreadState_eq _ hk3]; rfl
  have hz : ((), σ6) ∈ (specReplyTail i.bv xi.tcbFault σ5).1 := by
    rw [specReplyTail_run hk5 hsc3 rfl hky5, if_pos ⟨by rw [htm5]; exact hrdy, hsuf⟩, hps]
    exact Set.mem_singleton _
  exact ⟨((), σ6), mem_doReplyTransfer hkr hrep hkx hst g hrm hub hki (Or.inl ⟨hfi, hz1⟩) hz,
    J6.anyX arI⟩

set_option maxHeartbeats 12000000 in
/-- Match the native Post reply continuation after paired IPC. -/
theorem replyRestPostV (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)

    {s2 : S} {ar : A} {σ1 σ0 σ2 : Fl4Spec.State Unit}
    [VxE Z] (Jv : VmEptState (L := L) arI VX X XL AR Z H Cs Ac Lst D s2 ar σ2)
    {ct i p : U64} (g : Bool) (hne : ct ≠ i) (hiD : i ∉ D) (hct2 : σ2.curThread = ct.bv)
    {xr : Fl4Spec.Reply} (hkr : σ1.kheap p.bv = some (.reply xr)) (hrep : xr.replyTcb = some i.bv)
    {x : Fl4Spec.Tcb} (hkx : σ1.kheap i.bv = some (.tcb x)) (hst : x.tcbState = .blockedOnReply p.bv)
    (hrm : Fl4Spec.replyRemove (Z := Unit) i.bv p.bv σ1 = ({((), σ0)}, False))
    (hub : (Fl4Spec.getTcbObjRef (Z := Unit) Fl4Spec.Tcb.tcbSchedContext i.bv >>=
      Fl4Spec.ifSporadicCurScTestRefillUnblockCheck) σ0 = ({((), σ2)}, False))
    (hin : ∃ x', σ2.kheap i.bv = some (.tcb x') ∧ x'.tcbState = .inactive)
    (hC : ReplyRestPost σ2 ct i g)

    (hTransfer : ∀ xs xi, σ2.kheap ct.bv = some (.tcb xs) → σ2.kheap i.bv = some (.tcb xi) →
      xi.tcbFault = none →
      ReplyMessageTransferV (L := L) arI AR Z H Cs D VX X XL s2 ar σ2 ct i g xs xi) :
    fl4ReplyRest2 st arI s2 ar ct i g ⦃ res => ∃ z ∈ (Fl4Spec.doReplyTransfer (Z := Unit) ct.bv p.bv g σ1).1,
      VEAnyX (L := L) arI AR res.1 res.2 z.2 ⦄ := by
  have J2 := Jv.1.1
  obtain ⟨xs, xi, sp, y, n, hks, hki, hxsc, hky, hya, hnrel, hvt, hfi⟩ := hC
  obtain ⟨xi', hki', hin⟩ := hin
  rw [hki] at hki'; cases hki'
  have hI := J2.xtop.irelK J2.ks J2.buf
  have hiT : i ∈ Z.T := by
    obtain ⟨t, ht, h⟩ := J2.obj.tcb _ xi hki
    rw [Sched.bv_inj h] at ht; exact ht
  obtain ⟨Q, R0, hc, hsp⟩ := J2.xtop.fin.1.1.1.lists
  obtain ⟨x0, hk0, -, -, hscw, -⟩ := hsp.tcb i hiT
  rw [hki] at hk0; cases hk0
  obtain ⟨x0', hk0', hTR⟩ := hI.1.tcb i hiT
  rw [hki] at hk0'; cases hk0'
  unfold fl4ReplyRest2
  obtain ⟨i2, hi2⟩ : ∃ i2 : U64, i2 = L.mem s2 (P1.scA i) := ⟨_, rfl⟩
  rw [← hi2] at hscw
  have h0 : i2 ≠ 0#u64 := by
    intro e; rw [e, optRef_zero, hxsc] at hscw; cases hscw
  have esp : sp = i2.bv := by rw [Notif.optRef_ne h0, hxsc] at hscw; exact Option.some.inj hscw
  subst esp
  have hi2C : i2 ∈ Z.C := by rw [hi2]; exact hsp.scMem i hiT (by rw [← hi2]; exact h0)
  obtain ⟨y', n', hky', hy⟩ := hsp.scs i2 hi2C
  rw [hky] at hky'; cases hky'
  step with Fl4Proofs.P3.Endp.obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hft0 : ft = 0#u64 := by rw [hft]; exact hTR.fault0.2 hfi
  rw [if_pos (by rw [hft0]; unfold fl4_abi.consts.fault.NullFault; rfl)]
  have e0 : U64.bv 0#u64 = (0 : Fl4Spec.Word) := rfl
  have hti : i2.bv ≠ i.bv := fun e => by rw [e, hki] at hky; cases hky
  refine WP.spec_bind (Pₘ := fun res => res.2 = ar ∧ ∃ (σ3 : Fl4Spec.State Unit) (x3 : Fl4Spec.Tcb) (G : MdbGhost) (V : XVs) (Ac' : Set U64),
      Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2 = ({((), σ3)}, False) ∧
      σ3.kheap i.bv = some (.tcb x3) ∧ x3.tcbSchedContext = some i2.bv ∧ x3.tcbFault = none ∧
      x3.tcbTimeoutHandler = xi.tcbTimeoutHandler ∧
      σ3.kheap i2.bv = σ2.kheap i2.bv ∧
      XTopAt (L := L) AR (Z.mv G V) res.1 ar
        (stsAct (updK σ3 i.bv (.tcb { x3 with tcbState := .running })) i.bv) ∧
      sched.postpone st res.1 i2 ⦃ s7 => ∃ σ7, Fl4Spec.postpone (Z := Unit) i2.bv
          (stsAct (updK σ3 i.bv (.tcb { x3 with tcbState := .running })) i.bv) = ({((), σ7)}, False) ∧
        ∃ Lst' : U64 → List U64, VmEptState (L := L) arI VX X XL AR (Z.mv G V) H Cs Ac' Lst' D s7 ar σ7 ⦄) ?_ ?_
  · refine WP.spec_bind (hTransfer xs xi hks hki hfi) ?_
    rintro s4 ⟨σ3, htr, hkp3, ⟨x3, hk3, hx3⟩, G, V, Ac', Lst3, J3⟩
    rw [e0] at htr
    have mem3 : ((), σ3) ∈ (Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2).1 := by
      rw [htr]; exact Set.mem_singleton _
    have hs3 : x3.tcbState = .inactive := (congrArg Fl4Spec.Tcb.tcbState hx3).trans hin
    have hsc3 : x3.tcbSchedContext = some i2.bv := (congrArg Fl4Spec.Tcb.tcbSchedContext hx3).trans hxsc
    have hf3 : x3.tcbFault = none := (congrArg Fl4Spec.Tcb.tcbFault hx3).trans hfi
    have hth3 : x3.tcbTimeoutHandler = xi.tcbTimeoutHandler := (congrArg Fl4Spec.Tcb.tcbTimeoutHandler hx3).trans rfl
    have hsd : ∀ sc, xs.tcbSchedContext = some sc → i2.bv ≠ sc := by
      rintro sc hsc rfl
      obtain ⟨y1, n1, hk1, hb1⟩ := J2.inv.back _ _ _ hks hsc
      obtain ⟨y2, n2, hk2, hb2⟩ := J2.inv.back _ _ _ hki hxsc
      rw [hk1] at hk2; cases hk2; rw [hb1] at hb2
      exact hne (P1.eq_of_bv (Option.some.inj hb2))
    have hkp3 : σ3.kheap i2.bv = σ2.kheap i2.bv := (hkp3 _ hti hsd).elim id
      (fun h => by obtain ⟨r, cs, cs', h1, _⟩ := h; rw [hky] at h1; cases h1)
    have hky3 : σ3.kheap i2.bv = some (.schedContext y n) := by rw [hkp3]; exact hky
    have htm3 : σ3.curTime = σ2.curTime := (SVK.sv_doIpcTransfer' _ _ _ _ _ σ2 _ mem3).2.1
    have hct3 : i.bv ≠ σ3.curThread := by
      rw [(dk_doIpcTransfer' _ _ _ _ _).ct mem3, hct2]; intro e; exact hne (P1.eq_of_bv e).symm
    refine WP.spec_bind (J3.replyPostV hiT hiD hk3 hs3 hct3 hi2C hsc3 hky3 hya (by rw [htm3]; exact hnrel)) ?_
    rintro s5 ⟨hX5, hpost⟩
    exact (WP.spec_ok _).2 ⟨rfl, σ3, x3, G, V, Ac', htr, hk3, hsc3, hf3, hth3, hkp3, hX5, hpost⟩
  rintro ⟨s5, a2⟩ ⟨ha, σ3, x3, G, V, Ac', htr, hk3, hsc3, hf3, hth3, hkp3, hX5, hpost⟩
  simp only at ha
  subst ha
  have mem3 : ((), σ3) ∈ (Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv σ2).1 := by
    rw [htr]; exact Set.mem_singleton _
  set x5 : Fl4Spec.Tcb := { x3 with tcbState := .running } with hx5
  set σ4 := updK σ3 i.bv (.tcb x5) with hσ4
  set σ5 := stsAct σ4 i.bv with hσ5
  have hrec : σ5 = { σ4 with schedulerAction := σ5.schedulerAction } := stsAct_rec σ4 i.bv
  have hk5 : σ5.kheap i.bv = some (.tcb x5) := by rw [hσ5, stsAct_kheap]; simp [hσ4, updK]
  have hky5 : σ5.kheap i2.bv = some (.schedContext y n) := by
    rw [hσ5, stsAct_kheap, hσ4]; simp only [updK, Function.update_of_ne hti]; rw [hkp3]; exact hky
  have htm5 : σ5.curTime = σ2.curTime := by
    rw [hrec]; exact (SVK.sv_doIpcTransfer' _ _ _ _ _ σ2 _ mem3).2.1
  have hS5 := hX5.fin.1.1.1
  obtain ⟨Q5, R5, hc5, hsp5⟩ := hS5.lists
  obtain ⟨x6, hk6, -, -, hscw5, -⟩ := hsp5.tcb i hiT
  rw [hk5] at hk6; cases hk6
  obtain ⟨x6', hk6', hTR5⟩ := hX5.ipc.tcb i hiT
  rw [hk5] at hk6'; cases hk6'
  step with Fl4Proofs.P1.obj.Tcb.sc.spec as ⟨i3, hi3⟩
  rw [← hi3] at hscw5
  have h3 : i3 ≠ 0#u64 := by
    intro e; rw [e, optRef_zero] at hscw5; rw [hsc3] at hscw5; cases hscw5
  have e3 : i3 = i2 := by
    rw [Notif.optRef_ne h3] at hscw5; rw [hsc3] at hscw5
    exact P1.eq_of_bv (Option.some.inj hscw5).symm
  subst e3
  step with Fl4Proofs.P3.Sched.obj.Sc.is_null.spec' as ⟨b2, hb2⟩
  rw [hb2, if_neg (by simp [h3])]
  refine WP.spec_bind (Fl4Proofs.P3.Sched.is_runnable_spec s5 i) ?_
  rintro b3 rfl
  have hrw : L.mem s5 (tStA i) = sched.TS_RUNNING := by
    apply UScalar.eq_of_val_eq; rw [hTR5.st]; unfold sched.TS_RUNNING; rfl
  rw [if_pos (by simp [hrw])]
  have hne5 : y.scRefills ≠ [] := J2.inv.ne _ y n hky hya
  -- the spec's outcome
  have hz1 : ((), σ5) ∈ ((Fl4Spec.doIpcTransfer (Z := Unit) ct.bv none 0 g i.bv >>= fun _ =>
      Fl4Spec.setThreadState i.bv .running) σ2).1 := by
    rw [nd_bind_one htr, Notif.setThreadState_eq _ hk3]; rfl
  have hvt5 : Fl4Spec.isEpCap x5.tcbTimeoutHandler = false := by
    show Fl4Spec.isEpCap x3.tcbTimeoutHandler = false; rw [hth3]; exact hvt
  -- the timeout branch: no valid handler, so `postpone`
  have tmo : fl4ReplyTmo st arI i ft i3 s5 a2 ⦃ res => ∃ z ∈ (Fl4Spec.doReplyTransfer (Z := Unit) ct.bv p.bv g σ1).1,
      VEAnyX (L := L) arI AR res.1 res.2 z.2 ⦄ := by
    unfold fl4ReplyTmo
    refine WP.spec_bind (valid_timeout_handler_rel s5 σ5 hX5.rel.2.1.1 (hX5.rel.tcbT hk5)) ?_
    rintro b5 ⟨-, x', hkx', hb5⟩
    rw [hk5] at hkx'; cases hkx'
    rw [if_neg (by rw [hb5, hvt5]; simp)]
    refine WP.spec_bind hpost ?_
    rintro s7 ⟨σ7, hpp, Lst7, J7⟩
    apply (WP.spec_ok _).2
    have hz : ((), σ7) ∈ (specReplyTail i.bv xi.tcbFault σ5).1 := by
      rw [specReplyTail_run hk5 hsc3 rfl hky5, if_neg (by rw [htm5]; exact hnrel)]
      unfold specReplyTmo
      rw [nd_bind_one (getTcb_eq hk5), if_neg (fun h => by rw [hvt5] at h; exact Bool.false_ne_true h.1), hpp]
      exact Set.mem_singleton _
    exact ⟨((), σ7), mem_doReplyTransfer hkr hrep hkx hst g hrm hub hki (Or.inl ⟨hfi, hz1⟩) hz,
      J7.anyX arI⟩
  unfold fl4ReplyTmo at tmo
  refine WP.spec_bind (Fl4Proofs.P3.Sched.ready_refines s5 σ5 hS5 hi2C hky5 hya) ?_
  rintro b4 hb4
  rw [Fl4Proofs.P3.Sched.getScRefillReady_eq hky5 hne5] at hb4
  have hb4' : b4 = Fl4Spec.refillReady σ5.curTime (Fl4Spec.refillHd y) := by
    have := congrArg (fun q => (b4, σ5) ∈ q.1) hb4; simpa using this.symm
  by_cases hr4 : b4 = true
  · rw [if_pos hr4]
    refine WP.spec_bind (Fl4Proofs.P3.Sched.sufficient_refines s5 _ σ5 hS5 hi2C hky5 hya 0#u64 (hmb _)) ?_
    rintro b5 hb5
    rw [Fl4Proofs.P3.Sched.getScRefillSufficient_eq hky5 hne5] at hb5
    have hb5' : b5 = Fl4Spec.refillSufficient (U64.bv 0#u64) (Fl4Spec.refillHd y) := by
      have := congrArg (fun q => (b5, σ5) ∈ q.1) hb5; simpa using this.symm
    have hr5 : ¬ b5 = true := fun h => hnrel ⟨by rw [← htm5, ← hb4']; exact hr4, by rw [← e0, ← hb5']; exact h⟩
    rw [if_neg hr5]
    exact tmo
  · rw [if_neg hr4]
    exact tmo

end
end Fl4Proofs.P3
