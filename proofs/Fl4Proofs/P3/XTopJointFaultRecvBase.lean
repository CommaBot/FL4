/-
The register and buffer footprint proofs for cap-fault transfer, and the
shared fault write at the native state relation.
-/
import Fl4Proofs.P3.XTopJointFaultEp
import Fl4Proofs.P3.XTopJointSendPushD
import Fl4Proofs.P3.EpSendF
import Fl4Proofs.P3.BufFr
import Fl4Proofs.P3.BufFrA
import Fl4Proofs.P3.BufJ
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- **`JAtZ` across a quiet step writing `FinW` words** (XTopJointRegFrame's
`JAtZ.reg_frameF` with the footprint `FinW`). -/
theorem JAtZB.fin_frameF (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σ' : Fl4Spec.State Unit}
    {Ac' : Set U64}
    (hI3 : IRel st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c s' σ')
    (hw : P1.WritesIn st s s' (Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ)) (hA : QKY σ σ') (hyk : YKeep σ σ')
    (hInv : Inv σ')
    (hblk : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac' s')
    (hfoot : P1.WritesIn st s s' (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H)
      (P1.Heap.scBits H) ∅ s)) :
    JAtZB (L := L) arI AR Z H Cs Ac' Lst D s' a σ' := by
  have hI := J.xtop.irelK J.ks J.buf
  have hwC : P1.WritesIn st s s' (CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c s σ) := hw.mono fun b hb => Or.inl hb
  have hF : IFrame (L := L) Z.th s s' := IRel.iframe_of hI hwC fun b hb => CnW.oobj hI.2.2.1 hb
  have hwF := hw
  have hck : Fl4Proofs.P3.CKeep σ σ' := hA.ckeepP
  have hAR : AR a σ.archState.x64CurrentCr3 := J.xtop.fin.1.1.2.2.2.2.2.2
  obtain ⟨V', hX3⟩ := XTopAt.irel_same J.xtop hI3 hAR hF.1 hck.cdt hck.orig hck.ks hF.2
  have hks : L.ksb s' = L.ksb s := hF.2
  obtain ⟨k1, k2, kb, k3, k4⟩ := J.finW_keeps hwF
  have ck := hA.callKeep
  obtain ⟨hCR', hRP'⟩ := CallRel.carry J.call J.rp ⟨k3, k4⟩ hks ck
  have hRF' := RFree.carry J.rfree J.call k4 ck
  have hRR' := J.rrecv.frame k4 hA.khrb
  have hDbg := J.kw_dbg (hfoot.mono fun b hb => kw_empty_mono hb _)
  have hKd := J.kw_dbgKeep (hfoot.mono fun b hb => kw_empty_mono hb _)
  have hS3 : SchedRel st Z.N Z.T Z.C Z.c s' σ' := hI3.2.2.1
  have hAI3 : ActIdle σ' := hA.actIdle J.act
  have hdead : ∀ q ∈ D, DeadP (L := L) H s' q := J.deadP_qk hA hS3 hI3.1 hwF k3 hAI3.1 (J.yld.frame k2 hyk) hyk
  have hjpl : ∃ Tr Cq, JPlaced (L := L) Z.th H Tr Cq s' σ' := by
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    exact ⟨Tr, Cq, hJ.same hF.1 (fun q y n _ hq => hA.szKeep q.bv y n hq) hks (J.finW_irq hwF)
      (J.idleW_keep hS3 hA.idle hA.isc).2⟩
  have hkern := J.kern_keep hks hwF.2.1 hS3 hA.ct hA.csc (fun sl h => Or.inl (by rw [← hA.orig]; exact h))
    (by rw [hA.arch])
    (fun q ao h => (hA.oth (fun _ e => by cases e) (fun _ _ e => by cases e)).2 h) hDbg
    (D' := D)
  have R : JRest (L := L) arI (Z.mv Z.G V') H Cs Ac' Lst D s' σ' :=
    ⟨hCR', hRF', hRR', J.yld.frame k2 hyk, J.mcp.frame k1 hA.mcpKeep, J.buf.frame kb hA.bufKeep, hRP',
      J.apart.sc_frame hks hA.szKeep, hjpl, J.jcov_keep hks hF.1 hdead (J.idleW_keep hS3 hA.idle hA.isc)
        (DXKeep.of_dbg hKd (J.tdkeep_of hwF fun _ hb => Ipc.FinW.ntd J.xtop.fin.1.1.1 hb)), hkern,
      J.finW_utc hwF hF.1 hA.cdt hA.orig hA.arch hDbg, hA.nsc J.nsc, hInv, hA.cur J.cur, hA.own J.own, hA.off J.off,
      hAI3, hA.bsa J.bsa, hA.isorted J.isorted, hA.curRunM J.curRun, hblk⟩
  have hC0 := JCs.sameB J hF.1 hA.ksz
  have hC : JCs (L := L) (Z.mv Z.G V') s' σ' := ⟨hC0.del, hC0.ut, hC0.finM, hC0.sfree⟩
  exact J.cs_frameI hks hX3 hwF (fun b hb => Ipc.FinW.oobj J.xtop.fin.1.1.1 hb) (fun b hb => Ipc.FinW.nv J.xtop.fin.1.1.1 hb) hA.arch (fun q ao h => (hA.oth (fun _ e => by cases e) (fun _ _ e => by cases e)).2 h) hA.szKeep hF.1 hA.kback hA.ipcFr hC R hKd hck.orig (J.idleW_keep hS3 hA.idle hA.isc).1 J.zD

/-- `JAtZB.fin_frameF` at `JAtZ` (via `JAtZ.toB`). -/
theorem JAtZ.fin_frameF (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σ' : Fl4Spec.State Unit}
    {Ac' : Set U64}
    (hI3 : IRel st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c s' σ')
    (hw : P1.WritesIn st s s' (Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ)) (hA : QKY σ σ') (hyk : YKeep σ σ')
    (hInv : Inv σ')
    (hblk : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac' s')
    (hfoot : P1.WritesIn st s s' (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H)
      (P1.Heap.scBits H) ∅ s)) :
    ∃ V', JAtZ (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst D s' a σ' :=
  ⟨Z.vs, (Fl4Proofs.P3.JAtZB.fin_frameF (J := J.toB) (hI3 := hI3) (hw := hw) (hA := hA) (hyk := hyk) (hInv := hInv) (hblk := hblk) (hfoot := hfoot)).toJAtZ (J.ext_oobj hw (fun _ hb => Ipc.FinW.oobj J.xtop.fin.1.1.1 hb)
    (fun _ hb => Ipc.FinW.nv J.xtop.fin.1.1.1 hb))⟩

set_option maxHeartbeats 4000000 in
/-- **`set_fault` of a cap fault at `J`** (module docstring): the thread not
blocked on send (so `Inv.rd`'s class is unchanged), P1's `CanBlock` of any
thread carried. -/
theorem JAtZB.setFaultJG (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hns : ∀ e d, x.tcbState ≠ .blockedOnSend e d)
    {t0 : U64} (hcb : P1.CanBlock st (P1.Heap.tcbs H) Ac s t0)
    {f : error.Fault} {f' : Fl4Spec.Fault} (hf : FaultCorrG f f') :
    faults.set_fault st s t f ⦃ s' => JAtZB (L := L) arI AR Z H Cs Ac Lst D s' a
      (updK σ t.bv (.tcb { x with tcbFault := some f' })) ∧ P1.CanBlock st (P1.Heap.tcbs H) Ac s' t0 ∧
      P1.WritesIn st s s' (Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ) ⦄ := by
  have hP0 := J.ip
  have hI := J.xtop.irelK J.ks J.buf
  have htH : t ∈ P1.Heap.tcbs H := J.zH.1 t ht
  have hTH : P1.TcbPlaced (P1.Heap.tcbs H) := by rw [← J.tcbs_eq.1]; exact hP0.e.tcb
  refine WP.spec_mono (WP.spec_and (set_fault_G_top hP0 hI ht hk hf)
      (WP.spec_and (P1.faults.set_fault.blk (U := ∅) s t f (t0 := t0) J.blk htH
        (fun _ h => by simp at h) hcb)
        (P1.faults.set_fault.kw (Cs := Cs) (Sg := P1.Heap.frame H) (Scs := P1.Heap.scs H) (Z := P1.Heap.scBits H)
          (Es := ∅) s t f hTH htH))) ?_
  rintro s7 ⟨⟨⟨-, hI7⟩, hw7⟩, ⟨hblk7, -, hcb7⟩, hfoot7⟩
  have hwF : P1.WritesIn st s s7 (Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ) := by
    refine hw7.mono fun w0 hw0 => ?_
    obtain ⟨K, k1, k2, k6⟩ := hw0
    exact Or.inr ⟨t, ht, K, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩, k6⟩
  set y : Fl4Spec.Tcb := { x with tcbFault := some f' }
  have hA : QKY σ (updK σ t.bv (.tcb y)) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun p => ?_⟩
    by_cases hp : p = t.bv
    · subst hp; exact Or.inr (Or.inl ⟨x, y, hk, by simp [updK], rfl⟩)
    · exact Or.inl (by simp [updK, hp])
  have J' := J.fin_frameF hI7 hwF hA (YK.YKS.updTcb (y := y) hk rfl).ykeep
    (J.inv.updSame (y := y) hk rfl rfl (Or.inr hns)) hblk7 hfoot7
  exact ⟨J', hcb7, hwF⟩

/-- The cap-fault instance of the shared fault write. -/
theorem JAtZB.setFaultCapJ (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hns : ∀ e d, x.tcbState ≠ .blockedOnSend e d)
    {t0 : U64} (hcb : P1.CanBlock st (P1.Heap.tcbs H) Ac s t0)
    {f : error.Fault} {f' : Fl4Spec.Fault} (hf : CapFaultCorr f f') :
    faults.set_fault st s t f ⦃ s' => JAtZB (L := L) arI AR Z H Cs Ac Lst D s' a
      (updK σ t.bv (.tcb { x with tcbFault := some f' })) ∧ P1.CanBlock st (P1.Heap.tcbs H) Ac s' t0 ∧
      P1.WritesIn st s s' (Ipc.FinW (st := st) Z.T Z.N Z.C Z.c s σ) ⦄ :=
  J.setFaultJG ht hk hns hcb (FaultCorrG.cap hf)

/-- `JAtZB.setFaultCapJ` at `JAtZ` (via `JAtZ.toB`). -/
theorem JAtZ.setFaultCapJ (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hns : ∀ e d, x.tcbState ≠ .blockedOnSend e d)
    {t0 : U64} (hcb : P1.CanBlock st (P1.Heap.tcbs H) Ac s t0)
    {f : error.Fault} {f' : Fl4Spec.Fault} (hf : CapFaultCorr f f') :
    faults.set_fault st s t f ⦃ s' => ∃ V, JAtZ (L := L) arI AR (Z.mv Z.G V) H Cs Ac Lst D s' a
      (updK σ t.bv (.tcb { x with tcbFault := some f' })) ∧ P1.CanBlock st (P1.Heap.tcbs H) Ac s' t0 ⦄ :=
  WP.spec_mono (Fl4Proofs.P3.JAtZB.setFaultCapJ (J := J.toB) (ht := ht) (hk := hk) (hns := hns) (hcb := hcb) (hf := hf)) fun _ ⟨B, hcb, hw⟩ =>
    ⟨Z.vs, B.toJAtZ (J.ext_oobj hw (fun _ hb => Ipc.FinW.oobj J.xtop.fin.1.1.1 hb)
      (fun _ hb => Ipc.FinW.nv J.xtop.fin.1.1.1 hb)), hcb⟩

end

/-! ## The fault transfer to a receiver without a receive buffer, on `IRel` -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

theorem set_mr_rg0 {T : Set U64} (hT : P1.TcbPlaced T) {s0 s : S} {rcv i v : U64} (hr : rcv ∈ T)
    (h : P1.WritesIn st s0 s (XferRegW T ∅)) :
    msg.set_mr st s rcv 0#u64 i v ⦃ r => P1.WritesIn st s0 r.2 (XferRegW T ∅) ⦄ := by
  unfold msg.set_mr
  split
  · refine WP.spec_bind (msg.msg_register.lt i) fun rg hrg => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.rg (v := v) (s := s) hT hr hrg) fun s2 w2 => ?_
    simp only [lift, bind_ok, WP.spec_ok]
    exact rg_trans h w2
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact h

theorem set_mrs_lookup_failure_rg0 {T : Set U64} (hT : P1.TcbPlaced T) {s0 s : S} {rcv off : U64}
    {lf : error.LookupFault} (hr : rcv ∈ T) (h : P1.WritesIn st s0 s (XferRegW T ∅)) :
    faults.set_mrs_lookup_failure st s rcv 0#u64 lf off ⦃ r => P1.WritesIn st s0 r.2 (XferRegW T ∅) ⦄ := by
  unfold faults.set_mrs_lookup_failure
  refine WP.spec_bind (P0.error.LookupFault.type_code.p0 lf) fun i _ => ?_
  refine WP.spec_bind (set_mr_rg0 (v := i) (i := off) hT hr h) ?_
  rintro ⟨i1, s1⟩ h1
  simp only at h1
  try simp only [WP.uncurry'_pair]
  split
  · exact (WP.spec_ok _).2 h1
  · try simp only [lift, bind_ok]
    exact set_mr_rg0 hT hr h1
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rg0 hT hr h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    exact set_mr_rg0 hT hr h2
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rg0 hT hr h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rg0 hT hr h2) ?_
    rintro ⟨_, s3⟩ h3
    simp only at h3
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    exact set_mr_rg0 hT hr h3

/-- **`do_ipc_transfer`'s footprint, a cap-faulted sender and a receiver
without a buffer**: the receiver's registers only. -/
theorem do_ipc_transfer_capF_rg {T : Set U64} (hT : P1.TcbPlaced T) {snd rcv : U64} (hr : rcv ∈ T) (s : S) (a : A)
    (ep badge : U64) (grant : Bool)
    (hb : msg.lookup_ipc_buffer st s true rcv ⦃ w => w = 0#u64 ⦄)
    (hty : L.mem s (tFaultA snd) = fl4_abi.consts.fault.CapFault) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => P1.WritesIn st s s' (XferRegW T ∅) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind hb ?_
  rintro rb rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
  rintro ft rfl
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault fl4_abi.consts.fault.NullFault; decide)]
  unfold ipc.do_fault_transfer
  refine WP.spec_bind (Pₘ := fun r : U64 × S => P1.WritesIn st s r.2 (XferRegW T ∅)) ?_ ?_
  · unfold faults.set_mrs_fault
    refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
    rintro ty rfl
    refine WP.spec_bind (P0.obj.Tcb.fault_w0.p0 st snd s hS) fun w0 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.fault_w1.p0 st snd s hS) fun w1 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.fault_w2.p0 st snd s hS) fun w2 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s _ hS) fun pc _ => ?_
    rw [if_pos hty]
    refine WP.spec_bind (set_mr_rg0 hT hr (P1.WritesIn.refl s _)) ?_
    rintro ⟨_, s1⟩ h1
    simp only at h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (set_mr_rg0 hT hr h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (set_mr_rg0 hT hr h2) ?_
    rintro ⟨_, s3⟩ h3
    simp only at h3
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (P0.faults.lookup_failure.p0 st s3 snd hS) fun lf _ => ?_
    exact set_mrs_lookup_failure_rg0 hT hr h3
  rintro ⟨sent, s1⟩ h1
  simp only at h1
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s1 hS) fun ft _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := fun s3 => P1.WritesIn st s s3 (XferRegW T ∅)) ?_
    fun s3 h3 => WP.spec_mono (obj.Tcb.set_reg.rg (s := s3) (v := badge) hT hr
      (by simp [layout.reg.BADGE, layout.reg.RDI])) fun s4 w4 => rg_trans h3 w4
  unfold msg.set_msg_info
  exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
    WP.spec_mono (obj.Tcb.set_reg.rg (v := w) (s := s1) hT hr (by simp [layout.reg.MSG_INFO, layout.reg.RSI]))
      fun s4 w4 => rg_trans h1 w4

end

section SpecF
open Fl4Spec

/-- The receiver's TCB after the fault transfer of a cap fault without a
receive buffer (EpFaultNone's `doFaultTransfer_eqN` with `makeFaultMsg_cap`). -/
def fxTcb (xr xs : Tcb) (cf : ObjRef) (rp : Bool) (lf : LookupFailure) (b : Word) : Tcb :=
  Notif.setReg (Notif.setReg (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs
      (capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) cf rp lf))) msg_info_register
    (messageInfoToData ⟨natToLen (min 4 (capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) cf rp lf).length),
      0, 0, 1⟩)) badge_register b

theorem fxTcb_eqA (xr xs : Tcb) (cf : ObjRef) (rp : Bool) (lf : LookupFailure) (b : Word) :
    fxTcb xr xs cf rp lf b = { xr with tcbArch := (fxTcb xr xs cf rp lf b).tcbArch } := rfl

/-- The spec's `do_ipc_transfer` of a cap-faulted sender to a receiver
without a receive buffer. -/
theorem doIpcTransfer_capF_eq {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) {cf : ObjRef} {rp : Bool}
    {lf : LookupFailure} (hf : xs.tcbFault = some (.capFault cf rp lf)) (hrb : Endp.ipcBufOf true xr = none)
    (ep : Option ObjRef) (badge : Word) (grant : Bool) :
    doIpcTransfer (Z := Unit) snd ep badge grant rcv σ =
      ({((), updK σ rcv (.tcb (fxTcb xr xs cf rp lf badge)))}, False) := by
  have h0 : doIpcTransfer (Z := Unit) snd ep badge grant rcv σ = doFaultTransfer (Z := Unit) badge snd rcv none σ := by
    unfold doIpcTransfer
    rw [nd_bind_one (lookupIpcBuffer_eq hkr true), hrb, nd_bind_one (threadGet_eq _ hks), hf]
  rw [h0, doFaultTransfer_eqN hks hkr hf (makeFaultMsg_cap hks cf rp lf) badge]
  simp only [mrStateN, updK, Function.update_idem]
  rfl

/-- The spec's `send_ipc` of a faulted sender (`call = false`) to a waiting
receiver when the sender gets no reply: it becomes `Inactive` (EpSendF's
`sendIpc_callInactiveF_eq` for any `canDonate`). -/
theorem sendIpc_faultInactive_eq {σ : State Unit} {t e d : ObjRef} {q : List ObjRef} {don : Bool}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) (htd : t ≠ d) {e' : ObjRef} {rep : Option ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' rep dd) (blk : Bool) (badge : Badge) (g gr : Bool)
    (hcond : ¬ ((g = true ∨ gr = true) ∧ rep ≠ none)) {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3))
    (hf3 : xt3.tcbFault ≠ none) :
    sendIpc (Z := Unit) blk false badge g gr don t e σ =
      specWakeTailE d (stsAct (updK (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t) d
        (.tcb { x3 with tcbState := .running })) d) := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    simp [hde, hkd]
  have hkd3' : (stsAct (updK σ3 t (.tcb { xt3 with tcbState := .inactive })) t).kheap d = some (.tcb x3) := by
    rw [stsAct_kheap]; simp [Ne.symm htd, hkd3]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind', nd_bind_one hT, nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3)]
    have hc : (false = true ∨ xt3.tcbFault ≠ none) := Or.inr hf3
    simp only [hc, ↓reduceIte]
    rw [if_neg hcond, nd_bind_one (Notif.setThreadState_eq _ hkt3), nd_bind_one (Notif.setThreadState_eq _ hkd3')]
    rfl

/-- The spec's `send_ipc` of a faulted sender (`call = false`) to a waiting
receiver `d` with a reply object `r`, the grant or grant-reply right: the
reply push (EpCall's `sendIpc_call_eq` for the fault branch). -/
theorem sendIpc_faultPush_eq {σ : State Unit} {t e d : ObjRef} {q : List ObjRef} {don : Bool}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' r : ObjRef} {dd : ReceiverPayload}
    (hst : xd.tcbState = .blockedOnReceive e' (some r) dd) (blk : Bool) (badge : Badge) (g gr : Bool)
    (hg : g = true ∨ gr = true) {σ2 σ3 σ4 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) (some r) σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3))
    (hPush : replyPush (Z := Unit) t d r don σ3 = ({((), σ4)}, False)) {x4 : Tcb}
    (hkd4 : σ4.kheap d = some (.tcb x4)) (hf3 : xt3.tcbFault ≠ none) :
    sendIpc (Z := Unit) blk false badge g gr don t e σ =
      specWakeTailE d (stsAct (updK σ4 d (.tcb { x4 with tcbState := .running })) d) := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    simp [hde, hkd]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind', nd_bind_one hT, nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3),
      nd_bind_one (threadGet_eq _ hkt3)]
    have hg' : (g = true ∨ gr = true) ∧ (some r : Option ObjRef) ≠ none := ⟨hg, by simp⟩
    have hc : (false = true ∨ xt3.tcbFault ≠ none) := Or.inr hf3
    simp only [hc, ↓reduceIte, hg', the]
    rw [if_pos ⟨trivial, by simp⟩]
    rw [nd_bind_one hPush, nd_bind_one (Notif.setThreadState_eq _ hkd4)]
    rfl

end SpecF

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- **`do_ipc_transfer` of a cap-faulted sender to a receiver without a
receive buffer**, on `SRN (SRS (SRT … SRE))` with `IpcBufCapOK` at the state
(EpFaultNone's `do_ipc_transfer_faultN` on XTopJointSendRecv's
`epHyps_buf`/`epBufHyps_buf`; the spec's outcome
`doIpcTransfer_capF_eq`). -/
theorem do_ipc_transfer_capFJ {th : TypedHeap} {cr : Fl4Spec.Cr3} {N T C E R : Set U64}
    {B : Set (U64 × Fl4Spec.Word)} {c : U64} (hP : EPlaced T E R B)
    (hHE : EpHyps st T E R B (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c))))
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (hR : EpStateRel T E R B (L.mem s) σ)
    (hSR : SRN st N T (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c))) s σ)
    (hOK : Endp.IpcBufCapOK σ)
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) {cf : Fl4Spec.ObjRef} {rp : Bool}
    {lf : Fl4Spec.LookupFailure} (hf : xs.tcbFault = some (.capFault cf rp lf))
    (hrb : Endp.ipcBufOf true xr = none) (ep badge : U64) (grant : Bool) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' =>
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv (some ep.bv) badge.bv grant rcv.bv σ =
        ({((), Notif.updK σ rcv.bv (.tcb (fxTcb xr xs cf rp lf badge.bv)))}, False) ∧
      EpStateRel T E R B (L.mem s') (Notif.updK σ rcv.bv (.tcb (fxTcb xr xs cf rp lf badge.bv))) ∧
      (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c)) s'
        (Notif.updK σ rcv.bv (.tcb (fxTcb xr xs cf rp lf badge.bv))) ∧
        Endp.IpcBufCapOK (Notif.updK σ rcv.bv (.tcb (fxTcb xr xs cf rp lf badge.bv)))) ∧
      Agree (L.mem s) (L.mem s') (fun b => ¬ RcvReg rcv b ∧ ¬ BufW B b) ⦄ := by
  have hspec := doIpcTransfer_capF_eq hks hkr hf hrb (some ep.bv) badge.bv grant
  refine WP.spec_mono (do_ipc_transfer_faultN (ar := arI) (epHyps_buf hHE)
    (epBufHyps_buf (st := st) (th := th) (cr := cr) (N := N) (T := T) (C := C) (E := E) (R := R) (B := B) (c := c))
    hP s a σ hR ⟨hSR.1, hOK⟩ hs hr hne hks hkr hf trivial hrb ep badge grant) ?_
  rintro s' ⟨σ', h1, h2, h3, h4, -⟩
  have e : σ' = Notif.updK σ rcv.bv (.tcb (fxTcb xr xs cf rp lf badge.bv)) :=
    (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h1.symm.trans hspec))))
  subst e
  exact ⟨hspec, h2, h3, h4⟩

/-! ## The cap-fault transfer into a receive buffer -/

theorem updK_setUm_updK (σ0 : Fl4Spec.State Unit) (r : Fl4Spec.ObjRef) (o1 o2 : Fl4Spec.KernelObject)
    (m : Fl4Spec.Word → Fl4Spec.Word8) :
    Notif.updK (Endp.setUm (Notif.updK σ0 r o1) m) r o2 = Notif.updK (Endp.setUm σ0 m) r o2 := by
  unfold Notif.updK Endp.setUm
  simp only [Function.update_idem]
  try rfl

/-- `set_mr` of word `i < 127` into a receiver with a buffer at `rw`: the
receiver's registers or its buffer words. -/
theorem set_mr_rgB {T : Set U64} (hT : P1.TcbPlaced T) {s0 s : S} {rcv rw i v : U64} (hr : rcv ∈ T)
    (hrw0 : rw ≠ 0#u64) (hal : ∀ i : U64, i.val < 128 → P1.Aligned (Endp.fl4BufA rw i)) (hi : i.val < 127)
    (h : P1.WritesIn st s0 s (XferBW T rw)) :
    msg.set_mr st s rcv rw i v ⦃ r => P1.WritesIn st s0 r.2 (XferBW T rw) ⦄ := by
  unfold msg.set_mr
  split
  · refine WP.spec_bind (msg.msg_register.lt i) fun rg hrg => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.rg (v := v) (s := s) hT hr hrg) fun s2 w2 => ?_
    simp only [lift, bind_ok, WP.spec_ok]
    exact (h.trans w2).mono fun b hb => hb.elim id Or.inl
  · have hb : (rw != 0#u64) = true := by simpa using hrw0
    simp only [hb, ↓reduceIte, lift, bind_ok]
    have hv : (core.num.U64.wrapping_add i 1#u64).val = i.val + 1 := wadd_val i 1 (by omega) _ rfl
    refine WP.spec_bind (Endp.msg.buf_set.spec s rw _ v) ?_
    rintro s1 rfl
    simp only [WP.spec_ok]
    exact (h.trans ((P1.writesIn_wr (hal _ (by omega))).mono fun b hb' => (⟨_, by omega, hb'⟩ : RBufW rw b))).mono
      fun b hb' => hb'.elim id Or.inr

theorem set_mrs_lookup_failure_rgB {T : Set U64} (hT : P1.TcbPlaced T) {s0 s : S} {rcv rw off : U64}
    {lf : error.LookupFault} (hr : rcv ∈ T) (hrw0 : rw ≠ 0#u64)
    (hal : ∀ i : U64, i.val < 128 → P1.Aligned (Endp.fl4BufA rw i)) (hoff : off.val ≤ 3)
    (h : P1.WritesIn st s0 s (XferBW T rw)) :
    faults.set_mrs_lookup_failure st s rcv rw lf off ⦃ r => P1.WritesIn st s0 r.2 (XferBW T rw) ⦄ := by
  unfold faults.set_mrs_lookup_failure
  refine WP.spec_bind (P0.error.LookupFault.type_code.p0 lf) fun i _ => ?_
  refine WP.spec_bind (set_mr_rgB (v := i) (i := off) hT hr hrw0 hal (by omega) h) ?_
  rintro ⟨i1, s1⟩ h1
  simp only at h1
  try simp only [WP.uncurry'_pair]
  split
  · exact (WP.spec_ok _).2 h1
  · try simp only [lift, bind_ok]
    exact set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 1 (by omega) _ rfl]; omega) h1
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 1 (by omega) _ rfl]; omega) h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    exact set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 2 (by omega) _ rfl]; omega) h2
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 1 (by omega) _ rfl]; omega) h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 2 (by omega) _ rfl]; omega) h2) ?_
    rintro ⟨_, s3⟩ h3
    simp only at h3
    try simp only [WP.uncurry'_pair]
    try simp only [lift, bind_ok]
    exact set_mr_rgB hT hr hrw0 hal (by rw [wadd_val off 3 (by omega) _ rfl]; omega) h3

/-- **`do_ipc_transfer`'s footprint, a cap-faulted sender and a receiver
with a buffer at `rw`**: the receiver's registers and its buffer words. -/
theorem do_ipc_transfer_capF_rgB {T : Set U64} (hT : P1.TcbPlaced T) {snd rcv : U64} (hr : rcv ∈ T) (s : S) (a : A)
    (ep badge : U64) (grant : Bool) {rw : U64} (hrw0 : rw ≠ 0#u64)
    (hal : ∀ i : U64, i.val < 128 → P1.Aligned (Endp.fl4BufA rw i))
    (hb : msg.lookup_ipc_buffer st s true rcv ⦃ w => w = rw ⦄)
    (hty : L.mem s (tFaultA snd) = fl4_abi.consts.fault.CapFault) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => P1.WritesIn st s s' (XferBW T rw) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind hb ?_
  rintro rb rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
  rintro ft rfl
  rw [hty, if_neg (by unfold fl4_abi.consts.fault.CapFault fl4_abi.consts.fault.NullFault; decide)]
  unfold ipc.do_fault_transfer
  refine WP.spec_bind (Pₘ := fun r : U64 × S => P1.WritesIn st s r.2 (XferBW T rb)) ?_ ?_
  · unfold faults.set_mrs_fault
    refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
    rintro ty rfl
    refine WP.spec_bind (P0.obj.Tcb.fault_w0.p0 st snd s hS) fun w0 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.fault_w1.p0 st snd s hS) fun w1 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.fault_w2.p0 st snd s hS) fun w2 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s _ hS) fun pc _ => ?_
    rw [if_pos hty]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal
      (by rw [show (0#u64 : U64).val = 0 from rfl]; omega) (P1.WritesIn.refl s _)) ?_
    rintro ⟨_, s1⟩ h1
    simp only at h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal (by rw [show (1#u64 : U64).val = 1 from rfl]; omega) h1) ?_
    rintro ⟨_, s2⟩ h2
    simp only at h2
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (set_mr_rgB hT hr hrw0 hal (by rw [show (2#u64 : U64).val = 2 from rfl]; omega) h2) ?_
    rintro ⟨_, s3⟩ h3
    simp only at h3
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (P0.faults.lookup_failure.p0 st s3 snd hS) fun lf _ => ?_
    exact set_mrs_lookup_failure_rgB hT hr hrw0 hal (by rw [show (3#u64 : U64).val = 3 from rfl]) h3
  rintro ⟨sent, s1⟩ h1
  simp only at h1
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s1 hS) fun ft _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := fun s3 => P1.WritesIn st s s3 (XferBW T rb)) ?_
    fun s3 h3 => WP.spec_mono (obj.Tcb.set_reg.rg (s := s3) (v := badge) hT hr
      (by simp [layout.reg.BADGE, layout.reg.RDI])) fun s4 w4 => (h3.trans w4).mono fun b hb => hb.elim id Or.inl
  unfold msg.set_msg_info
  exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
    WP.spec_mono (obj.Tcb.set_reg.rg (v := w) (s := s1) hT hr (by simp [layout.reg.MSG_INFO, layout.reg.RSI]))
      fun s4 w4 => (h1.trans w4).mono fun b hb => hb.elim id Or.inl

set_option maxHeartbeats 16000000 in
/-- **The transfer step of a cap-faulted sender's `send_ipc` to a waiting
receiver, with or without a receive buffer** (XTopJointXferB's `xferStepJ`
for the fault transfer): on `IRel` by `do_ipc_transfer_capFJ` (no buffer) or
EpFaultMore's `do_ipc_transfer_fault` (a buffer; the spec's outcome by
`doFaultTransfer_eq`), the footprint `XferRegW ∪ RcvBufW`
(`do_ipc_transfer_capF_rg`, `do_ipc_transfer_capF_rgB`), P1's hole by
`xfer_all` or `blkX_bufw`. -/
theorem xferFaultStepJ {th : TypedHeap} {cr : Fl4Spec.Cr3} {N T C E R : Set U64}
    {B : Set (U64 × Fl4Spec.Word)} {c : U64} (hP0 : Ipc.IPlaced N T E R B) (hP : EPlaced T E R B)
    (hHE : EpHyps st T E R B (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c))))
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (hR : EpStateRel T E R B (L.mem s) σ)
    (hSR : SRN st N T (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c))) s σ)
    (hOK : Endp.IpcBufCapOK σ) (hBC : Endp.BufCover T B σ)
    {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) {cf : Fl4Spec.ObjRef} {rp : Bool}
    {lf : Fl4Spec.LookupFailure} (hf : xs.tcbFault = some (.capFault cf rp lf))
    (ep badge : U64) (grant : Bool)
    {T1 Cs1 Ω Sg Rp Scs Nt Ac1 X : Set U64} {H1 : P1.Heap} {Zb : U64 → Nat} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (hT1 : P1.TcbPlaced T1) (hr1 : rcv ∈ T1)
    (h : P1.SchedQueuesInvX st T1 Cs1 Ω H1 X s Q Rq) (hB : P1.BoundInv st T1 Ac1 s)
    (hX : P1.XInv st T1 Cs1 Ω Sg Rp Scs Nt Zb s) (hS : P1.SCsOK st T1 Ω Sg Scs Zb Ac1 s) (hSg : P1.SgOK st Ω Sg s)
    (hU : ∀ b, RcvBufW xr b → P1.OutsideObjs st T1 Cs1 s b ∧
      (∀ e, (H1 e = some .ep ∨ H1 e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) ∧ b ∉ Sg) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => ∃ (x' : Fl4Spec.Tcb)
      (um : Fl4Spec.Word → Fl4Spec.Word8),
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv (some ep.bv) badge.bv grant rcv.bv σ =
        ({((), Notif.updK (Endp.setUm σ um) rcv.bv (.tcb x'))}, False) ∧ x' = { xr with tcbArch := x'.tcbArch } ∧
      EpStateRel T E R B (L.mem s') (Notif.updK (Endp.setUm σ um) rcv.bv (.tcb x')) ∧
      (SRS st T (SRT st th cr N T C E R B c (SRE st N T C E R B c)) s'
          (Notif.updK (Endp.setUm σ um) rcv.bv (.tcb x')) ∧
        Endp.IpcBufCapOK (Notif.updK (Endp.setUm σ um) rcv.bv (.tcb x'))) ∧
      Agree (L.mem s) (L.mem s') (fun b => ¬ RcvReg rcv b ∧ ¬ BufW B b) ∧
      P1.WritesIn st s s' (fun b => XferRegW T1 ∅ b ∨ RcvBufW xr b) ∧
      P1.SchedQueuesInvX st T1 Cs1 Ω H1 X s' Q Rq ∧ P1.BoundInv st T1 Ac1 s' ∧ P1.XInv st T1 Cs1 Ω Sg Rp Scs Nt Zb s' ∧
      P1.SCsOK st T1 Ω Sg Scs Zb Ac1 s' ∧ P1.SgOK st Ω Sg s' ∧
      (∀ y ∈ T1, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
        L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)) ⦄ := by
  have hty : L.mem s (tFaultA snd) = fl4_abi.consts.fault.CapFault := by
    have hfr := (hR.at_tcb hs hks).faultR
    unfold FaultRel at hfr; rw [hf] at hfr; rw [hfr.1]; unfold fl4_abi.consts.fault.CapFault; rfl
  obtain ⟨⟨⟨G, hBt⟩, hBw⟩, -⟩ := hSR.1.1
  have hlb := lookup_buf_full s σ hBt.2.1.1 hBt.2.1.2.1 (Ipc.RelTopB.tcbT hBt hkr) hkr hOK true
  cases hrb : Endp.ipcBufOf true xr with
  | none =>
    have hlk : msg.lookup_ipc_buffer st s true rcv ⦃ w => w = 0#u64 ⦄ := WP.spec_mono hlb fun w hw => hw.1.2 hrb
    refine WP.spec_mono (WP.spec_and (do_ipc_transfer_capFJ hP hHE s a σ hR hSR hOK hs hr hne hks hkr hf hrb
      ep badge grant) (do_ipc_transfer_capF_rg (arI := arI) hT1 hr1 s a ep badge grant hlk hty)) ?_
    rintro s2 ⟨⟨e2, hR2, hS2, hA2⟩, w2⟩
    obtain ⟨h2, hB2, hX2, hS2', hSg2, -, -, -, -, f2, -⟩ :=
      P1.xfer_all h hB hX hS hSg (U := ∅) (fun b hb => absurd hb (Set.notMem_empty _))
        (w2.mono fun b hb => P1.XferRegW.foot hb)
    exact ⟨fxTcb xr xs cf rp lf badge.bv, σ.machineState.underlyingMemory, e2, fxTcb_eqA _ _ _ _ _ _, hR2, hS2,
      hA2, w2.mono fun b hb => Or.inl hb, h2, hB2, hX2, hS2', hSg2, f2⟩
  | some p =>
    obtain ⟨x0, hk0, hbw⟩ := hBw.bw rcv hr
    rw [hkr] at hk0; cases hk0
    have hlk : msg.lookup_ipc_buffer st s true rcv ⦃ w => w = ⟨p⟩ ⦄ := WP.spec_mono hlb fun w hw => by
      have hwb : w.bv = p := hw.2 hbw p hrb
      rw [← hwb]
    have hrw0 : (⟨p⟩ : U64) ≠ 0#u64 := by
      obtain ⟨w0, -, hw0⟩ := spec_exists hlb
      have hwb : w0.bv = p := hw0.2 hbw p hrb
      intro e
      have : w0 = 0#u64 := by rw [← e, ← hwb]
      rw [hw0.1.1 this] at hrb; cases hrb
    have hal : ∀ i : U64, i.val < 128 → P1.Aligned (Endp.fl4BufA ⟨p⟩ i) := fun i hi =>
      (hP.balign _ (hBC rcv hr xr true p hkr hrb ⟨p⟩ rfl i hi)).1
    have hBm := epBufMapHyps_bufC (st := st) (th := th) (cr := cr) (C := C) (c := c) hP0
    obtain ⟨rw1, -, hrw1, hmr⟩ := spec_exists (hBm.lookupMap s σ rcv xr true p hR ⟨⟨hSR.1, hOK⟩, hBC⟩ hr hkr hrb)
    have hu := hBm.frame s σ rcv xr p hR ⟨⟨hSR.1, hOK⟩, hBC⟩ hr hkr hrb
    have hal' : ∀ q ∈ mrPairs (Endp.capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) cf rp lf), (bufAddr p q.1).toNat % 8 = 0 ∧ Fl4Spec.inUserFrame (bufAddr p q.1) σ := by
      intro q hq
      have := (List.of_mem_zip hq).1
      simp at this
      exact ⟨bufAddr_aligned hP hmr _, hu _ (by omega)⟩
    have hspec0 : Fl4Spec.doIpcTransfer (Z := Unit) snd.bv (some ep.bv) badge.bv grant rcv.bv σ =
        Fl4Spec.doFaultTransfer (Z := Unit) badge.bv snd.bv rcv.bv (some p) σ := by
      unfold Fl4Spec.doIpcTransfer
      rw [nd_bind_one (lookupIpcBuffer_eq hkr true), hrb, nd_bind_one (threadGet_eq _ hks), hf]
    have hspec := hspec0.trans (doFaultTransfer_eq hks hkr hf (makeFaultMsg_cap hks cf rp lf) p hal' badge.bv)
    refine WP.spec_mono (WP.spec_and (Endp.do_ipc_transfer_fault (ar := arI) (epHyps_bufC hHE T) hBm hP s a σ hR ⟨⟨hSR.1, hOK⟩, hBC⟩
      hs hr hne hks hkr hf trivial hrb ep badge grant)
      (do_ipc_transfer_capF_rgB (arI := arI) hT1 hr1 s a ep badge grant hrw0 hal hlk hty)) ?_
    rintro s2 ⟨⟨σ', e2, hR2, hS2, hA2, -⟩, w2⟩
    have eσ := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (e2.symm.trans hspec)))
    simp only [mrState, updK_setUm_updK] at eσ
    subst eσ
    have hW : P1.WritesIn st s s2 (fun b => XferRegW T1 ∅ b ∨ RcvBufW xr b) :=
      w2.mono fun b hb => hb.imp_right fun h' => ⟨p, hrb, h'⟩
    obtain ⟨h2, hB2, hX2, hS2', hSg2, -, -, -, -, f2⟩ := blkX_bufw (l := rbList ⟨p⟩) h hB hX hS hSg
      (fun b hb => hU b ⟨p, hrb, mem_rbList.1 hb⟩) (w2.mono fun b hb => hb.imp_right mem_rbList.2)
    exact ⟨_, _, e2, rfl, hR2, hS2.1, hA2, hW, h2, hB2, hX2, hS2', hSg2, f2⟩

end


end

end Fl4Proofs.P3
