/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **`do_ipc_transfer` at `VmEptState`, every case**.

`VmEptState.xferAllV` is P3/XTopJointGrant's `JAtZ.xferAllJ` at a `VmEptState`: a faulted sender (`VmEptState.xferFaultV`, the
P3/XTopJointFault chain), no receive buffer (P3/VmEntryS3ReplyNormal's `VmEptState.replyRegsV`), or a receive buffer with
caps granted (`VmEptState.xferGrantV`, the P3/XTopJointGrant transfer loop). The proofs are those of the native lemmas with
`JAtZ` read as `VmEptState` (generated from them by textual edits); the native steps they use are lifted once here:
a register or buffer word written (`JAtZB.regWrJ` / `JAtZB.userWrJ` with their `NatFoot`, then `VmEptState.ofNat`),
`update_consumed` (`JAtZB.updConsumedN`), and one cap insert (`JAtZB.insDJXB`, then `VmEptState.ofCn` with the
inserted cap's VT-x view `VtOK` from `derive_vt`).

`VmEptState.replyMessageTransferV` discharges P3/VmEntryS3ReplyNormal's `ReplyMessageTransferV`.

Premises: [P] `hAT`, `hmax`, `htu` (only for a timeout fault of a sender with an SC, as `JAtZ.xferAllJ`). New file.
-/
import Fl4Proofs.P3.VmEntryS3ReplyNormal
import Fl4Proofs.P3.VmEntryS3Xfer
import Fl4Proofs.P3.XTopJointXferGB
import Fl4Proofs.P3.JAtZBUpdConsumed
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

end

/-! ## The native steps at `VmEptState` -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
  {VX XX : Set U64} {XL : U64 → Nat}

theorem VmEptState.xtop (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    XTopAt (L := L) AR Z s a σ := J.1.1.xtop
theorem VmEptState.ks (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    KsApart Z.N Z.T Z.E Z.R Z.B (L.ksb s) := J.1.1.ks
theorem VmEptState.buf (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    BufWordRel Z.T (L.mem s) σ := J.1.1.buf
theorem VmEptState.ip (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    IPlaced Z.N Z.T Z.E Z.R Z.B := J.1.1.ip
theorem VmEptState.jpl (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    ∃ Tr Cq, Sched.JPlaced (L := L) Z.th H Tr Cq s σ := J.1.1.jpl
theorem VmEptState.zH (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    (∀ t ∈ Z.T, H t = some .tcb) ∧ (∀ e ∈ Z.E, H e = some .ep) ∧ (∀ r ∈ Z.R, H r = some .reply) ∧
      (∀ n ∈ Z.N, H n = some .ntfn) := J.1.1.zH
theorem VmEptState.xferH (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) :
    Endp.IpcBufCapOK σ ∧ Endp.BufCover Z.T Z.B σ ∧ Vs.BufPlaced (L := L) Z.N Z.C Z.B Z.c s σ := J.1.1.xferH

/-- A thread's register read at a `VmEptState` (`JAtZ.regRead`). -/
theorem VmEptState.regRead (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (r : Fl4Spec.Register) :
    (L.mem s (regA t (regIdx r))).bv = x.tcbArch.tcbContext.userRegs r :=
  ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb ht hk).regs r

/-- A word of a TCB's receive buffer at a `VmEptState` (`JAtZ.bufWord`). -/
theorem VmEptState.bufWord (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) (hOK : Endp.IpcBufCapOK σ)
    {t : U64} (ht : Z.th t = some .tcb) {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) {q : Fl4Spec.ObjRef}
    (hq : Endp.ipcBufOf true x = some q) (k : Nat) (hk128 : k < 128) {b : U64} (hb : b.bv = Endp.bufAddr q k) :
    (∀ p k', H p = some k' → (∀ z, k' ≠ .other z) → b.val + 8 ≤ p.val ∨ p.val + 2 ^ k'.bits ≤ b.val) ∧
      ∃ o ko, σ.kheap o = some ko ∧ o.toNat ≤ b.val ∧ b.val < o.toNat + 2 ^ Fl4Spec.objBits ko :=
  J.1.1.bufWordG hOK ht hk hq k hk128 hb

/-- One register write of a thread at a `VmEptState` (`JAtZB.regWrJ`, then `VmEptState.ofNat`). -/
theorem VmEptState.regWrJ (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (r : Fl4Spec.Register) (v : U64)
    (hX2 : IRel st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c (L.wr s (regA t (regIdx r)) v)
      (updK σ t.bv (.tcb (setReg x r v.bv)))) :
    ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D (L.wr s (regA t (regIdx r)) v) a
      (updK σ t.bv (.tcb (setReg x r v.bv))) :=
  let ⟨V, B', F⟩ := J.1.1.regWrJ ht hk r v hX2
  ⟨V, J.ofNat B' F⟩

/-- One IPC-buffer word written at a `VmEptState` (`JAtZB.userWrJ` with `JAtZB.userWrN`, then `VmEptState.ofNat`). -/
theorem VmEptState.userWrJ (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    (hBP : BufPlaced (L := L) Z.N Z.C Z.B Z.c s σ) {wp : U64 × Fl4Spec.Word} (hwB : wp ∈ Z.B)
    (hAp : ∀ q k, H q = some k → (∀ z, k ≠ .other z) → wp.1.val + 8 ≤ q.val ∨ q.val + 2 ^ k.bits ≤ wp.1.val)
    (hObj : ∃ o ko, σ.kheap o = some ko ∧ o.toNat ≤ wp.1.val ∧ wp.1.val < o.toNat + 2 ^ Fl4Spec.objBits ko)
    (v : U64) :
    VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D (L.wr s wp.1 v) a
      (Endp.setUm σ (Endp.storeMem σ.machineState.underlyingMemory wp.2 v.bv)) :=
  J.ofNat (V' := Z.vs) (J.1.1.userWrJ hBP hwB hAp hObj v) (J.1.1.userWrN hBP hwB hAp v)

set_option maxHeartbeats 4000000 in
/-- `update_consumed` of an SC at a `VmEptState` (`JAtZB.updConsumedN`, then `VmEptState.ofNat`). -/
theorem VmEptState.updConsumedJ (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) {p t : U64} (hpC : p ∈ Z.C)
    (ht : t ∈ Z.T) :
    schedcontext.update_consumed st arI s a p ⦃ r => ∃ σ1 c,
      Fl4Spec.schedContextUpdateConsumed (Z := Unit) p.bv σ = ({(c, σ1)}, False) ∧
      ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D r.2 a σ1 ⦄ :=
  WP.spec_mono (J.1.1.updConsumedN hAT hmax htu hpC ht) fun _ ⟨σ1, c, h1, V, B', F⟩ => ⟨σ1, c, h1, V, J.ofNat B' F⟩

set_option maxHeartbeats 8000000 in
/-- One cap insert at a `VmEptState` (`JAtZ.insDJ`'s statement, with the inserted cap's VT-x view `hvt`):
`JAtZB.insDJXB`, then `VmEptState.ofCn` (`cnVtx_ins`, the TCBs' own slots kept). -/
theorem VmEptState.insDJV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {ps pd : U64} {rs rd : Nat} (hps : Z.th ps = some (.cnode rs)) (hpd : Z.th pd = some (.cnode rd))
    {idxs idxd : List Bool} (hls : idxs.length = rs) (hld : idxd.length = rd)
    {srcC : capability.Cap} (hsrcC : capAt (L.mem s) (cslotAddr (ps.bv, idxs)) = ok srcC)
    (hsnn : srcC ≠ .Null)
    (hdst : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null)
    (cc : capability.Cap) (ac : Fl4Spec.Cap) (hca : CapRel cc ac) (hcv : CapValid Z.th cc) (he : EncWf cc)
    (hcnn : cc ≠ .Null) (hsh : shape cc = shape srcC) (hbd : badgeF cc = badgeF srcC ∨ badgeF srcC = 0#u64)
    (hut : isUt srcC = true → ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (ps.bv, idxs))) (hzb : isZb srcC = false)
    (hkey : okey cc = okey srcC)
    (hv : ∀ P L4 L3 L2 L1 : Set U64, Vs.VCapOK P L4 L3 L2 L1 srcC → Vs.VCapOK P L4 L3 L2 L1 cc)
    (htu : Vs.TabUn cc → Vs.TabUn srcC) (hkr : Vs.Keyed2 cc srcC → cc = srcC) (hnt : ¬ Vs.TabUn cc)
    (huc : isUt srcC = true → cc = srcC) (hnat : Vs.NativeCap srcC → Vs.NativeCap cc)
    (hDs : DestCap Z.th (L.mem s) ps) (hDd : DestCap Z.th (L.mem s) pd) (hvt : VtOK srcC cc) :
    cdt.insert st s cc (cslotAddr (ps.bv, idxs)) (cslotAddr (pd.bv, idxd)) ⦃ s' => ∃ σ',
      Fl4Spec.capInsert (Z := Unit) ac (ps.bv, idxs) (pd.bv, idxd) σ = ({((), σ')}, False) ∧
      KeepCV σ σ' ∧ Ipc.CnK σ σ' ∧ L.ksb s' = L.ksb s ∧
      (∀ y, IsSlot Z.th y → y ≠ cslotAddr (ps.bv, idxs) → y ≠ cslotAddr (pd.bv, idxd) →
        capV (L.mem s') y = capV (L.mem s) y) ∧
      capV (L.mem s') (cslotAddr (pd.bv, idxd)) = cc ∧
      capV (L.mem s') (cslotAddr (ps.bv, idxs)) = (fullF srcC cc).getD srcC ∧
      ∃ G' : MdbGhost, VmEptState (L := L) arI VX XX XL AR (Z.mv G' Z.vs) H Cs Ac Lst D s' a σ' ⦄ := by
  have hAs : AbsSlot Z.th (ps.bv, idxs) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
  have hsd : cslotAddr (ps.bv, idxs) ≠ cslotAddr (pd.bv, idxd) := fun e => by
    rw [e, hdst] at hsrcC; exact hsnn (eq_of_ok_eq hsrcC).symm
  refine WP.spec_mono (J.1.1.insDJXB hps hpd hls hld hsrcC hsnn hdst cc ac hca hcv he hcnn hsh hbd hut hzb hkey hv htu
    hkr hnt huc hnat hDs hDd) ?_
  rintro s' ⟨σ', h1, h2, h3, h4, h5, h6, h7, G', B', hmS, hw, hT⟩
  exact ⟨σ', h1, h2, h3, h4, h5, h6, h7, G', J.ofCn B' hw
    (cnVtx_ins hAs.isSlot hAd.isSlot hsd (capV_of_capAt hsrcC) (capV_of_capAt hdst) h6 h7 h5 hvt) hmS
    (eptSlotStep_of_tcb fun t ht => hT 5 (by decide) t ht) h3⟩

/-! ## The transfer (generated from P3/XTopJointFault, P3/XTopJointXfer, P3/XTopJointGrant) -/

variable {σ0 : Fl4Spec.State Unit} {rcv : U64} {x0 : Fl4Spec.Tcb} {pb : Option Fl4Spec.ObjRef}

/-- `VmEptState` at the state after the words `ms` of a message. -/
def MrV {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A) (VX XX : Set U64) (XL : U64 → Nat)
    (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64)
    (D : Set U64) (a : A) (σ0 : Fl4Spec.State Unit) (rcv : U64) (x0 : Fl4Spec.Tcb) (pb : Option Fl4Spec.ObjRef)
    (s : S) (ms : List Fl4Spec.Word) : Prop :=
  ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D s a (jMrSt σ0 rcv.bv x0 pb ms)

theorem MrV.init {V : XVs} (J : VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D s a σ0)
    (hk0 : σ0.kheap rcv.bv = some (.tcb x0)) (pb : Option Fl4Spec.ObjRef) :
    MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s [] :=
  ⟨V, by rw [jMrSt_nil hk0]; exact J⟩

theorem MrV.appendN {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 none s ms)
    (h4 : 4 ≤ ms.length) (ys : List Fl4Spec.Word) :
    MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 none s (ms ++ ys) := by
  obtain ⟨V, J⟩ := h
  exact ⟨V, by rw [jMrSt_appendN _ _ _ _ _ h4]; exact J⟩

/-- A sender's register at a message state (its TCB unchanged). -/
theorem MrV.sndReg {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s ms)
    {snd : U64} (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs : Fl4Spec.Tcb}
    (hks : σ0.kheap snd.bv = some (.tcb xs)) (r : Fl4Spec.Register) :
    (L.mem s (regA snd (regIdx r))).bv = xs.tcbArch.tcbContext.userRegs r := by
  obtain ⟨V, J⟩ := h
  exact J.regRead hs (by rw [jMrSt_other _ _ _ _ _ hne]; exact hks) r

/-- A sender's fault words at a message state. -/
theorem MrV.sndFault {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s ms)
    {snd : U64} (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs : Fl4Spec.Tcb}
    (hks : σ0.kheap snd.bv = some (.tcb xs)) : FaultRel (L.mem s) snd xs.tcbFault := by
  obtain ⟨V, J⟩ := h
  exact ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs (by rw [jMrSt_other _ _ _ _ _ hne]; exact hks)).faultR

set_option maxHeartbeats 8000000 in
/-- **A message register written at `J`** (word `k < 4`). -/
theorem MrV.reg {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s ms)
    (hr : rcv ∈ Z.T) (k : Nat) (hk : k = ms.length) (hk4 : k < 4) (v : U64) :
    MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb (L.wr s (regA rcv (regIdx (Endp.mrIdx k))) v)
      (ms ++ [v.bv]) := by
  obtain ⟨V, J⟩ := h
  have hkr := jMrSt_rcv σ0 rcv.bv x0 pb ms
  have hX := reg_wr_irel J.ip (J.xtop.irelK J.ks J.buf) hr hkr (Endp.mrIdx k) (mrIdx_ne_badge _) v
  obtain ⟨V2, J2⟩ := J.regWrJ hr hkr (Endp.mrIdx k) v hX
  refine ⟨V2, ?_⟩
  have e : Notif.updK (jMrSt σ0 rcv.bv x0 pb ms) rcv.bv (.tcb (Notif.setReg (Endp.withRegs x0
      (Endp.mrRegs x0.tcbArch.tcbContext.userRegs ms)) (Endp.mrIdx k) v.bv)) =
      jMrSt σ0 rcv.bv x0 pb (ms ++ [v.bv]) := by
    cases pb with
    | none => exact Endp.mrStateN_snoc_lt _ _ _ _ _ k hk (by omega)
    | some p => exact Endp.mrState_snoc_lt _ _ _ _ _ _ k hk (by omega)
  rw [← e]; exact J2

set_option maxHeartbeats 8000000 in
/-- **A buffer word of the message written at `J`** (word `i1 = |ms| + 1`
of the receive buffer, `4 ≤ |ms| < 120`). -/
theorem MrV.buf {ms : List Fl4Spec.Word} {p : Fl4Spec.ObjRef}
    (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 (some p) s ms)
    (hr : rcv ∈ Z.T) (hq : Endp.ipcBufOf true x0 = some p) {rw : U64} (hmr : Endp.BufMap Z.B rw p)
    (hrw : rw.bv = p) (i1 : U64) (hi1 : i1.val = ms.length + 1) (h4 : 4 ≤ ms.length) (h120 : ms.length < 120)
    (v : U64) :
    MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 (some p) (L.wr s (Endp.fl4BufA rw i1) v) (ms ++ [v.bv]) := by
  obtain ⟨V, J⟩ := h
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hrT : Z.th rcv = some .tcb := (hJ.tcb rcv).2 (J.zH.1 rcv hr)
  obtain ⟨hOK, -, hBP⟩ := J.xferH
  have hwB := hmr i1 (by omega)
  have hk := jMrSt_rcv σ0 rcv.bv x0 (some p) ms
  obtain ⟨hAp, hObj⟩ := J.bufWord hOK hrT hk (q := p) hq i1.val (by omega) (b := Endp.fl4BufA rw i1)
    (by rw [fl4BufA_bv, hrw])
  have J2 := J.userWrJ hBP hwB hAp hObj v
  refine ⟨V, ?_⟩
  show VmEptState (L := L) arI VX XX XL AR _ H Cs Ac Lst D _ a (Endp.mrState σ0 rcv.bv x0 p (ms ++ [v.bv]))
  rw [← Endp.mrState_snoc_ge _ _ _ _ _ _ h4 h120, ← hi1]
  exact J2

set_option maxHeartbeats 8000000 in
/-- **FL4's `set_mr` of the next message word at `J`**, into a receive
buffer or without one. -/
theorem setMrV
    (hr : rcv ∈ Z.T) (hq : ∀ p, pb = some p → Endp.ipcBufOf true x0 = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s ms)
    (i : U64) (hi : i.val = ms.length) (hi' : i.val < 120) (v : U64) :
    msg.set_mr st s rcv rw i v ⦃ r => r.1.val = jMrRet pb (i.val + 1) ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb r.2 (ms ++ [v.bv]) ⦄ := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  unfold msg.set_mr
  by_cases h4 : i < msg.N_MSG_REGISTERS
  · have hi4 : i.val < 4 := by have := (P1.gt_iff_val).1 h4; omega
    simp only [h4, ↓reduceIte]
    refine WP.spec_bind (Endp.msg_register_spec i hi4) ?_
    rintro r rfl
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s rcv _ v) ?_
    rintro s1 rfl
    unfold lift
    apply ok_bind_spec
    simp only [WP.spec_ok]
    refine ⟨?_, h.reg hr i.val hi hi4 v⟩
    have e : (core.num.U64.wrapping_add i 1#u64).val = i.val + 1 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    rw [e]; cases pb <;> simp only [jMrRet] <;> omega
  · have hi4 : 4 ≤ i.val := by
      have : ¬ i.val < 4 := fun h' => h4 ((P1.gt_iff_val).2 (by rw [hN]; exact h')); omega
    rw [if_neg h4]
    cases pb with
    | none =>
      have hb' : rw = 0#u64 := hb
      subst hb'
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨by rw [hN]; simp only [jMrRet]; omega, h.appendN (by omega) _⟩
    | some p =>
      obtain ⟨hrw0, hmr, hrw⟩ := hb
      have hb1 : (rw != 0#u64) = true := by simp [hrw0]
      simp only [hb1, ↓reduceIte]
      unfold lift
      apply ok_bind_spec
      refine WP.spec_bind (Endp.msg.buf_set.spec s rw _ v) ?_
      rintro s1 rfl
      apply ok_bind_spec
      simp only [WP.spec_ok]
      have hiv : (core.num.U64.wrapping_add i 1#u64).val = ms.length + 1 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      refine ⟨by rw [hiv]; simp only [jMrRet]; omega,
        h.buf hr (hq p rfl) hmr hrw _ hiv (by omega) (by omega) v⟩

set_option maxHeartbeats 8000000 in
/-- **`set_mrs_lookup_failure` at `J`**: the lookup-failure words, appended. -/
theorem setMrsLfV
    (hr : rcv ∈ Z.T) (hq : ∀ p, pb = some p → Endp.ipcBufOf true x0 = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {ms : List Fl4Spec.Word} (h : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s ms)
    (off : U64) (hoff : off.val = ms.length) (hlen : ms.length + 4 ≤ 120) (lfv : error.LookupFault) :
    faults.set_mrs_lookup_failure st s rcv rw lfv off ⦃ r =>
      r.1.val = jMrRet pb (ms.length + (Endp.fl4LfMsg lfv).length) ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb r.2 (ms ++ ((Endp.fl4LfMsg lfv).map UScalar.bv : List Fl4Spec.Word)) ⦄ := by
  have hset := fun {s' : S} {ms' : List Fl4Spec.Word}
      (h' : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s' ms') => setMrV hr hq hb h'
  unfold faults.set_mrs_lookup_failure error.LookupFault.type_code
  cases lfv with
  | InvalidRoot =>
    dsimp only
    apply ok_bind_spec
    refine WP.spec_bind (hset h off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    show (ok (i1, s1)) ⦃ _ ⦄
    simp only [WP.spec_ok]
    refine ⟨by simp only at h1; rw [h1, hoff]; rfl, ?_⟩
    simpa [Endp.fl4LfMsg, fl4_abi.consts.lookup.InvalidRoot] using h2
  | MissingCapability bl =>
    dsimp only
    apply ok_bind_spec
    refine WP.spec_bind (hset h off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    unfold lift
    apply ok_bind_spec
    refine WP.spec_mono (hset h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    refine ⟨by simp only at g1 ⊢; rw [g1, Endp.wadd_val off 1 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [Endp.fl4LfMsg, fl4_abi.consts.lookup.MissingCapability] using g2
  | DepthMismatch bf bl =>
    dsimp only
    apply ok_bind_spec
    refine WP.spec_bind (hset h off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    unfold lift
    apply ok_bind_spec
    refine WP.spec_bind (hset h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    apply ok_bind_spec
    refine WP.spec_mono (hset g2 (core.num.U64.wrapping_add off 2#u64)
      (by rw [Endp.wadd_val off 2 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 2 (by omega) _ rfl]; omega) bf) ?_
    rintro ⟨i3, s3⟩ ⟨k1, k2⟩
    refine ⟨by simp only at k1 ⊢; rw [k1, Endp.wadd_val off 2 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [Endp.fl4LfMsg, fl4_abi.consts.lookup.DepthMismatch] using k2
  | GuardMismatch g bl gs =>
    dsimp only
    apply ok_bind_spec
    refine WP.spec_bind (hset h off hoff (by omega) _) ?_
    rintro ⟨i1, s1⟩ ⟨h1, h2⟩
    unfold lift
    apply ok_bind_spec
    refine WP.spec_bind (hset h2 (core.num.U64.wrapping_add off 1#u64)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 1 (by omega) _ rfl]; omega) bl) ?_
    rintro ⟨i2, s2⟩ ⟨g1, g2⟩
    apply ok_bind_spec
    refine WP.spec_bind (hset g2 (core.num.U64.wrapping_add off 2#u64)
      (by rw [Endp.wadd_val off 2 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 2 (by omega) _ rfl]; omega) g) ?_
    rintro ⟨i3, s3⟩ ⟨k1, k2⟩
    apply ok_bind_spec
    refine WP.spec_mono (hset k2 (core.num.U64.wrapping_add off 3#u64)
      (by rw [Endp.wadd_val off 3 (by omega) _ rfl]; simp; omega)
      (by rw [Endp.wadd_val off 3 (by omega) _ rfl]; omega) gs) ?_
    rintro ⟨i4, s4⟩ ⟨l1, l2⟩
    refine ⟨by simp only at l1 ⊢; rw [l1, Endp.wadd_val off 3 (by omega) _ rfl, hoff]; rfl, ?_⟩
    simpa [Endp.fl4LfMsg, fl4_abi.consts.lookup.GuardMismatch] using l2

set_option maxHeartbeats 8000000 in
/-- **`copy_mrs_fault`'s first loop at `J`**: message registers
`0 .. min |rl| 4`. -/
theorem copyMrsFaultV_loop0 {s0 : S} (hr : rcv ∈ Z.T) {snd : U64} (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv)
    {xs : Fl4Spec.Tcb} (hks : σ0.kheap snd.bv = some (.tcb xs))
    (h0 : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s0 [])
    {sl : Slice U64} {rl : List Fl4Spec.Register} (hsl : sl.val = rl.map regIdx) (hn : rl.length ≤ 120) :
    faults.copy_mrs_fault_loop0 st s0 snd rcv sl 0#usize ⦃ r => r.2.val = min rl.length 4 ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb r.1
        ((rl.take r.2.val).map xs.tcbArch.tcbContext.userRegs) ⦄ := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have hlen := Endp.slice_len_val hsl
  unfold faults.copy_mrs_fault_loop0
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun x => x.2.val ≤ min rl.length 4 ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb x.1 ((rl.take x.2.val).map xs.tcbArch.tcbContext.userRegs))
  · rintro ⟨s', i⟩ ⟨hi4, hI⟩
    unfold faults.copy_mrs_fault_loop0.body
    simp only at hi4 hI ⊢
    by_cases h1 : i < Slice.len sl
    · have hin : i.val < rl.length := by have := Endp.us_lt_iff.1 h1; omega
      simp only [h1, ↓reduceIte]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = i.val := by rw [hi2]; exact Endp.cast_us i (by omega)
      by_cases h2 : i2 < msg.N_MSG_REGISTERS
      · have hi : i.val < 4 := by have := (P1.gt_iff_val).1 h2; omega
        simp only [h2, ↓reduceIte]
        step as ⟨r, hr'⟩
        refine WP.spec_bind (Endp.obj.Tcb.reg.spec s' snd r) ?_
        rintro v rfl
        step as ⟨i4, hi4'⟩
        have hi4v : i4.val = i.val := by rw [hi4']; exact Endp.cast_us i (by omega)
        refine WP.spec_bind (Endp.msg_register_spec i4 (by omega)) ?_
        rintro r5 rfl
        refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s' rcv _ _) ?_
        rintro s1 rfl
        have hlen' : ((rl.take i.val).map xs.tcbArch.tcbContext.userRegs).length = i.val := by simp; omega
        have hI1 := hI.reg hr i4.val (by omega) (by omega) (L.mem s' (regA snd r))
        step as ⟨i6, hi6⟩
        have hi6v : i6.val = i.val + 1 := by simpa using hi6
        have hvb : (L.mem s' (regA snd r)).bv = xs.tcbArch.tcbContext.userRegs rl[i.val] := by
          rw [hr', Endp.getElem_regs hsl]; exact hI.sndReg hs hne hks _
        refine ⟨by omega, ?_, by omega⟩
        rw [hi6v, Endp.take_succ_map _ rl i.val hin, ← hvb]
        exact hI1
      · simp only [h2, ↓reduceIte, WP.spec_ok]
        have hi : i.val = 4 := by
          have h2' : ¬ i.val < 4 := fun h => h2 ((P1.gt_iff_val).2 (by rw [hN]; omega))
          omega
        exact ⟨by omega, hI⟩
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have : ¬ i.val < rl.length := fun h => h1 (Endp.us_lt_iff.2 (by omega))
      exact ⟨by omega, hI⟩
  · exact ⟨by simp, by simpa using h0⟩

set_option maxHeartbeats 8000000 in
/-- **`copy_mrs_fault`'s second loop at `J`**: message words `4 .. |rl|`,
in the receive buffer. -/
theorem copyMrsFaultV_loop1
    (hr : rcv ∈ Z.T) {snd : U64} (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv)
    {xs : Fl4Spec.Tcb} (hks : σ0.kheap snd.bv = some (.tcb xs)) {p : Fl4Spec.ObjRef}
    (hq : Endp.ipcBufOf true x0 = some p) {rw : U64} (hmr : Endp.BufMap Z.B rw p) (hrw : rw.bv = p)
    {sl : Slice U64} {rl : List Fl4Spec.Register} (hsl : sl.val = rl.map regIdx) (hn : rl.length ≤ 120)
    (s1 : S) (i0 : Usize) (hi0 : i0.val = min rl.length 4)
    (hI : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 (some p) s1
      ((rl.take i0.val).map xs.tcbArch.tcbContext.userRegs)) :
    faults.copy_mrs_fault_loop1 st s1 snd sl rw i0 ⦃ s2 =>
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 (some p) s2 (rl.map xs.tcbArch.tcbContext.userRegs) ⦄ := by
  have hlen := Endp.slice_len_val hsl
  unfold faults.copy_mrs_fault_loop1
  apply loop.spec_decr_nat (measure := fun x => rl.length - x.2.val)
    (inv := fun x => min rl.length 4 ≤ x.2.val ∧ x.2.val ≤ rl.length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 (some p) x.1
        ((rl.take x.2.val).map xs.tcbArch.tcbContext.userRegs))
  · rintro ⟨s', i⟩ ⟨h4, hle, hI'⟩
    unfold faults.copy_mrs_fault_loop1.body
    simp only at h4 hle hI' ⊢
    by_cases h1 : i < Slice.len sl
    · have hi : i.val < rl.length := by have := Endp.us_lt_iff.1 h1; omega
      simp only [h1, ↓reduceIte]
      step as ⟨r, hr'⟩
      refine WP.spec_bind (Endp.obj.Tcb.reg.spec s' snd r) ?_
      rintro v rfl
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = i.val + 1 := by
        have h3v : i3.val = i.val := by rw [hi3]; exact Endp.cast_us i (by omega)
        rw [hi4]; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, h3v]; omega
      have hlen' : ((rl.take i.val).map xs.tcbArch.tcbContext.userRegs).length = i.val := by simp; omega
      refine WP.spec_bind (Endp.msg.buf_set.spec s' rw i4 _) ?_
      rintro s3 rfl
      have hI3 := hI'.buf hr hq hmr hrw i4 (by omega) (by omega) (by omega) (L.mem s' (regA snd r))
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = i.val + 1 := by simpa using hi5
      have hvb : (L.mem s' (regA snd r)).bv = xs.tcbArch.tcbContext.userRegs rl[i.val] := by
        rw [hr', Endp.getElem_regs hsl]; exact hI'.sndReg hs hne hks _
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hi5v, Endp.take_succ_map _ rl i.val hi, ← hvb]
      exact hI3
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have hi : i.val = rl.length := by
        have : ¬ i.val < rl.length := fun h => h1 (Endp.us_lt_iff.2 (by omega))
        omega
      rw [hi, List.take_of_length_le (le_refl _)] at hI'
      exact hI'
  · simp only [hi0]
    exact ⟨le_refl _, by omega, hi0 ▸ hI⟩

set_option maxHeartbeats 8000000 in
/-- **`copy_mrs_fault` at `J`** of the sender's registers `rl`: the words
`0 .. |rl|` (into a buffer), or the first four (without one). -/
theorem copyMrsFaultV
    (hr : rcv ∈ Z.T) {snd : U64} (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv)
    {xs : Fl4Spec.Tcb} (hks : σ0.kheap snd.bv = some (.tcb xs))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true x0 = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    (h0 : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s [])
    {sl : Slice U64} {rl : List Fl4Spec.Register} (hsl : sl.val = rl.map regIdx) (hn : rl.length ≤ 120) :
    faults.copy_mrs_fault st s snd rcv sl rw ⦃ s2 =>
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ0 rcv x0 pb s2 (rl.map xs.tcbArch.tcbContext.userRegs) ⦄ := by
  unfold faults.copy_mrs_fault
  refine WP.spec_bind (copyMrsFaultV_loop0 hr hs hne hks h0 hsl hn) ?_
  rintro ⟨s1, i⟩ ⟨hi, hI⟩
  simp only at hi hI
  cases pb with
  | none =>
    have hb' : rw = 0#u64 := hb
    subst hb'
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    show (ok s1) ⦃ _ ⦄
    simp only [WP.spec_ok]
    by_cases hn4 : rl.length ≤ 4
    · rw [hi, Nat.min_eq_left hn4, List.take_of_length_le (le_refl _)] at hI; exact hI
    · rw [hi, Nat.min_eq_right (by omega)] at hI
      have e : rl.map xs.tcbArch.tcbContext.userRegs = (rl.take 4).map xs.tcbArch.tcbContext.userRegs ++
          (rl.drop 4).map xs.tcbArch.tcbContext.userRegs := by
        rw [← List.map_append, List.take_append_drop]
      rw [e]
      exact hI.appendN (by simp; omega) _
  | some p =>
    obtain ⟨hrw0, hmr, hrw⟩ := hb
    have hb1 : (rw != 0#u64) = true := by simp [hrw0]
    simp only [hb1, ↓reduceIte]
    exact copyMrsFaultV_loop1 hr hs hne hks (hq p rfl) hmr hrw hsl hn s1 i hi hI

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of a cap fault at `J`**. -/
theorem setMrsFaultCapV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {c : Fl4Spec.ObjRef} {rp : Bool} {lf : Fl4Spec.LookupFailure} (hf : xs.tcbFault = some (.capFault c rp lf)) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r =>
      r.1.val = jMrRet pb (Endp.capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf).length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb r.2
        (Endp.capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf) ⦄ := by
  have hfr := ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hw1, -⟩ := hfr
  have hset := fun {s' : S} {ms' : List Fl4Spec.Word}
      (h' : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb s' ms') => setMrV hr hq hb h'
  have hpc : (L.mem s (regA snd layout.reg.FAULT_IP)).bv = xs.tcbArch.tcbContext.userRegs .faultIP := by
    rw [fault_ip_idx]; exact J.regRead hs hks _
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, if_pos (by unfold fl4_abi.consts.fault.CapFault; rfl)]
  refine WP.spec_bind (hset (MrV.init (V := Z.vs) J hkr pb) 0#u64 rfl (by decide) _) ?_
  rintro ⟨_, s1⟩ ⟨-, hI1⟩
  refine WP.spec_bind (hset hI1 1#u64 rfl (by decide) _) ?_
  rintro ⟨_, s2⟩ ⟨-, hI2⟩
  refine WP.spec_bind (hset hI2 2#u64 rfl (by decide) _) ?_
  rintro ⟨_, s3⟩ ⟨-, hI3⟩
  have hf3 := hI3.sndFault hs hne hks
  unfold FaultRel at hf3
  rw [hf] at hf3
  refine WP.spec_bind (Pₘ := fun lfv =>
    ((Endp.fl4LfMsg lfv).map UScalar.bv : List Fl4Spec.Word) = Fl4Spec.msgFromLookupFailure lf) ?_ ?_
  · unfold faults.lookup_failure
    refine WP.spec_bind (Endp.obj.Tcb.lf_type.spec s3 snd) ?_; rintro _ rfl
    refine WP.spec_bind (Endp.obj.Tcb.lf_w0.spec s3 snd) ?_; rintro _ rfl
    refine WP.spec_bind (Endp.obj.Tcb.lf_w1.spec s3 snd) ?_; rintro _ rfl
    exact Endp.decode_rel hf3.2.2.2
  rintro lfv hlfv
  refine WP.spec_mono (setMrsLfV hr hq hb hI3 3#u64 rfl (by simp) lfv) ?_
  rintro ⟨n, s4⟩ ⟨hn, hI4⟩
  have hlist : [(L.mem s (regA snd layout.reg.FAULT_IP)).bv, (L.mem s (tFw0A snd)).bv, (L.mem s (tFw1A snd)).bv] ++
      ((Endp.fl4LfMsg lfv).map UScalar.bv : List Fl4Spec.Word) =
      Endp.capFaultMsg (xs.tcbArch.tcbContext.userRegs .faultIP) c rp lf := by
    rw [hlfv, hpc, hw0, hw1]
    unfold Endp.capFaultMsg
    cases rp <;> rfl
  rw [List.nil_append, List.singleton_append, List.cons_append, List.singleton_append] at hI4
  refine ⟨?_, ?_⟩
  · simp only at hn
    rw [hn, ← hlist]
    apply congrArg (jMrRet pb)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.nil_append] <;> omega
  · rw [← hlist]
    simpa using hI4

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of an unknown-syscall fault at `J`**. -/
theorem setMrsFaultUnknownV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {n : Fl4Spec.Word} (hf : xs.tcbFault = some (.unknownSyscallException n)) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r =>
      r.1.val = jMrRet pb (Endp.usMsg xs.tcbArch.tcbContext.userRegs n).length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb r.2 (Endp.usMsg xs.tcbArch.tcbContext.userRegs n) ⦄ := by
  have hfr := ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.CapFault; decide),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold fl4_abi.consts.fault.UnknownSyscall; rfl))]
  unfold lift
  apply ok_bind_spec
  refine WP.spec_bind (copyMrsFaultV hr hs hne hks hq hb (MrV.init (V := Z.vs) J hkr pb)
    Endp.syscall_slice_val (by decide)) ?_
  rintro s2 hI2
  refine WP.spec_mono (setMrV hr hq hb hI2 18#u64 (by simp [Endp.syscall_len]) (by decide)
    (L.mem s (tFw0A snd))) ?_
  rintro ⟨k, s3⟩ ⟨hk, hI3⟩
  rw [hw0] at hI3
  exact ⟨by rw [Endp.usMsg_length]; simpa using hk, hI3⟩

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of a user exception at `J`**. -/
theorem setMrsFaultUserV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {e c : Fl4Spec.Word} (hf : xs.tcbFault = some (.userException e c)) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r =>
      r.1.val = jMrRet pb (Endp.ueMsg xs.tcbArch.tcbContext.userRegs e c).length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb r.2 (Endp.ueMsg xs.tcbArch.tcbContext.userRegs e c) ⦄ := by
  have hfr := ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hw1⟩ := hfr
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.CapFault; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold fl4_abi.consts.fault.UserException; rfl))]
  unfold lift
  apply ok_bind_spec
  refine WP.spec_bind (copyMrsFaultV hr hs hne hks hq hb (MrV.init (V := Z.vs) J hkr pb)
    Endp.exc_slice_val (by decide)) ?_
  rintro s2 hI2
  refine WP.spec_bind (setMrV hr hq hb hI2 3#u64 (by simp [Fl4Spec.exceptionMessage]) (by decide)
    (L.mem s (tFw0A snd))) ?_
  rintro ⟨k3, s3⟩ ⟨-, hI3⟩
  refine WP.spec_mono (setMrV hr hq hb hI3 4#u64 (by simp [Fl4Spec.exceptionMessage]) (by decide)
    (L.mem s (tFw1A snd))) ?_
  rintro ⟨k4, s4⟩ ⟨hk4, hI4⟩
  rw [hw0, hw1, List.append_assoc] at hI4
  exact ⟨by rw [Endp.ueMsg_length]; simpa using hk4, hI4⟩

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of a timeout fault of a sender without an SC at
`J`**. -/
theorem setMrsFaultTmoV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {b : Fl4Spec.Word} (hf : xs.tcbFault = some (.timeout b)) (hsc0 : L.mem s (P1.scA snd) = 0#u64) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r =>
      r.1.val = jMrRet pb [b].length ∧ MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb r.2 [b] ⦄ := by
  have hfr := ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.CapFault; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UserException; decide),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold fl4_abi.consts.fault.Timeout; rfl))]
  refine WP.spec_bind (Fl4Proofs.P1.obj.Tcb.sc.spec s snd) ?_
  rintro i rfl
  unfold obj.Sc.is_null
  apply ok_bind_spec
  simp only [hsc0, decide_true, ↓reduceIte]
  refine WP.spec_mono (setMrV hr hq hb (MrV.init (V := Z.vs) J hkr pb) 0#u64 rfl (by decide)
    (L.mem s (tFw0A snd))) ?_
  rintro ⟨k, s1⟩ ⟨hk, hI⟩
  rw [hw0, List.nil_append] at hI
  exact ⟨by simpa using hk, hI⟩

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of a VM fault at `J`**. -/
theorem setMrsFaultVmV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {va : Fl4Spec.VSpaceRef} {d : List Fl4Spec.Word} (hf : xs.tcbFault = some (.archFault (.vmFault va d))) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r =>
      r.1.val = jMrRet pb (Endp.vmMsg (xs.tcbArch.tcbContext.userRegs .faultIP) va d).length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb r.2 (Endp.vmMsg (xs.tcbArch.tcbContext.userRegs .faultIP) va d) ⦄ := by
  have hfr := ((J.xtop.irelK J.ks J.buf).1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0, hd⟩ := hfr
  have hset := fun {s' : S} {ms' : List Fl4Spec.Word}
      (h' : MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr pb s' ms') => setMrV hr hq hb h'
  have hpc : (L.mem s (regA snd layout.reg.FAULT_IP)).bv = xs.tcbArch.tcbContext.userRegs .faultIP := by
    rw [fault_ip_idx]; exact J.regRead hs hks _
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.CapFault; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UserException; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.Timeout; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.DebugException; decide),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold fl4_abi.consts.fault.VMFault; rfl))]
  refine WP.spec_bind (hset (MrV.init (V := Z.vs) J hkr pb) 0#u64 rfl (by decide) _) ?_
  rintro ⟨_, s1⟩ ⟨-, hI1⟩
  refine WP.spec_bind (hset hI1 1#u64 rfl (by decide) _) ?_
  rintro ⟨_, s2⟩ ⟨-, hI2⟩
  refine WP.spec_bind (hset hI2 2#u64 rfl (by decide) _) ?_
  rintro ⟨_, s3⟩ ⟨-, hI3⟩
  refine WP.spec_mono (hset hI3 3#u64 rfl (by decide) _) ?_
  rintro ⟨k, s4⟩ ⟨hk, hI4⟩
  have hl : [(L.mem s (regA snd layout.reg.FAULT_IP)).bv] ++ [(L.mem s (tFw0A snd)).bv] ++
      [(L.mem s (tFw2A snd)).bv] ++ [(L.mem s (tFw1A snd)).bv] =
      Endp.vmMsg (xs.tcbArch.tcbContext.userRegs .faultIP) va d := by
    rw [hpc, hw0, hd]; rfl
  rw [List.nil_append, hl] at hI4
  exact ⟨by rw [← hl]; simpa using hk, hI4⟩

set_option maxHeartbeats 16000000 in
/-- **`set_mrs_fault` of a timeout fault of a sender with an SC at `J`**:
`update_consumed` (`VmEptState.updConsumedJ`, with `update_consumed_irel` for the
word written and the time returned), then the badge and the consumed time.
[P] `hAT`, `hmax`, `htu` (as ScJointConsumed). -/
theorem setMrsFaultTmoScV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr))
    (hq : ∀ p, pb = some p → Endp.ipcBufOf true xr = some p) {rw : U64} (hb : JBufR Z.B rw pb)
    {b : Fl4Spec.Word} (hf : xs.tcbFault = some (.timeout b)) {sc : U64} (hsc : L.mem s (P1.scA snd) = sc)
    (hsc0 : sc ≠ 0#u64) (hscC : sc ∈ Z.C) {y : Fl4Spec.SchedContext} {n : Nat}
    (hky : σ.kheap sc.bv = some (.schedContext y n)) :
    faults.set_mrs_fault st arI s a snd rcv rw ⦃ r => r.1.val = jMrRet pb [b, Sched.consumedUs y.scConsumed].length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a (Ipc.tmoSt σ sc y n) rcv xr pb r.2 [b, Sched.consumedUs y.scConsumed] ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hfr := (hI.1.toE.at_tcb hs hks).faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  obtain ⟨hty, hw0⟩ := hfr
  have hrsc : rcv.bv ≠ sc.bv := fun e => by rw [e, hky] at hkr; cases hkr
  have hkr1 : (Ipc.tmoSt σ sc y n).kheap rcv.bv = some (.tcb xr) := by
    simp [Sched.updSc, Notif.updK, hrsc, hkr]
  unfold faults.set_mrs_fault
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w0.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w1.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.fault_w2.spec s snd) ?_; rintro _ rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s snd _) ?_; rintro _ rfl
  rw [hty, ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.CapFault; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UnknownSyscall; decide),
    ite_eq_right_of_eq_false _ _ (by unfold fl4_abi.consts.fault.UserException; decide),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold fl4_abi.consts.fault.Timeout; rfl))]
  refine WP.spec_bind (Fl4Proofs.P1.obj.Tcb.sc.spec s snd) ?_
  rintro i rfl
  unfold obj.Sc.is_null
  apply ok_bind_spec
  simp only [hsc, hsc0, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (WP.spec_and (J.updConsumedJ hAT hmax htu hscC hs)
    (Ipc.update_consumed_irel (ar := arI) J.ip s a σ hI hscC hky hmax htu)) ?_
  rintro ⟨cv, s1⟩ ⟨⟨σ1, c1, he1, V1, J1⟩, -, hcv, he2, -⟩
  simp only at he1 J1 hcv he2
  have eσ : σ1 = Ipc.tmoSt σ sc y n := by
    have e := (Prod.mk.inj (he1.symm.trans he2)).1
    exact congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 e)
  subst eσ
  have hM0 := MrV.init (L := L) (arI := arI) (AR := AR) (Z := Z) (V := V1) J1 hkr1 pb
  refine WP.spec_bind (setMrV hr hq hb hM0 0#u64 rfl (by decide) (L.mem s (tFw0A snd))) ?_
  rintro ⟨k, s2⟩ ⟨hk, hM1⟩
  simp only at hk hM1
  have hk1 : k.val = 1 := by rw [hk]; cases pb <;> rfl
  refine WP.spec_mono (setMrV hr hq hb hM1 k (by rw [hk1]; rfl) (by omega) cv) ?_
  rintro ⟨k2, s3⟩ ⟨hk2, hM2⟩
  simp only at hk2 hM2 ⊢
  rw [hw0, hcv, List.nil_append, List.singleton_append] at hM2
  exact ⟨by rw [hk2, hk1]; rfl, hM2⟩

set_option maxHeartbeats 16000000 in
/-- **`do_fault_transfer` at `J`**, given that `set_mrs_fault` writes the
spec's fault message `ms` (from the state `σm` after `make_fault_msg`). -/
theorem doFaultXferV {snd : U64} (hr : rcv ∈ Z.T) (hs : snd ∈ Z.T)
    (hne : snd.bv ≠ rcv.bv) {xs xr : Fl4Spec.Tcb} (hks : σ.kheap snd.bv = some (.tcb xs)) {f : Fl4Spec.Fault}
    (hf : xs.tcbFault = some f) {σm : Fl4Spec.State Unit} (hksm : σm.kheap snd.bv = some (.tcb xs))
    (hkrm : σm.kheap rcv.bv = some (.tcb xr))
    (hu : ∀ p, pb = some p → ∀ k, k < 128 → Fl4Spec.inUserFrame (Endp.bufAddr p k) σm)
    {label : Fl4Spec.Data} {ms : List Fl4Spec.Word}
    (hmsg : Fl4Spec.makeFaultMsg (Z := Unit) f snd.bv σ = ({((label, ms), σm)}, False)) (hlen : ms.length < 120)
    {lab : U64} (hlab0 : ∀ m : U64 → U64, FaultRel m snd xs.tcbFault → m (tFaultA snd) = lab)
    (hlab : lab.bv &&& Fl4Spec.mask Fl4Spec.msgLabelBits = label)
    {rw : U64} (hb : JBufR Z.B rw pb) (badge : U64)
    (hset : faults.set_mrs_fault st arI s a snd rcv rw ⦃ r => r.1.val = jMrRet pb ms.length ∧
      MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σm rcv xr pb r.2 ms ⦄) :
    ipc.do_fault_transfer st arI s a badge snd rcv rw ⦃ s' => ∃ σ',
      Fl4Spec.doFaultTransfer (Z := Unit) badge.bv snd.bv rcv.bv pb σ = ({((), σ')}, False) ∧
      (∀ q, q ≠ rcv.bv → σ'.kheap q = σm.kheap q) ∧
      (∃ x', σ'.kheap rcv.bv = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }) ∧
      ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D s' a σ' ⦄ := by
  unfold ipc.do_fault_transfer
  refine WP.spec_bind hset ?_
  rintro ⟨sent, s1⟩ ⟨hn, hI1⟩
  simp only at hn hI1
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s1 snd) ?_
  rintro ft rfl
  rw [hlab0 _ (hI1.sndFault hs hne hksm)]
  unfold msginfo.MessageInfo.new
  apply ok_bind_spec
  have hsent : sent.val < 128 := by rw [hn]; cases pb <;> simp only [jMrRet] <;> omega
  refine WP.spec_bind (Endp.set_msg_info_spec (L := L) s1 rcv lab sent hsent) ?_
  rintro s2 ⟨v, rfl, hv⟩
  refine WP.spec_mono (Endp.obj.Tcb.set_reg.spec _ rcv _ badge) ?_
  rintro s3 rfl
  obtain ⟨V1, J1⟩ := hI1
  have hEP := J1.xtop.fin.1.2.ep
  have hk1 := jMrSt_rcv σm rcv.bv xr pb ms
  set x1 := Endp.withRegs xr (Endp.mrRegs xr.tcbArch.tcbContext.userRegs ms) with hx1
  have hX2 := reg_wr_irel J1.ip (J1.xtop.irelK J1.ks J1.buf) hr hk1 Fl4Spec.msg_info_register (by decide) v
  obtain ⟨V2, J2⟩ := J1.regWrJ hr hk1 Fl4Spec.msg_info_register v hX2
  rw [regIdx_msgInfo] at J2
  have hk2 : (Notif.updK (jMrSt σm rcv.bv xr pb ms) rcv.bv
      (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))).kheap rcv.bv =
      some (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv)) := by simp [Notif.updK]
  have hX3 := badge_wr_irel J2.ip (J2.xtop.irelK J2.ks J2.buf) hr hk2 badge
  rw [badgeRegA_eq_regA] at hX3
  obtain ⟨V3, J3⟩ := J2.regWrJ hr hk2 Fl4Spec.badge_register badge hX3
  rw [regIdx_badge] at J3
  have hal : ∀ p, pb = some p → ∀ q ∈ Endp.mrPairs ms, (Endp.bufAddr p q.1).toNat % 8 = 0 ∧
      Fl4Spec.inUserFrame (Endp.bufAddr p q.1) σm := by
    intro p hp q hq
    have := (List.of_mem_zip hq).1
    simp at this
    rw [hp] at hb
    exact ⟨Endp.bufAddr_aligned hEP hb.2.1 _, hu p hp _ (by omega)⟩
  have hspec := doFaultTransfer_j hks hkrm hf hmsg pb hal badge.bv
  have hvx : v.bv = Fl4Spec.messageInfoToData ⟨Fl4Spec.natToLen (jLen pb ms.length), 0, 0, label⟩ := by
    rw [hv, hlab, Endp.bv_ofNat_val sent (hn.trans (jMrRet_eq_jLen pb hlen))]; rfl
  have hfin : Notif.updK (Notif.updK (jMrSt σm rcv.bv xr pb ms) rcv.bv
      (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))) rcv.bv
      (.tcb (Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register v.bv) Fl4Spec.badge_register badge.bv)) =
      Notif.updK (jMrSt σm rcv.bv xr pb ms) rcv.bv (.tcb (Notif.setReg (Notif.setReg x1
        Fl4Spec.msg_info_register (Fl4Spec.messageInfoToData ⟨Fl4Spec.natToLen (jLen pb ms.length), 0, 0, label⟩))
        Fl4Spec.badge_register badge.bv)) := by
    rw [hvx]; simp only [Notif.updK, Function.update_idem]
  refine ⟨_, hspec, fun q hq => ?_, ⟨Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register
      (Fl4Spec.messageInfoToData ⟨Fl4Spec.natToLen (jLen pb ms.length), 0, 0, label⟩)) Fl4Spec.badge_register badge.bv,
    (by simp only [Notif.updK_kheap, Function.update_self]; try rfl), rfl⟩, V3, by rw [← hfin]; exact J3⟩
  simp only [Notif.updK_kheap, Function.update_of_ne hq]
  exact jMrSt_other _ _ _ _ _ hq

set_option maxHeartbeats 16000000 in
/-- **`do_ipc_transfer` of a faulted sender at `J`** (module docstring):
the receive buffer by `lookup_buf_full` (`BufWordRel`, `BufCover` [J]), the
fault branch, then `doFaultXferV` with the fault type's `set_mrs_fault`.
The spec's outcome changes only the receiver's TCB (in its user context) and,
for a timeout with an SC, that SC. [P] `hAT`, `hmax`, `htu` (only for a
timeout with an SC). -/
theorem VmEptState.xferFaultV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) 
    {snd : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) {f : Fl4Spec.Fault}
    (hf : xs.tcbFault = some f)
    (htmo : ∀ b sc, xs.tcbFault = some (.timeout b) → xs.tcbSchedContext = some sc →
      P0.ArchTotal arI ∧ Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (epo : Option Fl4Spec.ObjRef) (ep badge : U64) (grant : Bool) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv epo badge.bv grant rcv.bv σ = ({((), σ')}, False) ∧
      (∀ q, q ≠ rcv.bv → (∀ b sc, xs.tcbFault = some (.timeout b) → xs.tcbSchedContext = some sc → q ≠ sc) →
        σ'.kheap q = σ.kheap q) ∧
      (∃ x', σ'.kheap rcv.bv = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }) ∧
      ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D s' a σ' ⦄ := by
  have hne' : snd.bv ≠ rcv.bv := fun e => hne (P1.eq_of_bv e)
  have hI := J.xtop.irelK J.ks J.buf
  have hxs := hI.1.toE.at_tcb hs hks
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have thT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (hJ.tcb t).2 (J.zH.1 t ht)
  obtain ⟨hOK, hBC, -⟩ := J.xferH
  obtain ⟨xr', hkr', hwr⟩ := J.buf rcv hr
  rw [hkr] at hkr'; cases hkr'
  have hspec : Fl4Spec.doIpcTransfer (Z := Unit) snd.bv epo badge.bv grant rcv.bv σ =
      Fl4Spec.doFaultTransfer (Z := Unit) badge.bv snd.bv rcv.bv (Endp.ipcBufOf true xr) σ := by
    unfold Fl4Spec.doIpcTransfer
    rw [nd_bind_one (Endp.lookupIpcBuffer_eq hkr true), nd_bind_one (threadGet_eq _ hks), hf]
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT rcv hr) hkr hOK true) ?_
  rintro rw ⟨hrw0, hrwp⟩
  have hb : JBufR Z.B rw (Endp.ipcBufOf true xr) := by
    cases hrb : Endp.ipcBufOf true xr with
    | none => exact hrw0.2 hrb
    | some rp =>
      have hrwv : rw.bv = rp := hrwp hwr rp hrb
      exact ⟨(fun e => by have := hrw0.1 e; rw [hrb] at this; cases this), hBC rcv hr xr true rp hkr hrb rw hrwv, hrwv⟩
  have hq : ∀ p, Endp.ipcBufOf true xr = some p → Endp.ipcBufOf true xr = some p := fun _ h => h
  have hu : ∀ p, Endp.ipcBufOf true xr = some p → ∀ k, k < 128 → Fl4Spec.inUserFrame (Endp.bufAddr p k) σ :=
    fun p h k hk => buf_frame_of_ok hOK hkr h k hk
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
  rintro ft rfl
  have hft0 : ¬ L.mem s (tFaultA snd) = fl4_abi.consts.fault.NullFault := by
    intro h
    have : L.mem s (tFaultA snd) = 0#u64 := by rw [h]; unfold fl4_abi.consts.fault.NullFault; rfl
    rw [hxs.fault0.1 this] at hf; cases hf
  simp only [hft0, ↓reduceIte]
  rw [hspec]
  have hfr := hxs.faultR
  unfold FaultRel at hfr
  rw [hf] at hfr
  -- the faults whose message reads no SC
  have hgen : ∀ {label : Fl4Spec.Data} {ms : List Fl4Spec.Word},
      Fl4Spec.makeFaultMsg (Z := Unit) f snd.bv σ = ({((label, ms), σ)}, False) → ms.length < 120 →
      ∀ (lab : U64), (∀ m : U64 → U64, FaultRel m snd xs.tcbFault → m (tFaultA snd) = lab) →
      lab.bv &&& Fl4Spec.mask Fl4Spec.msgLabelBits = label →
      faults.set_mrs_fault st arI s a snd rcv rw ⦃ r => r.1.val = jMrRet (Endp.ipcBufOf true xr) ms.length ∧
        MrV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a σ rcv xr (Endp.ipcBufOf true xr) r.2 ms ⦄ →
      ipc.do_fault_transfer st arI s a badge snd rcv rw ⦃ s' => ∃ σ',
        Fl4Spec.doFaultTransfer (Z := Unit) badge.bv snd.bv rcv.bv (Endp.ipcBufOf true xr) σ = ({((), σ')}, False) ∧
        (∀ q, q ≠ rcv.bv → (∀ b sc, xs.tcbFault = some (.timeout b) → xs.tcbSchedContext = some sc → q ≠ sc) →
          σ'.kheap q = σ.kheap q) ∧
        (∃ x', σ'.kheap rcv.bv = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }) ∧
        ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D s' a σ' ⦄ :=
    fun hmsg hlen _ hlab0 hlab hset =>
      WP.spec_mono (doFaultXferV hr hs hne' hks hf hks hkr hu hmsg hlen hlab0 hlab hb badge hset)
        fun _ ⟨σ', h1, h2, h3, h4⟩ => ⟨σ', h1, fun q hq _ => h2 q hq, h3, h4⟩
  cases f with
  | capFault c rp lf =>
    exact hgen (Endp.makeFaultMsg_cap hks c rp lf)
      (by have := Endp.msgFromLookupFailure_len lf; simp [Endp.capFaultMsg]; omega)
      1#u64 (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
      (setMrsFaultCapV J hr hs hne' hks hkr hq hb hf)
  | unknownSyscallException n =>
    exact hgen (Endp.makeFaultMsg_unknown hks n) (by rw [Endp.usMsg_length]; omega)
      2#u64 (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
      (setMrsFaultUnknownV J hr hs hne' hks hkr hq hb hf)
  | userException e c =>
    exact hgen (Endp.makeFaultMsg_user hks e c) (by rw [Endp.ueMsg_length]; omega)
      3#u64 (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
      (setMrsFaultUserV J hr hs hne' hks hkr hq hb hf)
  | archFault af =>
    cases af with
    | vmFault va d =>
      have hd := hfr.2.2
      exact hgen (Endp.makeFaultMsg_vm hks va d) (by rw [hd]; simp [Endp.vmMsg])
        6#u64 (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
        (setMrsFaultVmV J hr hs hks hkr hq hb hf)
  | timeout bb =>
    obtain ⟨Q, R0, hc, hsp⟩ := J.xtop.fin.1.1.1.lists
    obtain ⟨x0, hk0, -, -, hscw, -⟩ := hsp.tcb snd hs
    rw [hks] at hk0; cases hk0
    by_cases hscb : xs.tcbSchedContext = none
    · have hsc0 : L.mem s (P1.scA snd) = 0#u64 := by
        by_contra h
        have e := hscw
        rw [Notif.optRef_ne h, hscb] at e
        cases e
      exact hgen (Endp.makeFaultMsg_timeout hks hscb bb) (by simp)
        5#u64 (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
        (setMrsFaultTmoV J hr hs hks hkr hq hb hf hsc0)
    · obtain ⟨scb, hscb⟩ := Option.ne_none_iff_exists'.1 hscb
      set sc := L.mem s (P1.scA snd) with hscdef
      obtain ⟨hsc0, hscbv⟩ := Notif.optRef_some (hscw.symm.trans hscb)
      have hscC := hsp.scMem snd hs hsc0
      obtain ⟨y, n, hky, -⟩ := hsp.scs sc hscC
      have hscx : xs.tcbSchedContext = some sc.bv := by rw [hscb, hscbv]
      obtain ⟨hAT, hmax, htu⟩ := htmo bb sc.bv hf hscx
      have hrsc : rcv.bv ≠ sc.bv := fun e => by rw [e, hky] at hkr; cases hkr
      have hssc : snd.bv ≠ sc.bv := fun e => by rw [e, hky] at hks; cases hks
      have hkm : ∀ q, q ≠ sc.bv → (Ipc.tmoSt σ sc y n).kheap q = σ.kheap q := fun q hq => by
        simp [Notif.updK, hq]
      have hksm : (Ipc.tmoSt σ sc y n).kheap snd.bv = some (.tcb xs) := by rw [hkm _ hssc]; exact hks
      have hkrm : (Ipc.tmoSt σ sc y n).kheap rcv.bv = some (.tcb xr) := by rw [hkm _ hrsc]; exact hkr
      have hu' : ∀ p, Endp.ipcBufOf true xr = some p → ∀ k, k < 128 →
          Fl4Spec.inUserFrame (Endp.bufAddr p k) (Ipc.tmoSt σ sc y n) := by
        intro p hp k hk
        obtain ⟨sz, hz⟩ := hu p hp k hk
        refine ⟨sz, ?_⟩
        have hne2 : Endp.bufAddr p k &&& ~~~(Fl4Spec.mask (Fl4Spec.pageBitsForSize sz)) ≠ sc.bv := by
          intro e'; rw [e', hky] at hz; cases hz
        simp [Sched.updSc, Notif.updK, hne2, hz]
      have hmsg := Ipc.makeFaultMsg_timeoutSC hks hscx (Ipc.schedContextUpdateConsumed_eq hky hmax) bb
      refine WP.spec_mono (doFaultXferV hr hs hne' hks hf hksm hkrm hu' hmsg (by simp)
        (lab := 5#u64) (fun m h => by unfold FaultRel at h; rw [hf] at h; exact h.1) (by rw [Endp.mask52]; decide)
        hb badge (setMrsFaultTmoScV J hAT hmax htu hr hs hks hkr hq hb hf rfl hsc0 hscC hky)) ?_
      rintro s' ⟨σ', h1, h2, h3, h4⟩
      refine ⟨σ', h1, fun q hq hqs => ?_, h3, h4⟩
      rw [h2 q hq, hkm q (hqs bb _ hf hscx)]

set_option maxHeartbeats 8000000 in
/-- **`copy_mrs`' second loop at `J`**: the sender's buffer words `5 .. n`
into the receiver's buffer, each by `VmEptState.userWrJ` (the word apart from `H`'s
objects and inside the receiver's frame, `VmEptState.bufWord`; `BufPlaced` [J]);
the sender's word read through the endpoint relation's buffer words. -/
theorem copyMrsV_loop1 {σ1 : Fl4Spec.State Unit}
    {rcv : U64} (hrT : Z.th rcv = some .tcb) {x1 : Fl4Spec.Tcb} (hk1 : σ1.kheap rcv.bv = some (.tcb x1))
    {rp sp : Fl4Spec.Word} (hq : Endp.ipcBufOf true x1 = some rp) {sw rw : U64} (hmr : Endp.BufMap Z.B rw rp)
    (hrw : rw.bv = rp) (hms : Endp.BufMap Z.B sw sp) (n i0 : U64) (hn : n.val ≤ 120)
    (hi0 : i0.val = min n.val 4) (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ1) :
    msg.copy_mrs_loop1 st s sw rw n i0 ⦃ r => r.1.val = n.val ∧
      ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D r.2 a
        (Endp.setUm σ1 (Endp.copyBufMem σ1.machineState.underlyingMemory sp rp (List.range' 5 (n.val - 4)))) ⦄ := by
  unfold msg.copy_mrs_loop1
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => i0.val ≤ x.2.val ∧ x.2.val ≤ n.val ∧ ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D x.1 a
      (Endp.setUm σ1 (Endp.copyBufMem σ1.machineState.underlyingMemory sp rp (List.range' 5 (x.2.val - 4)))))
  · rintro ⟨s', i⟩ ⟨h1, h2, V', J'⟩
    unfold msg.copy_mrs_loop1.body
    simp only at h1 h2 J' ⊢
    by_cases hc1 : i < n
    · have hlt : i.val < n.val := (P1.gt_iff_val).1 hc1
      have h4 : 4 ≤ i.val := by omega
      have hmax : msg.MSG_MAX_LENGTH.val = 120 := by unfold msg.MSG_MAX_LENGTH; rfl
      have hc2 : i < msg.MSG_MAX_LENGTH := (P1.gt_iff_val).2 (by rw [hmax]; omega)
      simp only [hc1, hc2, ↓reduceIte]
      obtain ⟨i1, h1e, h1v⟩ := spec_exists (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      rw [h1e, bind_ok]
      have hi1v : i1.val = i.val + 1 := by simpa using h1v
      refine WP.spec_bind (Endp.msg.buf_get.spec s' sw i1) ?_
      rintro v rfl
      refine WP.spec_bind (Endp.msg.buf_set.spec s' rw i1 _) ?_
      rintro s1 rfl
      rw [WP.spec_ok]
      set um' := Endp.copyBufMem σ1.machineState.underlyingMemory sp rp (List.range' 5 (i.val - 4)) with hum'
      have hwr := hmr i1 (by omega)
      have hws := hms i1 (by omega)
      obtain ⟨hOK', -, hBP'⟩ := J'.xferH
      have hvb : (L.mem s' (Endp.fl4BufA sw i1)).bv = Endp.loadWordAt um' (Endp.bufAddr sp i1.val) :=
        (J'.xtop.irelK J'.ks J'.buf).1.toE.buf _ hws
      obtain ⟨hAp, hObj⟩ := J'.bufWord hOK' hrT hk1 hq i1.val (by omega) (b := Endp.fl4BufA rw i1)
        (by rw [fl4BufA_bv, hrw])
      have J2 := J'.userWrJ hBP' hwr hAp hObj (L.mem s' (Endp.fl4BufA sw i1))
      have hlist : List.range' 5 (i1.val - 4) = List.range' 5 (i.val - 4) ++ [i1.val] := by
        rw [show i1.val - 4 = (i.val - 4) + 1 by omega, Endp.range'_snoc5]; congr 2; omega
      refine ⟨⟨show i0.val ≤ i1.val by omega, show i1.val ≤ n.val by omega, V', ?_⟩,
        by show n.val - i1.val < n.val - i.val; omega⟩
      dsimp only
      rw [hlist, Endp.copyBufMem_snoc, ← hum', ← hvb]
      exact J2
    · simp only [hc1, ↓reduceIte, WP.spec_ok]
      have : i.val = n.val := by have : ¬ i.val < n.val := fun h => hc1 ((P1.gt_iff_val).2 h); omega
      refine ⟨this, V', ?_⟩
      rw [← this]; exact J'
  · dsimp only
    refine ⟨le_refl _, by omega, Z.vs, ?_⟩
    rw [show i0.val - 4 = 0 by omega]
    have e : Endp.setUm σ1 (Endp.copyBufMem σ1.machineState.underlyingMemory sp rp (List.range' 5 0)) = σ1 := rfl
    rw [e]; simpa using J

/-- `VmEptState` at some MDB ghost and VSpace sets, the rest of `Z` and the other
indices fixed. -/
def JMV (arI : machine.Arch A) (VX XX : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (a : A) (s : S) (σ : Fl4Spec.State Unit) : Prop :=
  ∃ G V, VmEptState (L := L) arI VX XX XL AR (Z.mv G V) H Cs Ac Lst D s a σ

/-- **The transfer loop's invariant at `J`** (IpcGrant's `TInv` with `VmEptState`
for the composite relation, and the receiver's TCB kept). -/
def TInvV (arI : machine.Arch A) (VX XX : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (a : A)
    (caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (ep : U64) (rb : Fl4Spec.Word) (s0 : S) (σ0 : Fl4Spec.State Unit) (dest0 : U64)
    (slots0 : List Fl4Spec.CslotPtr) (mi0 : Fl4Spec.MessageInfo) (x : S × msginfo.MessageInfo × obj.Slot × U64) :
    Prop :=
  ∃ σ mi slots, x.2.2.2.val ≤ caps.length ∧ MiRel x.2.1 mi ∧ mi.miLength = mi0.miLength ∧
    mi.miLabel = mi0.miLabel ∧
    (∀ r σf, Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb x.2.2.2.val (caps.drop x.2.2.2.val) slots mi σ =
        ({(r, σf)}, False) →
      Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb 0 caps slots0 mi0 σ0 = ({(r, σf)}, False)) ∧
    JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a x.1 σ ∧
    (∀ k, k < 128 → Fl4Spec.inUserFrame (bufAddr rb k) σ) ∧
    (∀ j (hj : j < caps.length), x.2.2.2.val ≤ j →
      ∃ cv, capAt (L.mem x.1) (exAt extra j) = ok cv ∧ UwEq ep cv (caps[j]).1) ∧
    ((x.2.2.1 = 0#u64 ∧ slots = []) ∨
      (x.2.2.1 = dest0 ∧ slots = slots0 ∧ dest0 ≠ 0#u64 ∧ SlotsSame Z.th (L.mem s0) (L.mem x.1))) ∧
    KeepCV σ0 σ ∧ L.ksb x.1 = L.ksb s0 ∧ x.2.1.caps_unwrapped.val < 8

/-- The transfer loop's result at `J`. -/
def TPostV (arI : machine.Arch A) (VX XX : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
    (Lst : U64 → List U64) (D : Set U64) (a : A)
    (caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (ep : U64) (rb : Fl4Spec.Word)
    (s0 : S) (σ0 : Fl4Spec.State Unit) (slots0 : List Fl4Spec.CslotPtr) (mi0 : Fl4Spec.MessageInfo)
    (y : S × msginfo.MessageInfo × U64) : Prop :=
  ∃ σ' mf, Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb 0 caps slots0 mi0 σ0 = ({(mf, σ')}, False) ∧
    MiRel y.2.1 mf ∧ mf.miExtraCaps = BitVec.ofNat 64 y.2.2.val ∧
    y.2.1.caps_unwrapped.val < 8 ∧ y.2.2.val ≤ 3 ∧ mf.miLabel = mi0.miLabel ∧
    KeepCV σ0 σ' ∧ L.ksb y.1 = L.ksb s0 ∧ JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a y.1 σ'

theorem tpostV_of {caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)} {ep : U64} {rb : Fl4Spec.Word}
    {σ0 σ : Fl4Spec.State Unit} {slots0 slots : List Fl4Spec.CslotPtr} {mi0 mi : Fl4Spec.MessageInfo} {s s0 : S}
    {out : msginfo.MessageInfo} {i : U64}
    (hmi : MiRel out mi)
    (hch : ∀ r σf, Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb i.val (caps.drop i.val) slots mi σ =
        ({(r, σf)}, False) →
      Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb 0 caps slots0 mi0 σ0 = ({(r, σf)}, False))
    (hend : Fl4Spec.transferCapsLoop (Z := Unit) (some ep.bv) rb i.val (caps.drop i.val) slots mi σ =
      ({(miAt mi i.val, σ)}, False))
    (hcu : out.caps_unwrapped.val < 8) (hi3 : i.val ≤ 3) (hlb : mi.miLabel = mi0.miLabel)
    (hK : KeepCV σ0 σ) (hks : L.ksb s = L.ksb s0) (J : JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a s σ) :
    TPostV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps ep rb s0 σ0 slots0 mi0 (s, out, i) :=
  ⟨σ, miAt mi i.val, hch _ _ hend, hmi, rfl, hcu, hi3, hlb, hK, hks, J⟩

set_option maxHeartbeats 16000000 in
/-- **One step of the transfer loop at `J`** (IpcGrant's `tc_body`: a badge
into the receive buffer by `VmEptState.userWrJ`, an insert by `VmEptState.insDJV`). -/
theorem tc_bodyV {rcv : U64} (hrT : Z.th rcv = some .tcb) {x0 : Fl4Spec.Tcb}
    {caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rbw : U64} {rb : Fl4Spec.Word} {s0 : S}
    {σ0 : Fl4Spec.State Unit} (hk0 : σ0.kheap rcv.bv = some (.tcb x0)) (hq0 : Endp.ipcBufOf true x0 = some rb)
    (hrw : rbw.bv = rb) {dest0 : U64} {slots0 : List Fl4Spec.CslotPtr} {mi0 : Fl4Spec.MessageInfo}
    (hlen : caps.length ≤ 3)
    (hsrc : ∀ j (hj : j < caps.length), SrcOK Z.th (L.mem s0) (exAt extra j) caps[j])
    (hsrcL : ∀ j (hj : j < caps.length), ∃ ps, (caps[j]).2.1 = ps.bv ∧ DestCap Z.th (L.mem s0) ps)
    (hnull : ∀ j, caps.length ≤ j → j < 3 → exAt extra j = 0#u64)
    (hdest : dest0 ≠ 0#u64 → ∃ d, slots0 = [d] ∧ DestOK Z.th (L.mem s0) dest0 d ∧
      ∃ pd, d.1 = pd.bv ∧ DestCap Z.th (L.mem s0) pd)
    (hm : BufMap Z.B rbw rb) (x : S × msginfo.MessageInfo × obj.Slot × U64)
    (hx : TInvV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps extra ep rb s0 σ0 dest0 slots0 mi0 x) :
    ipc.transfer_caps_loop.body st extra ep rbw x.1 x.2.1 x.2.2.1 x.2.2.2 ⦃ r => match r with
      | .done y => TPostV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps ep rb s0 σ0 slots0 mi0 y
      | .cont x' => TInvV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps extra ep rb s0 σ0 dest0 slots0 mi0 x' ∧
          3 - x'.2.2.2.val < 3 - x.2.2.2.val ⦄ := by
  obtain ⟨s, out, dest, i⟩ := x
  obtain ⟨σ, mi, slots, hi, hmi, hml, hmlb, hch, ⟨G, V, J⟩, hu, hpend, hdst, hK0, hks0, hcu⟩ := hx
  dsimp only at hi hmi hch J hpend hdst hks0 ⊢
  have hP0 : IPlaced Z.N Z.T Z.E Z.R Z.B := J.ip
  have hB : RelTopB (L := L) Z.th G Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ := J.xtop.rel
  have hR : IpcRel Z.N Z.T Z.E Z.R Z.B (L.mem s) σ := J.xtop.ipc
  have hS : SRE st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ := ⟨J.xtop.fin.1.1.1, J.xtop.esa⟩
  have hPl : Placed Z.th := hB.1
  have hkr : σ.kheap rcv.bv = some (.tcb x0) := by
    rcases hK0.1 rcv.bv with e | ⟨r, cs, cs', h1, -⟩
    · rw [e, hk0]
    · rw [hk0] at h1; cases h1
  unfold ipc.transfer_caps_loop.body
  by_cases h3 : i < 3#u64
  · have hi3 : i.val < 3 := by scalar_tac
    rw [if_pos h3]
    simp only [lift, bind_ok]
    rw [index_exAt extra _ (by rw [cast_us_val i hi3]; exact hi3), cast_us_val i hi3]
    simp only [bind_ok, obj.Slot.is_null]
    by_cases hlt : i.val < caps.length
    · obtain ⟨ps, rs, idx, cv0, hps, hls, hsl, hxa, hcv0, habs0, hw0, he0, hcvv0⟩ := hsrc i.val hlt
      have hsI : IsSlot Z.th (exAt extra i.val) := by
        rw [hxa]; exact AbsSlot.isSlot (⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩ : AbsSlot Z.th (ps.bv, idx))
      have hne : exAt extra i.val ≠ 0#u64 := hsI.ne_zero hPl
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨cv, hcv, huw⟩ := hpend i.val hlt le_rfl
      rw [slot_cap_eq, hcv]
      simp only [bind_ok]
      rw [unwrap_eq]
      simp only [bind_ok]
      have hdrop : caps.drop i.val = caps[i.val] :: caps.drop (i.val + 1) := List.drop_eq_getElem_cons hlt
      by_cases hu' : UnwrapP ep (absCap cv)
      · rw [if_pos hu']
        simp only [buf_caps_eq, bind_ok]
        have hk : (core.num.U64.wrapping_add 122#u64 i).val = 122 + i.val := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
        refine WP.spec_bind (buf_set_top hP0 hB hR hS hm (k := core.num.U64.wrapping_add 122#u64 i)
          (by rw [hk]; omega) (epBadgeW cv) (hu _ (by rw [hk]; omega))) ?_
        rintro s2 ⟨rfl, hst, -, -, -⟩
        try simp only [lift, bind_ok]
        have hand : (i &&& 63#u64).val = i.val := by
          rw [UScalar.val_and]
          have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h | h | h <;> rw [h] <;> rfl
        obtain ⟨i6, h6e, h6v, h6⟩ := spec_exists (U64.ShiftLeft_spec 1#u64 (i &&& 63#u64) (by rw [hand]; omega))
        have hi6 : i6.val < 8 := by
          rw [h6v, hand]
          rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h <;> rw [h] <;>
            simp [U64.size, U64.numBits]
        rw [h6e]
        simp only [bind_ok]
        obtain ⟨i8, h8e, h8⟩ := spec_exists (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
        rw [h8e, bind_ok, WP.spec_ok]
        have hi8 : i8.val = i.val + 1 := by simpa using h8
        set σ1 := setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (core.num.U64.wrapping_add 122#u64 i).val)
          (epBadgeW cv).bv) with hσ1
        have hwp := hm _ (by rw [hk]; omega : (core.num.U64.wrapping_add 122#u64 i).val < 128)
        have hal := (hP0.e.balign _ hwp).1
        have hSS : SlotsSame Z.th (L.mem s) (L.mem (L.wr s (fl4BufA rbw (core.num.U64.wrapping_add 122#u64 i))
            (epBadgeW cv))) :=
          slotsSame_wr hPl s _ hal fun a ha h => hB.2.2.2.2.2.1.slot _
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hwp, le_refl _, by omega⟩)))) a ha h
        -- `VmEptState` after the badge word
        obtain ⟨hOK, -, hBP⟩ := J.xferH
        obtain ⟨hAp, hObj⟩ := J.bufWord hOK hrT hkr hq0 (core.num.U64.wrapping_add 122#u64 i).val
          (by rw [hk]; omega) (b := fl4BufA rbw (core.num.U64.wrapping_add 122#u64 i)) (by rw [fl4BufA_bv, hrw])
        have J2 := J.userWrJ hBP hwp hAp hObj (epBadgeW cv)
        have hks2 : L.ksb (L.wr s (fl4BufA rbw (core.num.U64.wrapping_add 122#u64 i)) (epBadgeW cv)) = L.ksb s :=
          (P1.writesIn_wr (L := L) (s := s) (v := epBadgeW cv) hal).1
        refine ⟨⟨σ1, miUnwrap mi i.val, slots, by rw [hi8]; omega, ⟨hmi.1, ?_, hmi.2.2⟩, hml, hmlb, ?_,
          ⟨G, V, J2⟩, fun k hk => (inUserFrame_setUm _ _ _).2 (hu k hk), fun j hj hij => ?_, ?_,
          ⟨fun p => hK0.1 p, hK0.2⟩, hks2.trans hks0,
          by show (out.caps_unwrapped ||| i6).val < 2 ^ 3; rw [UScalar.val_or]; exact Nat.or_lt_two_pow hcu hi6⟩,
          by rw [hi8]; omega⟩
        · show (out.caps_unwrapped ||| i6).bv = mi.miCapsUnwrapped ||| ((1 : Fl4Spec.Data) <<< i.val)
          rw [UScalar.bv_or, h6, hand]; exact congrArg₂ (· ||| ·) hmi.2.1 rfl
        · intro r σf hr
          refine hch r σf ?_
          rw [hdrop]
          refine tcl_badge (hc := huw.1.mp hu') ?_
            (by rw [hi8] at hr; exact hr)
          unfold Fl4Spec.setExtraBadge
          show Fl4Spec.storeWordOffs rb (Fl4Spec.bufferCptrIndex + i.val) (Fl4Spec.capEpBadge (caps[i.val]).1) σ = _
          rw [← huw.2 (huw.1.mp hu')]
          rw [show Fl4Spec.bufferCptrIndex + i.val = (core.num.U64.wrapping_add 122#u64 i).val by
            rw [hk]; rfl]
          exact hst
        · obtain ⟨cv', h1, h2⟩ := hpend j hj (by rw [hi8] at hij; omega)
          exact ⟨cv', by rw [hSS.capAt (by
            obtain ⟨ps', rs', idx', cv'', hps', hls', -, hxa', -⟩ := hsrc j hj
            rw [hxa']; exact AbsSlot.isSlot (⟨ps', rfl, Or.inl (by simpa [hls'] using hps')⟩ :
              AbsSlot Z.th (ps'.bv, idx')))]; exact h1, h2⟩
        · rcases hdst with h | ⟨h1, h2, h3', h4⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3', SlotsSame.trans' h4 hSS⟩
      · rw [if_neg hu']
        simp only []
        rcases hdst with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hd0, hSS⟩
        · simp only [decide_true, ↓reduceIte, WP.spec_ok]
          refine tpostV_of hmi hch ?_ hcu (by omega) hmlb hK0 hks0 ⟨G, V, J⟩
          rw [hdrop]
          exact tcl_noslot (fun h => hu' (huw.1.mpr h))
        · obtain ⟨d, hsl0, ⟨pd, rd, idxd, hpd, hld, rfl, hdA, hdN⟩, pd', hpd1, hDd0⟩ := hdest hd0
          have epd : pd' = pd := P1.eq_of_bv hpd1.symm
          rw [epd] at hDd0
          subst hsl0
          simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hcvs : capAt (L.mem s) (exAt extra i.val) = ok cv0 := by rw [hSS.capAt hsI, hcv0]
          rw [hcv] at hcvs
          have hcvs' : cv = cv0 := by simpa using hcvs
          subst hcvs'
          have hsl' : (caps[i.val]).2 = (ps.bv, idx) := hsl
          obtain ⟨ps', hps1, hDs0⟩ := hsrcL i.val hlt
          rw [hsl'] at hps1
          have eps : ps' = ps := P1.eq_of_bv hps1.symm
          rw [eps] at hDs0
          have hnot : ¬ UnwrapP ep (caps[i.val]).1 := fun h => hu' (huw.1.mpr h)
          have hAs : AbsSlot Z.th (ps.bv, idx) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
          have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
          have hdI : IsSlot Z.th dest := by rw [hdA]; exact hAd.isSlot
          have hncs : cv ≠ .Null → NoChildrenRel (st := st) s σ (exAt extra i.val) (caps[i.val]).2 := by
            intro hut
            obtain ⟨-, ⟨-, -, hM, hC, hI⟩, -⟩ := hB
            rw [hsl', hxa]
            refine noChildren_of_adj Z.th hPl s σ G hM hC (hI.parentAdj (th := Z.th)) _ hAs
              ((hM.members _).2 ⟨hAs.isSlot, cv, by rw [← hxa]; exact hcv, ?_⟩)
            exact hut
          obtain ⟨r, hr, r', hr', hdr⟩ := derive_rel (Z := Unit) s σ (exAt extra i.val) (caps[i.val]).2 cv hw0 he0
            (fun h => hncs (by rintro rfl; exact h))
          rw [← habs0] at hr'
          rw [hr]
          simp only [bind_ok]
          cases r with
          | Err e =>
            cases r' with
            | ok _ => exact hdr.elim
            | error e' =>
              simp only [WP.spec_ok]
              refine tpostV_of hmi hch ?_ hcu (by omega) hmlb hK0 hks0 ⟨G, V, J⟩
              rw [hdrop]
              exact tcl_derr hnot hr'
          | Ok c' =>
            cases r' with
            | error _ => exact hdr.elim
            | ok a' =>
              obtain ⟨hw', ha', he', hv', hk'⟩ := hdr
              simp only []
              by_cases hn : c' = .Null
              · subst hn
                rw [cap_is_null_null]
                simp only [bind_ok, ↓reduceIte, WP.spec_ok]
                refine tpostV_of hmi hch ?_ hcu (by omega) hmlb hK0 hks0 ⟨G, V, J⟩
                rw [hdrop]
                rw [← ha'] at hr'
                exact tcl_dnull hnot hr'
              · rw [cap_is_null_ne hn]
                simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
                have hcvn : cv ≠ .Null := by
                  rintro rfl; unfold objects.derive_cap at hr; simp at hr; exact hn hr.symm
                obtain ⟨hsh, hbd, hzb, hnu⟩ := derive_shape hr hn (hncs hcvn)
                have hsnn : cv ≠ .Null := fun h => hn ((Vs.shape_kind hsh).2.2.2.2.2 h)
                have hsrcC : capAt (L.mem s) (cslotAddr (ps.bv, idx)) = ok cv := by rw [← hxa]; exact hcv
                have hdst : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null := by
                  rw [← hdA, hSS.capAt hdI]; exact hdN
                have hut : isUt cv = true → ∀ y, ¬ Mdb.Desc G.par y (cslotAddr (ps.bv, idx)) := by
                  intro hu0 y hy
                  obtain ⟨z, hz⟩ := desc_tail_child hy
                  exact hnu hu0 (by rw [hsl']; exact (hB.2.1.2.2.2.1.has_child_iff hPl hAs).2 ⟨z, hz⟩)
                have hsI' : IsSlot Z.th (cslotAddr (ps.bv, idx)) := hAs.isSlot
                have hnx : nextOf (L.mem s) (cslotAddr (ps.bv, idx)) = 0#u64 ∨
                    IsSlot Z.th (nextOf (L.mem s) (cslotAddr (ps.bv, idx))) := by
                  have hm' := (hB.2.1.2.2.1.members _).2 ⟨hsI', cv, hsrcC, hsnn⟩
                  rcases hB.2.1.2.2.1.next_mem hm' with h | ⟨h, -⟩
                  · exact Or.inl h
                  · exact Or.inr ((hB.2.1.2.2.1.members _).1 h).1
                have hDs : DestCap Z.th (L.mem s) ps := hDs0.same hSS
                have hDd : DestCap Z.th (L.mem s) pd := hDd0.same hSS
                have hins := WP.spec_and (J.insDJV hps hpd hls hld hsrcC hsnn hdst c' a' ⟨hw', ha'⟩
                  (hv' Z.th hcvv0) he' hn hsh (Or.inl hbd) hut hzb (derive_okey hr hn)
                  (fun P L4 L3 L2 L1 => derive_vcap hr P L4 L3 L2 L1) (fun h => (derive_tabun hr h).elim)
                  (fun hk => Vs.vkey_derive hr hk) (fun h => derive_tabun hr h)
                  (derive_ut hr) (derive_nat hr) hDs hDd (derive_vt hr))
                  (insert_capfr2 hPl s c' _ _ hsI' hAd.isSlot cv hsrcC he0 he' hnx)
                rw [← hxa, ← hdA] at hins
                refine WP.spec_bind hins ?_
                rintro s2 ⟨⟨σ2, hci, hK2, hcn2, hks2, -, -, -, G2, J2⟩, hfr⟩
                obtain ⟨i3, h3e, h3v⟩ := spec_exists (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
                rw [h3e, bind_ok, WP.spec_ok]
                have hi3v : i3.val = i.val + 1 := by simpa using h3v
                refine ⟨⟨σ2, mi, [], by rw [hi3v]; omega, hmi, hml, hmlb, fun r σf hr0 => ?_, ⟨G2, V, J2⟩,
                  fun k hk => hcn2.inUserFrame (hu k hk), fun j hj hij => ?_, Or.inl ⟨rfl, rfl⟩, hK0.trans hK2,
                  hks2.trans hks0, hcu⟩, by rw [hi3v]; omega⟩
                · refine hch r σf ?_
                  rw [hdrop]
                  refine tcl_insert hnot hr' (fun h => hn ((CapRel.null_iff ⟨hw', ha'⟩).1 h)) ?_
                    (by rw [hi3v] at hr0; exact hr0)
                  show Fl4Spec.capInsert a' (caps[i.val]).2 (pd.bv, idxd) σ = _
                  rw [hsl']; exact hci
                · obtain ⟨cv', h1, h2⟩ := hpend j hj (by rw [hi3v] at hij; omega)
                  obtain ⟨ps2, rs2, idx2, cv'', hps2, hls2, -, hxa2, -⟩ := hsrc j hj
                  have hjI : IsSlot Z.th (exAt extra j) := by
                    rw [hxa2]; exact AbsSlot.isSlot (⟨ps2, rfl, Or.inl (by simpa [hls2] using hps2)⟩ :
                      AbsSlot Z.th (ps2.bv, idx2))
                  obtain ⟨-, -, -, cvj, -, -, -, -, hcvj, habsj, -⟩ := hsrc j hj
                  have hsrcfull : ∀ c'', fullF cv c' = some c'' → ¬ UnwrapP ep (absCap cv) := fun c'' hf =>
                    not_unwrap_of_ut (by
                      cases cv <;> simp [fullF] at hf
                      exact ⟨_, _, _, _, rfl⟩)
                  by_cases ejd : exAt extra j = dest
                  · refine ⟨c', by rw [ejd]; exact hfr.2.1, ?_, fun h => ?_⟩
                    · rw [ejd, hdN] at hcvj
                      have : cvj = .Null := by simpa using hcvj.symm
                      rw [habsj, this]
                      refine ⟨fun h => absurd ((unwrap_shape ep cv).2 (hsh ▸ (unwrap_shape ep c').1 h)) hu',
                        fun h => absurd h not_unwrap_of_null⟩
                    · rw [ejd, hdN] at hcvj
                      have : cvj = .Null := by simpa using hcvj.symm
                      rw [habsj, this] at h; exact absurd h not_unwrap_of_null
                  · rcases hfr.2.2 _ hjI ejd with heq | ⟨ejs, c'', hfc, hc''⟩
                    · exact ⟨cv', by rw [heq]; exact h1, h2⟩
                    · rw [ejs, hcv0] at hcvj
                      have : cvj = cv := by simpa using hcvj.symm
                      have hnu := hsrcfull c'' hfc
                      have hnu'' := not_unwrap_of_ut (ep := ep) (fullF_ut hfc)
                      refine ⟨c'', hc'', ⟨fun h => absurd h hnu'', fun h => ?_⟩, fun h => ?_⟩
                      · rw [habsj, this] at h; exact absurd h hnu
                      · rw [habsj, this] at h; exact absurd h hnu
    · have hieq : i.val = caps.length := by omega
      rw [hnull i.val (by omega) hi3]
      simp only [decide_true, ↓reduceIte, WP.spec_ok]
      refine tpostV_of hmi hch ?_ hcu (by omega) hmlb hK0 hks0 ⟨G, V, J⟩
      rw [hieq, List.drop_length, ← hieq]
      exact tcl_nil _ _ _
  · rw [if_neg h3]
    simp only [WP.spec_ok]
    have hieq : i.val = caps.length := by
      have : 3 ≤ i.val := by scalar_tac
      omega
    refine tpostV_of hmi hch ?_ hcu (by omega) hmlb hK0 hks0 ⟨G, V, J⟩
    rw [hieq, List.drop_length, ← hieq]
    exact tcl_nil _ _ _

set_option maxHeartbeats 8000000 in
/-- **The transfer loop at `J`** (IpcGrant's `transfer_loop_top`). -/
theorem transfer_loopV {rcv : U64} (hrT : Z.th rcv = some .tcb) {x0 : Fl4Spec.Tcb}
    {caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)} {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rbw : U64}
    {rb : Fl4Spec.Word} {s0 : S} {σ0 : Fl4Spec.State Unit} (hk0 : σ0.kheap rcv.bv = some (.tcb x0))
    (hq0 : Endp.ipcBufOf true x0 = some rb) (hrw : rbw.bv = rb) {dest0 : U64} {slots0 : List Fl4Spec.CslotPtr}
    {mi0 : Fl4Spec.MessageInfo} (out0 : msginfo.MessageInfo) (hmi0 : MiRel out0 mi0)
    (hcu0 : out0.caps_unwrapped.val < 8) (J0 : JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a s0 σ0) (hlen : caps.length ≤ 3)
    (hsrc : ∀ j (hj : j < caps.length), SrcOK Z.th (L.mem s0) (exAt extra j) caps[j])
    (hsrcL : ∀ j (hj : j < caps.length), ∃ ps, (caps[j]).2.1 = ps.bv ∧ DestCap Z.th (L.mem s0) ps)
    (hnull : ∀ j, caps.length ≤ j → j < 3 → exAt extra j = 0#u64)
    (hD : DestConf Z.th (L.mem s0) caps extra dest0 slots0)
    (hDL : dest0 ≠ 0#u64 → ∃ pd idx, dest0 = cslotAddr (pd.bv, idx) ∧ Z.th pd = some (.cnode idx.length) ∧
      DestCap Z.th (L.mem s0) pd)
    (hm : BufMap Z.B rbw rb) (hu : ∀ k, k < 128 → Fl4Spec.inUserFrame (bufAddr rb k) σ0) :
    ipc.transfer_caps_loop st s0 extra ep rbw out0 dest0 0#u64 ⦃ y =>
      TPostV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps ep rb s0 σ0 slots0 mi0 y ⦄ := by
  obtain ⟨G0, V0, J00⟩ := J0
  have hdest := destLive_of J00.xtop.rel.1 hD hDL
  unfold ipc.transfer_caps_loop
  refine loop.spec_decr_nat (fun x => 3 - x.2.2.2.val)
    (TInvV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a caps extra ep rb s0 σ0 dest0 slots0 mi0) _ _ _ (fun x hx => ?_) ?_
  · obtain ⟨s, o, d, i⟩ := x
    have h := tc_bodyV hrT hk0 hq0 hrw hlen hsrc hsrcL hnull hdest hm (s, o, d, i) hx
    refine WP.spec_mono h ?_
    intro r hr
    cases r with
    | done y => exact hr
    | cont x' => exact hr
  · refine ⟨σ0, mi0, slots0, by simp, hmi0, rfl, rfl, fun r σf h => by simpa using h, ⟨G0, V0, J00⟩, hu,
      fun j hj _ => ?_, ?_, KeepCV.refl σ0, rfl, hcu0⟩
    · obtain ⟨ps, rs, idx, cv, -, -, -, -, hcv, habs, -⟩ := hsrc j hj
      exact ⟨cv, hcv, UwEq.of_abs habs.symm⟩
    · rcases hD with ⟨h0, h1⟩ | ⟨h0, -⟩
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨rfl, rfl, h0, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 8000000 in
/-- **`transfer_caps` at `J`** (IpcGrant's `transfer_caps_top` with the
receive slot's CNode live, `get_receive_slot_live`). -/
theorem transfer_capsV {rcv : U64} (hrT : Z.th rcv = some .tcb) {x0 : Fl4Spec.Tcb}
    {s : S} {σ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    (hk0 : σ.kheap rcv.bv = some (.tcb x0)) {rp : Fl4Spec.Word} (hq0 : Endp.ipcBufOf true x0 = some rp)
    (info : msginfo.MessageInfo) (mi : Fl4Spec.MessageInfo)
    (hil : info.length.bv = mi.miLength) (hlb : info.label.bv = mi.miLabel)
    {caps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hlen : caps.length ≤ 3)
    (hsrc : ∀ j (hj : j < caps.length), SrcOK Z.th (L.mem s) (exAt extra j) caps[j])
    (hsrcL : ∀ j (hj : j < caps.length), ∃ ps, (caps[j]).2.1 = ps.bv ∧ DestCap Z.th (L.mem s) ps)
    (hnull : ∀ j, caps.length ≤ j → j < 3 → exAt extra j = 0#u64)
    (ep : U64) (rbw : U64) (hrw : rbw.bv = rp) (hr0 : rbw ≠ 0#u64) (hm : BufMap Z.B rbw rp)
    (hu : ∀ k, k < 128 → Fl4Spec.inUserFrame (bufAddr rp k) σ) :
    ipc.transfer_caps st s info extra ep rcv rbw ⦃ r => ∃ σ' mf,
      Fl4Spec.transferCaps (Z := Unit) mi caps (some ep.bv) rcv.bv (some rp) σ = ({(mf, σ')}, False) ∧
      MiRel r.1 mf ∧ r.1.extra_caps.bv = mf.miExtraCaps ∧
      r.1.caps_unwrapped.val < 8 ∧ r.1.extra_caps.val ≤ 3 ∧ mf.miLabel = mi.miLabel ∧
      KeepCV σ σ' ∧ L.ksb r.2 = L.ksb s ∧ JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a r.2 σ' ⦄ := by
  have hmi0 : MiRel { label := info.label, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := info.length }
      ⟨mi.miLength, 0, 0, mi.miLabel⟩ := ⟨hil, rfl, hlb⟩
  have hJ0 : JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a s σ := ⟨Z.G, Z.vs, J⟩
  have hB := J.xtop.rel
  have hI := J.xtop.irelK J.ks J.buf
  have hGRs : ∃ sl, Fl4Spec.getReceiveSlots (Z := Unit) rcv.bv (some rp) σ = ({(sl, σ)}, False) := by
    obtain ⟨dest, sl, hsl, -⟩ := WP.spec_exists (Ipc.get_receive_slot_top J.ip hB hI.1.toE hrT hm hr0 caps extra)
    exact ⟨sl, hsl⟩
  have hnil : caps = [] → Fl4Spec.transferCaps (Z := Unit) mi caps (some ep.bv) rcv.bv (some rp) σ =
      ({(⟨mi.miLength, 0, 0, mi.miLabel⟩, σ)}, False) := by
    rintro rfl
    obtain ⟨sl, hsl⟩ := hGRs
    unfold Fl4Spec.transferCaps
    rw [nd_bind_one hsl, nd_pure_bind']
    exact tcl_nil _ _ _
  unfold ipc.transfer_caps msginfo.MessageInfo.new
  simp only [bind_ok]
  rw [index_exAt extra 0#usize (by decide), show ((0#usize : Usize).val) = 0 from rfl]
  simp only [bind_ok, obj.Slot.is_null]
  by_cases h0 : exAt extra 0 = 0#u64
  · have hcn : caps = [] := by
      cases caps with
      | nil => rfl
      | cons y ys =>
        exfalso
        obtain ⟨ps, rs, idx, cv, hps, hls, -, hxa, -⟩ := hsrc 0 (by simp)
        have := (AbsSlot.isSlot (⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩ : AbsSlot Z.th (ps.bv, idx))).ne_zero hB.1
        rw [← hxa] at this; exact this h0
    rw [decide_eq_true h0, if_pos rfl, WP.spec_ok]
    exact ⟨σ, ⟨mi.miLength, 0, 0, mi.miLabel⟩, hnil hcn, hmi0, rfl, by simp, by simp, rfl, KeepCV.refl σ, rfl, hJ0⟩
  · rw [decide_eq_false h0, if_neg Bool.false_ne_true, if_neg hr0]
    refine WP.spec_bind (WP.spec_and (Ipc.get_receive_slot_top J.ip hB hI.1.toE hrT hm hr0 caps extra)
      (get_receive_slot_live Z.th s σ hB.2.1.1 hB.2.1.2.1 hrT rbw)) ?_
    rintro dest ⟨⟨slots, hsl, hD⟩, hDL⟩
    refine WP.spec_bind (transfer_loopV hrT hk0 hq0 hrw _ hmi0 (by simp) hJ0 hlen hsrc hsrcL hnull hD hDL hm hu) ?_
    rintro ⟨s2, out1, i⟩ ⟨σ', mf, hloop, hmi1, hex, hcu1, hi31, hlb1, hK, hks, J'⟩
    refine (WP.spec_ok _).2 ⟨σ', mf, ?_, hmi1, ?_, hcu1, hi31, hlb1, hK, hks, J'⟩
    swap
    · show i.bv = mf.miExtraCaps
      rw [hex]; apply BitVec.eq_of_toNat_eq
      show i.val = (BitVec.ofNat 64 i.val).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
    unfold Fl4Spec.transferCaps
    rw [nd_bind_one hsl, nd_pure_bind']
    exact hloop

set_option maxHeartbeats 16000000 in
/-- **`do_ipc_transfer` into a receive buffer at `J`, caps granted** (XTopJointXfer's
`VmEptState.xferBufJ` with the extra caps looked up, `lookup_extra_top` and
`lookup_extra_live`, `copy_mrs` writing no slot, `copy_mrs_wr`, and
`transfer_capsV`; the spec's outcome IpcGrantX's `doIpcTransfer_grant`). -/
theorem VmEptState.xferGrantV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    {snd rcv : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) (hf : xs.tcbFault = none)
    {rp : Fl4Spec.ObjRef} (hrb : Endp.ipcBufOf true xr = some rp) (epo : Option Fl4Spec.ObjRef) (ep badge : U64)
    (grant : Bool) (hepo : epo = some ep.bv ∨ (epo = none ∧ ep = 0#u64)) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv epo badge.bv grant rcv.bv σ = ({((), σ')}, False) ∧
      (∀ p, p ≠ rcv.bv → σ'.kheap p = σ.kheap p ∨
        ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∧
      (∃ x', σ'.kheap rcv.bv = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }) ∧
      JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a s' σ' ⦄ := by
  have hne' : snd.bv ≠ rcv.bv := fun e => hne (P1.eq_of_bv e)
  have hI := J.xtop.irelK J.ks J.buf
  have hxs := hI.1.toE.at_tcb hs hks
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have thT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (hJ.tcb t).2 (J.zH.1 t ht)
  obtain ⟨hOK, hBC, -⟩ := J.xferH
  have hEP := J.xtop.fin.1.2.ep
  have hwmi : (L.mem s (regA snd layout.reg.MSG_INFO)).bv =
      xs.tcbArch.tcbContext.userRegs Fl4Spec.msg_info_register := by
    rw [← regIdx_msgInfo]; exact hxs.regs _
  obtain ⟨xr', hkr', hwr⟩ := J.buf rcv hr
  rw [hkr] at hkr'; cases hkr'
  obtain ⟨xs', hks', hws⟩ := J.buf snd hs
  rw [hks] at hks'; cases hks'
  unfold ipc.do_ipc_transfer
  refine WP.spec_bind (lookup_buf_full s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT rcv hr) hkr hOK true) ?_
  rintro rw ⟨hrw0, hrwp⟩
  have hrwv : rw.bv = rp := hrwp hwr rp hrb
  have hmr : Endp.BufMap Z.B rw rp := hBC rcv hr xr true rp hkr hrb rw hrwv
  have hrwn : rw ≠ 0#u64 := fun e => by have := hrw0.1 e; rw [hrb] at this; cases this
  refine WP.spec_bind (Endp.obj.Tcb.fault_type.spec s snd) ?_
  rintro ft rfl
  have hft0 : L.mem s (tFaultA snd) = fl4_abi.consts.fault.NullFault := by
    rw [hxs.fault0.2 hf]; unfold fl4_abi.consts.fault.NullFault; rfl
  simp only [hft0, ↓reduceIte]
  refine WP.spec_bind (lookup_buf_full s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT snd hs) hks hOK false) ?_
  rintro sw ⟨hsw0, hswp⟩
  have hsw : (Endp.ipcBufOf false xs = none ∧ sw = 0#u64) ∨
      (∃ sp, Endp.ipcBufOf false xs = some sp ∧ sw ≠ 0#u64 ∧ Endp.BufMap Z.B sw sp) := by
    cases h : Endp.ipcBufOf false xs with
    | none => exact Or.inl ⟨rfl, hsw0.2 h⟩
    | some sp =>
      exact Or.inr ⟨sp, rfl, (fun e => by have := hsw0.1 e; rw [h] at this; cases this),
        hBC snd hs xs false sp hks h sw (hswp hws sp h)⟩
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (Endp.msg_info_spec (L := L) s snd) ?_
  rintro tag ⟨hlab, hlen, hext, hle⟩
  have hsb' : sw = 0#u64 ↔ Endp.ipcBufOf false xs = none := ⟨hsw0.1, hsw0.2⟩
  have hsm : ∀ sp, Endp.ipcBufOf false xs = some sp → Endp.BufMap Z.B sw sp :=
    fun sp h => hBC snd hs xs false sp hks h sw (hswp hws sp h)
  have hex : (if grant = true then (do
        let r ← ipc.lookup_extra_caps st s snd sw tag
        match r with
        | core.result.Result.Ok e => ok e
        | core.result.Result.Err _ => ok ipc.NO_EXTRA_CAPS)
      else ok ipc.NO_EXTRA_CAPS) ⦃ extra => ∃ caps,
        (if grant = true then Fl4Spec.NonDetE.catch (Fl4Spec.lookupExtraCaps (Z := Unit) snd.bv
          (Endp.ipcBufOf false xs) (Fl4Spec.dataToMessageInfo (xs.tcbArch.tcbContext.userRegs
            Fl4Spec.msg_info_register))) (fun _ => pure []) else pure []) σ = ({(caps, σ)}, False) ∧
        Ipc.ExtraOK Z.th (L.mem s) extra caps ∧ ExtraLive Z.th (L.mem s) (L.ksb s) extra ⦄ := by
    have hnl : ExtraLive Z.th (L.mem s) (L.ksb s) ipc.NO_EXTRA_CAPS :=
      fun j hj hne => absurd (Ipc.exAt_none j hj) hne
    cases grant with
    | false =>
      rw [if_neg (by decide), WP.spec_ok]
      exact ⟨[], rfl, Ipc.extraOK_none Z.th _, hnl⟩
    | true =>
      rw [if_pos rfl]
      refine WP.spec_bind (WP.spec_and (Ipc.lookup_extra_top J.ip J.xtop.rel hI.1 (thT snd hs) sw
        (Endp.ipcBufOf false xs) hsb' hsm tag _ (by show tag.extra_caps.bv.toNat = _; rw [hext, hwmi])
        (by show tag.extra_caps.bv.toNat ≤ 3; rw [hext, hwmi]; exact Endp.extra_le3 _))
        (lookup_extra_live Z.th s σ J.xtop.rel.2.1.1 J.xtop.rel.2.1.2.1 (thT snd hs) sw tag)) ?_
      rintro r ⟨⟨caps, hc, hok⟩, hl⟩
      cases r with
      | Ok e => simp only [WP.spec_ok]; exact ⟨caps, by simp only [↓reduceIte]; exact hc, hok, hl _ rfl⟩
      | Err _ => simp only [WP.spec_ok]; exact ⟨caps, by simp only [↓reduceIte]; exact hc, hok, hnl⟩
  refine WP.spec_bind hex ?_
  rintro extra ⟨caps, hlk, hok, hlive⟩
  -- `copy_mrs`
  have hun : Fl4Spec.unat tag.length.bv = tag.length.val := rfl
  set x1 := Endp.copyRegsTcb xr xs.tcbArch.tcbContext.userRegs (Fl4Spec.msg_registers.take tag.length.val)
    with hx1
  have hcm : msg.copy_mrs st s snd sw rcv rw tag.length ⦃ r => ∃ σc,
      Fl4Spec.copyMrs (Z := Unit) snd.bv (Endp.ipcBufOf false xs) rcv.bv (some rp) tag.length.bv σ =
        ({(r.1.bv, σc)}, False) ∧
      σc.kheap = Function.update σ.kheap rcv.bv (some (.tcb x1)) ∧ r.1.val ≤ 120 ∧
      ∃ V, VmEptState (L := L) arI VX XX XL AR (Z.mv Z.G V) H Cs Ac Lst D r.2 a σc ⦄ := by
    unfold msg.copy_mrs
    refine WP.spec_bind (replyCopyMrsV_loop0 J hs hr hne' hks hkr tag.length) ?_
    rintro ⟨s1, i⟩ ⟨hi, V1, J1⟩
    simp only [hrwn, ↓reduceIte]
    rcases hsw with ⟨hsn, rfl⟩ | ⟨sp, hsp, hsw0', hms⟩
    · simp only [↓reduceIte]
      show (ok (i, s1)) ⦃ _ ⦄
      simp only [WP.spec_ok]
      refine ⟨Notif.updK σ rcv.bv (.tcb x1), ?_, rfl, by rw [hi]; omega, V1, J1⟩
      rw [hsn, Endp.copyMrs_noSendBuf hne' hks hkr _ _, hun]
      congr
      exact (Endp.xfer_len (by rw [hi]; rfl)).symm
    · simp only [hsw0', ↓reduceIte]
      have hk1 : (Notif.updK σ rcv.bv (.tcb x1)).kheap rcv.bv = some (.tcb x1) := by simp [Notif.updK]
      have hq1 : Endp.ipcBufOf true x1 = some rp := by rw [hx1, Endp.ipcBufOf_copyRegs]; exact hrb
      refine WP.spec_mono (copyMrsV_loop1 (Z := Z.mv Z.G V1) (thT rcv hr)
        hk1 hq1 hmr hrwv hms tag.length i hle hi J1) ?_
      rintro ⟨n2, s2⟩ ⟨hn2, V2, J2⟩
      refine ⟨Endp.setUm (Notif.updK σ rcv.bv (.tcb x1)) (Endp.copyBufMem σ.machineState.underlyingMemory sp rp
        (List.range' 5 (tag.length.val - 4))), ?_, rfl, by show n2.val ≤ 120; rw [hn2]; exact hle, V2, J2⟩
      rw [hsp, Endp.copyMrs_bufs hne' hks hkr sp rp tag.length.bv ?_]
      · have e : n2 = tag.length := UScalar.eq_of_val_eq hn2
        subst e
        rw [← Endp.xfer_len_buf hle, Endp.bufIdx_eq, hun]
      · intro x hx
        rw [Endp.bufIdx_eq] at hx
        have hx' : x < 128 := by simp at hx; omega
        exact ⟨Endp.bufAddr_aligned hEP hms x, Endp.bufAddr_aligned hEP hmr x, buf_frame_of_ok hOK hkr hrb x hx'⟩
  refine WP.spec_bind (WP.spec_and hcm (copy_mrs_wr hEP s hs hr hne sw rw tag.length (fun _ => ⟨rp, hmr⟩))) ?_
  rintro ⟨n, s1⟩ ⟨⟨σc, hcopy, hkcf, hn, V1, J1⟩, hWc⟩
  simp only at hcopy hkcf hn J1 hWc
  have hkc : σc.kheap rcv.bv = some (.tcb x1) := by rw [hkcf]; simp
  have hS1 : SlotsSame Z.th (L.mem s) (L.mem s1) :=
    Ipc.slotsSame_of_iwords J.xtop.rel.1 J.xtop.rel.2.2.2.2.2.1 hWc (fun _ ha => EWrite.iwords ha)
  have hks1 : L.ksb s1 = L.ksb s := hWc.1
  have hok1 := hok.of_same hS1
  set w := xs.tcbArch.tcbContext.userRegs Fl4Spec.msg_info_register with hwdef
  have hlenw : tag.length.bv = (Fl4Spec.dataToMessageInfo w).miLength := by rw [hlen, hwmi]
  have hlabw : tag.label.bv = (Fl4Spec.dataToMessageInfo w).miLabel := by
    rw [hlab, hwmi]; exact (Endp.label_mask w).symm
  have hq1 : Endp.ipcBufOf true x1 = some rp := by rw [hx1, Endp.ipcBufOf_copyRegs]; exact hrb
  obtain ⟨hOKc, -, -⟩ := J1.xferH
  have hu1 : ∀ k, k < 128 → Fl4Spec.inUserFrame (Endp.bufAddr rp k) σc := fun k hk => buf_frame_of_ok hOKc hkc hq1 k hk
  have hsrcL1 : ∀ j (hj : j < caps.length), ∃ ps, (caps[j]).2.1 = ps.bv ∧
      DestCap Z.th (L.mem s1) ps := by
    intro j hj
    obtain ⟨ps, rs, idx, cv, hps, hls, hsl, hxa, -⟩ := hok.2.1 j hj
    have hA : AbsSlot Z.th (ps.bv, idx) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
    have hne0 : Ipc.exAt extra j ≠ 0#u64 := by rw [hxa]; exact hA.isSlot.ne_zero J.xtop.rel.1
    obtain ⟨ps', idx', he', hth', hD'⟩ := hlive j (by have := hok.1; omega) hne0
    have e := cslotAddr_inj J.xtop.rel.1 hA (⟨ps', rfl, Or.inl hth'⟩ : AbsSlot Z.th (ps'.bv, idx'))
      (hxa.symm.trans he')
    exact ⟨ps', by rw [hsl]; exact congrArg Prod.fst e, hD'.same hS1⟩
  refine WP.spec_bind (transfer_capsV (Z := Z.mv Z.G V1) (thT rcv hr) J1 hkc hq1 tag (Fl4Spec.dataToMessageInfo w)
    hlenw hlabw hok1.1 hok1.2.1 hsrcL1 hok1.2.2 ep rw hrwv hrwn hmr hu1) ?_
  rintro ⟨out, s2⟩ ⟨σt, mf, htc, hMi, hexc, hcu, he3, hlbt, hKC, hks2, ⟨G2, V2, J2⟩⟩
  simp only at hMi hexc hcu he3 hks2 J2
  show (do
    let s3 ← msg.set_msg_info st s2 rcv { out with length := n }
    obj.Tcb.set_reg st rcv s3 layout.reg.BADGE badge) ⦃ _ ⦄
  refine WP.spec_bind (Endp.set_msg_info_specG (L := L) s2 rcv { out with length := n } (by show n.val < 128; omega)
    hcu (by show out.extra_caps.val < 4; omega)) ?_
  rintro s3 ⟨v, rfl, hv⟩
  refine WP.spec_mono (Endp.obj.Tcb.set_reg.spec _ rcv _ badge) ?_
  rintro s4 rfl
  have hkt : σt.kheap rcv.bv = some (.tcb x1) := by
    rcases hKC.1 rcv.bv with e | ⟨r, cs, cs', h1, -⟩
    · rw [e, hkc]
    · rw [hkc] at h1; cases h1
  have hcopy' : Fl4Spec.copyMrs (Z := Unit) snd.bv (Endp.ipcBufOf false xs) rcv.bv (some rp)
      (Fl4Spec.dataToMessageInfo w).miLength σ = ({(n.bv, σc)}, False) := by
    rw [← hlenw]; exact hcopy
  have htc' : Fl4Spec.transferCaps (Z := Unit) (Fl4Spec.dataToMessageInfo w) caps epo rcv.bv (some rp) σc =
      ({(mf, σt)}, False) := by
    rcases hepo with rfl | ⟨rfl, rfl⟩
    · exact htc
    · rw [Endp.transferCaps_none _ _ _ _ (Ipc.noEp0_of_src hok1.2.1)]; exact htc
  have hspec := Endp.doIpcTransfer_grant hks hkr hf hrb epo badge.bv grant hlk hcopy' htc' hkt
  have hvx : v.bv = Fl4Spec.messageInfoToData
      ⟨n.bv, mf.miExtraCaps, mf.miCapsUnwrapped, (Fl4Spec.dataToMessageInfo w).miLabel⟩ := by
    rw [hv]
    show Fl4Spec.messageInfoToData ⟨n.bv, out.extra_caps.bv, out.caps_unwrapped.bv,
      out.label.bv &&& Fl4Spec.mask Fl4Spec.msgLabelBits⟩ = _
    rw [hexc, hMi.2.1, hMi.2.2, hlbt]
    congr 2
    show ((w >>> 12) &&& Fl4Spec.mask Fl4Spec.msgLabelBits) &&& Fl4Spec.mask Fl4Spec.msgLabelBits =
      (w >>> 12) &&& Fl4Spec.mask Fl4Spec.msgLabelBits
    rw [BitVec.and_assoc, BitVec.and_self]
  -- the message info
  have hI2 := J2.xtop.irelK J2.ks J2.buf
  have hX2 := reg_wr_irel J2.ip hI2 hr hkt Fl4Spec.msg_info_register (by decide) v
  obtain ⟨V3, J3⟩ := J2.regWrJ hr hkt Fl4Spec.msg_info_register v hX2
  rw [regIdx_msgInfo] at J3
  have hkt2 : (Notif.updK σt rcv.bv (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))).kheap rcv.bv =
      some (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv)) := by simp [Notif.updK]
  -- the badge
  have hX4 := badge_wr_irel J3.ip (J3.xtop.irelK J3.ks J3.buf) hr hkt2 badge
  rw [badgeRegA_eq_regA] at hX4
  obtain ⟨V4, J4⟩ := J3.regWrJ hr hkt2 Fl4Spec.badge_register badge hX4
  rw [regIdx_badge] at J4
  have hfin : Notif.updK (Notif.updK σt rcv.bv (.tcb (Notif.setReg x1 Fl4Spec.msg_info_register v.bv))) rcv.bv
      (.tcb (Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register v.bv) Fl4Spec.badge_register badge.bv)) =
      Notif.updK σt rcv.bv (.tcb (Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register
        (Fl4Spec.messageInfoToData ⟨n.bv, mf.miExtraCaps, mf.miCapsUnwrapped,
          (Fl4Spec.dataToMessageInfo w).miLabel⟩)) Fl4Spec.badge_register badge.bv)) := by
    simp only [Notif.updK, Function.update_idem]; rw [hvx]
  refine ⟨_, hspec, ?_, ⟨Notif.setReg (Notif.setReg x1 Fl4Spec.msg_info_register
    (Fl4Spec.messageInfoToData ⟨n.bv, mf.miExtraCaps, mf.miCapsUnwrapped,
      (Fl4Spec.dataToMessageInfo w).miLabel⟩)) Fl4Spec.badge_register badge.bv,
    (by simp only [Notif.updK_kheap, Function.update_self]; try rfl), ?_⟩, G2, V4, by rw [← hfin]; exact J4⟩
  · intro p hp
    simp only [Notif.updK_kheap, Function.update_of_ne hp]
    rcases hKC.1 p with e | ⟨r, cs, cs', h1, h2⟩
    · left; rw [e, hkcf]; simp [Function.update_of_ne hp]
    · right; exact ⟨r, cs, cs', by rw [← h1, hkcf]; simp [Function.update_of_ne hp], h2⟩
  · rw [hx1, Endp.copyRegsTcb_other]; rfl

set_option maxHeartbeats 8000000 in
/-- **`do_ipc_transfer` at `J`, every case** (module docstring): a faulted
sender (`VmEptState.xferFaultV`; [P] `hAT`, `hmax`, `htu` for a timeout with an
SC), the receiver without a buffer (`VmEptState.replyRegsV`), or with one
(`VmEptState.xferGrantV`, granted caps included). The spec's outcome changes the
receiver's TCB in its user context, the sender's SC (a timeout fault's
consumed time) and CNodes (the granted caps' inserts) only. -/
theorem VmEptState.xferAllV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) 
    (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {snd rcv : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) (grant : Bool)
    (epo : Option Fl4Spec.ObjRef) (ep badge : U64) (hepo : epo = some ep.bv ∨ (epo = none ∧ ep = 0#u64)) :
    ipc.do_ipc_transfer st arI s a snd ep badge grant rcv ⦃ s' => ∃ σ',
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv epo badge.bv grant rcv.bv σ = ({((), σ')}, False) ∧
      (∀ p, p ≠ rcv.bv → (∀ sc, xs.tcbSchedContext = some sc → p ≠ sc) → σ'.kheap p = σ.kheap p ∨
        ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∧
      (∃ x', σ'.kheap rcv.bv = some (.tcb x') ∧ x' = { xr with tcbArch := x'.tcbArch }) ∧
      JMV (L := L) arI VX XX XL AR Z H Cs Ac Lst D a s' σ' ⦄ := by
  by_cases hf : xs.tcbFault = none
  · obtain ⟨hOK, hBC, -⟩ := J.xferH
    cases hrb : Endp.ipcBufOf true xr with
    | none =>
      refine WP.spec_mono (J.replyRegsV hOK hBC hs hr hne hks hkr hf hrb epo ep badge grant) ?_
      rintro s' ⟨h1, V, J'⟩
      refine ⟨_, h1, fun p hp _ => Or.inl (by simp [Notif.updK, hp]), ⟨Endp.xferTcb xr xs badge.bv,
        (by simp only [Notif.updK_kheap, Function.update_self]), ?_⟩, Z.G, V, J'⟩
      simp only [Endp.xferTcb]
      rw [Endp.copyRegsTcb_other]
      rfl
    | some rp =>
      refine WP.spec_mono (J.xferGrantV hs hr hne hks hkr hf hrb epo ep badge grant hepo) ?_
      rintro s' ⟨σ', h1, h2, h3, h4⟩
      exact ⟨σ', h1, fun p hp _ => h2 p hp, h3, h4⟩
  · obtain ⟨f, hf'⟩ := Option.ne_none_iff_exists'.1 hf
    refine WP.spec_mono (J.xferFaultV hs hr hne hks hkr hf' (fun _ _ _ _ => ⟨hAT, hmax, htu⟩)
      epo ep badge grant) ?_
    rintro s' ⟨σ', h1, h2, h3, V, h4⟩
    exact ⟨σ', h1, fun q hq hsc => Or.inl (h2 q hq (fun b sc _ h2 => hsc sc h2)), h3, Z.G, V, h4⟩

/-- **The paired no-endpoint transfer of a reply at a `VmEptState`** (`ReplyMessageTransferV`, by
`VmEptState.xferAllV` with no endpoint and badge 0). -/
theorem VmEptState.replyMessageTransferV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct i : U64} (hct : ct ∈ Z.T) (hi : i ∈ Z.T) (hne : ct ≠ i) {xs xi : Fl4Spec.Tcb}
    (hks : σ.kheap ct.bv = some (.tcb xs)) (hki : σ.kheap i.bv = some (.tcb xi)) (g : Bool) :
    ReplyMessageTransferV (L := L) arI AR Z H Cs D VX XX XL s a σ ct i g xs xi := by
  unfold ReplyMessageTransferV
  refine WP.spec_mono (J.xferAllV hAT hmax htu hct hi hne hks hki g none 0#u64 0#u64 (Or.inr ⟨rfl, rfl⟩)) ?_
  rintro s' ⟨σ', h1, h2, h3, G, V, J'⟩
  exact ⟨σ', h1, h2, h3, G, V, Ac, Lst, J'⟩

end

end

end Fl4Proofs.P3
