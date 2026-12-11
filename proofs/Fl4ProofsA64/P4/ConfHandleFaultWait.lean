/-
P4 (DESIGN.md §9), confidentiality **C6-3b S2: `handleFault` with a receiver waiting** (the fault transfer branch of `sendIpc`; handler cap without Grant / GrantReply: the faulting thread goes inactive).

`FRecv p e d r σ`: `d` heads `e`'s receive queue, blocked with Reply object `r`, no scheduling context, and the fault transfer `p → d` runs once `d` is dequeued (`FaultPreD`). Same shape as the register slice
(`ConfSendPartner`, `ConfNoGrant`) with `fxStep` (`fStepD` of the fault message) in place of `xferStep`; `sendIpc_fault_out` is generic in the Reply object. No new premise beyond `FaultPreD`.
-/
import Fl4ProofsA64.P4.ConfHandleFault
import Fl4ProofsA64.P4.ConfFaultTransferZ

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

structure FRecv (p e d : ObjRef) (r : Option ObjRef) (σ : State DetExt) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))
  xfer : p ≠ d ∧ FaultPreD p d (deqStep σ e d)
  dest : ∀ x, σ.kheap d = some (.tcb x) → (∃ pl, x.tcbState = .blockedOnReceive e r pl) ∧ x.tcbSchedContext = none

def fxStep (σ : State DetExt) (p e d : ObjRef) (badge : Badge) : State DetExt :=
  let σ0 := deqStep σ e d
  let ms := faultMsgOf (tcbD σ0 p) ((tcbD σ0 p).tcbFault.getD (.timeout 0))
  fStepD (ipcBufOfA true (tcbD σ0 d)) σ0 d (tcbD σ0 d) ms.2 ms.1 badge

theorem fStepD_kheap (rbo : Option ObjRef) (σ : State DetExt) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) {y : ObjRef} (hy : y ≠ rcv) :
    (fStepD rbo σ rcv xr ms label badge).kheap y = σ.kheap y := by
  cases rbo <;> simp [fStepD, mrStateNAD, mrStateZ, setUmD, updK_kheap, Function.update_of_ne hy]

theorem fStepD_self (rbo : Option ObjRef) (σ : State DetExt) (rcv : ObjRef) (xr : Tcb) (ms : List Word) (label badge : Data) :
    ∃ n, (fStepD rbo σ rcv xr ms label badge).kheap rcv = some (.tcb (fTcb xr ms label badge n)) := by
  cases rbo
  · exact ⟨min 4 ms.length, by simp [fStepD, mrStateNAD, updK_kheap]⟩
  · exact ⟨min ms.length msgMaxLength, by simp [fStepD, mrStateZ, setUmD, updK_kheap]⟩

theorem ffacts {p e d : ObjRef} {r : Option ObjRef} {σ : State DetExt} (h : FRecv p e d r σ) (badge : Badge) :
    (tcbEpDequeue (Z := DetExt) d e σ = ({((), deqStep σ e d)}, False) ∧
    doIpcTransfer (Z := DetExt) p (some e) badge false d (deqStep σ e d) = ({((), fxStep σ p e d badge)}, False) ∧
    AfterXfer p e d r σ (fxStep σ p e d badge) ∧ ∃ y, (fxStep σ p e d badge).kheap p = some (.tcb y) ∧ y.tcbFault ≠ none) ∧
    ∃ x1, σ.kheap d = some (.tcb x1) ∧ (deqStep σ e d).kheap d = some (.tcb x1) ∧ ∃ pl, x1.tcbState = .blockedOnReceive e r pl := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨pd, xs, xr, f, hks, hkr, hf, hto, hal⟩ := h.xfer
  have k : ∀ y, y ≠ e → (deqStep σ e d).kheap y = σ.kheap y := fun y hy => by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne hy]
  have pe : p ≠ e := fun c => by unfold deqStep at hks; rw [c, updK_kheap, Function.update_self] at hks; simp at hks
  have de : d ≠ e := fun c => by unfold deqStep at hkr; rw [c, updK_kheap, Function.update_self] at hkr; simp at hkr
  have hx : doIpcTransfer (Z := DetExt) p (some e) badge false d (deqStep σ e d) = ({((), fxStep σ p e d badge)}, False) := by
    rw [doIpcTransfer_fault_eqD (some e) badge false hks hkr hf hto hal]
    unfold fxStep
    simp only [tcbD_eq hks, tcbD_eq hkr, hf, Option.getD_some]
  have eq : epAt σ e = .recvEP (d :: q) := by simp only [epAt, hq]
  obtain ⟨n, hn⟩ := fStepD_self (ipcBufOfA true xr) (deqStep σ e d) d xr (faultMsgOf xs f).2 (faultMsgOf xs f).1 badge
  have hxs : fxStep σ p e d badge = fStepD (ipcBufOfA true xr) (deqStep σ e d) d xr (faultMsgOf xs f).2 (faultMsgOf xs f).1 badge := by
    unfold fxStep; simp only [tcbD_eq hks, tcbD_eq hkr, hf, Option.getD_some]
  refine ⟨⟨?_, hx, ⟨?_, fun y yd ye => ?_⟩, xs, ?_, by rw [hf]; simp⟩, xr, (k d de).symm.trans hkr, hkr, (h.dest xr ((k d de).symm.trans hkr)).1⟩
  · unfold deqStep; rw [eq]; exact tcbEpDequeue_eq hq (by simp [Endpoint.epQueue])
  · rw [hxs]
    exact ⟨fTcb xr (faultMsgOf xs f).2 (faultMsgOf xs f).1 badge n, hn, (h.dest xr ((k d de).symm.trans hkr)).1, (h.dest xr ((k d de).symm.trans hkr)).2⟩
  · rw [hxs, fStepD_kheap _ _ _ _ _ _ _ yd, k y ye]
  · rw [hxs, fStepD_kheap _ _ _ _ _ _ _ pd, hks]

theorem sendIpc_fault_out {σ σu : State DetExt} {p e d : ObjRef} {rep : Option ObjRef} {y x4 : Tcb} (block cd : Bool) (badge : Badge)
    (h : FRecv p e d rep σ) (hu : NonDet.maybeM (replyUnlinkTcb (Z := DetExt) d) rep (fxStep σ p e d badge) = ({((), σu)}, False))
    (hy : σu.kheap p = some (.tcb y)) (hfy : y.tcbFault ≠ none) (hx4 : σu.kheap d = some (.tcb x4)) (hsc : x4.tcbSchedContext = none) :
    sendIpc (Z := DetExt) block false badge false false cd p e σ = ({((), inactStep σu p d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨⟨hdq, hx, -⟩, x1, -, hx1, pl, hst⟩ := ffacts h badge
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σu = ({(none, σu)}, False) := by rw [← hsc]; exact threadGet_eq _ hx4
  have ft : threadGet (Z := DetExt) Tcb.tcbFault p σu = ({(y.tcbFault, σu)}, False) := threadGet_eq _ hy
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx, nd_bind_one hu, nd_bind_one sc1, nd_bind_one ft]
  rw [if_pos (Or.inr hfy), if_neg (fun c => by rcases c with ⟨c | c, -⟩ <;> exact Bool.noConfusion c)]
  exact inact_tail h.xfer.1 hy hx4 hsc

theorem fx_equiv {aag : PASA L} {l : L} {p e d : ObjRef} {r : Option ObjRef} {s t : State DetExt} (hp : aag.canRead p) (hd : aag.canRead d)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : FRecv p e d r s) (ht : FRecv p e d r t) (badge : Badge) :
    ReadsEquiv aag (fxStep s p e d badge) (fxStep t p e d badge) ∧ AffectsEquiv aag l (fxStep s p e d badge) (fxStep t p e d badge) := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have es : epAt s e = .recvEP (d :: q) := by simp only [epAt, hq]
  have et : epAt t e = .recvEP (d :: q') := by simp only [epAt, hq']
  have w : ReadsEquiv aag (deqStep s e d) (deqStep t e d) ∧ AffectsEquiv aag l (deqStep s e d) (deqStep t e d) :=
    write2_equiv hI hA e (NonArch.endpoint _) (NonArch.endpoint _) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hq, hq'] at c
      simp only [Option.some.injEq, KernelObject.endpoint.injEq] at c
      rw [es, et, c]
  obtain ⟨⟨-, hxs, -⟩, -⟩ := ffacts hs badge
  obtain ⟨⟨-, hxt, -⟩, -⟩ := ffacts ht badge
  exact (doIpcTransfer_fault_reads_respects_D aag l p d (some e) badge false hp hd _ _ w.1 w.2 hs.xfer.2 ht.xfer.2 _
    (by rw [hxs]; rfl) _ (by rw [hxt]; rfl)).2

/-- **A fault sent to a waiting receiver with no Reply object (handler cap without Grant / GrantReply) respects reads.** -/
theorem sendIpc_fault_plain_rr (aag : PASA L) (l : L) (p e d : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d) (block cd : Bool) (badge : Badge) :
    ReadsRespects aag l (FRecv p e d none) (sendIpc (Z := DetExt) block false badge false false cd p e : SMonad DetExt Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactStep (fxStep σ p e d badge) p d) (fun σ h => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨⟨-, -, ha, y, hy, hfy⟩, -⟩ := ffacts h badge
    obtain ⟨x4, hx4, -, hsc⟩ := ha.dest
    exact congrArg Prod.fst (sendIpc_fault_out block cd badge h rfl hy hfy hx4 hsc)
  · have w := fx_equiv hp hd hI hA hs ht badge
    obtain ⟨⟨-, -, ha, y, hy, -⟩, -⟩ := ffacts hs badge
    obtain ⟨⟨-, -, ha', y', hy', -⟩, -⟩ := ffacts ht badge
    obtain ⟨x, hx, -⟩ := ha.dest
    obtain ⟨x', hx', -⟩ := ha'.dest
    exact inactStep_equiv hs.xfer.1 w.1 w.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

/-- `FRecv` with a Reply object `r` that links `d` (the receiver of a `ReplyRecv`). -/
def FRecvL (p e d r : ObjRef) (σ : State DetExt) : Prop := FRecv p e d (some r) σ ∧ ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d

theorem lfacts {p e d r : ObjRef} {σ : State DetExt} (h : FRecvL p e d r σ) (badge : Badge) :
    NonDet.maybeM (replyUnlinkTcb (Z := DetExt) d) (some r) (fxStep σ p e d badge) = ({((), unlinkStep (fxStep σ p e d badge) d r)}, False) ∧
    (∃ y, (unlinkStep (fxStep σ p e d badge) d r).kheap p = some (.tcb y) ∧ y.tcbFault ≠ none) ∧
    (∃ x, (unlinkStep (fxStep σ p e d badge) d r).kheap d = some (.tcb x) ∧ x.tcbSchedContext = none) ∧
    ∃ x y, (fxStep σ p e d badge).kheap d = some (.tcb x) ∧ (fxStep σ p e d badge).kheap r = some (.reply y) ∧ r ≠ d := by
  obtain ⟨hf, y, hy, hback⟩ := h
  obtain ⟨⟨-, -, ha, ys, hys, hfs⟩, x1, hx1, -⟩ := ffacts hf badge
  obtain ⟨x2, hx2, ⟨pl, hst⟩, hsc⟩ := ha.dest
  obtain ⟨q, hq⟩ := hf.ep
  have pd := hf.xfer.1
  have rd : r ≠ d := fun c => by rw [c, hx1] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  have hr2 : (fxStep σ p e d badge).kheap r = some (.reply y) := (ha.rest r rd re).trans hy
  have rp : r ≠ p := fun c => by rw [c] at hr2; rw [hr2] at hys; simp at hys
  have er : replyAt (fxStep σ p e d badge) r = y := by simp only [replyAt, hr2]
  have et : tcbAt (fxStep σ p e d badge) d = x2 := by simp only [tcbAt, hx2]
  have k3 : (unlinkStep (fxStep σ p e d badge) d r).kheap = Function.update (Function.update (fxStep σ p e d badge).kheap r
      (some (.reply { y with replyTcb := none }))) d (some (.tcb { x2 with tcbState := .inactive })) := by
    unfold unlinkStep; rw [blockStep_kheap, er, et, updK_kheap]
  refine ⟨?_, ⟨ys, by rw [k3, Function.update_of_ne pd, Function.update_of_ne rp.symm]; exact hys, hfs⟩,
    ⟨{ x2 with tcbState := .inactive }, by rw [k3, Function.update_self], hsc⟩, x2, y, hx2, hr2, rd⟩
  · show replyUnlinkTcb (Z := DetExt) d r _ = _
    rw [replyUnlinkTcb_eqD hr2 hback hx2 hst, stsAct_unsched (ts := .inactive) (Or.inl rfl)]
    unfold unlinkStep
    rw [er, et]

theorem unlink_equiv_f {aag : PASA L} {l : L} {p e d r : ObjRef} {s t : State DetExt} (hp : aag.canRead p) (hd : aag.canRead d)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : FRecvL p e d r s) (ht : FRecvL p e d r t) (badge : Badge) :
    ReadsEquiv aag (unlinkStep (fxStep s p e d badge) d r) (unlinkStep (fxStep t p e d badge) d r) ∧
      AffectsEquiv aag l (unlinkStep (fxStep s p e d badge) d r) (unlinkStep (fxStep t p e d badge) d r) := by
  have w := fx_equiv hp hd hI hA hs.1 ht.1 badge
  obtain ⟨-, -, -, x, y, hx, hy, rd⟩ := lfacts hs badge
  obtain ⟨-, -, -, x', y', hx', hy', -⟩ := lfacts ht badge
  have wr := write2_equiv w.1 w.2 r (NonArch.reply { y with replyTcb := none }) (NonArch.reply { y' with replyTcb := none }) fun h => by
    have c := kheap_eq_of_obs w.1 w.2 h
    rw [hy, hy'] at c
    simp only [Option.some.injEq, KernelObject.reply.injEq] at c
    rw [c]
  have e1 : replyAt (fxStep s p e d badge) r = y := by simp only [replyAt, hy]
  have e2 : replyAt (fxStep t p e d badge) r = y' := by simp only [replyAt, hy']
  have e3 : tcbAt (fxStep s p e d badge) d = x := by simp only [tcbAt, hx]
  have e4 : tcbAt (fxStep t p e d badge) d = x' := by simp only [tcbAt, hx']
  unfold unlinkStep
  rw [e1, e2, e3, e4]
  exact blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm, hx]) (by rw [updK_kheap, Function.update_of_ne rd.symm, hx'])

/-- **A fault sent to a waiting receiver linked to a Reply object (handler cap without Grant / GrantReply) respects reads.** -/
theorem sendIpc_fault_linked_rr (aag : PASA L) (l : L) (p e d r : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d) (block cd : Bool) (badge : Badge) :
    ReadsRespects aag l (FRecvL p e d r) (sendIpc (Z := DetExt) block false badge false false cd p e : SMonad DetExt Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactStep (unlinkStep (fxStep σ p e d badge) d r) p d) (fun σ h => ?_) (fun s t hI hA hs ht => ?_)
  · obtain ⟨hul, ⟨y, hy, hfy⟩, ⟨x4, hx4, hsc⟩, -⟩ := lfacts h badge
    exact congrArg Prod.fst (sendIpc_fault_out block cd badge h.1 hul hy hfy hx4 hsc)
  · have u := unlink_equiv_f hp hd hI hA hs ht badge
    obtain ⟨-, ⟨y, hy, -⟩, ⟨x, hx, -⟩, -⟩ := lfacts hs badge
    obtain ⟨-, ⟨y', hy', -⟩, ⟨x', hx', -⟩, -⟩ := lfacts ht badge
    exact inactStep_equiv hs.1.xfer.1 u.1 u.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

theorem frecv_rep {p e d : ObjRef} {r r' : Option ObjRef} {σ σ' : State DetExt} (hs : FRecv p e d r σ) (ht : FRecv p e d r' σ')
    (hk : σ.kheap d = σ'.kheap d) : r = r' := by
  obtain ⟨-, x1, hx1, -, pl, hst⟩ := ffacts hs 0
  obtain ⟨-, x2, hx2, -, pl2, hst2⟩ := ffacts ht 0
  obtain rfl : x1 = x2 := KernelObject.tcb.inj (Option.some.inj (hx1.symm.trans (hk.trans hx2)))
  rw [hst] at hst2
  exact (ThreadState.blockedOnReceive.inj hst2).2.1

/-- The handler is an endpoint cap on `e` (readable) without Grant / GrantReply, and once the fault is written a receiver `d` (a peer of `e`, with or without a Reply object) heads `e`'s queue. -/
def FhWait (aag : PASA L) (t e : ObjRef) (f : Fault) (σ : State DetExt) : Prop :=
  aag.canRead e ∧ ∃ x b r d, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b r ∧ Rights.allowGrant ∉ r ∧
    Rights.allowGrantReply ∉ r ∧ (FRecv t e d none (updK σ t (.tcb { x with tcbFault := some f })) ∨ ∃ r', FRecvL t e d r' (updK σ t (.tcb { x with tcbFault := some f }))) ∧ EpPeer aag d e

/-- **`handleFault` to a waiting receiver (handler cap without Grant / GrantReply, receiver with or without a Reply object) respects reads.** -/
theorem handleFault_ep_wait_rr (aag : PASA L) (l : L) {t e : ObjRef} (hown : aag.objAbs t = aag.subject) (f : Fault) :
    ReadsRespects aag l (FhWait aag t e f) (handleFault (Z := DetExt) t f) := by
  intro s s' hI hA hs hs' z hz z' hz'
  obtain ⟨he, x, b, r, d, hk, hep, hg, hgr, hf, pe⟩ := hs
  obtain ⟨-, x', b', r', d', hk', hep', -, -, hf', -⟩ := hs'
  have ex : x' = x := by
    have := tcb_eq_owned aag l hI hA hown
    rw [hk, hk'] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  subst ex
  rw [hep] at hep'
  obtain ⟨-, rfl, rfl⟩ := Cap.endpointCap.inj hep'
  obtain ⟨y, hy, ey⟩ := handleFault_ep_mem hk hep f hz
  obtain ⟨y', hy', ey'⟩ := handleFault_ep_mem hk' hep f hz'
  have hI' := hI.write_same t (NonArch.tcb { x' with tcbFault := some f })
  have hA' := hA.write_same t (NonArch.tcb { x' with tcbFault := some f })
  have hq : ∃ q, (updK s t (.tcb { x' with tcbFault := some f })).kheap e = some (.endpoint (.recvEP (d :: q))) := hf.elim (·.ep) (fun ⟨_, h⟩ => h.1.ep)
  have hq' : ∃ q, (updK s' t (.tcb { x' with tcbFault := some f })).kheap e = some (.endpoint (.recvEP (d' :: q))) := hf'.elim (·.ep) (fun ⟨_, h⟩ => h.1.ep)
  obtain ⟨q, hq⟩ := hq
  obtain ⟨q', hq'⟩ := hq'
  obtain rfl : d = d' := recvhead_unique he hI' hA' hq hq'
  rw [decide_eq_false hg, decide_eq_false hgr] at hy hy'
  have hk := kheap_eq_of_obs hI' hA' (Or.inl (pe.read he) : aag.canRead d ∨ aag.canAffect l d)
  have H : ReadsEquiv aag y.2 y'.2 ∧ AffectsEquiv aag l y.2 y'.2 := by
    rcases hf with hf | ⟨r1, hf⟩ <;> rcases hf' with hf' | ⟨r2, hf'⟩
    · exact (sendIpc_fault_plain_rr aag l t e d (canRead_of_owned hown) (pe.read he) true (decide (x'.tcbSchedContext ≠ none)) b _ _ hI' hA' hf hf' y hy y' hy').2
    · cases frecv_rep hf hf'.1 hk
    · cases frecv_rep hf.1 hf' hk
    · obtain rfl : r1 = r2 := Option.some.inj (frecv_rep hf.1 hf'.1 hk)
      exact (sendIpc_fault_linked_rr aag l t e d r1 (canRead_of_owned hown) (pe.read he) true (decide (x'.tcbSchedContext ≠ none)) b _ _ hI' hA' hf hf' y hy y' hy').2
  rw [ey, ey']
  exact ⟨rfl, H⟩

end

end Fl4ProofsA64.P4
