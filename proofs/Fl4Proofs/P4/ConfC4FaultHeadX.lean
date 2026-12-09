/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, F1: `handle_fault` with scheduling-context donation, the facts**: the head of the
fault to a waiting handler `d` (`XfwHead` without the "no scheduling context" limit on the faulting thread `t`: `t` owns `sc`, whose
reply stack is well-formed), and what holds after the dequeue, the fault transfer and the Reply unlink (`Xc4Facts`, the donating state
of `ConfIpcSendDonateX4` for a fault: `t` carries a fault, `d` has no context). Pure additions. [S]: `t` has a context and a
non-timeout fault, `d` is not the current thread, `SwOkX`/`XsdSwSc`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcFaultX3
import Fl4Proofs.P4.ConfIpcSendDonateX4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

structure Xc4Head (aag : PASX L) (t e d r : ObjRef) (b : Badge) (R : CapRights) (f : Fault) (sc : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbFaultHandler = .endpointCap e b R ∧ x.tcbSchedContext = some sc
  nt : ∀ tb, f ≠ .timeout tb
  ep : ∃ q, σ.kheap e = some (.endpoint (.recvEP (d :: q)))
  dest : ∃ x pl, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReceive e (some r) pl ∧ x.tcbSchedContext = none ∧
    ipcBufOf true x = none
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  td : t ≠ d
  grant : decide (Rights.allowGrant ∈ R) = true ∨ decide (Rights.allowGrantReply ∈ R) = true
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some t ∧ XcdStackOk r c σ
  dcur : d ≠ σ.curThread
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

structure Xc4F0 (σ : State DetExt) (t e d r : ObjRef) (b : Badge) (R : CapRights) (f : Fault) (sc : ObjRef) (x xd : Tcb)
    (pl : ReceiverPayload) (y : Reply) : Prop where
  hx : σ.kheap t = some (.tcb x)
  hh : x.tcbFaultHandler = .endpointCap e b R
  hsc : x.tcbSchedContext = some sc
  hst : xd.tcbState = .blockedOnReceive e (some r) pl
  hdsc : xd.tcbSchedContext = none
  hnb : ipcBufOf true xd = none
  hback : y.replyTcb = some d
  f1 : (xfwF σ t f).kheap t = some (.tcb { x with tcbFault := some f })
  t2 : (xspDeq (xfwF σ t f) e d).kheap t = some (.tcb { x with tcbFault := some f })
  d2 : (xspDeq (xfwF σ t f) e d).kheap d = some (.tcb xd)
  t3 : (xfwX σ t e d f b).kheap t = some (.tcb { x with tcbFault := some f })
  d3 : (xfwX σ t e d f b).kheap d = some (.tcb (xfxTcb xd { x with tcbFault := some f } f b))
  r3 : (xfwX σ t e d f b).kheap r = some (.reply y)
  te : t ≠ e
  de : d ≠ e
  rt : r ≠ t
  rd : r ≠ d
  re : r ≠ e

theorem xc4ft_facts0 {aag : PASX L} {t e d r sc : ObjRef} {b : Badge} {R : CapRights} {f : Fault} {σ : State DetExt}
    (h : Xc4Head aag t e d r b R f sc σ) : ∃ x xd pl y, Xc4F0 σ t e d r b R f sc x xd pl y := by
  obtain ⟨x, hx, hh, hsc⟩ := h.thread
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨xd, pl, hxd, hst, hdsc, hnb⟩ := h.dest
  obtain ⟨y, hy, hback⟩ := h.reply
  have te : t ≠ e := fun c => by rw [c, hq] at hx; cases hx
  have de : d ≠ e := fun c => by rw [c, hq] at hxd; cases hxd
  have rt : r ≠ t := fun c => by rw [c, hx] at hy; cases hy
  have rd : r ≠ d := fun c => by rw [c, hxd] at hy; cases hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; cases hy
  have f1 : (xfwF σ t f).kheap t = some (.tcb { x with tcbFault := some f }) := by
    unfold xfwF; rw [updK_kheap, Function.update_self, xix_tcbD_eq hx]
  have fo : ∀ z, z ≠ t → z ≠ e → (xspDeq (xfwF σ t f) e d).kheap z = σ.kheap z := fun z zt ze => by
    unfold xspDeq xfwF; rw [updK_kheap, Function.update_of_ne ze, updK_kheap, Function.update_of_ne zt]
  have t2 : (xspDeq (xfwF σ t f) e d).kheap t = some (.tcb { x with tcbFault := some f }) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne te]; exact f1
  have d2 : (xspDeq (xfwF σ t f) e d).kheap d = some (.tcb xd) := (fo d h.td.symm de).trans hxd
  have x3 : ∀ z, z ≠ d → (xfwX σ t e d f b).kheap z = (xspDeq (xfwF σ t f) e d).kheap z := fun z zd => by
    unfold xfwX xfxStep; rw [updK_kheap, Function.update_of_ne zd]
  refine ⟨x, xd, pl, y, ⟨hx, hh, hsc, hst, hdsc, hnb, hback, f1, t2, d2, (x3 t h.td).trans t2, ?_,
    (x3 r rd).trans ((fo r rt re).trans hy), te, de, rt, rd, re⟩⟩
  unfold xfwX xfxStep
  rw [updK_kheap, Function.update_self, xix_tcbD_eq d2, xix_tcbD_eq t2]

/-- The facts after the unlink, and what holds in the donating state. -/
structure Xc4Facts (aag : PASX L) (p d r sc : ObjRef) (σ2 : State DetExt) (c : SchedContext) (n : Nat) (xp xd : Tcb)
    (y : Reply) : Prop where
  ksc : σ2.kheap sc = some (.schedContext c n)
  owner : c.scTcb = some p
  stack : XcdStackOk r c σ2
  kp : σ2.kheap p = some (.tcb xp)
  psc : xp.tcbSchedContext = some sc
  kd : σ2.kheap d = some (.tcb xd)
  dsc : xd.tcbSchedContext = none
  kr : σ2.kheap r = some (.reply y)
  pd : p ≠ d
  swok : SwOkX aag σ2
  swsc : XsdSwSc aag σ2

/-- The donating state, and `reply_push` as the donation from it. -/
theorem xc4ft_pre_facts {aag : PASX L} {p d r sc : ObjRef} {σ2 : State DetExt} {c : SchedContext} {n : Nat} {xp xd : Tcb}
    {y : Reply} (h : Xc4Facts aag p d r sc σ2 c n xp xd y) :
    replyPush (Z := DetExt) p d r true σ2 = schedContextDonate sc d (xcdPre σ2 p r sc c n xp y) ∧
    (xcdPre σ2 p r sc c n xp y).kheap sc = some (.schedContext { c with scReplies := r :: c.scReplies } n) ∧
    (xcdPre σ2 p r sc c n xp y).kheap p = some (.tcb { xp with tcbState := .blockedOnReply r }) ∧
    (xcdPre σ2 p r sc c n xp y).kheap d = some (.tcb xd) ∧
    XsdFr σ2 (xcdPre σ2 p r sc c n xp y) ∧
    (∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p })) p xp
      (.blockedOnReply r)).kheap r0 = some (.reply y0)) := by
  have pr : p ≠ r := fun e => by have a := h.kp; rw [e, h.kr] at a; cases a
  have dr : d ≠ r := fun e => by have a := h.kd; rw [e, h.kr] at a; cases a
  have sp : sc ≠ p := fun e => by have a := h.ksc; rw [e, h.kp] at a; cases a
  have sd : sc ≠ d := fun e => by have a := h.ksc; rw [e, h.kd] at a; cases a
  have sr : sc ≠ r := fun e => by have a := h.ksc; rw [e, h.kr] at a; cases a
  have k : (updK σ2 r (.reply { y with replyTcb := some p })).kheap p = some (.tcb xp) := by
    rw [updK_kheap, Function.update_of_ne pr]; exact h.kp
  have k3 : (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r)).kheap =
      Function.update (Function.update σ2.kheap r (some (.reply { y with replyTcb := some p }))) p
        (some (.tcb { xp with tcbState := .blockedOnReply r })) := by rw [xbl_blockStep_kheap, updK_kheap]
  have stk : ∀ r0 rs, c.scReplies = r0 :: rs → r0 ≠ r ∧ ∃ y0, (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p }))
      p xp (.blockedOnReply r)).kheap r0 = some (.reply y0) := fun r0 rs h0 => by
    obtain ⟨r0r, y0, hy0⟩ := h.stack r0 rs h0
    have r0p : r0 ≠ p := fun e => by rw [e, h.kp] at hy0; cases hy0
    exact ⟨r0r, y0, by rw [k3, Function.update_of_ne r0p, Function.update_of_ne r0r]; exact hy0⟩
  have s3 : (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r)).kheap sc =
      some (.schedContext c n) := by rw [k3, Function.update_of_ne sp, Function.update_of_ne sr]; exact h.ksc
  have r3 : (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r)).kheap r =
      some (.reply { y with replyTcb := some p }) := by rw [k3, Function.update_of_ne pr.symm, Function.update_self]
  have notOld : ∀ z o, σ2.kheap z = some o → (∀ y', o ≠ .reply y') → ∀ r0 rs, c.scReplies = r0 :: rs → z ≠ r0 :=
    fun z o hz no r0 rs h0 e => by
      obtain ⟨-, y0, hy0⟩ := h.stack r0 rs h0
      rw [← e, hz] at hy0
      exact no y0 (Option.some.inj hy0)
  have k4 : ∀ z, z ≠ r → z ≠ sc → (∀ r0 rs, c.scReplies = r0 :: rs → z ≠ r0) → (xcdPre σ2 p r sc c n xp y).kheap z =
      (xbl_blockStep (updK σ2 r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r)).kheap z :=
    fun z zr zs zo => by
      unfold xcdPre xcdBind
      rw [updK_kheap, Function.update_of_ne zr, updK_kheap, Function.update_of_ne zs, xcdClear_kheap zo]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r0 rs h0 => (stk r0 rs h0).2⟩
  · have g1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext p σ2 = ({(some sc, σ2)}, False) := by
      rw [← h.psc]; exact threadGet_eq _ h.kp
    have g2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ2 = ({(none, σ2)}, False) := by
      rw [← h.dsc]; exact threadGet_eq _ h.kd
    unfold replyPush
    rw [nd_bind_one g1, nd_bind_one g2, nd_bind_one (xsc_setReplyObjRef h.kr replyTcbUpdate (some p)),
      nd_bind_one (xbl_setThreadState_block_eq (ts := .blockedOnReply r)
        (show (updK σ2 r (.reply (replyTcbUpdate (fun _ => some p) y))).kheap p = some (.tcb xp) from k) rfl)]
    unfold NonDet.when
    rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩]
    exact nd_bind_one (xcd_bindScReply_eq s3 stk r3) _
  · unfold xcdPre xcdBind
    rw [updK_kheap, Function.update_of_ne sr, updK_kheap, Function.update_self]
  · rw [k4 p pr sp.symm (notOld p _ h.kp (fun _ h => by cases h)), k3, Function.update_self]
  · rw [k4 d dr sd.symm (notOld d _ h.kd (fun _ h => by cases h)), k3, Function.update_of_ne h.pd.symm,
      Function.update_of_ne dr]
    exact h.kd
  · have a : XsdFr σ2 (updK σ2 r (.reply { y with replyTcb := some p })) := xsdFr_obj _ _ _ (fun _ h => by cases h)
    exact (a.trans (xsdFr_block k _)).trans (xsdFr_bind _ _ _ _ _ _)


theorem xc4ft_facts {aag : PASX L} {t e d r sc : ObjRef} {b : Badge} {R : CapRights} {f : Fault} {σ : State DetExt}
    (h : Xc4Head aag t e d r b R f sc σ) :
    ∃ x xd pl y c n, Xc4F0 σ t e d r b R f sc x xd pl y ∧
      d ≠ (xspUnlink (xfwX σ t e d f b) d r).curThread ∧
      Xc4Facts aag t d r sc (xspUnlink (xfwX σ t e d f b) d r) c n { x with tcbFault := some f }
        { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive } { y with replyTcb := none } := by
  obtain ⟨x, xd, pl, y, F⟩ := xc4ft_facts0 h
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hks, hcp, hs⟩ := h.ctx
  have un : xspUnlink (xfwX σ t e d f b) d r = xbl_blockStep (updK (xfwX σ t e d f b) r (.reply { y with replyTcb := none })) d
      (xfxTcb xd { x with tcbFault := some f } f b) .inactive := xry_unlink_eq F.r3 F.d3
  have k : (xspUnlink (xfwX σ t e d f b) d r).kheap = Function.update (Function.update (xfwX σ t e d f b).kheap r
      (some (.reply { y with replyTcb := none }))) d (some (.tcb { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive })) := by
    rw [un, xbl_blockStep_kheap, updK_kheap]
  have fo : ∀ z, z ≠ t → z ≠ e → z ≠ d → (xfwX σ t e d f b).kheap z = σ.kheap z := fun z zt ze zd => by
    unfold xfwX xfxStep xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne zd, updK_kheap, Function.update_of_ne ze, updK_kheap, Function.update_of_ne zt]
  have other : ∀ z, z ≠ t → z ≠ e → z ≠ d → z ≠ r → (xspUnlink (xfwX σ t e d f b) d r).kheap z = σ.kheap z :=
    fun z zt ze zd zr => by rw [k, Function.update_of_ne zd, Function.update_of_ne zr]; exact fo z zt ze zd
  have st : sc ≠ t := fun c' => by rw [c', F.hx] at hks; cases hks
  have se : sc ≠ e := fun c' => by rw [c', hq] at hks; cases hks
  obtain ⟨xd0, -, hxd0, -⟩ := h.dest
  obtain ⟨y0, hy0, -⟩ := h.reply
  have sd : sc ≠ d := fun c' => by rw [c', hxd0] at hks; cases hks
  have sr : sc ≠ r := fun c' => by rw [c', hy0] at hks; cases hks
  have k4 : (xspUnlink (xfwX σ t e d f b) d r).kheap t = some (.tcb { x with tcbFault := some f }) := by
    rw [k, Function.update_of_ne h.td, Function.update_of_ne F.rt.symm]; exact F.t3
  have k5 : (xspUnlink (xfwX σ t e d f b) d r).kheap d =
      some (.tcb { xfxTcb xd { x with tcbFault := some f } f b with tcbState := .inactive }) := by rw [k, Function.update_self]
  have k6 : (xspUnlink (xfwX σ t e d f b) d r).kheap r = some (.reply { y with replyTcb := none }) := by
    rw [k, Function.update_of_ne F.rd, Function.update_self]
  have fF : XsdFr σ (xfwF σ t f) := by
    unfold xfwF; rw [xix_tcbD_eq F.hx]; exact xsdFr_tcb F.hx rfl
  have fD : XsdFr (xfwF σ t f) (xspDeq (xfwF σ t f) e d) := xsdFr_obj _ _ _ (fun _ h => by cases h)
  have fX : XsdFr (xspDeq (xfwF σ t f) e d) (xfwX σ t e d f b) := by
    unfold xfwX xfxStep; rw [xix_tcbD_eq F.d2, xix_tcbD_eq F.t2]; exact xsdFr_tcb F.d2 rfl
  have fU : XsdFr (xfwX σ t e d f b) (xspUnlink (xfwX σ t e d f b) d r) := by
    have a : XsdFr (xfwX σ t e d f b) (updK (xfwX σ t e d f b) r (.reply { y with replyTcb := none })) :=
      xsdFr_obj _ _ _ (fun _ h => by cases h)
    have b' := xsdFr_block (σ := updK (xfwX σ t e d f b) r (.reply { y with replyTcb := none })) (p := d)
      (x := xfxTcb xd { x with tcbFault := some f } f b) (by rw [updK_kheap, Function.update_of_ne F.rd.symm]; exact F.d3) .inactive
    rw [un]; exact a.trans b'
  have fr := (fF.trans fD).trans (fX.trans fU)
  refine ⟨x, xd, pl, y, c, n, F, by rw [fr.cur]; exact h.dcur, ?_⟩
  exact { ksc := (other sc st se sd sr).trans hks, owner := hcp
          stack := fun r0 rs h0 => by
            obtain ⟨r0r, y1, hy1⟩ := hs r0 rs h0
            have r0t : r0 ≠ t := fun e' => by rw [e', F.hx] at hy1; cases hy1
            have r0d : r0 ≠ d := fun e' => by rw [e', hxd0] at hy1; cases hy1
            have r0e : r0 ≠ e := fun e' => by rw [e', hq] at hy1; cases hy1
            exact ⟨r0r, y1, by rw [other r0 r0t r0e r0d r0r]; exact hy1⟩
          kp := k4, psc := F.hsc, kd := k5, dsc := F.hdsc, kr := k6, pd := h.td
          swok := fr.swok h.swok, swsc := fr.swsc h.swsc }

end

end Fl4Proofs.P4
