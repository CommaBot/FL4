/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: a Call that donates its scheduling context** (A64 `ConfCallDonate`,
second half, without its `[S]` `NoSwitch` and non-sporadic premises): `sendIpc block true badge cg cgr true p e` with Grant or
GrantReply to a waiting receiver `d` linked to `r`, registers-only transfer; `xcd_sendIpc_calldon_rr`. `p`, `d` and the context
`sc` are readable; the context's reply stack may be non-empty (`XcdStackOk`); `d` is not the current thread; a pending
`switchThread` candidate and its context are readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendDonateX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xcd_bind_congr {S α β : Type} {m m' : NonDet S α} (k : α → NonDet S β) {s s' : S} (h : m s = m' s') :
    (m >>= k) s = (m' >>= k) s' := by
  simp only [nd_bind_apply', h]

/-- `XspCallHead`; the sender `p` owns the context `sc`; `d` is not the current thread. -/
structure XcdHead (aag : PASX L) (p e d r : ObjRef) (grant : Bool) (sc : ObjRef) (σ : State DetExt) : Prop
    extends XspCallHead p e d r grant σ where
  owns : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some p ∧ XcdStackOk r c σ
  dcur : d ≠ σ.curThread
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

/-- The state in which `reply_push` donates: Reply object linked to `p`, `p` blocked on it, `r` pushed on `sc`. -/
def xcdPre (σ : State DetExt) (p r sc : ObjRef) (c : SchedContext) (n : Nat) (xp : Tcb) (y : Reply) : State DetExt :=
  xcdBind (xbl_blockStep (updK σ r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r)) sc r c n
    { y with replyTcb := some p }

/-- The facts after the unlink, and what holds in the donating state. -/
structure XcdFacts (aag : PASX L) (p d r sc : ObjRef) (σ2 : State DetExt) (c : SchedContext) (n : Nat) (xp xd : Tcb)
    (y : Reply) : Prop where
  ksc : σ2.kheap sc = some (.schedContext c n)
  owner : c.scTcb = some p
  stack : XcdStackOk r c σ2
  kp : σ2.kheap p = some (.tcb xp)
  psc : xp.tcbSchedContext = some sc
  fault : xp.tcbFault = none
  kd : σ2.kheap d = some (.tcb xd)
  dsc : xd.tcbSchedContext = none
  kr : σ2.kheap r = some (.reply y)
  pd : p ≠ d
  swok : SwOkX aag σ2
  swsc : XsdSwSc aag σ2

theorem xcd_unlink_facts {aag : PASX L} {p e d r sc : ObjRef} {cg : Bool} {σ : State DetExt} (h : XcdHead aag p e d r cg sc σ)
    (badge : Badge) : d ≠ (xspUnlink (xspXfer σ p e d badge) d r).curThread ∧
      ∃ c n xp xd y, XcdFacts aag p d r sc (xspUnlink (xspXfer σ p e d badge) d r) c n xp xd y := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hcp, hs⟩ := h.ctx
  obtain ⟨pd, xs, xr, hks, hkr, hf, -⟩ := h.xfer
  obtain ⟨-, -, hx, ha⟩ := xsp_prefix_facts h.toXspRecvHead badge
  obtain ⟨x2, hx2, -, hsc2⟩ := ha.dest
  obtain ⟨x, y, hxd, hyr, rd⟩ := xsp_call_side h.toXspCallHead badge
  have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have de : d ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have sd : sc ≠ d := fun c => by rw [c, hkr] at hsc; cases hsc
  have se : sc ≠ e := fun c => by rw [c, hq] at hsc; cases hsc
  have hp1 : (xspXfer σ p e d badge).kheap p = some (.tcb xs) := (ha.rest p pd pe).trans hks
  have hsc1 : (xspXfer σ p e d badge).kheap sc = some (.schedContext c n) := (ha.rest sc sd se).trans hsc
  have rp : r ≠ p := fun c => by rw [c, hp1] at hyr; cases hyr
  have sr : sc ≠ r := fun c => by rw [c, hyr] at hsc1; cases hsc1
  have er : xspReplyD (xspXfer σ p e d badge) r = y := by simp only [xspReplyD, hyr]
  have et : xix_tcbD (xspXfer σ p e d badge) d = x2 := xix_tcbD_eq hx2
  have k3 : (xspUnlink (xspXfer σ p e d badge) d r).kheap =
      Function.update (Function.update (xspXfer σ p e d badge).kheap r (some (.reply { y with replyTcb := none }))) d
        (some (.tcb { x2 with tcbState := .inactive })) := by
    unfold xspUnlink; rw [xbl_blockStep_kheap, er, et, updK_kheap]
  have other : ∀ z, z ≠ d → z ≠ r → (xspUnlink (xspXfer σ p e d badge) d r).kheap z = (xspXfer σ p e d badge).kheap z :=
    fun z zd zr => by rw [k3, Function.update_of_ne zd, Function.update_of_ne zr]
  -- what the dequeue, the transfer and the unlink keep
  have f1 : XsdFr σ (xspDeq σ e d) := xsdFr_obj _ _ _ (fun _ h => by cases h)
  have kdq : (xspDeq σ e d).kheap d = some (.tcb xr) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne de]; exact hkr
  have kpq : (xspDeq σ e d).kheap p = some (.tcb xs) := by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne pe]; exact hks
  have f2 : XsdFr (xspDeq σ e d) (xspXfer σ p e d badge) := by
    unfold xspXfer
    rw [xix_tcbD_eq kdq, xix_tcbD_eq kpq]
    exact xsdFr_tcb kdq (xsp_xferTcb_keep xr xs badge).2.symm
  have f3 : XsdFr (xspXfer σ p e d badge) (xspUnlink (xspXfer σ p e d badge) d r) := by
    have a : XsdFr (xspXfer σ p e d badge) (updK (xspXfer σ p e d badge) r (.reply { y with replyTcb := none })) :=
      xsdFr_obj _ _ _ (fun _ h => by cases h)
    have b := xsdFr_block (σ := updK (xspXfer σ p e d badge) r (.reply { y with replyTcb := none })) (p := d) (x := x2)
      (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact hx2) .inactive
    unfold xspUnlink
    rw [er, et]
    exact a.trans b
  have fr := (f1.trans f2).trans f3
  refine ⟨by rw [fr.cur]; exact h.dcur, c, n, xs, { x2 with tcbState := .inactive }, { y with replyTcb := none },
    (other sc sd sr).trans hsc1, hcp, fun r0 rs h0 => ?_, (other p pd rp.symm).trans hp1, h.owns xs hks, hf,
    by rw [k3, Function.update_self], hsc2, by rw [k3, Function.update_of_ne rd, Function.update_self], pd,
    fr.swok h.swok, fr.swsc h.swsc⟩
  obtain ⟨r0r, y0, hy0⟩ := hs r0 rs h0
  have r0d : r0 ≠ d := fun e' => by rw [e', hkr] at hy0; cases hy0
  have r0e : r0 ≠ e := fun e' => by rw [e', hq] at hy0; cases hy0
  exact ⟨r0r, y0, by rw [other r0 r0d r0r, ha.rest r0 r0d r0e]; exact hy0⟩

/-- The donating state, and `reply_push` as the donation from it. -/
theorem xcd_pre_facts {aag : PASX L} {p d r sc : ObjRef} {σ2 : State DetExt} {c : SchedContext} {n : Nat} {xp xd : Tcb}
    {y : Reply} (h : XcdFacts aag p d r sc σ2 c n xp xd y) :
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

theorem xcd_sendIpc_eq {aag : PASX L} {p e d r sc : ObjRef} {cg cgr : Bool} {σ : State DetExt} (h : XcdHead aag p e d r cg sc σ)
    (hg : cg = true ∨ cgr = true) (block : Bool) (badge : Badge) {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (f : XcdFacts aag p d r sc (xspUnlink (xspXfer σ p e d badge) d r) c n xp xd y) :
    sendIpc (Z := DetExt) block true badge cg cgr true p e σ =
      xsdAfter sc d (xcdPre (xspUnlink (xspXfer σ p e d badge) d r) p r sc c n xp y) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨-, -, x1, -, hx1, -⟩, hx, -⟩ := xsp_prefix_facts h.toXspRecvHead badge
  obtain ⟨pl, hst⟩ := (h.dest x1 (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    have k := hx1; unfold xspDeq at k; rwa [updK_kheap, Function.update_of_ne de] at k)).1
  obtain ⟨hul, -, -⟩ := xsp_call_facts h.toXspCallHead badge
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by rw [← f.dsc]; exact threadGet_eq _ f.kd
  have fp : threadGet (Z := DetExt) Tcb.tcbFault p (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by rw [← f.fault]; exact threadGet_eq _ f.kp
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := DetExt) d r') (some r)
    (xspXfer σ p e d badge) = ({((), xspUnlink (xspXfer σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one fp]
  rw [if_pos (Or.inl trivial), if_pos ⟨hg, Option.some_ne_none r⟩]
  exact xcd_bind_congr _ (xcd_pre_facts f).1

/-- **A Call that donates its scheduling context to a waiting receiver respects reads.** -/
theorem xcd_sendIpc_calldon_rr (aag : PASX L) (l : L) (p e d r sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (block : Bool) (badge : Badge) (cg cgr : Bool) (hg : cg = true ∨ cgr = true) :
    ReadsRespectsX aag l (XcdHead aag p e d r cg sc) (sendIpc block true badge cg cgr true p e : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨fdc, c, n, xp, xd, z, f⟩ := xcd_unlink_facts hs badge
  obtain ⟨gdc, c', n', xp', xd', z', g⟩ := xcd_unlink_facts ht badge
  rw [xcd_sendIpc_eq hs hg block badge f] at hx
  rw [xcd_sendIpc_eq ht hg block badge g] at hy
  have u := xsp_unlink_equiv badge hI hA hp hs.toXspCallHead ht.toXspCallHead
  obtain ⟨-, s1, s2, s3, sfr, sst⟩ := xcd_pre_facts f
  obtain ⟨-, t1, t2, t3, tfr, tst⟩ := xcd_pre_facts g
  have pr : p ≠ r := fun h => by
    have a := f.kp.symm.trans ((congrArg (fun z => (xspUnlink (xspXfer s p e d badge) d r).kheap z) h).trans f.kr)
    cases a
  have exp : xp = xp' := xix_tcb_eq u.1 u.2 (Or.inl hp) f.kp g.kp
  subst exp
  have ec : c = c' ∧ n = n' := by
    have e := xix_kheap_eq u.1 u.2 (Or.inl hscr : aag.canRead sc ∨ aag.canAffect l sc)
    rw [f.ksc, g.ksc] at e
    simpa using e
  obtain ⟨rfl, rfl⟩ := ec
  have W1 := xbl_write2 u.1 u.2 r (a := .reply { z with replyTcb := some p }) (b := .reply { z' with replyTcb := some p })
    trivial trivial fun h => by
      have e := xix_kheap_eq u.1 u.2 h
      rw [f.kr, g.kr] at e
      simp only [Option.some.injEq, KernelObject.reply.injEq] at e
      rw [e]
  have W2 := xbl_blockStep_equiv (p := p) (x := xp) (y := xp) W1.1 W1.2 (.blockedOnReply r)
    (by rw [updK_kheap, Function.update_of_ne pr]; exact f.kp) (by rw [updK_kheap, Function.update_of_ne pr]; exact g.kp)
  have W3 := xcd_clear_equiv W2.1 W2.2 sst tst
  have W4 := xbl_write2 W3.1 W3.2 sc (a := .schedContext { c with scReplies := r :: c.scReplies } n)
    (b := .schedContext { c with scReplies := r :: c.scReplies } n) trivial trivial fun _ => rfl
  have W5 := xbl_write2 W4.1 W4.2 r (a := .reply { { z with replyTcb := some p } with replySc := some sc })
    (b := .reply { { z' with replyTcb := some p } with replySc := some sc }) trivial trivial fun _ => rfl
  have dc : d ≠ (xcdPre (xspUnlink (xspXfer s p e d badge) d r) p r sc c n xp z).curThread := by rw [sfr.cur]; exact fdc
  have dc' : d ≠ (xcdPre (xspUnlink (xspXfer t p e d badge) d r) p r sc c n xp z').curThread := by rw [tfr.cur]; exact gdc
  exact xsd_after_rr aag l W5.1 W5.2 (sfr.swok f.swok) (sfr.swsc f.swsc) (tfr.swok g.swok) (tfr.swsc g.swsc) hp hd hscr
    s1 t1 f.owner g.owner s2 t2 s3 t3 f.pd dc dc' hx hy

end

end Fl4Proofs.P4
