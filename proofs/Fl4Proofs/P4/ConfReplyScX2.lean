/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: a Reply that returns a scheduling context, the fault arm** (l4v
`do_reply_transfer_reads_respects`, `handle_fault_reply` branch): the context returns to the caller, the sender's message
writes the sanitised registers, the fault is cleared, the caller becomes `restart` or `inactive`, and the tail of
`ConfReplyScX1` runs.

[S]: `XfrPre`; on the outcomes of the earlier steps of one run (`XrscFault`): the returned context is readable, the sender has
**no IPC buffer**, the caller is not current, and `XrscTail`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfReplyScX1
import Fl4Proofs.P4.ConfIpcReplyX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The fault-reply steps from a state, then `k`. -/
theorem xrsc_fault_steps {σ : State DetExt} {p d : ObjRef} {f : Fault} {xs xd : Tcb} (hp : σ.kheap p = some (.tcb xs))
    (hd : σ.kheap d = some (.tcb xd)) (hbuf : ipcBufOf false xs = none) (dc : d ≠ σ.curThread) (k : SMonad DetExt Unit) :
    (do
      let mi ← getMessageInfo p
      let buf ← lookupIpcBuffer false p
      let mrs ← getMrs p buf mi
      let restart ← handleFaultReply f d mi.miLabel mrs
      threadSet (fun tcb => { tcb with tcbFault := none }) d
      setThreadState d (if restart then .restart else .inactive)
      k : SMonad DetExt Unit) σ = k (updK σ d (.tcb (xrfNew f xs xd (fun _ => 0)))) := by
  have mi := getMessageInfo_eq hp
  have lb : lookupIpcBuffer (Z := DetExt) false p σ = ({(none, σ)}, False) := by
    rw [lookupIpcBuffer_eq hp, hbuf]
  have mrs : ∀ m : MessageInfo, getMrs (Z := DetExt) p none m σ =
      ({(specMrs xs.tcbArch.tcbContext.userRegs none (fun _ => 0) (unat m.miLength), σ)}, False) := by
    intro m
    unfold getMrs
    rw [nd_bind_one (threadGet_eq _ hp), nd_pure_bind']
    dsimp only
    rw [nd_pure_bind', nd_pure_apply']
    rfl
  generalize hm : dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register) = m
  generalize hV : specMrs xs.tcbArch.tcbContext.userRegs none (fun _ => 0) (unat m.miLength) = V
  have hfr := xrf_handle_out hd f m.miLabel V
  generalize hR : xrfTcb f xd m.miLabel V = R at hfr
  have k1 : (updK σ d (.tcb R.2)).kheap d = some (.tcb R.2) := by rw [updK_kheap, Function.update_self]
  have ts : threadSet (Z := DetExt) (fun tcb => { tcb with tcbFault := none }) d (updK σ d (.tcb R.2)) =
      ({((), updK σ d (.tcb { R.2 with tcbFault := none }))}, False) := by
    rw [threadSet_eq _ k1]
    unfold updK
    simp only [Function.update_idem]
  have k2 : (updK σ d (.tcb { R.2 with tcbFault := none })).kheap d = some (.tcb { R.2 with tcbFault := none }) := by
    rw [updK_kheap, Function.update_self]
  have e : xrfNew f xs xd (fun _ => 0) = { { R.2 with tcbFault := none } with tcbState := if R.1 then .restart else .inactive } := by
    unfold xrfNew
    simp only [hm, hV, hR]
  have sts : setThreadState (Z := DetExt) d (if R.1 then .restart else .inactive) (updK σ d (.tcb { R.2 with tcbFault := none })) =
      ({((), updK σ d (.tcb (xrfNew f xs xd (fun _ => 0))))}, False) := by
    rw [setThreadState_eq _ k2]
    unfold stsAct
    rw [if_neg (fun c => dc c.1), e]
    unfold updK
    simp only [Function.update_idem]
  rw [nd_bind_one mi, hm, nd_bind_one lb, nd_bind_one (mrs m), hV, nd_bind_one hfr, nd_bind_one ts, nd_bind_one sts]

/-- [S] A Reply that returns a context to a caller with the fault `f`. -/
structure XrscFault (aag : PASX L) (l : L) (p r d : ObjRef) (f : Fault) (σ : State DetExt) : Prop where
  pas : PasRefined aag σ
  pre : XfrPre aag d r σ
  mid : ∀ a ∈ ((replyRemove d r : SMonad DetExt Unit) σ).1, ∃ x, a.2.kheap d = some (.tcb x) ∧
    (∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∧
    ∀ b ∈ ((ifSporadicCurScTestRefillUnblockCheck x.tcbSchedContext : SMonad DetExt Unit) a.2).1,
      ∃ xs xd, b.2.kheap p = some (.tcb xs) ∧ b.2.kheap d = some (.tcb xd) ∧ xd.tcbFault = some f ∧
        ipcBufOf false xs = none ∧ d ≠ b.2.curThread ∧
        XrscTail aag l d (updK b.2 d (.tcb (xrfNew f xs xd (fun _ => 0))))

/-- **A fault Reply that returns a scheduling context respects reads.** -/
theorem xrsc_reply_fault_rr (aag : PASX L) (l : L) (p r d : ObjRef) (f : Fault) (g : Bool) (hp : aag.canRead p)
    (hd : aag.canRead d) : ReadsRespectsX aag l (XrscFault aag l p r d f) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨xs, ys, kd, hst, kr, hb, -⟩ := hs.pre
  obtain ⟨xt, yt, kd', hst', kr', hb', -⟩ := ht.pre
  unfold doReplyTransfer at hx hy
  rw [nd_bind_one (getReplyTcb_eq kr), hb] at hx
  rw [nd_bind_one (getReplyTcb_eq kr'), hb'] at hy
  simp only [NonDet.maybeM] at hx hy
  rw [nd_bind_one (getThreadState_eq kd), hst] at hx
  rw [nd_bind_one (getThreadState_eq kd'), hst'] at hy
  dsimp only at hx hy
  rw [nd_bind_one (xsc_assert rfl s)] at hx
  rw [nd_bind_one (xsc_assert rfl t)] at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨a', ha', g1⟩ := bind_mem hy
  obtain ⟨-, I1, A1⟩ := xfr_replyRemove_rr aag l d r hd s t hI hA ⟨hs.pas, hs.pre⟩ ⟨ht.pas, ht.pre⟩ a ha a' ha'
  obtain ⟨x1, k1, sc1, m1⟩ := hs.mid a ha
  obtain ⟨x1', k1', -, m1'⟩ := ht.mid a' ha'
  obtain rfl : x1 = x1' := xix_tcb_eq I1 A1 (Or.inl hd) k1 k1'
  rw [nd_bind_one (xsc_getTcbObjRef k1 _)] at h1
  rw [nd_bind_one (xsc_getTcbObjRef k1' _)] at g1
  obtain ⟨b, hbm, h2⟩ := bind_mem h1
  obtain ⟨b', hbm', g2⟩ := bind_mem g1
  obtain ⟨I2, A2⟩ := xru_ifCond_rr aag l I1 A1 x1.tcbSchedContext sc1 _ _ hbm hbm'
  obtain ⟨ps, pd, kp, kdd, ff, buf, dc, T⟩ := m1 b hbm
  obtain ⟨ps', pd', kp', kdd', ff', buf', dc', T'⟩ := m1' b' hbm'
  obtain rfl : ps = ps' := xix_tcb_eq I2 A2 (Or.inl hp) kp kp'
  obtain rfl : pd = pd' := xix_tcb_eq I2 A2 (Or.inl hd) kdd kdd'
  rw [nd_bind_one (threadGet_eq Tcb.tcbFault kdd), ff] at h2
  rw [nd_bind_one (threadGet_eq Tcb.tcbFault kdd'), ff'] at g2
  dsimp only at h2 g2
  have h3 : x ∈ ((do
      let mi ← getMessageInfo p
      let buf ← lookupIpcBuffer false p
      let mrs ← getMrs p buf mi
      let restart ← handleFaultReply f d mi.miLabel mrs
      threadSet (fun tcb => { tcb with tcbFault := none }) d
      setThreadState d (if restart then .restart else .inactive)
      xrscTail d (some f) : SMonad DetExt Unit) b.2).1 := h2
  have g3 : y ∈ ((do
      let mi ← getMessageInfo p
      let buf ← lookupIpcBuffer false p
      let mrs ← getMrs p buf mi
      let restart ← handleFaultReply f d mi.miLabel mrs
      threadSet (fun tcb => { tcb with tcbFault := none }) d
      setThreadState d (if restart then .restart else .inactive)
      xrscTail d (some f) : SMonad DetExt Unit) b'.2).1 := g2
  rw [xrsc_fault_steps kp kdd buf dc] at h3
  rw [xrsc_fault_steps kp' kdd' buf' dc'] at g3
  have W := xbl_write2 I2 A2 d (a := .tcb (xrfNew f ps pd (fun _ => 0))) (b := .tcb (xrfNew f ps pd (fun _ => 0)))
    trivial trivial (fun _ => rfl)
  exact xrsc_tail_rr aag l W.1 W.2 hd (some f) T T' h3 g3

end

end Fl4Proofs.P4
