/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the fault arm of the Reply invocation from a sender with an IPC buffer**
(`ConfIpcReplyX2` covered only a sender without one). `getMrs` reads the sender's buffer words `5 ..` as well as its registers
(`specMrs`), `handleFaultReply` writes the sanitised values into the caller, the fault is cleared and the caller becomes `restart` or
`inactive` (`xrfb_reply_fault_rr`). The buffer is readable, so both runs load the same words.

**[S]** (scope, as `ConfIpcReplyX2`): no scheduling context's stack holds `r`, the caller has no context and is not current, the sender is
not the caller. The buffer's words are aligned; the buffer does not wrap and is readable. The sender is readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcReplyX2
import Fl4Proofs.P4.ConfIpcXferX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif Fl4Proofs.P3.Ipc
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Loading aligned buffer words keeps the state. -/
theorem xrfb_mapM_load (sb : Word) : ∀ (xs : List Nat) (σ : State DetExt), (∀ x ∈ xs, (bufAddr sb x).toNat % 8 = 0) →
    NonDet.mapM (loadWordOffs (Z := DetExt) sb) xs σ =
      ({(xs.map fun k => loadWordAt σ.machineState.underlyingMemory (bufAddr sb k), σ)}, False)
  | [], σ, _ => by
    show (pure [] : NonDet (State DetExt) (List Word)) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, σ, h => by
    unfold NonDet.mapM
    rw [nd_bind_one' (loadWordOffs_eq σ sb x (h x (by simp))),
      nd_bind_one' (xrfb_mapM_load sb xs σ fun y hy => h y (by simp [hy]))]
    rfl

/-- `getMrs` with an aligned buffer: one outcome, the state kept. -/
theorem xrfb_getMrs {σ : State DetExt} {t sb : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hal : ∀ k, k < 128 → (bufAddr sb k).toNat % 8 = 0) (mi : MessageInfo) :
    getMrs (Z := DetExt) t (some sb) mi σ =
      ({(specMrs x.tcbArch.tcbContext.userRegs (some sb) σ.machineState.underlyingMemory (unat mi.miLength), σ)}, False) := by
  unfold getMrs
  rw [nd_bind_one (threadGet_eq _ hk), nd_pure_bind']
  dsimp only
  rw [nd_bind_one (xrfb_mapM_load sb _ σ fun k hk' => hal k (by
    simp [msg_registers, msgRegisters, msgMaxLength] at hk'; omega))]
  rw [nd_pure_apply']; rfl

/-- As `XrfHead`, from a sender whose IPC buffer is `sb`. -/
structure XrfbHead (p r d sb : ObjRef) (f : Fault) (σ : State DetExt) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = some f
  unbound : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies
  sender : ∃ xs, σ.kheap p = some (.tcb xs) ∧ ipcBufOf false xs = some sb
  aligned : ∀ k, k < 128 → (bufAddr sb k).toNat % 8 = 0
  pd : p ≠ d
  dcur : d ≠ σ.curThread

def xrfbNew (f : Fault) (sb : ObjRef) (xs xd : Tcb) (um : Word → Word8) : Tcb :=
  let mi := dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)
  let r := xrfTcb f xd mi.miLabel (specMrs xs.tcbArch.tcbContext.userRegs (some sb) um (unat mi.miLength))
  { r.2 with tcbFault := none, tcbState := if r.1 then .restart else .inactive }

def xrfbStep (σ : State DetExt) (p r d sb : ObjRef) (f : Fault) : State DetExt :=
  updK (xspUnlink σ d r) d
    (.tcb (xrfbNew f sb (xix_tcbD (xspUnlink σ d r) p) (xix_tcbD (xspUnlink σ d r) d) σ.machineState.underlyingMemory))

theorem xrfb_out {p r d sb : ObjRef} {f : Fault} {g : Bool} {σ : State DetExt} (h : XrfbHead p r d sb f σ) :
    doReplyTransfer (Z := DetExt) p r g σ = ({((), xrfbStep σ p r d sb f)}, False) := by
  obtain ⟨y, hy, hback⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  obtain ⟨xs, hkp, hbuf⟩ := h.sender
  have um0 : (xspUnlink σ d r).machineState.underlyingMemory = σ.machineState.underlyingMemory := by
    rw [xry_unlink_eq hy hx]
    unfold xbl_blockStep
    split_ifs <;> rfl
  have rd : r ≠ d := fun e => by rw [e, hx] at hy; cases hy
  have rp : r ≠ p := fun e => by rw [e, hkp] at hy; cases hy
  have d1 : (xspUnlink σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
    rw [xry_unlink_eq hy hx, xbl_blockStep_kheap, Function.update_self]
  have p1 : (xspUnlink σ d r).kheap p = some (.tcb xs) := by
    rw [xry_unlink_eq hy hx, xbl_blockStep_kheap, Function.update_of_ne h.pd, updK_kheap, Function.update_of_ne rp.symm]
    exact hkp
  have hcur := xry_unlink_cur σ d r
  have hrr : replyRemove (Z := DetExt) d r σ = ({((), xspUnlink σ d r)}, False) := by
    rw [xry_unlink_eq hy hx]
    exact xsc_replyRemove_none hy hback hx (Or.inl hst) (xry_scWithReply_none h.unbound)
  have g1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink σ d r) = ({(none, xspUnlink σ d r)}, False) := by
    rw [← hnsc]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xspUnlink σ d r) = ({(some f, xspUnlink σ d r)}, False) := by
    rw [← hf]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have nop : ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none (xspUnlink σ d r) = ({((), xspUnlink σ d r)}, False) := rfl
  have mi := getMessageInfo_eq p1
  have lb : lookupIpcBuffer (Z := DetExt) false p (xspUnlink σ d r) = ({(some sb, xspUnlink σ d r)}, False) := by
    rw [lookupIpcBuffer_eq p1, hbuf]
  have mrs : ∀ m : MessageInfo, getMrs (Z := DetExt) p (some sb) m (xspUnlink σ d r) =
      ({(specMrs xs.tcbArch.tcbContext.userRegs (some sb) σ.machineState.underlyingMemory (unat m.miLength), xspUnlink σ d r)},
        False) := fun m => by
    rw [← um0]
    exact xrfb_getMrs p1 h.aligned m
  generalize hm : dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register) = m
  generalize hV : specMrs xs.tcbArch.tcbContext.userRegs (some sb) σ.machineState.underlyingMemory (unat m.miLength) = V
  have hfr := xrf_handle_out (x := { x with tcbState := .inactive }) d1 f m.miLabel V
  generalize hR : xrfTcb f { x with tcbState := .inactive } m.miLabel V = R at hfr
  have rsc : R.2.tcbSchedContext = none := by rw [← hR, xrf_sc]; exact hnsc
  have k1 : (updK (xspUnlink σ d r) d (.tcb R.2)).kheap d = some (.tcb R.2) := by rw [updK_kheap, Function.update_self]
  have ts : threadSet (Z := DetExt) (fun tcb => { tcb with tcbFault := none }) d (updK (xspUnlink σ d r) d (.tcb R.2)) =
      ({((), updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none }))}, False) := by
    rw [threadSet_eq _ k1]
    unfold updK
    simp only [Function.update_idem]
  have k2 : (updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none })).kheap d = some (.tcb { R.2 with tcbFault := none }) := by
    rw [updK_kheap, Function.update_self]
  have sts : setThreadState (Z := DetExt) d (if R.1 then .restart else .inactive)
      (updK (xspUnlink σ d r) d (.tcb { R.2 with tcbFault := none })) = ({((), xrfbStep σ p r d sb f)}, False) := by
    rw [xsp_sts_unsched_eq k2 rsc]
    unfold xbl_blockStep
    rw [if_neg (fun c => h.dcur (c.1.trans hcur))]
    have e : xrfbStep σ p r d sb f = updK (xspUnlink σ d r) d (.tcb { { R.2 with tcbFault := none } with
        tcbState := if R.1 then .restart else .inactive }) := by
      unfold xrfbStep xrfbNew
      rw [xix_tcbD_eq p1, xix_tcbD_eq d1]
      simp only [hm, hV, hR]
    rw [e]
    unfold updK
    simp only [Function.update_idem]
  have k3 : (xrfbStep σ p r d sb f).kheap d = some (.tcb { { R.2 with tcbFault := none } with
      tcbState := if R.1 then .restart else .inactive }) := by
    unfold xrfbStep xrfbNew
    rw [updK_kheap, Function.update_self, xix_tcbD_eq p1, xix_tcbD_eq d1]
    simp only [hm, hV, hR]
  have g2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrfbStep σ p r d sb f) = ({(none, xrfbStep σ p r d sb f)}, False) := by
    rw [← rsc]; exact threadGet_eq (x := { { R.2 with tcbFault := none } with
      tcbState := if R.1 then .restart else .inactive }) _ k3
  have st2 := getThreadState_eq k3
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (xsc_assert rfl σ), nd_bind_one hrr, nd_bind_one g1, nd_bind_one nop, nd_bind_one ft]
  dsimp only
  rw [nd_bind_one mi, hm, nd_bind_one lb, nd_bind_one (mrs m), hV, nd_bind_one hfr, nd_bind_one ts, nd_bind_one sts,
    nd_bind_one g2, nd_bind_one st2]
  unfold NonDet.when
  rw [if_neg (fun c => c.1 rfl)]
  rfl

/-- **The fault arm of the Reply, from a sender with an IPC buffer, respects reads.** -/
theorem xrfb_reply_fault_rr (aag : PASX L) (l : L) (p r d sb : ObjRef) (f : Fault) (g : Bool) (hp : aag.canRead p)
    (hnw : sb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hrd : ∀ a ∈ ptrRange sb msgAlignBits, aag.canRead a) :
    ReadsRespectsX aag l (XrfbHead p r d sb f) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xrfbStep σ p r d sb f) (fun σ h => congrArg Prod.fst (xrfb_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨ys, hys, -⟩ := hs.reply
  obtain ⟨yt, hyt, -⟩ := ht.reply
  obtain ⟨xs, hxs, -⟩ := hs.caller
  obtain ⟨xt, hxt, -⟩ := ht.caller
  obtain ⟨ps, hps, -⟩ := hs.sender
  obtain ⟨pt, hpt, -⟩ := ht.sender
  have rds : r ≠ d := fun e => by have a := hys; rw [e, hxs] at a; cases a
  have rps : r ≠ p := fun e => by have a := hys; rw [e, hps] at a; cases a
  have rpt : r ≠ p := fun e => by have a := hyt; rw [e, hpt] at a; cases a
  have w := xbl_write2 hI hA r (a := .reply { ys with replyTcb := none }) (b := .reply { yt with replyTcb := none })
    trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hys, hyt] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have U : ReadsEquivX aag (xspUnlink s d r) (xspUnlink t d r) ∧ AffectsEquivX aag l (xspUnlink s d r) (xspUnlink t d r) := by
    rw [xry_unlink_eq hys hxs, xry_unlink_eq hyt hxt]
    exact xbl_blockStep_equiv w.1 w.2 .inactive (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxs)
      (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxt)
  have ps0 : (xspUnlink s d r).kheap p = some (.tcb ps) := by
    rw [xry_unlink_eq hys hxs, xbl_blockStep_kheap, Function.update_of_ne hs.pd, updK_kheap, Function.update_of_ne rps.symm]
    exact hps
  have pt0 : (xspUnlink t d r).kheap p = some (.tcb pt) := by
    rw [xry_unlink_eq hyt hxt, xbl_blockStep_kheap, Function.update_of_ne ht.pd, updK_kheap, Function.update_of_ne rpt.symm]
    exact hpt
  have ds0 : (xspUnlink s d r).kheap d = some (.tcb { xs with tcbState := .inactive }) := by
    rw [xry_unlink_eq hys hxs, xbl_blockStep_kheap, Function.update_self]
  have dt0 : (xspUnlink t d r).kheap d = some (.tcb { xt with tcbState := .inactive }) := by
    rw [xry_unlink_eq hyt hxt, xbl_blockStep_kheap, Function.update_self]
  have words : ∀ regs len, specMrs regs (some sb) s.machineState.underlyingMemory len =
      specMrs regs (some sb) t.machineState.underlyingMemory len := fun regs len => by
    unfold specMrs
    have e : (List.range' 5 116).map (fun k => loadWordAt s.machineState.underlyingMemory (bufAddr sb k)) =
        (List.range' 5 116).map (fun k => loadWordAt t.machineState.underlyingMemory (bufAddr sb k)) := by
      refine List.map_congr_left fun k hk => xib_loadWordAt_agree fun i hi => xix_mem_eq hI ?_
      have lt : k < 128 := by
        simp [List.mem_range'] at hk
        omega
      exact xib_bufWord_readable hnw hrd lt hi
    dsimp only
    rw [e]
  unfold xrfbStep
  refine xbl_write2 U.1 U.2 d
    (a := .tcb (xrfbNew f sb (xix_tcbD (xspUnlink s d r) p) (xix_tcbD (xspUnlink s d r) d) s.machineState.underlyingMemory))
    (b := .tcb (xrfbNew f sb (xix_tcbD (xspUnlink t d r) p) (xix_tcbD (xspUnlink t d r) d) t.machineState.underlyingMemory))
    trivial trivial fun h => ?_
  have ed := xix_tcb_eq U.1 U.2 h ds0 dt0
  have ep := xix_tcb_eq U.1 U.2 (Or.inl hp) ps0 pt0
  rw [xix_tcbD_eq ps0, xix_tcbD_eq pt0, xix_tcbD_eq ds0, xix_tcbD_eq dt0, ed, ep]
  unfold xrfbNew
  simp only [words]

end

end Fl4Proofs.P4
