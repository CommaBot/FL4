/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, the IPC witness gate** (non-vacuity of I2 and I3 on the two-label policy `wAagSX`).

`σXp q`: the witness world `σX q` of `ConfWitWorldX` plus a second thread `xwi_t3` and an endpoint `xwi_ep`, both of the subject's label `lo`
(the hidden thread's priority `q` is the only difference between runs). In the two runs: `PolicyWfNI wAagSX`; the pair satisfies `xwe_Joint`
(`PasRefined` on both sides, the equivalences, `s ≠ t`); the register transfer `doIpcTransfer xwi_t1 none _ false xwi_t3` meets `xix_RegsPre`, has the
one outcome `updK σ xwi_t3 (xferTcb ..)` and the blocking send `sendIpcBlocked xwi_t1 xwi_ep ..` meets `xbl_EpWaitPre`, has the one outcome
`xbl_waitStep ..`; every outcome is `PasRefined`, and the two outcomes of each differ. No [J]/[P]/[W], no premise.
-/
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P4.ConfIpcXferX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwi_t3 : ObjRef := 0xA10000#64
def xwi_ep : ObjRef := 0xA20000#64

def xwi_extra : List (ObjRef × KernelObject) :=
  [(xwi_t3, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)), (xwi_ep, .endpoint .idleEP)]

def σXp (q : Priority) : State DetExt := xww_state (xww_objs q ++ xwi_extra)

theorem xwi_lo3 : wAagSX.objAbs xwi_t3 = ExL.lo := xwp_lo (by decide)
theorem xwi_loE : wAagSX.objAbs xwi_ep = ExL.lo := xwp_lo (by decide)

theorem xwi_ok (q : Priority) : ∀ x ∈ xww_objs q ++ xwi_extra, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact xww_objsOk q x h
  · simp only [xwi_extra, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have n1 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
      have s1 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
      simp [xww_ObjL, xww_Clean, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, xwi_lo3, n1, s1]
    · exact ⟨trivial, trivial⟩

theorem xwi_k1 (q : Priority) : (σXp q).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xwi_k2 (q : Priority) : (σXp q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := rfl
theorem xwi_k3 (q : Priority) : (σXp q).kheap xwi_t3 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := rfl
theorem xwi_kE (q : Priority) : (σXp q).kheap xwi_ep = some (.endpoint .idleEP) := rfl

theorem xwi_refined (q : Priority) : PasRefined wAagSX (σXp q) := xww_pasRefined (xww_local _ (xwi_ok q))

theorem xwi_ne {q q' : Priority} (h : q ≠ q') : σXp q ≠ σXp q' := fun e => by
  have := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [xwi_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
  exact h (congrArg Tcb.tcbPriority this)

theorem xwi_joint {q q' : Priority} (h : q ≠ q') : xwe_Joint (σXp q) (σXp q') :=
  xwe_joint (fun p hp => xwe_lookup q q' xwi_extra p hp) (xwi_refined q) (xwi_refined q') (xwi_ne h)

/-! ### Outcomes stay refined -/

theorem xwi_pas (objs : List (ObjRef × KernelObject)) (ho : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2)
    {σ' : State DetExt} (hc : σ'.cdt = (xww_state (Z := DetExt) objs).cdt)
    (hi : σ'.interruptIrqNode = (xww_state (Z := DetExt) objs).interruptIrqNode)
    (ha : σ'.archState = (xww_state (Z := DetExt) objs).archState)
    (hk : ∀ p ko, σ'.kheap p = some ko → xww_ObjL wAagSX p ko ∧ xww_Clean ko) : PasRefined wAagSX σ' := by
  refine xww_pasRefined
    { wf := xwp_wf, refl := fun _ _ => rfl,
      irqN := fun i => (by
        rw [hi]
        exact show wAagSX.objAbs xww_irqN = ExL.lo from xwp_lo (by decide)),
      obj := fun p ko h => (hk p ko h).1, cap := fun sl c h => ?_,
      cdt := fun s s' h => (by rw [hc] at h; cases h),
      pool := fun _ _ h => (by rw [ha] at h; cases h), vs := fun p x h => ?_ }
  · unfold capsOfState at h
    split at h
    · rename_i ko hk'
      obtain rfl := xww_cleanCap (hk _ _ hk').2 h
      constructor <;> simp [objRefsAc, objRefs, untypedRange, capIrqsControlled]
    · cases h
  · obtain ⟨_, r, -, -⟩ := h
    have none : ∀ q, ¬ VsReach σ' q := fun q r => by
      induction r with
      | pool _ _ _ h _ => rw [ha] at h; cases h
      | root _ _ _ _ _ _ ih => exact ih
      | child _ _ _ _ _ _ ih => exact ih
    exact absurd r (none p)

theorem xwi_hk1 (objs : List (ObjRef × KernelObject)) (ho : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2)
    (a : ObjRef) (oa : KernelObject) (ha : xww_ObjL wAagSX a oa ∧ xww_Clean oa) :
    ∀ p ko, Function.update (xww_state (Z := DetExt) objs).kheap a (some oa) p = some ko → xww_ObjL wAagSX p ko ∧ xww_Clean ko := by
  intro p ko h
  by_cases e : p = a
  · subst e; rw [Function.update_self] at h; cases h; exact ha
  · rw [Function.update_of_ne e] at h; exact ho _ (xww_mem h)

theorem xwi_hk2 (objs : List (ObjRef × KernelObject)) (ho : ∀ x ∈ objs, xww_ObjL wAagSX x.1 x.2 ∧ xww_Clean x.2)
    (a b : ObjRef) (oa ob : KernelObject) (ha : xww_ObjL wAagSX a oa ∧ xww_Clean oa) (hb : xww_ObjL wAagSX b ob ∧ xww_Clean ob) :
    ∀ p ko, Function.update (Function.update (xww_state (Z := DetExt) objs).kheap a (some oa)) b (some ob) p = some ko →
      xww_ObjL wAagSX p ko ∧ xww_Clean ko := by
  intro p ko h
  by_cases e : p = b
  · subst e; rw [Function.update_self] at h; cases h; exact hb
  · rw [Function.update_of_ne e] at h; exact xwi_hk1 objs ho a oa ha p ko h

/-! ### The register transfer -/

theorem xwi_xfer_shape (xr xs : Tcb) (b : Badge) : ∃ A, xferTcb xr xs b = { xr with tcbArch := A } := by
  obtain ⟨A, hA⟩ : ∃ A, copyRegsTcb xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miLength)) =
      { xr with tcbArch := A } := ⟨_, copyRegsTcb_other _ _ _⟩
  unfold xferTcb
  simp only [setReg, hA]
  exact ⟨_, rfl⟩

theorem xwi_regsPre (q : Priority) : xix_RegsPre xwp_t1 xwi_t3 false (σXp q) :=
  ⟨(by decide : xwp_t1 ≠ xwi_t3), _, _, xwi_k1 q, xwi_k3 q, rfl, rfl, Or.inl rfl⟩

theorem xwi_transfer {q q' : Priority} (h : q ≠ q') (badge : Badge) :
    xwe_Joint (σXp q) (σXp q') ∧ xix_RegsPre xwp_t1 xwi_t3 false (σXp q) ∧ xix_RegsPre xwp_t1 xwi_t3 false (σXp q') ∧
    ∃ a b : State DetExt, doIpcTransfer (Z := DetExt) xwp_t1 none badge false xwi_t3 (σXp q) = ({((), a)}, False) ∧
      doIpcTransfer (Z := DetExt) xwp_t1 none badge false xwi_t3 (σXp q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b := by
  have out : ∀ r : Priority, ∃ a : State DetExt, doIpcTransfer (Z := DetExt) xwp_t1 none badge false xwi_t3 (σXp r) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXp r).kheap xwp_t2 := by
    intro r
    obtain ⟨xs, xr, hks, hkr, he⟩ := xix_regs_eq (σ := σXp r) none badge false (xwi_regsPre r)
    refine ⟨_, he, ?_, ?_⟩
    · have hx : xr = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := by
        rw [xwi_k3 r] at hkr; simpa using hkr.symm
      obtain ⟨A, hA⟩ := xwi_xfer_shape xr xs badge
      have o3 := xwi_ok r (xwi_t3, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) (by simp [xwi_extra])
      refine xwi_pas _ (xwi_ok r) rfl rfl rfl (xwi_hk1 _ (xwi_ok r) xwi_t3 _ ?_)
      rw [hA, hx]; exact o3
    · rw [updK_kheap]
      exact Function.update_of_ne (by decide : xwp_t2 ≠ xwi_t3) _ _
  obtain ⟨a, ha, pa, ta⟩ := out q
  obtain ⟨b, hb, pb, tb⟩ := out q'
  refine ⟨xwi_joint h, xwi_regsPre q, xwi_regsPre q', a, b, ha, hb, pa, pb, fun e => ?_⟩
  have := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [ta, tb, xwi_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
  exact h (congrArg Tcb.tcbPriority this)

/-! ### The blocking send -/

theorem xwi_waitPre (q : Priority) : xbl_EpWaitPre wAagSX xwp_t1 xwi_ep (σXp q) where
  thread := ⟨_, xwi_k1 q⟩
  peer := ⟨.syncSend, Or.inl rfl, by
    show (wAagSX.objAbs xwp_t1, Auth.syncSend, wAagSX.objAbs xwi_ep) ∈ xwp_gD
    rw [xwi_loE, xwp_lo (by decide : xwp_t1 ∉ xwp_hiObjs)]; rfl⟩
  ep := ⟨.idleEP, xwi_kE q, fun y hy => by cases hy⟩

theorem xwi_bs (σ : State DetExt) (t : ObjRef) (x : Tcb) (ts : ThreadState) :
    (xbl_blockStep σ t x ts).cdt = σ.cdt ∧ (xbl_blockStep σ t x ts).interruptIrqNode = σ.interruptIrqNode ∧
      (xbl_blockStep σ t x ts).archState = σ.archState := by
  unfold xbl_blockStep; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem xwi_block {q q' : Priority} (h : q ≠ q') (badge : Badge) :
    xbl_EpWaitPre wAagSX xwp_t1 xwi_ep (σXp q) ∧ xbl_EpWaitPre wAagSX xwp_t1 xwi_ep (σXp q') ∧
    ∃ a b : State DetExt, sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp q) = ({((), a)}, False) ∧
      sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b := by
  let ts : ThreadState := .blockedOnSend xwi_ep
    { senderBadge := badge, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := false }
  have out : ∀ r : Priority, ∃ a : State DetExt, sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp r) = ({((), a)}, False) ∧
      PasRefined wAagSX a ∧ a.kheap xwp_t2 = (σXp r).kheap xwp_t2 := by
    intro r
    have he : sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp r) =
        ({((), xbl_waitStep (σXp r) xwp_t1 xwi_ep ts false)}, False) := xbl_wait_out (xwi_waitPre r) rfl false
    refine ⟨_, he, ?_, ?_⟩
    · have b := xwi_bs (σXp r) xwp_t1 (xbl_tcbAt (σXp r) xwp_t1) ts
      have o1 := xwi_ok r (xwp_t1, .tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) (by simp [xww_objs])
      have hx : xbl_tcbAt (σXp r) xwp_t1 = xww_tcb xwp_loD xwp_n1 xwp_s1 0 := rfl
      refine xwi_pas _ (xwi_ok r) b.1 b.2.1 b.2.2 ?_
      have kh : (xbl_waitStep (σXp r) xwp_t1 xwi_ep ts false).kheap = Function.update (Function.update (xww_state (Z := DetExt) (xww_objs r ++ xwi_extra)).kheap
          xwp_t1 (some (.tcb { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbState := ts }))) xwi_ep
          (some (.endpoint (xbl_epEnter (σXp r) xwp_t1 (xbl_epAt (σXp r) xwi_ep) false))) := by
        unfold xbl_waitStep
        rw [updK_kheap, xbl_blockStep_kheap, hx]
        rfl
      rw [kh]
      refine xwi_hk2 _ (xwi_ok r) _ _ _ _ ⟨?_, ?_⟩ ⟨trivial, trivial⟩
      · obtain ⟨a1, -, a2, a3, -⟩ := o1.1
        refine ⟨a1, ?_, a2, a3, fun _ _ _ e => by cases e⟩
        intro y hy
        simp only [ts, tcbStToAuth, Set.mem_setOf_eq] at hy
        rcases hy with hy | ⟨hy, -⟩ | ⟨hy, -⟩ <;> first | (rw [hy]; simp [xwi_loE, xwp_lo (by decide : xwp_t1 ∉ xwp_hiObjs)]) | cases hy
      · simp only [xww_Clean]; exact o1.2
    · unfold xbl_waitStep
      rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwi_ep), xbl_blockStep_kheap,
        Function.update_of_ne (by decide : xwp_t2 ≠ xwp_t1)]
  obtain ⟨a, ha, pa, ta⟩ := out q
  obtain ⟨b, hb, pb, tb⟩ := out q'
  refine ⟨xwi_waitPre q, xwi_waitPre q', a, b, ha, hb, pa, pb, fun e => ?_⟩
  have := congrArg (fun s : State DetExt => s.kheap xwp_t2) e
  simp only [ta, tb, xwi_k2, Option.some.injEq, KernelObject.tcb.injEq] at this
  exact h (congrArg Tcb.tcbPriority this)

/-- **The IPC witness gate.** -/
theorem xwi_gate {q q' : Priority} (h : q ≠ q') (badge : Badge) :
    PolicyWfNI wAagSX ∧ (xwe_Joint (σXp q) (σXp q') ∧ xix_RegsPre xwp_t1 xwi_t3 false (σXp q) ∧
    xix_RegsPre xwp_t1 xwi_t3 false (σXp q') ∧
    ∃ a b : State DetExt, doIpcTransfer (Z := DetExt) xwp_t1 none badge false xwi_t3 (σXp q) = ({((), a)}, False) ∧
      doIpcTransfer (Z := DetExt) xwp_t1 none badge false xwi_t3 (σXp q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) ∧
    (xbl_EpWaitPre wAagSX xwp_t1 xwi_ep (σXp q) ∧ xbl_EpWaitPre wAagSX xwp_t1 xwi_ep (σXp q') ∧
    ∃ a b : State DetExt, sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp q) = ({((), a)}, False) ∧
      sendIpcBlocked (Z := DetExt) xwp_t1 xwi_ep badge false false false (σXp q') = ({((), b)}, False) ∧
      PasRefined wAagSX a ∧ PasRefined wAagSX b ∧ a ≠ b) :=
  ⟨xwp_wfNI, xwi_transfer h badge, xwi_block h badge⟩

end

end Fl4Proofs.P4
