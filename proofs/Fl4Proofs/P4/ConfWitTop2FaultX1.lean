/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: the fault-event witness, up to the event stage**: `unknownSyscall` of a current
thread whose fault handler is already waiting (`ConfWitFaultXferX`'s world with a budget for the check), through `event_rrX`.
It stops at the event stage: `xfw_handleFault_rr` covers only threads without a scheduling context, so the woken handler cannot be made the
switch target and `callKernel` is not witnessed. The run of `handle_fault` repeats `xwh_run` on these states. No premises beyond [P]
`X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitFaultXferX
import Fl4Proofs.P4.ConfWitSyscallX1
import Fl4Proofs.P4.ConfSyscallKernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- `σXh` with the faulting thread current, a budget and a clock that consumes nothing. -/
def xwtop2_h (q : Priority) : State DetExt :=
  let σ : State DetExt := updK (σXh q) xwp_s1 (.schedContext xwsy_sc 0)
  { σ with curThread := xwh_t, curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime, domainTime := -1 }
def xwtop2_h0 (q : Priority) : State DetExt := tsF (xwtop2_h q)

theorem xwtop2_okUpd {σ : State DetExt} (h : ∀ p ko, σ.kheap p = some ko → xws_Ok p ko) {q : ObjRef} {o : KernelObject}
    (ho : xws_Ok q o) : ∀ p ko, (updK σ q o).kheap p = some ko → xws_Ok p ko := fun p ko hk => by
  by_cases e : p = q
  · subst e
    obtain rfl : o = ko := by simpa [updK] using hk
    exact ho
  · exact h p ko (by simpa [updK, Function.update_of_ne e] using hk)

theorem xwtop2_scOk : xws_Ok xwp_s1 (.schedContext xwsy_sc 0) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  exact xws_cleanOk (by simp [xww_ObjL, xww_Clean, xwsy_sc, xtw_sc, xww_sc, defaultSchedContext, a1, a2])

theorem xwtop2_hok (q : Priority) {p : ObjRef} {ko : KernelObject} (h : (xwtop2_h0 q).kheap p = some ko) : xws_Ok p ko :=
  xwtop2_okUpd (σ := σXh q) (fun _ _ h => xwh_ok q h) xwtop2_scOk p ko h

theorem xwtop2_head (q : Priority) : XfwHead xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f (xwtop2_h0 q) :=
  ⟨⟨xwh_tT, rfl, rfl, rfl⟩, ⟨[], rfl⟩, ⟨xwh_tD, xwh_pl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by decide,
    Or.inl (by simp [xwh_R])⟩

theorem xwtop2_frun (q : Priority) : ∃ a : State DetExt, handleFault (Z := DetExt) xwh_t xwh_f (xwtop2_h0 q) = ({((), a)}, False) ∧
    PasRefined wAagSX a ∧ a.kheap xwp_t2 = (xwtop2_h0 q).kheap xwp_t2 := by
  have h := xwtop2_head q
  refine ⟨_, xfw_out h, ?_⟩
  obtain ⟨x, xd, pl, y, hx, -, -, hst, -, -, hback, f1, t2, d2, t3, d3, r3, -, -, rt, rd, -⟩ := xfw_facts h
  obtain rfl : x = xwh_tT := by
    have e : (xwtop2_h0 q).kheap xwh_t = some (.tcb xwh_tT) := rfl
    rw [e] at hx; simpa using hx.symm
  have kd : (xspDeq (xfwF (xwtop2_h0 q) xwh_t xwh_f) xwh_ep xwh_d).kheap xwh_d = some (.tcb xwh_tD) := by
    unfold xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwh_d ≠ xwh_ep), updK_kheap,
      Function.update_of_ne (by decide : xwh_d ≠ xwh_t)]
    rfl
  obtain rfl : xd = xwh_tD := by rw [kd] at d2; simpa using d2.symm
  have kr : (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0).kheap xwh_r = some (.reply { replyTcb := some xwh_d, replySc := none }) := by
    unfold xfwX xfxStep xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwh_r ≠ xwh_ep), updK_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_t)]
    rfl
  obtain rfl : y = { replyTcb := some xwh_d, replySc := none } := by rw [kr] at r3; simpa using r3.symm
  have okT : xws_Ok xwh_t (.tcb { xwh_tT with tcbFault := some xwh_f }) :=
    xwh_tcbOk xwh_loT _ rfl (fun y hy => by simp [xwh_tT, tcbStToAuth] at hy) rfl rfl (fun _ _ _ h => by cases h)
      (xwh_capsT rfl rfl rfl rfl rfl rfl)
  obtain ⟨A, hA⟩ : ∃ A, xfxTcb xwh_tD { xwh_tT with tcbFault := some xwh_f } xwh_f 0 = { xwh_tD with tcbArch := A } := ⟨_, rfl⟩
  have g0 : XwhG (xwtop2_h0 q) := ⟨⟨rfl, rfl, rfl⟩, fun _ _ h => xwtop2_hok q h⟩
  have g1 : XwhG (xfwF (xwtop2_h0 q) xwh_t xwh_f) := by
    unfold xfwF
    rw [xix_tcbD_eq hx]
    exact g0.upd _ _ okT
  have g2 : XwhG (xspDeq (xfwF (xwtop2_h0 q) xwh_t xwh_f) xwh_ep xwh_d) := g1.upd _ _ (xws_cleanOk ⟨trivial, trivial⟩)
  have g3 : XwhG (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) := by
    unfold xfwX xfxStep
    rw [xix_tcbD_eq kd, xix_tcbD_eq t2, hA]
    refine g2.upd _ _ (xwh_tcbOk xwh_loD _ rfl (fun y hy => ?_) rfl rfl (fun ep r pl h => ?_)
      (xwh_clean ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · have e : y.1 = xwh_ep := by
        simp only [xwh_tD, tcbStToAuth] at hy
        rcases hy with h | ⟨-, h⟩ <;> rw [h]
      rw [e]; exact xwh_loE
    · simp only [xwh_tD, ThreadState.blockedOnReceive.injEq, Option.some.injEq] at h
      rw [← h.2.1]; exact xwh_loR
  have d3' : (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0).kheap xwh_d = some (.tcb { xwh_tD with tcbArch := A }) := by
    rw [← hA]; exact d3
  have g4 : XwhG (xspUnlink (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) := by
    rw [xry_unlink_eq kr d3']
    exact (g3.upd xwh_r (.reply { replyTcb := none, replySc := none })
      (xws_cleanOk ⟨fun _ h => (by cases h), trivial⟩)).block _ _ _ (xwh_okD A .inactive rfl (fun _ _ _ h => by cases h))
  obtain ⟨-, t4, d4, -, d5⟩ := xfw_mid (e := xwh_ep) (pl := pl) t3 d3 r3 hst hback h.td rt rd
  have r4 : (xspUnlink (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r).kheap xwh_r =
      some (.reply { replyTcb := none, replySc := none }) := by
    rw [xry_unlink_eq kr d3', xbl_blockStep_kheap, Function.update_of_ne (by decide : xwh_r ≠ xwh_d), updK_kheap,
      Function.update_self]
  have g5 : XwhG (xspPush (xspUnlink (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_t xwh_r) := by
    have er : xspReplyD (xspUnlink (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_r =
        { replyTcb := none, replySc := none } := by simp only [xspReplyD, r4]
    unfold xspPush
    rw [er, xix_tcbD_eq t4]
    refine (g4.upd xwh_r (.reply { replyTcb := some xwh_t, replySc := none })
      (xws_cleanOk ⟨fun t h => (by cases h; exact xwh_loT.trans xwh_loR.symm), trivial⟩)).block _ _ _ ?_
    refine xwh_tcbOk xwh_loT _ rfl (fun y hy => ?_) rfl rfl (fun _ _ _ h => by cases h) (xwh_capsT rfl rfl rfl rfl rfl rfl)
    have e : y.1 = xwh_r := by
      simp only [tcbStToAuth] at hy
      first
        | (rcases hy with h | ⟨-, h⟩ <;> rw [h])
        | exact hy.elim
    rw [e]; exact xwh_loR
  have d5' : (xspPush (xspUnlink (xfwX (xwtop2_h0 q) xwh_t xwh_ep xwh_d xwh_f 0) xwh_d xwh_r) xwh_t xwh_r).kheap xwh_d =
      some (.tcb { { xwh_tD with tcbArch := A } with tcbState := .inactive }) := by rw [← hA]; exact d5
  refine ⟨?_, ?_⟩
  · unfold xfwStep xspRun
    rw [xix_tcbD_eq d5']
    exact (g5.block _ _ _ (xwh_okD A .running rfl (fun _ _ _ h => by cases h))).pas
  · unfold xfwStep xspRun xspPush
    rw [xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), xbl_blockStep_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_t), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_r),
      xry_unlink_eq kr d3', xbl_blockStep_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_r)]
    unfold xfwX xfxStep xspDeq xfwF
    rw [updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_d), updK_kheap,
      Function.update_of_ne (by decide : xwp_t2 ≠ xwh_ep), updK_kheap, Function.update_of_ne (by decide : xwp_t2 ≠ xwh_t)]

theorem xwtop2_hts (q : Priority) : (xwtop2_h0 q).consumedTime = 0 ∧ (xwtop2_h0 q).domainTime = -1 := by
  have c : gctCur (xwtop2_h q).machineState.timeState (xwtop2_h q).machineState.lastMachineTime - (xwtop2_h q).curTime = 0 :=
    BitVec.sub_self _
  have c0 : (xwtop2_h q).consumedTime = 0 := rfl
  have d : (xwtop2_h q).domainTime = -1 := rfl
  refine ⟨?_, ?_⟩
  · show (xwtop2_h q).consumedTime + (gctCur _ _ - (xwtop2_h q).curTime) = 0
    rw [c, c0]; exact BitVec.add_zero _
  · show (if numDomains > 1 then (if _ + MIN_BUDGET ≥ (xwtop2_h q).domainTime then 0 else (xwtop2_h q).domainTime - _)
      else (xwtop2_h q).domainTime) = -1
    rw [c, d]
    split_ifs with h1 h2
    · exact absurd h2 xtw_minb
    · exact BitVec.sub_zero _
    · rfl

theorem xwtop2_hsuff (q : Priority) : readScRefillSufficient (xwtop2_h0 q).curSc (xwtop2_h0 q).consumedTime (xwtop2_h0 q) = some true := by
  have e : (xwtop2_h0 q).curSc = xwp_s1 := rfl
  have k : (xwtop2_h0 q).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
    show Function.update (σXh q).kheap xwp_s1 (some (KernelObject.schedContext xwsy_sc 0)) xwp_s1 = _
    rw [Function.update_self]
  have m : MIN_BUDGET ≤ refillCapacity 0 { rTime := 0, rAmount := -1 } := by
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  rw [e, (xwtop2_hts q).1]
  have r : xwsy_sc.scRefills = [{ rTime := 0, rAmount := -1 }] := rfl
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, k, r, refillSufficient, refillHd, m, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
  exact m

theorem xwtop2_hnexp (q : Priority) : isCurDomainExpired (xwtop2_h0 q) = false := by
  unfold isCurDomainExpired
  rw [(xwtop2_hts q).2]
  exact decide_eq_false (fun h => absurd h.2 (by show (-1 : BitVec 64) ≠ 0; decide))

theorem xwtop2_hread : wAagSX.canRead xwh_t ∧ wAagSX.canRead xwh_ep ∧ wAagSX.canRead xwp_s1 :=
  ⟨xwp_read (p := xwh_t) (by decide), xwp_read (p := xwh_ep) (by decide), xwp_read (p := xwp_s1) (by decide)⟩

theorem xwtop2_hpre : FaultEvPreX wAagSX ExL.lo (CurFaultX wAagSX (.unknownSyscallException (BitVec.ofNat 64 0)))
    (xwtop2_h 0) (xwtop2_h 1) := fun s1 t1 h1 h2 => by
  rw [(Prod.mk.inj (uts_mem h1)).2, (Prod.mk.inj (uts_mem h2)).2]
  refine ⟨Or.inr ⟨⟨xwtop2_hread.2.2, xwtop2_hsuff 0⟩, xwtop2_hnexp 0⟩, fun s2 t2 g1 g2 => ?_⟩
  rw [(Prod.mk.inj (checkBudgetRestart_suffX (xwtop2_hsuff 0) (xwtop2_hnexp 0) g1)).2,
    (Prod.mk.inj (checkBudgetRestart_suffX (xwtop2_hsuff 1) (xwtop2_hnexp 1) g2)).2]
  exact ⟨xwtop2_hread.1, fun _ => ⟨xwh_ep, xwh_d, xwh_r, 0, xwh_R, xwtop2_hread.2.1, xwtop2_head 0, xwtop2_head 1⟩⟩

theorem xwtop2_hE : ReadsEquivX wAagSX (xwtop2_h 0) (xwtop2_h 1) ∧ AffectsEquivX wAagSX ExL.lo (xwtop2_h 0) (xwtop2_h 1) := by
  have j := xwh_joint (q := 0) (q' := 1) (by decide)
  have w : ReadsEquivX wAagSX (updK (σXh 0) xwp_s1 (.schedContext xwsy_sc 0)) (updK (σXh 1) xwp_s1 (.schedContext xwsy_sc 0)) :=
    xcb_reads_write j.2.2.1 (p := xwp_s1) (ko := .schedContext xwsy_sc 0) (ko' := .schedContext xwsy_sc 0) trivial trivial (fun _ => rfl)
  have v : AffectsEquivX wAagSX ExL.lo (updK (σXh 0) xwp_s1 (.schedContext xwsy_sc 0)) (updK (σXh 1) xwp_s1 (.schedContext xwsy_sc 0)) :=
    xcb_affects_write j.2.2.2.1 (p := xwp_s1) (ko := .schedContext xwsy_sc 0) (ko' := .schedContext xwsy_sc 0) trivial trivial (fun _ => rfl)
  exact ⟨{ w with states := fun d hd => { (w.states d hd) with }, curThread := rfl, curTime := rfl, domainTime := rfl }, fun h => { (v h) with }⟩

theorem xwtop2_hev (q : Priority) {a : State DetExt} (ha : handleFault (Z := DetExt) xwh_t xwh_f (xwtop2_h0 q) = ({((), a)}, False)) :
    (Except.ok (), a) ∈ (evStageX (.unknownSyscall 0) (xwtop2_h q)).1 := by
  have e : (handleEvent (.unknownSyscall 0) : PMonad DetExt Unit) = withoutPreemption (evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.unknownSyscallException (BitVec.ofNat 64 0)))) := rfl
  have kt : (xwtop2_h0 q).kheap xwh_t = some (.tcb xwh_tT) := rfl
  have cb : (true, xwtop2_h0 q) ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwtop2_h0 q)).1 := by
    have n : ∃ w, w ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwtop2_h0 q)).1 := by
      unfold checkBudgetRestart
      refine xne_bind ⟨_, xne_checkBudget (xwtop2_hsuff q)⟩ fun c hc => ?_
      rw [checkBudget_suffX (xwtop2_hsuff q) hc, xwtop2_hnexp]
      refine xne_bind (xne_gets _ _) fun d hd => ?_
      rw [show d = (xwh_t, xwtop2_h0 q) from hd]
      refine xne_bind ⟨(.running, xwtop2_h0 q), by
        show _ ∈ ((threadGet Tcb.tcbState xwh_t : SMonad DetExt ThreadState) (xwtop2_h0 q)).1
        rw [threadGet_eq _ kt]; exact rfl⟩ fun g _ => ?_
      unfold NonDet.when
      rw [if_neg (by simp)]
      exact xne_bind (xne_pure _ _) fun _ _ => xne_pure _ _
    obtain ⟨w, hw⟩ := n
    rw [checkBudgetRestart_suffX (xwtop2_hsuff q) (xwtop2_hnexp q) hw] at hw
    exact hw
  have run : ((), a) ∈ ((evPfxX (do
      let thread ← NonDet.gets fun s : State DetExt => s.curThread
      handleFault thread (.unknownSyscallException (BitVec.ofNat 64 0)))) (xwtop2_h q)).1 := by
    unfold evPfxX
    refine ⟨((), xwtop2_h0 q), xne_uts _, (true, xwtop2_h0 q), cb, ?_⟩
    show ((), a) ∈ ((((NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) >>= fun thread =>
      handleFault thread (.unknownSyscallException (BitVec.ofNat 64 0))) : SMonad DetExt Unit) (xwtop2_h0 q)).1
    rw [nd_bind_one (show (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) (xwtop2_h0 q)
      = ({(xwh_t, xwtop2_h0 q)}, False) from rfl)]
    show ((), a) ∈ ((handleFault (Z := DetExt) xwh_t xwh_f) (xwtop2_h0 q)).1
    rw [ha]; exact rfl
  unfold evStageX NonDetE.handleE
  rw [e]
  exact ⟨(Except.ok (), a), ⟨((), a), run, rfl⟩, rfl⟩

/-- **The fault-event witness**: both runs of the event stage have a result; the results are related, `PasRefined` and different. -/
theorem xwtop2_fault_witness [X86HwP] : ∃ a c : State DetExt,
    (Except.ok (), a) ∈ (evStageX (.unknownSyscall 0) (xwtop2_h 0)).1 ∧
    (Except.ok (), c) ∈ (evStageX (.unknownSyscall 0) (xwtop2_h 1)).1 ∧
    ReadsEquivX wAagSX a c ∧ AffectsEquivX wAagSX ExL.lo a c ∧ PasRefined wAagSX a ∧ PasRefined wAagSX c ∧ a ≠ c := by
  obtain ⟨a, ha, pa, ka⟩ := xwtop2_frun 0
  obtain ⟨c, hc, pc, kc⟩ := xwtop2_frun 1
  have E := event_rrX (ev := .unknownSyscall 0) xwtop2_hE.1 xwtop2_hE.2 xwtop2_hpre _ (xwtop2_hev 0 ha) _ (xwtop2_hev 1 hc)
  refine ⟨a, c, xwtop2_hev 0 ha, xwtop2_hev 1 hc, E.1, E.2, pa, pc, fun h => ?_⟩
  have k : ∀ q : Priority, (xwtop2_h0 q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => rfl
  rw [h, kc, k] at ka
  rw [k] at ka
  have := congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj ka))
  exact absurd this (by show (1 : Priority) ≠ 0; decide)

end

end Fl4Proofs.P4
