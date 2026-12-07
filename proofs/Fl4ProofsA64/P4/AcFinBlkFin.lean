/-
P4 (DESIGN.md §9), S2f, AArch64: **`finaliseCap` keeps "blocked ⇒ in queue"** (`BlkQ`, `P4/AcFinBlk`): every arm
(`fl4FinaliseCap_Q`, the arch caps other than the VCPU cap excepted: they are `[W] ArchFinOk`'s), and the cap writes of
`recDel` (`finStable_blk`). `FinK'` is `FinK ∧ BlkQ`; it holds at every kernel entry (`FinK'.ofEntry`, `AcInvQA.ofEntry`).
No premises.
-/
import Fl4ProofsA64.P4.AcFinBlkArms
import Fl4ProofsA64.P4.AcInvQBridgeA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

theorem KB.prepThreadDel (t : ObjRef) : KB (prepareThreadDelete t : SMonad Unit Unit) := by
  unfold prepareThreadDelete Fl4SpecA64.archThreadGet
  refine KB.bind (KB.bind (KB.getsTheTcb _) fun _ => KB.pure _) fun o => ?_
  cases o with
  | none =>
    first
    | exact KB.fpuRelease t
    | exact KB.bind (KB.pure _) fun _ => KB.fpuRelease t
  | some v => exact KB.bind (KB.dissociateVcpuTcb _ _) fun _ => KB.fpuRelease t

/-- `complete_run` of a thread. -/
theorem KQ.completeRun (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) :
    KQ (fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) := by
  unfold fl4CompleteRun
  refine KQ.bind (KB.kq (by unfold getRunVcpu; exact KB.threadGet _ _)) fun o => ?_
  cases o with
  | none => exact KB.kq (KB.pure _)
  | some vc =>
    refine KQ.bind (KB.kq (KB.fl4VcpuFlush _)) fun _ => KQ.bind (KB.kq (KB.getVcpu _)) fun v => ?_
    refine KQ.bind (KB.kq (KB.when ?_)) fun _ => ?_
    · refine KB.bind (KB.getCap _) fun buf => ?_
      split
      · exact KB.when (KB.fl4ReadStateToFrame _ _ _)
      · exact KB.pure _
    refine KQ.bind (KB.kq (by unfold fl4VcpuExtUpdate; exact KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _)) fun _ => ?_
    refine KQ.bind (KB.kq (KB.setRunVcpu _ _)) fun _ => KQ.bind (KB.kq (KB.asUser _ _)) fun _ =>
      KQ.bind (KB.kq (KB.asUser _ _)) fun _ => KQ.bind (KB.kq (by unfold setMessageInfo; exact KB.asUser _ _)) fun _ =>
      KQ.bind (KB.kq (KB.asUser _ _)) fun _ => ?_
    exact (KF.setState ct unblk_running).kq

theorem KQ.vcpuEndRun (v : ObjRef) : KQ (fl4VcpuEndRun v : SMonad Unit Unit) := by
  unfold fl4VcpuEndRun
  refine KQ.bind (KB.kq (KB.getVcpu _)) fun vc => ?_
  cases hc : vc.vcpuExt.runCaller with
  | none => exact KB.kq (KB.pure _)
  | some c =>
    refine KQ.bind (KB.kq (by unfold getThreadState; exact KB.threadGet _ _)) fun st => ?_
    split
    · exact KQ.completeRun _ _ _ _ _
    · exact KB.kq (KB.bind (by unfold fl4VcpuExtUpdate; exact KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _) fun _ =>
        KB.setRunVcpu _ _)

/-- **The VCPU cap arm keeps `BlkQ`.** -/
theorem vcpuArm_Q (v : ObjRef) (σ : State Unit) (final : Bool) (h : BlkQ σ) :
    ∀ x ∈ (fl4FinaliseCap (.archObjectCap (.vcpuCap v)) final σ).1, BlkQ x.2 := by
  intro x hx
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  have K1 : BlkQ s := by
    rcases when_mem h1 with h' | h'
    · exact KQ.vcpuEndRun v σ h _ h'
    · cases h'; exact h
  unfold finaliseCap archFinaliseCap at g
  cases final with
  | false =>
    have e := pure_mem g
    rw [e]; exact K1
  | true =>
    obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g
    have e := pure_mem g2
    rw [e]
    exact KB.kq (KB.vcpuFinalise v) s K1 _ h2

theorem KQ.ntfnArm (hS : SchedKeepB) (n : ObjRef) : KQ (Fl4SpecA64.schedContextMaybeUnbindNtfn n >>= fun _ =>
    Fl4SpecA64.unbindMaybeNotification n >>= fun _ => Fl4SpecA64.cancelAllSignals n : SMonad Unit Unit) :=
  KQ.bind (KBb.kq (KBb.schedContextMaybeUnbindNtfn n)) fun _ =>
    KQ.bind (KB.kq (KB.unbindMaybeNotification n)) fun _ => KQ.cancelAllSignals hS n

theorem KQ.fastFinalise (hS : SchedKeepB) (cap : Cap) (final : Bool) :
    KQ (fastFinalise cap final : SMonad Unit Unit) := by
  cases cap with
  | nullCap => exact KB.kq (KB.pure _)
  | replyCap r rr =>
    show KQ (NonDet.when final _)
    exact KQ.when (KQ.replyArm hS r)
  | endpointCap p b r =>
    show KQ (NonDet.when final _)
    exact KQ.when (KQ.cancelAllIpc hS p)
  | notificationCap p b r =>
    show KQ (NonDet.when final _)
    exact KQ.when (KQ.ntfnArm hS p)
  | _ => exact KB.kq KB.fail

theorem KQ.delIrq (hS : SchedKeepB) (irq : Irq) : KQ (deletingIrqHandler irq : SMonad Unit Unit) := by
  unfold deletingIrqHandler getIrqSlot capDeleteOne
  refine KQ.bind (KB.kq (KB.gets _)) fun slot => KQ.bind (KB.kq (KB.getCap _)) fun cap => ?_
  unfold NonDet.unless
  split
  · exact KB.kq (KB.pure _)
  · refine KQ.bind (KB.kq (KB.gets _)) fun final => KQ.bind (KQ.fastFinalise hS cap final) fun _ => ?_
    exact KB.kq (KB.emptySlot _ _)

/-- **Every `finaliseCap` arm keeps `BlkQ`**, for every cap but the arch caps `ArchFinOk` covers. -/
theorem fl4FinaliseCap_Q (hS : SchedKeepB) {σ : State Unit} (h : BlkQ σ) {cap : Cap}
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : BlkQ x.2 := by
  have ret : ∀ {α β : Type} (m : SMonad Unit α) (g : α → β), KQ m → KQ (NonDet.liftM g m) := fun m g hm =>
    KQ.bind hm fun _ => KB.kq (KB.pure _)
  have pur : ∀ (v : Cap × Cap), x ∈ ((Pure.pure v : SMonad Unit (Cap × Cap)) σ).1 → BlkQ x.2 := fun v w => by
    rw [pure_mem w]; exact h
  cases cap with
  | nullCap => exact pur _ hx
  | untypedCap => exact pur _ hx
  | domainCap => exact pur _ hx
  | schedControlCap => exact pur _ hx
  | irqControlCap => exact pur _ hx
  | cnodeCap => exact pur _ hx
  | zombie p b n =>
    exact (KQ.bind (KB.kq (KB.assert _)) fun _ => KB.kq (KB.pure _) : KQ
      (NonDet.assert (final = true) >>= fun _ => (Pure.pure (Cap.zombie p b n, Cap.nullCap) : SMonad Unit _))) σ h x hx
  | replyCap r rr => exact ret _ _ (KQ.when (KQ.replyArm hS r)) σ h x hx
  | endpointCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (cancelAllIpc p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    exact (KQ.when (KQ.cancelAllIpc hS p)) σ h _ w
  | notificationCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    exact (KQ.when (KQ.ntfnArm hS p)) σ h _ w
  | threadCap t =>
    have rest : KQ (finaliseCap (.threadCap t) final : SMonad Unit (Cap × Cap)) := by
      unfold finaliseCap
      refine KQ.bind (KQ.when (KB.kq (KB.unbindNotification t))) fun _ => ?_
      refine KQ.bind (KQ.when (KBb.kq (KBb.unbindFromSc hS t))) fun _ => ?_
      refine KQ.bind (KQ.when (KQ.suspend hS t)) fun _ => ?_
      exact KQ.bind (KQ.when (KB.kq (KB.prepThreadDel t))) fun _ => KB.kq (KB.pure _)
    refine (KQ.bind (KQ.when ?_) fun _ => rest) σ h x hx
    unfold fl4CancelRun Fl4SpecA64.archThreadGet getRunVcpu
    refine KQ.bind (KB.kq ?_) fun _ => KQ.bind (KB.kq (KB.bind (KB.getsTheTcb _) fun _ => KB.pure _)) fun o => ?_
    · refine KB.bind (KB.same fun _ _ w => by obtain ⟨_, -, e⟩ := threadGet_memF w; rw [e]) fun o => ?_
      cases o with
      | none => exact KB.pure _
      | some v =>
        unfold fl4VcpuExtUpdate
        exact KB.bind (KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _) fun _ => KB.setRunVcpu _ _
    · cases o with
      | none => exact KB.kq (KB.pure _)
      | some v => exact KQ.vcpuEndRun v
  | schedContextCap sc n =>
    refine (?_ : KQ (finaliseCap (.schedContextCap sc n) final : SMonad Unit (Cap × Cap))) σ h x hx
    unfold finaliseCap
    exact KQ.bind (KQ.when (KB.kq (KB.schedContextUnbindAllTcbs hS sc))) fun _ =>
      KQ.bind (KQ.when (KBb.kq (KBb.schedContextUnbindNtfn sc))) fun _ =>
      KQ.bind (KQ.when (KB.kq (KB.schedContextUnbindReply sc))) fun _ =>
      KQ.bind (KQ.when (KBb.kq (KBb.schedContextUnbindYieldFrom sc))) fun _ =>
      KQ.bind (KQ.when (KB.kq (KB.schedContextSetInactive sc))) fun _ => KB.kq (KB.pure _)
  | irqHandlerCap i =>
    refine (?_ : KQ (if final then deletingIrqHandler i >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.irqHandlerCap i) : SMonad Unit _)
      else Pure.pure (Cap.nullCap, Cap.nullCap))) σ h x hx
    split
    · exact KQ.bind (KQ.delIrq hS i) fun _ => KB.kq (KB.pure _)
    · exact KB.kq (KB.pure _)
  | archObjectCap a =>
    obtain ⟨v, rfl⟩ := harch a rfl
    exact vcpuArm_Q v σ final h x hx

/-- **`BlkQ` is stable** under the cap writes of `recDel` and its preemption points. -/
theorem finStable_blk {L : Type} (aag : PASA L) : FinStable aag BlkQ where
  setCap σ c slot x _ h _ _ hx := h.of_BR (KBb.setCap c slot σ x hx)
  empty σ slot cl x _ h _ hx := h.of_BR (KB.emptySlot slot cl σ x hx).toBR
  swap σ s1 s2 x _ h _ _ hx := h.of_BR (KBb.capSwapForDelete s1 s2 σ x hx)
  preempt σ y h hy := h.of_BR (BR.of_kheap (preemptionPoint_khe σ y hy).1)

/-- **`FinK'`**: `FinK` and "blocked ⇒ in queue" (the loop invariant for a delete that is followed by a queue reorder). -/
structure FinK' (σ : State Unit) : Prop where
  k : FinK σ
  blk : BlkQ σ

/-- `FinK'` is stable under the cap writes of `recDel`. -/
theorem finStable_k' {L : Type} (aag : PASA L) : FinStable aag FinK' where
  setCap σ c slot x hp h hz ho hx :=
    ⟨(finStable_qcap aag).setCap σ c slot x hp h.k hz ho hx, (finStable_blk aag).setCap σ c slot x hp h.blk hz ho hx⟩
  empty σ slot cl x hp h ho hx :=
    ⟨(finStable_qcap aag).empty σ slot cl x hp h.k ho hx, (finStable_blk aag).empty σ slot cl x hp h.blk ho hx⟩
  swap σ s1 s2 x hp h h1 h2 hx :=
    ⟨(finStable_qcap aag).swap σ s1 s2 x hp h.k h1 h2 hx, (finStable_blk aag).swap σ s1 s2 x hp h.blk h1 h2 hx⟩
  preempt σ y h hy :=
    ⟨(finStable_qcap aag).preempt σ y h.k hy, (finStable_blk aag).preempt σ y h.blk hy⟩

/-- **Every `finaliseCap` arm keeps `FinK'`** (the arch caps `ArchFinOk` covers excepted). -/
theorem finaliseCap_K' {σ : State Unit} (h : FinK' σ) {cap : Cap} {slot : CslotPtr}
    (hh : HolderOkA σ slot.1) (hc : capsOfState σ slot = some cap)
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : FinK' x.2 :=
  ⟨finaliseCap_K h.k hh hc harch hx, fl4FinaliseCap_Q schedKeepB h.blk harch hx⟩

end

end Fl4ProofsA64.P4
