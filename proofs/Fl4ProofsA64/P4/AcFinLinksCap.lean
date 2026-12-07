/-
P4 (DESIGN.md §9), S2f, AArch64: **`Links` across every `finaliseCap` arm** (`P4/AcFinLinks`, `P4/AcFinLinksArm`):
`fl4FinaliseCap_L`, the arch caps other than the VCPU cap excepted (`[W] ArchFinOk`'s). The notification and SC arms use the
pair lemmas (`Links.maybeUnbindNtfn`, `Links.unbindNtfn`, the latter off `idle_sc_ptr`, which `Links.noIdleSc` gives); the IRQ
handler arm goes through `fastFinalise`. No premises.
-/
import Fl4ProofsA64.P4.AcFinLinksArm
import Fl4ProofsA64.P4.AcFinNtfn

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem Links.of_KL {σ : State Unit} {α : Type} {m : SMonad Unit α} (h : Links σ) (k : KL m) {x : α × State Unit}
    (hx : x ∈ (m σ).1) : Links x.2 := h.of_LK (k σ x hx).lk (k σ x hx).cap

theorem KL.completeRun (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) :
    KL (fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) := by
  unfold fl4CompleteRun
  refine KL.bind (KL.ofKB (by unfold getRunVcpu; exact KB.threadGet _ _)) fun o => ?_
  cases o with
  | none => exact KL.pure _
  | some vc =>
    refine KL.bind (KL.ofKB (KB.fl4VcpuFlush _)) fun _ => KL.bind (KL.ofKB (KB.getVcpu _)) fun v => ?_
    refine KL.bind (KL.ofKB (KB.when ?_)) fun _ => ?_
    · refine KB.bind (KB.getCap _) fun buf => ?_
      split
      · exact KB.when (KB.fl4ReadStateToFrame _ _ _)
      · exact KB.pure _
    refine KL.bind (KL.ofKB (by unfold fl4VcpuExtUpdate; exact KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _)) fun _ => ?_
    refine KL.bind (KL.ofKB (KB.setRunVcpu _ _)) fun _ => KL.bind (KL.ofKB (KB.asUser _ _)) fun _ =>
      KL.bind (KL.ofKB (KB.asUser _ _)) fun _ => KL.bind (KL.ofKB (by unfold setMessageInfo; exact KB.asUser _ _)) fun _ =>
      KL.bind (KL.ofKB (KB.asUser _ _)) fun _ => ?_
    exact KL.setState ct .running

theorem KL.vcpuEndRun (v : ObjRef) : KL (fl4VcpuEndRun v : SMonad Unit Unit) := by
  unfold fl4VcpuEndRun
  refine KL.bind (KL.ofKB (KB.getVcpu _)) fun vc => ?_
  cases hc : vc.vcpuExt.runCaller with
  | none => exact KL.pure _
  | some c =>
    refine KL.bind (KL.ofKB (by unfold getThreadState; exact KB.threadGet _ _)) fun st => ?_
    split
    · exact KL.completeRun _ _ _ _ _
    · exact KL.ofKB (KB.bind (by unfold fl4VcpuExtUpdate; exact KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _) fun _ =>
        KB.setRunVcpu _ _)


/-- **The VCPU cap arm keeps `Links`.** -/
theorem vcpuArm_L (v : ObjRef) {σ : State Unit} (final : Bool) (h : Links σ)
    {x : (Cap × Cap) × State Unit} (hx : x ∈ (fl4FinaliseCap (.archObjectCap (.vcpuCap v)) final σ).1) : Links x.2 := by
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  have K1 : Links s := by
    rcases when_mem h1 with h' | h'
    · exact h.of_KL (KL.vcpuEndRun v) h'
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
    exact K1.of_BRL (KB.vcpuFinalise v s ⟨u2, s2⟩ h2)

theorem Links.fastFinalise (hS : SchedKeepB) {σ : State Unit} (h : Links σ) {cap : Cap} (ha : Avail σ cap)
    {final : Bool} {x : Unit × State Unit} (hx : x ∈ ((fastFinalise cap final : SMonad Unit Unit) σ).1) :
    Links x.2 := by
  cases cap with
  | nullCap =>
    have e : x = ((), σ) := hx
    subst e; exact h
  | replyCap r rr => exact h.of_KL (KL.when (KL.replyArm hS r)) hx
  | endpointCap p b r => exact h.of_KL (KL.when (KL.cancelAllIpc hS p)) hx
  | notificationCap p b r =>
    rcases when_mem (show x ∈ ((NonDet.when final (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p : SMonad Unit Unit)) σ).1 from hx) with w | w
    · obtain ⟨⟨u1, s1⟩, w1, w2⟩ := bind_mem w
      have L1 := h.maybeUnbindNtfn ⟨b, r, ha⟩ w1
      exact L1.of_KL (KL.bind (KL.ofKB (KB.unbindMaybeNotification p)) fun _ => KL.cancelAllSignals hS p) w2
    · rw [w]; exact h
  | _ => exact absurd (show x ∈ ((NonDet.fail : SMonad Unit Unit) σ).1 from hx) (by simp [NonDet.fail])

theorem Links.delIrq (hS : SchedKeepB) {σ : State Unit} (h : Links σ) (irq : Irq) {x : Unit × State Unit}
    (hx : x ∈ ((deletingIrqHandler irq : SMonad Unit Unit) σ).1) : Links x.2 := by
  unfold deletingIrqHandler getIrqSlot capDeleteOne at hx
  obtain ⟨y, hy, v1⟩ := bind_mem hx
  have e : y = ((σ.interruptIrqNode irq, []), σ) := hy
  subst e
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem v1
  have a := getCap_avail w2
  obtain ⟨-, es⟩ := getCap_memC w2
  dsimp only at es v2 a
  subst s1
  unfold NonDet.unless at v2
  split at v2
  · have e := pure_mem v2
    rw [e]; exact h
  · obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    cases e3
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    exact (Links.fastFinalise hS h a w4).of_BRL (KB.emptySlot _ _ _ x v4)

/-- **Every `finaliseCap` arm keeps `Links`** (the arch caps `ArchFinOk` covers excepted). -/
theorem fl4FinaliseCap_L (hS : SchedKeepB) {σ : State Unit} (h : Links σ) {cap : Cap} (ha : Avail σ cap)
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : Links x.2 := by
  have ret : ∀ {α β : Type} (m : SMonad Unit α) (g : α → β), KL m → KL (NonDet.liftM g m) := fun m g hm =>
    KL.bind hm fun _ => KL.pure _
  have pur : ∀ (v : Cap × Cap), x ∈ ((Pure.pure v : SMonad Unit (Cap × Cap)) σ).1 → Links x.2 := fun v w => by
    rw [pure_mem w]; exact h
  cases cap with
  | nullCap => exact pur _ hx
  | untypedCap => exact pur _ hx
  | domainCap => exact pur _ hx
  | schedControlCap => exact pur _ hx
  | irqControlCap => exact pur _ hx
  | cnodeCap => exact pur _ hx
  | zombie p b n =>
    exact h.of_KL (KL.bind (KL.ofKB (KB.assert _)) fun _ => KL.pure _ : KL
      (NonDet.assert (final = true) >>= fun _ => (Pure.pure (Cap.zombie p b n, Cap.nullCap) : SMonad Unit _))) hx
  | replyCap r rr => exact h.of_KL (ret _ _ (KL.when (KL.replyArm hS r))) hx
  | endpointCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (cancelAllIpc p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    exact h.of_KL (KL.when (KL.cancelAllIpc hS p)) w
  | notificationCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    rcases when_mem w with w' | w'
    · obtain ⟨⟨u1, s1⟩, w1, w2⟩ := bind_mem w'
      have L1 := h.maybeUnbindNtfn ⟨b, r, ha⟩ w1
      exact L1.of_KL (KL.bind (KL.ofKB (KB.unbindMaybeNotification p)) fun _ => KL.cancelAllSignals hS p) w2
    · rw [w']; exact h
  | threadCap t =>
    have rest : KL (finaliseCap (.threadCap t) final : SMonad Unit (Cap × Cap)) := by
      unfold finaliseCap
      refine KL.bind (KL.when (KL.ofKB (KB.unbindNotification t))) fun _ => ?_
      refine KL.bind (KL.when (KL.ofKB (KB.unbindFromSc hS t))) fun _ => ?_
      refine KL.bind (KL.when (KL.suspend hS t)) fun _ => ?_
      exact KL.bind (KL.when (KL.ofKB (KB.prepThreadDel t))) fun _ => KL.pure _
    refine h.of_KL (KL.bind (KL.when ?_) fun _ => rest) hx
    unfold fl4CancelRun Fl4SpecA64.archThreadGet getRunVcpu
    refine KL.bind (KL.ofKB ?_) fun _ => KL.bind (KL.ofKB (KB.bind (KB.getsTheTcb _) fun _ => KB.pure _)) fun o => ?_
    · refine KB.bind (KB.same fun _ _ w => by obtain ⟨_, -, e⟩ := threadGet_memF w; rw [e]) fun o => ?_
      cases o with
      | none => exact KB.pure _
      | some v =>
        unfold fl4VcpuExtUpdate
        exact KB.bind (KB.bind (KB.getVcpu _) fun _ => KB.setVcpu _ _) fun _ => KB.setRunVcpu _ _
    · cases o with
      | none => exact KL.pure _
      | some v => exact KL.vcpuEndRun v
  | schedContextCap sc n =>
    have hne : sc ≠ idleScPtr := h.noIdleSc sc n ha
    have hx' : x ∈ ((finaliseCap (.schedContextCap sc n) final : SMonad Unit (Cap × Cap)) σ).1 := hx
    unfold finaliseCap at hx'
    obtain ⟨⟨u1, s1⟩, w1, g1⟩ := bind_mem hx'
    have L1 := h.of_KL (KL.when (KL.ofKB (KB.schedContextUnbindAllTcbs hS sc))) w1
    obtain ⟨⟨u2, s2⟩, w2, g2⟩ := bind_mem g1
    have L2 : Links s2 := by
      rcases when_mem w2 with w | w
      · exact L1.unbindNtfn hne w
      · have e := (Prod.mk.inj w).2
        rw [e]; exact L1
    exact L2.of_KL (KL.bind (KL.when (KL.ofKB (KB.schedContextUnbindReply sc))) fun _ =>
      KL.bind (KL.when (KL.ofKB (KB.schedContextUnbindYieldFrom sc))) fun _ =>
      KL.bind (KL.when (KL.ofKB (KB.schedContextSetInactive sc))) fun _ => KL.pure _) g2
  | irqHandlerCap i =>
    have hx' : x ∈ ((if final then deletingIrqHandler i >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.irqHandlerCap i) : SMonad Unit _)
      else Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap)) σ).1 := hx
    split at hx'
    · obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem hx'
      rw [pure_mem v]
      exact Links.delIrq hS h i w
    · rw [pure_mem hx']; exact h
  | archObjectCap a =>
    obtain ⟨v, rfl⟩ := harch a rfl
    exact vcpuArm_L v final h hx


end

end Fl4ProofsA64.P4
