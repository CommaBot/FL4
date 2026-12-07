/-
P4 (DESIGN.md §9), S2f, AArch64: **`Links` across every `finaliseCap` arm** (`P4/AcFinLinks`, `P4/AcFinLinksArm`):
`fl4FinaliseCap_L`, the arch caps other than the VCPU cap excepted (`[W] ArchFinOk`'s). The notification and SC arms use the
pair lemmas (`Links.maybeUnbindNtfn`, `Links.unbindNtfn`, the latter off `idle_sc_ptr`, which `Links.noIdleSc` gives); the IRQ
handler arm goes through `fastFinalise`. No premises.
-/
import Fl4ProofsA64.P4.AcFinLinksArm
import Fl4ProofsA64.P4.AcFinNtfn
import Fl4ProofsA64.P4.AcScBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem Links.of_KL {σ : State Unit} {α : Type} {m : SMonad Unit α} (h : Links σ) (k : KL m) {x : α × State Unit}
    (hx : x ∈ (m σ).1) : Links x.2 := h.of_LK (k σ x hx).lk (k σ x hx).cap

/-! ## The yield link: the steps that change it, as `PL` (state-dependent) -/

/-- `m` keeps `Links` from every state that has it. -/
def PL {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, Links σ → ∀ x ∈ (m σ).1, Links x.2

theorem PL.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : PL m) (h2 : ∀ a, PL (f a)) :
    PL (m >>= f) := fun σ hl x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact h2 y.1 y.2 (h1 σ hl y hy) x hx'

theorem PL.ofKL {α : Type} {m : SMonad Unit α} (h : KL m) : PL m := fun σ hl x hx => hl.of_KL h hx

theorem PL.ofKB {α : Type} {m : SMonad Unit α} (h : KB m) : PL m := PL.ofKL (KL.ofKB h)

theorem PL.pure {α : Type} (a : α) : PL (Pure.pure a : SMonad Unit α) := PL.ofKL (KL.pure a)

theorem PL.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : PL m) : PL (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact PL.pure _

theorem PL.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, PL (f a)) (o : Option α) :
    PL (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact PL.pure _
  | some a => exact h a

/-- **`schedContextCancelYieldTo`** clears both ends of the yield link: the context's `scYieldFrom` and the thread's
`tcbYieldTo` (the link says they name each other, so nothing else points at either). -/
theorem PL.cancelYieldTo (t : ObjRef) : PL (Fl4SpecA64.schedContextCancelYieldTo t : SMonad Unit Unit) := by
  intro σ hl x hx
  unfold Fl4SpecA64.schedContextCancelYieldTo getTcbObjRef setScObjRef setTcbObjRef at hx
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨tc, htc, e⟩ := threadGet_memF h1
  have eo : o = tc.tcbYieldTo := (Prod.mk.inj e).1
  have es : s1 = σ := (Prod.mk.inj e).2
  rw [es, eo] at h2
  cases hyt : tc.tcbYieldTo with
  | none =>
    rw [hyt] at h2
    have e2 : x = ((), σ) := h2
    rw [e2]; exact hl
  | some sc =>
    rw [hyt] at h2
    obtain ⟨⟨u, s2⟩, w1, w2⟩ := bind_mem h2
    obtain ⟨y, k, hk, e1⟩ := updateSchedContext_mem w1
    have e1' : s2 = updHeap σ sc (.schedContext (scYieldFromUpdate (fun _ => none) y) k) := (Prod.mk.inj e1).2
    rw [e1'] at w2
    obtain ⟨tc2, htc2, e3⟩ := threadSet_memF w2
    have hts : sc ≠ t := by
      rintro rfl
      rw [hk] at htc
      cases htc
    have htc2' : σ.kheap t = some (.tcb tc2) := by
      rw [upd_ne hts.symm] at htc2
      exact htc2
    have htt : tc2 = tc := by
      rw [htc] at htc2'
      exact (KernelObject.tcb.inj (Option.some.inj htc2')).symm
    subst htt
    rw [e3]
    have lk0 : LK0 σ (updHeap (updHeap σ sc (.schedContext (scYieldFromUpdate (fun _ => none) y) k)) t
        (.tcb (tcbYieldToUpdate (fun _ => none) tc2))) := by
      refine (LK0.write (new := .schedContext (scYieldFromUpdate (fun _ => none) y) k) hk
        (fun y' k' e => by cases e; exact ⟨y, k, rfl, rfl⟩)
        (fun y' k' e => by cases e; exact ⟨_, _, rfl, rfl⟩) (fun _ e => by cases e) (fun _ e => by cases e)).trans ?_
      exact LK0.write htc2 (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)
        (fun _ e => by cases e)
    have cap : CapKeepS σ (updHeap (updHeap σ sc (.schedContext (scYieldFromUpdate (fun _ => none) y) k)) t
        (.tcb (tcbYieldToUpdate (fun _ => none) tc2))) := fun c _ hav =>
      avail_write (new := .schedContext (scYieldFromUpdate (fun _ => none) y) k) hk
        ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c
        (avail_write (new := .tcb (tcbYieldToUpdate (fun _ => none) tc2)) htc2
          ⟨rfl, fun _ => ⟨tc2, rfl⟩, fun _ _ e => by cases e⟩ c hav)
    obtain ⟨y0, k0, hy0, hy0s⟩ := hl.yl.yBwd t tc2 sc htc hyt
    have hyy : y0 = y := by
      rw [hk] at hy0
      exact (KernelObject.schedContext.inj (Option.some.inj hy0)).1.symm
    subst hyy
    refine hl.of_LK0 lk0 cap ⟨?_, ?_⟩
    · intro sc' y' k' t' h1 h2'
      have ha : sc' ≠ t := by
        rintro rfl
        rw [upd_eq] at h1
        cases h1
      rw [upd_ne ha] at h1
      by_cases b : sc' = sc
      · subst b
        rw [upd_eq] at h1
        have := (KernelObject.schedContext.inj (Option.some.inj h1)).1
        subst this
        simp [scYieldFromUpdate] at h2'
      · rw [upd_ne b] at h1
        obtain ⟨x2, hx2, hxy⟩ := hl.yl.yFwd sc' y' k' t' h1 h2'
        have hct : t' ≠ t := by
          rintro rfl
          rw [htc] at hx2
          cases hx2
          rw [hyt] at hxy
          exact b (Option.some.inj hxy).symm
        have hcs : t' ≠ sc := by
          rintro rfl
          rw [hk] at hx2
          cases hx2
        exact ⟨x2, by rw [upd_ne hct, upd_ne hcs]; exact hx2, hxy⟩
    · intro t' x' sc' h1 h2'
      by_cases a : t' = t
      · subst a
        rw [upd_eq] at h1
        have := KernelObject.tcb.inj (Option.some.inj h1)
        subst this
        simp [tcbYieldToUpdate] at h2'
      · rw [upd_ne a] at h1
        have hb : t' ≠ sc := by
          rintro rfl
          rw [upd_eq] at h1
          cases h1
        rw [upd_ne hb] at h1
        obtain ⟨y2, k2, hy2, hys⟩ := hl.yl.yBwd t' x' sc' h1 h2'
        by_cases c : sc' = sc
        · subst c
          rw [hk] at hy2
          have := (KernelObject.schedContext.inj (Option.some.inj hy2)).1
          subst this
          rw [hy0s] at hys
          exact absurd (Option.some.inj hys).symm a
        · have hd : sc' ≠ t := by
            rintro rfl
            rw [htc] at hy2
            cases hy2
          exact ⟨y2, k2, by rw [upd_ne hd, upd_ne c]; exact hy2, hys⟩

theorem PL.completeYieldTo (t : ObjRef) : PL (Fl4SpecA64.completeYieldTo t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.completeYieldTo getTcbObjRef
  refine PL.bind (PL.ofKB (KB.threadGet _ _)) fun _ => PL.maybeM (fun sc => ?_) _
  exact PL.bind (PL.ofKB (KB.yieldConsumed _ _)) fun _ => PL.cancelYieldTo _

theorem PL.unbindYieldFrom (sc : ObjRef) : PL (Fl4SpecA64.schedContextUnbindYieldFrom sc : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextUnbindYieldFrom
  exact PL.bind (PL.ofKB (KB.getSchedContext _)) fun _ => PL.maybeM (fun _ => PL.completeYieldTo _) _

theorem PL.unbindFromSc (hS : SchedKeepB) (t : ObjRef) : PL (Fl4SpecA64.unbindFromSc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.unbindFromSc getTcbObjRef
  refine PL.bind (PL.ofKB (KB.threadGet _ _)) fun o => PL.bind
    (PL.maybeM (fun _ => PL.ofKB (KB.schedContextUnbindTcb hS _)) _) fun _ =>
    PL.maybeM (fun _ => PL.bind (PL.ofKB (KB.getSchedContext _)) fun _ =>
      PL.maybeM (fun _ => PL.completeYieldTo _) _) _

theorem PL.suspend (hS : SchedKeepB) (t : ObjRef) : PL (Fl4SpecA64.suspend t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.suspend
  refine PL.bind (PL.ofKL (KL.cancelIpc t)) fun _ => ?_
  unfold getThreadState updateRestartPc
  refine PL.bind (PL.ofKB (KB.threadGet _ _)) fun _ => PL.bind (PL.ofKB (KB.when (KB.asUser _ _))) fun _ =>
    PL.bind (PL.ofKB (KB.tcbSchedAction _ _)) fun _ => PL.bind (PL.ofKB (KB.tcbReleaseRemove _)) fun _ =>
    PL.bind (PL.cancelYieldTo _) fun _ => ?_
  exact PL.ofKL (KL.setState t .inactive)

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

/-- The thread hook of a final thread cap (`fl4CancelRun`, then the end of the VCPU's run) keeps `Links`. -/
theorem KL.threadHook (t : ObjRef) : KL ((do
    fl4CancelRun t
    let vOpt ← Fl4SpecA64.archThreadGet ArchTcb.tcbVcpu t
    match vOpt with
    | some v => fl4VcpuEndRun v
    | none => Pure.pure ()) : SMonad Unit Unit) := by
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
    have rest : PL (finaliseCap (.threadCap t) final : SMonad Unit (Cap × Cap)) := by
      unfold finaliseCap
      refine PL.bind (PL.when (PL.ofKB (KB.unbindNotification t))) fun _ => ?_
      refine PL.bind (PL.when (PL.unbindFromSc hS t)) fun _ => ?_
      refine PL.bind (PL.when (PL.suspend hS t)) fun _ => ?_
      exact PL.bind (PL.when (PL.ofKB (KB.prepThreadDel t))) fun _ => PL.pure _
    exact (PL.bind (PL.when (c := final = true) (PL.ofKL (KL.threadHook t))) fun _ => rest) σ h x hx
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
    exact (PL.bind (PL.when (PL.ofKB (KB.schedContextUnbindReply sc))) fun _ =>
      PL.bind (PL.when (PL.unbindYieldFrom sc)) fun _ =>
      PL.bind (PL.when (PL.ofKB (KB.schedContextSetInactive sc))) fun _ => PL.pure _) s2 L2 x g2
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
