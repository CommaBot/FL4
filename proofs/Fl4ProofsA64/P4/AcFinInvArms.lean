/-
P4 (DESIGN.md §9), FinInv, AArch64: **every `finaliseCap` arm keeps `K`** (`fl4FinaliseCap_K`), the arch caps other
than the VCPU cap excepted: they are `[W] ArchFinOk`'s, which owes `K` (S4). With `finStable_qcap` this is all `recDel`
asks of `K`. Tags: `SchedKeepK` (`P4/AcFinInvIpc`). No premises.
-/
import Fl4ProofsA64.P4.AcFinInvCancel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem KT.archThreadSet (f : ArchTcb → ArchTcb) (t : ObjRef) :
    KT (Fl4SpecA64.archThreadSet f t : SMonad Unit Unit) := fun σ hk x hx => by
  unfold Fl4SpecA64.archThreadSet at hx
  obtain ⟨⟨tc, s0⟩, h1, g⟩ := bind_mem hx
  obtain ⟨hkt, es⟩ := getsTheTcb_mem h1
  dsimp only at hkt es g
  subst s0
  obtain ⟨-, -, e⟩ := setObject_memC g
  rw [e]
  exact kt_tcb (x' := { tc with tcbArch := f tc.tcbArch }) hk hkt rfl rfl rfl

theorem KT.fpuRelease (t : ObjRef) : KT (Fl4SpecA64.fpuRelease t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.fpuRelease switchLocalFpuOwner saveFpuState loadFpuState setArmCurrentFpuOwner
  refine KT.bind (KT.gets _) fun _ => KT.when ?_
  refine KT.bind (KT.gets _) fun _ => KT.bind (KT.doMachineOp _) fun _ =>
    KT.bind (KT.maybeM (fun _ => KT.bind (KT.doMachineOp _) fun _ => KT.asUser _ _) _) fun _ => ?_
  exact KT.bind (KT.doMachineOp _) fun _ => KT.bind (KT.gets _) fun _ =>
    KT.bind (KT.maybeM (fun _ => KT.archThreadSet _ _) _) fun _ =>
    KT.bind (KT.modify _ fun _ => rfl) fun _ => KT.maybeM (fun _ => KT.archThreadSet _ _) _

theorem prepareThreadDelete_K (t : ObjRef) : KP (prepareThreadDelete t : SMonad Unit Unit) := by
  unfold prepareThreadDelete Fl4SpecA64.archThreadGet
  refine KP.bind (KP.ofFKV (FKV.bind (FKV.getsTheTcb _) fun _ => FKV.pure _)) fun o => ?_
  have f : KP (Fl4SpecA64.fpuRelease t : SMonad Unit Unit) := fun σ h x hx => (KT.fpuRelease t σ h x hx).1
  cases o with
  | none =>
    first
    | exact f
    | exact KP.bind (KP.ofFKV (FKV.pure _)) fun _ => f
  | some v => exact KP.bind (KP.ofFKV (FKV.dissociateVcpuTcb _ _)) fun _ => f

theorem KP.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KP m) : KP (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KP.ofFKV (FKV.pure _)

theorem KT.kp {α : Type} {m : SMonad Unit α} (h : KT m) : KP m := fun σ hk x hx => (h σ hk x hx).1

/-- Unbinding keeps the available caps. -/
theorem unbindMaybeNotification_avail {σ : State Unit} {n : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((unbindMaybeNotification n : SMonad Unit Unit) σ).1) (c : Cap) (hc : Avail σ c) : Avail x.2 c := by
  unfold unbindMaybeNotification getNtfnObjRef getSkObjRef at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨-, es⟩ := getNotification_mem hg
  dsimp only at es hy'
  subst s0
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hb : nt.ntfnBoundTcb with
  | none =>
    rw [hb] at h1
    have e : x = ((), σ) := h1
    rw [e]; exact hc
  | some t =>
    rw [hb] at h1
    change x ∈ ((doUnbindNotification n t : SMonad Unit Unit) σ).1 at h1
    unfold doUnbindNotification setNtfnObjRef updateSkObjRef setTcbObjRef at h1
    obtain ⟨⟨u1, s1⟩, w1, w2⟩ := bind_mem h1
    obtain ⟨⟨nt1, s2⟩, w3, w4⟩ := bind_mem w1
    obtain ⟨hk, es⟩ := getNotification_mem w3
    dsimp only at hk es w4
    subst s2
    obtain ⟨_, -, e1⟩ := setNotification_mem w4
    cases e1
    obtain ⟨tc, htc, e2⟩ := threadSet_memF w2
    rw [e2]
    refine avail_write_fwd (new := .tcb { tc with tcbBoundNotification := none }) htc
      ⟨rfl, fun _ => ⟨tc, rfl⟩, fun _ _ e => by cases e⟩ (fun _ => ⟨_, rfl⟩) (fun _ _ e => by cases e) c ?_
    exact avail_write_fwd (new := .notification (ntfnBoundTcbUpdate (fun _ => none) nt1)) hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ (fun ⟨_, e⟩ => by cases e)
      (fun _ _ e => by cases e) c hc

/-! ## The three arms `fast_finalise` shares -/

theorem replyArm_K (hS : SchedKeepK) (r : ObjRef) : KP (getReplyTcb r >>= fun tptr =>
    match tptr with
    | none => (Pure.pure () : SMonad Unit Unit)
    | some tp => getThreadState tp >>= fun state =>
        match state with
        | .blockedOnReply r => replyRemove tp r
        | _ => cancelIpc tp) := by
  intro σ h x hx
  obtain ⟨⟨o, s0⟩, w1, v1⟩ := bind_mem hx
  have es : s0 = σ := by
    change (o, s0) ∈ ((getReply r >>= fun z => Pure.pure z.replyTcb : SMonad Unit (Option ObjRef)) σ).1 at w1
    obtain ⟨z, hz, h'⟩ := bind_mem w1
    have e := pure_mem h'
    cases e
    exact (getReply_mem hz).2
  subst s0
  cases o with
  | none =>
    have e := pure_mem v1
    rw [e]; exact h
  | some tp =>
    obtain ⟨⟨st, s1⟩, w2, v2⟩ := bind_mem v1
    unfold getThreadState at w2
    obtain ⟨tc, htc, e2⟩ := threadGet_memF w2
    cases e2
    cases hs : tc.tcbState with
    | blockedOnReply r' =>
      dsimp only at v2
      rw [hs] at v2
      exact replyRemove_K hS h htc hs v2
    | _ =>
      dsimp only at v2
      rw [hs] at v2
      exact (cancelIpc_K h v2).1

theorem ntfnArm_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {n : ObjRef} (hn : NamedNtfn σ n)
    {x : Unit × State Unit} (hx : x ∈ ((schedContextMaybeUnbindNtfn n >>= fun _ => unbindMaybeNotification n >>=
      fun _ => cancelAllSignals n : SMonad Unit Unit) σ).1) : FinK x.2 := by
  obtain ⟨⟨u1, s1⟩, w1, v1⟩ := bind_mem hx
  obtain ⟨K1, A1, -⟩ := KT.schedContextMaybeUnbindNtfn n σ h _ w1
  have n1 := hn.mono A1
  obtain ⟨⟨u2, s2⟩, w2, v2⟩ := bind_mem v1
  have K2 := K1.unbindMaybeNotification n1 w2
  exact cancelAllSignals_K hS K2 (n1.mono (unbindMaybeNotification_avail w2)) v2

theorem fastFinalise_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {cap : Cap} (ha : Avail σ cap)
    {final : Bool} {x : Unit × State Unit} (hx : x ∈ ((fastFinalise cap final : SMonad Unit Unit) σ).1) :
    FinK x.2 := by
  cases cap with
  | nullCap =>
    have e := pure_mem (show x ∈ ((Pure.pure () : SMonad Unit Unit) σ).1 from hx)
    rw [e]; exact h
  | replyCap r rr => exact KP.when (replyArm_K hS r) σ h x hx
  | endpointCap p b r =>
    rcases when_mem (show x ∈ ((NonDet.when final (cancelAllIpc p) : SMonad Unit Unit) σ).1 from hx) with w | w
    · exact cancelAllIpc_K hS h ⟨b, r, ha⟩ w
    · rw [w]; exact h
  | notificationCap p b r =>
    rcases when_mem (show x ∈ ((NonDet.when final (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p) : SMonad Unit Unit) σ).1 from hx) with w | w
    · exact ntfnArm_K hS h ⟨b, r, ha⟩ w
    · rw [w]; exact h
  | _ => exact absurd (show x ∈ ((NonDet.fail : SMonad Unit Unit) σ).1 from hx) (by simp [NonDet.fail])

theorem deletingIrqHandler_K (hS : SchedKeepK) (irq : Irq) : KP (deletingIrqHandler irq : SMonad Unit Unit) := by
  intro σ h x hx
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
    exact (fastFinalise_K hS h a w4).emptySlot v4

/-! ## Every arm -/

/-- **`fl4FinaliseCap` keeps `K`**, for every cap but the arch caps `ArchFinOk` covers. -/
theorem fl4FinaliseCap_K (hS : SchedKeepK) {σ : State Unit} (h : FinK σ) {cap : Cap} {slot : CslotPtr}
    (hh : HolderOkA σ slot.1) (hc : capsOfState σ slot = some cap)
    (harch : ∀ a, cap = .archObjectCap a → ∃ v, a = .vcpuCap v) {final : Bool} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ (fl4FinaliseCap cap final σ).1) : FinK x.2 := by
  have ha : Avail σ cap := ⟨slot, hh, hc⟩
  have ret : ∀ {α β : Type} (m : SMonad Unit α) (g : α → β), KP m → KP (NonDet.liftM g m) := fun m g hm =>
    KP.bind hm fun _ => KP.ofFKV (FKV.pure _)
  have pur : ∀ (v : Cap × Cap), x ∈ ((Pure.pure v : SMonad Unit (Cap × Cap)) σ).1 → FinK x.2 := fun v w => by
    rw [pure_mem w]; exact h
  cases cap with
  | nullCap => exact pur _ hx
  | untypedCap => exact pur _ hx
  | domainCap => exact pur _ hx
  | schedControlCap => exact pur _ hx
  | irqControlCap => exact pur _ hx
  | cnodeCap => exact pur _ hx
  | zombie p b n =>
    exact (KP.bind (KP.ofFKV (FKV.assert _)) fun _ => KP.ofFKV (FKV.pure _) : KP
      (NonDet.assert (final = true) >>= fun _ => (Pure.pure (Cap.zombie p b n, Cap.nullCap) : SMonad Unit _))) σ h x hx
  | replyCap r rr => exact ret _ _ (KP.when (replyArm_K hS r)) σ h x hx
  | endpointCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (cancelAllIpc p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    rcases when_mem w with w' | w'
    · exact cancelAllIpc_K hS h ⟨b, r, ha⟩ w'
    · cases w'; exact h
  | notificationCap p b r =>
    obtain ⟨⟨u, s⟩, w, v⟩ := bind_mem (show x ∈ ((NonDet.when final (schedContextMaybeUnbindNtfn p >>= fun _ =>
      unbindMaybeNotification p >>= fun _ => cancelAllSignals p) >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.nullCap) : SMonad Unit _)) σ).1 from hx)
    rw [pure_mem v]
    rcases when_mem w with w' | w'
    · exact ntfnArm_K hS h ⟨b, r, ha⟩ w'
    · cases w'; exact h
  | threadCap t =>
    have rest : KP (finaliseCap (.threadCap t) final : SMonad Unit (Cap × Cap)) := by
      unfold finaliseCap
      refine KP.bind (KP.when fun s hs y hy => hs.unbindNotification hy) fun _ => ?_
      refine KP.bind (KP.when (KT.unbindFromSc hS t).kp) fun _ => ?_
      refine KP.bind (KP.when fun s hs y hy => suspend_K hs hy) fun _ => ?_
      exact KP.bind (KP.when (prepareThreadDelete_K t)) fun _ => KP.ofFKV (FKV.pure _)
    refine (KP.bind (KP.when ?_) fun _ => rest) σ h x hx
    unfold fl4CancelRun Fl4SpecA64.archThreadGet getRunVcpu
    refine KP.bind (KP.ofFKV ?_) fun _ => KP.bind (KP.ofFKV (FKV.bind (FKV.getsTheTcb _) fun _ => FKV.pure _)) fun o => ?_
    · refine FKV.bind (FKV.same fun _ _ w => by obtain ⟨_, -, e⟩ := threadGet_memF w; rw [e]) fun o => ?_
      cases o with
      | none => exact FKV.pure _
      | some v =>
        unfold fl4VcpuExtUpdate
        exact FKV.bind (FKV.bind (FKV.getVcpu _) fun _ => FKV.setVcpu _ _) fun _ => FKV.setRunVcpu _ _
    · cases o with
      | none => exact KP.ofFKV (FKV.pure _)
      | some v => exact fl4VcpuEndRun_K v
  | schedContextCap sc n =>
    refine (?_ : KP (finaliseCap (.schedContextCap sc n) final : SMonad Unit (Cap × Cap))) σ h x hx
    unfold finaliseCap
    exact KP.bind (KP.when (KT.schedContextUnbindAllTcbs hS sc).kp) fun _ =>
      KP.bind (KP.when (KT.schedContextUnbindNtfn sc).kp) fun _ =>
      KP.bind (KP.when (KT.schedContextUnbindReply sc).kp) fun _ =>
      KP.bind (KP.when (KT.schedContextUnbindYieldFrom sc).kp) fun _ =>
      KP.bind (KP.when (KT.schedContextSetInactive sc).kp) fun _ => KP.ofFKV (FKV.pure _)
  | irqHandlerCap i =>
    refine (?_ : KP (if final then deletingIrqHandler i >>= fun _ =>
      (Pure.pure (Cap.nullCap, Cap.irqHandlerCap i) : SMonad Unit _)
      else Pure.pure (Cap.nullCap, Cap.nullCap))) σ h x hx
    split
    · exact KP.bind (deletingIrqHandler_K hS i) fun _ => KP.ofFKV (FKV.pure _)
    · exact KP.ofFKV (FKV.pure _)
  | archObjectCap a =>
    obtain ⟨v, rfl⟩ := harch a rfl
    exact vcpuArm_K v σ final h x hx

end

end Fl4ProofsA64.P4
