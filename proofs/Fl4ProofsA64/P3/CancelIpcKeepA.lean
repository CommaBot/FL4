/-
P3 (AArch64): the spec frame of l4v `cancel_ipc` (every arm but `BlockedOnReply`).

`CancelKeepA σ σ'`: every object that is not a TCB, an SC, an endpoint, a notification or a
reply is kept; a TCB changes only its state and fault; an SC changes only its reply list; the
user memory is kept. **`cancelIpc_keepA`**: under the hypotheses of `cancel_ipc_rel` (spec side),
`cancelIpc t σ` has one outcome and it is `CancelKeepA`-related to `σ`. With `cancel_ipc_footA`
it carries the relations that read caps, MCPs, yield links and IPC buffers across a cancellation.

No named premise.
-/
import Fl4ProofsA64.P3.IpcCancelA

namespace Fl4ProofsA64.P3.Endp
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Notif

noncomputable section

/-- What a cancellation keeps in the spec state (module docstring). -/
structure CancelKeepA (σ σ' : State Unit) : Prop where
  obj : ∀ p o, σ.kheap p = some o → (∀ x, o ≠ .tcb x) → (∀ y n, o ≠ .schedContext y n) →
    (∀ e, o ≠ .endpoint e) → (∀ e, o ≠ .notification e) → (∀ r, o ≠ .reply r) → σ'.kheap p = some o
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    y = { x with tcbState := y.tcbState, tcbFault := y.tcbFault }
  sc : ∀ p y n, σ.kheap p = some (.schedContext y n) → ∃ y', σ'.kheap p = some (.schedContext y' n) ∧
    y' = { y with scReplies := y'.scReplies }
  mem : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem CancelKeepA.refl (σ : State Unit) : CancelKeepA σ σ :=
  ⟨fun _ _ h _ _ _ _ _ => h, fun _ x h => ⟨x, h, by cases x; rfl⟩, fun _ y _ h => ⟨y, h, by cases y; rfl⟩, rfl⟩

private theorem tcb_with_transA {x y z : Tcb} (h1 : y = { x with tcbState := y.tcbState, tcbFault := y.tcbFault })
    (h2 : z = { y with tcbState := z.tcbState, tcbFault := z.tcbFault }) :
    z = { x with tcbState := z.tcbState, tcbFault := z.tcbFault } := by
  cases x; cases y; cases z
  simp only [Tcb.mk.injEq] at h1 h2 ⊢
  simp_all

private theorem sc_with_transA {x y z : SchedContext} (h1 : y = { x with scReplies := y.scReplies })
    (h2 : z = { y with scReplies := z.scReplies }) : z = { x with scReplies := z.scReplies } := by
  cases x; cases y; cases z
  simp only [SchedContext.mk.injEq] at h1 h2 ⊢
  simp_all

theorem CancelKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : CancelKeepA σ1 σ2) (h2 : CancelKeepA σ2 σ3) :
    CancelKeepA σ1 σ3 := by
  refine ⟨fun p o hp a b c d e => h2.obj p o (h1.obj p o hp a b c d e) a b c d e, fun p x hp => ?_,
    fun p y n hp => ?_, h2.mem.trans h1.mem⟩
  · obtain ⟨y, hy, ey⟩ := h1.tcb p x hp
    obtain ⟨z, hz, ez⟩ := h2.tcb p _ hy
    exact ⟨z, hz, tcb_with_transA ey ez⟩
  · obtain ⟨y', hy, ey⟩ := h1.sc p y n hp
    obtain ⟨z, hz, ez⟩ := h2.sc p _ n hy
    exact ⟨z, hz, sc_with_transA ey ez⟩

theorem CancelKeepA.of_kheap {σ σ' : State Unit} (hk : σ'.kheap = σ.kheap)
    (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : CancelKeepA σ σ' :=
  ⟨fun _ _ h _ _ _ _ _ => by rw [hk]; exact h, fun _ x h => ⟨x, by rw [hk]; exact h, by cases x; rfl⟩,
    fun _ y _ h => ⟨y, by rw [hk]; exact h, by cases y; rfl⟩, hm⟩

theorem CancelKeepA.stsAct (σ : State Unit) (t : ObjRef) : CancelKeepA σ (Notif.stsAct σ t) :=
  CancelKeepA.of_kheap (stsAct_kheap σ t) (by rw [stsAct_ms])

/-- An update of a TCB's state and fault. -/
theorem CancelKeepA.updTcb {σ : State Unit} {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x))
    (hy : y = { x with tcbState := y.tcbState, tcbFault := y.tcbFault }) :
    CancelKeepA σ (updK σ p (.tcb y)) := by
  refine ⟨fun q o hq a _ _ _ _ => ?_, fun q x' hq => ?_, fun q y' n hq => ?_, rfl⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hq; cases hq; exact a x rfl
    rw [updK_kheap, Function.update_of_ne e]; exact hq
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact ⟨y, by rw [updK_kheap, Function.update_self], hy⟩
    · exact ⟨x', by rw [updK_kheap, Function.update_of_ne e]; exact hq, by cases x'; rfl⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hq; cases hq
    exact ⟨y', by rw [updK_kheap, Function.update_of_ne e]; exact hq, by cases y'; rfl⟩

/-- An update of an endpoint, notification or reply by an object of the same kind. -/
theorem CancelKeepA.updIpc {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hk : σ.kheap p = some o)
    (ho : (∃ e, o = .endpoint e) ∨ (∃ e, o = .notification e) ∨ (∃ r, o = .reply r))
    (ho' : (∀ x, o' ≠ .tcb x) ∧ ∀ y n, o' ≠ .schedContext y n) :
    CancelKeepA σ (updK σ p o') := by
  refine ⟨fun q o2 hq _ _ c d e => ?_, fun q x' hq => ?_, fun q y' n hq => ?_, rfl⟩
  · have ne : q ≠ p := fun ne => by
      subst ne; rw [hk] at hq; cases hq
      rcases ho with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨r, rfl⟩
      · exact c e' rfl
      · exact d e' rfl
      · exact e r rfl
    rw [updK_kheap, Function.update_of_ne ne]; exact hq
  · have ne : q ≠ p := fun ne => by
      subst ne; rw [hk] at hq; cases hq
      rcases ho with ⟨e', h⟩ | ⟨e', h⟩ | ⟨r, h⟩ <;> cases h
    exact ⟨x', by rw [updK_kheap, Function.update_of_ne ne]; exact hq, by cases x'; rfl⟩
  · have ne : q ≠ p := fun ne => by
      subst ne; rw [hk] at hq; cases hq
      rcases ho with ⟨e', h⟩ | ⟨e', h⟩ | ⟨r, h⟩ <;> cases h
    exact ⟨y', by rw [updK_kheap, Function.update_of_ne ne]; exact hq, by cases y'; rfl⟩

/-- What the non-reply arms also keep: every SC object, and every reply's `reply_sc`. -/
structure StackKeepA (σ σ' : State Unit) : Prop where
  sc : ∀ p y n, σ.kheap p = some (.schedContext y n) → σ'.kheap p = some (.schedContext y n)
  reply : ∀ p r', σ'.kheap p = some (.reply r') → ∃ r, σ.kheap p = some (.reply r) ∧ r'.replySc = r.replySc

theorem StackKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : StackKeepA σ1 σ2) (h2 : StackKeepA σ2 σ3) :
    StackKeepA σ1 σ3 :=
  ⟨fun p y n h => h2.sc p y n (h1.sc p y n h), fun p r h => by
    obtain ⟨r2, h2', e2⟩ := h2.reply p r h
    obtain ⟨r1, h1', e1⟩ := h1.reply p r2 h2'
    exact ⟨r1, h1', e2.trans e1⟩⟩

theorem StackKeepA.stsAct (σ : State Unit) (t : ObjRef) : StackKeepA σ (Notif.stsAct σ t) :=
  ⟨fun _ _ _ h => by rw [stsAct_kheap]; exact h, fun _ r h => ⟨r, by rw [stsAct_kheap] at h; exact h, rfl⟩⟩

/-- An update of an object that is not an SC, by one that is not an SC; a reply keeps its `reply_sc`. -/
theorem StackKeepA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hk : σ.kheap p = some o)
    (ho : ∀ y n, o ≠ .schedContext y n)
    (hr : ∀ r', o' = .reply r' → ∃ r, o = .reply r ∧ r'.replySc = r.replySc) :
    StackKeepA σ (updK σ p o') := by
  refine ⟨fun q y n hq => ?_, fun q r' hq => ?_⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hq; cases hq; exact ho y n rfl
    rw [updK_kheap, Function.update_of_ne e]; exact hq
  · by_cases e : q = p
    · subst e
      rw [updK_kheap, Function.update_self] at hq
      cases hq
      obtain ⟨r, h, he⟩ := hr r' rfl
      exact ⟨r, by rw [hk, h], he⟩
    · rw [updK_kheap, Function.update_of_ne e] at hq
      exact ⟨r', hq, rfl⟩

/-- A thread state with no pending IPC. -/
def IpcFreeA (ts : ThreadState) : Prop :=
  (∀ e d, ts ≠ .blockedOnSend e d) ∧ (∀ e r d, ts ≠ .blockedOnReceive e r d) ∧
    (∀ n, ts ≠ .blockedOnNotification n) ∧ (∀ r, ts ≠ .blockedOnReply r)

theorem IpcFreeA.inactive : IpcFreeA .inactive :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- **The spec frame of `cancel_ipc`** (module docstring). -/
theorem cancelIpc_keepA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hnr : ∀ r, x.tcbState ≠ .blockedOnReply r)
    (hE : ∀ e', epBlocked x.tcbState = some e' → ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' →
      ∃ z, σ.kheap n' = some (.notification z) ∧ t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ t) :
    ∃ σ', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧ CancelKeepA σ σ' ∧ StackKeepA σ σ' ∧
      ∃ y, σ'.kheap t = some (.tcb y) ∧ IpcFreeA y.tcbState := by
  let σ1 := updK σ t (.tcb { x with tcbFault := none })
  have k1 : CancelKeepA σ σ1 := CancelKeepA.updTcb hk rfl
  have hk1 : σ1.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ1, updK_kheap, Function.update_self]
  have tcbS : ∀ (τ : State Unit) (p : ObjRef) (a b : Tcb), τ.kheap p = some (.tcb a) →
      StackKeepA τ (updK τ p (.tcb b)) := fun τ p a b h =>
    StackKeepA.upd h (fun _ _ e => by cases e) (fun _ e => by cases e)
  have s1 : StackKeepA σ σ1 := tcbS σ t _ _ hk
  -- the endpoint arms
  have ep_arm : ∀ e (ro : Option ObjRef),
      ((∃ d, x.tcbState = .blockedOnSend e d ∧ ro = none) ∨ (∃ d, x.tcbState = .blockedOnReceive e ro d)) →
      ∃ σ', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧ CancelKeepA σ σ' ∧ StackKeepA σ σ' ∧
      ∃ y, σ'.kheap t = some (.tcb y) ∧ IpcFreeA y.tcbState := by
    intro e ro hcase
    have hb : epBlocked x.tcbState = some e := by
      rcases hcase with ⟨d, hs, -⟩ | ⟨d, hs⟩ <;> rw [hs] <;> rfl
    obtain ⟨z, hkz, hq⟩ := hE e hb
    have het : e ≠ t := by intro h; rw [h, hk] at hkz; cases hkz
    have hkz1 : σ1.kheap e = some (.endpoint z) := by
      simp only [σ1, updK_kheap, Function.update_of_ne het]; exact hkz
    have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
    let σ2 := updK σ1 e (.endpoint (epDeq z t))
    have k2 : CancelKeepA σ1 σ2 := CancelKeepA.updIpc (o' := .endpoint (epDeq z t)) hkz1 (Or.inl ⟨z, rfl⟩) ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
      simp only [σ2, updK_kheap, Function.update_of_ne het.symm]; exact hk1
    have s2 : StackKeepA σ1 σ2 := StackKeepA.upd (o' := .endpoint (epDeq z t)) hkz1 (fun _ _ e => by cases e)
      (fun _ e => by cases e)
    cases ro with
    | none =>
      refine ⟨_, cancelIpc_blocked hk none (hcase.imp (fun ⟨d, hs, h⟩ => ⟨e, d, hs, h⟩) fun ⟨d, hs⟩ => ⟨e, d, hs⟩)
        (bci_none hb hdq hk2), ?_⟩
      exact ⟨(k1.trans k2).trans ((CancelKeepA.updTcb hk2 rfl).trans (CancelKeepA.stsAct _ _)),
        (s1.trans s2).trans ((tcbS _ _ _ _ hk2).trans (StackKeepA.stsAct _ _)),
        { { x with tcbFault := none } with tcbState := .inactive },
        by rw [stsAct_kheap, updK_kheap, Function.update_self], IpcFreeA.inactive⟩
    | some r =>
      have hrecv : ∃ d, x.tcbState = .blockedOnReceive e (some r) d := by
        rcases hcase with ⟨d, hs, h⟩ | h
        · cases h
        · exact h
      obtain ⟨d, hs⟩ := hrecv
      obtain ⟨xr, hkr, hback⟩ := hrep x hk e r d hs
      have hrt : r ≠ t := by intro h; rw [h, hk] at hkr; cases hkr
      have hre : r ≠ e := by intro h; rw [h, hkz] at hkr; cases hkr
      have hkr2 : σ2.kheap r = some (.reply xr) := by
        simp only [σ2, σ1, updK_kheap, Function.update_of_ne hre, Function.update_of_ne hrt]; exact hkr
      have hun := replyUnlinkTcb_eq hkr2 hback hk2 (ep := e) (d := d) (by exact hs)
      let σ3 := updK σ2 r (.reply { xr with replyTcb := none })
      have k3 : CancelKeepA σ2 σ3 := CancelKeepA.updIpc (o' := .reply { xr with replyTcb := none }) hkr2 (Or.inr (Or.inr ⟨xr, rfl⟩))
        ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
      have hk3 : σ3.kheap t = some (.tcb { x with tcbFault := none }) := by
        simp only [σ3, updK_kheap, Function.update_of_ne hrt.symm]; exact hk2
      have s3 : StackKeepA σ2 σ3 := StackKeepA.upd (o' := .reply { xr with replyTcb := none }) hkr2
        (fun _ _ e => by cases e) (fun r' e => by cases e; exact ⟨xr, rfl, rfl⟩)
      let σ4 := Notif.stsAct (updK σ3 t (.tcb { { x with tcbFault := none } with tcbState := .inactive })) t
      have k4 : CancelKeepA σ3 σ4 := (CancelKeepA.updTcb hk3 rfl).trans (CancelKeepA.stsAct _ _)
      have hk4 : σ4.kheap t = some (.tcb { { x with tcbFault := none } with tcbState := .inactive }) := by
        simp only [σ4, stsAct_kheap, updK_kheap, Function.update_self]
      have s4 : StackKeepA σ3 σ4 := (tcbS _ _ _ _ hk3).trans (StackKeepA.stsAct _ _)
      refine ⟨_, cancelIpc_blocked hk (some r) (Or.inr ⟨e, d, hs⟩) (bci_reply hb hdq hun hk4), ?_⟩
      exact ⟨(((k1.trans k2).trans k3).trans k4).trans ((CancelKeepA.updTcb hk4 rfl).trans (CancelKeepA.stsAct _ _)),
        (((s1.trans s2).trans s3).trans s4).trans ((tcbS _ _ _ _ hk4).trans (StackKeepA.stsAct _ _)),
        { { { x with tcbFault := none } with tcbState := .inactive } with tcbState := .inactive },
        by rw [stsAct_kheap, updK_kheap, Function.update_self], IpcFreeA.inactive⟩
  rcases hs : x.tcbState with _ | _ | _ | ⟨e, ro, d⟩ | ⟨e, d⟩ | r | n | _ | _
  · exact ⟨_, cancelIpc_plain hk (by intro e d h; rw [hs] at h; cases h) (by intro e r d h; rw [hs] at h; cases h)
      (by intro n h; rw [hs] at h; cases h) (by intro r h; rw [hs] at h; cases h), k1, s1, _, hk1,
      by change IpcFreeA x.tcbState; rw [hs]; exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  · exact ⟨_, cancelIpc_plain hk (by intro e d h; rw [hs] at h; cases h) (by intro e r d h; rw [hs] at h; cases h)
      (by intro n h; rw [hs] at h; cases h) (by intro r h; rw [hs] at h; cases h), k1, s1, _, hk1,
      by change IpcFreeA x.tcbState; rw [hs]; exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  · exact ⟨_, cancelIpc_plain hk (by intro e d h; rw [hs] at h; cases h) (by intro e r d h; rw [hs] at h; cases h)
      (by intro n h; rw [hs] at h; cases h) (by intro r h; rw [hs] at h; cases h), k1, s1, _, hk1,
      by change IpcFreeA x.tcbState; rw [hs]; exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  · exact ep_arm e ro (Or.inr ⟨d, hs⟩)
  · exact ep_arm e none (Or.inl ⟨d, hs, rfl⟩)
  · exact absurd hs (hnr r)
  · obtain ⟨z, hkz, hq⟩ := hN n hs
    have hnt : n ≠ t := by intro h; rw [h, hk] at hkz; cases hkz
    have hkz1 : σ1.kheap n = some (.notification z) := by
      simp only [σ1, updK_kheap, Function.update_of_ne hnt]; exact hkz
    have hdq := tcbNtfnDequeue_eq hkz1 hq
    refine ⟨_, cancelIpc_ntfn hk hs (by
      unfold cancelSignal
      rw [nd_bind_one hdq]
      exact setThreadState_eq _ (by rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hk1)), ?_⟩
    have hkt1 : (updK σ1 n (.notification (ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf z) with
        | [] => Ntfn.idleNtfn
        | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf z))) z))).kheap t = some (.tcb { x with tcbFault := none }) := by
      rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hk1
    refine ⟨?_, (s1.trans (StackKeepA.upd hkz1 (fun _ _ e => by cases e) (fun _ e => by cases e))).trans
      ((tcbS _ _ _ _ hkt1).trans (StackKeepA.stsAct _ _)),
      { { x with tcbFault := none } with tcbState := .inactive },
      by rw [stsAct_kheap, updK_kheap, Function.update_self], IpcFreeA.inactive⟩
    refine (k1.trans (CancelKeepA.updIpc (o' := .notification (ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf z) with
        | [] => Ntfn.idleNtfn
        | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf z))) z)) hkz1 (Or.inr (Or.inl ⟨z, rfl⟩))
        ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩)).trans
      ((CancelKeepA.updTcb (by rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hk1) rfl).trans
        (CancelKeepA.stsAct _ _))
  · exact ⟨_, cancelIpc_plain hk (by intro e d h; rw [hs] at h; cases h) (by intro e r d h; rw [hs] at h; cases h)
      (by intro n h; rw [hs] at h; cases h) (by intro r h; rw [hs] at h; cases h), k1, s1, _, hk1,
      by change IpcFreeA x.tcbState; rw [hs]; exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  · exact ⟨_, cancelIpc_plain hk (by intro e d h; rw [hs] at h; cases h) (by intro e r d h; rw [hs] at h; cases h)
      (by intro n h; rw [hs] at h; cases h) (by intro r h; rw [hs] at h; cases h), k1, s1, _, hk1,
      by change IpcFreeA x.tcbState; rw [hs]; exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

end
end Fl4ProofsA64.P3.Endp
