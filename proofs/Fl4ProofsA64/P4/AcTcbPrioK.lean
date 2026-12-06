/-
P4 (DESIGN.md §9), S2c, AArch64: **`FinK` through the scheduling tail of `threadControlSched`** (row c3, closing `hKt`).

`setPriority` of a thread blocked on an endpoint / notification reorders that queue (`reorderEp` / `reorderNtfn`):
the queue's member set becomes `qs ∪ {t}`, so `FinK` (`AcInvQcapA.epCap`/`ntfnCap`: every queued thread is blocked on the
object) is kept exactly when `t` is already queued -- the blocked ⇒ queued fact (`AcInvQA.blkEp` / `blkNtfn`) at the target
thread, which is `BlkAt` here.  Named premise: `BlkAt σ target` at the entry of the tail (`BlkAt.of_inv` from `AcInvQA`).
Everything else in the tail (`setMcpriority`, SC bind / unbind, rescheduling, `fl4SchedContextResume`) is `KT`.
-/
import Fl4ProofsA64.P4.AcTcbPrio

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-! ### A frame-constant step keeps `K` and the thread states (`KT`) -/

theorem KT.of_isFC {α : Type} (m : SMonad Unit α) [h : IsFC m] : KT m := fun σ hk x hx => by
  obtain ⟨o, a⟩ := KS.of_frameC h.fc σ x hx
  exact ⟨hk.keep o fun c _ => (a c).1, fun c => (a c).2, fun u tc hu => o.tcb u tc hu⟩

theorem KT.ite {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Unit α} (h1 : KT m1) (h2 : KT m2) :
    KT (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem releaseEnqueue_kt (t : ObjRef) : KT (tcbReleaseEnqueue t : SMonad Unit Unit) := by
  unfold tcbReleaseEnqueue setReleaseQueue
  exact KT.bind (KT.gets _) fun _ => KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.modify _ fun _ => rfl) fun _ =>
    KT.when (KT.modify _ fun _ => rfl)

theorem postpone_kt (p : ObjRef) : KT (postpone p : SMonad Unit Unit) := by
  unfold postpone
  exact KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.assertOpt _) fun _ =>
    KT.bind (KT.tcbSchedAction _ _) fun _ => KT.bind (releaseEnqueue_kt _) fun _ => KT.modify _ fun _ => rfl

theorem fl4SchedContextResume_kt (p : ObjRef) : KT (fl4SchedContextResume p : SMonad Unit Unit) := by
  unfold fl4SchedContextResume
  refine KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.assertOpt _) fun _ => KT.bind (KT.gets _) fun _ =>
    KT.when ?_
  refine KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.of_isFC _) fun _ =>
    KT.when ?_
  exact KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.of_isFC _) fun _ => KT.bind (KT.of_isFC _) fun _ =>
    KT.bind (KT.assert _) fun _ => postpone_kt p

theorem fl4TcbBindSc_kt (sc t : ObjRef) : KT (fl4TcbBindSc sc t : SMonad Unit Unit) := by
  unfold fl4TcbBindSc setTcbObjRef setScObjRef
  exact KT.bind (KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ =>
    KT.bind (KT.updateSchedContext _ _) fun _ => KT.bind (KT.of_isFC _) fun _ =>
    KT.bind (fl4SchedContextResume_kt _) fun _ => KT.bind (KT.gets _) fun _ =>
    KT.when (KT.bind (KT.tcbSchedAction _ _) fun _ => KT.resched schedKeepK)

theorem unbindOwn_kt (t : ObjRef) : KT (unbindOwn t : SMonad Unit Unit) := by
  unfold unbindOwn getTcbObjRef
  exact KT.bind (KT.threadGet _ _) fun o => KT.maybeM (fun sc => KT.schedContextUnbindTcb schedKeepK sc) o

/-! ### `tcbAppend` -/

theorem mapM_getsThe_same {α β : Type} [Nonempty β] {f : α → RMonad Unit β} :
    ∀ (l : List α) (s : State Unit) (vals : List β) (s2 : State Unit),
      (vals, s2) ∈ (NonDet.mapM (fun t' => NonDet.getsThe (f t')) l s).1 → s2 = s
  | [], s, vals, s2, h => (Prod.mk.inj (pure_mem h)).2
  | _ :: l, s, vals, s2, h => by
    obtain ⟨⟨b, sb⟩, hb, hb2⟩ := bind_mem h
    have eb : sb = s := (getsThe_mem' hb).2
    subst eb
    obtain ⟨⟨bs, sc⟩, hc, hc2⟩ := bind_mem hb2
    have ec := mapM_getsThe_same l _ bs sc hc
    subst ec
    exact (Prod.mk.inj (pure_mem hc2)).2

theorem orderedInsert_spec {α β : Type} [Nonempty β] {t : α} {ts : List α} {f : α → RMonad Unit β}
    {R : β → β → Prop} {s : State Unit} {y : List α × State Unit}
    (h : y ∈ ((orderedInsert t ts f R : SMonad Unit (List α)) s).1) : y.2 = s ∧ ∀ u ∈ y.1, u ∈ ts ∨ u = t := by
  unfold orderedInsert at h
  obtain ⟨⟨val, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = s := (getsThe_mem' h1).2
  subst e1
  obtain ⟨⟨vals, s2⟩, h3, h4⟩ := bind_mem h2
  have e2 : s2 = s1 := mapM_getsThe_same ts s1 vals s2 h3
  subst e2
  obtain ⟨⟨zip, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h5)
  obtain ⟨⟨zip', s4⟩, h7, h8⟩ := bind_mem h6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem h7)
  have hy := pure_mem h8
  subst hy
  refine ⟨rfl, fun u hu => ?_⟩
  simp only [List.mem_map, List.mem_append, List.mem_singleton] at hu
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hu
  have hz : ∀ z ∈ List.takeWhile (fun x => decide (R x.2 val)) (ts.zip vals) ++
      List.dropWhile (fun x => decide (R x.2 val)) (ts.zip vals), z ∈ ts.zip vals := fun z hz => by
    rwa [List.takeWhile_append_dropWhile] at hz
  rcases hab with (hab | hab) | hab
  · exact Or.inl (List.of_mem_zip (hz _ (List.mem_append_left _ hab))).1
  · exact Or.inr (Prod.mk.inj hab).1
  · exact Or.inl (List.of_mem_zip (hz _ (List.mem_append_right _ hab))).1

theorem tcbAppend_spec {t : ObjRef} {qs : List ObjRef} {s : State Unit} {y : List ObjRef × State Unit}
    (h : y ∈ ((tcbAppend t qs : SMonad Unit (List ObjRef)) s).1) : y.2 = s ∧ ∀ u ∈ y.1, u ∈ qs ∨ u = t :=
  orderedInsert_spec h

/-! ### Queue reorder keeps `K` when the thread is queued -/

theorem reorderEp_K {σ : State Unit} {ep t : ObjRef} {y : Unit × State Unit} (hk : FinK σ)
    (hq : ∃ e, σ.kheap ep = some (.endpoint e) ∧ t ∈ e.epQueue)
    (h : y ∈ ((reorderEp ep t : SMonad Unit Unit) σ).1) : FinK y.2 := by
  unfold reorderEp at h
  obtain ⟨⟨e0, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getEndpoint_mem hy1
  simp only at hk1 e1
  subst e1
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨hne, e2⟩ := hy2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨⟨qs, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy3)
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨-, e4⟩ := hy4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨qs', s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy5)
  obtain ⟨⟨qs'', s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨e6, hm⟩ := tcbAppend_spec hy6
  simp only at e6 hm
  subst e6
  obtain ⟨old, hold, e7⟩ := setEndpoint_mem h6
  rw [e7]
  obtain ⟨e', he', ht⟩ := hq
  have ee : e' = e0 := KernelObject.endpoint.inj (Option.some.inj (he'.symm.trans hk1))
  refine hk.setEp hold fun hn u hu => ?_
  obtain ⟨y0, hy0, hu0⟩ := hk.ofEp hn
  have h0 : y0 = e0 := KernelObject.endpoint.inj (Option.some.inj (hy0.symm.trans hk1))
  have hu2 : u ∈ qs'' := by
    cases e0 with
    | idleEP => exact absurd rfl hne
    | sendEP _ => exact hu
    | recvEP _ => exact hu
  have hu' : u ∈ e0.epQueue := by
    rcases hm u hu2 with hm1 | hm2
    · exact (List.mem_filter.1 hm1).1
    · rw [hm2, ← ee]; exact ht
  obtain ⟨x, hx, hs⟩ := hu0 u (h0 ▸ hu')
  refine ⟨x, hx, ?_⟩
  subst h0
  cases y0 with
  | idleEP => exact absurd rfl hne
  | sendEP _ => exact hs
  | recvEP _ => exact hs

theorem reorderNtfn_K {σ : State Unit} {n t : ObjRef} {y : Unit × State Unit} (hk : FinK σ)
    (hq : ∃ e q, σ.kheap n = some (.notification e) ∧ e.ntfnObj = .waitingNtfn q ∧ t ∈ q)
    (h : y ∈ ((reorderNtfn n t : SMonad Unit Unit) σ).1) : FinK y.2 := by
  unfold reorderNtfn at h
  obtain ⟨⟨e0, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk1, e1⟩ := getNotification_mem hy1
  simp only at hk1 e1
  subst e1
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨hw, e2⟩ := hy2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨⟨qs, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy3)
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨-, e4⟩ := hy4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨qs', s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy5)
  obtain ⟨⟨qs'', s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨e6, hm⟩ := tcbAppend_spec hy6
  simp only at e6 hm
  subst e6
  obtain ⟨old, hold, e7⟩ := setNotification_mem h6
  rw [e7]
  obtain ⟨e', q0, he', hobj, ht⟩ := hq
  have ee : e' = e0 := KernelObject.notification.inj (Option.some.inj (he'.symm.trans hk1))
  have hobj0 : e0.ntfnObj = .waitingNtfn q0 := by rw [← ee]; exact hobj
  have hq0 : ntfnQueueOf e0 = q0 := by simp [ntfnQueueOf, hobj0, Ntfn.ntfnQueue]
  refine hk.setNtfn hold (fun hn q hq' u hu => ?_) (fun hn t' ht' => ?_)
  · obtain ⟨y0, hy0, h1', -⟩ := hk.ofNtfn hn
    have h0 : y0 = e0 := KernelObject.notification.inj (Option.some.inj (hy0.symm.trans hk1))
    have hqq : qs'' = q := Ntfn.waitingNtfn.inj hq'
    subst hqq
    have hu' : u ∈ q0 := by
      rcases hm u hu with hm1 | hm2
      · rw [← hq0]; exact (List.mem_filter.1 hm1).1
      · rw [hm2]; exact ht
    exact h1' q0 (by rw [h0]; exact hobj0) u hu'
  · obtain ⟨y0, hy0, -, h2'⟩ := hk.ofNtfn hn
    have h0 : y0 = e0 := KernelObject.notification.inj (Option.some.inj (hy0.symm.trans hk1))
    subst h0
    exact h2' t' ht'

/-! ### `BlkAt` and `setPriority` -/

/-- The thread `t` is queued where it is blocked (`AcInvQA.blkEp` / `blkNtfn` at one thread). -/
structure BlkAt (σ : State Unit) (t : ObjRef) : Prop where
  ep : ∀ x e, σ.kheap t = some (.tcb x) → epBlocked x.tcbState = some e →
    ∃ y, σ.kheap e = some (.endpoint y) ∧ t ∈ y.epQueue
  ntfn : ∀ x n, σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnNotification n →
    ∃ y q, σ.kheap n = some (.notification y) ∧ y.ntfnObj = .waitingNtfn q ∧ t ∈ q

theorem BlkAt.of_inv {σ : State Unit} (h : AcInvQA σ) (t : ObjRef) : BlkAt σ t :=
  ⟨fun x e hk he => h.blkEp t x e hk he, fun x n hk hs => h.blkNtfn t x n hk hs⟩

theorem BlkAt.threadSet {σ : State Unit} {t : ObjRef} {x : Tcb} {f : Tcb → Tcb} (hs : ∀ x, (f x).tcbState = x.tcbState)
    (hold : σ.kheap t = some (.tcb x)) (h : BlkAt σ t) : BlkAt (updHeap σ t (.tcb (f x))) t where
  ep x' e hx he := by
    have hx' : x' = f x := by
      have := hx; rw [upd_eq] at this; exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    subst hx'
    rw [hs] at he
    obtain ⟨y, hy, hm⟩ := h.ep x e hold he
    have hne : e ≠ t := by rintro rfl; rw [hold] at hy; cases hy
    exact ⟨y, by rw [upd_ne hne]; exact hy, hm⟩
  ntfn x' n hx hb := by
    have hx' : x' = f x := by
      have := hx; rw [upd_eq] at this; exact (KernelObject.tcb.inj (Option.some.inj this)).symm
    subst hx'
    rw [hs] at hb
    obtain ⟨y, q, hy, ho, hm⟩ := h.ntfn x n hold hb
    have hne : n ≠ t := by rintro rfl; rw [hold] at hy; cases hy
    exact ⟨y, q, by rw [upd_ne hne]; exact hy, ho, hm⟩

theorem prioRun_kt (t : ObjRef) (p : Priority) : KT (prioRun t p : SMonad Unit Unit) := by
  unfold prioRun
  refine KT.bind (KT.threadGet _ _) fun _ => KT.bind (KT.threadGet _ _) fun _ => KT.bind (KT.of_isFC _) fun _ =>
    KT.bind (KT.gets _) fun _ => KT.ite _ ?_ ?_
  · exact KT.bind (KT.tcbSchedAction _ _) fun _ => KT.bind (KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      fun _ => KT.bind (KT.tcbSchedAction _ _) fun _ => KT.resched schedKeepK
  · exact KT.threadSet _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem epBlocked_ntfn_none {ts : ThreadState} {e : ObjRef} (h : epBlocked ts = some e) : ntfnBlocked ts = none := by
  cases ts <;> simp_all [epBlocked, ntfnBlocked]

theorem ntfnBlocked_eq {ts : ThreadState} {n : ObjRef} (h : ntfnBlocked ts = some n) :
    ts = .blockedOnNotification n := by
  cases ts <;> simp_all [ntfnBlocked]

theorem prioNR_K {σ : State Unit} {t : ObjRef} (hk : FinK σ) (hb : BlkAt σ t) {x : Tcb}
    (hx : σ.kheap t = some (.tcb x)) (p : Priority) {y : Unit × State Unit}
    (h : y ∈ ((prioNR t p x.tcbState : SMonad Unit Unit) σ).1) : FinK y.2 := by
  unfold prioNR at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  unfold threadSetPriority at hy1
  obtain ⟨x1, hk1, e1⟩ := threadSet_memT hy1
  have hx1 : x1 = x := by rw [hx] at hk1; exact (KernelObject.tcb.inj (Option.some.inj hk1)).symm
  subst hx1
  have es1 : s1 = updHeap σ t (.tcb { x1 with tcbPriority := p }) := (Prod.mk.inj e1).2
  subst es1
  have K1 : FinK (updHeap σ t (.tcb { x1 with tcbPriority := p })) := hk.setTcb hx rfl (Or.inl rfl) (Or.inl rfl)
  have B1 := BlkAt.threadSet (f := fun x => { x with tcbPriority := p }) (fun _ => rfl) hx hb
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  have hk1' : (updHeap σ t (.tcb { x1 with tcbPriority := p })).kheap t = some (.tcb { x1 with tcbPriority := p }) :=
    upd_eq
  cases hE : epBlocked x1.tcbState with
  | none =>
    rw [hE] at hy2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (u2, s2) = _ from hy2)
    cases hN : ntfnBlocked x1.tcbState with
    | none =>
      rw [hN] at h2
      have : y = ((), _) := h2
      rw [this]; exact K1
    | some n =>
      rw [hN] at h2
      obtain ⟨e, q, he, hq, hm⟩ := B1.ntfn _ n hk1' (ntfnBlocked_eq hN)
      exact reorderNtfn_K K1 ⟨e, q, he, hq, hm⟩ h2
  | some e =>
    rw [hE] at hy2
    obtain ⟨e1', he1, hm⟩ := B1.ep _ e hk1' hE
    have K2 := reorderEp_K K1 ⟨e1', he1, hm⟩ hy2
    have hN := epBlocked_ntfn_none hE
    rw [hN] at h2
    have : y = ((), s2) := h2
    rw [this]; exact K2

theorem setPriority_K {σ : State Unit} {t : ObjRef} (hk : FinK σ) (hb : BlkAt σ t) (p : Priority) {y : Unit × State Unit}
    (h : y ∈ ((setPriority t p : SMonad Unit Unit) σ).1) : FinK y.2 := by
  unfold setPriority at h
  obtain ⟨⟨ts, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨x, hkx, e1⟩ := threadGet_memT hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  by_cases hr : runnable x.tcbState
  · rw [if_pos hr] at h1
    exact (prioRun_kt t p) _ hk y h1 |>.1
  · rw [if_neg hr] at h1
    exact prioNR_K hk hb hkx p h1

/-- **`FinK` through the whole scheduling tail of `threadControlSched`** (module docstring). -/
theorem schedTail_K {α β : Type} {σ : State Unit} {target : ObjRef} {mcp : Option (Priority × α)}
    {priority : Option (Priority × β)} {sc : Option (Option ObjRef)} (hk : FinK σ) (hb : BlkAt σ target)
    {y : Unit × State Unit} (h : y ∈ ((schedTail target mcp priority sc : SMonad Unit Unit) σ).1) : FinK y.2 := by
  unfold schedTail at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  have step1 : FinK s1 ∧ BlkAt s1 target := by
    cases mcp with
    | none =>
      have : (u1, s1) = ((), σ) := hy1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      exact ⟨hk, hb⟩
    | some a =>
      obtain ⟨newmcp, _⟩ := a
      unfold setMcpriority at hy1
      obtain ⟨x, hx, e⟩ := threadSet_memT hy1
      have es : s1 = updHeap σ target (.tcb { x with tcbMcpriority := newmcp }) := (Prod.mk.inj e).2
      subst es
      exact ⟨hk.setTcb hx rfl (Or.inl rfl) (Or.inl rfl),
        BlkAt.threadSet (f := fun x => { x with tcbMcpriority := newmcp }) (fun _ => rfl) hx hb⟩
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  have step2 : FinK s2 := by
    cases priority with
    | none =>
      have : (u2, s2) = ((), s1) := hy2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      exact step1.1
    | some a =>
      obtain ⟨prio, _⟩ := a
      exact setPriority_K step1.1 step1.2 prio hy2
  cases sc with
  | none =>
    have : y = ((), s2) := h2
    rw [this]; exact step2
  | some scopt =>
    cases scopt with
    | none => exact (unbindOwn_kt target _ step2 y h2).1
    | some p => exact (fl4TcbBindSc_kt p target _ step2 y h2).1

/-- **`threadControlSched` keeps `FinPost`** when the fault-handler install keeps `BlkAt` of the target
(`hInst` [J-pending, S2f finaliser line]: the delete's finaliser does not unqueue a blocked target without
unblocking it) and the target is queued at the entry (`BlkAt`, from `AcInvQA`). -/
theorem fl4InvokeTcb_sched_fin (hmq : aag.mayEditReadyQueues) (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    {target : ObjRef} {slot : CslotPtr} {fh : Option (Cap × CslotPtr)} {α β : Type}
    {mcp : Option (Priority × α)} {priority : Option (Priority × β)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hfh : InstOk aag target fh)
    (hsc : ∀ p, sc = some (some p) → aag.objAbs p = aag.subject)
    (hScOwn : ∀ σ : State Unit, PasRefined aag σ → ∀ x s, σ.kheap target = some (.tcb x) →
      x.tcbSchedContext = some s → aag.objAbs s = aag.subject)
    (σ : State Unit) (hp : PasRefined aag σ) (hk : FinK σ) (hb : BlkAt σ target)
    (hInst : ∀ y ∈ ((fl4InstallTcbCap target slot 3 fh : PMonad Unit Unit) σ).1, BlkAt y.2 target) :
    ∀ y ∈ ((do
      fl4InstallTcbCap target slot 3 fh
      NonDetE.liftE <| schedTail target mcp priority sc
      NonDetE.returnOk [] : PMonad Unit (List Data)) σ).1, FinPost aag FinK σ y.2 := by
  intro y hy
  rcases bindE_mem hy with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have F := fl4InstallTcbCap_fpe hr ha hown hfh σ hp hk _ h1
    rcases bindE_mem h2 with ⟨a2, s2, h3, h4⟩ | ⟨e2, s2, h3, h4⟩
    · obtain ⟨a3, s3, h5, e5⟩ := liftE_mem h3
      have e5' : s2 = s3 := (Prod.mk.inj e5).2
      subst e5'
      have P := schedTail_piv hmq hown mcp priority sc hsc hScOwn s' F.2.1 (a3, s2) h5
      have K := schedTail_K F.2.2 (hInst _ h1) h5
      have e4 := returnOkE_mem h4
      subst e4
      exact ⟨Integrity.trans F.1 P.1, P.2, K⟩
    · obtain ⟨a3, s3, h5, e5⟩ := liftE_mem h3
      cases (Prod.mk.inj e5).1
  · subst h2
    exact fl4InstallTcbCap_fpe hr ha hown hfh σ hp hk _ h1
