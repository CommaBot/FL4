/-
P4 (DESIGN.md §9), confidentiality **C3 witnesses in a `PasRefined` world: the blocking Wait and `cancelIpc`.**

World `wAag3`: three labels `lo` (the subject), `hi`, `hx`; `lo` has all self edges (the subject's), and `lo` and `hi` have
`receive` to `hi` (so `lo` reads `hi`, but not `hx`: `hx` is not readable). Objects: `0` `hi`'s notification, `1` `hi`'s thread
blocked on `0`, `2` `lo`'s thread, `5` `hx`'s notification. The states `zS st2 q o5` are `PasRefined` (`pasRefined_simple`), and so are the
post-states of the two steps, each proved here.

* `wait_block_nonvacuous`: `lo`'s thread `2` blocks on `0` (queue `[1]`, non-empty). `lo` holds `receive` to `hi`
  (`receiveSignal_block_reads_respects`'s `hauth`). The two states differ in `hx`'s object `5`, which no equivalence reads; after the Wait
  they still differ there and are `ReadsEquiv`. Branch: **the notification is observed** (in a refined state a readable thread blocked on a
  notification makes the notification readable, so the unobserved branch of the Wait is not reachable).
* `cancel_ntfn_nonvacuous`: `lo`'s thread `2`, blocked on `0` with queue `[1, 2]`, is cancelled. Same branch (observed notification:
  the queue object is equal in both runs and the same dequeue is written), same difference in `5`, post-state `PasRefined`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCancel
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P4.ConfWitRefined

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-! ### The world -/

inductive Lw | lo | hi | hx
deriving DecidableEq

/-- Every authority from `lo` to itself; `receive` to `hi` from `lo` and from `hi` (so `hi`'s blocked thread is allowed). -/
def edgeX (a : Lw) (x : Auth) (b : Lw) : Bool :=
  (decide (a = Lw.lo) && decide (b = Lw.lo)) || (decide (a ≠ Lw.hx) && decide (b = Lw.hi) && decide (x = Auth.receive))

/-- `0` and `1` are `hi`'s, `5` is `hx`'s, the rest `lo`'s; the subject is `lo`. -/
def wAag3 : PASA Lw where
  objAbs := fun p => if p = 0 ∨ p = 1 then Lw.hi else if p = 5 then Lw.hx else Lw.lo
  asidAbs := fun _ => Lw.lo
  irqAbs := fun _ => Lw.lo
  policy := {e | edgeX e.1 e.2.1 e.2.2 = true}
  subject := Lw.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => Set.univ
  replyGrantLabels := ∅

theorem wAag3_wf : wAag3.PolicyWf := by
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals simp_all [wAag3, edgeX]
  all_goals (intro t n sc h h1 h2; cases t <;> cases n <;> cases sc <;> simp_all)

theorem wReads {d : Lw} (h : SubjectReads wAag3.policy Lw.lo d) : d ≠ Lw.hx := by
  induction h <;> simp_all [wAag3, edgeX] <;> aesop

theorem wAag3_canRead_ne {x : ObjRef} (h : wAag3.canRead x) : x ≠ 5 := fun e => by
  subst e
  have := wReads h
  simp [wAag3] at this

theorem wAag3_canRead_two : wAag3.canRead 2 := by
  have : wAag3.objAbs 2 = Lw.lo := by simp [wAag3]
  show SubjectReads wAag3.policy wAag3.subject (wAag3.objAbs 2)
  rw [this]; exact SubjectReads.lrefl

theorem wAag3_canRead_zero : wAag3.canRead 0 := by
  have : wAag3.objAbs 0 = Lw.hi := by simp [wAag3]
  show SubjectReads wAag3.policy wAag3.subject (wAag3.objAbs 0)
  rw [this]
  exact SubjectReads.ep (auth := Auth.receive) (by simp [wAag3, edgeX]) (Or.inr rfl)

theorem wAag3_hauth : (wAag3.subject, Auth.receive, wAag3.objAbs 0) ∈ wAag3.policy := by simp [wAag3, edgeX]

theorem wAag3_hrecv {σ : State Unit} (h5 : ∃ o, σ.kheap 5 = some (.notification o)) (p : ObjRef)
    (h : σ.kheap p = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 })) :
    (wAag3.objAbs p, Auth.receive, wAag3.objAbs 0) ∈ wAag3.policy := by
  have hp : p ≠ 5 := fun e => by
    subst e; obtain ⟨o, ho⟩ := h5; rw [h] at ho; cases ho
  have : wAag3.objAbs p ≠ Lw.hx := by
    simp only [wAag3]; split_ifs <;> simp_all
  have h0 : wAag3.objAbs 0 = Lw.hi := by simp [wAag3]
  rw [h0]
  show edgeX _ _ _ = true
  revert this; generalize wAag3.objAbs p = a; intro this
  cases a <;> simp_all [edgeX]

/-! ### The states -/

/-- `0`: `hi`'s notification waiting on `q`; `1`: `hi`'s thread blocked on it; `2`: `lo`'s thread in state `st2`; `5`: `hx`'s notification. -/
def zS (st2 : ThreadState) (q : List ObjRef) (o5 : Ntfn) : State Unit :=
  { exS with
    kheap := fun x =>
      if x = 0 then some (.notification ⟨.waitingNtfn q, none, none⟩)
      else if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 })
      else if x = 2 then some (.tcb { defaultTcb 0 with tcbState := st2 })
      else if x = 5 then some (.notification ⟨o5, none, none⟩)
      else none
    cdt := fun _ => none
    interruptIrqNode := fun _ => 100
    curThread := 2 }

theorem zS_k0 (st2 q o5) : (zS st2 q o5).kheap 0 = some (.notification ⟨.waitingNtfn q, none, none⟩) := by
  unfold zS; dsimp only; rw [if_pos rfl]
theorem zS_k1 (st2 q o5) : (zS st2 q o5).kheap 1 = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) := by
  unfold zS; dsimp only; rw [if_neg (by decide), if_pos rfl]
theorem zS_k2 (st2 q o5) : (zS st2 q o5).kheap 2 = some (.tcb { defaultTcb 0 with tcbState := st2 }) := by
  unfold zS; dsimp only; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem zS_k5 (st2 q o5) : (zS st2 q o5).kheap 5 = some (.notification ⟨o5, none, none⟩) := by
  unfold zS; dsimp only; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem zS_simple (st2 q o5) (h : st2 = .running ∨ st2 = .inactive ∨ st2 = .blockedOnNotification 0) : SimpleSt (zS st2 q o5) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    unfold zS at hk; dsimp only at hk
    split_ifs at hk
    · obtain rfl := Option.some.inj hk; exact Or.inl ⟨_, rfl⟩
    · obtain rfl := Option.some.inj hk; exact Or.inr ⟨_, rfl, Or.inr (Or.inr rfl)⟩
    · obtain rfl := Option.some.inj hk; exact Or.inr ⟨st2, rfl, h⟩
    · obtain rfl := Option.some.inj hk; exact Or.inl ⟨_, rfl⟩

theorem zS_refined (st2 q o5) (h : st2 = .running ∨ st2 = .inactive ∨ st2 = .blockedOnNotification 0) :
    PasRefined wAag3 (zS st2 q o5) :=
  pasRefined_simple wAag3 (zS_simple st2 q o5 h) wAag3_wf (fun i => by simp [wAag3]) (fun p => Set.mem_univ _)
    (wAag3_hrecv ⟨_, zS_k5 st2 q o5⟩)

/-- The second state: `hx`'s object `5` is different. -/
def zT (st2 : ThreadState) (q : List ObjRef) : State Unit := updK (zS st2 q .idleNtfn) 5 (.notification ⟨.activeNtfn 3, none, none⟩)

theorem zT_simple (st2 q) (h : st2 = .running ∨ st2 = .inactive ∨ st2 = .blockedOnNotification 0) : SimpleSt (zT st2 q) :=
  (zS_simple st2 q _ h).upd 5 (Or.inl ⟨_, rfl⟩)

theorem zT_k5 (st2 q) : (zT st2 q).kheap 5 = some (.notification ⟨.activeNtfn 3, none, none⟩) := by
  unfold zT; rw [updK_kheap, Function.update_self]

theorem zT_refined (st2 q) (h : st2 = .running ∨ st2 = .inactive ∨ st2 = .blockedOnNotification 0) :
    PasRefined wAag3 (zT st2 q) :=
  pasRefined_simple wAag3 (zT_simple st2 q h) wAag3_wf (fun i => by simp [wAag3]) (fun p => Set.mem_univ _)
    (wAag3_hrecv ⟨_, zT_k5 st2 q⟩)

theorem zT_eq (st2 q) {x : ObjRef} (h : x ≠ 5) : (zS st2 q .idleNtfn).kheap x = (zT st2 q).kheap x := by
  unfold zT; rw [updK_kheap, Function.update_of_ne h]

theorem zST_reads (st2 q) : ReadsEquiv wAag3 (zS st2 q .idleNtfn) (zT st2 q) :=
  ReadsEquiv.of_kheap wAag3 (zS st2 q .idleNtfn) (zT st2 q).kheap
    (fun x hx => zT_eq st2 q (wAag3_canRead_ne hx)) (fun _ => rfl)

theorem zST_affects (st2 q) : AffectsEquiv wAag3 Lw.lo (zS st2 q .idleNtfn) (zT st2 q) :=
  AffectsEquiv.of_kheap wAag3 Lw.lo (zS st2 q .idleNtfn) (zT st2 q).kheap
    (fun x hx => zT_eq st2 q (wAag3_canRead_ne hx.2)) (fun _ => rfl)

/-! ### A step that keeps `5` and is `PasRefined` afterwards -/

theorem refined_post {σ : State Unit} (S : SimpleSt σ) (h5 : ∃ o, σ.kheap 5 = some (.notification o)) :
    PasRefined wAag3 σ :=
  pasRefined_simple wAag3 S wAag3_wf (fun i => by simp [wAag3]) (fun p => Set.mem_univ _) (wAag3_hrecv h5)

/-! ### Blocking Wait -/

theorem specIns_single_mem (g : ObjRef → Priority) (v : Priority) (a t : ObjRef) : a ∈ specIns [a] g v t := by
  unfold specIns; simp only [List.takeWhile, List.dropWhile]; split <;> simp

theorem zS_block (st2 : ThreadState) (h : st2 = .running) : BlockPre 2 0 (zS st2 [1] .idleNtfn) := by
  subst h
  refine ⟨⟨.waitingNtfn [1], none, none⟩, { defaultTcb 0 with tcbState := .running }, zS_k0 _ _ _, zS_k2 _ _ _, ?_, ?_, ?_, ?_⟩
  · intro b'; simp
  · intro y hy
    have : y = 1 := List.mem_singleton.mp hy
    subst this
    exact ⟨_, zS_k1 _ _ _, rfl⟩
  · simp
  · simp

theorem zT_block (st2 : ThreadState) (h : st2 = .running) : BlockPre 2 0 (zT st2 [1]) := by
  subst h
  refine ⟨⟨.waitingNtfn [1], none, none⟩, { defaultTcb 0 with tcbState := .running }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold zT; rw [updK_kheap, Function.update_of_ne (by decide)]; exact zS_k0 _ _ _
  · unfold zT; rw [updK_kheap, Function.update_of_ne (by decide)]; exact zS_k2 _ _ _
  · intro b'; simp
  · intro y hy
    have : y = 1 := List.mem_singleton.mp hy
    subst this
    refine ⟨{ defaultTcb 0 with tcbState := .blockedOnNotification 0 }, ?_, rfl⟩
    unfold zT; rw [updK_kheap, Function.update_of_ne (by decide)]; exact zS_k1 _ _ _
  · simp
  · simp

/-- **Blocking Wait witness** (observed branch; see the header). -/
theorem wait_block_nonvacuous :
    ∃ s t s' t' : State Unit, PasRefined wAag3 s ∧ PasRefined wAag3 t ∧ ReadsEquiv wAag3 s t ∧
      wAag3.canRead 0 ∧ (wAag3.subject, Auth.receive, wAag3.objAbs 0) ∈ wAag3.policy ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true s).1 = {((), s')} ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true t).1 = {((), t')} ∧
      s'.kheap 5 ≠ t'.kheap 5 ∧ ReadsEquiv wAag3 s' t' ∧ PasRefined wAag3 s' ∧ PasRefined wAag3 t' := by
  have hr : (Tcb.tcbState { defaultTcb 0 with tcbState := ThreadState.running }) = .running := rfl
  obtain ⟨x, xt, hk, hkt, -, e⟩ := block_outcome (σ := zS .running [1] .idleNtfn) (t := 2) (n := 0) 0 (∅ : CapRights)
    (zS_block _ rfl)
  obtain ⟨x', xt', hk', hkt', -, e'⟩ := block_outcome (σ := zT .running [1]) (t := 2) (n := 0) 0 (∅ : CapRights) (zT_block _ rfl)
  have R := receiveSignal_block_reads_respects wAag3 Lw.lo 2 0 0 (∅ : CapRights) wAag3_canRead_two wAag3_hauth
    (zS .running [1] .idleNtfn) (zT .running [1]) (zST_reads _ _) (zST_affects _ _)
    ⟨zS_refined _ _ _ (Or.inl rfl), zS_block _ rfl⟩ ⟨zT_refined _ _ (Or.inl rfl), zT_block _ rfl⟩
    _ (by rw [e]; rfl) _ (by rw [e']; rfl)
  have hx : x = ⟨.waitingNtfn [1], none, none⟩ := by rw [zS_k0] at hk; exact (KernelObject.notification.inj (Option.some.inj hk)).symm
  have hx' : x' = ⟨.waitingNtfn [1], none, none⟩ := by
    unfold zT at hk'; rw [updK_kheap, Function.update_of_ne (by decide), zS_k0] at hk'
    exact (KernelObject.notification.inj (Option.some.inj hk')).symm
  have ht : xt = { defaultTcb 0 with tcbState := .running } := by
    rw [zS_k2] at hkt; exact (KernelObject.tcb.inj (Option.some.inj hkt)).symm
  have ht' : xt' = { defaultTcb 0 with tcbState := .running } := by
    unfold zT at hkt'; rw [updK_kheap, Function.update_of_ne (by decide), zS_k2] at hkt'
    exact (KernelObject.tcb.inj (Option.some.inj hkt')).symm
  subst hx hx' ht ht'
  have k5 : ∀ (σ : State Unit) (g : ObjRef → Priority) (o : Ntfn), σ.kheap 5 = some (.notification ⟨o, none, none⟩) →
      (blockSt σ 2 0 ⟨.waitingNtfn [1], none, none⟩ { defaultTcb 0 with tcbState := .running } g).kheap 5 =
        some (.notification ⟨o, none, none⟩) := by
    intro σ g o h
    unfold blockSt
    rw [updK_kheap, Function.update_of_ne (by decide), stsAct_kheap, updK_kheap, Function.update_of_ne (by decide)]
    exact h
  have simpleB : ∀ (σ : State Unit) (g : ObjRef → Priority), SimpleSt σ →
      SimpleSt (blockSt σ 2 0 ⟨.waitingNtfn [1], none, none⟩ { defaultTcb 0 with tcbState := .running } g) := by
    intro σ g S
    unfold blockSt
    exact (((S.upd 2 (Or.inr ⟨_, rfl, Or.inr (Or.inr rfl)⟩)).stsAct 2).upd 0 (Or.inl ⟨_, rfl⟩))
  refine ⟨zS .running [1] .idleNtfn, zT .running [1], _, _, zS_refined _ _ _ (Or.inl rfl), zT_refined _ _ (Or.inl rfl),
    zST_reads _ _, wAag3_canRead_zero, wAag3_hauth, by rw [e], by rw [e'], ?_, R.2.1,
    refined_post (simpleB _ _ (zS_simple _ _ _ (Or.inl rfl))) ⟨_, k5 _ _ _ (zS_k5 _ _ _)⟩,
    refined_post (simpleB _ _ (zT_simple _ _ (Or.inl rfl))) ⟨_, k5 _ _ _ (zT_k5 _ _)⟩⟩
  rw [k5 _ _ _ (zS_k5 _ _ _), k5 _ _ _ (zT_k5 _ _)]
  intro h
  have := KernelObject.notification.inj (Option.some.inj h)
  have := congrArg Notification.ntfnObj this
  simp at this

/-! ### `cancelIpc` -/

theorem zS_cancel (o5) : CancelNtfnPre 2 0 (zS (.blockedOnNotification 0) [1, 2] o5) :=
  ⟨{ defaultTcb 0 with tcbState := .blockedOnNotification 0 }, ⟨.waitingNtfn [1, 2], none, none⟩,
    zS_k2 _ _ _, rfl, zS_k0 _ _ _, by show (2 : ObjRef) ∈ ([1, 2] : List ObjRef); simp⟩

theorem zT_cancel : CancelNtfnPre 2 0 (zT (.blockedOnNotification 0) [1, 2]) :=
  ⟨{ defaultTcb 0 with tcbState := .blockedOnNotification 0 }, ⟨.waitingNtfn [1, 2], none, none⟩,
    by rw [← zT_eq _ _ (by decide)]; exact zS_k2 _ _ _, rfl, by rw [← zT_eq _ _ (by decide)]; exact zS_k0 _ _ _,
    by show (2 : ObjRef) ∈ ([1, 2] : List ObjRef); simp⟩

/-- **`cancelIpc` witness** (observed branch; see the header). -/
theorem cancel_ntfn_nonvacuous :
    ∃ s t s' t' : State Unit, PasRefined wAag3 s ∧ PasRefined wAag3 t ∧ ReadsEquiv wAag3 s t ∧ wAag3.canRead 0 ∧
      (cancelIpc (Z := Unit) 2 s).1 = {((), s')} ∧ (cancelIpc (Z := Unit) 2 t).1 = {((), t')} ∧
      s'.kheap 5 ≠ t'.kheap 5 ∧ ReadsEquiv wAag3 s' t' ∧ PasRefined wAag3 s' ∧ PasRefined wAag3 t' := by
  have e1 := cancelIpc_ntfn_eq (σ := zS (.blockedOnNotification 0) [1, 2] .idleNtfn) (t := 2) (n := 0) (zS_k2 _ _ _) rfl (zS_k0 _ _ _)
    (y := ⟨.waitingNtfn [1, 2], none, none⟩) (by show (2 : ObjRef) ∈ ([1, 2] : List ObjRef); simp)
  have e2 := cancelIpc_ntfn_eq (σ := zT (.blockedOnNotification 0) [1, 2]) (t := 2) (n := 0)
    (by rw [← zT_eq _ _ (by decide)]; exact zS_k2 _ _ _) rfl (by rw [← zT_eq _ _ (by decide)]; exact zS_k0 _ _ _)
    (y := ⟨.waitingNtfn [1, 2], none, none⟩) (by show (2 : ObjRef) ∈ ([1, 2] : List ObjRef); simp)
  have R := cancelIpc_ntfn_reads_respects wAag3 Lw.lo 2 0 wAag3_canRead_two
    (zS (.blockedOnNotification 0) [1, 2] .idleNtfn) (zT (.blockedOnNotification 0) [1, 2]) (zST_reads _ _) (zST_affects _ _)
    (zS_cancel _) zT_cancel _ (by rw [e1]; rfl) _ (by rw [e2]; rfl)
  have k5 : ∀ (σ : State Unit) (o : Ntfn), σ.kheap 5 = some (.notification ⟨o, none, none⟩) →
      (cancelSt σ 2 0 { { defaultTcb 0 with tcbState := .blockedOnNotification 0 } with tcbFault := none }
        { { { defaultTcb 0 with tcbState := .blockedOnNotification 0 } with tcbFault := none } with tcbState := .inactive }
        (.notification (deqN 2 ⟨.waitingNtfn [1, 2], none, none⟩))).kheap 5 = some (.notification ⟨o, none, none⟩) := by
    intro σ o h
    unfold cancelSt
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide), updK_kheap,
      Function.update_of_ne (by decide)]
    exact h
  have simpleC : ∀ σ : State Unit, SimpleSt σ →
      SimpleSt (cancelSt σ 2 0 { { defaultTcb 0 with tcbState := .blockedOnNotification 0 } with tcbFault := none }
        { { { defaultTcb 0 with tcbState := .blockedOnNotification 0 } with tcbFault := none } with tcbState := .inactive }
        (.notification (deqN 2 ⟨.waitingNtfn [1, 2], none, none⟩))) := by
    intro σ S
    unfold cancelSt
    exact ((((S.upd 2 (Or.inr ⟨.blockedOnNotification 0, rfl, Or.inr (Or.inr rfl)⟩)).upd 0
      (Or.inl ⟨.waitingNtfn [1], by first | rfl | simp [deqN, ntfnObjUpdate, ntfnQueueOf, removeAll]⟩)).upd 2
      (Or.inr ⟨.inactive, rfl, Or.inr (Or.inl rfl)⟩)).stsAct 2)
  refine ⟨zS (.blockedOnNotification 0) [1, 2] .idleNtfn, zT (.blockedOnNotification 0) [1, 2], _, _,
    zS_refined _ _ _ (Or.inr (Or.inr rfl)), zT_refined _ _ (Or.inr (Or.inr rfl)), zST_reads _ _, wAag3_canRead_zero,
    by rw [e1], by rw [e2], ?_, R.2.1,
    refined_post (simpleC _ (zS_simple _ _ _ (Or.inr (Or.inr rfl)))) ⟨_, k5 _ _ (zS_k5 _ _ _)⟩,
    refined_post (simpleC _ (zT_simple _ _ (Or.inr (Or.inr rfl)))) ⟨_, k5 _ _ (zT_k5 _ _)⟩⟩
  rw [k5 _ _ (zS_k5 _ _ _), k5 _ _ (zT_k5 _ _)]
  intro h
  have := KernelObject.notification.inj (Option.some.inj h)
  have := congrArg Notification.ntfnObj this
  simp at this

end


end Fl4ProofsA64.P4
