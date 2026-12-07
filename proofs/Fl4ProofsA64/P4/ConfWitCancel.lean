/-
P4 (DESIGN.md §9), confidentiality **C3 witnesses: the blocking Wait and `cancelIpc`, non-vacuous.**

* `cancel_ntfn_nonvacuous` (world `xAag`: object `0` is `hi`'s, the rest `lo`'s, no flow edges): the `lo` thread `1` is queued on `hi`'s
  notification `0`; two states differ in the rest of that queue; `cancelIpc 1` dequeues it from the queue in both: the states
  still differ at the notification and are `ReadsEquiv` for `lo`.
* `wait_block_nonvacuous` (world `kAag`, the `PasRefined` states `kS 1`, `kS 3` of `ConfWitWake`): the `lo` thread `2` blocks on `hi`'s
  notification `0`, on which a different `hi` thread waits in each state; the queue insertion differs, the results differ (a waiter
  exists in one and not in the other) and are `ReadsEquiv` for `lo`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCancel
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P4.ConfWitWake

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-! ### `cancelIpc` -/

/-- Thread `1` (`lo`) blocked on the notification `0` (`hi`), whose queue is `q`. -/
def cS (q : List ObjRef) : State Unit :=
  { exS with kheap := fun x =>
      if x = 0 then some (.notification ⟨.waitingNtfn q, none, none⟩)
      else if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 })
      else none }

theorem cS_kheap_zero (q : List ObjRef) : (cS q).kheap 0 = some (.notification ⟨.waitingNtfn q, none, none⟩) := by
  unfold cS; dsimp only; rw [if_pos rfl]

theorem cS_kheap_one (q : List ObjRef) :
    (cS q).kheap 1 = some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) := by
  unfold cS; dsimp only; rw [if_neg (by decide), if_pos rfl]

theorem cS_kheap_ne (q : List ObjRef) {x : ObjRef} (h : x ≠ 0) :
    (cS q).kheap x = (if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) else none) := by
  unfold cS; dsimp only; rw [if_neg h]

theorem cS_pre (q : List ObjRef) (hq : 1 ∈ q) : CancelNtfnPre 1 0 (cS q) :=
  ⟨_, ⟨.waitingNtfn q, none, none⟩, cS_kheap_one q, rfl, cS_kheap_zero q, hq⟩

theorem cancelSt_kheap_q {σ : State Unit} {t q : ObjRef} {T1 T2 : Tcb} {Q : KernelObject} (h : q ≠ t) :
    (cancelSt σ t q T1 T2 Q).kheap q = some Q := by
  unfold cancelSt
  rw [stsAct_kheap, updK_kheap, Function.update_of_ne h, updK_kheap, Function.update_self]

/-- **`cancelIpc` witness**: two states that differ in the queue of `hi`'s notification; after the cancel they still differ there and are
`ReadsEquiv` for `lo`. -/
theorem cancel_ntfn_nonvacuous :
    ∃ s t s' t' : State Unit, ReadsEquiv xAag s t ∧
      (cancelIpc (Z := Unit) 1 s).1 = {((), s')} ∧ (cancelIpc (Z := Unit) 1 t).1 = {((), t')} ∧
      s'.kheap 0 ≠ t'.kheap 0 ∧ ReadsEquiv xAag s' t' := by
  have hI : ReadsEquiv xAag (cS [1]) (cS [1, 5]) :=
    ReadsEquiv.of_kheap xAag (cS [1]) (cS [1, 5]).kheap (fun x hx => by
      have := xAag_read_ne hx
      rw [cS_kheap_ne _ this, cS_kheap_ne _ this]) (fun _ => rfl)
  have hA : AffectsEquiv xAag ExL.lo (cS [1]) (cS [1, 5]) :=
    AffectsEquiv.of_kheap xAag ExL.lo (cS [1]) (cS [1, 5]).kheap (fun x hx => by
      have := xAag_affect_ne hx
      rw [cS_kheap_ne _ this, cS_kheap_ne _ this]) (fun _ => rfl)
  have e1 := cancelIpc_ntfn_eq (σ := cS [1]) (t := 1) (n := 0) (cS_kheap_one [1]) rfl (cS_kheap_zero [1])
    (y := ⟨.waitingNtfn [1], none, none⟩) (by show (1 : ObjRef) ∈ ([1] : List ObjRef); simp)
  have e2 := cancelIpc_ntfn_eq (σ := cS [1, 5]) (t := 1) (n := 0) (cS_kheap_one [1, 5]) rfl (cS_kheap_zero [1, 5])
    (y := ⟨.waitingNtfn [1, 5], none, none⟩) (by show (1 : ObjRef) ∈ ([1, 5] : List ObjRef); simp)
  have R := cancelIpc_ntfn_reads_respects xAag ExL.lo 1 0 xAag_hsnd (cS [1]) (cS [1, 5]) hI hA
    (cS_pre [1] (by show (1 : ObjRef) ∈ ([1] : List ObjRef); simp)) (cS_pre [1, 5] (by show (1 : ObjRef) ∈ ([1, 5] : List ObjRef); simp)) _ (by rw [e1]; rfl) _ (by rw [e2]; rfl)
  refine ⟨cS [1], cS [1, 5], _, _, hI, by rw [e1], by rw [e2], ?_, R.2.1⟩
  rw [cancelSt_kheap_q (by decide), cancelSt_kheap_q (by decide)]
  intro h
  have := KernelObject.notification.inj (Option.some.inj h)
  have e1 : deqN 1 ⟨.waitingNtfn [1], none, none⟩ = ⟨.idleNtfn, none, none⟩ := by
    first | rfl | simp [deqN, ntfnObjUpdate, ntfnQueueOf, removeAll]
  have e2 : deqN 1 ⟨.waitingNtfn [1, 5], none, none⟩ = ⟨.waitingNtfn [5], none, none⟩ := by
    first | rfl | simp [deqN, ntfnObjUpdate, ntfnQueueOf, removeAll]
  rw [e1, e2] at this
  simp at this

/-! ### Blocking Wait -/

theorem specIns_single_mem (g : ObjRef → Priority) (v : Priority) (a t : ObjRef) : a ∈ specIns [a] g v t := by
  unfold specIns; simp only [List.takeWhile, List.dropWhile]; split <;> simp

theorem specIns_single_not (g : ObjRef → Priority) (v : Priority) {a b t : ObjRef} (hab : a ≠ b) (hat : a ≠ t) :
    a ∉ specIns [b] g v t := by
  unfold specIns; simp only [List.takeWhile, List.dropWhile]; split <;> simp [hab, hat]

theorem kAag_canRead_two : kAag.canRead 2 := by
  have : kAag.objAbs 2 = Lv.lo := by simp [kAag]
  show SubjectReads kAag.policy kAag.subject (kAag.objAbs 2)
  rw [this]; exact SubjectReads.lrefl

theorem kS_block (q : ObjRef) (hq : q = 1 ∨ q = 3) : BlockPre 2 0 (kS q) := by
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
  have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
  refine ⟨⟨.waitingNtfn [q], none, none⟩, { defaultTcb 0 with tcbState := .running }, by simp [kS], ?_, ?_, ?_, ?_⟩
  · simp [kS]; exact fun e => hq2 e.symm
  · intro b'; simp
  · intro y hy
    have : y = q := List.mem_singleton.mp hy
    subst this
    exact ⟨{ defaultTcb 0 with tcbState := .blockedOnNotification 0 }, by unfold kS; dsimp only; rw [if_neg hq0, if_pos rfl], rfl⟩
  · simp

/-- **Blocking Wait witness**: the `lo` thread `2` blocks on `hi`'s notification `0`, on which a different `hi` thread waits in each state;
the queues differ afterwards, the states are still `ReadsEquiv` for `lo`. -/
theorem wait_block_nonvacuous :
    ∃ s t s' t' : State Unit, ReadsEquiv kAag s t ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true s).1 = {((), s')} ∧
      (receiveSignal (Z := Unit) 2 (.notificationCap 0 0 (∅ : CapRights)) true t).1 = {((), t')} ∧
      s'.kheap 0 ≠ t'.kheap 0 ∧ ReadsEquiv kAag s' t' := by
  have hI : ReadsEquiv kAag (kS 1) (kS 3) :=
    ReadsEquiv.of_kheap kAag (kS 1) (kS 3).kheap (fun x hx => kS_kheap_eq (kAag_canRead_ne hx)) (fun _ => rfl)
  have hA : AffectsEquiv kAag Lv.lo (kS 1) (kS 3) :=
    AffectsEquiv.of_kheap kAag Lv.lo (kS 1) (kS 3).kheap (fun x hx => kS_kheap_eq (kAag_canRead_ne hx.2)) (fun _ => rfl)
  obtain ⟨x, xt, hk, hkt, -, e⟩ := block_outcome (σ := kS 1) (t := 2) (n := 0) 0 (∅ : CapRights) (kS_block 1 (Or.inl rfl))
  obtain ⟨x', xt', hk', hkt', -, e'⟩ := block_outcome (σ := kS 3) (t := 2) (n := 0) 0 (∅ : CapRights) (kS_block 3 (Or.inr rfl))
  have R := receiveSignal_block_reads_respects kAag Lv.lo 2 0 0 (∅ : CapRights) kAag_canRead_two (kS 1) (kS 3) hI hA
    ⟨kS_pasRefined 1 (Or.inl rfl), kS_block 1 (Or.inl rfl)⟩ ⟨kS_pasRefined 3 (Or.inr rfl), kS_block 3 (Or.inr rfl)⟩
    _ (by rw [e]; rfl) _ (by rw [e']; rfl)
  refine ⟨kS 1, kS 3, _, _, hI, by rw [e], by rw [e'], ?_, R.2.1⟩
  have hx : x = ⟨.waitingNtfn [1], none, none⟩ := by simpa [kS] using hk.symm
  have hx' : x' = ⟨.waitingNtfn [3], none, none⟩ := by simpa [kS] using hk'.symm
  subst hx hx'
  intro h
  have hb : ∀ (σ : State Unit) (x : Notification) (g : ObjRef → Priority),
      (blockSt σ 2 0 x xt g).kheap 0 = some (.notification { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) g xt.tcbPriority 2) }) := by
    intro σ x g; unfold blockSt; rw [updK_kheap, Function.update_self]
  have hb' : ∀ (σ : State Unit) (x : Notification) (g : ObjRef → Priority),
      (blockSt σ 2 0 x xt' g).kheap 0 = some (.notification { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) g xt'.tcbPriority 2) }) := by
    intro σ x g; unfold blockSt; rw [updK_kheap, Function.update_self]
  rw [hb, hb'] at h
  have h3 := KernelObject.notification.inj (Option.some.inj h)
  have h' : specIns [1] (prioOf (kS 1)) xt.tcbPriority 2 = specIns [3] (prioOf (kS 3)) xt'.tcbPriority 2 := by
    have := Ntfn.waitingNtfn.inj (congrArg Notification.ntfnObj h3)
    exact this
  exact specIns_single_not (a := 1) (b := 3) (t := 2) _ _ (by decide) (by decide) (by rw [← h']; exact specIns_single_mem _ _ _ _)

end


end Fl4ProofsA64.P4
