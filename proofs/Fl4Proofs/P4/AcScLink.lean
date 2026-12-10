/-
P4 (DESIGN.md §9), S2c, AArch64 (row c4, `invokeSchedContext`): **`PasRefined` and `Integrity` of scheduling-context link
writes**.

The S2c lemmas `PasRefined.of_scPol`, `PasRefined.of_ntfnUpd` and `PasRefined.of_tcbPol` only allow a link write that keeps
or clears the link (an edge never appears). A bind creates the policy edge `schedBind` between a scheduling context and a
thread, or from a notification to the context; the generalisations here allow a new link whose edge is already in the policy:

* `PasRefined.of_scLink`: an SC update whose new `scTcb` is kept or has its edge `(label sc, schedBind, label t)` in the policy;
* `PasRefined.of_ntfnScUpd`: a notification update whose new `ntfnSc` is kept or has its edge `(label n, schedBind, label sc)`;
* `PasRefined.of_tcbScSet` (with `TcbPolSubS`: `TcbPolSub` whose scheduling context may be set to a context with its edge
  `(label sc, schedBind, label t)`): a TCB update.
* `PasRefined.of_replyUpd`: a Reply update that keeps `replyTcb` (the only field the policy reads).
* `Integrity.of_updAtomic`: one object update that is an `IntegrityAtomic` chain at its label, under `mayEditReadyQueues`.
The proofs are the S2c proofs with the one constructor case changed. No premises beyond the stated edges.
-/
import Fl4Proofs.P4.AcSc
import Fl4Proofs.P4.AcSetObj

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- `TcbPolSub` with a scheduling context that may also be set to one whose `schedBind` edge is in the policy. -/
structure TcbPolSubS (aag : PASX L) (t : ObjRef) (x x' : Tcb) : Prop where
  slots : tcbCnodeMap x' = tcbCnodeMap x
  state : x'.tcbState = x.tcbState ∨ tcbStToAuth x'.tcbState = ∅
  bound : x'.tcbBoundNotification = x.tcbBoundNotification ∨ x'.tcbBoundNotification = none ∨
    ∃ n, x'.tcbBoundNotification = some n ∧ (aag.objAbs t, Auth.receive, aag.objAbs n) ∈ aag.policy ∧
      (aag.objAbs t, Auth.reset, aag.objAbs n) ∈ aag.policy ∧ (aag.objAbs t, Auth.timerBound, aag.objAbs n) ∈ aag.policy
  sc : x'.tcbSchedContext = x.tcbSchedContext ∨ x'.tcbSchedContext = none ∨
    ∃ sc, x'.tcbSchedContext = some sc ∧ (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy
  dom : x'.tcbDomain = x.tcbDomain ∨ aag.objAbs t ∈ aag.domainAbs x'.tcbDomain

theorem PasRefined.of_scLink {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {s s' : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext s n)) (he : ∀ t, s'.scTcb = some t → s.scTcb = some t ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (hr : ∀ r ∈ s'.scReplies, r ∈ s.scReplies ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs r) ∈ aag.policy)
    (hy : ∀ t, s'.scYieldFrom = some t → s.scYieldFrom = some t ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy :=
      by intro t h; exact Or.inl h) :
    PasRefined aag (updHeap σ p (.schedContext s' n)) := by
  have hK : VsKeepA σ (updHeap σ p (.schedContext s' n)) := VsKeepA.of_update hk (by simp [IsVsObj]) (by simp [IsVsObj]) rfl rfl
  have hcaps : capsOfState (updHeap σ p (.schedContext s' n)) = capsOfState σ := by
    funext ptr
    rw [capsOfState_updHeap]
    by_cases h : ptr.1 = p
    · rw [if_pos h]
      unfold capsOfState
      rw [h, hk]
      rfl
    · rw [if_neg h]
  have hot : ∀ q ko, (∀ a b, ko ≠ .schedContext a b) → (updHeap σ p (.schedContext s' n)).kheap q = some ko →
      σ.kheap q = some ko := by
    intro q ko hko h
    by_cases hq : q = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      exact absurd h.symm (hko s' n)
    · simpa [updHeap, Function.update_of_ne hq] using h
  have vcBack : ∀ v w, vcpuAt (updHeap σ p (.schedContext s' n)) v = some w → vcpuAt σ v = some w := by
    intro v w h
    have h' : (updHeap σ p (.schedContext s' n)).kheap v = some (.archObj (.vcpu w)) := by
      unfold vcpuAt at h; split at h <;> simp_all
    simp [vcpuAt, hot v _ (fun _ _ h => by cases h) h']
  have htcb : ∀ q, tcbOf (updHeap σ p (.schedContext s' n)) q = tcbOf σ q := by
    intro q
    by_cases hq : q = p
    · subst hq; simp [tcbOf, updHeap, hk]
    · exact tcbOf_updHeap_ne σ _ hq
  have hts : tcbStates (updHeap σ p (.schedContext s' n)) = tcbStates σ := by
    funext q; simp [tcbStates, htcb]
  refine ⟨hp.wf, fun i => hp.irqMap i, fun q t h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_, fun l a l' h => ?_,
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
    fun t x ep r pl h hst => hp.recvReplyLabel t x ep r pl (hot t _ (fun _ _ h => by cases h) h) hst,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg,
    fun l a l' h => hp.io l a l' (by
      cases h with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by rwa [hcaps] at h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by rwa [hcaps] at h1))⟩
  · exact hp.domMap q t (hot q _ (fun _ _ h => by cases h) h)
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap y a (by rwa [hcaps] at h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap y (by rwa [hcaps] at h1) h2)
    | threadSt _ _ st _ h1 h2 => exact hp.objs _ _ _ (.threadSt x0 y st a (by rwa [hts] at h1) h2)
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      exact hp.objs _ _ _ (.bound x0 y a ⟨t', by rwa [htcb] at ht', hb⟩ h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefTcb x0 y ⟨vc, vcBack y vc hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, vcBack x0 vc hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, n0, hs, ht⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rcases he y ht with he | he
        · exact hp.objs _ _ _ (.scTcb x0 y ⟨s, n, hk, he⟩)
        · exact he
      · exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n0, hs, ht⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rcases hy y ht with he | he
        · exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s, n, hk, he⟩)
        · exact he
      · exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨x1, hx1, hv⟩ := h1
      exact hp.objs _ _ _ (.tcbSc y x0 ⟨x1, by rwa [htcb] at hx1, hv⟩)
    | ntfnSc _ _ h1 =>
      obtain ⟨n0, hn, hv⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n0, hot x0 _ (fun _ _ h => by cases h) hn, hv⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, hot _ _ (fun _ _ h => by cases h) hkk, ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha, rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r y a ⟨r', by rwa [hcaps] at hcap, ha, rep,
        hot r _ (fun _ _ h => by cases h) hkk, ht⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hs, hrr⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rcases hr y hrr with h' | h'
        · exact hp.objs _ _ _ (.scReply x0 y ⟨s, n, hk, h'⟩)
        · exact h'
      · exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, hrr⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2


theorem PasRefined.of_ntfnScUpd {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {n n' : Notification}
    (hk : σ.kheap p = some (.notification n)) (hsc : ∀ sc, n'.ntfnSc = some sc → n.ntfnSc = some sc ∨ (aag.objAbs p, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy) :
    PasRefined aag (updHeap σ p (.notification n')) := by
  have hnt : ∀ q ko, (∀ y, ko ≠ .notification y) → (updHeap σ p (.notification n')).kheap q = some ko →
      σ.kheap q = some ko := by
    intro q ko hko h
    by_cases hq : q = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      exact absurd h.symm (hko n')
    · simpa [updHeap, Function.update_of_ne hq] using h
  have hto : tcbOf (updHeap σ p (.notification n')) = tcbOf σ := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [tcbOf, updHeap, hk]
    · simp [tcbOf, updHeap, Function.update_of_ne hq]
  have hK : VsKeepA σ (updHeap σ p (.notification n')) := VsKeepA.of_update hk (by simp [IsVsObj]) (by simp [IsVsObj]) rfl rfl
  have hcaps : capsOfState (updHeap σ p (.notification n')) = capsOfState σ := by
    funext ptr
    rw [capsOfState_updHeap]
    by_cases h : ptr.1 = p
    · rw [if_pos h]
      unfold capsOfState
      rw [h, hk]
      rfl
    · rw [if_neg h]
  have hst : tcbStates (updHeap σ p (.notification n')) = tcbStates σ := by
    funext q; unfold tcbStates; rw [hto]
  refine ⟨hp.wf, fun i => hp.irqMap i, fun q t' h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_, fun l a l' h => ?_,
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
    fun t x ep r pl h hst => hp.recvReplyLabel t x ep r pl (hnt t _ (fun _ h => by cases h) h) hst,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg,
    fun l a l' h => hp.io l a l' (by
      cases h with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by rwa [hcaps] at h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by rwa [hcaps] at h1))⟩
  · have : σ.kheap q = some (.tcb t') := by
      by_cases hq : q = p
      · subst hq; simp [updHeap] at h
      · simpa [updHeap, Function.update_of_ne hq] using h
    exact hp.domMap q t' this
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap y a (by rwa [hcaps] at h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap y (by rwa [hcaps] at h1) h2)
    | threadSt _ _ st _ h1 h2 => exact hp.objs _ _ _ (.threadSt x0 y st a (by rwa [hst] at h1) h2)
    | bound _ _ _ h1 h2 => exact hp.objs _ _ _ (.bound x0 y a (by rwa [hto] at h1) h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      have hv : vcpuAt (updHeap σ p (.notification n')) y = vcpuAt σ y := by
        by_cases hx : y = p
        · subst hx; simp [vcpuAt, updHeap, hk]
        · simp [vcpuAt, updHeap, Function.update_of_ne hx]
      exact hp.objs _ _ _ (.hrefTcb x0 y ⟨vc, by rwa [hv] at hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      have hv : vcpuAt (updHeap σ p (.notification n')) x0 = vcpuAt σ x0 := by
        by_cases hx : x0 = p
        · subst hx; simp [vcpuAt, updHeap, hk]
        · simp [vcpuAt, updHeap, Function.update_of_ne hx]
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, by rwa [hv] at hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, m, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, m, hnt x0 _ (fun _ h => by cases h) hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, m, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, m, hnt x0 _ (fun _ h => by cases h) hs, ht⟩)
    | tcbSc _ _ h1 => exact hp.objs _ _ _ (.tcbSc y x0 (by rwa [hto] at h1))
    | ntfnSc _ _ h1 =>
      obtain ⟨n0, hn, hv⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.notification.injEq] at hn
        subst hn
        rcases hsc y hv with hv | hv
        · exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n, hk, hv⟩)
        · exact hv
      · exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n0, by simpa [updHeap, Function.update_of_ne hq] using hn, hv⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, hnt _ _ (fun _ h => by cases h) hkk, ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha, rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r y a ⟨r', by rwa [hcaps] at hcap, ha, rep,
        hnt r _ (fun _ h => by cases h) hkk, ht⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hv, hrr⟩ := h1
      exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, hnt x0 _ (fun _ h => by cases h) hv, hrr⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2


theorem PasRefined.of_tcbScSet {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} {x x' : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (he : TcbPolSubS aag t x x') : PasRefined aag (updHeap σ t (.tcb x')) := by
  have hK : VsKeepA σ (updHeap σ t (.tcb x')) := VsKeepA.of_update hk (by simp [IsVsObj]) (by simp [IsVsObj]) rfl rfl
  have hcaps : capsOfState (updHeap σ t (.tcb x')) = capsOfState σ := by
    funext ptr
    rw [capsOfState_updHeap]
    by_cases h : ptr.1 = t
    · rw [if_pos h]
      unfold capsOfState
      rw [h, hk]
      show tcbCnodeMap x' ptr.2 = tcbCnodeMap x ptr.2
      rw [he.slots]
    · rw [if_neg h]
  have hot : ∀ q ko, (∀ y, ko ≠ .tcb y) → (updHeap σ t (.tcb x')).kheap q = some ko → σ.kheap q = some ko := by
    intro q ko hko h
    by_cases hq : q = t
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      exact absurd h.symm (hko x')
    · simpa [updHeap, Function.update_of_ne hq] using h
  have vcBack : ∀ v w, vcpuAt (updHeap σ t (.tcb x')) v = some w → vcpuAt σ v = some w := by
    intro v w h
    have h' : (updHeap σ t (.tcb x')).kheap v = some (.archObj (.vcpu w)) := by
      unfold vcpuAt at h; split at h <;> simp_all
    simp [vcpuAt, hot v _ (fun _ h => by cases h) h']
  have hq : ∀ q y', tcbOf (updHeap σ t (.tcb x')) q = some y' → (q = t ∧ y' = x') ∨ (q ≠ t ∧ tcbOf σ q = some y') := by
    intro q y' h
    by_cases hqt : q = t
    · subst hqt
      simp only [tcbOf, updHeap, Function.update_self, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    · refine Or.inr ⟨hqt, ?_⟩
      simpa [tcbOf, updHeap, Function.update_of_ne hqt] using h
  have hxt : tcbOf σ t = some x := by simp [tcbOf, hk]
  refine ⟨hp.wf, fun i => hp.irqMap i, fun p t' h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_, fun l a l' h => ?_,
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
    ?_,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg,
    fun l a l' h => hp.io l a l' (by
      cases h with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by rwa [hcaps] at h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by rwa [hcaps] at h1))⟩
  · by_cases hqt : p = t
    · subst hqt
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      rcases he.dom with hd | hd
      · rw [hd]; exact hp.domMap _ _ hk
      · exact hd
    · exact hp.domMap p t' (by simpa [updHeap, Function.update_of_ne hqt] using h)
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap y a (by rwa [hcaps] at h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap y (by rwa [hcaps] at h1) h2)
    | threadSt _ _ st _ h1 h2 =>
      have h1' : ((tcbOf (updHeap σ t (.tcb x')) x0).map Tcb.tcbState) = some st := h1
      cases hto : tcbOf (updHeap σ t (.tcb x')) x0 with
      | none => rw [hto] at h1'; simp at h1'
      | some y' =>
        rw [hto] at h1'
        simp only [Option.map_some, Option.some.injEq] at h1'
        rcases hq x0 y' hto with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
        · rcases he.state with hs | hs
          · exact hp.objs _ _ _ (.threadSt x0 y st a (by simp [tcbStates, hxt, ← h1', hs]) h2)
          · rw [← h1', hs] at h2; exact absurd h2 (by simp)
        · exact hp.objs _ _ _ (.threadSt x0 y st a (by simp [tcbStates, hold, h1']) h2)
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      rcases hq x0 t' ht' with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
      · rcases he.bound with hb' | hb' | ⟨n, hn, hr, hre, hrt⟩
        · rw [hb'] at hb; exact hp.objs _ _ _ (.bound x0 y a ⟨x, hxt, hb⟩ h2)
        · rw [hb'] at hb; simp at hb
        · rw [hn] at hb
          have : n = y := (Option.some.inj hb)
          subst this
          rcases h2 with rfl | rfl | rfl
          · exact hr
          · exact hre
          · exact hrt
      · exact hp.objs _ _ _ (.bound x0 y a ⟨t', hold, hb⟩ h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefTcb x0 y ⟨vc, vcBack y vc hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, vcBack x0 vc hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, n, hot x0 _ (fun _ h => by cases h) hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, n, hot x0 _ (fun _ h => by cases h) hs, ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨x1, hx1, hv⟩ := h1
      rcases hq y x1 hx1 with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
      · rcases he.sc with h3 | h3 | ⟨sc, h3, h4⟩
        · rw [h3] at hv; exact hp.objs _ _ _ (.tcbSc y x0 ⟨x, hxt, hv⟩)
        · rw [h3] at hv; simp at hv
        · rw [h3] at hv; cases hv; exact h4
      · exact hp.objs _ _ _ (.tcbSc y x0 ⟨x1, hold, hv⟩)
    | ntfnSc _ _ h1 =>
      obtain ⟨n0, hn, hv⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n0, hot x0 _ (fun _ h => by cases h) hn, hv⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, hot _ _ (fun _ h => by cases h) hkk, ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha, rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r y a ⟨r', by rwa [hcaps] at hcap, ha, rep,
        hot r _ (fun _ h => by cases h) hkk, ht⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hv, hrr⟩ := h1
      exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, hot x0 _ (fun _ h => by cases h) hv, hrr⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2
  · intro q y ep r pl hqq hst
    have hty : tcbOf (updHeap σ t (.tcb x')) q = some y := by unfold tcbOf; rw [hqq]
    rcases hq q y hty with ⟨hqt, hyy⟩ | ⟨hne, hold⟩
    · subst hyy
      subst hqt
      rcases he.state with h | h
      · exact hp.recvReplyLabel _ x ep r pl hk (h.symm.trans hst)
      · exfalso
        rw [hst] at h
        have hm : (ep, Auth.receive) ∈ tcbStToAuth (.blockedOnReceive ep (some r) pl) := Or.inl rfl
        rw [h] at hm
        simp at hm
    · exact hp.recvReplyLabel q y ep r pl (kheap_of_tcbOf hold) hst


theorem PasRefined.of_replyUpd {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {r r' : Reply}
    (hk : σ.kheap p = some (.reply r)) (hrt : r'.replyTcb = r.replyTcb) :
    PasRefined aag (updHeap σ p (.reply r')) := by
  have hnt : ∀ q ko, (∀ y, ko ≠ .reply y) → (updHeap σ p (.reply r')).kheap q = some ko →
      σ.kheap q = some ko := by
    intro q ko hko h
    by_cases hq : q = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      exact absurd h.symm (hko r')
    · simpa [updHeap, Function.update_of_ne hq] using h
  have hto : tcbOf (updHeap σ p (.reply r')) = tcbOf σ := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [tcbOf, updHeap, hk]
    · simp [tcbOf, updHeap, Function.update_of_ne hq]
  have hK : VsKeepA σ (updHeap σ p (.reply r')) := VsKeepA.of_update hk (by simp [IsVsObj]) (by simp [IsVsObj]) rfl rfl
  have hcaps : capsOfState (updHeap σ p (.reply r')) = capsOfState σ := by
    funext ptr
    rw [capsOfState_updHeap]
    by_cases h : ptr.1 = p
    · rw [if_pos h]
      unfold capsOfState
      rw [h, hk]
      rfl
    · rw [if_neg h]
  have hst : tcbStates (updHeap σ p (.reply r')) = tcbStates σ := by
    funext q; unfold tcbStates; rw [hto]
  refine ⟨hp.wf, fun i => hp.irqMap i, fun q t' h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_, fun l a l' h => ?_,
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
    fun t x ep r pl h hst => hp.recvReplyLabel t x ep r pl (hnt t _ (fun _ h => by cases h) h) hst,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg,
    fun l a l' h => hp.io l a l' (by
      cases h with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by rwa [hcaps] at h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by rwa [hcaps] at h1))⟩
  · have : σ.kheap q = some (.tcb t') := by
      by_cases hq : q = p
      · subst hq; simp [updHeap] at h
      · simpa [updHeap, Function.update_of_ne hq] using h
    exact hp.domMap q t' this
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap y a (by rwa [hcaps] at h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap y (by rwa [hcaps] at h1) h2)
    | threadSt _ _ st _ h1 h2 => exact hp.objs _ _ _ (.threadSt x0 y st a (by rwa [hst] at h1) h2)
    | bound _ _ _ h1 h2 => exact hp.objs _ _ _ (.bound x0 y a (by rwa [hto] at h1) h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      have hv : vcpuAt (updHeap σ p (.reply r')) y = vcpuAt σ y := by
        by_cases hx : y = p
        · subst hx; simp [vcpuAt, updHeap, hk]
        · simp [vcpuAt, updHeap, Function.update_of_ne hx]
      exact hp.objs _ _ _ (.hrefTcb x0 y ⟨vc, by rwa [hv] at hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      have hv : vcpuAt (updHeap σ p (.reply r')) x0 = vcpuAt σ x0 := by
        by_cases hx : x0 = p
        · subst hx; simp [vcpuAt, updHeap, hk]
        · simp [vcpuAt, updHeap, Function.update_of_ne hx]
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, by rwa [hv] at hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, m, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, m, hnt x0 _ (fun _ h => by cases h) hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, m, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, m, hnt x0 _ (fun _ h => by cases h) hs, ht⟩)
    | tcbSc _ _ h1 => exact hp.objs _ _ _ (.tcbSc y x0 (by rwa [hto] at h1))
    | ntfnSc _ _ h1 =>
      obtain ⟨n0, hn, hv⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n0, hnt x0 _ (fun _ h => by cases h) hn, hv⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hv, hrr⟩ := h1
      exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, hnt x0 _ (fun _ h => by cases h) hv, hrr⟩)
    | replyTcb x0 _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.reply.injEq] at hkk
        subst hkk
        rw [hrt] at ht
        exact hp.objs _ _ _ (.replyTcb _ _ ⟨r, hk, ht⟩)
      · exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, by simpa [updHeap, Function.update_of_ne hq] using hkk, ht⟩)
    | replyCapTcb ptr rr _ a h1 =>
      obtain ⟨r0, hcap, ha, rep, hkk, ht⟩ := h1
      by_cases hq : rr = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.reply.injEq] at hkk
        subst hkk
        rw [hrt] at ht
        exact hp.objs _ _ _ (.replyCapTcb ptr rr y a ⟨r0, by rwa [hcaps] at hcap, ha, r, hk, ht⟩)
      · exact hp.objs _ _ _ (.replyCapTcb ptr rr y a ⟨r0, by rwa [hcaps] at hcap, ha, rep,
          by simpa [updHeap, Function.update_of_ne hq] using hkk, ht⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2


theorem Integrity.of_updAtomic (hm : aag.mayEditReadyQueues) {σ : State Z} {p : ObjRef} {old new : KernelObject}
    (hold : σ.kheap p = some old) (ho : NonArchObj old) (hn : NonArchObj new) (hfpu : ∀ hw, objFpu hw old = objFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some old) (some new)) :
    Integrity aag σ (updHeap σ p new) :=
  Integrity.of_setObject hm hold rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl ho hn hfpu hobj

end

end Fl4Proofs.P4
