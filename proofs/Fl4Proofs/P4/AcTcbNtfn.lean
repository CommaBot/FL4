/-
P4 (DESIGN.md §9), S2c, AArch64 (row c5): **`TCBBindNotification` / `TCBUnbindNotification` keep `Integrity` and
`PasRefined`** (l4v `bind_notification_respects`, `invoke_tcb_unbind_notification_respects`,
`invoke_tcb_ntfn_control_pas_refined`).

Authority (l4v `authorised_tcb_inv`, `NotificationControl`): the TCB is the subject's, and for a bind both
`receive` and `reset` from the subject to the notification are in the policy. The notification is written through the
S0 `ntfn` constructor (`troa_ntfn`); the TCB write is `lrefl`; the new `tcbBoundNotification` edge is one of the two
authorised policy edges (`TcbPolSub.bound`). An unbind needs no premise: the thread's own `bound` edge (`reset`, from
the subject's label) already authorises the notification write.

No other premises. New module; no existing statement changed.
-/
import Fl4Proofs.P4.AcTcbBase

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-! ### Simple-object accessors -/

theorem partialInv_spec {α β : Type} [Nonempty α] {f : α → β} {x : β} {a : α} (h : partialInv f x = some a) :
    f a = x := by
  unfold partialInv at h
  split_ifs at h with he
  have := Option.some.inj h
  subst this
  unfold The
  rw [dif_pos he]
  exact (Classical.choose_spec he).1

theorem getSimpleKo_ntfn {p : ObjRef} {σ : State Z} {y : Notification × State Z}
    (h : y ∈ ((getSimpleKo KernelObject.notification p : SMonad Z Notification) σ).1) :
    σ.kheap p = some (.notification y.1) ∧ y.2 = σ := by
  unfold getSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  cases hpi : partialInv KernelObject.notification ko with
  | none => simp [hpi, NonDet.fail] at h2
  | some e =>
    simp only [hpi] at h2
    have : y = (e, s1) := h2
    subst this
    refine ⟨?_, rfl⟩
    rw [hk]
    exact congrArg some (partialInv_spec hpi).symm

theorem setSimpleKo_ntfn {p : ObjRef} {n' : Notification} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((setSimpleKo KernelObject.notification p n' : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap p = some (.notification n) ∧ y = ((), updHeap σ p (.notification n')) := by
  unfold setSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = ((), s1) := hy3.2
  have hne := hy3.1
  subst hy3'
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨old, hold, e4⟩ := setObject_memC h3
  refine ⟨a, ?_, e4⟩
  rw [hk]
  exact congrArg some (partialInv_spec ha).symm

theorem setNtfnBound_mem {p : ObjRef} {new : Option ObjRef} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((setNtfnObjRef ntfnBoundTcbUpdate p new : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap p = some (.notification n) ∧
      y = ((), updHeap σ p (.notification { n with ntfnBoundTcb := new })) := by
  unfold setNtfnObjRef updateSkObjRef at h
  obtain ⟨⟨n, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk, e⟩ := getSimpleKo_ntfn hy1
  simp only at hk e
  subst e
  obtain ⟨n0, hk0, e0⟩ := setSimpleKo_ntfn h1
  refine ⟨n, hk, ?_⟩
  rw [e0]
  rfl

/-! ### Integrity and `PasRefined` of a notification write -/

theorem Integrity.of_ntfnUpd (σ : State Z) (p : ObjRef) (n n' : Notification) (a : Auth)
    (hk : σ.kheap p = some (.notification n)) (ha : a ∈ ({.receive, .notify, .reset} : Set Auth))
    (hpol : (aag.subject, a, aag.objAbs p) ∈ aag.policy) : Integrity aag σ (updHeap σ p (.notification n')) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      refine Relation.ReflTransGen.single ?_
      have hu : (updHeap σ x (.notification n')).kheap x = some (.notification n') := by simp [updHeap]
      rw [hu, hk]
      exact IntegrityAtomic.ntfn n n' a aag.subject ha rfl hpol
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun hn pool hy => ?_⟩
    have hx : x ≠ p := by
      intro hx; subst hx; rw [hk] at hy; cases hy
    simp only [updHeap, Function.update_of_ne hx] at *
    exact ⟨⟨pool, hy⟩, fun pool' h hne => by
      rw [hy] at h
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
      exact absurd h hne⟩
  hyp x := fun _ v hv => by
    have hv' : vcpuAt (updHeap σ p (.notification n')) x = vcpuAt σ x := by
      by_cases hx : x = p
      · subst hx; simp [vcpuAt, updHeap, hk]
      · simp [vcpuAt, updHeap, Function.update_of_ne hx]
    exact Or.inl (by rw [hv']; exact hv)
  fpu x := fun hn => by
    have hto : tcbOf (updHeap σ p (.notification n')) x = tcbOf σ x := by
      by_cases hx : x = p
      · subst hx; simp [tcbOf, updHeap, hk]
      · simp [tcbOf, updHeap, Function.update_of_ne hx]
    exact fpuOfState_congr (by rw [hto]) rfl rfl
  io q := Or.inl rfl

theorem PasRefined.of_ntfnUpd {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {n n' : Notification}
    (hk : σ.kheap p = some (.notification n)) (hsc : n'.ntfnSc = n.ntfnSc) :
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
  refine ⟨hp.wf, fun i => hp.irqMap i, fun q t' h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_,
    fun l a l' h => ?_, fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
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
        rw [hsc] at hv
        exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n, hk, hv⟩)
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
      obtain ⟨s0, n0, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, hnt x0 _ (fun _ h => by cases h) hv, hr⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2

/-! ### The steps -/

theorem threadGet_memT {α : Type} {f : Tcb → α} {t : ObjRef} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((threadGet f t : SMonad Z α) σ).1) : ∃ x, σ.kheap t = some (.tcb x) ∧ y = (f x, σ) := by
  unfold threadGet at h
  obtain ⟨⟨x, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hx, e1⟩ := getsThe_mem' hy1
  simp only at hx e1
  have e2 := pure_mem h1
  subst e1
  exact ⟨x, getTcb_some hx, by rw [e2]⟩

/-- **`bindNotification`** (the bind needs `receive`, `reset` and, since S1, `timerBound` to the notification). -/
theorem bindNotification_step {σ : State Z} {tcb n : ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hs : aag.objAbs tcb = aag.subject) (hr : (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy)
    (hrs : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hrt : (aag.subject, Auth.timerBound, aag.objAbs n) ∈ aag.policy)
    (h : y ∈ ((bindNotification tcb n : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold bindNotification at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ntf, hk, e1⟩ := setNtfnBound_mem hy1
  have hs1 : s1 = updHeap σ n (.notification { ntf with ntfnBoundTcb := some tcb }) := (Prod.mk.inj e1).2
  subst hs1
  have I1 := Integrity.of_ntfnUpd σ n ntf { ntf with ntfnBoundTcb := some tcb } .receive hk (by simp) hr
  have P1 : PasRefined aag (updHeap σ n (.notification { ntf with ntfnBoundTcb := some tcb })) :=
    hp.of_ntfnUpd hk rfl
  unfold setTcbObjRef at h1
  obtain ⟨x, hkx, rfl⟩ := threadSet_memT h1
  refine ⟨Integrity.trans I1 (Integrity.of_ownedUpd _ tcb _ hs), P1.of_tcbPol hkx ?_⟩
  exact ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨n, rfl, by rw [hs]; exact hr, by rw [hs]; exact hrs, by rw [hs]; exact hrt⟩), Or.inl rfl, Or.inl rfl⟩

/-- **`unbindNotification`**: no premise besides the TCB being the subject's. -/
theorem unbindNotification_step {σ : State Z} {tcb : ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hs : aag.objAbs tcb = aag.subject) (h : y ∈ ((unbindNotification tcb : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold unbindNotification at h
  obtain ⟨⟨no, s1⟩, hy1, h1⟩ := bind_mem h
  unfold getTcbObjRef at hy1
  obtain ⟨x, hkx0, e1⟩ := threadGet_memT hy1
  have e1' : no = x.tcbBoundNotification ∧ s1 = σ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := e1'
  cases hb : x.tcbBoundNotification with
  | none =>
    rw [hb] at h1
    have : y = ((), s1) := h1
    subst this
    exact ⟨Integrity.refl _ _, hp⟩
  | some n =>
    rw [hb] at h1
    have hedge : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy := by
      have := hp.objs _ _ _ (StateObjsToPolicy.bound tcb n .reset ⟨x, by simp [tcbOf, hkx0], hb⟩ (Or.inr (Or.inl rfl)))
      rwa [hs] at this
    obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
    obtain ⟨ntf, hk, e2⟩ := setNtfnBound_mem hy2
    have hs2 : s2 = updHeap s1 n (.notification { ntf with ntfnBoundTcb := none }) := (Prod.mk.inj e2).2
    subst hs2
    have I1 := Integrity.of_ntfnUpd s1 n ntf { ntf with ntfnBoundTcb := none } .reset hk (by simp) hedge
    have P1 : PasRefined aag (updHeap s1 n (.notification { ntf with ntfnBoundTcb := none })) :=
      hp.of_ntfnUpd hk rfl
    unfold setTcbObjRef at h2
    obtain ⟨x2, hkx, rfl⟩ := threadSet_memT h2
    refine ⟨Integrity.trans I1 (Integrity.of_ownedUpd _ tcb _ hs), P1.of_tcbPol hkx ?_⟩
    exact ⟨rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl rfl, Or.inl rfl⟩

end

end Fl4Proofs.P4
