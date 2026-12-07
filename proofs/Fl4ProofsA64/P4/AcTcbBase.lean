/-
P4 (DESIGN.md §9), S2c, AArch64: **a policy-neutral TCB update keeps `PasRefined`; an update of a subject's TCB keeps
`Integrity`** (l4v `thread_set_pas_refined`, `thread_set_integrity_autarch`, `as_user_pas_refined`,
`as_user_integrity_autarch`).

`TcbPolEq x x'`: the TCBs agree on everything the policy reads: the seven cap slots (`tcbCnodeMap`), the thread state,
the bound notification, the VCPU link, the run VCPU, the scheduling context and the domain. Registers, priority, MCP,
flags, the IPC buffer address and the FPU words are not read, so `threadSet` / `asUser` with such an update keep
`PasRefined` (`PasRefined.of_tcbPol`); a write to a TCB labelled `subject` is `lrefl` (`Integrity.of_ownedUpd`).
`PIV.threadSet` / `PIV.asUser` package both as `AcUtIVE`'s `PIV` triples.

No premises. New module; no existing statement changed.
-/
import Fl4ProofsA64.P4.AcUtIVE

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The two TCBs agree on everything `StateObjsToPolicy` and `domMap` read (module docstring). -/
structure TcbPolEq (x x' : Tcb) : Prop where
  slots : tcbCnodeMap x' = tcbCnodeMap x
  state : x'.tcbState = x.tcbState
  bound : x'.tcbBoundNotification = x.tcbBoundNotification
  vcpu : x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu
  run : x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu
  sc : x'.tcbSchedContext = x.tcbSchedContext
  dom : x'.tcbDomain = x.tcbDomain

theorem TcbPolEq.refl (x : Tcb) : TcbPolEq x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.priority (x : Tcb) (p : Priority) : TcbPolEq x { x with tcbPriority := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.mcp (x : Tcb) (p : Priority) : TcbPolEq x { x with tcbMcpriority := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.flags (x : Tcb) (f : TcbFlags) : TcbPolEq x { x with tcbFlags := f } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.context (x : Tcb) (uc : UserContext) :
    TcbPolEq x { x with tcbArch := archTcbContextSet uc x.tcbArch } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TcbPolEq.ipcBuffer (x : Tcb) (p : VSpaceRef) : TcbPolEq x { x with tcbIpcBuffer := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The policy edges of the new TCB are among the old ones, or authorised additions** (`PasRefined.of_tcbPol`): the
cap slots, domain kept; thread state, VCPU link, run VCPU and scheduling context kept or cleared (a state with no
`tcbStToAuth` edge); the bound notification kept, cleared, or set to `n` with both its edges (`receive`, `reset`, `timerBound`) already
in the policy from the TCB's label; the domain kept, or changed to one whose label set contains the TCB's label (`domMap`). -/
structure TcbPolSub (aag : PASA L) (t : ObjRef) (x x' : Tcb) : Prop where
  slots : tcbCnodeMap x' = tcbCnodeMap x
  state : x'.tcbState = x.tcbState ∨ tcbStToAuth x'.tcbState = ∅
  bound : x'.tcbBoundNotification = x.tcbBoundNotification ∨ x'.tcbBoundNotification = none ∨
    ∃ n, x'.tcbBoundNotification = some n ∧ (aag.objAbs t, Auth.receive, aag.objAbs n) ∈ aag.policy ∧
      (aag.objAbs t, Auth.reset, aag.objAbs n) ∈ aag.policy ∧ (aag.objAbs t, Auth.timerBound, aag.objAbs n) ∈ aag.policy
  vcpu : x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∨ x'.tcbArch.tcbVcpu = none
  run : x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu ∨ x'.tcbExt.tcbRunVcpu = none
  sc : x'.tcbSchedContext = x.tcbSchedContext ∨ x'.tcbSchedContext = none
  dom : x'.tcbDomain = x.tcbDomain ∨ aag.objAbs t ∈ aag.domainAbs x'.tcbDomain

theorem TcbPolEq.sub {aag : PASA L} {t : ObjRef} {x x' : Tcb} (h : TcbPolEq x x') : TcbPolSub aag t x x' :=
  ⟨h.slots, Or.inl h.state, Or.inl h.bound, Or.inl h.vcpu, Or.inl h.run, Or.inl h.sc, Or.inl h.dom⟩

/-- **A TCB update that only removes policy edges (or adds authorised ones) keeps `PasRefined`.** -/
theorem PasRefined.of_tcbPol {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} {x x' : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (he : TcbPolSub aag t x x') : PasRefined aag (updHeap σ t (.tcb x')) := by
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
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h), ?_,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg⟩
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
      obtain ⟨x1, hx1, hv⟩ := h1
      rcases hq x0 x1 hx1 with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
      · rcases he.vcpu with h3 | h3
        · rw [h3] at hv; exact hp.objs _ _ _ (.hrefTcb x0 y ⟨x, hxt, hv⟩)
        · rw [h3] at hv; simp at hv
      · exact hp.objs _ _ _ (.hrefTcb x0 y ⟨x1, hold, hv⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, hot x0 _ (fun _ h => by cases h) hvc, ht⟩)
    | runTcb _ _ h1 =>
      obtain ⟨x1, hx1, hv⟩ := h1
      rcases hq x0 x1 hx1 with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
      · rcases he.run with h3 | h3
        · rw [h3] at hv; exact hp.objs _ _ _ (.runTcb x0 y ⟨x, hxt, hv⟩)
        · rw [h3] at hv; simp at hv
      · exact hp.objs _ _ _ (.runTcb x0 y ⟨x1, hold, hv⟩)
    | runVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.runVcpu x0 y ⟨vc, hot x0 _ (fun _ h => by cases h) hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, n, hot x0 _ (fun _ h => by cases h) hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, n, hot x0 _ (fun _ h => by cases h) hs, ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨x1, hx1, hv⟩ := h1
      rcases hq y x1 hx1 with ⟨rfl, rfl⟩ | ⟨hne, hold⟩
      · rcases he.sc with h3 | h3
        · rw [h3] at hv; exact hp.objs _ _ _ (.tcbSc y x0 ⟨x, hxt, hv⟩)
        · rw [h3] at hv; simp at hv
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
      obtain ⟨s0, n0, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, hot x0 _ (fun _ h => by cases h) hv, hr⟩)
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

/-! ### The monadic steps -/

theorem getsThe_mem' {α : Type} {f : State Z → Option α} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((NonDet.getsThe f : SMonad Z α) σ).1) : f σ = some y.1 ∧ y.2 = σ := by
  unfold NonDet.getsThe at h
  cases hf : f σ with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at h
  | some a =>
    simp [hf, NonDet.assertOpt, NonDet.pure] at h
    subst h
    exact ⟨rfl, rfl⟩

theorem getTcb_some {t : ObjRef} {σ : State Z} {x : Tcb} (h : getTcb t σ = some x) : σ.kheap t = some (.tcb x) := by
  unfold getTcb readObject at h
  cases hk : σ.kheap t with
  | none => rw [hk] at h; simp at h
  | some ko =>
    rw [hk] at h
    cases ko <;> simp at h
    subst h; rfl

theorem threadSet_memT {f : Tcb → Tcb} {t : ObjRef} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((threadSet f t : SMonad Z Unit) σ).1) :
    ∃ x, σ.kheap t = some (.tcb x) ∧ y = ((), updHeap σ t (.tcb (f x))) := by
  unfold threadSet at h
  obtain ⟨⟨x, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hx, e1⟩ := getsThe_mem' hy1
  simp only at hx e1
  subst e1
  obtain ⟨old, hold, rfl⟩ := setObject_memC h1
  exact ⟨x, getTcb_some hx, rfl⟩

theorem PIV.threadSet {f : Tcb → Tcb} {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    (hf : ∀ x, TcbPolEq x (f x)) : PIV aag (threadSet f t : SMonad Z Unit) := by
  intro s hs y hy
  obtain ⟨x, hk, rfl⟩ := threadSet_memT hy
  exact ⟨Integrity.of_ownedUpd s t _ hown, hs.of_tcbPol hk (hf x).sub⟩

theorem asUser_mem {α : Type} {f : UserMonad α} {t : ObjRef} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((asUser t f : SMonad Z α) σ).1) :
    ∃ x uc', σ.kheap t = some (.tcb x) ∧ y.2 = updHeap σ t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) := by
  unfold asUser at h
  obtain ⟨⟨x, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hx, e1⟩ := getsThe_mem' hy1
  simp only at hx e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, h3⟩ := bind_mem h2
  have hs3 : s3 = s1 := hy3.2
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨old, hold, e5⟩ := setObject_memC hy5
  have e5' : s5 = updHeap s3 t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) := (Prod.mk.inj e5).2
  have e6 := pure_mem h5
  rw [e6, e5', hs3, e1]
  exact ⟨x, uc', getTcb_some hx, rfl⟩

theorem PIV.asUser {α : Type} {f : UserMonad α} {t : ObjRef} (hown : aag.objAbs t = aag.subject) :
    PIV aag (asUser t f : SMonad Z α) := by
  intro s hs y hy
  obtain ⟨x, uc', hk, e⟩ := asUser_mem hy
  rw [e]
  exact ⟨Integrity.of_ownedUpd s t _ hown, hs.of_tcbPol hk (TcbPolEq.context x uc').sub⟩

end

end Fl4ProofsA64.P4
