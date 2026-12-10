/-
P4 (DESIGN.md §9), S2f, AArch64: **single-object updates that only drop authority** (finalisation's TCB,
notification and endpoint writes). `Integrity.of_finObj`: replacing a non-arch object, FPU view unchanged, nothing else
touched. `PasRefined.of_shrink`: the new object confers no policy edge the old one did not (`ObjShrink`). Unlike S1's
`of_setObject` no `mayEditReadyQueues` is needed, since no queue moves. Outcome lemmas for `threadSet`,
`getNotification` and `setNotification`. No premises.
-/
import Fl4ProofsA64.P4.AcCsPrim

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The new object confers no policy edge the old one did not. -/
def ObjShrink : KernelObject → KernelObject → Prop
  | .tcb t, .tcb t' => capOf (.tcb t') = capOf (.tcb t) ∧
      (t'.tcbBoundNotification = t.tcbBoundNotification ∨ t'.tcbBoundNotification = none) ∧
      (t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu ∨ t'.tcbArch.tcbVcpu = none) ∧
      (t'.tcbExt.tcbRunVcpu = t.tcbExt.tcbRunVcpu ∨ t'.tcbExt.tcbRunVcpu = none) ∧
      (t'.tcbSchedContext = t.tcbSchedContext ∨ t'.tcbSchedContext = none) ∧ t'.tcbDomain = t.tcbDomain ∧
      (∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState) ∧
      (∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = .blockedOnReceive ep (some r) pl)
  | .notification x, .notification x' => x'.ntfnSc = x.ntfnSc ∨ x'.ntfnSc = none
  | .endpoint _, .endpoint _ => True
  | .reply r, .reply r' => r'.replyTcb = r.replyTcb ∨ r'.replyTcb = none
  | .schedContext s _, .schedContext s' _ => (s'.scTcb = s.scTcb ∨ s'.scTcb = none) ∧
      (∀ r ∈ s'.scReplies, r ∈ s.scReplies) ∧ (s'.scYieldFrom = s.scYieldFrom ∨ s'.scYieldFrom = none)
  | .archObj (.vcpu v), .archObj (.vcpu v') => (v'.vcpuTcb = v.vcpuTcb ∨ v'.vcpuTcb = none) ∧
      (v'.vcpuExt.runCaller = v.vcpuExt.runCaller ∨ v'.vcpuExt.runCaller = none)
  | _, _ => False

/-- The FPU view of one object. -/
def finObjFpu (hw : FpuState) : KernelObject → Option FpuState
  | .tcb t => some (if t.tcbArch.tcbCurFpu = true then hw else t.tcbArch.tcbContext.userFpuState)
  | _ => none

theorem fpuOfState_fin (hw : FpuState) (σ : State Z) (t : ObjRef) :
    fpuOfState hw σ t = (σ.kheap t).bind (finObjFpu hw) := by
  unfold fpuOfState tcbOf
  cases h : σ.kheap t with
  | none => simp
  | some ko => cases ko <;> simp [finObjFpu]

theorem Integrity.of_finObj {σ : State Z} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (ho : ∀ a, old ≠ .archObj a) (hn : ∀ a, new ≠ .archObj a) (hfpu : ∀ hw, finObjFpu hw old = finObjFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some old) (some new)) :
    Integrity aag σ (updHeap σ p new) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      simp only [updHeap, Function.update_self, hold]; exact hobj
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun _ pool hy => ?_⟩
    have hxp : x ≠ p := by
      rintro rfl
      rw [hold] at hy
      exact ho _ (Option.some.inj hy)
    simp only [updHeap, Function.update_of_ne hxp]
    refine ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩
    rw [hy] at h
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
    exact absurd h hne
  hyp x := by
    refine ⟨rfl, fun _ => ?_⟩
    have hv : vcpuAt (updHeap σ p new) x = vcpuAt σ x := by
      unfold vcpuAt
      by_cases hx : x = p
      · subst hx
        simp only [updHeap, Function.update_self, hold]
        cases old <;> cases new <;> first | rfl | exact absurd rfl (ho _) | exact absurd rfl (hn _)
      · simp only [updHeap, Function.update_of_ne hx]
    rw [hv]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    rw [fpuOfState_fin, fpuOfState_fin]
    by_cases hx : x = p
    · subst hx; simp [updHeap, hold, hfpu]
    · simp [updHeap, Function.update_of_ne hx]

theorem ObjShrink.nonVs {old new : KernelObject} (h : ObjShrink old new) : ¬ IsVsObj old ∧ ¬ IsVsObj new := by
  rcases old with _ | _ | _ | _ | _ | _ | a <;> rcases new with _ | _ | _ | _ | _ | _ | b <;>
    simp only [ObjShrink] at h <;> first
    | exact absurd h id
    | (simp [IsVsObj]; done)
    | ((cases a <;> cases b) <;> simp_all [ObjShrink, IsVsObj])

theorem PasRefined.of_shrink {σ : State Z} {p : ObjRef} {old new : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some old) (hs : ObjShrink old new) : PasRefined aag (updHeap σ p new) := by
  have hK : VsKeepA σ (updHeap σ p new) := VsKeepA.of_update hold hs.nonVs.1 hs.nonVs.2 rfl rfl
  have cs : ∀ ptr, capsOfState (updHeap σ p new) ptr = capsOfState σ ptr := by
    intro ptr
    rw [capsOfState_updHeap]
    by_cases hx : ptr.1 = p
    · rw [if_pos hx]
      unfold capsOfState
      rw [hx, hold]
      cases old with
      | tcb t => cases new <;> simp only [ObjShrink] at hs; exact congrFun hs.1 ptr.2
      | notification n => cases new <;> simp only [ObjShrink] at hs; rfl
      | endpoint e => cases new <;> simp only [ObjShrink] at hs; rfl
      | reply r => cases new <;> simp only [ObjShrink] at hs; rfl
      | schedContext sc n => cases new <;> simp only [ObjShrink] at hs; rfl
      | archObj a =>
        cases a with
        | vcpu v =>
          cases new with
          | archObj b =>
            cases b with
            | vcpu v' => rfl
            | _ => simp only [ObjShrink] at hs
          | _ => simp only [ObjShrink] at hs
        | _ => simp only [ObjShrink] at hs
      | _ => simp only [ObjShrink] at hs
    · rw [if_neg hx]
  have same : ∀ v ko, (updHeap σ p new).kheap v = some ko → v ≠ p → σ.kheap v = some ko := by
    intro v ko h hv; simpa [updHeap, Function.update_of_ne hv] using h
  -- a heap object that is neither a TCB, a notification nor an endpoint is unchanged
  have other : ∀ v ko, (updHeap σ p new).kheap v = some ko → (∀ t, ko ≠ .tcb t) → (∀ n, ko ≠ .notification n) →
      (∀ e, ko ≠ .endpoint e) → (∀ vc, ko ≠ .archObj (.vcpu vc)) →
      (∀ r, ko ≠ .reply r) → (∀ sc n, ko ≠ .schedContext sc n) → σ.kheap v = some ko := by
    intro v ko h h1 h2 h3 h4 h5 h6
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      exfalso
      cases new with
      | tcb t => exact h1 _ rfl
      | notification n => exact h2 _ rfl
      | endpoint e => exact h3 _ rfl
      | reply r => exact h5 _ rfl
      | schedContext sc n => exact h6 _ _ rfl
      | archObj a =>
        cases a with
        | vcpu vc => exact h4 _ rfl
        | _ =>
          cases old with
          | archObj b => cases b <;> simp only [ObjShrink] at hs
          | _ => simp only [ObjShrink] at hs
      | _ =>
        cases old with
        | archObj b => cases b <;> simp only [ObjShrink] at hs
        | _ => simp only [ObjShrink] at hs
    · exact same v ko h hv
  have tc : ∀ q t', tcbOf (updHeap σ p new) q = some t' → ∃ t, tcbOf σ q = some t ∧
      (t'.tcbBoundNotification = t.tcbBoundNotification ∨ t'.tcbBoundNotification = none) ∧
      (t'.tcbArch.tcbVcpu = t.tcbArch.tcbVcpu ∨ t'.tcbArch.tcbVcpu = none) ∧
      (t'.tcbExt.tcbRunVcpu = t.tcbExt.tcbRunVcpu ∨ t'.tcbExt.tcbRunVcpu = none) ∧
      (t'.tcbSchedContext = t.tcbSchedContext ∨ t'.tcbSchedContext = none) ∧ t'.tcbDomain = t.tcbDomain ∧
      (∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState) := by
    intro q t' h
    by_cases hq : q = p
    · subst hq
      simp only [tcbOf, updHeap, Function.update_self] at h
      cases new <;> simp at h
      subst h
      cases old <;> simp only [ObjShrink] at hs
      rename_i t
      exact ⟨t, by simp [tcbOf, hold], hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
    · rw [tcbOf_updHeap_ne σ new hq] at h
      exact ⟨t', h, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ hx => hx⟩
  have rcvT : ∀ q t', tcbOf (updHeap σ p new) q = some t' → ∃ t, tcbOf σ q = some t ∧
      ∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = .blockedOnReceive ep (some r) pl := by
    intro q t' h
    by_cases hq : q = p
    · subst hq
      simp only [tcbOf, updHeap, Function.update_self] at h
      cases new <;> simp at h
      subst h
      cases old <;> simp only [ObjShrink] at hs
      rename_i t
      exact ⟨t, by simp [tcbOf, hold], hs.2.2.2.2.2.2.2⟩
    · rw [tcbOf_updHeap_ne σ new hq] at h
      exact ⟨t', h, fun _ _ _ h => h⟩
  have ntf : ∀ v x', (updHeap σ p new).kheap v = some (.notification x') →
      ∃ x, σ.kheap v = some (.notification x) ∧ (x'.ntfnSc = x.ntfnSc ∨ x'.ntfnSc = none) := by
    intro v x' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old <;> simp only [ObjShrink] at hs
      exact ⟨_, hold, hs⟩
    · exact ⟨x', same v _ h hv, Or.inl rfl⟩
  have vcp : ∀ v vc', (updHeap σ p new).kheap v = some (.archObj (.vcpu vc')) →
      ∃ vc, σ.kheap v = some (.archObj (.vcpu vc)) ∧ (vc'.vcpuTcb = vc.vcpuTcb ∨ vc'.vcpuTcb = none) ∧
        (vc'.vcpuExt.runCaller = vc.vcpuExt.runCaller ∨ vc'.vcpuExt.runCaller = none) := by
    intro v vc' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old with
      | archObj b =>
        cases b with
        | vcpu vc => exact ⟨vc, hold, hs⟩
        | _ => simp only [ObjShrink] at hs
      | _ => simp only [ObjShrink] at hs
    · exact ⟨vc', same v _ h hv, Or.inl rfl, Or.inl rfl⟩
  have rp : ∀ v r', (updHeap σ p new).kheap v = some (.reply r') →
      ∃ r, σ.kheap v = some (.reply r) ∧ (r'.replyTcb = r.replyTcb ∨ r'.replyTcb = none) := by
    intro v r' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old with
      | reply r => exact ⟨r, hold, hs⟩
      | archObj b => cases b <;> simp only [ObjShrink] at hs
      | _ => simp only [ObjShrink] at hs
    · exact ⟨r', same v _ h hv, Or.inl rfl⟩
  have scp : ∀ v s' n', (updHeap σ p new).kheap v = some (.schedContext s' n') →
      ∃ s n, σ.kheap v = some (.schedContext s n) ∧ (s'.scTcb = s.scTcb ∨ s'.scTcb = none) ∧
        (∀ r ∈ s'.scReplies, r ∈ s.scReplies) ∧ (s'.scYieldFrom = s.scYieldFrom ∨ s'.scYieldFrom = none) := by
    intro v s' n' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old with
      | schedContext s n => exact ⟨s, n, hold, hs⟩
      | archObj b => cases b <;> simp only [ObjShrink] at hs
      | _ => simp only [ObjShrink] at hs
    · exact ⟨s', n', same v _ h hv, Or.inl rfl, fun _ h => h, Or.inl rfl⟩
  refine
  { wf := hp.wf
    irqMap := hp.irqMap
    replyCapLabel := fun sl r rr h => hp.replyCapLabel sl r rr (cs sl ▸ h)
    replyGrantLabel := fun sl r rr h hg => hp.replyGrantLabel sl r rr (cs sl ▸ h) hg
    recvReplyLabel := fun t x ep r pl hk hst => by
      obtain ⟨t0, ht0, hr⟩ := rcvT t x (by unfold tcbOf; rw [hk])
      exact hp.recvReplyLabel t t0 ep r pl (kheap_of_tcbOf ht0) (hr ep r pl hst)
    domMap := fun q tq hq => ?_
    objs := fun x a y h => ?_
    asids := fun l a l' h => hp.asids l a l' (by
      cases h with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [cs] using h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp h1 h2
      | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2)
    irqs := fun l a l' h => hp.irqs l a l' (by
      cases h with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2) }
  · obtain ⟨t, ht, -, -, -, -, hd, -⟩ := tc q tq (by unfold tcbOf; rw [hq])
    rw [hd]
    refine hp.domMap q t ?_
    unfold tcbOf at ht
    cases hk : σ.kheap q with
    | none => simp [hk] at ht
    | some ko =>
      cases ko <;> simp [hk] at ht
      rw [ht]
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap _ _ (cs ptr ▸ h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap _ (cs ptr ▸ h1) h2)
    | threadSt _ _ st _ h1 h2 =>
      obtain ⟨t', ht', hst⟩ : ∃ t', tcbOf (updHeap σ p new) x = some t' ∧ t'.tcbState = st := by
        simpa [tcbStates, Option.map_eq_some_iff] using h1
      obtain ⟨t, ht, -, -, -, -, -, hsub⟩ := tc x t' ht'
      exact hp.objs _ _ _ (.threadSt x y t.tcbState a (by simp [tcbStates, ht]) (hsub _ (hst ▸ h2)))
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      obtain ⟨t, ht, hbb, -⟩ := tc x t' ht'
      rcases hbb with e | e
      · exact hp.objs _ _ _ (.bound x y a ⟨t, ht, e ▸ hb⟩ h2)
      · rw [e] at hb; cases hb
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨t', ht', hv⟩ := h1
      obtain ⟨t, ht, -, e, -⟩ := tc x t' ht'
      rcases e with e | e
      · exact hp.objs _ _ _ (.hrefTcb x y ⟨t, ht, e ▸ hv⟩)
      · rw [e] at hv; cases hv
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      obtain ⟨vc0, h0, e, -⟩ := vcp x vc hv
      rcases e with e | e
      · exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | runTcb _ _ h1 =>
      obtain ⟨t', ht', hv⟩ := h1
      obtain ⟨t, ht, -, -, e, -⟩ := tc x t' ht'
      rcases e with e | e
      · exact hp.objs _ _ _ (.runTcb x y ⟨t, ht, e ▸ hv⟩)
      · rw [e] at hv; cases hv
    | runVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      obtain ⟨vc0, h0, -, e⟩ := vcp x vc hv
      rcases e with e | e
      · exact hp.objs _ _ _ (.runVcpu x y ⟨vc0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hv, ht⟩ := h1
      obtain ⟨s1, n1, h1, e, -, -⟩ := scp x s0 n hv
      rcases e with e | e
      · exact hp.objs _ _ _ (.scTcb x y ⟨s1, n1, h1, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hv, ht⟩ := h1
      obtain ⟨s1, n1, h1, -, -, e⟩ := scp x s0 n hv
      rcases e with e | e
      · exact hp.objs _ _ _ (.scYieldFrom x y ⟨s1, n1, h1, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | tcbSc _ _ h1 =>
      obtain ⟨t', ht', hv⟩ := h1
      obtain ⟨t, ht, -, -, -, e, -⟩ := tc y t' ht'
      rcases e with e | e
      · exact hp.objs _ _ _ (.tcbSc y x ⟨t, ht, e ▸ hv⟩)
      · rw [e] at hv; cases hv
    | ntfnSc _ _ h1 =>
      obtain ⟨x', hv, ht⟩ := h1
      obtain ⟨x0, h0, e⟩ := ntf x x' hv
      rcases e with e | e
      · exact hp.objs _ _ _ (.ntfnSc x y ⟨x0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      obtain ⟨rep0, h0, e⟩ := rp _ rep hr
      rcases e with e | e
      · exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      obtain ⟨rep0, h0, e⟩ := rp r rep hr
      rcases e with e | e
      · exact hp.objs _ _ _ (.replyCapTcb ptr r _ a ⟨r', cs ptr ▸ hc, ha, rep0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n, hv, hr⟩ := h1
      obtain ⟨s1, n1, h1, -, e, -⟩ := scp x s0 n hv
      exact hp.objs _ _ _ (.scReply x y ⟨s1, n1, h1, e _ hr⟩)

/-! ## Outcomes -/

theorem getsTheTcb_mem {σ : State Z} {p : ObjRef} {y : Tcb × State Z}
    (h : y ∈ ((NonDet.getsThe (getTcb p) : SMonad Z Tcb) σ).1) : σ.kheap p = some (.tcb y.1) ∧ y.2 = σ := by
  unfold NonDet.getsThe getTcb readObject at h
  cases hk : σ.kheap p with
  | none => simp [hk, NonDet.assertOpt, NonDet.fail] at h
  | some ko =>
    cases ko <;> simp [hk, NonDet.assertOpt, NonDet.fail, NonDet.pure] at h
    subst h
    exact ⟨rfl, rfl⟩

theorem threadGet_memF {α : Type} {σ : State Z} {f : Tcb → α} {p : ObjRef} {y : α × State Z}
    (h : y ∈ ((threadGet f p : SMonad Z α) σ).1) : ∃ t, σ.kheap p = some (.tcb t) ∧ y = (f t, σ) := by
  unfold threadGet at h
  obtain ⟨⟨t, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getsTheTcb_mem hz
  dsimp only at hk es h1
  subst es
  exact ⟨t, hk, pure_mem h1⟩

theorem threadSet_memF {σ : State Z} {f : Tcb → Tcb} {p : ObjRef} {x : Unit × State Z}
    (h : x ∈ ((threadSet f p : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap p = some (.tcb t) ∧ x = ((), updHeap σ p (.tcb (f t))) := by
  unfold threadSet at h
  obtain ⟨⟨t, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getsTheTcb_mem hz
  dsimp only at hk es h1
  subst es
  obtain ⟨_, _, e⟩ := setObject_memC h1
  exact ⟨t, hk, e⟩

theorem partialInv_some_of_ne {α β : Type} [Nonempty α] {f : α → β} {x : β} (h : partialInv f x ≠ none) :
    ∃ y, f y = x := by
  by_cases hu : ∃! y, f y = x
  · obtain ⟨y, hy, -⟩ := hu
    exact ⟨y, hy⟩
  · unfold partialInv at h
    rw [if_neg hu] at h
    exact absurd rfl h

theorem getNotification_mem {σ : State Z} {p : ObjRef} {y : Notification × State Z}
    (h : y ∈ ((getNotification p : SMonad Z Notification) σ).1) :
    σ.kheap p = some (.notification y.1) ∧ y.2 = σ := by
  unfold getNotification getSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  dsimp only at h2
  cases hn : partialInv KernelObject.notification ko with
  | none => rw [hn] at h2; simp [NonDet.fail] at h2
  | some n =>
    rw [hn] at h2
    dsimp only at h2
    have e := pure_mem h2
    subst e
    have hne : partialInv KernelObject.notification ko ≠ none := by rw [hn]; simp
    obtain ⟨m, hm⟩ := partialInv_some_of_ne hne
    have : partialInv KernelObject.notification ko = some m := by
      rw [← hm]
      unfold partialInv The
      have hu : ∃! y, KernelObject.notification y = KernelObject.notification m :=
        ⟨m, rfl, fun _ h => KernelObject.notification.inj h⟩
      rw [if_pos hu, dif_pos hu]
      exact congrArg some (KernelObject.notification.inj hu.choose_spec.1)
    rw [hn] at this
    cases this
    exact ⟨hm ▸ hk, rfl⟩

theorem setNotification_mem {σ : State Z} {p : ObjRef} {n : Notification} {x : Unit × State Z}
    (h : x ∈ ((setNotification p n : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap p = some (.notification old) ∧ x = ((), updHeap σ p (.notification n)) := by
  unfold setNotification setSimpleKo at h
  obtain ⟨⟨ko, s⟩, hz, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hz
  cases e
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, e2⟩ := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hne, e3⟩ := hy3
  subst e3
  obtain ⟨old, ho⟩ := partialInv_some_of_ne hne
  obtain ⟨_, _, e⟩ := setObject_memC h3
  exact ⟨old, ho ▸ hk, e⟩

end

end Fl4ProofsA64.P4
