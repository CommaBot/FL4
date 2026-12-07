/-
P4 (DESIGN.md §9), S4d, AArch64: **an owned write that links a TCB and a VCPU** (`PasRefined.of_grow`).

`ObjShrink` (`P4/AcFinObj`) is a write of an object of the subject that confers no new policy edge. A VCPU association and a
VCPU run add exactly the `control` edges `hrefTcb`/`hrefVcpu`/`runTcb`/`runVcpu` (`tcbVcpu`, `vcpuTcb`, `tcbRunVcpu`,
`runCaller`). `ObjGrow aag p old new` allows such a link to be set to an object whose label the written object's label
already controls (`PolicyWf`'s reflexivity gives it for two objects of the subject). The proof is `PasRefined.of_shrink`'s,
with the four link cases extended. No premises.
-/
import Fl4ProofsA64.P4.AcFinObj

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A link field of the object written at `p` is kept, cleared, or set to an object `p`'s label controls. -/
def LinkOk (aag : PASA L) (p : ObjRef) (old new : Option ObjRef) : Prop :=
  new = old ∨ new = none ∨ ∃ v, new = some v ∧ (aag.objAbs p, Auth.control, aag.objAbs v) ∈ aag.policy

/-- The new object confers no policy edge the old one did not, but for `control` links of its label (module docstring). -/
def ObjGrow (aag : PASA L) (p : ObjRef) : KernelObject → KernelObject → Prop
  | .tcb t, .tcb t' => capOf (.tcb t') = capOf (.tcb t) ∧
      (t'.tcbBoundNotification = t.tcbBoundNotification ∨ t'.tcbBoundNotification = none) ∧
      LinkOk aag p t.tcbArch.tcbVcpu t'.tcbArch.tcbVcpu ∧ LinkOk aag p t.tcbExt.tcbRunVcpu t'.tcbExt.tcbRunVcpu ∧
      t'.tcbSchedContext = t.tcbSchedContext ∧ t'.tcbDomain = t.tcbDomain ∧
      (∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState) ∧
      (∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = .blockedOnReceive ep (some r) pl)
  | .archObj (.vcpu v), .archObj (.vcpu v') => LinkOk aag p v.vcpuTcb v'.vcpuTcb ∧
      LinkOk aag p v.vcpuExt.runCaller v'.vcpuExt.runCaller
  | _, _ => False

theorem ObjGrow.nonVs {p : ObjRef} {old new : KernelObject} (h : ObjGrow aag p old new) :
    ¬ IsVsObj old ∧ ¬ IsVsObj new := by
  rcases old with _ | _ | _ | _ | _ | _ | a <;> rcases new with _ | _ | _ | _ | _ | _ | b <;>
    simp only [ObjGrow] at h <;> first
    | exact absurd h id
    | (simp [IsVsObj]; done)
    | ((cases a <;> cases b) <;> simp_all [ObjGrow, IsVsObj])


theorem PasRefined.of_grow {σ : State Z} {p : ObjRef} {old new : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some old) (hs : ObjGrow aag p old new) : PasRefined aag (updHeap σ p new) := by
  have hK : VsKeepA σ (updHeap σ p new) := VsKeepA.of_update hold hs.nonVs.1 hs.nonVs.2 rfl rfl
  have cs : ∀ ptr, capsOfState (updHeap σ p new) ptr = capsOfState σ ptr := by
    intro ptr
    rw [capsOfState_updHeap]
    by_cases hx : ptr.1 = p
    · rw [if_pos hx]
      unfold capsOfState
      rw [hx, hold]
      cases old with
      | tcb t => cases new <;> simp only [ObjGrow] at hs; exact congrFun hs.1 ptr.2
      | archObj a =>
        cases a with
        | vcpu v =>
          cases new with
          | archObj b =>
            cases b with
            | vcpu v' => rfl
            | _ => simp only [ObjGrow] at hs
          | _ => simp only [ObjGrow] at hs
        | _ => simp only [ObjGrow] at hs
      | _ => simp only [ObjGrow] at hs
    · rw [if_neg hx]
  have same : ∀ v ko, (updHeap σ p new).kheap v = some ko → v ≠ p → σ.kheap v = some ko := by
    intro v ko h hv; simpa [updHeap, Function.update_of_ne hv] using h
  -- a heap object that is neither a TCB, a notification nor an endpoint is unchanged
  have other : ∀ v ko, (updHeap σ p new).kheap v = some ko → (∀ t, ko ≠ .tcb t) → (∀ n, ko ≠ .notification n) →
      (∀ e, ko ≠ .endpoint e) → (∀ vc, ko ≠ .archObj (.vcpu vc)) → σ.kheap v = some ko := by
    intro v ko h h1 h2 h3 h4
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      exfalso
      cases new with
      | tcb t => exact h1 _ rfl
      | notification n => exact h2 _ rfl
      | endpoint e => exact h3 _ rfl
      | archObj a =>
        cases a with
        | vcpu vc => exact h4 _ rfl
        | _ =>
          cases old with
          | archObj b => cases b <;> simp only [ObjGrow] at hs
          | _ => simp only [ObjGrow] at hs
      | _ =>
        cases old with
        | archObj b => cases b <;> simp only [ObjGrow] at hs
        | _ => simp only [ObjGrow] at hs
    · exact same v ko h hv
  have tc : ∀ q t', tcbOf (updHeap σ p new) q = some t' → ∃ t, tcbOf σ q = some t ∧
      (t'.tcbBoundNotification = t.tcbBoundNotification ∨ t'.tcbBoundNotification = none) ∧
      LinkOk aag q t.tcbArch.tcbVcpu t'.tcbArch.tcbVcpu ∧ LinkOk aag q t.tcbExt.tcbRunVcpu t'.tcbExt.tcbRunVcpu ∧
      t'.tcbSchedContext = t.tcbSchedContext ∧ t'.tcbDomain = t.tcbDomain ∧
      (∀ x ∈ tcbStToAuth t'.tcbState, x ∈ tcbStToAuth t.tcbState) := by
    intro q t' h
    by_cases hq : q = p
    · subst hq
      simp only [tcbOf, updHeap, Function.update_self] at h
      cases new <;> simp at h
      subst h
      cases old <;> simp only [ObjGrow] at hs
      rename_i t
      exact ⟨t, by simp [tcbOf, hold], hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
    · rw [tcbOf_updHeap_ne σ new hq] at h
      exact ⟨t', h, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ hx => hx⟩
  have rcvT : ∀ q t', tcbOf (updHeap σ p new) q = some t' → ∃ t, tcbOf σ q = some t ∧
      ∀ ep r pl, t'.tcbState = .blockedOnReceive ep (some r) pl → t.tcbState = .blockedOnReceive ep (some r) pl := by
    intro q t' h
    by_cases hq : q = p
    · subst hq
      simp only [tcbOf, updHeap, Function.update_self] at h
      cases new <;> simp at h
      subst h
      cases old <;> simp only [ObjGrow] at hs
      rename_i t
      exact ⟨t, by simp [tcbOf, hold], hs.2.2.2.2.2.2.2⟩
    · rw [tcbOf_updHeap_ne σ new hq] at h
      exact ⟨t', h, fun _ _ _ h => h⟩
  have ntf : ∀ v x', (updHeap σ p new).kheap v = some (.notification x') →
      ∃ x, σ.kheap v = some (.notification x) ∧ x'.ntfnSc = x.ntfnSc := by
    intro v x' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old <;> simp only [ObjGrow] at hs
    · exact ⟨x', same v _ h hv, rfl⟩
  have vcp : ∀ v vc', (updHeap σ p new).kheap v = some (.archObj (.vcpu vc')) →
      ∃ vc, σ.kheap v = some (.archObj (.vcpu vc)) ∧ LinkOk aag v vc.vcpuTcb vc'.vcpuTcb ∧
        LinkOk aag v vc.vcpuExt.runCaller vc'.vcpuExt.runCaller := by
    intro v vc' h
    by_cases hv : v = p
    · subst hv
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      cases old with
      | archObj b =>
        cases b with
        | vcpu vc => exact ⟨vc, hold, hs⟩
        | _ => simp only [ObjGrow] at hs
      | _ => simp only [ObjGrow] at hs
    · exact ⟨vc', same v _ h hv, Or.inl rfl, Or.inl rfl⟩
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
      rcases e with e | e | ⟨w, e, hw⟩
      · exact hp.objs _ _ _ (.hrefTcb x y ⟨t, ht, e ▸ hv⟩)
      · rw [e] at hv; cases hv
      · rw [e] at hv; cases hv; exact hw
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      obtain ⟨vc0, h0, e, -⟩ := vcp x vc hv
      rcases e with e | e | ⟨w, e, hw⟩
      · exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
      · rw [e] at ht; cases ht; exact hw
    | runTcb _ _ h1 =>
      obtain ⟨t', ht', hv⟩ := h1
      obtain ⟨t, ht, -, -, e, -⟩ := tc x t' ht'
      rcases e with e | e | ⟨w, e, hw⟩
      · exact hp.objs _ _ _ (.runTcb x y ⟨t, ht, e ▸ hv⟩)
      · rw [e] at hv; cases hv
      · rw [e] at hv; cases hv; exact hw
    | runVcpu _ _ h1 =>
      obtain ⟨vc, hv, ht⟩ := h1
      obtain ⟨vc0, h0, -, e⟩ := vcp x vc hv
      rcases e with e | e | ⟨w, e, hw⟩
      · exact hp.objs _ _ _ (.runVcpu x y ⟨vc0, h0, e ▸ ht⟩)
      · rw [e] at ht; cases ht
      · rw [e] at ht; cases ht; exact hw
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scTcb x y ⟨s0, n, other x _ hv (by simp) (by simp) (by simp) (by simp), ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hv, ht⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x y ⟨s0, n, other x _ hv (by simp) (by simp) (by simp) (by simp), ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨t', ht', hv⟩ := h1
      obtain ⟨t, ht, -, -, -, e, -⟩ := tc y t' ht'
      exact hp.objs _ _ _ (.tcbSc y x ⟨t, ht, e ▸ hv⟩)
    | ntfnSc _ _ h1 =>
      obtain ⟨x', hv, ht⟩ := h1
      obtain ⟨x0, h0, e⟩ := ntf x x' hv
      exact hp.objs _ _ _ (.ntfnSc x y ⟨x0, h0, e ▸ ht⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb x y ⟨rep, other x _ hr (by simp) (by simp) (by simp) (by simp), ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r _ a ⟨r', cs ptr ▸ hc, ha, rep,
        other r _ hr (by simp) (by simp) (by simp) (by simp), ht⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scReply x y ⟨s0, n, other x _ hv (by simp) (by simp) (by simp) (by simp), hr⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hv, hr⟩ := h1
      exact hp.objs _ _ _ (.scYieldFrom x y ⟨s0, n, other x _ hv (by simp) (by simp) (by simp) (by simp), hr⟩)

end

end Fl4ProofsA64.P4
