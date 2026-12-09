/-
P4 (DESIGN.md §9), confidentiality **C7 follow-up, `ConfWitRefill2`**: what `ConfWitRefill.refill_scAndTimer_witness` did not state, on the same pair `σW true` / `σW false`.

`PolicyWfNI`, `PasRefined` of both states, the two states differ (the hidden context `8`), both runs of `scAndTimer` have outcomes that are `SchedEq` / `AffectsEquiv` **and differ**: the outcomes
keep the context `8` (`switchSchedContext`'s outcome writes `7` only, `setNextInterrupt` is `MR`). No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitRefill
import Fl4ProofsA64.P4.ConfWitTopCall

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The heap of `σW b`. -/
def hW (b : Bool) : State DetExt := updK (updK (sS b) 7 (.schedContext scT 0)) 9 (.schedContext sc9 0)

theorem hW_obj {b : Bool} {p : ObjRef} {ko : KernelObject} (h : (hW b).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb tLo) ∨ (p = 3 ∧ ko = .tcb tHi) ∨ (p = 7 ∧ ko = .schedContext scT 0) ∨ (p = 8 ∧ ko = .schedContext (scH b) 0) ∨
      (p = 9 ∧ ko = .schedContext sc9 0) := by
  by_cases h9 : p = 9
  · subst h9; simp [hW, updK_kheap] at h; simp [h.symm]
  by_cases h7 : p = 7
  · subst h7; simp [hW, updK_kheap, Function.update_apply] at h; simp [h.symm]
  rw [hW, updK_kheap, Function.update_of_ne h9, updK_kheap, Function.update_of_ne h7] at h
  rcases sS_obj h with h1 | h1 | ⟨e, -⟩ | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact absurd e h7
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

theorem hW_tcb {b : Bool} {p : ObjRef} {x : Tcb} (h : (hW b).kheap p = some (.tcb x)) : (sS b).kheap p = some (.tcb x) := by
  rcases hW_obj h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  exacts [sS_k1 b, sS_k3 b]

theorem hW_caps {b : Bool} {ptr : CslotPtr} {cap : Cap} (h : capsOfState (hW b) ptr = some cap) : cap = .nullCap := by
  unfold capsOfState at h
  rcases hk : (hW b).kheap ptr.1 with _ | ko
  · simp [hk] at h
  · rw [hk] at h
    rcases hW_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [capOf, tcbCnodeMap, tLo, tHi, tcbF, defaultTcb, defaultTcb.eq_1] at h <;>
      first | exact (Option.some.inj h).symm | (simp only [Function.update_apply] at h; split_ifs at h <;> first | exact (Option.some.inj h).symm | cases h)

theorem hW_label {b : Bool} {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (hW b) x a y) : wAagS.objAbs x = wAagS.objAbs y := by
  have tc : ∀ {p : ObjRef} {x : Tcb}, tcbOf (hW b) p = some x → (p = 1 ∧ x = tLo) ∨ (p = 3 ∧ x = tHi) := fun h => sS_tcb (hW_tcb (kheap_of_tcbOf h))
  have hr : ∀ {p : ObjRef} {ko : KernelObject}, (hW b).kheap p = some ko → ∀ {Q : Prop}, (∀ x, ko = .tcb x → Q) → (∀ s n, ko = .schedContext s n → Q) → Q := fun hk _ f g => by
    rcases hW_obj hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [f _ h, f _ h, g _ _ h, g _ _ h, g _ _ h]
  have scs : ∀ {p : ObjRef} {s : SchedContext} {n : Nat}, (hW b).kheap p = some (.schedContext s n) →
      s.scReplies = [] ∧ s.scYieldFrom = none ∧ ∀ q, s.scTcb = some q → wAagS.objAbs p = wAagS.objAbs q := fun hs => by
    rcases hW_obj hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
    · cases h
    · obtain rfl := (KernelObject.schedContext.inj h).1
      exact ⟨rfl, rfl, fun q hq => by simp [scT] at hq; rw [← hq]; decide⟩
    · obtain rfl := (KernelObject.schedContext.inj h).1
      exact ⟨rfl, rfl, fun q hq => by simp [scH, scT] at hq; rw [← hq]; simp [wAagS]⟩
    · obtain rfl := (KernelObject.schedContext.inj h).1
      exact ⟨rfl, rfl, fun q hq => by simp [sc9] at hq⟩
  cases h with
  | caps ptr cap oref a h1 h2 h3 => rw [hW_caps h1] at h2; simp [objRefsAc, objRefs] at h2
  | untyped ptr cap oref h1 h2 => rw [hW_caps h1] at h2; simp [untypedRange] at h2
  | threadSt o o' st a h1 h2 =>
    simp only [tcbStates, Option.map_eq_some_iff] at h1
    obtain ⟨t, ht, rfl⟩ := h1
    rcases tc ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF, tcbStToAuth] at h2
  | bound o o' a h1 h2 =>
    obtain ⟨t, ht, hb⟩ := h1
    rcases tc ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF] at hb
  | cdt slot slot' h1 => have e : (hW b).cdt slot' = none := rfl
                         rw [e] at h1; cases h1
  | cdtDel slot slot' h1 => have e : (hW b).cdt slot' = none := rfl
                            rw [e] at h1; cases h1
  | hrefTcb t v h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (change none = some _ at hv; cases hv)
  | hrefVcpu v t h1 => obtain ⟨vc, hv, -⟩ := h1; exact hr hv (fun _ h => by cases h) (fun _ _ h => by cases h)
  | runTcb t v h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (change none = some _ at hv; cases hv)
  | runVcpu v t h1 => obtain ⟨vc, hv, -⟩ := h1; exact hr hv (fun _ h => by cases h) (fun _ _ h => by cases h)
  | scTcb sc t h1 => obtain ⟨s, n, hs, hst⟩ := h1; exact (scs hs).2.2 _ hst
  | tcbSc t sc h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [tLo, tcbF, defaultTcb] at hv
      rw [← hv]; decide
    · simp [tHi, tcbF, defaultTcb] at hv
      rw [← hv]; simp [wAagS]
  | ntfnSc n sc h1 => obtain ⟨x, hx, -⟩ := h1; exact hr hx (fun _ h => by cases h) (fun _ _ h => by cases h)
  | replyCapTcb ptr r t a h1 => obtain ⟨r', hc, -⟩ := h1; cases hW_caps hc
  | scReply sc r h1 => obtain ⟨s, n, hs, hr'⟩ := h1; rw [(scs hs).1] at hr'; simp at hr'
  | replyTcb r t h1 => obtain ⟨x, hx, -⟩ := h1; exact hr hx (fun _ h => by cases h) (fun _ _ h => by cases h)
  | vref p p' a h1 =>
    obtain ⟨sh, ko, -, hk, he⟩ := h1
    exact hr hk (fun _ h => by subst h; simp [VsEdge, PoolEnt, PteIn] at he) (fun _ _ h => by subst h; simp [VsEdge, PoolEnt, PteIn] at he)
  | scYieldFrom sc t h1 => obtain ⟨s, n, hs, hy⟩ := h1; rw [(scs hs).2.1] at hy; simp at hy

theorem σW_pas (b : Bool) : PasRefined wAagS (σW b) := by
  have h : PasRefined wAagS (hW b) :=
    { wf := (sS_pasRefined b).wf
      irqMap := (sS_pasRefined b).irqMap
      domMap := fun p t hk => (sS_pasRefined b).domMap p t (hW_tcb hk)
      objs := fun x a y h => by
        rw [hW_label h]
        exact (wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩) |> fun _ => by
          show (wAagS.objAbs y, a, wAagS.objAbs y) ∈ gD
          rfl)
      asids := fun _ _ _ h => by
        cases h with
        | asid ptr a' asid h1 _ => cases hW_caps h1
        | pool asid pp h1 _ => cases h1
        | lookup asid pp root h1 _ => cases h1
      irqs := fun _ _ _ h => by
        cases h with
        | controlled ptr cap irq h1 h2 => rw [hW_caps h1] at h2; simp [capIrqsControlled] at h2
      replyCapLabel := fun sl r rr h => by cases hW_caps h
      recvReplyLabel := fun t x ep r pl hk hs => by rcases sS_tcb (hW_tcb hk) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF, defaultTcb] at hs
      replyGrantLabel := fun sl r rr h _ => by cases hW_caps h }
  exact h.of_frame rfl rfl rfl rfl

/-- An outcome of `scAndTimer` on `σW b` that keeps the hidden context `8`. -/
theorem σW_run (b : Bool) : ∃ z : Unit × State DetExt, z ∈ ((scAndTimer : SMonad DetExt Unit) (σW b)).1 ∧ z.2.kheap 8 = some (.schedContext (scH b) 0) := by
  have k1 : (σW b).kheap 1 = some (.tcb tLo) := (σW_k b (by decide) (by decide)).trans (sS_k1 b)
  have k7 : (σW b).kheap 7 = some (.schedContext scT 0) := by simp [σW, updK_kheap]
  have k9 : (σW b).kheap 9 = some (.schedContext sc9 0) := by simp [σW, updK_kheap]
  have hP : ∀ p, p ≠ 7 → ({ { { updK (σW b) 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 } with curSc := 7 } : State DetExt).kheap p = (σW b).kheap p :=
    fun p hp => Function.update_of_ne hp _ _
  have k8 : (σW b).kheap 8 = some (.schedContext (scH b) 0) := (σW_k b (by decide) (by decide)).trans (sS_k8 b)
  obtain ⟨y, hy⟩ := sni_ex (σ := { { { updK (σW b) 7 (.schedContext scT' 0) with reprogramTimer := true } with consumedTime := 0 } with curSc := 7 }) (sc := scT') (n := 0)
    ((hP 1 (by decide)).trans k1) rfl (by simp) (by simp [scT', scT])
    (Or.inr ⟨sS_rq b, tHi, scH b, 0, (hP 3 (by decide)).trans ((σW_k b (by decide) (by decide)).trans (sS_k3 b)), rfl,
      (hP 8 (by decide)).trans k8, by simp [scH, scT]⟩)
  refine ⟨((), { y.2 with reprogramTimer := false }), ?_, ?_⟩
  · unfold scAndTimer
    refine bind_mem' ⟨_, sw_mem3 k1 k7 k9 rfl rfl rfl, ?_⟩
    dsimp only
    refine bind_mem' ⟨(true, _), Set.mem_singleton _, ?_⟩
    dsimp only
    unfold NonDet.when
    rw [if_pos rfl]
    exact bind_mem' ⟨y, hy, Set.mem_singleton _⟩
  · obtain ⟨r, e⟩ := setNextInterrupt_mr _ y hy
    show y.2.kheap 8 = _
    rw [e]
    exact (hP 8 (by decide)).trans k8

/-- **The retired sporadic premise, witnessed in full**: both runs have outcomes, related and different. -/
theorem refill_scAndTimer_witness2 : PolicyWfNI wAagS ∧ PasRefined wAagS (σW true) ∧ PasRefined wAagS (σW false) ∧ σW true ≠ σW false ∧
    ∃ x y : Unit × State DetExt, x ∈ ((scAndTimer : SMonad DetExt Unit) (σW true)).1 ∧ y ∈ ((scAndTimer : SMonad DetExt Unit) (σW false)).1 ∧
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have ne : (some (.schedContext (scH true) 0) : Option KernelObject) ≠ some (.schedContext (scH false) 0) := fun h => by
    have e := congrArg SchedContext.scRefills (KernelObject.schedContext.inj (Option.some.inj h)).1
    simp [scH] at e
  have k8 : ∀ b, (σW b).kheap 8 = some (.schedContext (scH b) 0) := fun b => (σW_k b (by decide) (by decide)).trans (sS_k8 b)
  have k1 : ∀ b, (σW b).kheap 1 = some (.tcb tLo) := fun b => (σW_k b (by decide) (by decide)).trans (sS_k1 b)
  obtain ⟨x, hx, ex⟩ := σW_run true
  obtain ⟨y, hy, ey⟩ := σW_run false
  have hr : ReadsEquiv wAagS (hW true) (hW false) :=
    (sS_equiv.1.write_same 7 (fun _ h => KernelObject.noConfusion h)).write_same 9 (fun _ h => KernelObject.noConfusion h)
  have ha : AffectsEquiv wAagS ExL.lo (hW true) (hW false) :=
    (sS_equiv.2.write_same 7 (fun _ h => KernelObject.noConfusion h)).write_same 9 (fun _ h => KernelObject.noConfusion h)
  have hS : SchedEq wAagS (σW true) (σW false) := hr.sched.updF true true rfl (fun _ => rfl) _ _
  have hA : AffectsEquiv wAagS ExL.lo (σW true) (σW false) := ha.updF true true 0 0 9 9 _ _
  have r := scAndTimer_rr wAagS ExL.lo hS hA (k1 true) (k1 false) rfl rfl (Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩)
    (Or.inl ⟨lo9, rfl⟩) ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩ hx hy
  exact ⟨wAagS_wfNI, σW_pas true, σW_pas false, fun h => ne (by rw [← k8 true, ← k8 false, h]), x, y, hx, hy, r.1, r.2.1,
    fun h => ne (by rw [← ex, ← ey, h])⟩

end
end Fl4ProofsA64.P4
