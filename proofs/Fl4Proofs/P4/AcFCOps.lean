/-
P4 (DESIGN.md §9), S1, AArch64: **`FCOp` combinators and `PasRefined` across a charge frame.** `FCOp m`: every outcome
of `m` is a `FrameC` step. Rules for the monad combinators and the leaves (`gets`, `getsThe`, `modify` of
scheduler fields, `assert`, machine operations that keep the visible state, `updateSchedContext` with a `ChargeEq`
function) let each scheduler function be certified by a structural unfolding. `IV.ofFC` turns an `FCOp` into an
integrity triple that keeps `PasRefined`. No premises beyond `mayEditReadyQueues`.
-/
import Fl4Proofs.P4.AcFC

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-! ### `PasRefined` across a charge frame -/

theorem capsOfState_frameC {σ σ' : State Z} (h : FrameC σ σ') : capsOfState σ' = capsOfState σ := by
  funext ptr
  unfold capsOfState
  rcases hk : σ'.kheap ptr.1 with _ | ko
  · rcases hk0 : σ.kheap ptr.1 with _ | ko0
    · rfl
    · by_cases hs : IsSc ko0
      · obtain ⟨sc, n, rfl⟩ := hs
        obtain ⟨s', e⟩ := h.scFwd hk0
        simp [hk] at e
      · rw [h.fwd hk0 hs] at hk; cases hk
  · by_cases hs : IsSc ko
    · obtain ⟨sc, n, rfl⟩ := hs
      obtain ⟨s0, h0, _⟩ := h.sc hk
      rw [h0]; simp [capOf]
    · rw [h.back hk hs]

theorem tcbOf_frameC {σ σ' : State Z} (h : FrameC σ σ') : tcbOf σ' = tcbOf σ := by
  funext p
  unfold tcbOf
  rcases hk : σ'.kheap p with _ | ko
  · rcases hk0 : σ.kheap p with _ | ko0
    · rfl
    · by_cases hs : IsSc ko0
      · obtain ⟨sc, n, rfl⟩ := hs
        obtain ⟨s', e⟩ := h.scFwd hk0
        simp [hk] at e
      · rw [h.fwd hk0 hs] at hk; cases hk
  · by_cases hs : IsSc ko
    · obtain ⟨sc, n, rfl⟩ := hs
      obtain ⟨s0, h0, _⟩ := h.sc hk
      rw [h0]
    · rw [h.back hk hs]

theorem PasRefined.of_frameC {σ σ' : State Z} (hp : PasRefined aag σ) (h : FrameC σ σ') : PasRefined aag σ' := by
  have cs := capsOfState_frameC h
  have tc := tcbOf_frameC h
  have vc : ∀ v w, vcpuAt σ' v = some w → vcpuAt σ v = some w := fun v w hv => by
    unfold vcpuAt at hv ⊢
    rcases h.kheap v with e | ⟨sc, n, sc', a, b, c⟩
    · rwa [← e]
    · rw [b] at hv; simp at hv
  have ts : tcbStates σ' = tcbStates σ := by funext p; simp [tcbStates, tc]
  have notSc : ∀ {ko : KernelObject}, (∀ sc n, ko ≠ .schedContext sc n) → ¬ IsSc ko :=
    fun hh ⟨a, b, e⟩ => hh a b e
  have hK : VsKeepA σ σ' := VsKeepA.of_diff (fun x => (h.kheap x).imp_right fun ⟨sc, n, sc', a, b, _⟩ =>
    ⟨_, _, a, b, by simp [IsVsObj], by simp [IsVsObj]⟩) (by rw [h.arch])
  refine
  { wf := hp.wf
    replyCapLabel := fun sl r rr hs => hp.replyCapLabel sl r rr (by simpa [cs] using hs)
    replyGrantLabel := fun sl r rr hs hg => hp.replyGrantLabel sl r rr (by simpa [cs] using hs) hg
    recvReplyLabel := fun t x ep r pl hk hst => by
      have h0 : tcbOf σ t = some x := by rw [← tc]; simp [tcbOf, hk]
      exact hp.recvReplyLabel t x ep r pl (kheap_of_tcbOf h0) hst
    irqMap := fun i => by rw [h.irqNode]; exact hp.irqMap i
    domMap := fun p t hk => hp.domMap p t (h.back hk (by rintro ⟨a, b, e⟩; cases e))
    objs := fun x a y hs => hp.objs x a y ?_
    asids := fun l a l' hs => hp.asids l a l' (by
      cases hs with
      | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by simpa [cs] using h1) h2
      | pool asid pp h1 h2 => exact .pool asid pp (by simpa [h.arch] using h1) h2
      | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2)
    irqs := fun l a l' hs => hp.irqs l a l' (by
      cases hs with
      | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by simpa [cs] using h1) h2)
    io := fun l a l' hs => hp.io l a l' (by
      cases hs with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by simpa [cs] using h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by simpa [cs] using h1)) }
  cases hs with
  | caps _ _ _ _ h1 h2 h3 => exact .caps _ _ _ _ (cs ▸ h1) h2 h3
  | untyped _ _ _ h1 h2 => exact .untyped _ _ _ (cs ▸ h1) h2
  | threadSt _ _ _ _ h1 h2 => exact .threadSt _ _ _ _ (ts ▸ h1) h2
  | bound _ _ _ h1 h2 => exact .bound _ _ _ (tc ▸ h1) h2
  | cdt _ _ h1 => exact .cdt _ _ (h.cdt ▸ h1)
  | cdtDel _ _ h1 => exact .cdtDel _ _ (h.cdt ▸ h1)
  | hrefTcb _ _ h1 =>
    obtain ⟨w, hv, ht⟩ := h1
    exact .hrefTcb _ _ ⟨w, vc _ _ hv, ht⟩
  | hrefVcpu _ _ h1 =>
    obtain ⟨w, hv, ht⟩ := h1
    exact .hrefVcpu _ _ ⟨w, vc _ _ hv, ht⟩
  | scTcb _ _ h1 =>
    obtain ⟨s, n, hv, ht⟩ := h1
    obtain ⟨s0, h0, hc⟩ := h.sc hv
    exact .scTcb _ _ ⟨s0, n, h0, hc.2.2.1.symm ▸ ht⟩
  | scYieldFrom _ _ h1 =>
    obtain ⟨s, n, hv, ht⟩ := h1
    obtain ⟨s0, h0, hc⟩ := h.sc hv
    exact .scYieldFrom _ _ ⟨s0, n, h0, hc.2.2.2.2.2.1.symm ▸ ht⟩
  | tcbSc _ _ h1 => exact .tcbSc _ _ (tc ▸ h1)
  | ntfnSc _ _ h1 =>
    obtain ⟨x, hv, ht⟩ := h1
    exact .ntfnSc _ _ ⟨x, h.back hv (by rintro ⟨a, b, e⟩; cases e), ht⟩
  | replyTcb _ _ h1 =>
    obtain ⟨rep, hr, ht⟩ := h1
    exact .replyTcb _ _ ⟨rep, h.back hr (by rintro ⟨a, b, e⟩; cases e), ht⟩
  | replyCapTcb _ _ _ _ h1 =>
    obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
    exact .replyCapTcb _ _ _ _ ⟨r', cs ▸ hc, ha, rep, h.back hr (by rintro ⟨a, b, e⟩; cases e), ht⟩
  | scReply _ _ h1 =>
    obtain ⟨s, n, hv, hr⟩ := h1
    obtain ⟨s0, h0, hc⟩ := h.sc hv
    exact .scReply _ _ ⟨s0, n, h0, by rw [← hc.2.2.2.2.2.2.1]; exact hr⟩
  | vref _ _ _ h1 => exact .vref_of_keep hK h1

/-! ### `FCOp` -/

/-- Every outcome of `m` is a charge frame. -/
def FCOp {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, FrameC σ x.2

variable {α β : Type}

theorem FCOp.pure (a : α) : FCOp (Pure.pure a : SMonad Z α) := by
  intro s x hx
  have : x = (a, s) := hx
  subst this
  exact FrameC.refl _

theorem FCOp.gets (f : State Z → α) : FCOp (NonDet.gets f : SMonad Z α) := by
  intro s x hx
  have : x = (f s, s) := hx
  subst this
  exact FrameC.refl _

theorem FCOp.get : FCOp (NonDet.get : SMonad Z (State Z)) := by
  intro s x hx
  have : x = (s, s) := hx
  subst this
  exact FrameC.refl _

theorem FCOp.fail : FCOp (NonDet.fail : SMonad Z α) := fun _ x hx => absurd hx (by simp [NonDet.fail])

theorem FCOp.getsThe (f : State Z → Option α) : FCOp (NonDet.getsThe f : SMonad Z α) := by
  intro s x hx
  unfold NonDet.getsThe at hx
  cases hf : f s with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
    subst hx
    exact FrameC.refl _

theorem FCOp.assert (P : Prop) : FCOp (NonDet.assert P : SMonad Z Unit) := by
  intro s x hx
  obtain ⟨_, rfl⟩ := hx
  exact FrameC.refl _

theorem FCOp.assertOpt (o : Option α) : FCOp (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => exact FCOp.fail
  | some a => exact FCOp.pure a

theorem FCOp.modify (f : State Z → State Z) (hf : ∀ s, FrameC s (f s)) : FCOp (NonDet.modify f : SMonad Z Unit) := by
  intro s x hx
  have : x = ((), f s) := hx
  subst this
  exact hf s

theorem FCOp.bind {m : SMonad Z α} {f : α → SMonad Z β} (h1 : FCOp m) (h2 : ∀ a, FCOp (f a)) :
    FCOp (m >>= f) := by
  intro s x hx
  obtain ⟨y, hy, hx'⟩ := hx
  exact (h1 s y hy).trans (h2 y.1 y.2 x hx')

theorem FCOp.ite (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : FCOp m1) (h2 : FCOp m2) :
    FCOp (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem FCOp.when (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : FCOp m) : FCOp (NonDet.when c m) := by
  unfold NonDet.when
  exact FCOp.ite c h (FCOp.pure ())

theorem FCOp.unless (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : FCOp m) : FCOp (NonDet.unless c m) := by
  unfold NonDet.unless
  exact FCOp.ite c (FCOp.pure ()) h

theorem FCOp.doMachineOp (mop : NonDet MachineState α) (hk : KeepOp mop) : FCOp (doMachineOp mop : SMonad Z α) := by
  intro s x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (s.machineState, s) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { s with machineState := z.1.2 }) := by
    have : z.2 = s := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
  subst hx3'
  exact ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, hk _ _ _ hz1, rfl⟩

/-- A scheduler-field `modify` (every field `FrameC` does not constrain): the function keeps the heap, CDT, IRQ table,
machine and arch state. -/
theorem FCOp.modifyFields (f : State Z → State Z) (hk : ∀ s, (f s).kheap = s.kheap) (hc : ∀ s, (f s).cdt = s.cdt)
    (ho : ∀ s, (f s).isOriginalCap = s.isOriginalCap) (hn : ∀ s, (f s).interruptIrqNode = s.interruptIrqNode)
    (hs : ∀ s, (f s).interruptStates = s.interruptStates) (hm : ∀ s, MachineKeep s.machineState (f s).machineState)
    (ha : ∀ s, (f s).archState = s.archState) : FCOp (NonDet.modify f : SMonad Z Unit) :=
  FCOp.modify f fun s => ⟨fun x => Or.inl (by rw [hk]), hc s, ho s, hn s, hs s, hm s, ha s⟩

theorem getObject_mem {σ : State Z} {ptr : ObjRef} {y : KernelObject × State Z} (h : y ∈ (getObject ptr σ).1) :
    σ.kheap ptr = some y.1 ∧ y.2 = σ := by
  unfold getObject NonDet.getsThe at h
  cases hr : readObject (Z := Z) ptr σ with
  | none => simp [hr, NonDet.assertOpt, NonDet.fail] at h
  | some ko =>
    simp only [hr, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨hr, rfl⟩

theorem setObject_mem {σ : State Z} {ptr : ObjRef} {obj : KernelObject} {x : Unit × State Z}
    (hx : x ∈ (setObject ptr obj σ).1) :
    (∃ old, σ.kheap ptr = some old) ∧ x = ((), { σ with kheap := Function.update σ.kheap ptr (some obj) }) := by
  unfold setObject at hx
  obtain ⟨⟨ko, s1⟩, hy, hx1⟩ := hx
  obtain ⟨hk, hs1⟩ := getObject_mem hy
  simp only at hk hs1
  subst hs1
  obtain ⟨⟨u, s2⟩, hy2, hx2⟩ := hx1
  obtain ⟨_, e2⟩ := hy2
  have e2' : s2 = s1 := by simpa using (congrArg Prod.snd e2)
  subst e2'
  obtain ⟨⟨s3, s4⟩, hy3, hx3⟩ := hx2
  have e3 : s3 = s2 ∧ s4 = s2 := by
    have := hy3
    simp only [NonDet.get, Set.mem_singleton_iff, Prod.mk.injEq] at this
    exact this
  obtain ⟨e3a, e3b⟩ := e3
  subst e3a e3b
  refine ⟨⟨ko, hk⟩, ?_⟩
  simpa [NonDet.put] using hx3

/-- `updateSchedContext` with a function that only changes refills, consumed time and refill maximum. -/
theorem FCOp.updateSchedContext (ptr : ObjRef) (f : SchedContext → SchedContext) (hf : ∀ sc, ChargeEq sc (f sc)) :
    FCOp (Fl4Spec.updateSchedContext ptr f : SMonad Z Unit) := by
  intro s x hx
  unfold Fl4Spec.updateSchedContext at hx
  obtain ⟨⟨ko, s1⟩, hy, hx1⟩ := hx
  obtain ⟨hk, hs1⟩ := getObject_mem hy
  simp only at hk hs1
  subst hs1
  cases ko with
  | schedContext sc n =>
    obtain ⟨_, e⟩ := setObject_mem hx1
    subst e
    refine ⟨fun y => ?_, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
    by_cases hy : y = ptr
    · subst hy
      exact Or.inr ⟨sc, n, f sc, hk, by simp, hf sc⟩
    · exact Or.inl (by simp [Function.update_of_ne hy])
  | _ => simp [NonDet.fail] at hx1

end

end Fl4Proofs.P4
