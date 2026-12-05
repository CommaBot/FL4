/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecPA` for the simple caps of the Rest group**.

* `SimpleCapA`: Null, Zombie, Endpoint, Notification, Reply and the x86-only caps. A decode `Err` is FL4's
  `InvalidCapability 0` (Null, Zombie, Endpoint / Notification without send), the spec's `invalid_capability 0`; the
  other arms return `Ok`, and `CapWfA` excludes the x86-only caps (**`DecErrSpecPA.simple`**).
* `IrqHandlerCapA`: `decode_irq_handler` errs only on `IRQSetIRQHandler` (no extra cap, or not a Notification with
  send) and on a foreign label; the spec's `decodeIrqHandlerInvocation` returns the same error
  (**`DecErrSpecPA.irqHandler`**). No deletion premise: the arms that delete return `Ok`.

* **`DecErrSpecPA.rest_of`**: the Rest group from the caps still open.

No named premise (the record's `PlaceA` only, `irqHandler` / `rest_of`). New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- Null, Zombie, Endpoint, Notification, Reply and the x86-only caps. -/
def SimpleCapA : capability.Cap → Prop
  | .Null | .Zombie .. | .Endpoint .. | .Notification .. | .Reply .. | .PageDirectory .. | .Pdpt .. | .IoPortControl
  | .IoPort .. | .TdxControl => True
  | _ => False

/-- The IRQ handler caps. -/
def IrqHandlerCapA : capability.Cap → Prop
  | .IrqHandler _ => True
  | _ => False

set_option maxRecDepth 8000 in
theorem labNA_irqA :
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .irqAckIRQ) → n = 30)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .irqSetIRQHandler) → n = 31)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .irqClearIRQHandler) → n = 32)) := by
  decide

theorem labNA_irqAtA :
    labNA 30 = .spec (.genInvocationLabel .irqAckIRQ) ∧
    labNA 31 = .spec (.genInvocationLabel .irqSetIRQHandler) ∧
    labNA 32 = .spec (.genInvocationLabel .irqClearIRQHandler) := by
  decide

/-- An error related by `VsErrRelA`, as the conclusion of `DecErrSpecPA`. -/
theorem decErr_ofA {x : error.Exc} {e' : Fl4SpecA64.SyscallError} (h : VsErrRelA x e') {α : Type}
    {msp : Fl4SpecA64.SEMonad Unit α} {σ : Fl4SpecA64.State Unit} (hr : msp.run σ = ({(.error e', σ)}, False)) :
    ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧ (.error e'', σ) ∈ (msp.run σ).1 := by
  obtain ⟨e2, hx⟩ := sys_of_vsErrRelA h
  exact ⟨e2, e', hx, h, by rw [hr]; exact Set.mem_singleton _⟩

/-- FL4's `InvalidCapability 0` against the spec's. -/
theorem invCap0_relA {x : error.Exc} (h : x = .Sys (.InvalidCapability 0#u64)) : VsErrRelA x (.invalidCapability 0) :=
  Or.inr ⟨0#u64, h, by simp⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {th : TypedHeapA}
  {calling blocking donate : Bool} {cptr : U64}

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for the simple caps** (module docstring). -/
theorem DecErrSpecPA.simple : DecErrSpecPA st ar th s a σ calling blocking donate cptr SimpleCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args _ _ _ _ hd _ hP _ _ hcr _ _ _ _ _ _ _ _
  have inv0 : x = .Sys (.InvalidCapability 0#u64) → fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
        (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer = Fl4Spec.NonDetE.throwError (.invalidCapability 0) →
      ∃ (e2 : error.SysError) (e' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e' ∧
        (.error e', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro hx hs
    exact decErr_ofA (invCap0_relA hx) (by rw [hs]; rfl)
  have errOf : ∀ {y : error.Exc} {s1 : S} {a1 : A},
      (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y s1 a1 h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  have noOk : ∀ {s1 : S} {a1 : A},
      (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) ≠
        ok (.Err x, s', a') := by
    intro s1 a1 h
    cases (Prod.mk.inj (okinj h)).1
  generalize capA st s r1.slot = cp at hd hP hcr
  obtain ⟨wf, hc⟩ := hcr
  cases cp <;> try exact hP.elim
  case Null =>
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok] at hd
    have hc2 : c = .nullCap := hc.symm
    exact inv0 (errOf hd) (by rw [hc2]; rfl)
  case Zombie z zt n =>
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok] at hd
    have hc2 : c = absCapA (.Zombie z zt n) := hc.symm
    exact inv0 (errOf hd) (by rw [hc2]; rfl)
  case Endpoint p badge send recv grant gr =>
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok] at hd
    have hc2 : c = absCapA (.Endpoint p badge send recv grant gr) := hc.symm
    cases send
    · rw [if_neg Bool.false_ne_true] at hd
      refine inv0 (errOf hd) ?_
      rw [hc2]
      show (if AllowSend ∈ rightsOfA false recv grant gr then _ else _) = _
      rw [if_neg (by cases recv <;> cases grant <;> cases gr <;> simp [rightsOfA, AllowSend])]
    · rw [if_pos rfl] at hd
      obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
      obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
  case Notification p badge send recv =>
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok] at hd
    have hc2 : c = absCapA (.Notification p badge send recv) := hc.symm
    cases send
    · rw [if_neg Bool.false_ne_true] at hd
      refine inv0 (errOf hd) ?_
      rw [hc2]
      show (if AllowSend ∈ rightsOfA false recv false false then _ else _) = _
      rw [if_neg (by cases recv <;> simp [rightsOfA, AllowSend])]
    · rw [if_pos rfl] at hd
      obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
      obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
  case Reply p grant =>
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok] at hd
    obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
    exact absurd hd noOk
  all_goals exact wf.elim

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for IRQ handler caps** (module docstring). -/
theorem DecErrSpecPA.irqHandler {kb : U64} (hPl : PlaceA th kb) :
    DecErrSpecPA st ar th s a σ calling blocking donate cptr IrqHandlerCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args _ _ _ _ hd _ hP hlab _ hcr hok _ _ _ _ _ _ _
  have errOf : ∀ {y : error.Exc} {s1 : S} {a1 : A},
      (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y s1 a1 h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  have noOk : ∀ {s1 : S} {a1 : A},
      (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) ≠
        ok (.Err x, s', a') := by
    intro s1 a1 h
    cases (Prod.mk.inj (okinj h)).1
  generalize capA st s r1.slot = cp at hd hP hcr
  obtain ⟨irq, rfl⟩ : ∃ irq, cp = .IrqHandler irq := by
    cases cp <;> first | exact ⟨_, rfl⟩ | exact hP.elim
  have hc2 : c = absCapA (.IrqHandler irq) := hcr.2.symm
  have gA : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqAckIRQ ↔
      info.label = fl4_abi.label.IRQAckIRQ := by
    rw [hlab, genIff_labelA _ (by decide) 30 (by decide) labNA_irqAtA.1 labNA_irqA.1, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.IRQAckIRQ.val_eq]
  have gS : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqSetIRQHandler ↔
      info.label = fl4_abi.label.IRQSetIRQHandler := by
    rw [hlab, genIff_labelA _ (by decide) 31 (by decide) labNA_irqAtA.2.1 labNA_irqA.2.1, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.IRQSetIRQHandler.val_eq]
  have gC : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .irqClearIRQHandler ↔
      info.label = fl4_abi.label.IRQClearIRQHandler := by
    rw [hlab, genIff_labelA _ (by decide) 32 (by decide) labNA_irqAtA.2.2 labNA_irqA.2.2, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.IRQClearIRQHandler.val_eq]
  obtain ⟨iq, hiq⟩ : ∃ iq, absCapA (.IrqHandler irq) = .irqHandlerCap iq := ⟨_, rfl⟩
  have wrap : ∀ (e' : SyscallError), VsErrRelA x e' →
      (decodeIrqHandlerInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) iq excaps).run σ =
        ({(.error e', σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro e' hrel hm
    have hd' : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args (Fl4SpecA64.toBl cptr.bv) sl
        (.irqHandlerCap iq) excaps buffer =
        Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQHandler
          (decodeIrqHandlerInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) iq excaps) := rfl
    rw [hc2, hiq, hd']
    exact decErr_ofA hrel (run_liftME_errA hm)
  unfold syscall.decode_invocation interrupt.decode_irq_handler at hd
  simp only [cur_thread_ok, bind_ok] at hd
  by_cases hA : info.label = fl4_abi.label.IRQAckIRQ
  · rw [if_pos hA] at hd
    obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨a1, -, hd⟩ := bind_eq_ok hd
    exact absurd hd noOk
  rw [if_neg hA] at hd
  by_cases hS : info.label = fl4_abi.label.IRQSetIRQHandler
  · rw [if_pos hS, exAtA_idx0, bind_ok] at hd
    have hg := gS.2 hS
    obtain ⟨-, hs, hz⟩ := hok
    cases excaps with
    | nil =>
      rw [hz 0 (by simp) (by omega)] at hd
      simp only [obj.Slot.is_null, decide_true, ↓reduceIte, bind_ok, error.truncated] at hd
      refine wrap .truncatedMessage (Or.inl ?_) (by rw [irqHandler_specA, hg])
      rw [errOf hd]; trivial
    | cons y rest =>
      obtain ⟨hne, -, -, hcy, -⟩ := srcOK_factsA hPl (hs 0 (by simp))
      simp only [List.getElem_cons_zero] at hcy
      simp only [obj.Slot.is_null, hne, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, capA_eq] at hd
      rw [capAtA_eq (st := st)] at hcy
      obtain ⟨cap, slot⟩ := y
      replace hcy : CapRelA (capA st s (exAtA e 0)) cap := hcy
      have bad : x = .Sys (.InvalidCapability 0#u64) → ¬ (isNtfnCap cap = true ∧ AllowSend ∈ capRights cap) →
          ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
            (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
              (Fl4SpecA64.toBl cptr.bv) sl c ((cap, slot) :: rest) buffer).run σ).1 := by
        intro hx hn
        refine wrap (.invalidCapability 0) (invCap0_relA hx) ?_
        rw [irqHandler_specA, hg]; simp only [hn, ↓reduceIte]
      generalize capA st s (exAtA e 0) = k at hd hcy
      have other : (∀ p b snd rcv, k ≠ .Notification p b snd rcv) →
          ¬ (isNtfnCap cap = true ∧ AllowSend ∈ capRights cap) := by
        intro hk hc'
        rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
        · rw [h] at hc'
          cases k <;> first | exact hk _ _ _ _ rfl | simp [absCapA, isNtfnCap] at hc'
        · rw [h] at hc'; simp [isNtfnCap] at hc'
      cases k
      case Notification p badge snd rcv =>
        cases snd
        · simp only [Bool.false_eq_true, ↓reduceIte, error.invalid_cap, bind_ok] at hd
          refine bad (errOf hd) ?_
          rcases hcy.2.eq_or_pt with h | ⟨_, _, _, h⟩
          · rw [h]; cases rcv <;> simp [absCapA, capRights, rightsOfA, AllowSend]
          · rw [h]; simp [isNtfnCap]
        · simp only [↓reduceIte] at hd
          obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
          obtain ⟨isl, -, hd⟩ := bind_eq_ok hd
          obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
          obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
          exact absurd hd noOk
      all_goals
        simp only [error.invalid_cap, bind_ok] at hd
        exact bad (errOf hd) (other (fun _ _ _ _ h => by cases h))
  rw [if_neg hS] at hd
  by_cases hC : info.label = fl4_abi.label.IRQClearIRQHandler
  · rw [if_pos hC] at hd
    obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨isl, -, hd⟩ := bind_eq_ok hd
    obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
    exact absurd hd noOk
  rw [if_neg hC] at hd
  simp only [error.illegal, bind_ok] at hd
  refine wrap .illegalOperation (Or.inl (by rw [errOf hd]; trivial)) ?_
  rw [irqHandler_specA]
  have n1 := mt gA.1 hA
  have n2 := mt gS.1 hS
  have n3 := mt gC.1 hC
  revert n1 n2 n3
  cases genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) <;> simp

/-- **The Rest group from its open part**: the simple caps and the IRQ handler caps are discharged here. -/
theorem DecErrSpecPA.rest_of {kb : U64} (hPl : PlaceA th kb)
    (hO : DecErrSpecPA st ar th s a σ calling blocking donate cptr
      (fun c => RestCapA c ∧ ¬ SimpleCapA c ∧ ¬ IrqHandlerCapA c)) :
    DecErrSpecPA st ar th s a σ calling blocking donate cptr RestCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hP
  by_cases hs : SimpleCapA (capA st s r1.slot)
  · exact DecErrSpecPA.simple info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hs
  by_cases hi : IrqHandlerCapA (capA st s r1.slot)
  · exact DecErrSpecPA.irqHandler hPl info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hi
  exact hO info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne ⟨hP, hs, hi⟩

end

end

end Fl4ProofsA64.P3.ReplyErr
