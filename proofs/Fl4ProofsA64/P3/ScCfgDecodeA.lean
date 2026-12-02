import Fl4ProofsA64.P3.ScCfgPlatA
import Fl4ProofsA64.P1.QueueSchedCtl
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.ScRingA

/-! The AArch64 ConfigureFlags argument decoder, factored before Restart.
[P] `ScCfgTimeAgreeA` supplies the timer and error-payload agreements.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- FL4's errors and the spec's, with `invalid_capability`. -/
def ScCfgErrA (e : error.Exc) (e' : Fl4SpecA64.SyscallError) : Prop :=
  SysErrRelA e e' ∨ ∃ n : U64, e = .Sys (.InvalidCapability n) ∧ e' = .invalidCapability n.val

/-- After a decode, either FL4 returned the spec's error with nothing
changed, or the spec decodes an invocation and `Q` relates it to FL4's
result. -/
def ScCfgPostA {α : Type} (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.SEMonad Unit α) (s : S) (a : A)
    (Q : α → core.result.Result Unit error.Exc × S × A → Prop)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e e', res = (.Err e, s, a) ∧ m.run σ = ({(.error e', σ)}, False) ∧ ScCfgErrA e e') ∨
  (∃ inv, m.run σ = ({(.ok inv, σ)}, False) ∧ Q inv res)

theorem ScCfgPostA.err {α : Type} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.SEMonad Unit α} {s : S} {a : A} {Q}
    {e : error.Exc} {e' : Fl4SpecA64.SyscallError}
    (h : m.run σ = ({(.error e', σ)}, False)) (he : ScCfgErrA e e') :
    (ok ((.Err e, s, a) : core.result.Result Unit error.Exc × S × A)) ⦃ res => ScCfgPostA σ m s a Q res ⦄ := by
  rw [WP.spec_ok]; exact Or.inl ⟨e, e', rfl, h, he⟩

theorem cfg_ucast_idA (x : BitVec 64) : Fl4SpecA64.ucast 64 x = x := by simp [Fl4SpecA64.ucast]

theorem cfg_minUs_eqA {a : A} (hT : ScCfgTimeAgreeA ar a) : Fl4SpecA64.MIN_BUDGET_US = (20#u64 : U64).bv := by
  unfold Fl4SpecA64.MIN_BUDGET_US; rw [hT.wcetUs]; rfl

theorem cfg_isSc_absCapA (c : capability.Cap) :
    Fl4SpecA64.isSchedContextCap (absCapA c) = (match c with | .SchedContext .. => true | _ => false) := by
  cases c <;> rfl

/-- The cap's valid size bounds in the abstract and concrete layout. -/
theorem cfg_refill_maxA (sb : U64) (h64 : sb.val < 64) :
    sporadic.refill_absolute_max sb ⦃ m => m.val = Fl4SpecA64.maxNumRefills sb.val ⦄ := by
  refine WP.spec_mono (sporadic.refill_absolute_max.val sb) ?_
  intro m hm
  rw [hm]
  unfold absMax Fl4SpecA64.maxNumRefills Fl4SpecA64.sizeofSchedContextT Fl4SpecA64.wordSize Fl4SpecA64.refillSizeBytes
  rw [if_neg (by omega)]

/-- **`decode_sched_control` refines `decode_sched_control_invocation_flags`**:
FL4's errors are the spec's, and on success the spec's invocation is the one
`configure_flags` gets (`Q`), with the decoder's facts. -/
theorem cfg_decode_sched_controlA (th : TypedHeapA) (s : S) (a : A) (hT : ScCfgTimeAgreeA ar a)
    (σ : Fl4SpecA64.State Unit) (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .schedControlConfigureFlags ↔
      lbl = fl4_abi.label.SchedControlConfigureFlags)
    (cpu length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRelA th (L.mem s) x0 excaps)
    (hsb : x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb → sb.val < 64)
    (Q : Fl4SpecA64.SchedControlInvocation → core.result.Result Unit error.Exc × S × A → Prop)
    (hQ : ∀ (p sb bu pu er bd fl budget period : U64), x0 ≠ 0#u64 → capAtA (L.mem s) x0 = .SchedContext p sb →
      args[0]? = some bu → args[1]? = some pu → args[2]? = some er → args[3]? = some bd → args[4]? = some fl →
      budget.bv = Fl4SpecA64.fl4UsToTicks bu.bv → period.bv = Fl4SpecA64.fl4UsToTicks pu.bv →
      Fl4SpecA64.fl4MinBudget ≤ budget.bv → budget.val ≤ period.val → er.val + 2 ≤ Fl4SpecA64.maxNumRefills sb.val →
      (do
        let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
        let (s2, a1) ← schedcontext.configure_flags st ar s1 a p cpu budget period
          (core.num.U64.wrapping_add er sporadic.MIN_REFILLS) bd fl
        ok (core.result.Result.Ok (), s2, a1)) ⦃ res =>
        Q (.invokeSchedControlConfigureFlags (specPtr p) (Fl4SpecA64.fl4UsToTicks bu.bv) (Fl4SpecA64.fl4UsToTicks pu.bv)
          (er.val + 2) bd.bv fl.bv) res ⦄) :
    schedcontext.decode_sched_control st ar s a lbl cpu length buf extra ⦃ res =>
      ScCfgPostA σ (Fl4SpecA64.decodeFl4SchedControlInvocation (Z := Unit) slbl (args.map UScalar.bv) excaps)
        s a Q res ⦄ := by
  unfold schedcontext.decode_sched_control Fl4SpecA64.decodeFl4SchedControlInvocation
  by_cases hl : lbl = fl4_abi.label.SchedControlConfigureFlags
  swap
  · have : (lbl != fl4_abi.label.SchedControlConfigureFlags) = true := by simpa using hl
    simp only [this, ↓reduceIte, error.illegal, bind_ok]
    apply ScCfgPostA.err (e := .Sys .IllegalOperation) (e' := .illegalOperation) _ (Or.inl trivial)
    have : ¬ Fl4SpecA64.genInvocationType slbl = .schedControlConfigureFlags := fun h => hl (hlbl.1 h)
    simp only [Fl4Spec.NonDetE.unlessE, this, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  have hne : (lbl != fl4_abi.label.SchedControlConfigureFlags) = false := by simpa using hl
  have hsl' : Fl4SpecA64.genInvocationType slbl = .schedControlConfigureFlags := hlbl.2 hl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Fl4Spec.NonDetE.unlessE, hsl', ndE_pure_bindA, hct, bind_ok]
  unfold schedcontext.extra_cap
  have h03 : ¬ (0#usize ≥ 3#usize) := by decide
  simp only [h03, ↓reduceIte, hx0, bind_ok, obj.Slot.is_null]
  rcases hex with ⟨rfl, rfl⟩ | ⟨hx0n, -, a0, rest0, hca0, rfl⟩
  · simp only [decide_true, ↓reduceIte, bind_ok, error.truncated]
    apply ScCfgPostA.err (e := .Sys .TruncatedMessage) (e' := .truncatedMessage) _ (Or.inl trivial)
    simp only [List.length_nil, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]
    rfl
  generalize hc0 : capAtA (L.mem s) x0 = c0 at *
  have hcRead : obj.Slot.cap st x0 s = ok c0 := by
    rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq, hc0]
  simp only [hx0n, decide_false, Bool.false_eq_true, ↓reduceIte, hcRead, bind_ok, List.length_cons,
    Fl4Spec.NonDetE.whenE, Nat.add_one_ne_zero, ndE_pure_bindA]
  by_cases h5 : length < 5#u64
  · simp only [h5, ↓reduceIte, error.truncated, bind_ok]
    apply ScCfgPostA.err (e := .Sys .TruncatedMessage) (e' := .truncatedMessage) _ (Or.inl trivial)
    have : (args.map UScalar.bv).length < Fl4SpecA64.timeArgLen * 2 + 3 := by
      simp only [List.length_map, Fl4SpecA64.timeArgLen]; scalar_tac
    simp only [this, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  have h5' : ¬ (args.map UScalar.bv).length < Fl4SpecA64.timeArgLen * 2 + 3 := by
    simp only [List.length_map, Fl4SpecA64.timeArgLen]; scalar_tac
  simp only [h5, ↓reduceIte, h5', ndE_pure_bindA]
  obtain ⟨bu, pu, er, bd, fl, rest, rfl⟩ : ∃ bu pu er bd fl rest, args = bu :: pu :: er :: bd :: fl :: rest := by
    match args with
    | bu :: pu :: er :: bd :: fl :: rest => exact ⟨bu, pu, er, bd, fl, rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => exfalso; simp at hlen; scalar_tac
  have h20 : sporadic.min_budget_us = ok 20#u64 := by unfold sporadic.min_budget_us; rfl
  obtain ⟨mx, hmax, hmx⟩ := hT.maxPeriod
  rw [hmax]
  simp only [bind_ok]
  simp only [h20, bind_ok, hargs 0#u64 bu (by simp), hargs 1#u64 pu (by simp), hargs 2#u64 er (by simp),
    hargs 3#u64 bd (by simp), hargs 4#u64 fl (by simp)]
  simp only [List.map_cons, Fl4Spec.NonDetE.returnOk, ndE_pure_bindA, Fl4SpecA64.parseTimeArgA, Fl4SpecA64.timeArgLen,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Fl4SpecA64.the, cfg_ucast_idA, List.head?_cons]
  obtain ⟨hwf, hce⟩ := hca0
  obtain ⟨hsc0, hsc1⟩ : Fl4SpecA64.isSchedContextCap a0 = Fl4SpecA64.isSchedContextCap (absCapA c0) ∧
      (∀ p sb, c0 = .SchedContext p sb → a0 = absCapA c0) := by
    by_cases hpt : ∃ p asid va, c0 = .PageTable p true asid va
    · obtain ⟨p, asid, va, e⟩ := hpt
      subst e
      obtain ⟨asid', va', e', -⟩ := CapEqA.pt_mapped_iff.1 hce
      subst e'
      exact ⟨rfl, fun _ _ h => by cases h⟩
    · have e := hce.eq_abs (fun p asid va h => hpt ⟨p, asid, va, h⟩)
      exact ⟨by rw [e], fun _ _ _ => e.symm⟩
  have hmin : Fl4SpecA64.MIN_BUDGET_US = (20#u64 : U64).bv := cfg_minUs_eqA hT
  -- the budget and period against the maximum
  by_cases g1 : bu > mx
  · have g1' : bu.bv > Fl4SpecA64.fl4MaxPeriodUs := by rw [← hmx]; exact (u64_lt_bvA mx bu).1 g1
    simp only [g1, ↓reduceIte, error.range, bind_ok]
    refine ScCfgPostA.err (e := .Sys (.RangeError 20#u64 mx))
      (e' := .rangeError Fl4SpecA64.MIN_BUDGET_US Fl4SpecA64.fl4MaxPeriodUs) ?_ (Or.inl ⟨hmin, hmx.symm⟩)
    simp only [g1', ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  have g1' : ¬ bu.bv > Fl4SpecA64.fl4MaxPeriodUs := by rw [← hmx]; exact fun h => g1 ((u64_lt_bvA mx bu).2 h)
  simp only [g1, g1', ↓reduceIte, ndE_pure_bindA]
  refine WP.spec_bind (hT.usToTicks bu) ?_
  intro budget hbud
  by_cases g2 : pu > mx
  · have g2' : pu.bv > Fl4SpecA64.fl4MaxPeriodUs := by rw [← hmx]; exact (u64_lt_bvA mx pu).1 g2
    simp only [g2, ↓reduceIte, error.range, bind_ok]
    refine ScCfgPostA.err (e := .Sys (.RangeError 20#u64 mx))
      (e' := .rangeError Fl4SpecA64.MIN_BUDGET_US Fl4SpecA64.fl4MaxPeriodUs) ?_ (Or.inl ⟨hmin, hmx.symm⟩)
    simp only [g2', ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  have g2' : ¬ pu.bv > Fl4SpecA64.fl4MaxPeriodUs := by rw [← hmx]; exact fun h => g2 ((u64_lt_bvA mx pu).2 h)
  simp only [g2, g2', ↓reduceIte, ndE_pure_bindA]
  refine WP.spec_bind (hT.usToTicks pu) ?_
  intro period hper
  refine WP.spec_bind hT.minBudget ?_
  intro mb hmb
  have c3 : budget < mb ↔ Fl4SpecA64.fl4UsToTicks bu.bv < Fl4SpecA64.fl4MinBudget := by
    rw [u64_lt_bvA, hbud, hmb]
  have c4 : period < mb ↔ Fl4SpecA64.fl4UsToTicks pu.bv < Fl4SpecA64.fl4MinBudget := by
    rw [u64_lt_bvA, hper, hmb]
  have c5 : budget > period ↔ Fl4SpecA64.fl4UsToTicks pu.bv < Fl4SpecA64.fl4UsToTicks bu.bv := by
    rw [gt_iff_lt, u64_lt_bvA, hbud, hper]
  by_cases g3 : budget < mb
  · simp only [g3, ↓reduceIte, error.range, bind_ok]
    refine ScCfgPostA.err (e := .Sys (.RangeError 20#u64 mx))
      (e' := .rangeError Fl4SpecA64.MIN_BUDGET_US Fl4SpecA64.fl4MaxPeriodUs) ?_ (Or.inl ⟨hmin, hmx.symm⟩)
    simp only [c3.1 g3, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  simp only [g3, (not_congr c3).1 g3, ↓reduceIte, ndE_pure_bindA]
  by_cases g4 : period < mb
  · simp only [g4, ↓reduceIte, error.range, bind_ok]
    refine ScCfgPostA.err (e := .Sys (.RangeError 20#u64 mx))
      (e' := .rangeError Fl4SpecA64.MIN_BUDGET_US Fl4SpecA64.fl4MaxPeriodUs) ?_ (Or.inl ⟨hmin, hmx.symm⟩)
    simp only [c4.1 g4, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  simp only [g4, (not_congr c4).1 g4, ↓reduceIte, ndE_pure_bindA]
  by_cases g5 : budget > period
  · simp only [g5, ↓reduceIte, error.range, bind_ok]
    refine ScCfgPostA.err (e := .Sys (.RangeError 20#u64 pu))
      (e' := .rangeError Fl4SpecA64.MIN_BUDGET_US pu.bv) ?_ (Or.inl ⟨hmin, rfl⟩)
    simp only [c5.1 g5, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
  simp only [g5, (not_congr c5).1 g5, ↓reduceIte, ndE_pure_bindA]
  have hmbB : Fl4SpecA64.fl4MinBudget ≤ budget.bv := by
    rw [← hmb]; exact BitVec.not_lt.1 (fun h => g3 ((u64_lt_bvA budget mb).2 h))
  have hbp : budget.val ≤ period.val := by
    have := (not_congr ((u64_lt_bvA period budget))).1 g5
    rw [BitVec.not_lt, BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat] at this; exact this
  -- The cap's size determines the refill bound.
  cases c0
  case SchedContext p sb =>
    dsimp only
    obtain rfl := hsc1 p sb rfl
    have h7 : 7 ≤ sb.val := hwf
    have h64 := hsb hx0n p sb rfl
    refine WP.spec_bind (cfg_refill_maxA sb h64) ?_
    intro mr hmr
    simp only [lift, bind_ok]
    have hN2 : 2 ≤ Fl4SpecA64.maxNumRefills sb.val := by
      unfold Fl4SpecA64.maxNumRefills Fl4SpecA64.sizeofSchedContextT Fl4SpecA64.wordSize Fl4SpecA64.refillSizeBytes
      have : 128 ≤ 2 ^ sb.val := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ sb.val := Nat.pow_le_pow_right (by norm_num) h7
      omega
    have hm2 : (sporadic.MIN_REFILLS).val = 2 := by unfold sporadic.MIN_REFILLS; rfl
    have hsz : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def, UScalarTy.numBits]
    have hNb : Fl4SpecA64.maxNumRefills sb.val < 2 ^ 64 := by rw [← hmr]; exact mr.hBounds
    have hi : (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS).val = Fl4SpecA64.maxNumRefills sb.val - 2 := by
      rw [core.num.U64.wrapping_sub_val_eq, hm2, hmr, hsz]
      rw [show Fl4SpecA64.maxNumRefills sb.val + (2 ^ 64 - 2) = (Fl4SpecA64.maxNumRefills sb.val - 2) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hA : (Fl4Spec.NonDetE.assertE (Fl4SpecA64.MIN_REFILLS ≤ Fl4SpecA64.maxNumRefills sb.val) :
        Fl4SpecA64.SEMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := by
      apply run_liftEA
      show (({x | Fl4SpecA64.MIN_REFILLS ≤ Fl4SpecA64.maxNumRefills sb.val ∧ x = ((), σ)},
        ¬ Fl4SpecA64.MIN_REFILLS ≤ Fl4SpecA64.maxNumRefills sb.val) : Set (Unit × Fl4SpecA64.State Unit) × Prop) =
        ({((), σ)}, False)
      have : Fl4SpecA64.MIN_REFILLS ≤ Fl4SpecA64.maxNumRefills sb.val := hN2
      simp [this]
    have hcap : Fl4SpecA64.maxRefillsCap (absCapA (.SchedContext p sb)) = Fl4SpecA64.maxNumRefills sb.val := by
      show Fl4SpecA64.maxNumRefills (Fl4SpecA64.minSchedContextBits + (sb.val - Fl4SpecA64.minSchedContextBits)) = _
      rw [Nat.add_sub_cancel' hwf]
    simp only [cfg_isSc_absCapA, not_true_eq_false, ↓reduceIte, ndE_pure_bindA, hcap]
    by_cases g6 : er > core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS
    · have g6' : Fl4SpecA64.unat er.bv > Fl4SpecA64.maxNumRefills sb.val - Fl4SpecA64.MIN_REFILLS := by
        have : (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS).val < er.val := g6
        simp only [Fl4SpecA64.unat, UScalar.bv_toNat, Fl4SpecA64.MIN_REFILLS]; omega
      simp only [g6, ↓reduceIte, error.range, bind_ok]
      refine ScCfgPostA.err (e := .Sys (.RangeError 0#u64 (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS)))
        (e' := .rangeError 0 (BitVec.ofNat 64 (Fl4SpecA64.maxNumRefills sb.val - Fl4SpecA64.MIN_REFILLS)))
        ?_ (Or.inl ⟨rfl, ?_⟩)
      · rw [run_bind_okA hA]
        simp only [g6', ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
      · apply BitVec.eq_of_toNat_eq
        rw [UScalar.bv_toNat, hi, BitVec.toNat_ofNat, Fl4SpecA64.MIN_REFILLS, Nat.mod_eq_of_lt]
        omega
    · have g6' : ¬ Fl4SpecA64.unat er.bv > Fl4SpecA64.maxNumRefills sb.val - Fl4SpecA64.MIN_REFILLS := by
        have : ¬ (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS).val < er.val := g6
        simp only [Fl4SpecA64.unat, UScalar.bv_toNat, Fl4SpecA64.MIN_REFILLS]; omega
      have hle : er.val + 2 ≤ Fl4SpecA64.maxNumRefills sb.val := by
        have : ¬ (core.num.U64.wrapping_sub mr sporadic.MIN_REFILLS).val < er.val := g6
        omega
      simp only [g6, ↓reduceIte]
      refine WP.spec_mono (hQ p sb bu pu er bd fl budget period hx0n rfl rfl rfl rfl rfl rfl hbud hper hmbB hbp hle) ?_
      intro res h
      refine Or.inr ⟨_, ?_, h⟩
      rw [run_bind_okA hA]
      have g6'' : ¬ er.val > Fl4SpecA64.maxNumRefills sb.val - 2 := by omega
      simp only [g6'', g6', ↓reduceIte, ndE_pure_bindA, Fl4SpecA64.unat, UScalar.bv_toNat, Fl4SpecA64.MIN_REFILLS]
      rfl
  all_goals
    simp only [error.invalid_cap, bind_ok]
    refine ScCfgPostA.err (e' := .invalidCapability 1) ?_ (Or.inr ⟨1#u64, rfl, rfl⟩)
    simp only [hsc0, cfg_isSc_absCapA, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Fl4Spec.NonDetE.throwError,
      ndE_throw_bindA]
    rfl

end

end

end Fl4ProofsA64.P3.Sched
