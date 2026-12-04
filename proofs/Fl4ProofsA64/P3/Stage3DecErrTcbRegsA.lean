/-
P3 (aarch64, A64-P3 Lift 1b, part C): **decoder errors of the Thread-cap labels, register family** (ReadRegisters,
WriteRegisters, CopyRegisters, Suspend, Resume, SetTLSBase, SetFlags, SetTimer).

* `DecEA σ x d`: the spec decoder `d` returns at `σ` a syscall error related to FL4's `x`.
* `tcb*.decErrA`: per label, from a decode `Err` other than `Preempted`. Every such `Err` precedes the caller's Restart.
* `tcbArg_okA`, `tcbExtraWL_okA`, `notThreadCapA`: helpers shared with the other families.

[S] `hst`: the target's stall is quiet (`JSyscallA.stallTA`). No other named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.TcbInvokeRegisterSelectA
import Fl4ProofsA64.P3.TcbInvokeCopySelectA
import Fl4ProofsA64.P3.TcbInvokeReadPostA
import Fl4ProofsA64.P3.TcbInvokeThreadFieldsA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P1.LocalTimerSet
import Fl4ProofsA64.P2.ProgGenBase
import Fl4ProofsA64.P3.Stage3ErrKeep2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3 Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The spec decoder's error at `σ`, related to FL4's. -/
def DecEA {β : Type} (σ : Fl4SpecA64.State Unit) (x : error.Exc) (d : Fl4SpecA64.SEMonad Unit β) : Prop :=
  ∃ e', d.run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e'

/-- An `Err` leaf: the FL4 error is the one returned. -/
theorem tcbErr_injA {S A : Type} {e x : error.Exc} {s s' : S} {a a' : A}
    (h : (ok (.Err e, s, a) : Result (core.result.Result Unit error.Exc × S × A)) = ok (.Err x, s', a')) : x = e := by
  have h2 := congrArg Prod.fst (ok_inj_ff h)
  exact (core.result.Result.Err.inj h2).symm

/-- Close a path that can only return `Ok`. -/
macro "tcb_noerr" h:ident : tactic => `(tactic|
  repeat' (first
    | exact absurd (congrArg Prod.fst (ok_inj_ff $h)) (by simp)
    | (obtain ⟨_, _, $h:ident⟩ := bind_eq_ok_std $h)
    | (split at $h:ident)
    | (dsimp only at $h:ident)))

section
variable {σ : Fl4SpecA64.State Unit}

theorem decE_throwA {β : Type} {x : error.Exc} {e : Fl4SpecA64.SyscallError} (h : VsErrRelA x e) :
    DecEA σ x (Fl4Spec.NonDetE.throwError e : Fl4SpecA64.SEMonad Unit β) :=
  ⟨e, run_throwErrorD _ _, h⟩

/-- A non-Thread FL4 cap represents no spec thread cap. -/
theorem notThreadCapA {c : capability.Cap} {y : Fl4SpecA64.Cap} (h : CapEqA c y) (hc : ∀ t, c ≠ .Thread t) :
    ∀ p, y ≠ .threadCap p := by
  intro p e
  subst e
  have h' : absCapA c = .threadCap p := by
    unfold CapEqA at h
    split at h <;> first | exact h | contradiction
  cases c
  case Thread t => exact hc t rfl
  all_goals
    revert h'
    simp only [absCapA]
    (repeat' split) <;> intro h' <;> cases h'

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {argsU : List U64}

/-- The argument words of the context (`ArgsLabA`). -/
abbrev TcbArgsA (st : machine.Store S) (s : S) (ctx : tcb.Ctx) (argsU : List U64) : Prop :=
  ctx.length.val = argsU.length ∧ ∀ (i : U64) v, argsU[i.val]? = some v → tcb.arg st s ctx i = ok v

set_option maxHeartbeats 4000000 in
/-- After its length check, SetTLSBase errs only by `Preempted`. -/
theorem tcbSetTLSBase_preA (c : tcb.Ctx) (h1 : ¬ c.length < 1#u64) :
    tcb.decode_set_tls_base st s t c ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_set_tls_base
  rw [if_neg h1]
  pre_steps2
  all_goals (try pre_close)
  all_goals pre_res

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- After its length check, SetFlags errs only by `Preempted`. -/
theorem tcbSetFlags_preA (hAr : P0.ArchTotal ar) (c : tcb.Ctx) (h2 : ¬ c.length < 2#u64) :
    tcb.decode_set_flags st ar s a t c ⦃ x => PreOnlyA x.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold tcb.decode_set_flags
  rw [if_neg h2]
  pre_steps2
  all_goals (try pre_close)
  all_goals pre_res

theorem tcbReadRegisters.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hA : TcbArgsA st s ctx argsU) (hcur : σ.curThread = specPtr (L.curW s))
    (h : tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeReadRegisters (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t))) := by
  obtain ⟨hlen, hargs⟩ := hA
  by_cases h2 : ctx.length < 2#u64
  · rw [tcbReadRegisters_truncatedA hst h2] at h
    cases tcbErr_injA h
    have : argsU.length < 2 := by rw [← hlen]; scalar_tac
    match argsU, this with
    | [], _ => exact ⟨.truncatedMessage, run_throwErrorD _ _, Or.inl trivial⟩
    | [_], _ => exact ⟨.truncatedMessage, run_throwErrorD _ _, Or.inl trivial⟩
  have : 2 ≤ argsU.length := by rw [← hlen]; scalar_tac
  match argsU, this, hargs with
  | f :: n :: rest, _, hargs =>
    have hf := hargs 0#u64 f (by simp)
    have hn := hargs 1#u64 n (by simp)
    simp only [List.map_cons]
    by_cases hr : n < 1#u64 ∨ 36#u64 < n
    · rw [tcbReadRegisters_countErrorA hst h2 hf hn hr] at h
      cases tcbErr_injA h
      refine ⟨_, tcbReadRegisters_rangeSpecA σ _ _ _ _ ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro ⟨h1, h36⟩
      have e1 : 1 ≤ n.val := by simpa [BitVec.le_def] using h1
      have e2 : n.val ≤ 36 := by simpa [BitVec.le_def] using h36
      rcases hr with hr | hr <;> scalar_tac
    have hlo : ¬ n < 1#u64 := fun c => hr (Or.inl c)
    have hhi : ¬ 36#u64 < n := fun c => hr (Or.inr c)
    by_cases hself : t = L.curW s
    · rw [tcbReadRegisters_selfA hst h2 hf hn hlo hhi hself] at h
      cases tcbErr_injA h
      have hR : n.bv ≥ 1 ∧ n.bv ≤ 36 := by
        constructor
        · show (1 : BitVec 64) ≤ n.bv
          rw [BitVec.le_def]; simp; scalar_tac
        · rw [BitVec.le_def]; simp; scalar_tac
      refine ⟨.illegalOperation, ?_, Or.inl trivial⟩
      simp only [decodeReadRegisters, rangeCheck]
      rw [show Fl4Spec.NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (ε := Fl4SpecA64.SyscallError)
        (n.bv ≥ 1 ∧ n.bv ≤ BitVec.ofNat 64 (frameRegisters.length + gpRegisters.length))
        (Fl4Spec.NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 (frameRegisters.length + gpRegisters.length))))
          = pure () from if_pos hR, ndE_pure_bindD]
      rw [run_bind_okD (run_returnOkD (specPtr t) σ)]
      rw [run_bind_okD (run_liftE_stD (show (Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ =
        ({(σ.curThread, σ)}, False) from rfl))]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (specPtr t = σ.curThread)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
        Fl4Spec.NonDetE.throwError .illegalOperation from if_pos (by rw [hcur, hself])]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    · rw [tcbReadRegisters_programA hst] at h
      unfold tcb.decode_read_registers at h
      simp only [if_neg h2, hf, hn, bind_ok, show tcb.N_FRAME + tcb.N_GP = ok 36#u64 by
          rw [tcb.N_FRAME, tcb.N_GP]; rfl, if_neg hlo, if_neg (show ¬ n > 36#u64 from hhi), cur_thread_ok,
        obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_false hself, Bool.false_eq_true, ite_false] at h
      tcb_noerr h

theorem tcbWriteRegisters.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hA : TcbArgsA st s ctx argsU) (hcur : σ.curThread = specPtr (L.curW s))
    (h : tcb.decode st ar s a fl4_abi.label.TCBWriteRegisters t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeWriteRegisters (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t))) := by
  obtain ⟨hlen, hargs⟩ := hA
  by_cases h2 : ctx.length < 2#u64
  · rw [tcbWriteRegisters_truncatedA hst h2] at h
    cases tcbErr_injA h
    have : argsU.length < 2 := by rw [← hlen]; scalar_tac
    match argsU, this with
    | [], _ => exact ⟨.truncatedMessage, run_throwErrorD _ _, Or.inl trivial⟩
    | [_], _ => exact ⟨.truncatedMessage, run_throwErrorD _ _, Or.inl trivial⟩
  have : 2 ≤ argsU.length := by rw [← hlen]; scalar_tac
  match argsU, this, hargs, hlen with
  | f :: n :: rest, _, hargs, hlen =>
    have hf := hargs 0#u64 f (by simp)
    have hn := hargs 1#u64 n (by simp)
    obtain ⟨tl, htl, htlv⟩ := spec_existsA (U64.sub_spec (x := ctx.length) (y := 2#u64) (by scalar_tac))
    have htl' : tl.val = rest.length := by simp at hlen; scalar_tac
    simp only [List.map_cons]
    have hun : unat n.bv = n.val := rfl
    by_cases hs : tl < n
    · rw [tcbWriteRegisters_countErrorA hst h2 hf hn htl hs] at h
      cases tcbErr_injA h
      refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
      simp only [decodeWriteRegisters]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((rest.map UScalar.bv).length < unat n.bv)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos (by rw [hun, List.length_map]; scalar_tac)]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    by_cases hself : t = L.curW s
    · rw [tcbWriteRegisters_selfA hst h2 hf hn htl hs hself] at h
      cases tcbErr_injA h
      refine ⟨.illegalOperation, ?_, Or.inl trivial⟩
      simp only [decodeWriteRegisters]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((rest.map UScalar.bv).length < unat n.bv)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from
        if_neg (by rw [hun, List.length_map]; scalar_tac), ndE_pure_bindD]
      rw [run_bind_okD (run_returnOkD (specPtr t) σ)]
      rw [run_bind_okD (run_liftE_stD (show (Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ =
        ({(σ.curThread, σ)}, False) from rfl))]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (specPtr t = σ.curThread)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
        Fl4Spec.NonDetE.throwError .illegalOperation from if_pos (by rw [hcur, hself])]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    · rw [tcbWriteRegisters_programA hst] at h
      unfold tcb.decode_write_registers at h
      simp only [if_neg h2, hf, hn, htl, bind_ok, if_neg hs, cur_thread_ok,
        obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_false hself, Bool.false_eq_true, ite_false] at h
      tcb_noerr h

theorem tcbSuspend.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (h : tcb.decode st ar s a fl4_abi.label.TCBSuspend t ctx = ok (.Err x, s', a')) : False := by
  rw [tcbSuspend_programA hst] at h
  tcb_noerr h

theorem tcbResume.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (h : tcb.decode st ar s a fl4_abi.label.TCBResume t ctx = ok (.Err x, s', a')) : False := by
  rw [tcbResume_programA hst] at h
  tcb_noerr h

theorem tcbSetTLSBase.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) (hne : x ≠ .Preempted)
    (hA : TcbArgsA st s ctx argsU)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeSetTlsBase (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t))) := by
  obtain ⟨hlen, -⟩ := hA
  by_cases h1 : ctx.length < 1#u64
  · rw [tcbSetTLSBase_truncatedA hst h1] at h
    cases tcbErr_injA h
    have : argsU = [] := List.length_eq_zero_iff.1 (by rw [← hlen]; scalar_tac)
    subst this
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    simp only [decodeSetTlsBase]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((([] : List U64).map UScalar.bv).length = 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos rfl]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  · rw [tcbSetTLSBase_programA hst] at h
    obtain ⟨⟨r, s1⟩, h2, h⟩ := bind_eq_ok_std h
    have : r = .Err x := congrArg Prod.fst (ok_inj_ff h)
    subst this
    have K := tcbSetTLSBase_preA (st := st) (s := s) (t := t) ctx h1
    rw [h2, WP.spec_ok] at K
    exact absurd (K x rfl) hne

theorem tcbSetFlags.decErrA (hAr : P0.ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hA : TcbArgsA st s ctx argsU)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetFlags t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeFl4SetFlags (Z := Unit) (argsU.map UScalar.bv) (specPtr t)) := by
  obtain ⟨hlen, -⟩ := hA
  rw [tcbSetFlags_programA hst] at h
  by_cases h2 : ctx.length < 2#u64
  · unfold tcb.decode_set_flags at h
    simp only [if_pos h2, error.truncated, bind_ok] at h
    cases tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    simp only [decodeFl4SetFlags]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 2)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos (by rw [List.length_map, ← hlen]; scalar_tac)]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  · have K := tcbSetFlags_preA (st := st) (ar := ar) (s := s) (a := a) (t := t) hAr ctx h2
    rw [h, WP.spec_ok] at K
    exact absurd (K x rfl) hne

theorem tcbSetTimer.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hA : TcbArgsA st s ctx argsU)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetTimer t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeFl4SetTimer (Z := Unit) (argsU.map UScalar.bv) (specPtr t)) := by
  obtain ⟨hlen, -⟩ := hA
  by_cases h2 : ctx.length < 2#u64
  · refine ⟨.truncatedMessage, ?_, ?_⟩
    · simp only [decodeFl4SetTimer]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 2)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos (by rw [List.length_map, ← hlen]; scalar_tac)]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    · unfold tcb.decode at h
      rw [hst] at h
      simp (config := { decide := true }) only [bind_ok, uncurry_apply_pair, fl4_abi.label.TCBSetTimer,
        fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
        fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
        fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBConfigure,
        fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority, fl4_abi.label.TCBSetSchedParams,
        fl4_abi.label.TCBSetIPCBuffer, fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSetTimeoutEndpoint,
        fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase,
        fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBReadFPU, fl4_abi.label.TCBWriteFPU,
        fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint,
        fl4_abi.label.TCBConfigureSingleStepping, core.num.U64.MAX, if_pos h2, error.truncated, ↓reduceIte, if_true,
        if_false] at h
      cases tcbErr_injA h
      exact Or.inl trivial
  · rw [Fl4ProofsA64.P1.decode_set_timer ar hst h2] at h
    tcb_noerr h

/-- The extra slot `i` with the length check (`ExtraOKA`). -/
theorem tcbExtraWL_okA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb)
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (i : Usize) (hi : i.val < 3) (n : U64) :
    tcb.extra_with_length ctx i n = ok (if i.val < excaps.length ∧ n ≤ ctx.length then
      .Ok (exAtA ctx.extra i.val) else .Err (.Sys .TruncatedMessage)) := by
  have hidx : Aeneas.Std.Array.index_usize ctx.extra i = ok (exAtA ctx.extra i.val) := by
    have hl : ctx.extra.val.length = 3 := by simpa using ctx.extra.property
    have : ctx.extra.val[i.val]? = some (ctx.extra.val[i.val]'(by omega)) := List.getElem?_eq_getElem _
    simp [Aeneas.Std.Array.index_usize, exAtA, List.getD_eq_getElem?_getD, this]
  have h3 : ¬ i ≥ 3#usize := by scalar_tac
  have hz : exAtA ctx.extra i.val = 0#u64 ↔ ¬ i.val < excaps.length := by
    constructor
    · intro e c
      exact (srcOK_factsA hP (hX.2.1 _ c)).1 e
    · intro c; exact hX.2.2 _ (by omega) hi
  unfold tcb.extra_with_length tcb.extra
  simp only [if_neg h3, hidx, bind_ok, obj.Slot.is_null]
  by_cases c : i.val < excaps.length
  · have c0 : ¬ exAtA ctx.extra i.val = 0#u64 := fun e => hz.1 e c
    simp only [c0, decide_false, Bool.false_eq_true, ite_false, bind_ok, c, true_and]
    by_cases hn : n ≤ ctx.length
    · rw [if_pos (show ctx.length ≥ n from hn), if_pos hn]
    · rw [if_neg (show ¬ ctx.length ≥ n from hn), if_neg hn]; rfl
  · have c0 : exAtA ctx.extra i.val = 0#u64 := hz.2 c
    simp only [c0, decide_true, ite_true, bind_ok, c, false_and, ite_false]
    rfl

set_option maxHeartbeats 1000000 in
theorem tcbCopyRegisters.decErrA (hAr : P0.ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hA : TcbArgsA st s ctx argsU) {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb)
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (h : tcb.decode st ar s a fl4_abi.label.TCBCopyRegisters t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeCopyRegisters (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t))
      (excaps.map Prod.fst)) := by
  obtain ⟨hlen, hargs⟩ := hA
  have he := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 1#u64
  by_cases hc : (0#usize).val < excaps.length ∧ 1#u64 ≤ ctx.length
  swap
  · rw [if_neg hc] at he
    rw [tcbCopyRegisters_truncatedA hst he] at h
    cases tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    cases argsU with
    | nil => exact (tcbCopyRegisters_truncatedSpecA σ _ 0 [] _).1
    | cons f rest =>
      have : excaps = [] := by
        apply List.length_eq_zero_iff.1
        simp at hlen hc
        by_contra hh
        have := hc (by omega)
        scalar_tac
      subst this
      exact (tcbCopyRegisters_truncatedSpecA σ _ f.bv (rest.map UScalar.bv) []).2
  rw [if_pos hc] at he
  obtain ⟨h0, h1⟩ := hc
  simp only [UScalar.ofNatCore_val_eq] at he h0
  match excaps, hX, h0, argsU, hargs, (show 1 ≤ argsU.length by rw [← hlen]; scalar_tac) with
  | y :: ys, hX, _, f :: rest, hargs, _ =>
    have hf := hargs 0#u64 f (by simp)
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    simp only [List.map_cons]
    by_cases hth : ∃ p, capA st s (exAtA ctx.extra 0) = .Thread p
    · obtain ⟨p, hp⟩ := hth
      rw [tcbCopyRegisters_programA hst] at h
      unfold tcb.decode_copy_registers at h
      simp only [he, hf, tcb.thread_arg, hcap, hp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨⟨s1, a1⟩, -, h⟩ := bind_eq_ok_std h
      obtain ⟨s2, -, h⟩ := bind_eq_ok_std h
      have K := tcb.copy_registers.preA (st := st) (ar := ar) hAr s2 a1 t p f
      rw [h, WP.spec_ok] at K
      exact absurd (K x rfl) hne
    · have hk : ∀ p, capA st s (exAtA ctx.extra 0) ≠ .Thread p := fun p e => hth ⟨p, e⟩
      rw [tcbCopyRegisters_badSourceA hst he hf hcap hk] at h
      cases tcbErr_injA h
      exact ⟨_, tcbCopyRegisters_badSourceSpecA σ _ _ _ _ _ (notThreadCapA hcr.2 hk), Or.inr ⟨1#u64, rfl, rfl⟩⟩

end

end

end Fl4ProofsA64.P3.ReplyErr
