/-
P3 (aarch64, A64-P3 Lift 1b, part C): **decoder errors of the Thread-cap labels, authority family** (SetPriority,
SetMCPriority, SetTimeoutEndpoint). Every FL4 `Err` precedes the caller's Restart; after it,
`thread_control_sched` / `thread_control_caps` err only by `Preempted`.

[S] `hst` the target's stall is quiet. [J] `hth` a Thread cap of an extra slot names a TCB of `T`, `hM` the MCP relation
(both the record's). No other named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbRegsA
import Fl4ProofsA64.P3.TcbInvokeTimeoutA
import Fl4ProofsA64.P3.TcbInvokeMcpA
import Fl4ProofsA64.P3.Stage3ErrKeep2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {mc : Fl4SpecA64.McState} {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {argsU : List U64} {th : TypedHeapA} {kb : U64} {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {T : Set U64}

theorem tcbPrio.decErrA (hA : ArchTotal ar) (hAr : TcbArgsA st s ctx argsU) (hP : PlaceA th kb)
    (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (hth : ∀ p, exAtA ctx.extra 0 ≠ 0#u64 → capA st s (exAtA ctx.extra 0) = .Thread p → p ∈ T) (hM : McpRelA T mc (L.mem s) σ)
    (prio : Bool) (slot : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
    (h : tcb.decode_set_priority st ar s a t ctx prio = ok (.Err x, s', a')) (hne : x ≠ .Preempted) :
    DecEA σ x (decodeSetPriority (Z := Unit) (argsU.map UScalar.bv) c slot excaps) ∧
    DecEA σ x (decodeSetMcpriority (Z := Unit) (argsU.map UScalar.bv) c slot excaps) := by
  obtain ⟨hlen, hargs⟩ := hAr
  have he := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 1#u64
  by_cases hc : (0#usize).val < excaps.length ∧ 1#u64 ≤ ctx.length
  swap
  · rw [if_neg hc] at he
    unfold tcb.decode_set_priority at h
    simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    cases tcbErr_injA h
    have hs : (argsU.map UScalar.bv).length = 0 ∨ excaps.length = 0 := by
      by_cases h0 : excaps.length = 0
      · exact Or.inr h0
      · refine Or.inl ?_
        rw [List.length_map, ← hlen]
        have h1 : ¬ 1#u64 ≤ ctx.length := fun c => hc ⟨by simp; omega, c⟩
        scalar_tac
    constructor <;> refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩ <;>
      [unfold decodeSetPriority; unfold decodeSetMcpriority] <;>
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
        ((argsU.map UScalar.bv).length = 0 ∨ excaps.length = 0)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos hs] <;>
      exact run_bind_errorD (run_throwErrorD _ σ) _
  rw [if_pos hc] at he
  obtain ⟨h0, h1⟩ := hc
  simp only [UScalar.ofNatCore_val_eq] at he h0
  match excaps, hX, h0, argsU, hargs, (show 1 ≤ argsU.length by rw [← hlen]; scalar_tac) with
  | y :: ys, hX, _, p :: rest, hargs, _ =>
    have hp := hargs 0#u64 p (by simp)
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    have hn : ¬ (((p :: rest).map UScalar.bv).length = 0 ∨ (y :: ys).length = 0) := by simp
    by_cases hk : ∃ q, capA st s (exAtA ctx.extra 0) = .Thread q
    swap
    · have hk' : ∀ q, capA st s (exAtA ctx.extra 0) ≠ .Thread q := fun q e => hk ⟨q, e⟩
      have hta : tcb.thread_arg st s (exAtA ctx.extra 0) 1#u64 = ok (.Err (.Sys (.InvalidCapability 1#u64))) := by
        unfold tcb.thread_arg
        rw [hcap]
        simp only [bind_ok]
        split <;> first | rfl | exact absurd ‹_› (hk' _)
      unfold tcb.decode_set_priority at h
      simp only [he, hp, hta, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      cases tcbErr_injA h
      have hy := notThreadCapA hcr.2 hk'
      obtain ⟨yc, ysl⟩ := y
      constructor <;> refine ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩ <;>
        [unfold decodeSetPriority; unfold decodeSetMcpriority] <;>
        rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
          (((p :: rest).map UScalar.bv).length = 0 ∨ ((yc, ysl) :: ys).length = 0)
          (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg hn,
          ndE_pure_bindD] <;>
        simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.getElem?_cons_zero, the, Option.getD_some] <;>
        (cases yc <;> first
          | exact absurd rfl (hy _)
          | exact run_bind_errorD (run_throwErrorD _ σ) _)
    · obtain ⟨q, hq⟩ := hk
      have hta : tcb.thread_arg st s (exAtA ctx.extra 0) 1#u64 = ok (.Ok q) := by
        unfold tcb.thread_arg
        simp only [hcap, hq, bind_ok]
      by_cases hlt : L.mem s (mcpA q) < p
      swap
      · unfold tcb.decode_set_priority at h
        simp only [he, hp, hta, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tcb.check_prio,
          Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA, if_neg (show ¬ p > L.mem s (mcpA q) from hlt)] at h
        obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
        split at h
        all_goals
          first
          | exact absurd (by
              have K' := tcb.thread_control_sched.preA (st := st) (ar := ar) hA s1 a t 0#u64
                (capability.Cap.Null, 0#u64) 0#u64 p 0#u64 tcb.SCHED_UPDATE_PRIO
              rw [h, WP.spec_ok] at K'
              exact K' x rfl) hne
          | exact absurd (by
              have K' := tcb.thread_control_sched.preA (st := st) (ar := ar) hA s1 a t 0#u64
                (capability.Cap.Null, 0#u64) p 0#u64 0#u64 tcb.SCHED_UPDATE_MCP
              rw [h, WP.spec_ok] at K'
              exact K' x rfl) hne
      rw [tcbPriority_rangeA prio (by exact he) hp hta hlt] at h
      cases tcbErr_injA h
      have hy : y.1 = .threadCap (specPtr q) := by
        have e := hcr.2
        rw [hq] at e
        exact e.symm
      obtain ⟨yc, ysl⟩ := y
      simp only at hy
      subst hy
      obtain ⟨z, hz, hmcp, -⟩ := hM q (hth q (srcOK_factsA hP (hX.2.1 0 (by simp))).1 hq)
      have hgt : p.bv > BitVec.setWidth 64 z.tcbMcpriority := by
        show BitVec.setWidth 64 z.tcbMcpriority < p.bv
        rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le (by decide), ← hmcp]
        exact hlt
      have hchk : (checkPrio (Z := Unit) p.bv (specPtr q)).run σ =
          ({(.error (.rangeError 0 (BitVec.setWidth 64 z.tcbMcpriority)), σ)}, False) := by
        unfold checkPrio
        rw [run_bind_okD (run_liftE_stD (threadGet_eqSc Tcb.tcbMcpriority hz))]
        rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (p.bv > ucast 64 z.tcbMcpriority)
          (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.rangeError 0 (ucast 64 z.tcbMcpriority))) =
          Fl4Spec.NonDetE.throwError (.rangeError 0 (ucast 64 z.tcbMcpriority)) from if_pos hgt]
        exact run_throwErrorD _ σ
      have hrel : SysErrRelA (.Sys (.RangeError 0#u64 (L.mem s (mcpA q))))
          (.rangeError 0 (BitVec.setWidth 64 z.tcbMcpriority)) := by
        refine ⟨rfl, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth_of_le (by decide), ← hmcp]
        rfl
      constructor <;> refine ⟨_, ?_, Or.inl hrel⟩ <;>
        [unfold decodeSetPriority; unfold decodeSetMcpriority] <;>
        rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
          (((p :: rest).map UScalar.bv).length = 0 ∨ ((Fl4SpecA64.Cap.threadCap (specPtr q), ysl) :: ys).length = 0)
          (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg hn,
          ndE_pure_bindD] <;>
        simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.getElem?_cons_zero, the, Option.getD_some,
          List.map_cons] <;>
        exact run_bind_errorD hchk _

/-- `CapEqA` keeps `validFaultHandler`. -/
theorem validFH_eqA {c : capability.Cap} {y : Fl4SpecA64.Cap} (h : CapEqA c y) :
    validFaultHandler y ↔ validFaultHandler (absCapA c) := by
  revert h
  unfold CapEqA
  split
  · intro _; simp [validFaultHandler, absCapA, isEpCap]
  · intro e; rw [e]

theorem tcbTimeout.decErrA (hA : ArchTotal ar) (hP : PlaceA th kb)
    (hX : ExtraOKA th (L.mem s) ctx.extra excaps) (slot : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
    (h : tcb.decode_set_timeout_endpoint st ar s a t ctx = ok (.Err x, s', a')) (hne : x ≠ .Preempted) :
    DecEA σ x (decodeSetTimeoutEp (Z := Unit) c slot excaps) := by
  have he := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 0#u64
  by_cases h0 : (0#usize).val < excaps.length
  swap
  · rw [if_neg (fun c => h0 c.1)] at he
    unfold tcb.decode_set_timeout_endpoint at h
    simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    cases tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    unfold decodeSetTimeoutEp
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (excaps.length < 1)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos (by simp at h0; simp [h0])]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  rw [if_pos ⟨h0, by scalar_tac⟩] at he
  simp only [UScalar.ofNatCore_val_eq] at he h0
  match excaps, hX, h0 with
  | y :: ys, hX, _ =>
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    unfold tcb.decode_set_timeout_endpoint at h
    simp only [he, hcap, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok_std h
    cases b with
    | true =>
      simp only [ite_true] at h
      obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
      have K := tcb.thread_control_caps.preA (st := st) (ar := ar) hA s1 a t ctx.slot
        (capability.Cap.Null, 0#u64) (capA st s (exAtA ctx.extra 0), exAtA ctx.extra 0) (capability.Cap.Null, 0#u64)
        (capability.Cap.Null, 0#u64) 0#u64 (capability.Cap.Null, 0#u64) tcb.UPDATE_TIMEOUT
      rw [h, WP.spec_ok] at K
      exact absurd (K x rfl) hne
    | false =>
      simp only [Bool.false_eq_true, ite_false, error.invalid_cap, bind_ok] at h
      cases tcbErr_injA h
      have hv : ¬ validFaultHandler y.1 := by
        rw [validFH_eqA hcr.2, ← tcbValidFaultHandlerA _ hcr.1, hb]
        intro e
        exact Bool.noConfusion (ok_inj_ff e)
      refine ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      unfold decodeSetTimeoutEp
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((y :: ys).length < 1)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp),
        ndE_pure_bindD]
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.getElem?_cons_zero, the, Option.getD_some]
      refine run_bind_errorD ?_ _
      unfold checkHandlerEp
      rw [show Fl4Spec.NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (validFaultHandler y.1)
        (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidCapability 1)) =
        Fl4Spec.NonDetE.throwError (.invalidCapability 1) from if_neg hv]
      exact run_bind_errorD (run_throwErrorD _ σ) _

end

end

end Fl4ProofsA64.P3.ReplyErr
