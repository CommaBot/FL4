/-
P3 (aarch64, A64-P3 Lift 1b, part C3): **decoder errors of SetIPCBuffer**. Every FL4 `Err` other than `Preempted`
precedes the caller's Restart.

* `bufDerive.decErrA`: `derive_for_buffer`'s errors against `deriveCap` and `checkValidIpcBuffer` (shared with
  Configure).

P0 `ArchTotal`. [S] `hst`. `hnc`: `ensure_no_children` at an untyped buffer source. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbPacA
import Fl4ProofsA64.P3.IpcXferDeriveA
import Fl4ProofsA64.P3.TcbInvokeBufferCheckA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {th : TypedHeapA} {kb : U64} {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {argsU : List U64}

/-- A derived frame cap is native and unmapped. -/
theorem derivedFrameA {slot : obj.Slot} {c : capability.Cap} {p rights asid va : U64} {sz : capability.FrameSize}
    {dev m e : Bool} (h : objects.derive_cap st s slot c = ok (.Ok (.Frame p sz rights dev m e asid va))) :
    m = false ∧ e = false ∧ asid = 0#u64 ∧ va = 0#u64 := by
  unfold objects.derive_cap at h
  cases c
  case Frame =>
    have := ok_inj_ff h
    simp only [core.result.Result.Ok.injEq, capability.Cap.Frame.injEq] at this
    obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := this
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  case Untyped =>
    dsimp only at h
    obtain ⟨r, -, h⟩ := bind_eq_ok_std h
    cases r with
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact absurd (ok_inj_ff h) (by simp)
    | Err v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      exact absurd (ok_inj_ff h) (by simp)
  all_goals
    first
      | exact absurd (ok_inj_ff h) (by simp)
      | (dsimp only at h
         split at h <;> exact absurd (ok_inj_ff h) (by simp))

/-- `check_valid_ipc_buffer`'s errors of a derived cap against the spec's. -/
theorem bufCheck_errA {c : capability.Cap} {y : Fl4SpecA64.Cap} {v : U64} (hw : CapWfA c) (he : CapEqA c y)
    (hn : ∀ p sz rights dev m e asid va, c = .Frame p sz rights dev m e asid va →
      m = false ∧ e = false ∧ asid = 0#u64 ∧ va = 0#u64)
    (h : vspace.check_valid_ipc_buffer v c = ok (.Err x)) :
    ∃ e', (checkValidIpcBuffer (Z := Unit) v.bv y).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e' := by
  by_cases hF : ∃ p sz rights dev m e asid va, c = .Frame p sz rights dev m e asid va
  · obtain ⟨p, sz, rights, dev, m, e, asid, va, rfl⟩ := hF
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hn _ _ _ _ _ _ _ _ rfl
    have hy : y = absCapA (.Frame p sz rights dev false false 0#u64 0#u64) := by
      unfold CapEqA at he
      exact he.symm
    subst hy
    rw [tcbBufferCheck_nativeA] at h
    have h := ok_inj_ff h
    rw [tcbBufferCheck_specA]
    cases dev
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      by_cases ha : isAligned v.bv msgAlignBits
      · rw [if_pos ha] at h
        exact absurd h (by simp)
      · rw [if_neg ha] at h ⊢
        cases h
        exact ⟨_, rfl, Or.inl (by exact trivial)⟩
    · simp only [ite_true] at h ⊢
      cases h
      exact ⟨_, rfl, Or.inl (by exact trivial)⟩
  · have hx : x = .Sys .IllegalOperation := by
      unfold vspace.check_valid_ipc_buffer at h
      cases c
      case Frame => exact absurd ⟨_, _, _, _, _, _, _, _, rfl⟩ hF
      all_goals
        simp only [error.illegal] at h
        exact (core.result.Result.Err.inj (ok_inj_ff h)).symm
    have hy : ∀ r R z m, y ≠ .archObjectCap (.frameCap r R z false m) := by
      intro r R z m hc
      subst hc
      have h' : absCapA c = .archObjectCap (.frameCap r R z false m) := by
        unfold CapEqA at he
        split at he <;> first | exact he | contradiction | (rename_i heq; cases heq; done) | cases he | simp_all
      cases c
      case Frame => exact hF ⟨_, _, _, _, _, _, _, _, rfl⟩
      case PageDirectory => exact hw.elim
      case Pdpt => exact hw.elim
      case IoPortControl => exact hw.elim
      case IoPort => exact hw.elim
      case TdxControl => exact hw.elim
      all_goals (revert h'; simp [absCapA]; try (split <;> simp))
    refine ⟨.illegalOperation, ?_, Or.inl (by rw [hx]; exact trivial)⟩
    unfold checkValidIpcBuffer
    split
    · exact absurd rfl (hy _ _ _ _)
    · exact run_throwErrorD _ σ

/-- **`derive_for_buffer`'s errors against the spec's buffer derivation** (module docstring). -/
theorem bufDerive.decErrA {v : U64} {y : Fl4SpecA64.Cap} {sl : Fl4SpecA64.CslotPtr} {slot : obj.Slot}
    (hcr : CapRelA (capA st s slot) y)
    (hnc : isUtA (capA st s slot) = true → NoChildrenRelA (st := st) s σ slot sl)
    (h : tcb.derive_for_buffer st s v slot = ok (.Err x)) :
    v.bv ≠ 0 ∧ ∃ e', (do
        let bufferCap ← deriveCap (Z := Unit) sl y
        checkValidIpcBuffer v.bv bufferCap
        Fl4Spec.NonDetE.returnOk (some (bufferCap, sl))).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e' := by
  unfold tcb.derive_for_buffer at h
  have hcap := capA_eq (st := st) s slot
  by_cases h0 : v = 0#u64
  · simp only [if_pos h0, hcap, bind_ok] at h
    exact absurd (ok_inj_ff h) (by simp)
  have h0' : v.bv ≠ 0 := fun c => h0 (UScalar.eq_equiv_bv_eq _ _ |>.2 c)
  refine ⟨h0', ?_⟩
  simp only [if_neg h0, hcap, bind_ok] at h
  obtain ⟨r, hr, r', hr', hrel⟩ := derive_relEqA (st := st) s σ slot sl _ y hcr (CapRt.decodeF_encWf _ _) hnc
  rw [hr] at h
  simp only [bind_ok] at h
  cases r with
  | Err e =>
    cases r' with
    | ok _ => exact hrel.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      have ex := core.result.Result.Err.inj (ok_inj_ff h)
      subst ex
      exact ⟨e', run_bind_errorD hr' _, Or.inl hrel⟩
  | Ok c' =>
    cases r' with
    | error _ => exact hrel.elim
    | ok an =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok_std h
      cases r1 with
      | Ok _ =>
        simp only [bind_ok] at h
        exact absurd (ok_inj_ff h) (by simp)
      | Err e =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        have ex := core.result.Result.Err.inj (ok_inj_ff h)
        subst ex
        obtain ⟨e', hs, hrel'⟩ := bufCheck_errA (σ := σ) (x := e) hrel.1 hrel.2.1
          (fun p sz rights dev m e asid va hc => derivedFrameA (st := st) (s := s) (by rw [← hc]; exact hr)) hr1
        refine ⟨e', ?_, hrel'⟩
        rw [run_bind_okD hr']
        exact run_bind_errorD hs _

theorem tcbBuf.decErrA (hA : ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hAr : TcbArgsA st s ctx argsU) (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (hnc : ∀ y ys, excaps = y :: ys → isUtA (capA st s (exAtA ctx.extra 0)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 0) y.2)
    (target : Fl4SpecA64.Cap) (slot : Fl4SpecA64.CslotPtr)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetIPCBuffer t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeSetIpcBuffer (Z := Unit) (argsU.map UScalar.bv) target slot excaps) := by
  obtain ⟨hlen, hargs⟩ := hAr
  rw [tcbSetIPCBuffer_programA hst] at h
  unfold tcb.decode_set_ipc_buffer tcb.extra_with_length at h
  have he := tcbExtra_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq] at he
  simp only [he, bind_ok] at h
  have trunc : x = .Sys .TruncatedMessage → argsU = [] ∨ excaps = [] →
      DecEA σ x (decodeSetIpcBuffer (Z := Unit) (argsU.map UScalar.bv) target slot excaps) := by
    intro hx hc
    refine ⟨.truncatedMessage, ?_, Or.inl (by rw [hx]; exact trivial)⟩
    unfold decodeSetIpcBuffer
    by_cases hz : argsU = []
    · subst hz
      exact run_bind_errorD (run_throwErrorD _ σ) _
    have hz' : (argsU.map UScalar.bv).length ≠ 0 := by simpa using hz
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length = 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg hz']
    rw [run_bind_okD (a := ()) (s' := σ) rfl]
    rcases hc with hc | hc
    · exact absurd hc hz
    subst hc
    exact run_bind_errorD (run_throwErrorD _ σ) _
  match excaps, hX, he, hnc, trunc with
  | [], _, _, _, trunc =>
    simp only [List.length_nil, Nat.lt_irrefl, UScalar.ofNatCore_val_eq, ite_false, error.truncated, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    exact trunc (tcbErr_injA h) (Or.inr rfl)
  | (c, src) :: ys, hX, _, hnc, trunc =>
    simp only [List.length_cons, UScalar.ofNatCore_val_eq, Nat.zero_lt_succ, ite_true] at h
    by_cases h1 : ctx.length >= 1#u64
    swap
    · simp only [if_neg h1, error.truncated, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      refine trunc (tcbErr_injA h) (Or.inl (List.eq_nil_of_length_eq_zero ?_))
      rw [← hlen]; scalar_tac
    simp only [if_pos h1, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    have hl : 0 < argsU.length := by rw [← hlen]; scalar_tac
    obtain ⟨v, rest, hv⟩ : ∃ v rest, argsU = v :: rest := by
      match argsU, hl with
      | v :: rest, _ => exact ⟨v, rest, rfl⟩
    have hf := hargs 0#u64 v (by simp [hv])
    simp only [hf, bind_ok] at h
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    obtain ⟨r, hr, h⟩ := bind_eq_ok_std h
    cases r with
    | Ok sel =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
      have K := tcb.thread_control_caps.preA (st := st) (ar := ar) hA s1 a t ctx.slot (capability.Cap.Null, 0#u64)
        (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64) v sel
        tcb.UPDATE_IPC_BUFFER
      rw [h, WP.spec_ok] at K
      exact (hne (K x rfl)).elim
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, bind_ok] at h
      have ex := tcbErr_injA h
      subst ex
      obtain ⟨h0, e', hrun, hrel⟩ := bufDerive.decErrA (σ := σ) (x := x) (y := c) (sl := src) hcr
        (hnc _ _ rfl) hr
      refine ⟨e', ?_, hrel⟩
      subst hv
      unfold decodeSetIpcBuffer
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (((v :: rest).map UScalar.bv).length = 0)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
      rw [run_bind_okD (a := ()) (s' := σ) rfl]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (((c, src) :: ys).length = 0)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
      rw [run_bind_okD (a := ()) (s' := σ) rfl]
      rw [run_bind_okD (a := v.bv) (s' := σ) rfl]
      rw [run_bind_okD (a := (c, src)) (s' := σ) rfl]
      dsimp only
      rw [if_neg h0]
      exact run_bind_errorD hrun _

end

end

end Fl4ProofsA64.P3.ReplyErr
