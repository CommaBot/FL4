/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **`derive_roots` of an accepted SetSpace / Configure, with its values**: the twin of
`deriveRoots_relA` whose `Ok` conclusion names the spec's two derived caps (`CapEqA` to FL4's) and the invocation the root
decode returns (`deriveRoots_relA` hides them in an existential). New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbRootsCoreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {σ : Fl4SpecA64.State Unit} {th : TypedHeapA}

theorem deriveRoots_valA {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) {t : U64}
    (ht : th t = some .tcb) {cdata vdata : U64} {cs vs : obj.Slot} {sl slot : Fl4SpecA64.CslotPtr}
    {sl1 : Fl4SpecA64.CslotPtr} {y y1 : Fl4SpecA64.Cap} {rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    {args : List Fl4SpecA64.Data} (hcr : CapRelA (capA st s cs) y) (hcr1 : CapRelA (capA st s vs) y1)
    (hnc : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs sl)
    (hnc1 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs sl1)
    (P : Fl4SpecA64.Cap → Bool)
    (hP : ∀ c z, tcb.derive_with_data st s vs vdata = ok (.Ok c) → CapWfA c → CapEqA c z →
      (deriveCap (Z := Unit) sl1 ((if vdata.bv = 0 then id else updateCapData false vdata.bv) y1)).run σ =
        ({(.ok z, σ)}, False) → vspace.is_valid_vtable_root c = ok (P z))
    {c v : capability.Cap}
    (h : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (c, v))) :
    ∃ zc zv, CapEqA c zc ∧ CapEqA v zv ∧ (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ =
      ({(.ok (.threadControlCaps (specPtr t) slot none none (some (zc, sl)) (some (zv, sl1)) none), σ)}, False) := by
  have hA0 : AbsSlotA th (specPtr t, tcbCnodeIndex 0) := ⟨t, rfl, Or.inr ⟨ht, 0, by decide, rfl⟩⟩
  have hA1 : AbsSlotA th (specPtr t, tcbCnodeIndex 1) := ⟨t, rfl, Or.inr ⟨ht, 1, by decide, rfl⟩⟩
  obtain ⟨b0, hb0, hs0⟩ := slotLongRun_relA F hA0
  obtain ⟨b1, hb1, hs1⟩ := slotLongRun_relA F hA1
  rw [cslot0A] at hb0
  have hr0 : (NonDetE.liftE (ε := SyscallError) <| NonDet.liftM not <|
      slotCapLongRunningDelete (Z := Unit) (getTcbCtablePtr (specPtr t))).run σ = ({(.ok (!b0), σ)}, False) :=
    run_liftE_stD (by
      show (slotCapLongRunningDelete (Z := Unit) (specPtr t, tcbCnodeIndex 0) >>= fun x => pure (!x)) σ = _
      rw [nd_bind_singleA hs0]; rfl)
  have hr1 : (NonDetE.liftE (ε := SyscallError) <| NonDet.liftM not <|
      slotCapLongRunningDelete (Z := Unit) (getTcbVtablePtr (specPtr t))).run σ = ({(.ok (!b1), σ)}, False) :=
    run_liftE_stD (by
      show (slotCapLongRunningDelete (Z := Unit) (specPtr t, tcbCnodeIndex 1) >>= fun x => pure (!x)) σ = _
      rw [nd_bind_singleA hs1]; rfl)
  have hskip : NonDetE.whenE (σ := Fl4SpecA64.State Unit)
      ((cdata.bv :: vdata.bv :: args).length < 2 ∨ ((y, sl) :: (y1, sl1) :: rest).length < 2)
      (NonDetE.throwError SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have head : ∀ (g : Bool → Bool → SEMonad Unit TcbInvocation) (R),
      (g (!b0) (!b1)).run σ = R →
      (NonDetE.whenE ((cdata.bv :: vdata.bv :: args).length < 2 ∨ ((y, sl) :: (y1, sl1) :: rest).length < 2)
          (NonDetE.throwError SyscallError.truncatedMessage) >>= fun _ =>
        NonDetE.liftE (NonDet.liftM not (slotCapLongRunningDelete (getTcbCtablePtr (specPtr t)))) >>= fun a =>
        NonDetE.liftE (NonDet.liftM not (slotCapLongRunningDelete (getTcbVtablePtr (specPtr t)))) >>= fun b =>
        g a b).run σ = R := by
    intro g R hg
    rw [hskip, run_bind_okD (a := ()) (s' := σ) rfl, run_bind_okD hr0, run_bind_okD hr1]
    exact hg
  have ill : ∀ x : error.Exc, x = .Sys .IllegalOperation → VsErrRelA x .illegalOperation :=
    fun x hx => Or.inl (by rw [hx]; exact trivial)
  unfold tcb.derive_roots at h
  rw [tcb_slot0A, bind_ok, hb0, bind_ok] at h
  unfold cvProg
  simp only [show objRefOf (.threadCap (specPtr t)) = specPtr t from rfl]
  cases b0 with
  | true =>
    simp only [ite_true, error.illegal] at h
    cases ok_inj_ff h
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  rw [tcb_slot1A, bind_ok, hb1, bind_ok] at h
  cases b1 with
  | true =>
    simp only [ite_true, error.illegal] at h
    cases ok_inj_ff h
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  have hgo : NonDetE.unlessE (σ := Fl4SpecA64.State Unit) ((!false) = true ∧ (!false) = true)
      (NonDetE.throwError SyscallError.illegalOperation) = pure () := if_pos (by simp)
  obtain ⟨rc, rc', hrc, hsc, hrelc⟩ := deriveData_relA (σ := σ) (sl := sl) cdata hcr hnc
  obtain ⟨rv, rv', hrv, hsv, hrelv⟩ := deriveData_relA (σ := σ) (sl := sl1) vdata hcr1 hnc1
  rw [hrc, bind_ok] at h
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
  cases rc with
  | Err e =>
    cases rc' with
    | ok _ => exact hrelc.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      cases ok_inj_ff h
  | Ok cc =>
  cases rc' with
  | error _ => exact hrelc.elim
  | ok zc =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [isCnode_relA hrelc.1 hrelc.2, bind_ok] at h
  cases hcn : isCnodeCap zc with
  | false =>
    simp only [hcn, Bool.false_eq_true, ite_false, error.illegal] at h
    cases ok_inj_ff h
  | true =>
  simp only [hcn, ite_true] at h
  have hgc : NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (isCnodeCap zc = true)
      (NonDetE.throwError SyscallError.illegalOperation) = pure () := if_pos hcn
  rw [hrv, bind_ok] at h
  cases rv with
  | Err e =>
    cases rv' with
    | ok _ => exact hrelv.elim
    | error e' =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      cases ok_inj_ff h
  | Ok vc =>
  cases rv' with
  | error _ => exact hrelv.elim
  | ok zv =>
  simp only [bind_ok] at h
  rw [hP vc zv hrv hrelv.1 hrelv.2 hsv, bind_ok] at h
  cases hv : P zv with
  | false =>
    simp only [hv, Bool.false_eq_true, ite_false, error.illegal] at h
    cases ok_inj_ff h
  | true =>
    simp only [hv, ite_true] at h
    have e := core.result.Result.Ok.inj (ok_inj_ff h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨zc, zv, hrelc.2, hrelv.2, head _ _ ?_⟩
    rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zc) (s' := σ) hsc _).trans ?_
    rw [hgc, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zv) (s' := σ) hsv _).trans ?_
    rw [show NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (P zv = true)
      (NonDetE.throwError SyscallError.illegalOperation) = pure () from if_pos hv,
      run_bind_okD (a := ()) (s' := σ) rfl]
    rfl

end

end

end Fl4ProofsA64.P3.ReplyErr
