/-
P3 (aarch64, A64-P3 Lift 1b, part C3): **`derive_roots` against the spec's CSpace / VSpace root decode** (shared by
SetSpace and Configure).

* `slotLongRun_relA`: `slot_cap_long_running_delete` is `slotCapLongRunningDelete`.
* `deriveData_relA`: `derive_with_data` is `deriveCap` of the updated cap.
* `cvProg P`: the spec's root decode with VTable root predicate `P` (`decodeCvSpace`, `fl4DecodeCvSpace`).
* `deriveRoots_relA`: `derive_roots`' outcome against `cvProg`.

`F` the finality state facts; `hnc`: `ensure_no_children` at an untyped source. New module (the shared part of `Stage3DecErrTcbRootsA`, split off so that the InvSpec group can use it without importing the decode-error chain; `Stage3DecErrTcbRootsA` re-exports it).
-/
import Fl4ProofsA64.P3.IpcXferDeriveA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.TcbInvokeRootsA
import Fl4ProofsA64.P3.CnodeDelDefA
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {s : S} {σ : Fl4SpecA64.State Unit} {th : TypedHeapA}

theorem tcb_slot1A (t : U64) :
    obj.Tcb.slot t layout.tcb.SLOT_VTABLE = ok (cslotAddrA (specPtr t, tcbCnodeIndex 1)) := by
  have e : cslotAddrA (specPtr t, tcbCnodeIndex 1) = ⟨t.bv + 1#64 * 32#64⟩ := by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 1 (by omega), slotAddrA_sp]
  rw [e]
  unfold obj.Tcb.slot
  simp only [lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  have hv : (⟨t.bv + 1#64 * 32#64⟩ : U64).val = (t.val + 32) % 2 ^ 64 := by
    show (t.bv + 1#64 * 32#64).toNat = _
    rw [BitVec.toNat_add]; rfl
  rw [hv]
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, layout.tcb.SLOT_VTABLE, U64.size_def,
    U64.numBits]

theorem cslot0A (t : U64) : cslotAddrA (specPtr t, tcbCnodeIndex 0) = t := by
  unfold cslotAddrA
  rw [ofBl_tcbIdx 0 (by omega), slotAddrA_sp]
  apply UScalar.eq_of_val_eq; simp

theorem slotLongRun_relA {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) {sl : Fl4SpecA64.CslotPtr}
    (hsl : AbsSlotA th sl) :
    ∃ b, cdt.slot_cap_long_running_delete st s (cslotAddrA sl) = ok b ∧
      slotCapLongRunningDelete (Z := Unit) sl σ = ({(b, σ)}, False) := by
  obtain ⟨ac, hg, hace⟩ := getCapOne_eqA F.rel hsl
  obtain ⟨c, hc⟩ : ∃ c, capA st s (cslotAddrA sl) = c := ⟨_, rfl⟩
  rw [hc] at hace
  have hwf : CapWfA c := hc ▸ F.wf (F.sub _ (hsl.isSlot F.place))
  unfold cdt.slot_cap_long_running_delete slotCapLongRunningDelete
  simp only [capA_eq, hc, bind_ok]
  rw [nd_bind_singleA hg]
  by_cases hcn : c = .Null
  · subst hcn
    have hacn : ac = Fl4SpecA64.Cap.nullCap := (hace.eq_abs fun _ _ _ e => by cases e).symm
    subst hacn
    exact ⟨false, by simp only [cap_is_null_nullA, bind_ok, ↓reduceIte], rfl⟩
  have hcan : ac ≠ .nullCap := hace.ne_null hcn hwf
  rw [cap_is_null_neA hcn]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hspec : ∀ (b : Bool), (decide (isFinalCap' ac σ) && longRunningDelete ac) = b →
      (isFinalCap ac >>= fun final => (pure (final && longRunningDelete ac) : SMonad Unit Bool)) σ =
        ({(b, σ)}, False) := by
    intro b hb
    subst hb
    unfold isFinalCap
    rw [nd_bind_singleA (a := decide (isFinalCap' ac σ)) (by rfl)]
    rfl
  by_cases hk : (∃ p r gs g, c = .CNode p r gs g) ∨ (∃ p, c = .Thread p) ∨ (∃ p t n, c = .Zombie p t n)
  · have hN : NeedsFinCA c := by
      rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
    obtain ⟨⟨b, hb, e⟩, -⟩ := finalHypA th OS G s σ sl c F hsl hc hN
    have hld : longRunningDelete ac = true := by
      have ha : ac = absCapA c := (hace.eq_abs (by
        intro p asid va e; subst e
        rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h)).symm
      rw [ha]
      rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    refine ⟨b, ?_, hspec b ?_⟩
    · rw [hb]
      simp only [bind_ok]
      cases b
      · rfl
      · rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    · rw [hld, Bool.and_true]
      have := e.trans (isFinalCap'_eqA hace σ).symm
      cases b <;> simp_all
  · obtain ⟨b, hb, -⟩ := spec_existsA (P0.cdt.is_final_capability_with_cap.p0 st s (cslotAddrA sl) c L.total)
    have hld : longRunningDelete ac = false := by
      rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
      · rw [e]
        cases c
        case CNode => exact absurd (Or.inl ⟨_, _, _, _, rfl⟩) hk
        case Thread => exact absurd (Or.inr (Or.inl ⟨_, rfl⟩)) hk
        case Zombie => exact absurd (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) hk
        case Frame => simp only [absCapA, absFrameE]; split <;> rfl
        all_goals rfl
      · rw [e]; rfl
    refine ⟨false, ?_, hspec false (by rw [hld, Bool.and_false])⟩
    rw [hb]
    simp only [bind_ok]
    cases b
    · rfl
    · cases c
      case CNode => exact absurd (Or.inl ⟨_, _, _, _, rfl⟩) hk
      case Thread => exact absurd (Or.inr (Or.inl ⟨_, rfl⟩)) hk
      case Zombie => exact absurd (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) hk
      all_goals rfl

theorem deriveData_relA {slot : obj.Slot} {sl : Fl4SpecA64.CslotPtr} {y : Fl4SpecA64.Cap} (d : U64)
    (hcr : CapRelA (capA st s slot) y)
    (hnc : isUtA (capA st s slot) = true → NoChildrenRelA (st := st) s σ slot sl) :
    ∃ r r', tcb.derive_with_data st s slot d = ok r ∧
      (deriveCap (Z := Unit) sl ((if d.bv = 0 then id else updateCapData false d.bv) y)).run σ = ({(r', σ)}, False) ∧
      (match r, r' with
        | .Ok c', .ok a => CapWfA c' ∧ CapEqA c' a
        | .Err e, .error e' => SysErrRelA e e'
        | _, _ => False) := by
  have fin : ∀ (c : capability.Cap) (z : Fl4SpecA64.Cap), CapRelA c z → CapRt.EncWf c →
      (isUtA c = true → NoChildrenRelA (st := st) s σ slot sl) →
      ∃ r r', objects.derive_cap st s slot c = ok r ∧ (deriveCap (Z := Unit) sl z).run σ = ({(r', σ)}, False) ∧
        (match r, r' with
          | .Ok c', .ok a => CapWfA c' ∧ CapEqA c' a
          | .Err e, .error e' => SysErrRelA e e'
          | _, _ => False) := by
    intro c z hz he hn
    obtain ⟨r, hr, r', hr', hrel⟩ := derive_relEqA (st := st) s σ slot sl c z hz he hn
    refine ⟨r, r', hr, hr', ?_⟩
    cases r <;> cases r' <;> first | exact ⟨hrel.1, hrel.2.1⟩ | exact hrel
  have hcap := capA_eq (st := st) s slot
  have hew : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  unfold tcb.derive_with_data
  simp only [hcap, bind_ok]
  by_cases hd : d = 0#u64
  · have hd' : d.bv = 0 := by rw [hd]; rfl
    have : (d != 0#u64) = false := by rw [hd]; rfl
    simp only [this, Bool.false_eq_true, ite_false, bind_ok, if_pos hd', id_eq]
    exact fin _ y hcr hew hnc
  have hd' : d.bv ≠ 0 := fun c => hd (UScalar.eq_equiv_bv_eq _ _ |>.2 c)
  have : (d != 0#u64) = true := bne_iff_ne.2 hd
  simp only [this, ite_true, if_neg hd']
  obtain ⟨c2, hu, hw2, ha2, he2, -, -, hs2⟩ := update_relA false d _ hcr.1 hew
  rw [hu]
  simp only [bind_ok]
  have hut : isUtA c2 = true → isUtA (capA st s slot) = true := by
    intro h
    obtain ⟨p, b, i, e, hc2⟩ := isUtA_ut h
    have hs := hs2 (by rw [hc2]; exact fun c => by cases c)
    rw [hc2] at hs
    revert hs
    cases capA st s slot <;> simp [shapeA, isUtA]
  have h2 : CapRelA c2 (updateCapData false d.bv y) := by
    refine ⟨hw2, ?_⟩
    by_cases hpt : ∃ p asid va, capA st s slot = .PageTable p true asid va
    · obtain ⟨p, asid, va, e⟩ := hpt
      have hq := hcr.2
      rw [e] at hq hu
      have hc2 : c2 = .PageTable p true asid va := (ok_inj_ff hu).symm
      obtain ⟨asid', va', hy, -, -⟩ := CapEqA.pt_mapped_iff.mp hq
      have : updateCapData false d.bv y = y := by rw [hy]; rfl
      rw [this, hc2]
      exact hq
    · have hab : absCapA (capA st s slot) = y := by
        have hq := hcr.2
        unfold CapEqA at hq
        split at hq
        · exact absurd ⟨_, _, _, by assumption⟩ hpt
        · exact hq
      exact CapEqA.of_abs (by rw [ha2, hab])
  exact fin c2 _ h2 he2 (fun h => hnc (hut h))

/-- The spec's CSpace / VSpace root decode, with VTable root predicate `P`. -/
def cvProg (P : Fl4SpecA64.Cap → Bool) (args : List Fl4SpecA64.Data) (cap : Fl4SpecA64.Cap)
    (slot : Fl4SpecA64.CslotPtr) (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    SEMonad Unit TcbInvocation := do
  NonDetE.whenE (args.length < 2 ∨ excaps.length < 2) <| NonDetE.throwError .truncatedMessage
  let canChgCr ← NonDetE.liftE <| NonDet.liftM not <| slotCapLongRunningDelete (getTcbCtablePtr (objRefOf cap))
  let canChgVr ← NonDetE.liftE <| NonDet.liftM not <| slotCapLongRunningDelete (getTcbVtablePtr (objRefOf cap))
  NonDetE.unlessE (canChgCr ∧ canChgVr) <| NonDetE.throwError .illegalOperation
  let croot ← deriveCap (the excaps[0]?).2
    ((if the args[0]? = 0 then id else updateCapData false (the args[0]?)) (the excaps[0]?).1)
  NonDetE.unlessE (isCnodeCap croot) <| NonDetE.throwError .illegalOperation
  let vroot ← deriveCap (the excaps[1]?).2
    ((if the args[1]? = 0 then id else updateCapData false (the args[1]?)) (the excaps[1]?).1)
  NonDetE.unlessE (P vroot) <| NonDetE.throwError .illegalOperation
  NonDetE.returnOk <| .threadControlCaps (objRefOf cap) slot none none
    (some (croot, (the excaps[0]?).2)) (some (vroot, (the excaps[1]?).2)) none

theorem isCnode_relA {c : capability.Cap} {y : Fl4SpecA64.Cap} (hw : CapWfA c) (h : CapEqA c y) :
    tcb.is_cnode c = ok (isCnodeCap y) := by
  rcases h.eq_or_pt with e | ⟨_, _, _, e⟩
  · subst e
    cases c <;> first | rfl | exact hw.elim | skip
  · have : ∃ p a v, c = .PageTable p true a v := by
      unfold CapEqA at h
      split at h
      · exact ⟨_, _, _, rfl⟩
      · rw [e] at h
        cases c with
        | PageTable p m asid va =>
          cases m with
          | false => simp [absCapA, mapDataA] at h
          | true => exact ⟨_, _, _, rfl⟩
        | Frame =>
          simp only [absCapA, absFrameE] at h
          split at h <;> cases h
        | _ => simp [absCapA] at h
    obtain ⟨p, a, v, rfl⟩ := this
    rw [e]; rfl

theorem deriveRoots_relA {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) {t : U64}
    (ht : th t = some .tcb) {cdata vdata : U64} {cs vs : obj.Slot} {sl slot : Fl4SpecA64.CslotPtr}
    {sl1 : Fl4SpecA64.CslotPtr} {y y1 : Fl4SpecA64.Cap} {rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    {args : List Fl4SpecA64.Data} (hcr : CapRelA (capA st s cs) y) (hcr1 : CapRelA (capA st s vs) y1)
    (hnc : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs sl)
    (hnc1 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs sl1)
    (P : Fl4SpecA64.Cap → Bool)
    (hP : ∀ c z, tcb.derive_with_data st s vs vdata = ok (.Ok c) → CapWfA c → CapEqA c z →
      (deriveCap (Z := Unit) sl1 ((if vdata.bv = 0 then id else updateCapData false vdata.bv) y1)).run σ =
        ({(.ok z, σ)}, False) → vspace.is_valid_vtable_root c = ok (P z))
    {r : core.result.Result (capability.Cap × capability.Cap) error.Exc}
    (h : tcb.derive_roots st s t cdata vdata cs vs = ok r) :
    match r with
    | .Ok _ => ∃ v, (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ = ({(.ok v, σ)}, False)
    | .Err x => ∃ e', (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e' := by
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
    have := ok_inj_ff h
    subst this
    refine ⟨_, head _ _ ?_, ill _ rfl⟩
    exact unlessE_neg_runX (by simp) _ _ σ
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  rw [tcb_slot1A, bind_ok, hb1, bind_ok] at h
  cases b1 with
  | true =>
    simp only [ite_true, error.illegal] at h
    have := ok_inj_ff h
    subst this
    refine ⟨_, head _ _ ?_, ill _ rfl⟩
    exact unlessE_neg_runX (by simp) _ _ σ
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
      have := ok_inj_ff h
      subst this
      refine ⟨e', head _ _ ?_, Or.inl hrelc⟩
      rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
      exact run_bind_errorD hsc _
  | Ok cc =>
  cases rc' with
  | error _ => exact hrelc.elim
  | ok zc =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [isCnode_relA hrelc.1 hrelc.2, bind_ok] at h
  cases hcn : isCnodeCap zc with
  | false =>
    simp only [hcn, Bool.false_eq_true, ite_false, error.illegal] at h
    have := ok_inj_ff h
    subst this
    refine ⟨_, head _ _ ?_, ill _ rfl⟩
    rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zc) (s' := σ) hsc _).trans ?_
    exact unlessE_neg_runX (by simp [hcn]) _ _ σ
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
      have := ok_inj_ff h
      subst this
      refine ⟨e', head _ _ ?_, Or.inl hrelv⟩
      rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
      refine (run_bind_okD (a := zc) (s' := σ) hsc _).trans ?_
      rw [hgc, run_bind_okD (a := ()) (s' := σ) rfl]
      exact run_bind_errorD hsv _
  | Ok vc =>
  cases rv' with
  | error _ => exact hrelv.elim
  | ok zv =>
  simp only [bind_ok] at h
  rw [hP vc zv hrv hrelv.1 hrelv.2 hsv, bind_ok] at h
  cases hv : P zv with
  | false =>
    simp only [hv, Bool.false_eq_true, ite_false, error.illegal] at h
    have := ok_inj_ff h
    subst this
    refine ⟨_, head _ _ ?_, ill _ rfl⟩
    rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zc) (s' := σ) hsc _).trans ?_
    rw [hgc, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zv) (s' := σ) hsv _).trans ?_
    exact unlessE_neg_runX (by simp [hv]) _ _ σ
  | true =>
    simp only [hv, ite_true] at h
    have := ok_inj_ff h
    subst this
    refine ⟨.threadControlCaps (specPtr t) slot none none (some (zc, sl)) (some (zv, sl1)) none, head _ _ ?_⟩
    rw [hgo, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zc) (s' := σ) hsc _).trans ?_
    rw [hgc, run_bind_okD (a := ()) (s' := σ) rfl]
    refine (run_bind_okD (a := zv) (s' := σ) hsv _).trans ?_
    rw [show NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (P zv = true)
      (NonDetE.throwError SyscallError.illegalOperation) = pure () from if_pos hv,
      run_bind_okD (a := ()) (s' := σ) rfl]
    rfl


theorem decodeCvSpace_progA (args : List Fl4SpecA64.Data) (cap : Fl4SpecA64.Cap) (slot : Fl4SpecA64.CslotPtr)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    decodeCvSpace (Z := Unit) args cap slot excaps = cvProg isValidVtableRoot args cap slot excaps := by
  unfold decodeCvSpace cvProg
  simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]

theorem fl4CvSpace_progA (args : List Fl4SpecA64.Data) (cap : Fl4SpecA64.Cap) (slot : Fl4SpecA64.CslotPtr)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    fl4DecodeCvSpace (Z := Unit) args cap slot excaps =
      cvProg (fun v => isValidVtableRoot v || fl4MappedStage2Root v) args cap slot excaps := by
  have hor : ∀ (a b : Bool) (m : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError Unit),
      Fl4Spec.NonDetE.unlessE (a = true ∨ b = true) m = Fl4Spec.NonDetE.unlessE ((a || b) = true) m := by
    intro a b m
    cases a <;> cases b <;> rfl
  unfold fl4DecodeCvSpace cvProg
  simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hor]
  try rfl

/-- A derived updated cap is a mapped Stage-2 root only if the source cap is. -/
theorem stage2_deriveA {σ : Fl4SpecA64.State Unit} {sl : Fl4SpecA64.CslotPtr} {d : Fl4SpecA64.Data}
    {y z : Fl4SpecA64.Cap}
    (h : (deriveCap (Z := Unit) sl ((if d = 0 then id else updateCapData false d) y)).run σ = ({(.ok z, σ)}, False))
    (hz : fl4MappedStage2Root z = true) : fl4MappedStage2Root y = true := by
  obtain ⟨p, a, rfl⟩ : ∃ p a, z = .archObjectCap (.ext (.stage2VSpaceCap p (some a))) := by
    cases z with
    | archObjectCap c =>
      cases c with
      | ext e =>
        cases e with
        | stage2VSpaceCap p m =>
          cases m with
          | none => cases hz
          | some a => exact ⟨p, a, rfl⟩
        | _ => cases hz
      | _ => cases hz
    | _ => cases hz
  have key : ∀ w : Fl4SpecA64.Cap,
      (deriveCap (Z := Unit) sl w).run σ =
        ({(.ok (.archObjectCap (.ext (.stage2VSpaceCap p (some a)))), σ)}, False) →
      w = .archObjectCap (.ext (.stage2VSpaceCap p (some a))) := by
    intro w hw
    cases w with
    | untypedCap =>
      simp only [deriveCap] at hw
      rw [ExceptT.run_bind, nd_bind_singleA (ensureNoChildren_runA σ sl)] at hw
      by_cases hc : ∃ x, σ.cdt x = some sl
      · simp only [hc, ↓reduceIte] at hw
        exact (run_single_errA hw).elim
      · simp only [hc, ↓reduceIte] at hw
        exact absurd (run_single_okA hw) (by simp)
    | zombie => exact absurd (run_single_okA hw) (by simp)
    | irqControlCap => exact absurd (run_single_okA hw) (by simp)
    | archObjectCap c =>
      cases c with
      | pageTableCap r t m =>
        cases m
        · exact (run_single_errA hw).elim
        · exact absurd (run_single_okA hw) (by simp)
      | frameCap => exact absurd (run_single_okA hw) (by simp)
      | ext e =>
        cases e with
        | stage2VSpaceCap q m =>
          cases m
          · exact (run_single_errA hw).elim
          · exact (run_single_okA hw)
        | highVSpaceCap q m =>
          cases m
          · exact (run_single_errA hw).elim
          · exact absurd (run_single_okA hw) (by simp)
        | _ => exact absurd (run_single_okA hw) (by simp)
      | _ => exact absurd (run_single_okA hw) (by simp)
    | _ => exact absurd (run_single_okA hw) (by simp)
  have hw := key _ h
  by_cases hd : d = 0
  · rw [if_pos hd] at hw
    simp only [id_eq] at hw
    rw [hw]; rfl
  rw [if_neg hd] at hw
  revert hw
  cases y with
  | endpointCap =>
    simp only [updateCapData, isEpCap, ite_true]
    split <;> simp [badgeUpdate]
  | notificationCap =>
    simp only [updateCapData, isEpCap, isNtfnCap, Bool.false_eq_true, ite_false, ite_true]
    split <;> simp [badgeUpdate]
  | cnodeCap =>
    simp only [updateCapData, isEpCap, isNtfnCap, isCnodeCap, Bool.false_eq_true, ite_false, ite_true]
    split <;> simp
  | archObjectCap c =>
    simp only [updateCapData, isEpCap, isNtfnCap, isCnodeCap, isArchCap, Bool.false_eq_true, ite_false, ite_true,
      archUpdateCapData, Fl4SpecA64.Cap.theArchCap]
    split
    · split <;> simp
    · intro hw; rw [hw]; rfl
  | _ => simp [updateCapData, isEpCap, isNtfnCap, isCnodeCap, isArchCap]

/-- The VTable predicate of the Ext decode is FL4's. -/
theorem vtP_extA {c : capability.Cap} {z : Fl4SpecA64.Cap} (hw : CapWfA c) (he : CapEqA c z) :
    vspace.is_valid_vtable_root c = ok (isValidVtableRoot z || fl4MappedStage2Root z) := by
  rw [tcbVtableRoot_eqA c hw]
  rcases he.eq_or_pt with e | ⟨_, _, _, e⟩
  · rw [e]
  · have : ∃ p a v, c = .PageTable p true a v := by
      unfold CapEqA at he
      split at he
      · exact ⟨_, _, _, rfl⟩
      · rw [e] at he
        cases c with
        | PageTable p m asid va =>
          cases m with
          | false => simp [absCapA, mapDataA] at he
          | true => exact ⟨_, _, _, rfl⟩
        | Frame =>
          simp only [absCapA, absFrameE] at he
          split at he <;> cases he
        | _ => simp [absCapA] at he
    obtain ⟨p, a, v, rfl⟩ := this
    obtain ⟨_, _, hz, -, -⟩ := CapEqA.pt_mapped_iff.mp he
    rw [hz]; rfl

end

end

end Fl4ProofsA64.P3.ReplyErr
