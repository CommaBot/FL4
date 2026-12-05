/-
P3 (aarch64, A64-P3 Lift 1b, part C3): **decoder errors of SetSpace and Configure**. Every FL4 `Err` other than
`Preempted` precedes the caller's Restart.

* `ipcDec_errA`, `ipcDec_okA`: `derive_for_buffer` against `decodeSetIpcBuffer` of the buffer argument.
* `tcbSpace.decErrA`, `tcbConfig.decErrA`: the l4v decode, or the Stage-2 root branch of the Ext decode.

P0 `ArchTotal`. [S] `hst`. `F` the finality state facts; `hnc`: `ensure_no_children` at an untyped extra cap.
New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbRootsA
import Fl4ProofsA64.P3.Stage3DecErrTcbAuthA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4Spec Fl4SpecA64 Classical

noncomputable section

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

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {th : TypedHeapA} {kb : U64} {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {argsU : List U64}

theorem ipcDec_errA {v : U64} {y cap : Fl4SpecA64.Cap} {sl slot : Fl4SpecA64.CslotPtr} {bs : obj.Slot}
    (hcr : CapRelA (capA st s bs) y)
    (hnc : isUtA (capA st s bs) = true → NoChildrenRelA (st := st) s σ bs sl)
    (h : tcb.derive_for_buffer st s v bs = ok (.Err x)) :
    ∃ e', (decodeSetIpcBuffer (Z := Unit) [v.bv] cap slot [(y, sl)]).run σ = ({(.error e', σ)}, False) ∧
      VsErrRelA x e' := by
  obtain ⟨h0, e', hrun, hrel⟩ := bufDerive.decErrA (σ := σ) (x := x) (y := y) (sl := sl) hcr hnc h
  refine ⟨e', ?_, hrel⟩
  unfold decodeSetIpcBuffer
  rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ([v.bv].length = 0)
    (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
  rw [run_bind_okD (a := ()) (s' := σ) rfl]
  rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ([(y, sl)].length = 0)
    (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
  rw [run_bind_okD (a := ()) (s' := σ) rfl]
  rw [run_bind_okD (a := v.bv) (s' := σ) rfl]
  rw [run_bind_okD (a := (y, sl)) (s' := σ) rfl]
  dsimp only
  rw [if_neg h0]
  exact run_bind_errorD hrun _

theorem ipcDec_okA {v : U64} {y cap : Fl4SpecA64.Cap} {sl slot : Fl4SpecA64.CslotPtr} {bs : obj.Slot}
    {sel : capability.Cap × obj.Slot} (hcr : CapRelA (capA st s bs) y)
    (hnc : isUtA (capA st s bs) = true → NoChildrenRelA (st := st) s σ bs sl)
    (h : tcb.derive_for_buffer st s v bs = ok (.Ok sel)) :
    ∃ i, (decodeSetIpcBuffer (Z := Unit) [v.bv] cap slot [(y, sl)]).run σ = ({(.ok i, σ)}, False) := by
  have run : ∀ nb, ((if v.bv = 0 then Fl4Spec.NonDetE.returnOk none
        else do
          let bufferCap ← deriveCap (Z := Unit) sl y
          checkValidIpcBuffer v.bv bufferCap
          Fl4Spec.NonDetE.returnOk (some (bufferCap, sl))) :
        SEMonad Unit (Option (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))).run σ = ({(.ok nb, σ)}, False) →
      ∃ i, (decodeSetIpcBuffer (Z := Unit) [v.bv] cap slot [(y, sl)]).run σ = ({(.ok i, σ)}, False) := by
    intro nb hnb
    refine ⟨.threadControlCaps (objRefOf cap) slot none none none none (some (v.bv, nb)), ?_⟩
    unfold decodeSetIpcBuffer
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ([v.bv].length = 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
    rw [run_bind_okD (a := ()) (s' := σ) rfl]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ([(y, sl)].length = 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp)]
    rw [run_bind_okD (a := ()) (s' := σ) rfl]
    rw [run_bind_okD (a := v.bv) (s' := σ) rfl]
    rw [run_bind_okD (a := (y, sl)) (s' := σ) rfl]
    dsimp only
    rw [run_bind_okD hnb]
    rfl
  by_cases h0 : v = 0#u64
  · have h0' : v.bv = 0 := by rw [h0]; rfl
    exact run none (by rw [if_pos h0']; rfl)
  have h0' : v.bv ≠ 0 := fun c => h0 (UScalar.eq_equiv_bv_eq _ _ |>.2 c)
  unfold tcb.derive_for_buffer at h
  simp only [if_neg h0, capA_eq, bind_ok] at h
  obtain ⟨r, hr, r', hr', hrel⟩ := derive_relEqA (st := st) s σ bs sl _ y hcr (CapRt.decodeF_encWf _ _) hnc
  rw [hr, bind_ok] at h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    exact absurd (ok_inj_ff h) (by simp)
  | Ok c' =>
    cases r' with
    | error _ => exact hrel.elim
    | ok an =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok_std h
      cases r1 with
      | Err e =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact absurd (ok_inj_ff h) (by simp)
      | Ok u =>
        obtain ⟨p, sz, rights, dev, m, e, asid, va, rfl⟩ :
            ∃ p sz rights dev m e asid va, c' = .Frame p sz rights dev m e asid va := by
          cases c'
          case Frame => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
          all_goals
            unfold vspace.check_valid_ipc_buffer at hr1
            simp only [error.illegal] at hr1
            exact absurd (ok_inj_ff hr1) (by simp)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := derivedFrameA (st := st) hr
        have hy : an = absCapA (.Frame p sz rights dev false false 0#u64 0#u64) := by
          have he := hrel.2.1
          unfold CapEqA at he
          exact he.symm
        rw [tcbBufferCheck_nativeA] at hr1
        have hr1 := ok_inj_ff hr1
        have hck : (checkValidIpcBuffer (Z := Unit) v.bv an).run σ = ({(.ok (), σ)}, False) := by
          rw [hy, tcbBufferCheck_specA]
          cases dev
          · simp only [Bool.false_eq_true, ite_false] at hr1 ⊢
            by_cases ha : isAligned v.bv msgAlignBits
            · rw [if_pos ha]
            · rw [if_neg ha] at hr1; exact absurd hr1 (by simp)
          · simp only [ite_true] at hr1; exact absurd hr1 (by simp)
        refine run (some (an, sl)) ?_
        rw [if_neg h0', run_bind_okD hr', run_bind_okD hck]
        rfl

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

/-- `derive_roots` against the root decode the spec runs at the VTable source `y1`. -/
theorem roots_corrA {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) (ht : th t = some .tcb)
    {cdata vdata : U64} {cs vs : obj.Slot} {sl sl1 slot : Fl4SpecA64.CslotPtr} {y y1 : Fl4SpecA64.Cap}
    {rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} (hcr : CapRelA (capA st s cs) y)
    (hcr1 : CapRelA (capA st s vs) y1)
    (hnc : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs sl)
    (hnc1 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs sl1)
    {r : core.result.Result (capability.Cap × capability.Cap) error.Exc}
    (h : tcb.derive_roots st s t cdata vdata cs vs = ok r) (args : List Fl4SpecA64.Data) (P : Fl4SpecA64.Cap → Bool)
    (hP : (P = fun v => isValidVtableRoot v || fl4MappedStage2Root v) ∨
      (P = isValidVtableRoot ∧ fl4MappedStage2Root y1 = false)) :
    match r with
    | .Ok _ => ∃ v, (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ = ({(.ok v, σ)}, False)
    | .Err x => ∃ e', (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e' := by
  refine deriveRoots_relA F ht hcr hcr1 hnc hnc1 P (fun c z _ hw he hd => ?_) h
  rw [vtP_extA hw he]
  rcases hP with rfl | ⟨rfl, hs⟩
  · rfl
  have : fl4MappedStage2Root z = false := by
    cases hz : fl4MappedStage2Root z with
    | false => rfl
    | true => rw [stage2_deriveA hd hz] at hs; exact absurd hs (by simp)
  rw [this, Bool.or_false]

theorem tcbSpace.decErrA (hA : ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hAr : TcbArgsA st s ctx argsU) (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) (ht : th t = some .tcb)
    (hnc : ∀ (i : Nat) (hi : i < excaps.length), isUtA (capA st s (exAtA ctx.extra i)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra i) (excaps[i]).2)
    (slot : Fl4SpecA64.CslotPtr)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetSpace t ctx = ok (.Err x, s', a')) :
    DecEA σ x (fl4DecodeSetSpace (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t)) slot excaps) := by
  obtain ⟨hlen, hargs⟩ := hAr
  rw [tcbSetSpace_programA hst] at h
  unfold tcb.decode_set_space at h
  have he0 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 2#u64
  have he1 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 1#usize (by simp) 2#u64
  have he2 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 2#usize (by simp) 2#u64
  simp only [UScalar.ofNatCore_val_eq] at he0 he1 he2
  by_cases hall : 2 < excaps.length ∧ 2#u64 ≤ ctx.length
  swap
  · have hx : x = .Sys .TruncatedMessage := by
      rw [he0] at h
      by_cases c0 : 0 < excaps.length ∧ 2#u64 ≤ ctx.length
      swap
      · rw [if_neg c0] at h
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c0] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      rw [he1] at h
      by_cases c1 : 1 < excaps.length ∧ 2#u64 ≤ ctx.length
      swap
      · rw [if_neg c1] at h
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c1] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      rw [he2, if_neg hall] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      exact tcbErr_injA h
    have hc : (argsU.map UScalar.bv).length < 2 ∨ excaps.length < 3 := by
      rw [List.length_map, ← hlen]
      by_cases c : 2#u64 ≤ ctx.length
      · exact Or.inr (by
          by_contra hh
          exact hall ⟨by omega, c⟩)
      · exact Or.inl (by scalar_tac)
    refine ⟨.truncatedMessage, ?_, Or.inl (by rw [hx]; exact trivial)⟩
    have hw : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
        ((argsU.map UScalar.bv).length < 2 ∨ excaps.length < 3)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage := if_pos hc
    unfold fl4DecodeSetSpace decodeSetSpace
    split <;> (rw [hw]; exact run_bind_errorD (run_throwErrorD _ σ) _)
  obtain ⟨h3, hl⟩ := hall
  have hl' : 2 ≤ argsU.length := by rw [← hlen]; scalar_tac
  obtain ⟨c, v, rest, rfl⟩ : ∃ c v rest, argsU = c :: v :: rest := by
    match argsU, hl' with
    | c :: v :: rest, _ => exact ⟨c, v, rest, rfl⟩
  obtain ⟨y0, y1, y2, ys, rfl⟩ : ∃ y0 y1 y2 ys, excaps = y0 :: y1 :: y2 :: ys := by
    match excaps, h3 with
    | y0 :: y1 :: y2 :: ys, _ => exact ⟨y0, y1, y2, ys, rfl⟩
  rw [he0, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  rw [he1, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  rw [he2, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  have hc0 := hargs 0#u64 c (by simp)
  have hc1 := hargs 1#u64 v (by simp)
  have cr : ∀ (i : Nat) (hi : i < (y0 :: y1 :: y2 :: ys).length),
      CapRelA (capA st s (exAtA ctx.extra i)) ((y0 :: y1 :: y2 :: ys)[i]).1 := by
    intro i hi
    have := (srcOK_factsA hP (hX.2.1 i hi)).2.2.2.1
    rwa [capAtA_eq (st := st)] at this
  have cr0 : CapRelA (capA st s (exAtA ctx.extra 0)) y0.1 := cr 0 (by simp)
  have cr1 : CapRelA (capA st s (exAtA ctx.extra 1)) y1.1 := cr 1 (by simp)
  have cr2 : CapRelA (capA st s (exAtA ctx.extra 2)) y2.1 := cr 2 (by simp)
  simp only [hc0, hc1, bind_ok] at h
  have hnc0 : isUtA (capA st s (exAtA ctx.extra 0)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 0) y0.2 := hnc 0 (by simp)
  have hnc1 : isUtA (capA st s (exAtA ctx.extra 1)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 1) y1.2 := hnc 1 (by simp)
  have hnc2 : isUtA (capA st s (exAtA ctx.extra 2)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 2) y2.2 := hnc 2 (by simp)
  obtain ⟨r, hr, h⟩ := bind_eq_ok_std h
  have corr := fun P hPr => roots_corrA (σ := σ) (slot := slot) (rest := []) F ht cr1 cr2
    hnc1 hnc2 hr [] P hPr
  have hw : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
      (((c :: v :: rest).map UScalar.bv).length < 2 ∨ (y0 :: y1 :: y2 :: ys).length < 3)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have e1 : ((c :: v :: rest).map UScalar.bv).take 2 = [c.bv, v.bv] := by simp
  have e2 : ((y0 :: y1 :: y2 :: ys).drop 1).take 2 = [(y1.1, y1.2), (y2.1, y2.2)] := by simp
  have e3 : (the (y0 :: y1 :: y2 :: ys)[2]?) = y2 := by simp [the]
  have e4 : (the (y0 :: y1 :: y2 :: ys)[0]?) = y0 := by simp [the]
  cases r with
  | Err e =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    have ex := tcbErr_injA h
    subst ex
    cases hq : fl4MappedStage2Root y2.1 with
    | true =>
      obtain ⟨e', hrun, hrel⟩ := corr _ (Or.inl rfl)
      refine ⟨e', ?_, hrel⟩
      unfold fl4DecodeSetSpace
      rw [if_pos (by rw [e3]; exact hq), hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, fl4CvSpace_progA]
      exact run_bind_errorD hrun _
    | false =>
      obtain ⟨e', hrun, hrel⟩ := corr _ (Or.inr ⟨rfl, hq⟩)
      refine ⟨e', ?_, hrel⟩
      unfold fl4DecodeSetSpace
      rw [if_neg (by rw [e3, hq]; simp)]
      unfold decodeSetSpace
      rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, decodeCvSpace_progA]
      exact run_bind_errorD hrun _
  | Ok val =>
    obtain ⟨ccap, vcap⟩ := val
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, capA_eq] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok_std h
    cases b with
    | true =>
      simp only [ite_true] at h
      obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
      obtain ⟨i, -, h⟩ := bind_eq_ok_std h
      have K := tcb.thread_control_caps.preA (st := st) (ar := ar) hA s1 a t ctx.slot
        (capA st s (exAtA ctx.extra 0), exAtA ctx.extra 0) (capability.Cap.Null, 0#u64)
        (ccap, exAtA ctx.extra 1) (vcap, exAtA ctx.extra 2) 0#u64 (capability.Cap.Null, 0#u64) i
      rw [h, WP.spec_ok] at K
      exact absurd (K x rfl) hne
    | false =>
      simp only [Bool.false_eq_true, ite_false, error.invalid_cap, bind_ok] at h
      have ex := tcbErr_injA h
      have hv : ¬ validFaultHandler y0.1 := by
        rw [validFH_eqA cr0.2, ← tcbValidFaultHandlerA _ cr0.1, hb]
        intro e
        exact Bool.noConfusion (ok_inj_ff e)
      have hfh : (checkHandlerEp (Z := Unit) 1 y0).run σ = ({(.error (.invalidCapability 1), σ)}, False) := by
        unfold checkHandlerEp
        rw [show Fl4Spec.NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (validFaultHandler y0.1)
          (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidCapability 1)) =
          Fl4Spec.NonDetE.throwError (.invalidCapability 1) from if_neg hv]
        exact run_bind_errorD (run_throwErrorD _ σ) _
      refine ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, ex, rfl⟩⟩
      cases hq : fl4MappedStage2Root y2.1 with
      | true =>
        obtain ⟨sp, hrun⟩ := corr _ (Or.inl rfl)
        unfold fl4DecodeSetSpace
        rw [if_pos (by rw [e3]; exact hq), hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, fl4CvSpace_progA,
          run_bind_okD hrun, e4]
        exact run_bind_errorD hfh _
      | false =>
        obtain ⟨sp, hrun⟩ := corr _ (Or.inr ⟨rfl, hq⟩)
        unfold fl4DecodeSetSpace
        rw [if_neg (by rw [e3, hq]; simp)]
        unfold decodeSetSpace
        rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, decodeCvSpace_progA, run_bind_okD hrun, e4,
          run_bind_okD (a := y0) (s' := σ) rfl]
        exact run_bind_errorD hfh _

theorem tcbConfig.decErrA (hA : ArchTotal ar) (hne : x ≠ .Preempted)
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hAr : TcbArgsA st s ctx argsU) (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) (ht : th t = some .tcb)
    (hnc : ∀ (i : Nat) (hi : i < excaps.length), isUtA (capA st s (exAtA ctx.extra i)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra i) (excaps[i]).2)
    (slot : Fl4SpecA64.CslotPtr)
    (h : tcb.decode st ar s a fl4_abi.label.TCBConfigure t ctx = ok (.Err x, s', a')) :
    DecEA σ x (fl4DecodeTcbConfigure (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t)) slot excaps) := by
  obtain ⟨hlen, hargs⟩ := hAr
  rw [tcbConfigure_programA hst] at h
  unfold tcb.decode_configure at h
  have he0 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 3#u64
  have he1 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 1#usize (by simp) 3#u64
  have he2 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 2#usize (by simp) 3#u64
  simp only [UScalar.ofNatCore_val_eq] at he0 he1 he2
  by_cases hall : 2 < excaps.length ∧ 3#u64 ≤ ctx.length
  swap
  · have hx : x = .Sys .TruncatedMessage := by
      rw [he0] at h
      by_cases c0 : 0 < excaps.length ∧ 3#u64 ≤ ctx.length
      swap
      · rw [if_neg c0] at h
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c0] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      rw [he1] at h
      by_cases c1 : 1 < excaps.length ∧ 3#u64 ≤ ctx.length
      swap
      · rw [if_neg c1] at h
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c1] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      rw [he2, if_neg hall] at h
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      exact tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl (by rw [hx]; exact trivial)⟩
    unfold fl4DecodeTcbConfigure decodeTcbConfigure
    by_cases ha : (argsU.map UScalar.bv).length < 3
    · have hw : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 3)
          (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
          Fl4Spec.NonDetE.throwError .truncatedMessage := if_pos ha
      split <;> (rw [hw]; exact run_bind_errorD (run_throwErrorD _ σ) _)
    have hc : excaps.length < 3 := by
      rw [List.length_map, ← hlen] at ha
      by_contra hh
      exact hall ⟨by omega, by scalar_tac⟩
    have hw : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 3)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () := if_neg ha
    have hw' : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (excaps.length < 3)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage := if_pos hc
    split <;> (rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, hw']; exact run_bind_errorD (run_throwErrorD _ σ) _)
  obtain ⟨h3, hl⟩ := hall
  have hl' : 3 ≤ argsU.length := by rw [← hlen]; scalar_tac
  obtain ⟨c, v, b, rest, rfl⟩ : ∃ c v b rest, argsU = c :: v :: b :: rest := by
    match argsU, hl' with
    | c :: v :: b :: rest, _ => exact ⟨c, v, b, rest, rfl⟩
  obtain ⟨y0, y1, y2, ys, rfl⟩ : ∃ y0 y1 y2 ys, excaps = y0 :: y1 :: y2 :: ys := by
    match excaps, h3 with
    | y0 :: y1 :: y2 :: ys, _ => exact ⟨y0, y1, y2, ys, rfl⟩
  rw [he0, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  rw [he1, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  rw [he2, if_pos ⟨by simp, hl⟩] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  have hc0 := hargs 0#u64 c (by simp)
  have hc1 := hargs 1#u64 v (by simp)
  have hc2 := hargs 2#u64 b (by simp)
  have cr : ∀ (i : Nat) (hi : i < (y0 :: y1 :: y2 :: ys).length),
      CapRelA (capA st s (exAtA ctx.extra i)) ((y0 :: y1 :: y2 :: ys)[i]).1 := by
    intro i hi
    have := (srcOK_factsA hP (hX.2.1 i hi)).2.2.2.1
    rwa [capAtA_eq (st := st)] at this
  have cr0 : CapRelA (capA st s (exAtA ctx.extra 0)) y0.1 := cr 0 (by simp)
  have cr1 : CapRelA (capA st s (exAtA ctx.extra 1)) y1.1 := cr 1 (by simp)
  have cr2 : CapRelA (capA st s (exAtA ctx.extra 2)) y2.1 := cr 2 (by simp)
  simp only [hc0, hc1, hc2, bind_ok] at h
  have hnc0 : isUtA (capA st s (exAtA ctx.extra 0)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 0) y0.2 := hnc 0 (by simp)
  have hnc1 : isUtA (capA st s (exAtA ctx.extra 1)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 1) y1.2 := hnc 1 (by simp)
  have hnc2 : isUtA (capA st s (exAtA ctx.extra 2)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra 2) y2.2 := hnc 2 (by simp)
  have hw : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
      (((c :: v :: b :: rest).map UScalar.bv).length < 3)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have hw' : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((y0 :: y1 :: y2 :: ys).length < 3)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have e1 : ((c :: v :: b :: rest).map UScalar.bv).take 2 = [c.bv, v.bv] := by simp
  have e2 : (y0 :: y1 :: y2 :: ys).take 2 = [(y0.1, y0.2), (y1.1, y1.2)] := by simp
  have e3 : (the (y0 :: y1 :: y2 :: ys)[1]?) = y1 := by simp [the]
  have e4 : (the (y0 :: y1 :: y2 :: ys)[2]?) = (y2.1, y2.2) := by simp [the]
  have e5 : (the ((c :: v :: b :: rest).map UScalar.bv)[2]?) = b.bv := by simp [the]
  obtain ⟨rb, hrb, h⟩ := bind_eq_ok_std h
  cases rb with
  | Err e =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at h
    have ex := tcbErr_injA h
    subst ex
    obtain ⟨e', hrun, hrel⟩ := ipcDec_errA (σ := σ) (cap := .threadCap (specPtr t)) (slot := slot) cr2
      hnc2 hrb
    refine ⟨e', ?_, hrel⟩
    cases hq : fl4MappedStage2Root y1.1 with
    | true =>
      unfold fl4DecodeTcbConfigure
      rw [if_pos (by rw [e3]; exact hq), hw, run_bind_okD (a := ()) (s' := σ) rfl, hw',
        run_bind_okD (a := ()) (s' := σ) rfl, e4, e5]
      exact run_bind_errorD hrun _
    | false =>
      unfold fl4DecodeTcbConfigure
      rw [if_neg (by rw [e3, hq]; simp)]
      unfold decodeTcbConfigure
      rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, hw', run_bind_okD (a := ()) (s' := σ) rfl,
        run_bind_okD (a := b.bv) (s' := σ) (by rw [e5]; rfl),
        run_bind_okD (a := (y2.1, y2.2)) (s' := σ) (by rw [e4]; rfl)]
      exact run_bind_errorD hrun _
  | Ok sel =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨i, hrun⟩ := ipcDec_okA (σ := σ) (cap := .threadCap (specPtr t)) (slot := slot) cr2 hnc2 hrb
    obtain ⟨r, hr, h⟩ := bind_eq_ok_std h
    have corr := fun P hPr => roots_corrA (σ := σ) (slot := slot) (rest := []) F ht cr0 cr1
      hnc0 hnc1 hr [] P hPr
    cases r with
    | Err e =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      have ex := tcbErr_injA h
      subst ex
      cases hq : fl4MappedStage2Root y1.1 with
      | true =>
        obtain ⟨e', hcv, hrel⟩ := corr _ (Or.inl rfl)
        refine ⟨e', ?_, hrel⟩
        unfold fl4DecodeTcbConfigure
        rw [if_pos (by rw [e3]; exact hq), hw, run_bind_okD (a := ()) (s' := σ) rfl, hw',
          run_bind_okD (a := ()) (s' := σ) rfl, e4, e5, run_bind_okD hrun, e1, e2, fl4CvSpace_progA]
        exact run_bind_errorD hcv _
      | false =>
        obtain ⟨e', hcv, hrel⟩ := corr _ (Or.inr ⟨rfl, hq⟩)
        refine ⟨e', ?_, hrel⟩
        unfold fl4DecodeTcbConfigure
        rw [if_neg (by rw [e3, hq]; simp)]
        unfold decodeTcbConfigure
        rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, hw', run_bind_okD (a := ()) (s' := σ) rfl,
          run_bind_okD (a := b.bv) (s' := σ) (by rw [e5]; rfl),
          run_bind_okD (a := (y2.1, y2.2)) (s' := σ) (by rw [e4]; rfl), run_bind_okD hrun, e1, e2,
          decodeCvSpace_progA]
        exact run_bind_errorD hcv _
    | Ok val =>
      obtain ⟨ccap, vcap⟩ := val
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
      obtain ⟨j, -, h⟩ := bind_eq_ok_std h
      have K := tcb.thread_control_caps.preA (st := st) (ar := ar) hA s1 a t ctx.slot (capability.Cap.Null, 0#u64)
        (capability.Cap.Null, 0#u64) (ccap, exAtA ctx.extra 0) (vcap, exAtA ctx.extra 1) b sel j
      rw [h, WP.spec_ok] at K
      exact absurd (K x rfl) hne

end

end

end Fl4ProofsA64.P3.ReplyErr
