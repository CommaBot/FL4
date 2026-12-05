/-
P3 (aarch64, A64-P3 Lift 1b, part C2): **decoder errors of ReadFPU, WriteFPU, BindNotification, UnbindNotification**.
Every FL4 `Err` precedes the caller's Restart.

[J] (record facts) `hk` the target's `TcbRelE`, `hN` the notification relation, `hmem` a Notification cap of an extra
slot names a notification of `N`. [S] `hst`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbAuthA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A cap that is no FL4 frame represents no spec TCB frame. -/
theorem notFrameA {c : capability.Cap} {y : Fl4SpecA64.Cap} (h : CapEqA c y)
    (hc : ∀ p sz r d m e asid va, c ≠ .Frame p sz r d m e asid va) : fl4TcbFrame y = none := by
  unfold CapEqA at h
  split at h
  · simp [fl4TcbFrame, ArchCap.isFrameCap]
  · subst h
    cases c
    case Frame => exact absurd rfl (hc _ _ _ _ _ _ _ _)
    all_goals
      simp only [absCapA]
      (repeat' split) <;> simp [fl4TcbFrame, ArchCap.isFrameCap]

theorem frameCapViewA {p r asid va : U64} {sz : capability.FrameSize} {dev m ept : Bool} {y : Fl4SpecA64.Cap}
    (h : CapEqA (.Frame p sz r dev m ept asid va) y) :
    fl4TcbFrame y = some (specPtr p, vmRightsOfA r, frameSizeOfA sz, dev) := by
  have e : absCapA (.Frame p sz r dev m ept asid va) = y := h
  subst e
  cases ept <;> cases sz <;>
    simp [fl4TcbFrame, absCapA, absFrameE, frameSizeOfA, ArchCap.isFrameCap, ArchCap.acapObj, ArchCap.acapRights,
      ArchCap.acapFsize, archCapIsDevice, ExtArchCap.objRef]

theorem frameSizeWordA (sz : capability.FrameSize) :
    ∃ b size : U64, capability.FrameSize.bits sz = ok b ∧ (1#u64 <<< (b &&& 63#u64)) = ok size ∧
      size.val = 2 ^ pageBitsForSize (frameSizeOfA sz) := by
  cases sz
  · exact ⟨12#u64, 4096#u64, rfl, by with_unfolding_all rfl, by decide⟩
  · exact ⟨21#u64, 2097152#u64, rfl, by with_unfolding_all rfl, by decide⟩
  · exact ⟨30#u64, 1073741824#u64, rfl, by with_unfolding_all rfl, by decide⟩

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {argsU : List U64} {th : TypedHeapA} {kb : U64} {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}

theorem tcbExtra_okA (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps) (i : Usize) (hi : i.val < 3) :
    tcb.extra ctx i = ok (if i.val < excaps.length then some (exAtA ctx.extra i.val) else none) := by
  have hidx : Aeneas.Std.Array.index_usize ctx.extra i = ok (exAtA ctx.extra i.val) := by
    have hl : ctx.extra.val.length = 3 := by simpa using ctx.extra.property
    have : ctx.extra.val[i.val]? = some (ctx.extra.val[i.val]'(by omega)) := List.getElem?_eq_getElem _
    simp [Aeneas.Std.Array.index_usize, exAtA, List.getD_eq_getElem?_getD, this]
  have h3 : ¬ i ≥ 3#usize := by scalar_tac
  unfold tcb.extra
  simp only [if_neg h3, hidx, bind_ok, obj.Slot.is_null]
  by_cases c : i.val < excaps.length
  · have c0 : ¬ exAtA ctx.extra i.val = 0#u64 := fun e => (srcOK_factsA hP (hX.2.1 _ c)).1 e
    simp only [c0, decide_false, Bool.false_eq_true, ite_false, if_pos c]
  · have c0 : exAtA ctx.extra i.val = 0#u64 := hX.2.2 _ (by omega) hi
    simp only [c0, decide_true, ite_true, if_neg c]

private theorem fpu_truncA {toF : Bool} {args : List Fl4SpecA64.Data} {u : Fl4SpecA64.ObjRef}
    (h : excaps = [] ∨ args.length < 1) :
    DecEA σ (.Sys .TruncatedMessage) (decodeFl4FpuTransfer (Z := Unit) toF args u excaps) := by
  refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
  unfold decodeFl4FpuTransfer
  rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (excaps = [] ∨ args.length < 1)
    (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
    Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos h]
  exact run_bind_errorD (run_throwErrorD _ σ) _

set_option maxHeartbeats 4000000 in
theorem tcbFpu.decErrA (toF : Bool) (hA : TcbArgsA st s ctx argsU) (hP : PlaceA th kb)
    (hX : ExtraOKA th (L.mem s) ctx.extra excaps) (u : Fl4SpecA64.ObjRef)
    (h : tcb.fpu_transfer st ar s a t ctx toF = ok (.Err x, s', a')) :
    DecEA σ x (decodeFl4FpuTransfer (Z := Unit) toF (argsU.map UScalar.bv) u excaps) := by
  obtain ⟨hlen, hargs⟩ := hA
  have he := tcbExtra_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq] at he
  unfold tcb.fpu_transfer at h
  by_cases h0 : 0 < excaps.length
  swap
  · rw [if_neg h0] at he
    simp only [he, bind_ok, error.truncated] at h
    cases tcbErr_injA h
    exact fpu_truncA (Or.inl (List.length_eq_zero_iff.1 (by omega)))
  rw [if_pos h0] at he
  simp only [he, bind_ok] at h
  by_cases h1 : ctx.length ≥ 1#u64
  swap
  · rw [if_neg h1] at h
    simp only [error.truncated, bind_ok] at h
    cases tcbErr_injA h
    refine fpu_truncA (Or.inr ?_)
    rw [List.length_map, ← hlen]; scalar_tac
  rw [if_pos h1] at h
  match excaps, hX, h0, argsU, hargs, (show 1 ≤ argsU.length by rw [← hlen]; scalar_tac) with
  | y :: ys, hX, _, f :: rest, hargs, _ =>
    have hf := hargs 0#u64 f (by simp)
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    simp only [hf, hcap, bind_ok] at h
    have spec : ∀ (e : Fl4SpecA64.SyscallError), VsErrRelA x e →
        (match fl4TcbFrame y.1 with
          | some (_, rights, sz, dev) =>
            (dev = true ∨ rights = vmKernelOnly ∨ (toF = true ∧ rights ≠ vmReadWrite)) ∧ e = .invalidCapability 1 ∨
            (¬ (dev = true ∨ rights = vmKernelOnly ∨ (toF = true ∧ rights ≠ vmReadWrite)) ∧ e = .invalidArgument 0 ∧
              (f.val % 64 ≠ 0 ∨ f.val ≥ 2 ^ pageBitsForSize sz ∨ 2 ^ pageBitsForSize sz - f.val < fl4FpuStateSize))
          | none => e = .invalidCapability 1) →
        DecEA σ x (decodeFl4FpuTransfer (Z := Unit) toF ((f :: rest).map UScalar.bv) u (y :: ys)) := by
      intro e hrel hc
      refine ⟨e, ?_, hrel⟩
      unfold decodeFl4FpuTransfer
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
        ((y :: ys) = [] ∨ ((f :: rest).map UScalar.bv).length < 1)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg (by simp),
        ndE_pure_bindD]
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.getElem?_cons_zero, the, Option.getD_some,
        List.map_cons]
      cases hv : fl4TcbFrame y.1 with
      | none =>
        rw [hv] at hc
        subst hc
        exact run_throwErrorD _ σ
      | some q =>
        obtain ⟨base, rights, sz, dev⟩ := q
        rw [hv] at hc
        dsimp only at hc ⊢
        rcases hc with ⟨hb, rfl⟩ | ⟨hb, rfl, hbad⟩
        · rw [if_pos hb]
          exact run_throwErrorD _ σ
        · rw [if_neg hb]
          rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
            (f.bv.toNat % 64 ≠ 0 ∨ f.bv.toNat ≥ 2 ^ pageBitsForSize sz ∨
              2 ^ pageBitsForSize sz - f.bv.toNat < fl4FpuStateSize)
            (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidArgument 0)) =
            Fl4Spec.NonDetE.throwError (.invalidArgument 0) from if_pos hbad]
          exact run_bind_errorD (run_throwErrorD _ σ) _
    by_cases hF : ∃ p sz r d m e asid va, capA st s (exAtA ctx.extra 0) = .Frame p sz r d m e asid va
    swap
    · have hk : ∀ p sz r d m e asid va, capA st s (exAtA ctx.extra 0) ≠ .Frame p sz r d m e asid va :=
        fun p sz r d m e asid va c => hF ⟨p, sz, r, d, m, e, asid, va, c⟩
      have hx : x = .Sys (.InvalidCapability 1#u64) := by
        cases hc : capA st s (exAtA ctx.extra 0) <;> rw [hc] at h <;> dsimp only at h <;> first
          | exact absurd hc (hk _ _ _ _ _ _ _ _)
          | (simp only [error.invalid_cap, bind_ok] at h; exact tcbErr_injA h)
      refine spec (.invalidCapability 1) (Or.inr ⟨1#u64, hx, rfl⟩) ?_
      rw [notFrameA hcr.2 hk]
    obtain ⟨p, sz, r, d, m, e, asid, va, hq⟩ := hF
    rw [hq] at hcr h
    have hv := frameCapViewA hcr.2
    have hr : 1 ≤ r.val ∧ r.val ≤ 3 := ⟨hcr.1.1, hcr.1.2.1⟩
    have mw : Rights.allowWrite ∈ vmReadWrite := by simp [vmReadWrite]
    have nrw : vmReadWrite ≠ vmKernelOnly := fun c => by rw [c] at mw; simp [vmKernelOnly] at mw
    have nko : vmKernelOnly ≠ vmReadWrite := fun c => nrw c.symm
    have nro' : vmReadOnly ≠ vmReadWrite := fun c => by rw [← c] at mw; simp [vmReadOnly] at mw
    have nro : vmReadOnly ≠ vmKernelOnly := fun c => by
      have mr : Rights.allowRead ∈ vmReadOnly := by simp [vmReadOnly]
      rw [c] at mr; simp [vmKernelOnly] at mr
    have hko : r = capability.VM_KERNEL_ONLY ↔ vmRightsOfA r = vmKernelOnly := by
      have e1 : capability.VM_KERNEL_ONLY = 1#u64 := by with_unfolding_all rfl
      have hrv : r = capability.VM_KERNEL_ONLY ↔ r.val = 1 := by
        rw [e1]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      rw [hrv]
      have : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
      rcases this with h | h | h <;> unfold vmRightsOfA <;> rw [h]
      · simp
      · exact iff_of_false (by omega) nro
      · exact iff_of_false (by omega) nrw
    have hrw : r = capability.VM_READ_WRITE ↔ vmRightsOfA r = vmReadWrite := by
      have e3 : capability.VM_READ_WRITE = 3#u64 := by with_unfolding_all rfl
      have hrv : r = capability.VM_READ_WRITE ↔ r.val = 3 := by
        rw [e3]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      rw [hrv]
      have : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
      rcases this with h | h | h <;> unfold vmRightsOfA <;> rw [h]
      · exact iff_of_false (by omega) (fun c => nko c)
      · exact iff_of_false (by omega) (fun c => nro' c)
      · simp
    have capErr : x = .Sys (.InvalidCapability 1#u64) →
        (d = true ∨ vmRightsOfA r = vmKernelOnly ∨ (toF = true ∧ vmRightsOfA r ≠ vmReadWrite)) →
        DecEA σ x (decodeFl4FpuTransfer (Z := Unit) toF ((f :: rest).map UScalar.bv) u (y :: ys)) := by
      intro hx hb
      refine spec (.invalidCapability 1) (Or.inr ⟨1#u64, hx, rfl⟩) ?_
      rw [hv]
      exact Or.inl ⟨hb, rfl⟩
    dsimp only at h
    cases d with
    | true =>
      simp only [ite_true, error.invalid_cap, bind_ok] at h
      exact capErr (tcbErr_injA h) (Or.inl rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      by_cases hk : r = capability.VM_KERNEL_ONLY
      · simp only [if_pos hk, error.invalid_cap, bind_ok] at h
        exact capErr (tcbErr_injA h) (Or.inr (Or.inl (hko.1 hk)))
      rw [if_neg hk] at h
      by_cases hw : toF = true ∧ r ≠ capability.VM_READ_WRITE
      · obtain ⟨rfl, hw⟩ := hw
        have hw' : (r != capability.VM_READ_WRITE) = true := by simpa [bne_iff_ne] using hw
        simp only [ite_true, hw', error.invalid_cap, bind_ok] at h
        exact capErr (tcbErr_injA h) (Or.inr (Or.inr ⟨rfl, fun c => hw (hrw.2 c)⟩))
      have hnb : ¬ (false = true ∨ vmRightsOfA r = vmKernelOnly ∨ (toF = true ∧ vmRightsOfA r ≠ vmReadWrite)) := by
        rintro (c | c | ⟨c1, c2⟩)
        · cases c
        · exact hk (hko.2 c)
        · exact hw ⟨c1, fun e => c2 (hrw.1 e)⟩
      have argErr : x = .Sys (.InvalidArgument 0#u64) →
          (f.val % 64 ≠ 0 ∨ f.val ≥ 2 ^ pageBitsForSize (frameSizeOfA sz) ∨
            2 ^ pageBitsForSize (frameSizeOfA sz) - f.val < fl4FpuStateSize) →
          DecEA σ x (decodeFl4FpuTransfer (Z := Unit) toF ((f :: rest).map UScalar.bv) u (y :: ys)) := by
        intro hx hb
        refine spec (.invalidArgument 0) (Or.inl (by rw [hx]; exact rfl)) ?_
        rw [hv]
        exact Or.inr ⟨hnb, rfl, hb⟩
      obtain ⟨b, size, hb, hsz, hsv⟩ := frameSizeWordA sz
      have hn := eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.FPU_STATE_SIZE.spec
      obtain ⟨md, hmd, hmdv⟩ := spec_existsA (show (f % 64#u64) ⦃ q => q.val = f.val % 64 ⦄ by
        step as ⟨q, hq⟩
        simpa using hq)
      have hw' : toF = true → (r != capability.VM_READ_WRITE) = false := by
        intro c
        have : r = capability.VM_READ_WRITE := Classical.byContradiction fun d => hw ⟨c, d⟩
        rw [this]; exact bne_self_eq_false _
      cases toF
      all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at h
      all_goals (try simp only [hw' rfl, Bool.false_eq_true, ite_false] at h)
      all_goals
        obtain ⟨b', hb', h⟩ := bind_eq_ok_std h
        rw [hb] at hb'
        cases ok_inj_ff hb'
        simp only [lift, bind_ok, Std.bind_tc_ok] at h
        rw [hsz, bind_ok, hn, bind_ok, hmd, bind_ok] at h
        by_cases hm : md = 0#u64
        swap
        · have hm' : (md != 0#u64) = true := by simpa [bne_iff_ne] using hm
          simp only [hm', ite_true, error.invalid_arg, bind_ok] at h
          refine argErr (tcbErr_injA h) (Or.inl fun c => hm (UScalar.eq_of_val_eq ?_))
          rw [hmdv, c]; rfl
        subst hm
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        by_cases hge : f >= size
        · simp only [if_pos hge, error.invalid_arg, bind_ok] at h
          refine argErr (tcbErr_injA h) (Or.inr (Or.inl ?_))
          rw [← hsv]; scalar_tac
        rw [if_neg hge] at h
        obtain ⟨rm, hrm, hrmv⟩ := spec_existsA (show (size - f) ⦃ q => q.val = size.val - f.val ⦄ by
          step as ⟨q, hq⟩
          scalar_tac)
        rw [hrm, bind_ok] at h
        by_cases hlt : rm < 520#u64
        · simp only [if_pos hlt, error.invalid_arg, bind_ok] at h
          refine argErr (tcbErr_injA h) (Or.inr (Or.inr ?_))
          have e : fl4FpuStateSize = 520 := by decide
          rw [← hsv, e]; scalar_tac
        rw [if_neg hlt] at h
        exfalso
        tcb_noerr h
/-! ## Notification binding -/

theorem tcbBoundNtfn_eqA (s : S) (t : U64) : obj.Tcb.bound_ntfn st t s = ok (L.mem s (tBoundA t)) := by
  unfold obj.Tcb.bound_ntfn
  rw [show layout.tcb.BOUND_NTFN = ok 3368#u64 by with_unfolding_all rfl]
  simp only [bind_ok, lift, L.read_eq]
  rfl

theorem tcbBoundRun_eqA {y : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb y))
    (hb : y.tcbBoundNotification = optRef (L.mem s (tBoundA t))) :
    (Fl4Spec.NonDetE.liftE (getTcbObjRef Fl4SpecA64.Tcb.tcbBoundNotification (specPtr t)) :
      Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok (optRef (L.mem s (tBoundA t))), σ)}, False) := by
  rw [← hb]
  exact run_liftE_stD (threadGet_eqSc Fl4SpecA64.Tcb.tcbBoundNotification hk)

theorem tcbUnbind.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) {y : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb y)) (hb : y.tcbBoundNotification = optRef (L.mem s (tBoundA t)))
    (h : tcb.decode st ar s a fl4_abi.label.TCBUnbindNotification t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeUnbindNotification (Z := Unit) (.threadCap (specPtr t))) := by
  rw [tcbUnbindNotification_programA hst, tcbBoundNtfn_eqA] at h
  simp only [bind_ok] at h
  by_cases h0 : L.mem s (tBoundA t) = 0#u64
  swap
  · rw [if_neg h0] at h
    exfalso
    tcb_noerr h
  rw [if_pos h0] at h
  simp only [error.illegal, bind_ok] at h
  cases tcbErr_injA h
  refine ⟨.illegalOperation, ?_, Or.inl trivial⟩
  simp only [decodeUnbindNotification]
  rw [run_bind_okD (tcbBoundRun_eqA hk hb), show optRef (L.mem s (tBoundA t)) = none from if_pos h0]
  exact run_bind_errorD (run_throwErrorD _ σ) _

set_option maxHeartbeats 4000000 in
theorem tcbBind.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) (hP : PlaceA th kb)
    (hX : ExtraOKA th (L.mem s) ctx.extra excaps) {y : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb y)) (hb : y.tcbBoundNotification = optRef (L.mem s (tBoundA t)))
    {N T : Set U64} (hN : NtfnStateRel N T (L.mem s) σ)
    (hmem : ∀ p b sd rc, exAtA ctx.extra 0 ≠ 0#u64 → capA st s (exAtA ctx.extra 0) = .Notification p b sd rc → p ∈ N)
    (h : tcb.decode st ar s a fl4_abi.label.TCBBindNotification t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeBindNotification (Z := Unit) (.threadCap (specPtr t)) excaps) := by
  rw [tcbBindNotification_programA hst] at h
  obtain ⟨⟨r, s1⟩, hd, h⟩ := bind_eq_ok_std h
  have : r = .Err x := congrArg Prod.fst (ok_inj_ff h)
  subst this
  clear h
  have he := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 0#u64
  simp only [UScalar.ofNatCore_val_eq] at he
  unfold tcb.decode_bind_notification at hd
  by_cases h0 : 0 < excaps.length
  swap
  · rw [if_neg (fun c => h0 c.1)] at he
    simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_tc_ok] at hd
    cases (congrArg Prod.fst (ok_inj_ff hd))
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    simp only [decodeBindNotification]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (excaps.length = 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos (by omega)]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  rw [if_pos ⟨h0, by scalar_tac⟩] at he
  match excaps, hX, h0 with
  | z :: zs, hX, _ =>
    have hsrc := srcOK_factsA hP (hX.2.1 0 (by simp))
    have hcr := hsrc.2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, tcbBoundNtfn_eqA] at hd
    have pre : (Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((z :: zs).length = 0)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage)) = pure () := if_neg (by simp)
    have done : ∀ e, x = .Sys .IllegalOperation → e = Fl4SpecA64.SyscallError.illegalOperation →
        (decodeBindNotification (Z := Unit) (.threadCap (specPtr t)) (z :: zs)).run σ = ({(.error e, σ)}, False) →
        DecEA σ x (decodeBindNotification (Z := Unit) (.threadCap (specPtr t)) (z :: zs)) := by
      rintro e rfl rfl hr
      exact ⟨_, hr, Or.inl trivial⟩
    by_cases hbn : L.mem s (tBoundA t) = 0#u64
    swap
    · have hbn' : (L.mem s (tBoundA t) != 0#u64) = true := by simpa [bne_iff_ne] using hbn
      simp only [hbn', ite_true, error.illegal, bind_ok] at hd
      refine done _ (core.result.Result.Err.inj (congrArg Prod.fst (ok_inj_ff hd))).symm rfl ?_
      simp only [decodeBindNotification]
      rw [pre, ndE_pure_bindD, run_bind_okD (tcbBoundRun_eqA hk hb),
        show optRef (L.mem s (tBoundA t)) = some (specPtr (L.mem s (tBoundA t))) from if_neg hbn]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    simp only [hbn, bne_self_eq_false, Bool.false_eq_true, ite_false] at hd
    have hnone : optRef (L.mem s (tBoundA t)) = none := if_pos hbn
    obtain ⟨v, hv, hd⟩ := bind_eq_ok_std hd
    have hx : v = .Err x := by
      cases v with
      | Ok w =>
        exfalso
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hd
        obtain ⟨_, _, hd⟩ := bind_eq_ok_std hd
        obtain ⟨_, _, hd⟩ := bind_eq_ok_std hd
        exact absurd (congrArg Prod.fst (ok_inj_ff hd)) (by simp)
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at hd
        have := core.result.Result.Err.inj (congrArg Prod.fst (ok_inj_ff hd))
        rw [this]
    subst hx
    clear hd
    unfold tcb.bindable_ntfn at hv
    simp only [hcap, bind_ok] at hv
    by_cases hNt : ∃ p b sd rc, capA st s (exAtA ctx.extra 0) = .Notification p b sd rc
    swap
    · have hk' : ∀ p b sd rc, capA st s (exAtA ctx.extra 0) ≠ .Notification p b sd rc :=
        fun p b sd rc c => hNt ⟨p, b, sd, rc, c⟩
      have hx : x = .Sys .IllegalOperation := by
        cases hc : capA st s (exAtA ctx.extra 0) <;> rw [hc] at hv <;> dsimp only at hv <;> first
          | exact absurd hc (hk' _ _ _ _)
          | (simp only [error.illegal] at hv; exact core.result.Result.Err.inj (ok_inj_ff hv).symm)
      refine done _ hx rfl ?_
      have hny : ∀ p b R, z.1 ≠ .notificationCap p b R := by
        intro p b R c
        have e := hcr.2
        unfold CapEqA at e
        split at e
        · rw [c] at *
          rename_i heq
          cases heq
        · rw [c] at e
          revert e
          generalize hq : capA st s (exAtA ctx.extra 0) = q
          intro e
          cases q
          case Notification p' b' sd rc => exact hk' _ _ _ _ hq
          all_goals
            revert e
            simp only [absCapA]
            (repeat' split) <;> intro e <;> cases e
      simp only [decodeBindNotification]
      rw [pre, ndE_pure_bindD, run_bind_okD (tcbBoundRun_eqA hk hb), hnone]
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.head?_cons, the, Option.getD_some]
      obtain ⟨zc, zsl⟩ := z
      cases zc <;> first
        | exact absurd rfl (hny _ _ _)
        | exact run_bind_errorD (run_throwErrorD _ σ) _
    obtain ⟨p, b, sd, rc, hq⟩ := hNt
    have hz : z.1 = .notificationCap (specPtr p) b.bv (rightsOfA sd rc false false) := by
      have e := hcr.2
      rw [hq] at e
      exact e.symm
    obtain ⟨zc, zsl⟩ := z
    simp only at hz
    subst hz
    have hpN : p ∈ N := hmem p b sd rc hsrc.1 hq
    obtain ⟨nt, hnt, hrel⟩ := hN.ntfn p hpN
    have hrcv : (AllowRecv ∈ rightsOfA sd rc false false) ↔ rc = true := by
      cases sd <;> cases rc <;> simp [rightsOfA, AllowRecv]
    simp only [hq] at hv
    have run : (rc = true → ∀ (_ : True), (match nt.ntfnObj, nt.ntfnBoundTcb with
          | .idleNtfn, none => False
          | .activeNtfn _, none => False
          | _, _ => True)) → x = .Sys .IllegalOperation →
        DecEA σ x (decodeBindNotification (Z := Unit) (.threadCap (specPtr t))
          ((.notificationCap (specPtr p) b.bv (rightsOfA sd rc false false), zsl) :: zs)) := by
      intro hc hx
      refine done _ hx rfl ?_
      simp only [decodeBindNotification]
      rw [pre, ndE_pure_bindD, run_bind_okD (tcbBoundRun_eqA hk hb), hnone]
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.head?_cons, the, Option.getD_some]
      by_cases hr : rc = true
      swap
      · rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (AllowRecv ∉ rightsOfA sd rc false false)
          (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
          Fl4Spec.NonDetE.throwError .illegalOperation from if_pos (fun c => hr (hrcv.1 c))]
        exact run_bind_errorD (run_throwErrorD _ σ) _
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (AllowRecv ∉ rightsOfA sd rc false false)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from
        if_neg (not_not.2 (hrcv.2 hr)), ndE_pure_bindD]
      rw [run_bind_okD (run_liftE_stD (getNotification_eq hnt))]
      have hc := hc hr trivial
      revert hc
      cases nt.ntfnObj <;> cases nt.ntfnBoundTcb <;> intro hc <;> first
        | exact hc.elim
        | exact run_bind_errorD (run_throwErrorD _ σ) _
    cases rc with
    | false =>
      simp only [Bool.false_eq_true, ite_false, error.illegal] at hv
      exact run (fun c => Bool.noConfusion c) (core.result.Result.Err.inj (ok_inj_ff hv).symm)
    | true =>
      have hh : obj.Ntfn.head st p s = ok (L.mem s (epHeadA p)) := by
        unfold obj.Ntfn.head
        rw [show epHeadA p = core.num.U64.wrapping_add p layout.ntfn.HEAD by
          unfold epHeadA; congr 1; with_unfolding_all rfl]
        simp only [bind_ok, lift, L.read_eq]
      have hbt : obj.Ntfn.bound_tcb st p s = ok (L.mem s (nBoundA p)) := by
        unfold obj.Ntfn.bound_tcb nBoundA
        simp only [bind_ok, lift, L.read_eq]
      simp only [ite_true, hh, bind_ok] at hv
      by_cases h1 : L.mem s (epHeadA p) = 0#u64
      swap
      · have h1' : (L.mem s (epHeadA p) != 0#u64) = true := by simpa [bne_iff_ne] using h1
        simp only [h1', ite_true, error.illegal] at hv
        refine run (fun _ _ => ?_) (core.result.Result.Err.inj (ok_inj_ff hv).symm)
        have ho := hrel.obj
        revert ho
        cases nt.ntfnObj <;> cases nt.ntfnBoundTcb <;> intro ho <;> first
          | exact trivial
          | exact absurd ho.2.head h1
          | exact absurd ho.2.1.head h1
      simp only [h1, bne_self_eq_false, Bool.false_eq_true, ite_false, hbt, bind_ok] at hv
      by_cases h2 : L.mem s (nBoundA p) = 0#u64
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ite_false] at hv
        exact absurd (ok_inj_ff hv) (by simp)
      have h2' : (L.mem s (nBoundA p) != 0#u64) = true := by simpa [bne_iff_ne] using h2
      simp only [h2', ite_true, error.illegal] at hv
      refine run (fun _ _ => ?_) (core.result.Result.Err.inj (ok_inj_ff hv).symm)
      have hbd : nt.ntfnBoundTcb = some (specPtr (L.mem s (nBoundA p))) := by
        rw [hrel.bound]; exact if_neg h2
      rw [hbd]
      cases nt.ntfnObj <;> trivial

end

end

end Fl4ProofsA64.P3.ReplyErr
