/-
P3 (aarch64, A64-P3 Lift 1b, part C2): **decoder errors of SetHighVSpace**. Every FL4 `Err` other than `Preempted`
precedes the caller's Restart.

[J] `R`, `hXs` the record's VSpace relation and Stage-2 roots. P0 `ArchTotal`. [S] `hst`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbAuthA
import Fl4ProofsA64.P3.TcbInvokeHighSelectA
import Fl4ProofsA64.P3.Stage3DecErrTcbObjA
import Fl4ProofsA64.P3.ExtMapFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A cap that is no FL4 high root, nor null, is neither in the spec. -/
theorem notHighA {c : capability.Cap} {y : Fl4SpecA64.Cap} (h : CapEqA c y) (h0 : c ≠ .Null)
    (hc : ∀ p m asid, c ≠ .HighVSpace p m asid) (hw : CapWfA c) :
    y ≠ .nullCap ∧ ∀ p o, y ≠ .archObjectCap (.ext (.highVSpaceCap p o)) := by
  unfold CapEqA at h
  split at h
  · exact ⟨fun e => (by cases e), fun _ _ e => (by cases e)⟩
  · subst h
    cases c
    case Null => exact absurd rfl h0
    case HighVSpace => exact absurd rfl (hc _ _ _)
    case PageDirectory => exact hw.elim
    case Pdpt => exact hw.elim
    case IoPortControl => exact hw.elim
    case IoPort => exact hw.elim
    case TdxControl => exact hw.elim
    case Frame =>
      simp only [absCapA, absFrameE]
      split <;> exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    all_goals exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {th : TypedHeapA} {kb : U64} {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
  {Pp Tb X Y : Set U64} {Lv : U64 → Nat}

set_option maxHeartbeats 4000000 in
theorem tcbHigh.decErrA (hA : ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hXs : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (target : Fl4SpecA64.ObjRef) (slot : Fl4SpecA64.CslotPtr)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetHighVSpace t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeSetHighVSpace (Z := Unit) target slot excaps) := by
  rw [tcbSetHighVSpace_programA hst] at h
  have hl : fl4_abi.label.TCBSetHighVSpace ≠ fl4_abi.label.TCBSetPACKeys := by
    rw [fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetPACKeys]
    decide
  simp only [tcb.decode_arch, if_neg hl] at h
  have he := tcbExtra_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq] at he
  unfold tcb.decode_set_high_vspace at h
  match excaps, hX, he with
  | [], _, he =>
    simp only [List.length_nil, Nat.lt_irrefl, ite_false] at he
    simp only [he, bind_ok, error.truncated] at h
    cases tcbErr_injA h
    exact ⟨.truncatedMessage, run_throwErrorD _ σ, Or.inl trivial⟩
  | (c, src) :: ys, hX, he =>
    simp only [List.length_cons, Nat.zero_lt_succ, ite_true] at he
    have hcr := (srcOK_factsA hP (hX.2.1 0 (by simp))).2.2.2.1
    rw [capAtA_eq (st := st)] at hcr
    simp only [List.getElem_cons_zero] at hcr
    have hcap := capA_eq (st := st) s (exAtA ctx.extra 0)
    simp only [he, hcap, bind_ok] at h
    have post : ∀ (s1 : S) (v : capability.Cap),
        tcb.install_tcb_cap st ar s1 a t ctx.slot layout.tcb.SLOT_HIGH_VSPACE v (exAtA ctx.extra 0) =
          ok (.Err x, s', a') → False := by
      intro s1 v h
      have K := tcb.install_tcb_cap.preA (st := st) (ar := ar) hA s1 a t ctx.slot layout.tcb.SLOT_HIGH_VSPACE v
        (exAtA ctx.extra 0)
      rw [h, WP.spec_ok] at K
      exact hne (K x rfl)
    have bad : x = .Sys (.InvalidCapability 1#u64) →
        (decodeSetHighVSpace (Z := Unit) target slot ((c, src) :: ys)).run σ =
          ({(.error (.invalidCapability 1), σ)}, False) →
        DecEA σ x (decodeSetHighVSpace (Z := Unit) target slot ((c, src) :: ys)) :=
      fun hx hr => ⟨_, hr, Or.inr ⟨1#u64, hx, rfl⟩⟩
    by_cases h0 : capA st s (exAtA ctx.extra 0) = .Null
    · rw [h0] at h
      dsimp only at h
      obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
      exact (post _ _ h).elim
    by_cases hH : ∃ p m asid, capA st s (exAtA ctx.extra 0) = .HighVSpace p m asid
    swap
    · have hk : ∀ p m asid, capA st s (exAtA ctx.extra 0) ≠ .HighVSpace p m asid :=
        fun p m asid c => hH ⟨p, m, asid, c⟩
      have hx : x = .Sys (.InvalidCapability 1#u64) := by
        cases hc : capA st s (exAtA ctx.extra 0) <;> rw [hc] at h <;> dsimp only at h <;> first
          | exact absurd hc h0
          | exact absurd hc (hk _ _ _)
          | (simp only [error.invalid_cap, bind_ok] at h; exact tcbErr_injA h)
      have hn := notHighA hcr.2 h0 hk hcr.1
      refine bad hx ?_
      simp only [decodeSetHighVSpace]
      cases c with
      | nullCap => exact absurd rfl hn.1
      | archObjectCap c =>
        cases c with
        | ext e =>
          cases e with
          | highVSpaceCap p o => exact absurd rfl (hn.2 p o)
          | _ => exact run_throwErrorD _ σ
        | _ => exact run_throwErrorD _ σ
      | _ => exact run_throwErrorD _ σ
    obtain ⟨p, m, asid, hq⟩ := hH
    rw [hq] at hcr h
    have hc : c = .archObjectCap (.ext (.highVSpaceCap (specPtr p) (asidDataA m asid))) := by
      have e := hcr.2
      exact e.symm
    subst hc
    have h16 : asid.val < 65536 := lt_of_lt_of_eq hcr.1 (by norm_num)
    dsimp only at h
    cases m with
    | false =>
      simp only [Bool.false_eq_true, ite_false, error.invalid_cap, bind_ok] at h
      refine bad (tcbErr_injA h) ?_
      simp only [decodeSetHighVSpace, asidDataA, Bool.false_eq_true, ite_false]
      exact run_throwErrorD _ σ
    | true =>
      simp only [ite_true] at h
      have hrun := findExtRoot_runX .high (asidOfA asid) σ
      have spec : extRootResX σ .high (asidOfA asid) ≠ .ok (specPtr p) → x = .Sys (.InvalidCapability 1#u64) →
          DecEA σ x (decodeSetHighVSpace (Z := Unit) target slot
            ((.archObjectCap (.ext (.highVSpaceCap (specPtr p) (asidDataA true asid))), src) :: ys)) := by
        intro hn hx
        refine bad hx ?_
        simp only [decodeSetHighVSpace, asidDataA, ite_true]
        have hc : ∀ (o : Option Fl4SpecA64.ObjRef), o ≠ some (specPtr p) →
            (NonDetE.catch (do
                let r ← findExtRoot (Z := Unit) .high (asidOfA asid)
                NonDetE.returnOk (some r)) (fun _ => pure none)) σ = ({(o, σ)}, False) →
            (do
              let r ← NonDetE.liftE <| NonDetE.catch (do
                  let r ← findExtRoot (Z := Unit) .high (asidOfA asid)
                  NonDetE.returnOk (some r)) (fun _ => pure none)
              NonDetE.unlessE (r = some (specPtr p)) <| NonDetE.throwError (SyscallError.invalidCapability 1)
              let derived ← deriveCap src (.archObjectCap (.ext (.highVSpaceCap (specPtr p) (some (asidOfA asid)))))
              NonDetE.returnOk (⟨target, slot, derived, src⟩ : SetHighVSpaceInvocation)).run σ =
              ({(.error (.invalidCapability 1), σ)}, False) := by
          intro o ho hr
          rw [run_bind_okD (run_liftE_stD hr)]
          exact unlessE_neg_runX ho _ _ σ
        cases hv : extRootResX σ .high (asidOfA asid) with
        | error e =>
          refine hc none (by simp) ?_
          rw [catch_errX (e := e) (s' := σ) (by rw [run_bind_errorD (by rw [hrun, hv])])]
          rfl
        | ok r =>
          refine hc (some r) (fun c => hn (by rw [hv, Option.some.inj c])) ?_
          refine catch_okX (s' := σ) ?_
          rw [run_bind_okD (a := r) (s' := σ) (by rw [hrun, hv])]
          rfl
      have hf := find_high_asidA R hXs h16
      obtain ⟨v, hv, h⟩ := bind_eq_ok_std h
      rw [hv, WP.spec_ok] at hf
      cases v with
      | Err e =>
        simp only [error.invalid_cap, bind_ok] at h
        exact spec (by rw [hf.2]; exact fun c => by cases c) (tcbErr_injA h)
      | Ok w =>
        dsimp only at h
        by_cases hw : w = p
        swap
        · simp only [if_neg hw, error.invalid_cap, bind_ok] at h
          refine spec (fun c => ?_) (tcbErr_injA h)
          rw [hf.2] at c
          exact hw (specPtr_inj (Except.ok.inj c))
        rw [if_pos hw] at h
        simp only [objects.derive_cap, ite_true, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
        obtain ⟨s1, -, h⟩ := bind_eq_ok_std h
        exact (post _ _ h).elim

end

end

end Fl4ProofsA64.P3.ReplyErr
