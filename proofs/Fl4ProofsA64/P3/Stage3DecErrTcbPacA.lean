/-
P3 (aarch64, A64-P3 Lift 1b, part C3): **decoder errors of SetPACKeys**. Every FL4 `Err` precedes the caller's
Restart.

[P] `hPl` (`ArchPlat.pauth`). [S] `hst`. `hArg0` the spec's read of the flag word. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbSchedA
import Fl4ProofsA64.P3.Stage3DecErrTcbRegsA
import Fl4ProofsA64.P3.TcbInvokePacSelectA
import Fl4ProofsA64.P1.QueueS2Ty
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {argsU : List U64}

theorem tcbPac.decErrA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a)) (hAr : TcbArgsA st s ctx argsU)
    (hPl : ArchPlat ar) (buf : Option Fl4SpecA64.ObjRef)
    (hArg0 : ∀ v, argsU[0]? = some v → (fl4Arg (Z := Unit) buf 0).run σ = ({(.ok v.bv, σ)}, False))
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeFl4SetPacKeys (Z := Unit) (argsU.map UScalar.bv) buf (specPtr t)) := by
  obtain ⟨hlen, hargs⟩ := hAr
  rw [tcbSetPACKeys_programA hst] at h
  simp only [tcb.decode_arch, ite_true] at h
  unfold tcb.decode_set_pac_keys at h
  by_cases h11 : ctx.length < 11#u64
  · simp only [if_pos h11, error.truncated, bind_ok] at h
    cases tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl trivial⟩
    have hl : (argsU.map UScalar.bv).length < 11 := by rw [List.length_map, ← hlen]; scalar_tac
    simp only [decodeFl4SetPacKeys]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 11)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos hl]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  have hl : ¬ (argsU.map UScalar.bv).length < 11 := by rw [List.length_map, ← hlen]; scalar_tac
  have h0 : 0 < argsU.length := by rw [List.length_map] at hl; omega
  obtain ⟨v, hv⟩ : ∃ v, argsU[0]? = some v := ⟨_, List.getElem?_eq_getElem h0⟩
  have hf := hargs 0#u64 v (by simpa using hv)
  have hS := hArg0 v hv
  simp only [if_neg h11, hf, bind_ok, lift] at h
  have hskip : Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 11)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () := if_neg hl
  have hp : (pure () : SEMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := rfl
  have hm := tcbPacMask_eqA v
  by_cases hM : v &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64
  swap
  · simp only [bne_iff_ne.mpr hM, ite_true, error.invalid_arg, bind_ok] at h
    cases tcbErr_injA h
    refine ⟨.invalidArgument 0, ?_, Or.inl (by exact rfl)⟩
    have hM' : v.bv &&& ~~~fl4PacFlagMask ≠ 0 := fun c => hM (hm.2 c)
    simp only [decodeFl4SetPacKeys, hskip]
    rw [run_bind_okD hp, run_bind_okD hS]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (v.bv &&& ~~~fl4PacFlagMask ≠ 0)
      (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidArgument 0)) =
      Fl4Spec.NonDetE.throwError (.invalidArgument 0) from if_pos hM']
    exact run_bind_errorD (run_throwErrorD _ σ) _
  simp only [hM, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  by_cases hz : v = 0#u64
  · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    tcb_noerr h
  simp only [bne_iff_ne.mpr hz, ite_true, hPl.pauth, bind_ok] at h
  cases hP : fl4A64Platform.hasPauth
  swap
  · simp only [hP, ite_true] at h
    tcb_noerr h
  simp only [hP, Bool.false_eq_true, ite_false, error.illegal, bind_ok] at h
  cases tcbErr_injA h
  refine ⟨.illegalOperation, ?_, Or.inl trivial⟩
  have hM' : v.bv &&& ~~~fl4PacFlagMask = 0 := hm.1 hM
  have hz' : v.bv ≠ 0 := fun c => hz (UScalar.eq_equiv_bv_eq _ _ |>.2 c)
  simp only [decodeFl4SetPacKeys, hskip]
  rw [run_bind_okD hp, run_bind_okD hS]
  rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (v.bv &&& ~~~fl4PacFlagMask ≠ 0)
    (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidArgument 0)) = pure () from if_neg (fun c => c hM')]
  rw [run_bind_okD hp]
  rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (v.bv ≠ 0 ∧ fl4A64Platform.hasPauth = false)
    (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
    Fl4Spec.NonDetE.throwError .illegalOperation from if_pos ⟨hz', hP⟩]
  exact run_bind_errorD (run_throwErrorD _ σ) _

/-- The spec's `fl4Arg buf 0` of the caller is the first message word. -/
theorem fl4Arg0_runA {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.Tcb}
    (hc : σ.curThread = t) (hk : σ.kheap t = some (.tcb y)) (buf : Option Fl4SpecA64.ObjRef)
    (hal : ∀ sb, buf = some sb → ∀ k, k < 128 → (bufAddrA sb k).toNat % 8 = 0)
    (mi : Fl4SpecA64.MessageInfo) {args : List Fl4SpecA64.Data}
    (hmrs : getMrs (Z := Unit) t buf mi σ = ({(args, σ)}, False)) {w : Fl4SpecA64.Data} (hw : args[0]? = some w) :
    (fl4Arg (Z := Unit) buf 0).run σ = ({(.ok w, σ)}, False) := by
  have e := single_fstA (hmrs.symm.trans (getMrs_eqA hk buf hal mi))
  have e0 : w = specArgA y.tcbArch.tcbContext.userRegs buf σ.machineState.underlyingMemory 0 := by
    rw [e] at hw
    unfold specMrsA at hw
    rw [List.getElem?_take] at hw
    split at hw
    · rw [List.getElem?_append_left (by first | (simp [msg_registers, msgRegisters, Register.x2ToX5]; done) | (simp only [List.length_map, msg_registers]; decide) | decide)] at hw
      simpa [specArgA, msg_registers, msgRegisters, Register.x2ToX5] using hw.symm
    · cases hw
  rw [e0]
  unfold fl4Arg
  have hGet : (Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [run_bind_okD (run_liftE_stD hGet), hc]
  exact run_liftE_stD (fl4GetMr_eqA hk buf hal 0 (by decide))

end

end

end Fl4ProofsA64.P3.ReplyErr
