/-
P3 (AArch64): SetPACKeys' guard order, decoded key payload, and abstract result.
[P] The actual feature probe agrees with fl4A64Platform.hasPauth.
[J] The caller's covered argument buffer is word aligned.
[S] The target stall is quiet.
-/
import Fl4ProofsA64.P3.TcbInvokePacA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

/-- The concrete and abstract decoders reject the same out-of-mask flags. -/
theorem tcbPacMask_eqA (flags : U64) :
    flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64 ↔ flags.bv &&& ~~~fl4PacFlagMask = 0 := by
  unfold fl4_abi.consts.pac_flag.MASK fl4PacFlagMask
  simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_and, UScalar.bv_not]
  rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
variable {s : S} {a : A} {t flags : U64} {ctx : tcb.Ctx}

theorem tcbSetPacKeys_truncatedA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hLen : ctx.length < 11#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [tcbSetPACKeys_programA hst]
  simp only [tcb.decode_arch, tcb.decode_set_pac_keys, ite_true, ite_eq_left hLen,
    error.truncated, bind_ok]

theorem tcbSetPacKeys_badFlagsA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hLen : ¬ctx.length < 11#u64) (hArg : tcb.arg st s ctx 0#u64 = ok flags)
    (hMask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK ≠ 0#u64) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx =
      ok (.Err (.Sys (.InvalidArgument 0#u64)), s, a) := by
  rw [tcbSetPACKeys_programA hst]
  simp only [tcb.decode_arch, tcb.decode_set_pac_keys, ite_true, ite_eq_right hLen,
    hArg, bind_ok, lift, bne_iff_ne.mpr hMask, error.invalid_arg]

theorem tcbSetPacKeys_unsupportedA (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hLen : ¬ctx.length < 11#u64) (hArg : tcb.arg st s ctx 0#u64 = ok flags)
    (hMask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64) (hNonzero : flags ≠ 0#u64)
    (hProbe : ar.has_pauth a = ok false) :
    tcb.decode st ar s a fl4_abi.label.TCBSetPACKeys t ctx =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  rw [tcbSetPACKeys_programA hst]
  simp only [tcb.decode_arch, tcb.decode_set_pac_keys, ite_true, ite_eq_right hLen, hArg,
    bind_ok, lift, hMask, bne_self_eq_false, Bool.false_eq_true, ite_false,
    bne_iff_ne.mpr hNonzero, hProbe, error.illegal]

end

private theorem pacArg_runA {σ : State Unit} {caller : Tcb} (hCaller : σ.kheap σ.curThread = some (.tcb caller))
    (buf : Option ObjRef)
    (hAlign : ∀ b, buf = some b → ∀ k, k < 128 → (bufAddrA b k).toNat % 8 = 0)
    (i : Nat) (hi : i < 127) :
    (fl4Arg (Z := Unit) buf i).run σ =
      ({(.ok (specArgA caller.tcbArch.tcbContext.userRegs buf σ.machineState.underlyingMemory i), σ)}, False) := by
  unfold fl4Arg
  have hGet : (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [run_bind_okD (run_liftE_stD hGet)]
  exact run_liftE_stD (fl4GetMr_eqA hCaller buf hAlign i hi)

private theorem pacArgs_runA {σ : State Unit} {buf : Option ObjRef} {value : Nat → Data}
    (indices : List Nat) (hArgs : ∀ i ∈ indices, (fl4Arg (Z := Unit) buf i).run σ = ({(.ok (value i), σ)}, False)) :
    (Fl4Spec.NonDetE.mapME (fl4Arg buf) indices).run σ = ({(.ok (indices.map value), σ)}, False) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    have hArg := hArgs i (List.mem_cons_self ..)
    have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem i hj))
    simp only [Fl4Spec.NonDetE.mapME, List.map_cons]
    rw [run_bind_okD hArg, run_bind_okD hTail]
    rfl

/-- The accepted decoder reads the flag and ten key words from the related
caller view, in the same order as the concrete post-Restart reads. -/
theorem tcbSetPacKeys_selectedSpecA {σ : State Unit} {caller : Tcb} {target : ObjRef}
    {buf : Option ObjRef} {args : List Data} {value : Nat → Data}
    (hCaller : σ.kheap σ.curThread = some (.tcb caller))
    (hAlign : ∀ b, buf = some b → ∀ k, k < 128 → (bufAddrA b k).toNat % 8 = 0)
    (hLen : ¬args.length < 11)
    (hValue : ∀ i, i < 11 → value i =
      specArgA caller.tcbArch.tcbContext.userRegs buf σ.machineState.underlyingMemory i)
    (hMask : value 0 &&& ~~~fl4PacFlagMask = 0)
    (hSupport : value 0 ≠ 0 → fl4A64Platform.hasPauth = true) :
    (decodeFl4SetPacKeys (Z := Unit) args buf target).run σ =
      ({(.ok (.setPacKeys target (value 0) ((List.range' 1 10).map value)), σ)}, False) := by
  have hArg (i : Nat) (hi : i < 11) : (fl4Arg (Z := Unit) buf i).run σ = ({(.ok (value i), σ)}, False) := by
    rw [hValue i hi]
    exact pacArg_runA hCaller buf hAlign i (by omega)
  have hArgs : ∀ i ∈ List.range' 1 10, (fl4Arg (Z := Unit) buf i).run σ = ({(.ok (value i), σ)}, False) := by
    intro i hi
    apply hArg
    rw [List.mem_range'] at hi
    omega
  have hBad : ¬(value 0 ≠ 0 ∧ fl4A64Platform.hasPauth = false) :=
    fun h => Bool.noConfusion ((hSupport h.1).symm.trans h.2)
  have hSkip : (pure () : SEMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := rfl
  simp only [decodeFl4SetPacKeys, Fl4Spec.NonDetE.whenE, ite_eq_right hLen]
  rw [run_bind_okD hSkip, run_bind_okD (hArg 0 (by decide))]
  simp only [hMask, ne_self_iff_false, ite_false, ite_eq_right hBad]
  rw [run_bind_okD hSkip, run_bind_okD hSkip, run_bind_okD (pacArgs_runA _ hArgs)]
  rfl

/-- PAC storage and epoch are concrete observations. The abstract invocation
returns an empty reply at the post-Restart state. -/
theorem tcbSetPacKeys_specPostA (σ : State Unit) (target : ObjRef) (flags : Data) (keys : List Data) :
    (invokeFl4Tcb (.setPacKeys target flags keys)).run σ = ({(.ok [], σ)}, False) := rfl

end Fl4ProofsA64.P3
