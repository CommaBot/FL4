/-
P3x (aarch64, a64p8 W4-p3x V2 S5): **witnesses for the `NE` entry theorem** (the closing step `ExtPresKrnA` of V2 uses
them; this module depends only on V1 `ExtPres*A` and the `A64Wit2*` witness).

* **W-a** `epw_witSA_mr0`: at `witSA` (the Send witness's spec state) the current thread is the root TCB and its first
  message register (`x2`, the `args[0]` that `decodeUntypedInvocation` reads as the new object type) is `1000`, so the
  type word of a retype would be outside `{12, 13, 14}`; `epw_w1_NE`: `NE` at `w1SA` (V1's `w1_NE`).
* **W-b** `epw_witSA_NE`: `NE` at `witSA` (and `witSAc c0` for any message); `epw_entry_nonempty`: the spec entry
  operation of the Send witness (`kOpA (.syscall ..) >>= fl4Finish ..`) has an outcome from `witSA`, from the
  conclusion of `wit_top_send` (`StepPostA`'s `∃ τ`), so a theorem `NE σ → ∀ r ∈ op σ, NE r.2` is not vacuous there.
* **W-c** `epw_type14_not_NE`: the creation step of a retype of type 14 (`ArmHighVSpace`), `retypeRegionWith` of
  `fl4ObjBitsApi`, takes `w1SA` (which has `NE`) to a state without `NE`: a type-14 retype is not `NE`-preserving, so an
  entry theorem must exclude it.

Named premises: [P] `OpaqueWA` (W-b's non-emptiness only, as `wit_top_send`). No [J] / [W]. New module.
-/
import Fl4ProofsA64.P3.ExtPresWitA
import Fl4ProofsA64.P3.A64Wit2TopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
  Classical

noncomputable section

/-! ## W-b: `NE` at `witSA` -/

theorem epw_w1_NE {now mt sl : U64} : NE (w1SA KB IB 1 now mt sl) := w1_NE layA

theorem epw_witSAc_NE {c0 : WitMsg} {now mt sl : U64} {uw : U64 → U64} : NE (witSAc c0 now mt sl uw) := by
  have h1 := epw_w1_NE (now := now) (mt := mt) (sl := sl)
  refine ⟨fun p ko h => ?_, h1.2⟩
  by_cases e : p = specPtr (bwv RTb)
  · subst e
    change Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA c0)))
      (specPtr (bwv RTb)) = some ko at h
    rw [Function.update_self] at h
    obtain rfl := Option.some.inj h.symm
    exact tcb_ok_keep (h1.1 _ _ (w1KA_rt (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl)))
      (x' := witTcbA c0) ⟨rfl, rfl, rfl⟩ rfl
  · have h' : w1KA KB IB 1 now mt sl p = some ko := by
      change Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) _ p = some ko at h
      rwa [Function.update_of_ne e] at h
    exact h1.1 p ko h'

theorem epw_witSA_NE {now mt sl : U64} {uw : U64 → U64} : NE (witSA now mt sl uw) := epw_witSAc_NE

/-! ## W-a: the retype type word of the witness's message -/

/-- The witness's current thread is the root TCB and its `msgRegisters[0]` (`x2`) is `1000`: no retype type
(`12`, `13`, `14`). -/
theorem epw_witSA_mr0 {now mt sl : U64} {uw : U64 → U64} :
    ∃ x, (witSA now mt sl uw).kheap (witSA now mt sl uw).curThread = some (.tcb x) ∧
      x.tcbArch.tcbContext.userRegs (msgRegisters.getD 0 .x0) = 1000 ∧
      dataToNat (1000 : Word) ∉ ({12, 13, 14} : Set Nat) := by
  refine ⟨witTcbA WitMsg.copy, ?_, rfl, by decide⟩
  change Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy)))
    (specPtr (bwv RTb)) = _
  rw [Function.update_self]

/-- **The spec entry operation of the Send witness has an outcome from `witSA`** (from `wit_top_send`'s conclusion,
`StepPostA`'s `∃ τ`): with `NE witSA`, a theorem `NE σ → ∀ r ∈ op σ, NE r.2` is not vacuous at the witness. -/
theorem epw_entry_nonempty (O : Wit2.OpaqueWA) (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (number : I64) (rep : Bool) (call : Syscall)
      (view : State Unit → Fl4TimerView), NE (witSA wNow mt sl uw) ∧
      ∃ τ, ((), τ) ∈ ((kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view)
        (witSA wNow mt sl uw)).1 := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, U⟩ := witUw_ex
  obtain ⟨Hy, hc⟩ := wit_top_send O hI (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := uw) U
    (BitVec.le_refl _) hr (witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) rfl
    (syscallNumberA .sysSend) true .sysSend rfl (Or.inl rfl)
  obtain ⟨out, -, hp⟩ := spec_existsA hc
  obtain ⟨τ, hτ, -⟩ := hp
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw,
    witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState, syscallNumberA .sysSend, true, .sysSend,
    gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw)
      (witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState) (.syscall (syscallNumberA .sysSend) true .sysSend)),
    epw_witSA_NE, τ, hτ⟩

/-! ## W-c: a type-14 retype is not `NE`-preserving -/

theorem epw_bindmem {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} {σ : State Unit} {y : α × State Unit}
    {r : β × State Unit} (hy : y ∈ (m σ).1) (hr : r ∈ (f y.1 y.2).1) : r ∈ ((m >>= f) σ).1 := ⟨y, hy, hr⟩

/-- **The creation step of a retype of type 14 leaves `NE`**: `w1SA` has `NE`, and `retypeRegionWith` of one
`ArmHighVSpace` object (type 14, `fl4ObjBitsApi`) ends in a state with an `ext` object. -/
theorem epw_type14_not_NE {now mt sl : U64} (ptr : ObjRef) (oBits : Nat) :
    NE (w1SA KB IB 1 now mt sl) ∧
      ∃ r ∈ (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr 1 oBits (.archObject (.ext .highVSpaceObj)) false
        (w1SA KB IB 1 now mt sl)).1, ¬ NE r.2 := by
  refine ⟨epw_w1_NE, ?_⟩
  let σ := w1SA KB IB 1 now mt sl
  let p := ptrAdd ptr (0 * 2 ^ fl4ObjBitsApi (.archObject (.ext .highVSpaceObj)) oBits)
  let obj := defaultObject (.archObject (.ext .highVSpaceObj)) false oBits σ.curDomain
  let σ' : State Unit := { σ with kheap := Function.update σ.kheap p (some obj) }
  refine ⟨([p], σ'), ?_, fun hN => ?_⟩
  · unfold retypeRegionWith
    refine epw_bindmem (y := (_, σ)) rfl (epw_bindmem (y := (_, σ)) rfl ?_)
    refine epw_bindmem (y := ((), σ')) ?_ rfl
    rw [NonDet.when, if_pos (by intro h; cases h)]
    refine epw_bindmem (y := (σ.kheap, σ)) rfl (epw_bindmem (y := (σ.curDomain, σ)) rfl
      (epw_bindmem (y := (_, σ)) rfl ?_))
    rfl
  · exact (hN.1 p obj (by simp [σ', Function.update_self])).2.1 _ rfl

end

end Fl4ProofsA64.P3.Wit
