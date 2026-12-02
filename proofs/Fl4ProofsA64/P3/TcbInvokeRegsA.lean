/-
P3 (AArch64): register sanitisation in the TCB invocation register paths.
The native SPSR projection is the l4v conversion. The guest branch
checks the concrete bound VCPU and uses the FL4 guest SPSR conversion.
-/
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.EpCopyMrsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

private theorem scalar_eq_bvA {u v : U64} (e : u.bv = v.bv) : u = v :=
  UScalar.eq_of_val_eq (congrArg BitVec.toNat e)

private theorem spsrMode_eqA (m : U64) (c : U64) : m = c ↔ m.bv = c.bv :=
  ⟨fun h => congrArg UScalar.bv h, scalar_eq_bvA⟩

/-- Evaluate the concrete sanitiser against the Ext projection, including
the restricted guest modes and the EL1h fallback. The bound VCPU read
is needed only for writes to SPSR_EL1. -/
theorem tcbSanitiseRegister_eqA {S : Type} {st : machine.Store S} (s : S) (t : U64)
    (r : Register) (v : U64) (guest : Bool)
    (hguest : r = .spsrEl1 → ∃ p, vcpu.bound st s t = ok p ∧ guest = (p != 0#u64)) :
    regs.sanitise_for_tcb st s t (Endp.regIdxA r) v =
      ok (⟨fl4SanitiseRegister guest r v.bv⟩ : U64) := by
  by_cases hr : r = .spsrEl1
  · subst r
    obtain ⟨p, hv, e⟩ := hguest rfl
    have hr : Endp.regIdxA .spsrEl1 = layout.reg.SPSR_EL1 := by
      unfold Endp.regIdxA layout.reg.SPSR_EL1
      rfl
    rw [hr]
    unfold regs.sanitise_for_tcb
    simp only [ite_true, hv, bind_ok]
    cases guest
    · have hh : (p != 0#u64) = false := e.symm
      rw [hh]
      simp only [Bool.false_eq_true, ite_false, regs.sanitise, ite_true, lift, bind_ok,
        eq_of_spec_fd Fl4ProofsA64.P0.Consts.regs.PSTATE_USER.spec]
      congr 1
      apply scalar_eq_bvA
      simp only [fl4SanitiseRegister, sanitiseRegister, Bool.false_eq_true, ite_false,
        UScalar.bv_or, UScalar.bv_and, regs.PSTATE_FLAGS]
      rfl
    · have hh : (p != 0#u64) = true := e.symm
      rw [hh]
      simp only [ite_true, regs.sanitise_vcpu_spsr, lift, bind_ok]
      rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.regs.VCPU_PSTATE_ALLOWED.spec]
      let m : U64 := v &&& 31#u64
      have hm : m.bv = v.bv &&& 31 := UScalar.bv_and _ _
      have e0 : m.bv = 0 ↔ m = 0#u64 := (spsrMode_eqA m 0#u64).symm
      have e4 : m.bv = 4 ↔ m = 4#u64 := (spsrMode_eqA m 4#u64).symm
      have e5 : m.bv = 5 ↔ m = 5#u64 := (spsrMode_eqA m 5#u64).symm
      have hmode :
          (if m = 0#u64 then ok m else if m = 4#u64 then ok m
            else if m = 5#u64 then ok m else ok 5#u64) =
            ok (if m = 0#u64 ∨ m = 4#u64 ∨ m = 5#u64 then m else 5#u64) := by
        by_cases h0 : m = 0#u64
        · simp [h0]
        · by_cases h4 : m = 4#u64
          · simp [h0, h4]
          · by_cases h5 : m = 5#u64 <;> simp [h0, h4, h5]
      change ((if m = 0#u64 then ok m else if m = 4#u64 then ok m
        else if m = 5#u64 then ok m else ok 5#u64) >>= _) = _
      rw [hmode]
      change Aeneas.Std.bind (ok (if m = 0#u64 ∨ m = 4#u64 ∨ m = 5#u64 then m else 5#u64))
        (fun mode => Aeneas.Std.bind (ok 4092600256#u64) (fun mask => ok (v &&& mask ||| mode))) = _
      rw [bind_ok, bind_ok]
      congr 1
      apply scalar_eq_bvA
      simp only [UScalar.bv_or, UScalar.bv_and]
      change (v.bv &&& 4092600256) ||| (if m = 0#u64 ∨ m = 4#u64 ∨ m = 5#u64 then m else 5#u64).bv =
        fl4SanitiseRegister true .spsrEl1 v.bv
      simp only [fl4SanitiseRegister, ite_true, ← hm, e0, e4, e5]
      split <;> rfl
  · have hn : Endp.regIdxA r ≠ layout.reg.SPSR_EL1 := by
      cases r <;> simp_all [Endp.regIdxA]
    simp only [regs.sanitise_for_tcb, regs.sanitise, if_neg hn]
    cases r <;> simp_all [fl4SanitiseRegister]

/-- A sanitising register write touches exactly the selected TCB word. -/
theorem tcbWriteSanitisedReg_eqA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) (t : U64) (r : Register) (v : U64) (guest : Bool)
    (hguest : r = .spsrEl1 → ∃ p, vcpu.bound st s t = ok p ∧ guest = (p != 0#u64)) :
    (do
      let x ← regs.sanitise_for_tcb st s t (Endp.regIdxA r) v
      obj.Tcb.set_reg st t s (Endp.regIdxA r) x) =
      ok (L.wr s (Endp.regA t (Endp.regIdxA r)) ⟨fl4SanitiseRegister guest r v.bv⟩) := by
  rw [tcbSanitiseRegister_eqA s t r v guest hguest, bind_ok, Endp.set_reg_eqA]

end Fl4ProofsA64.P3
