/-
P3 (AArch64): the concrete CopyRegisters loops follow the spec's
register-copy operations in order, including aliased source and target.
[J] The input relation holds after any selected source suspension and target restart.
-/
import Fl4ProofsA64.P3.TcbInvokeCopyLoopsA
import Fl4ProofsA64.P3.TcbInvokeWritePrefixA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.ScCheckA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp
open Fl4Spec (NonDet)

/-- A single register copy at the current spec heap. -/
def tcbCopyRegisterA (dest src : ObjRef) (guest : Bool) (r : Register) : SMonad Unit Unit := do
  let raw ← asUser src (getRegister r)
  asUser dest (setRegister r (fl4SanitiseRegister guest r raw))

private theorem mapMx_copyAppendA {α StateType : Type} (f : α → NonDet StateType Unit) (xs ys : List α) :
    NonDet.mapMx f (xs ++ ys) = (NonDet.mapMx f xs >>= fun _ => NonDet.mapMx f ys) := by
  induction xs with
  | nil =>
    change NonDet.mapMx f ys = ((pure () : NonDet StateType Unit) >>= fun _ => NonDet.mapMx f ys)
    rw [nd_pure_bindD]
  | cons x xs ih =>
    funext state
    change (f x >>= fun _ => NonDet.mapMx f (xs ++ ys)) state =
      ((f x >>= fun _ => NonDet.mapMx f xs) >>= fun _ => NonDet.mapMx f ys) state
    rw [ih, Sched.nd_bind_assocSc]

private theorem tcbCopyPrefixAdvanceA {dest src : ObjRef} {guest : Bool} {rs : List Register}
    {j : Nat} {σ0 σ σ' : State Unit} (hj : j < rs.length)
    (hOld : ((), σ) ∈ (NonDet.mapMx (tcbCopyRegisterA dest src guest) (rs.take j) σ0).1)
    (hStep : tcbCopyRegisterA dest src guest rs[j] σ = ({((), σ')}, False)) :
    ((), σ') ∈ (NonDet.mapMx (tcbCopyRegisterA dest src guest) (rs.take (j + 1)) σ0).1 := by
  rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, mapMx_copyAppendA]
  refine mem_bind_ndD hOld ?_
  change ((), σ') ∈ ((tcbCopyRegisterA dest src guest rs[j] >>= fun _ => NonDet.pure ()) σ).1
  rw [Notif.nd_bind_one hStep]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
variable {dest src p : U64} {σ0 : State Unit}

private def CopyPrefixRel (rs : List Register) (i : Nat) (s : S) : Prop :=
  ∃ σ : State Unit,
    ((), σ) ∈ (NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) (rs.take i) σ0).1 ∧
    EpStateRel T E R Bf (L.mem s) σ ∧ SR s σ ∧ vcpu.bound st s dest = ok p

private theorem tcbCopyPrefixStepA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hd : dest ∈ T) (hs : src ∈ T) (rs : List Register) (s : S) (j : U64) (hj : j.val < rs.length)
    (hOld : CopyPrefixRel (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
      (dest := dest) (src := src) (p := p) (σ0 := σ0) rs j.val s) :
    (do
      let r := regIdxA rs[j.val]
      let raw ← obj.Tcb.reg st src s r
      let v ← regs.sanitise_for_tcb st s dest r raw
      obj.Tcb.set_reg st dest s r v) ⦃ s' => CopyPrefixRel (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
      (dest := dest) (src := src) (p := p) (σ0 := σ0) rs (j.val + 1) s' ⦄ := by
  obtain ⟨σ, hRun, hE, hS, hVcpu⟩ := hOld
  obtain ⟨xd, hkd, _⟩ := hE.tcb dest hd
  obtain ⟨xs, hks, _⟩ := hE.tcb src hs
  let r := rs[j.val]
  let v : U64 := ⟨fl4SanitiseRegister (p != 0#u64) r (xs.tcbArch.tcbContext.userRegs r)⟩
  let s' := L.wr s (Endp.regA dest (regIdxA r)) v
  let σ' := Notif.updK σ (specPtr dest) (.tcb (Notif.setReg xd r v.bv))
  obtain ⟨hWrite, hSpec, hEp, hSched⟩ := tcbCopyRegister_stepA O P hE hS hd hs hkd hks
    (r := r) (guest := (p != 0#u64)) (fun _ => ⟨p, hVcpu, rfl⟩)
  rw [hWrite, WP.spec_ok]
  have hNew : tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64) r σ = ({((), σ')}, False) := hSpec
  have hLink : vcpu.bound st s' dest = ok p := (tcbVcpuLinkRegFrameA s (P.tcb dest hd) r v).trans hVcpu
  exact ⟨σ', tcbCopyPrefixAdvanceA (σ := σ) hj hRun hNew, hEp, hSched, hLink⟩

variable {s : S}

/-- Copy the architectural frame list, preserving the scheduler relation and VCPU link. -/
theorem tcbCopyRegisters_framePostA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hd : dest ∈ T) (hs : src ∈ T) (hE : EpStateRel T E R Bf (L.mem s) σ0) (hS : SR s σ0)
    (hVcpu : vcpu.bound st s dest = ok p) :
    tcb.copy_registers_loop0 st s dest src 0#u64 ⦃ s' => ∃ σ',
      ((), σ') ∈ (NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) frameRegisters σ0).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  let I := CopyPrefixRel (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
    (dest := dest) (src := src) (p := p) (σ0 := σ0) frameRegisters
  have hStart : I 0 s := ⟨σ0, rfl, hE, hS, hVcpu⟩
  refine WP.spec_mono (tcbCopyRegisters_frameLoopA hStart (tcbCopyPrefixStepA O P hd hs frameRegisters)) ?_
  rintro s' ⟨σ', hRun, hEp, hSched, hLink⟩
  rw [List.take_length] at hRun
  exact ⟨σ', hRun, hEp, hSched, hLink⟩

/-- Copy the architectural GP list, with the same live-source semantics. -/
theorem tcbCopyRegisters_gpPostA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hd : dest ∈ T) (hs : src ∈ T) (hE : EpStateRel T E R Bf (L.mem s) σ0) (hS : SR s σ0)
    (hVcpu : vcpu.bound st s dest = ok p) :
    tcb.copy_registers_loop1 st s dest src 0#u64 ⦃ s' => ∃ σ',
      ((), σ') ∈ (NonDet.mapMx (tcbCopyRegisterA (specPtr dest) (specPtr src) (p != 0#u64)) gpRegisters σ0).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ vcpu.bound st s' dest = ok p ⦄ := by
  let I := CopyPrefixRel (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
    (dest := dest) (src := src) (p := p) (σ0 := σ0) gpRegisters
  have hStart : I 0 s := ⟨σ0, rfl, hE, hS, hVcpu⟩
  refine WP.spec_mono (tcbCopyRegisters_gpLoopA hStart (tcbCopyPrefixStepA O P hd hs gpRegisters)) ?_
  rintro s' ⟨σ', hRun, hEp, hSched, hLink⟩
  rw [List.take_length] at hRun
  exact ⟨σ', hRun, hEp, hSched, hLink⟩

end
end Fl4ProofsA64.P3
