/-
P3 (AArch64): paired WriteRegisters prefixes over the caller's initial words.
[J] The receive-side argument buffer, when present, belongs to the tracked
buffer pairs. The concrete VCPU link agrees with the guest observation.
-/
import Fl4ProofsA64.P3.TcbInvokeWriteStepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

/-- The exact TCB after the first `n` register writes from a fixed argument
snapshot. `offset` is the argument index of the first register in `rs`. -/
def tcbWritePrefixA (guest : Bool) (rs : List Register) (offset : Nat)
    (arg : Nat → Word) (x : Tcb) : Nat → Tcb
  | 0 => x
  | n + 1 =>
    let r := rs.getD n .faultIP
    Notif.setReg (tcbWritePrefixA guest rs offset arg x n) r (fl4SanitiseRegister guest r (arg (n + offset)))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem tcbVcpuLinkRegFrameA (s : S) {t : U64} (ht : TcbAddr t) (r : Register) (v : U64) :
    vcpu.bound st (L.wr s (Endp.regA t (regIdxA r)) v) t = vcpu.bound st s t := by
  rw [eq_of_spec_fd (vcpu.bound.spec (L := L) _ t), eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
  let link := core.num.U64.wrapping_add t 3664#u64
  have hal : Aligned link := field_aligned ht (K := 3664#u64) (by decide) (by decide)
  have hAddr : link.val = t.val + 3664 := field_val ht (K := 3664#u64) (by decide)
  have hn : (Endp.regA t (regIdxA r)).val ≠ link.val := by
    intro he
    rw [regA_val ht (regIdxA_lt r), hAddr] at he
    have := regIdxA_lt r
    omega
  have hm : L.mem (L.wr s (Endp.regA t (regIdxA r)) v) link = L.mem s link :=
    L.mem_wr_ne (a_reg ht r).1 hal hn
  change ok (L.mem (L.wr s (Endp.regA t (regIdxA r)) v) link) = ok (L.mem s link)
  rw [hm]

private theorem tcbArgBufferViewA {T E R : Set U64} {Bf : Set (U64 × Word)}
    {s : S} {σ : State Unit} {buf : U64} {sbo : Option ObjRef}
    (hE : EpStateRel T E R Bf (L.mem s) σ)
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64) :
    BufViewA (L.mem s) σ.machineState.underlyingMemory buf sbo := by
  cases sbo with
  | none => subst buf; exact bufViewA_none _ _
  | some sb => exact hE.bufView hBuf.1 hBuf.2

private theorem tcbWritePrefixHeapA (σ : State Unit) (dest caller : U64) (x src : Tcb)
    (hne : caller ≠ dest) (hSrc : σ.kheap (specPtr caller) = some (.tcb src)) :
    let σ' := Notif.updK σ (specPtr dest) (.tcb x)
    σ'.kheap (specPtr dest) = some (.tcb x) ∧ σ'.kheap (specPtr caller) = some (.tcb src) := by
  dsimp only
  rw [Notif.updK_kheap, Function.update_self, Function.update_of_ne (fun he => hne (specPtr_inj he))]
  exact ⟨rfl, hSrc⟩

variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
variable {dest caller buf p : U64} {sbo : Option ObjRef} {src : Tcb} {um : Word → Word8}

private def WritePrefixInv (rs : List Register) (offset : Nat) (x : Tcb) (n : Nat) (s : S) : Prop :=
  ∃ σ : State Unit,
    EpStateRel T E R Bf (L.mem s) σ ∧ SR s σ ∧
    σ.kheap (specPtr caller) = some (.tcb src) ∧
    σ.kheap (specPtr dest) = some (.tcb (tcbWritePrefixA (p != 0#u64) rs offset
      (specArgA src.tcbArch.tcbContext.userRegs sbo um) x n)) ∧
    σ.machineState.underlyingMemory = um ∧ vcpu.bound st s dest = ok p

set_option trace.profiler true in
private theorem tcbWritePrefixStepA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (ht : dest ∈ T) (hc : caller ∈ T) (hne : caller ≠ dest)
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (rs : List Register) (offset : Nat) (x : Tcb) (s : S) (j arg : U64)
    (hIndex : j.val < rs.length) (hArg : arg.val = j.val + offset) (hSmall : arg.val < 127)
    (hI : WritePrefixInv (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
      (dest := dest) (caller := caller) (p := p) (sbo := sbo) (src := src) (um := um) rs offset x j.val s) :
    (do
      let raw ← msg.syscall_arg st s caller buf arg
      let reg := regIdxA rs[j.val]
      let sanitised ← regs.sanitise_for_tcb st s dest reg raw
      obj.Tcb.set_reg st dest s reg sanitised) ⦃ s' =>
      WritePrefixInv (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
        (dest := dest) (caller := caller) (p := p) (sbo := sbo) (src := src) (um := um) rs offset x (j.val + 1) s' ⦄ := by
  obtain ⟨σ, hE, hS, hSrc, hDest, hMem, hVcpu⟩ := hI
  let r := rs[j.val]
  let old := tcbWritePrefixA (p != 0#u64) rs offset (specArgA src.tcbArch.tcbContext.userRegs sbo um) x j.val
  let v : U64 := ⟨fl4SanitiseRegister (p != 0#u64) r
    (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory arg.val)⟩
  let s' := L.wr s (Endp.regA dest (regIdxA r)) v
  let x' := Notif.setReg old r v.bv
  let σ' := Notif.updK σ (specPtr dest) (.tcb x')
  have hStep := tcbWriteRegister_argumentA O P hE hS ht hc hDest hSrc (tcbArgBufferViewA hE hBuf) hSmall
    (r := r) (guest := (p != 0#u64)) (fun _ => ⟨p, hVcpu, rfl⟩)
  change _ = ok s' ∧ _ ∧ EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' at hStep
  obtain ⟨hRun, _, hE', hS'⟩ := hStep
  rw [hRun, WP.spec_ok]
  have hDst : x' = tcbWritePrefixA (p != 0#u64) rs offset
      (specArgA src.tcbArch.tcbContext.userRegs sbo um) x (j.val + 1) := by
    change Notif.setReg old r (fl4SanitiseRegister (p != 0#u64) r
      (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory arg.val)) = _
    rw [hMem, hArg, tcbWritePrefixA]
    simp only [List.getD_eq_getElem _ _ hIndex]
    rfl
  have hk := tcbWritePrefixHeapA σ dest caller x' src hne hSrc
  have hLink : vcpu.bound st s' dest = ok p := (tcbVcpuLinkRegFrameA s (P.tcb dest ht) r v).trans hVcpu
  refine ⟨σ', hE', hS', hk.2, ?_, hMem, hLink⟩
  rw [← hDst]
  exact hk.1

set_option trace.profiler true in
/-- Both extracted loops preserve the caller's argument snapshot and the
    VCPU link while refining the exact frame prefix followed by the GP prefix. -/
theorem tcbWriteRegisters_prefixA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} {x : Tcb} {count : U64}
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ)
    (ht : dest ∈ T) (hc : caller ∈ T) (hne : caller ≠ dest)
    (hDest : σ.kheap (specPtr dest) = some (.tcb x)) (hSrc : σ.kheap (specPtr caller) = some (.tcb src))
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (hVcpu : vcpu.bound st s dest = ok p) :
    let args := specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory
    let frame := tcbWritePrefixA (p != 0#u64) frameRegisters 2 args x (min frameRegisters.length count.val)
    let gp := tcbWritePrefixA (p != 0#u64) gpRegisters 19 args frame (min gpRegisters.length (count.val - 17))
    (do
      let sFrame ← tcb.write_registers_loop0 st s dest buf caller count 0#u64
      tcb.write_registers_loop1 st sFrame dest buf caller count 0#u64) ⦃ sFinal =>
      ∃ σFinal : State Unit,
        EpStateRel T E R Bf (L.mem sFinal) σFinal ∧ SR sFinal σFinal ∧
        σFinal.kheap (specPtr caller) = some (.tcb src) ∧ σFinal.kheap (specPtr dest) = some (.tcb gp) ∧
        σFinal.machineState.underlyingMemory = σ.machineState.underlyingMemory ∧ vcpu.bound st sFinal dest = ok p ⦄ := by
  dsimp only
  let I := WritePrefixInv (st := st) (T := T) (E := E) (R := R) (Bf := Bf) (SR := SR)
    (dest := dest) (caller := caller) (p := p) (sbo := sbo) (src := src) (um := σ.machineState.underlyingMemory)
  have hStart : I frameRegisters 2 x 0 s := ⟨σ, hE, hS, hSrc, hDest, rfl, hVcpu⟩
  have hFrame := tcbWriteRegisters_frameLoopA (count := count) (dest := dest) (buf := buf)
    (caller := caller) hStart (fun s' j arg hj _ ha hI =>
      tcbWritePrefixStepA O P ht hc hne hBuf frameRegisters 2 x s' j arg hj ha (by
        have hLen : frameRegisters.length = 17 := rfl
        omega) hI)
  refine WP.spec_bind hFrame ?_
  intro sFrame hI
  let frame := tcbWritePrefixA (p != 0#u64) frameRegisters 2
    (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory) x
    (min frameRegisters.length count.val)
  have hGpStart : I gpRegisters 19 frame 0 sFrame := hI
  exact tcbWriteRegisters_gpLoopA (count := count) (dest := dest) (buf := buf)
    (caller := caller) hGpStart (fun s' j arg hj _ ha hJ =>
      tcbWritePrefixStepA O P ht hc hne hBuf gpRegisters 19 frame s' j arg hj ha (by
        have hLen : gpRegisters.length = 19 := rfl
        omega) hJ)

end
end Fl4ProofsA64.P3
