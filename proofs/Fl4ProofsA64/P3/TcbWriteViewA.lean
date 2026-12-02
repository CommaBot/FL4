/-
P3 (AArch64): the WriteRegisters loops over the merged views.

* **`tcbWriteRegisters_viewsLoopA`**: both register loops keep every merged view, and the abstract
  state is the exact register prefix of the destination.

No named premise.
-/
import Fl4ProofsA64.P3.TcbRegViewA
import Fl4ProofsA64.P3.TcbInvokeWritePrefixA
import Fl4ProofsA64.P3.TcbInvokeWriteSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

section
attribute [local irreducible] tcbWritePrefixA
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private def WriteViewInv (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (σ0 : State Unit)
    (dest caller p : U64) (src : Tcb) (y : Tcb) (s : S) : Prop :=
  TcbIpcViewsA st Z m κ N E R Bf stack s (Notif.updK σ0 (specPtr dest) (.tcb y)) ∧
    (Notif.updK σ0 (specPtr dest) (.tcb y)).kheap (specPtr caller) = some (.tcb src) ∧
    vcpu.bound st s dest = ok p

private theorem tcbWriteViewStepA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {stack : U64 → List U64} {σ0 : State Unit} {dest caller buf p : U64} {sbo : Option ObjRef}
    {src : Tcb} (ht : dest ∈ Z.T) (hc : caller ∈ Z.T) (hne : caller ≠ dest)
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (rs : List Register) (offset : Nat) (x : Tcb) (s : S) (j arg : U64)
    (hIndex : j.val < rs.length) (hArg : arg.val = j.val + offset) (hSmall : arg.val < 127)
    (hI : WriteViewInv st Z m κ N E R Bf stack σ0 dest caller p src
      (tcbWritePrefixA (p != 0#u64) rs offset
        (specArgA src.tcbArch.tcbContext.userRegs sbo σ0.machineState.underlyingMemory) x j.val) s) :
    (do
      let raw ← msg.syscall_arg st s caller buf arg
      let reg := regIdxA rs[j.val]
      let sanitised ← regs.sanitise_for_tcb st s dest reg raw
      obj.Tcb.set_reg st dest s reg sanitised) ⦃ s' =>
      WriteViewInv st Z m κ N E R Bf stack σ0 dest caller p src
        (tcbWritePrefixA (p != 0#u64) rs offset
          (specArgA src.tcbArch.tcbContext.userRegs sbo σ0.machineState.underlyingMemory) x (j.val + 1)) s' ⦄ := by
  obtain ⟨V, hSrc, hVcpu⟩ := hI
  let args := specArgA src.tcbArch.tcbContext.userRegs sbo σ0.machineState.underlyingMemory
  let old := tcbWritePrefixA (p != 0#u64) rs offset args x j.val
  let σ := Notif.updK σ0 (specPtr dest) (.tcb old)
  have hDest : σ.kheap (specPtr dest) = some (.tcb old) := by
    show (Notif.updK σ0 (specPtr dest) (.tcb old)).kheap (specPtr dest) = _
    rw [Notif.updK_kheap, Function.update_self]
  have hBufV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf sbo := by
    cases sbo with
    | none => subst buf; exact bufViewA_none _ _
    | some sb => exact V.ep.bufView hBuf.1 hBuf.2
  have O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hStep := tcbWriteRegister_argumentA O hP.e V.ep V.rel ht hc hDest hSrc hBufV hSmall
    (r := rs[j.val]) (guest := (p != 0#u64)) (fun _ => ⟨p, hVcpu, rfl⟩)
  let v : U64 := ⟨fl4SanitiseRegister (p != 0#u64) rs[j.val]
    (specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory arg.val)⟩
  have hRun := hStep.1
  rw [hRun, WP.spec_ok]
  have V' := tcbRegWrite_viewsA hP P V ht hDest rs[j.val] v
  have hNew : Notif.setReg old rs[j.val] v.bv =
      tcbWritePrefixA (p != 0#u64) rs offset args x (j.val + 1) := by
    show Notif.setReg old rs[j.val] (fl4SanitiseRegister (p != 0#u64) rs[j.val]
      (args arg.val)) = _
    rw [hArg, tcbWritePrefixA]
    simp only [List.getD_eq_getElem _ _ hIndex]
    rfl
  have hUpd : Notif.updK σ (specPtr dest) (.tcb (Notif.setReg old rs[j.val] v.bv)) =
      Notif.updK σ0 (specPtr dest) (.tcb (tcbWritePrefixA (p != 0#u64) rs offset args x (j.val + 1))) := by
    rw [hNew]
    simp only [σ, Notif.updK, Function.update_idem]
  rw [hUpd] at V'
  have hne' : specPtr caller ≠ specPtr dest := fun e => hne (specPtr_inj e)
  refine ⟨V', ?_, (tcbVcpuLinkRegFrameA s (hP.e.tcb dest ht) rs[j.val] v).trans hVcpu⟩
  rw [Notif.updK_kheap, Function.update_of_ne hne']
  rw [Notif.updK_kheap, Function.update_of_ne hne'] at hSrc
  exact hSrc

private def WriteViewPrefixInv (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (σ0 : State Unit)
    (dest caller p : U64) (src : Tcb) (args : Nat → Word) (rs : List Register) (offset : Nat) (x : Tcb)
    (n : Nat) (s : S) : Prop :=
  WriteViewInv st Z m κ N E R Bf stack σ0 dest caller p src
    (tcbWritePrefixA (p != 0#u64) rs offset args x n) s

/-- **Both WriteRegisters loops keep the merged views.** -/
theorem tcbWriteRegisters_viewsLoopA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {dest caller buf p count : U64} {sbo : Option ObjRef}
    {src x : Tcb} (ht : dest ∈ Z.T) (hc : caller ∈ Z.T) (hne : caller ≠ dest)
    (hDest : σ.kheap (specPtr dest) = some (.tcb x)) (hSrc : σ.kheap (specPtr caller) = some (.tcb src))
    (hBuf : match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (hVcpu : vcpu.bound st s dest = ok p) :
    let args := specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory
    let frame := tcbWritePrefixA (p != 0#u64) frameRegisters 2 args x (min frameRegisters.length count.val)
    let gp := tcbWritePrefixA (p != 0#u64) gpRegisters 19 args frame (min gpRegisters.length (count.val - 17))
    (do
      let sFrame ← tcb.write_registers_loop0 st s dest buf caller count 0#u64
      tcb.write_registers_loop1 st sFrame dest buf caller count 0#u64) ⦃ sFinal =>
      TcbIpcViewsA st Z m κ N E R Bf stack sFinal (Notif.updK σ (specPtr dest) (.tcb gp)) ⦄ := by
  dsimp only
  have h0 : Notif.updK σ (specPtr dest) (.tcb x) = σ := updK_selfA hDest
  let args := specArgA src.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory
  have hBase : WriteViewInv st Z m κ N E R Bf stack σ dest caller p src x s := by
    refine ⟨?_, ?_, hVcpu⟩
    · rw [h0]; exact V
    · rw [h0]; exact hSrc
  have hStart : WriteViewPrefixInv st Z m κ N E R Bf stack σ dest caller p src args frameRegisters 2 x 0 s := by
    unfold WriteViewPrefixInv
    rw [tcbWritePrefixA]
    exact hBase
  have hFrame := tcbWriteRegisters_frameLoopA (count := count) (dest := dest) (buf := buf)
    (caller := caller)
    (I := WriteViewPrefixInv st Z m κ N E R Bf stack σ dest caller p src args frameRegisters 2 x)
    hStart (fun s' j arg hj _ ha hI =>
      tcbWriteViewStepA hP P ht hc hne hBuf frameRegisters 2 x s' j arg hj ha (by
        have hLen : frameRegisters.length = 17 := rfl
        omega) hI)
  refine WP.spec_bind hFrame ?_
  intro sFrame hI
  let frame := tcbWritePrefixA (p != 0#u64) frameRegisters 2 args x (min frameRegisters.length count.val)
  have hGpStart : WriteViewPrefixInv st Z m κ N E R Bf stack σ dest caller p src args gpRegisters 19 frame 0
      sFrame := by
    unfold WriteViewPrefixInv
    rw [tcbWritePrefixA]
    exact hI
  refine WP.spec_mono (tcbWriteRegisters_gpLoopA (count := count) (dest := dest) (buf := buf)
    (caller := caller)
    (I := WriteViewPrefixInv st Z m κ N E R Bf stack σ dest caller p src args gpRegisters 19 frame)
    hGpStart (fun s' j arg hj _ ha hJ =>
      tcbWriteViewStepA hP P ht hc hne hBuf gpRegisters 19 frame s' j arg hj ha (by
        have hLen : gpRegisters.length = 19 := rfl
        omega) hJ)) ?_
  intro sGp h
  exact h.1

end
end
end Fl4ProofsA64.P3.Endp
