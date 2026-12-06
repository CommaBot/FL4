/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 2): **a concrete `runningVM` + run-link world, at the VCPU slices.**

The world R: a store `sV` (`bst`, a word function), a spec state `σV`, and the ghosts `ZV`, with one thread `t` (`TS_RUNNING_VM`,
`RUN_VCPU = vc`), one VCPU `vc` (`RUN_CALLER = t`, unbound), one CNode `cn` whose slot 0 holds the `Vcpu vc` cap
(`VcpuRelA.live`). All addresses are in the canonical kernel window. This is the *slice* world of `witvs` (`w1v`): it is not
the `w1` boot world and it does not satisfy the whole record (`JStage3A`); `ZV.Cs = ∅`, `ZV.C = ∅`.

* `vmR_placed : VcPlacedA`, `vmR_core : VcpuCoreA`, `vmR_rel : VcpuRelA`, `vmR_sact : SActVmA σV`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64Wit3TopA
import Fl4ProofsA64.P3.VcpuRelA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.Vm
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## The addresses -/

def tN : Nat := 18446603336221196288 + 536870912
def vcN : Nat := 18446603336221196288 + 1073741824
def cnN : Nat := 18446603336221196288 + 1610612736
def kbN : Nat := 18446603336221196288 + 68719476736

def tV : U64 := bwv tN
def vcV : U64 := bwv vcN
def cnV : U64 := bwv cnN
def kbV : U64 := bwv kbN

theorem tV_val : tV.val = tN := bwv_val (by unfold tN; norm_num)
theorem vcV_val : vcV.val = vcN := bwv_val (by unfold vcN; norm_num)
theorem cnV_val : cnV.val = cnN := bwv_val (by unfold cnN; norm_num)
theorem kbV_val : kbV.val = kbN := bwv_val (by unfold kbN; norm_num)

theorem wav {x o : U64} (h : x.val + o.val < 2 ^ 64) : (wa x o).val = x.val + o.val := wadd_val h

/-! ## The spec state -/

def vcpuV : Fl4SpecA64.Vcpu :=
  { (default : Fl4SpecA64.Vcpu) with
    vcpuTcb := none
    vcpuVppiMasked := fun _ => false
    vcpuExt := { ExtVcpu.blank with runCaller := some (specPtr tV) } }

def tcbV : Fl4SpecA64.Tcb :=
  { rootTcbA with
    tcbState := .ext .runningVM
    tcbArch := { rootTcbA.tcbArch with tcbVcpu := none }
    tcbExt := { rootTcbA.tcbExt with tcbRunVcpu := some (specPtr vcV) } }

def khV : Fl4SpecA64.KHeap := fun p =>
  if p = specPtr tV then some (.tcb tcbV)
  else if p = specPtr vcV then some (.archObj (.vcpu vcpuV))
  else none

def σ0 : Fl4SpecA64.State Unit := witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ (fun _ => 0#u64)

def σV : Fl4SpecA64.State Unit :=
  { σ0 with kheap := khV, curThread := specPtr tV, schedulerAction := .resumeCurThread,
    archState := { σ0.archState with armCurrentVcpu := none } }

/-! ## The store -/

def capW : BitVec 64 × BitVec 64 := Fl4ProofsA64.P1.CapRt.encodeF (.Vcpu vcV)

def mW (n : Nat) : U64 :=
  if vcN + 64 ≤ n ∧ n < vcN + 64 + 512 ∧ n % 8 = 0 then ⟨fl4VcpuRegGet vcpuV ((n - vcN - 64) / 8)⟩
  else if n = tN + 3328 then 8#u64
  else if n = tN + 3672 then vcV
  else if n = vcN + 24 then tV
  else if n = cnN then ⟨capW.1⟩
  else if n = cnN + 8 then ⟨capW.2⟩
  else 0#u64

def mV (b : U64) : U64 := mW b.val

def sV : BS := ⟨mV, kbV, 0#u64⟩

/-! ## The ghosts -/

def thV : TypedHeapA := fun p =>
  if p = tV then some .tcb else if p = cnV then some (.cnode 1) else if p = vcV then some (.other 4096) else none

def ZV : XSetsA :=
  { witZA with th := thV, T := {tV}, C := ∅, Cs := ∅, V := {vcV}, Pp := ∅, S1 := ∅, Y := ∅ }

def OSV : Set U64 := {cnV}

end

end Fl4ProofsA64.P3.Wit.Vm
