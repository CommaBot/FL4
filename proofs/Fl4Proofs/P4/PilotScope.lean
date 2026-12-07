/-
PILOT (not for merge). x86_64 P4: which of the nine `S3Ev` entries have their extended-spec outcome equal to a
plain-spec one under the native scope `virtKind = .none ∧ NR σ` (and `ScopeE8` for the system call).
-/
import Fl4Proofs.P3.VmEntryS3Outer
import Fl4Proofs.P3.VirtF13

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std fl4_core Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.VirtR7e

variable {S : Type} {st : machine.Store S} [P1.LawfulStore st] {A : Type}

theorem scope_user {n c : U64} {s : S} {σ σ' : State Unit} (hvk : virtKind = .none) (hs : NR σ)
    (h : S3Ev.Out (A := A) st (.user n c) s σ σ') :
    ((), σ') ∈ (fl4CallKernel (Z := Unit) true (.userLevelFault n.bv c.bv) σ).1 := by
  simp only [S3Ev.Out] at h
  rwa [VirtF13.fl4CallKernelVF_eqNR8 hvk _ _ _ _ hs (by intro c e; cases e)] at h

theorem scope_vmf {ad c : U64} {ft : VMFaultType} {s : S} {σ σ' : State Unit} (hvk : virtKind = .none) (hs : NR σ)
    (h : S3Ev.Out (A := A) st (.vmf ad c ft) s σ σ') :
    ((), σ') ∈ (fl4CallKernel (Z := Unit) true (.vmFaultEvent ft) σ).1 := by
  simp only [S3Ev.Out] at h
  rwa [VirtF13.fl4CallKernelVF_eqNR8 hvk _ _ _ _ hs (by intro c e; cases e)] at h

theorem scope_irq {a' : A} {w : U64} {s : S} {σ σ' : State Unit} (hvk : virtKind = .none) (hs : NR σ)
    (h : S3Ev.Out st (.irq a' w) s σ σ') : ((), σ') ∈ (fl4CallKernel (Z := Unit) true .interrupt σ).1 := by
  simp only [S3Ev.Out] at h
  rwa [VirtF13.fl4CallKernelVF_eqNR8 hvk _ _ _ _ hs (by intro c e; cases e)] at h

theorem scope_sys {n : I64} {c : Syscall} {s : S} {σ σ' : State Unit} (hvk : virtKind = .none) (hs : NR σ)
    (hr : VirtScope8.ScopeE8 c σ) (h : S3Ev.Out (A := A) st (.sys n c) s σ σ') :
    ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true c σ).1 := by
  simp only [S3Ev.Out] at h
  rwa [VirtF13.fl4KernelEntrySyscallVF_eqNR8 hvk _ _ _ _ hs hr] at h

/-- The VMEnter entry's `S3Pre` asks `isVmEnterCall = true`, which is false when `virtKind = .none`. -/
theorem scope_vmEnter_vacuous (hvk : virtKind = .none) {x : Word} {σ : State Unit} :
    isVmEnterCall (Z := Unit) x.toNat σ = false := by
  simp [isVmEnterCall, hvk]

end Fl4Proofs.P4
