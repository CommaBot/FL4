/-
P1 (aarch64, delete hooks, contract §94): **`vcpu::cancel_run` keeps `SysL ∧ SymL`**, with a live VCPU run allowed.

* **`vcpu.cancel_run.sysL`**: MdbSusQ's `vcpu.cancel_run.dmr` (the step is a `DMR t t` step) through MdbSspBind's
  `SysL.dfMDR`, the target `t` named by an `OS` slot. Also `BlkOK` and `RUN_VCPU` zero at the end.

Named premises: none. Case facts as MdbSusQ's `sched.suspend.dmr` (the target's run VCPU, if any, is a `Vc` VCPU).
New module.
-/
import Fl4ProofsA64.P1.MdbSusQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`vcpu::cancel_run t` keeps `SysL ∧ SymL`** (module docstring). -/
theorem vcpu.cancel_run.sysL {s : S} (a : A) (t : U64) (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) (h : BK s)
    (hSA : ScApart H.scs H.scBits OS) (h0 : H 0#u64 = none) (ht : t ∈ H.tcbs)
    (hp : ∀ k, H t = some k → ∃ x ∈ OS, NamesA (capA st s x) t k) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc) :
    vcpu.cancel_run st ar s a t ⦃ r => r.2 = a ∧ (BK r.1) ∧ L.mem r.1 (runVcpuA t) = 0#u64 ∧
      SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  have hW : ∀ b, VcW Vc b → b ∈ H.omega := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact (hVc v hv o ho h8).2.1
  refine WP.spec_mono (vcpu.cancel_run.dmr (p := t) (q := t) a t h h0 Y B.vr ht hrv hVc) ?_
  rintro ⟨s1, a1⟩ ⟨ea, h1, rv, d, -, -⟩
  have hS := SysL.dfMDR hH hO hV hW h hSA hp hp B d
  exact ⟨ea, h1, rv, hS.1, hS.2⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
