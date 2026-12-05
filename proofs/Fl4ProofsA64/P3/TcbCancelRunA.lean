/-
P3 (AArch64): `vcpu::cancel_run` under the frozen no-live-run selector.

[S] (TCB contract, "Quiet local view and S4"): a suspended thread has no live run link, its
`RUN_VCPU` word is zero. Then FL4's `cancel_run` writes nothing and, with the joint VCPU
relation's `tcbRunVcpu = optRefA (RUN_VCPU)` (`VcpuCoreA.tcb`), l4v-side `fl4CancelRun` is the
identity: `cancel_run_quietA`, `fl4CancelRun_quietA`. The live branch is the S4 seam.
-/
import Fl4ProofsA64.P3.ScFinishVcpuA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4Spec Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem cancel_run_quietA (s : S) (a : A) (t : U64) (h0 : L.mem s (runVcpuA t) = 0#u64) :
    vcpu.cancel_run st ar s a t = ok (s, a) := by
  have h0' : L.mem s (core.num.U64.wrapping_add t 3672#u64) = 0#u64 := h0
  unfold vcpu.cancel_run
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift, L.read_eq, h0', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

end

theorem fl4CancelRun_quietA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (h : x.tcbExt.tcbRunVcpu = none) :
    fl4CancelRun (Z := Unit) t σ = ({((), σ)}, False) := by
  unfold fl4CancelRun getRunVcpu
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), h]
  rfl

end
end Fl4ProofsA64.P3
