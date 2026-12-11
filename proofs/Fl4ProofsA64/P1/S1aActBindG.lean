import Fl4ProofsA64.P1.S1aActComp3
import Fl4ProofsA64.P1.ScratchPreG

/-!
P1 (aarch64, Wave 36 slot 5): **`bind_tcb` keeps `SchedAct`, without `RUN_VCPU t = 0`** (`schedcontext.bind_tcb.schedActG`).

`bind_tcb.schedAct` (`S1aActComp3`) with the front half taken from S3's `bind_tcb.preG` (`MdbSspBind`: the two writes, `migrate_tcb` and the unblock check for a target whose run VCPU may be set: `hrv : ≠ 0 → ∈ Vc`, `hVc`) instead of `bind_tcb.pre` (`hrv = 0`);
the tail (`resume.schedAct`, `enqueue.schedAct`, `reschedule_required.schedAct`) is `schedAct`'s, at the `BlkOK` instance `BK`.
Premises: `preG`'s (the `BlkOK` and symmetry facts, `hrv`, `hVc`, `hti`) and `SchedAct`. No [S]/[J]/[W]. Not covered: the invariants other than `SchedAct`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

namespace W7
namespace R
namespace ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64} {Vc : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`bind_tcb` keeps `SchedAct`** (module docstring). -/
theorem schedcontext.bind_tcb.schedActG (hA : P0.ArchTotal ar) {s : S} (a : A) (sc t : U64)
    (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (ht : t ∈ H.tcbs) (hsc : sc ∈ H.scs) (hsc0 : sc ≠ 0#u64)
    (ht0 : L.mem s (scA t) = 0#u64) (hc0 : L.mem s (scTcbA sc) = 0#u64)
    (hbA : BlockedR (L.mem s (stA t)) → sc ∈ Ac) (hti : L.idleW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) (hs : SchedAct st s) :
    schedcontext.bind_tcb st ar s a sc t ⦃ r => SchedAct st r.1 ⦄ := by
  have hB := h.2.1
  have hna : L.actionW s ≠ t := fun e => hB.act (e ▸ ht) (by rw [e]; exact ht0)
  -- at the resume action the bound thread is not current: it has no SC before the bind
  have hnc : L.actionW s = 0#u64 → L.curW s ≠ t := fun h0 e => hB.resume h0 (by rw [e]; exact ht0)
  unfold schedcontext.bind_tcb
  refine schedcontext.bind_tcb.preG hA a sc t h h0 Y VR ht hsc hsc0 ht0 hc0 hbA hti hrv hVc _ _ ?_
  intro s4 a1 h4' sc4 ea4 ec4 ei4 st4 iq4 d4 rv4
  have hs4 : SchedAct st s4 := hs.keep' (Or.inl ea4) ec4 ei4 st4 iq4
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id h4'
  have tc4 : L.mem s4 (scTcbA sc) = t := by
    have := (hX4.2.2.bound t ht (by rw [sc4]; exact hsc0)).2.1; rwa [sc4] at this
  have hsc' : sc ≠ 0#u64 → L.mem s4 (scTcbA sc) ≠ 0#u64 →
      L.mem s4 (scTcbA sc) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s4 (scCoreA sc) ∧ L.mem s4 (scCoreA sc) ∈ Cs ∧
        L.actionW s4 ≠ L.mem s4 (scTcbA sc) := fun _ _ => by
    rw [tc4]
    exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 sc hsc).2.1, hX4.2.2.core sc hsc, by rw [ea4]; exact hna⟩
  have hne4 : L.actionW s4 = 0#u64 → L.curW s4 ≠ L.mem s4 (scTcbA sc) := fun h0 e =>
    hnc (by rw [← ea4]; exact h0) (by rw [← ec4, e, tc4])
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.allF hA s4 a1 sc Q4 R4 h4 hB4 hX4 hSg4 hS4 hsc')
    (schedcontext.resume.schedAct hA s4 a1 sc Q4 R4 h4 hSg4 hsc' hs4 hne4)) ?_
  rintro ⟨s5, a2⟩ ⟨⟨Q5, R5, h5, hB5, hX5, hSg5, f5, ea5, ec5, -⟩, hs5⟩
  try simp only [WP.uncurry'_pair] at hs5 ⊢
  have hS5 := hS4.fr f5
  step with sched.is_schedulable.spec' as ⟨b3, eb3⟩
  split
  · rename_i hb3
    obtain ⟨hrun, hbd, hrl, hrm⟩ := eb3 hb3
    have hA5 : L.mem s5 (scA t) ∈ Ac := (hS5.act _ (hX5.2.2.bound t ht hbd).1).2 hrm
    have hcur5 : L.curW s5 = t → L.actionW s5 ≠ 0#u64 := fun e h0 =>
      hnc (by rw [← ea4, ← ea5]; exact h0) (by rw [← ec4, ← ec5]; exact e)
    refine WP.spec_bind (WP.spec_and (sched.enqueue.sch s5 t Q5 R5 h5 hB5 hSg5 ht (fun _ => hrl) (fun _ => hrun)
      (fun _ => hbd) (fun _ => hA5))
      (sched.enqueue.schedAct (Sg := H.frame) s5 t Q5 R5 h5 hSg5 ht hs5 hcur5)) ?_
    rintro s6 ⟨⟨⟨⟨Q6, R6, h6⟩, hB6, f6⟩, -, -, -⟩, hs6⟩
    refine WP.spec_bind (sched.reschedule_required.schedAct (Sg := H.frame) s6 Q6 R6 h6 hB6 (hSg5.fr f6)) ?_
    intro s7 h7
    exact (WP.spec_ok _).2 h7
  · exact (WP.spec_ok _).2 hs5


end

end ST
end R
end W7

end Fl4ProofsA64.P1
