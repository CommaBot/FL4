/-
P3 (line mmuAD, Wave 3 finish-fact families, first Lean check): the FaultTcbsS / NtfnQB-EpQB / IfLiveT
bundles across the VM report hooks `vmReportF` and `vcpuDetachF` (spec only). A `runningVM` thread becomes
`running`: the strong `FaultTcbsS` gives it no fault (`runningVM` is not a fault state), `liveSt` and `runnable`
include `runningVM`, so no new premise.
-/
import Fl4Proofs.P3.SpecInvAll
import Fl4Proofs.P3.VmPerfRvm
import Fl4Proofs.P3.VirtNoRunF
import Fl4Proofs.P3.VmFinFamTac
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec

noncomputable section

set_option maxHeartbeats 1000000

open Fl4Proofs.P3 Fl4Proofs.P3.VirtNoRunF Fl4Proofs.P3.VirtReportEq

variable {L K : List ObjRef}

/-! ## The generic detach combinator -/

/-- `vcpuDetachF t` keeps `P` when the VCPU update keeps `P` and `vmReportF t 0` keeps `P` from a `P` state where `t` is
`runningVM` (the guard of the report). One use per invariant bundle. -/
theorem ik_vcpuDetachF_gen {P : State Unit → Prop} (t : ObjRef) (hUpd : ∀ v g, IK P (vcpuUpdate (Z := Unit) v g))
    (hRep : ∀ σ, P σ → (∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbState = .runningVM) →
      ∀ y ∈ (vmReportF (Z := Unit) t 0 σ).1, P y.2) : IK P (vcpuDetachF (Z := Unit) t) := by
  intro σ hσ y hy
  unfold vcpuDetachF at hy
  rw [nd_bind_one (getTcbVcpu_eq σ t)] at hy
  cases hv : tcbVcpuOf σ t with
  | none =>
    rw [hv] at hy
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy
    exact hσ
  | some v =>
    rw [hv] at hy
    dsimp only at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨e2, xt, hk, e1⟩ := PPS.getThreadState_mem hz
    dsimp only at hy
    obtain ⟨w, hw, hy⟩ := hy
    rw [e2] at hw
    have hP : P w.2 := by
      unfold NonDet.when at hw
      by_cases hs : z.1 = .runningVM
      · rw [if_pos hs] at hw
        exact hRep σ hσ ⟨xt, hk, e1.trans hs⟩ w hw
      · rw [if_neg hs] at hw
        obtain rfl := Set.mem_singleton_iff.1 hw
        exact hσ
    exact hUpd v _ w.2 hP y hy

/-! ## FaultTcbsS -/

theorem ft_getVcpuV (v : ObjRef) : FTK L (getVcpu (Z := Unit) v) :=
  Fl4Proofs.P3.ik_of_keepSt (Fl4Proofs.P3.keepSt_getVcpu v) _
macro_rules | `(tactic| ft_leaf) => `(tactic| with_reducible exact ft_getVcpuV _)

theorem ft_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : FTK L (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu; ftl_auto
macro_rules | `(tactic| ft_leaf) => `(tactic| with_reducible exact ft_vcpuUpdateV _ _)

/-- `set_thread_state` of a thread `t ∈ L` (known to have no fault). -/
macro_rules | `(tactic| ft_leaf) => `(tactic| ((with_reducible refine ft_setThreadState _ _ (Or.inr ?_)); assumption))

theorem ft_vmReportF (t : ObjRef) (b : Word) (h : t ∈ L) : FTK L (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  ftl_auto

theorem ik_fts_of_ftl {α : Type} {m : NonDet (State Unit) α} (h : FTK [] m) : IK FaultTcbsS m :=
  fun σ hσ x hx => (FTL.nil_iff _).1 (h σ ((FTL.nil_iff σ).2 hσ) x hx)

/-- **`FaultTcbsS` across `vcpuDetachF`**: a `runningVM` thread has no fault (it is no fault state), so the report's
`Running` keeps the invariant. -/
theorem fts_vcpuDetachF (t : ObjRef) : IK FaultTcbsS (vcpuDetachF (Z := Unit) t) := by
  refine ik_vcpuDetachF_gen t (fun v g => ik_fts_of_ftl (ft_vcpuUpdateV v g)) fun σ hσ ⟨x, hx, hs⟩ y hy => ?_
  have hL : FTL [t] σ := fun p x' hp => ⟨hσ p x' hp, fun hm => by
    obtain rfl := List.mem_singleton.1 hm
    obtain rfl : x' = x := by rw [hx] at hp; exact (KernelObject.tcb.inj (Option.some.inj hp)).symm
    by_contra hf
    have := hσ p x' hx hf
    rw [hs] at this
    exact this⟩
  have h2 := ft_vmReportF (L := [t]) t 0 (List.mem_singleton_self t) σ hL y hy
  exact fun p x' hp hf => (h2 p x' hp).1 hf

/-! ## NtfnQB / EpQB -/

theorem nq_getVcpuV (v : ObjRef) : NQK K (getVcpu (Z := Unit) v) :=
  Fl4Proofs.P3.ik_of_keepSt (Fl4Proofs.P3.keepSt_getVcpu v) _
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_getVcpuV _)

theorem nq_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : NQK K (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu; nq_auto
macro_rules | `(tactic| nq_leaf) => `(tactic| with_reducible exact nq_vcpuUpdateV _ _)

theorem nq_vmReportF (t : ObjRef) (b : Word) (h : t ∈ K) : NQK K (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  nq_auto

/-- **`NQ K` across `vcpuDetachF`**: a `runningVM` thread is in no queue (not blocked), so it joins `K`. -/
theorem nq_vcpuDetachF (t : ObjRef) : NQK K (vcpuDetachF (Z := Unit) t) := by
  refine ik_vcpuDetachF_gen t (fun v g => nq_vcpuUpdateV v g) fun σ hσ ⟨x, hx, hs⟩ y hy => ?_
  exact nq_tail (nq_vmReportF (K := t :: K) t 0 (List.mem_cons_self ..) σ
    (nq_consR hσ hx (by rw [hs]; simp [isBoN]) (by rw [hs]; simp [epBlocked])) y hy)

/-! ## IfLiveT -/

theorem il_getVcpuV (v : ObjRef) : ILK K (getVcpu (Z := Unit) v) :=
  Fl4Proofs.P3.ik_of_keepSt (Fl4Proofs.P3.keepSt_getVcpu v) _
macro_rules | `(tactic| il_leaf) => `(tactic| with_reducible exact il_getVcpuV _)

theorem il_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : ILK K (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu; il_auto
macro_rules | `(tactic| il_leaf) => `(tactic| with_reducible exact il_vcpuUpdateV _ _)

theorem il_vmReportF (t : ObjRef) (b : Word) (h : t ∈ K) : ILK K (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  il_auto

/-- **`IL K` across `vcpuDetachF`**: `runningVM` is live, so the thread holds a thread cap and joins `K`. -/
theorem il_vcpuDetachF (t : ObjRef) : ILK K (vcpuDetachF (Z := Unit) t) := by
  refine ik_vcpuDetachF_gen t (fun v g => il_vcpuUpdateV v g) fun σ hσ ⟨x, hx, hs⟩ y hy => ?_
  exact ikp_ilcons (K := K) hx (by rw [hs]; trivial) (il_vmReportF (K := t :: K) t 0 (List.mem_cons_self ..)) hσ y hy

end

end Fl4Proofs.P3.SInv
