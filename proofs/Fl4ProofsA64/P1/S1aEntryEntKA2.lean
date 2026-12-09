/-
P1 (aarch64, Wave 19 slot 5, part 2): **the VCPU entries' `S1aStepEnt` without `[S] hksb`** (prefix `eek_`, over `S1aEntryEntKA`).

* `eek_vgic_chainDK`: `vcpu.handle_vgic_maintenance.chainD` with `S1aKD` (every branch is the identity or `handle_fault.chainDK`).
* `eek_completeRun_chainDK`: `vcpu.complete_run.chainD` with the kernel base kept (the `ArmVsK` of `ArmQIAt.ofRunW0`).
* **`syscall.handle_vgic_maintenance_entry.chainK` / `.entK`**, **`syscall.handle_vcpu_fault.chainK` / `.entK`**,
  **`syscall.handle_vcpu_run_exit.chainK` / `.entK`**, **`syscall.handle_vcpu_run_vppi.chainK` / `.entK`**: the `.chain` statements with
  `L.ksb s' = L.ksb s` added, and the `.ent` statements of `S1aEntryEntA` with `hksb` dropped (every other premise verbatim).
Named premises: [P] `P0.ArchTotal`; the per-run `hpre` of the original `.ent`. No [S] `hksb`, no new [J]/[W]/[S]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryEntKA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

/-! ## The VGIC maintenance entry -/

/-- **`syscall.handle_vgic_maintenance_entry`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vgic_maintenance_entry.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vgic_maintenance_entry.chainK hA a eisr D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-! ## The vCPU-fault entry -/

/-- **`syscall.handle_vcpu_fault`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_fault.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_fault.chainK hA a hsr D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-! ## `complete_run` and the run-exit entries -/

/-- **`syscall.handle_vcpu_run_exit`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_run_exit.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_run_exit.chainK hA a stop w1 w2 w3 D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-- **`syscall.handle_vcpu_run_vppi`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vcpu_run_vppi.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ Runnable (L.mem s1 (stA (L.curW s1))) ∧
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ s2, (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vcpu_run_vppi.chainK hA a irq_id D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
