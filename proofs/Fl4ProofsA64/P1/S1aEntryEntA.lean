/-
P1 (aarch64, A64-P1 entry composition, Wave 13 slot 1, stage 1a): **the eight Wave 11–12 entry chains as `.ent` theorems**.

`syscall.{handle_vgic_maintenance_entry, handle_vcpu_run_exit, handle_vppi_event_entry, handle_user_exception, handle_vm_fault, unknown_syscall_fault,
handle_vcpu_fault, handle_vcpu_run_vppi}.ent`: each is the entry's `.chain` (S1aEntryRpWVE/G/H) lifted by `S1aStepEnt.ofChain` exactly as
`syscall.handle_interrupt_entry.ent` (S1aEntryTop). Premises: those of the `.chain` theorem (per-run `hpre`, `P0.ArchTotal`), plus `UserOK` of the entry's
user words and [S] the run keeps `ksb`. 0 new [S], no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVF
import Fl4ProofsA64.P1.S1aEntryRpWVG
import Fl4ProofsA64.P1.S1aEntryRpWVH

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vgic_maintenance_entry`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vgic_maintenance_entry.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vgic_maintenance_entry.chain hA a eisr D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vcpu_run_exit`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vcpu_run_exit.ent (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vcpu_run_exit.chain hA a stop w1 w2 w3 D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vppi_event_entry`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vppi_event_entry.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      Runnable (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vppi_event_entry.chain hA a irq_id D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_user_exception`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_user_exception.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UserException number code) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_user_exception st ar s a number code ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_user_exception.chain hA a number code D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vm_fault`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vm_fault.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ i : Bool, faults.handle_fault st ar s1 a1 (L.curW s1) (.VmFault addr code i) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vm_fault.chain hA a addr code D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.unknown_syscall_fault`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.unknown_syscall_fault.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.unknown_syscall_fault.chain hA a number D hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vcpu_fault`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vcpu_fault.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vcpu_fault.chain hA a hsr D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 16000000 in
/-- **`syscall.handle_vcpu_run_vppi`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on the `.chain` theorem; [S] the run keeps `ksb`). -/
theorem syscall.handle_vcpu_run_vppi.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq_id : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ Runnable (L.mem s1 (stA (L.curW s1))) ∧
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ s2, (s2 = s1 ∨ ∃ v val, s2 = L.wr s1 (wa v vcpu.VPPI_MASKED) val) →
        machine.Store.cur_cpu st s2 ⦃ c => layout.irq.of irq_id c ⦃ i3 => machine.Arch.mask_irq ar a1 i3 true ⦃ a2 =>
          vcpu.complete_run st ar s2 a2 (L.curW s1) fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 ⦃ s3 a3 =>
            BudgetSuff st ar s3 a3 ∧ RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_vcpu_run_vppi st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_vcpu_run_vppi.chain hA a irq_id D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
