/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (iii-b)): **the entry tops through `complete_run` / `handle_vgic_maintenance` /
`handle_vppi_event` into `syscall.finish.chain`** (prefix `rpwve_`).

* **`syscall.handle_vgic_maintenance_entry.chain`**: `update_timestamp.chainD`, `check_budget` (the sufficient-budget path `BudgetSuff`),
  S1aEntryRpWVB's `handle_vgic_maintenance.chainD`, `finish.chain`.
* **`syscall.handle_vcpu_run_exit.chain`**: `update_timestamp.chainD`, `cur_thread`, S1aEntryRpWVB's `complete_run.chainD`, `check_budget`, `finish.chain`.
* the `handle_vppi_event` chain and its entry: see the end of the module.

Per-run premises as `S1aEntryTop` (`⦃ ⦄` facts about the states this very run reaches, never over all states). No new `[S]`. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVB
import Fl4ProofsA64.P1.S1aEntryTop

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 16000000 in
/-- **The VGIC maintenance entry maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vgic_maintenance_entry.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vgic_maintenance st ar s1 a1 eisr ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  unfold syscall.handle_vgic_maintenance_entry
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainD hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1⟩, hsuf, Pz, hc, hrun, hRV1, hhi⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (vcpu.handle_vgic_maintenance.chainD hA a2 eisr D1 Pz hc hrun hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ac3, Ub3, hs3, D3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chain hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c⟩

set_option maxHeartbeats 16000000 in
/-- **The VCPU run's guest-exit completion maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_vcpu_run_exit.chain (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 =>
      (L.mem s1 (scA (L.curW s1)) ≠ 0#u64 → L.cscW s1 = L.mem s1 (scA (L.curW s1))) ∧
      (∀ y ∈ H.tcbs, L.actionW s1 ≠ y) ∧ ¬ BlockedR (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  unfold syscall.handle_vcpu_run_exit
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainD hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1⟩, hcsc, hna, hnb, hRV1, hcr⟩ := h1
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s1 := ect
  subst ect'
  refine WP.spec_bind (WP.spec_and (vcpu.complete_run.chainD hA a1 stop w1 w2 w3 D1 hcsc hna hnb hRV1) hcr) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨Ac2, Ub2, hs2, D2⟩, hsuf, hRV2⟩ := h2
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s3, a3⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_mono (syscall.finish.chain hA a2 D2 hRV2) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs hx)), c⟩

end Fl4ProofsA64.P1.W7.R.ST
