/-
P1 (aarch64, A64-P1 entry composition, Wave-12 slot 4): **the remaining non-call entry tops into `syscall.finish.chain`** (prefix `rpwvg_`).

All of these run `budget_ok` (`update_timestamp; check_budget_restart`) before their fault. `syscall.budget_ok.chainD` takes the run through it on the
sufficient-budget path (`BudgetSuff`, as the interrupt entry: `check_budget_restart_suf` makes it `ok (true, s, a)`); each entry then hands the chain
state to `handle_fault.chainD` and `finish.chain`.
* `syscall.handle_user_exception.chain`, `syscall.handle_vm_fault.chain`: `budget_ok`, `cur_thread`, `handle_fault.chainD`, `finish.chain`.
* `syscall.unknown_syscall_fault.chain` (`fast = false`, the entry's fault arm): the same, then `ok (false, _, _)`.
* `syscall.handle_vcpu_fault.chain`: also the `FAULT_IP := NEXT_IP` register write, an `RpWV.dmd` step (`regW_all`, `DMD.ofFld`).
Per-run premises as `S1aEntryTop`: facts about the states this very run reaches (`⦃ ⦄` / `= ok`), never over all states; the `handle_fault` that
follows keeps `RunVcpuInv`. No new `[S]`. New file only.
Wave 21 (rule R): also hosts the `ksb`-keeping twins `eek_fault_finK`, `handle_user_exception.chainK`, `handle_vm_fault.chainK`, `handle_vcpu_fault.chainK`, `unknown_syscall_fault.chainK` (moved from `S1aEntryEntKA` / `EntKA2` / `S1aEntrySysUnkA`); `budget_ok.chainD`, `rpwvg_fault_fin` and the matching `.chain`s are their corollaries. Imports `S1aKsbBase`.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVE
import Fl4ProofsA64.P1.FastVmLocal
import Fl4ProofsA64.P1.S1aKsbBase

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **`budget_ok` on the sufficient-budget path maps a chain state with `DelIn` to one** (it answers `true`; `Q` rides along). -/
theorem syscall.budget_ok.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) {Q : S → A → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧ Q s1 a1 ⦄) :
    syscall.budget_ok st ar s a ⦃ b s' a' => b = true ∧ ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ Q s' a' ⦄ := by
  refine WP.spec_mono (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s', a'⟩ ⟨hb, ⟨Ub', hs, D', -⟩, hQ⟩
  exact ⟨hb, Ub', hs, D', hQ⟩

/-- **The fault, then `finish`, with the kernel base kept** (twin of `rpwvg_fault_fin`: `handle_fault.chainDK`, `finish.chainK`). -/
theorem eek_fault_finK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (f : error.Fault) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hhi : faults.handle_fault st ar s a (L.curW s) f ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄) :
    (do
      let (s2, a2) ← faults.handle_fault st ar s a (L.curW s) f
      syscall.finish st ar s2 a2) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a (L.curW s) f D Pz hc hrun hRV) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chainK hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs3 (hs hx), c, k.trans k3⟩

/-! ## The interrupt entry -/

/-- **The fault, then `finish`: the shared tail of the entries** (`handle_fault.chainD`, `finish.chain`). -/
theorem rpwvg_fault_fin (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (f : error.Fault)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hhi : faults.handle_fault st ar s a (L.curW s) f ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄) :
    (do
      let (s2, a2) ← faults.handle_fault st ar s a (L.curW s) f
      syscall.finish st ar s2 a2) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (eek_fault_finK hA a f D Pz hc hrun hRV hhi) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The user-exception entry maps a chain state with `DelIn` to a chain state, the kernel base kept.** -/
theorem syscall.handle_user_exception.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UserException number code) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_user_exception
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, Pz, hc, hrun, hRV1, hhi⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_mono (eek_fault_finK hA a1 _ D1 Pz hc hrun hRV1 hhi) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs hx), c, k.trans k1⟩

set_option maxHeartbeats 16000000 in
/-- **The user-exception entry maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_user_exception.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UserException number code) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_user_exception.chainK hA a number code D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The VM-fault entry maps a chain state with `DelIn` to a chain state, the kernel base kept** (the instruction flag is any `Bool`). -/
theorem syscall.handle_vm_fault.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ i : Bool, faults.handle_fault st ar s1 a1 (L.curW s1) (.VmFault addr code i) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vm_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, Pz, hc, hrun, hRV1, hhi⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  step as ⟨i, ei⟩
  simp only [lift, vspace.vm_fault, bind_ok]
  refine WP.spec_mono (eek_fault_finK hA a1 _ D1 Pz hc hrun hRV1 (hhi _)) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs hx), c, k.trans k1⟩

set_option maxHeartbeats 16000000 in
/-- **The VM-fault entry maps a chain state with `DelIn` to a chain state** (the `VmFault` word's instruction flag is any `Bool`). -/
theorem syscall.handle_vm_fault.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ i : Bool, faults.handle_fault st ar s1 a1 (L.curW s1) (.VmFault addr code i) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vm_fault.chainK hA a addr code D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The unknown-syscall fault arm (`fast = false`) maps a chain state with `DelIn` to one, the kernel base kept** (`finish.chainKD`). -/
theorem syscall.unknown_syscall_fault.chainKD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.unknown_syscall_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, Pz, hc, hrun, hRV1, hhi⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a1 _ _ D1 Pz hc hrun hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩ := h3
  refine WP.spec_bind (syscall.finish.chainKD hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c, k.trans (k3.trans k1)⟩

set_option maxHeartbeats 16000000 in
/-- **The unknown-syscall fault arm (`fast = false`) maps a chain state to a chain state, the kernel base kept** (the corollary of `chainKD`). -/
theorem syscall.unknown_syscall_fault.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ :=
  WP.spec_mono (syscall.unknown_syscall_fault.chainKD hA a number D hpre) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', hs, c, k⟩ := h
    exact ⟨Ac', Ub', hs, c.ch, k⟩

set_option maxHeartbeats 16000000 in
/-- **The unknown-syscall fault arm (`fast = false`) maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.unknown_syscall_fault.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UnknownSyscall number) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.unknown_syscall_fault.chainK hA a number D hpre) ?_
  rintro ⟨b, s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

set_option maxHeartbeats 16000000 in
/-- **The vCPU-fault entry maps a chain state with `DelIn` to a chain state, the kernel base kept** (`RpW.dmdK`'s `ksb`). -/
theorem syscall.handle_vcpu_fault.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_vcpu_fault
  refine WP.spec_bind (syscall.budget_ok.chainDK hA a D hpre) ?_
  rintro ⟨b, s1, a1⟩ h1
  obtain ⟨hb, ⟨Ub1, hs1, D1, k1⟩, Pz, hreg⟩ := h1
  subst hb
  simp
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s1 := et
  subst et'
  refine WP.spec_bind hreg ?_
  intro next hset
  have I := D1.I
  have B := D1.ch.sys
  have Y := D1.ch.sym
  have hb1 := D1.ch.blk
  have hc0 := D1.ch.hc0
  have hks := D1.ch.hks
  have h0 := B.ly.h0
  have q := hb1.1.choose_spec.choose_spec
  have hct : L.curW s1 ∈ H.tcbs := q.curT
  refine WP.spec_bind (WP.spec_and (obj.Tcb.set_reg.wrK s1 _ layout.reg.FAULT_IP next (q.tcbs _ hct)
    (by simp [layout.reg.FAULT_IP])) hset) ?_
  rintro s3 ⟨⟨K, hK, e3⟩, hcb, hrun3, hRV3, hhf⟩
  subst e3
  have hKb : K.val < 3328 := by
    have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
    omega
  obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := next) hb1 hct (by omega) hKb (by omega)
  have d2 : DMD st H Cs 0#u64 s1 (L.wr s1 (wa (L.curW s1) K) next) :=
    DMD.ofFld 0#u64 hb1 h0 Y B.vr ((writesIn_wr (field_aligned (q.tcbs _ hct) (by omega) (by omega))).mono
      fun b e => ⟨_, hct, K, by omega, by omega, by omega, by unfold LvO; omega, by omega, by omega, by omega, e⟩)
  have hp : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk _ => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s1 s1 := RpWV.start B Y hb1
  obtain ⟨R3, k3⟩ := W0.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d2 h2
  have W3 := W0.dmd I hc0 hks hp d2 h2
  obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D1 W3 (IrqN.ofK I rfl R3.ksb I.irq k3)
  have Pz3 := SysPlace.ofXfer Pz R3.sys.sys.stz.1.1.mdbS R3.xs R3.ksb
  refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a1 _ _ D3 Pz3 hcb hrun3 hRV3) hhf) ?_
  rintro ⟨s4, a4⟩ h4
  simp only [WP.uncurry'_pair] at h4
  obtain ⟨⟨Ub4, hs4, D4, k4⟩, hRV4⟩ := h4
  refine WP.spec_mono (syscall.finish.chainK hA a4 D4 hRV4) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs4 (hs hx))), c, k.trans (k4.trans (R3.ksb.trans k1))⟩

set_option maxHeartbeats 16000000 in
/-- **The vCPU-fault entry maps a chain state with `DelIn` to a chain state** (the `FAULT_IP := NEXT_IP` write is an `RpWV.dmd` step). -/
theorem syscall.handle_vcpu_fault.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (hsr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      obj.Tcb.reg st (L.curW s1) s1 layout.reg.NEXT_IP ⦃ next =>
        obj.Tcb.set_reg st (L.curW s1) s1 layout.reg.FAULT_IP next ⦃ s3 =>
          CanBlock st H.tcbs Ac s3 (L.curW s1) ∧ L.mem s3 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s3 ∧
          faults.handle_fault st ar s3 a1 (L.curW s1) (.VcpuFault hsr) ⦃ s4 _ => RunVcpuInv st H.tcbs s4 ⦄ ⦄ ⦄ ⦄) :
    syscall.handle_vcpu_fault st ar s a hsr ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_vcpu_fault.chainK hA a hsr D hpre) ?_
  rintro ⟨s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
