/-
P1 (aarch64, Wave 19 slot 5): **the non-syscall entries' `S1aStepEnt` without `[S] hksb`** (prefix `eek_`).

The `.ent` theorems of `S1aEntryTop` / `S1aEntryEntA` carry `[S] hksb` (the run keeps `L.ksb`). Here the same runs are taken through
the kernel-base-keeping stages of `S1aKsbD` / `S1aKsbFin` (`update_timestamp.chainDK`, `budget_ok.chainDK`, `handle_fault.chainDK`,
`handle_interrupt.chainDK`, `finish.chainK`), so `L.ksb s' = L.ksb s` is proved, not assumed.
* `eek_fault_finK`: the shared tail `handle_fault; finish` with the kernel base kept (twin of `rpwvg_fault_fin`).
* **`syscall.handle_interrupt_entry.chainK` / `.entK`**, **`syscall.handle_user_exception.chainK` / `.entK`**,
  **`syscall.handle_vm_fault.chainK` / `.entK`**: the `.chain` / `.ent` statements with `L.ksb s' = L.ksb s` added to the chain post,
  and the `.ent` statements with `hksb` dropped (every other premise verbatim).
Named premises: [P] `P0.ArchTotal`; the per-run `hpre` of the original `.ent` (facts about the states this very run reaches). No [S] `hksb`,
no new [J]/[W]/[S]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbFin
import Fl4ProofsA64.P1.S1aEntryEntA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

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

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry maps a chain state with `DelIn` to a chain state, the kernel base kept** (`.chain` with `S1aKD` stages). -/
theorem syscall.handle_interrupt_entry.chainK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      interrupt.handle_interrupt st ar s1 a1 irq ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  unfold syscall.handle_interrupt_entry
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, hsuf, Pz, hRV1, hhi⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (interrupt.handle_interrupt.chainDK hA a2 irq D1 Pz hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chainK hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c, k.trans (k3.trans k1)⟩

/-- **The interrupt entry's `S1aStepEnt` without `[S] hksb`** (the statement of `syscall.handle_interrupt_entry.ent`, `hksb` dropped). -/
theorem syscall.handle_interrupt_entry.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) {U : Set U64}
    (D : CD Ub s)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      interrupt.handle_interrupt st ar s1 a1 irq ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_interrupt_entry.chainK hA a irq D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

/-! ## The user-exception and VM-fault entries -/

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

/-- **`syscall.handle_user_exception`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_user_exception.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number code : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      faults.handle_fault st ar s1 a1 (L.curW s1) (.UserException number code) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_user_exception st ar s a number code ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_user_exception.chainK hA a number code D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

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

/-- **`syscall.handle_vm_fault`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vm_fault.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (addr code : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      L.mem s1 (stA (L.curW s1)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s1 ∧
      ∀ i : Bool, faults.handle_fault st ar s1 a1 (L.curW s1) (.VmFault addr code i) ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vm_fault st ar s a addr code ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vm_fault.chainK hA a addr code D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
