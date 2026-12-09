/-
P1 (aarch64, A64-P1 entry composition, E4): **the interrupt entry's S1a chain** (`syscall.handle_interrupt_entry`).

`handle_interrupt_entry` is `update_timestamp; check_budget; handle_interrupt; finish`. Composed from the chain stages:
`update_timestamp.chainD` (E3) → `check_budget` (on the **sufficient-budget path** `BudgetSuff`: `check_budget` reads and returns the same state, so the chain
state crosses it unchanged) → `handle_interrupt.chainD` (E3) → `syscall.finish.chain` (E2) → `S1aStepEnt.ofChain` (E1).
* `BudgetSuff`, `sched.check_budget.suff`: on a state whose current SC has sufficient budget `check_budget` returns that state.
* **`syscall.handle_interrupt_entry.chain`**: from `S1aChainD` at the entry, the run ends in `∃ Ac' Ub', S1aChain`.
* **`syscall.handle_interrupt_entry.ent`**: `S1aStepEnt` at the end (`UserOK` of the entry's user words kept).
Named premises: [P] `P0.ArchTotal`; per-run [S] (each is stated for the states this very run reaches, as an `= ok` guarded or `⦃ ⦄` fact, never over all
states): `BudgetSuff` after `update_timestamp` (the non-timeout path), `SysPlace` there and `RunVcpuInv` after `update_timestamp` / `handle_interrupt`.
`.ent` additionally: [S] the run keeps `ksb`. No new [J]/[W]. Not here (the VM-exit / timeout / syscall paths): the four terminal handler chains of E3
(`handle_recv`, `complete_run`, `handle_vgic_maintenance`, `handle_vppi_event`) end without `VKeep`, so they cannot be followed by `finish.chain`;
the one remaining gap for connecting them is `RpW → VKeep`.
-/
import Fl4ProofsA64.P1.S1aEntryStagesB
import Fl4ProofsA64.P1.S1aEntryKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The current SC has sufficient budget for the time consumed** (the non-timeout path of `check_budget`). -/
def BudgetSuff (s : S) (a : A) : Prop :=
  ∃ sc c, sched.cur_sc st s = ok sc ∧ sched.consumed st s = ok c ∧ sporadic.sufficient st ar s a sc c = ok true

theorem specEx {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **`check_budget` on the sufficient-budget path returns the same state and arch state.** -/
theorem sched.check_budget.suff {s : S} {a : A} (h : BudgetSuff st ar s a) :
    sched.check_budget st ar s a ⦃ r => r.2.1 = s ∧ r.2.2 = a ⦄ := by
  obtain ⟨sc, c, h1, h2, h3⟩ := h
  obtain ⟨b1, hb1, -⟩ := specEx (P0.sched.is_cur_domain_expired.p0 st s L.total)
  unfold sched.check_budget
  rw [h1]
  simp only [bind_ok]
  rw [h2]
  simp only [bind_ok]
  rw [h3]
  simp only [bind_ok, if_true, hb1]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry maps a chain state with `DelIn` to a chain state** (module docstring). The per-run premise `hpre` is a fact about the
states `update_timestamp` reaches from `s`: the budget suffices, the placement holds, `RunVcpuInv` holds, and the `handle_interrupt` that follows
(from that very state, `check_budget` keeping it) keeps `RunVcpuInv` for `finish`. -/
theorem syscall.handle_interrupt_entry.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      interrupt.handle_interrupt st ar s1 a1 irq ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  unfold syscall.handle_interrupt_entry
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainD hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨Ub1, hs1, D1⟩, hsuf, Pz, hRV1, hhi⟩ := h1
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s2, a2⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  refine WP.spec_bind (WP.spec_and (interrupt.handle_interrupt.chainD hA a2 irq D1 Pz hRV1) hhi) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ub3, hs3, D3⟩, hRV3⟩ := h3
  refine WP.spec_mono (syscall.finish.chain hA a3 D3 hRV3) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact ⟨Ac', Ub', fun x hx => hs1 (hs3 (hs hx)), c⟩

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry's `S1aStepEnt`** (`S1aStepEnt.ofChain`; [S] the run keeps `ksb`, so the entry's user words stay `UserOK`). -/
theorem syscall.handle_interrupt_entry.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) {U : Set U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧
      interrupt.handle_interrupt st ar s1 a1 irq ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    (hksb : syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.handle_interrupt_entry.chain hA a irq D hpre) hksb) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
