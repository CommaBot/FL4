/-
P1 (aarch64, Wave 19 slot 5, part 3): **the vPPI event entry's `S1aStepEnt` without `[S] hksb`** (prefix `eek_`, over `S1aEntryEntKA2`).

* `eek_vppi_chainDK`: `vcpu.handle_vppi_event.chainD` with `L.ksb s' = L.ksb s` (the same proof: `handle_fault.chainDK` at the chain state
  rebuilt after the `VPPI_MASKED` write, whose `RpW` carries `ksb`; the identity branches are `rfl`).
* **`syscall.handle_vppi_event_entry.chainK` / `.entK`**: the `.chain` statement with `L.ksb s' = L.ksb s` added, and the statement of
  `S1aEntryEntA`'s `.ent` with `hksb` dropped (every other premise verbatim).
Named premises: [P] `P0.ArchTotal`; the per-run `hpre` of the original `.ent`. No [S] `hksb`, no new [J]/[W]/[S]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryEntKA2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **`syscall.handle_vppi_event_entry`'s `S1aStepEnt` without `[S] hksb`** (the statement of `.ent`, `hksb` dropped). -/
theorem syscall.handle_vppi_event_entry.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ CanBlock st H.tcbs Ac s1 (L.curW s1) ∧
      Runnable (L.mem s1 (stA (L.curW s1))) ∧ RunVcpuInv st H.tcbs s1 ∧
      vcpu.handle_vppi_event st ar s1 a1 irq_id ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.handle_vppi_event_entry st ar s a irq_id ⦃ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.handle_vppi_event_entry.chainK hA a irq_id D hpre) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
