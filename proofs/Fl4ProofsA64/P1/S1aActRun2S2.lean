import Fl4ProofsA64.P1.S1aActCloseS2
import Fl4ProofsA64.P1.S1aActYieldPlace

/-!
P1 (aarch64, Wave 32 slot 3): **a run of two entries from the concrete state `S2`, the second an interrupt entry (the sufficient-budget branch).**

`s2_run_exists` (S1aActCloseS2) shows a one-entry run from `S2`: the first `Yield`. The exit state `s'` of that entry is an existential (`spec_exists_u`), so what the
second entry needs of `s'` must come from the entry's post-condition:
* **`sched.update_timestamp.place`**: `update_timestamp` from a chain state with `SysPlace` ends in a state with `SysPlace` (`update_timestamp.keepS`) and [J] `RunVcpuInv`
  (`update_timestamp.rvSt`).
* **`s2_run2_suff`**: there is an exit state `s'` of the first `Yield` (the run `S1aRunK.first`) such that, **for every arch state `a1` at which `update_timestamp`
  leaves `BudgetSuff`**, the run extends by the `intrExit` constructor (an interrupt entry from the exit state, no user step, no `idle ≠ cur`) to a run of two entries.
  The `SysPlace` of the second entry's per-run premise is the first entry's exit `SysPlace` (S1aActYieldPlace) carried over `update_timestamp`.

**Not closed (`[V?]`)**: whether `BudgetSuff` holds at `s'` is the hypothesis `hsuf` of the second conjunct: the current thread of `s'` is not identified (a round-robin
root whose refill head stays sufficient, or the idle thread whose refills carry no invariant here), so the sufficient-budget branch is a premise, not a
theorem; its negation is `intrExhExit` of S1aActIntrExh (Wave 32 slot 5, `idle ≠ cur` branch). Premises: [P] `Wit2.OpaqueWA`; witness parameters of `s2_run_exists`. No `[S]`/`[W]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **`update_timestamp` keeps `SysPlace` and [J] `RunVcpuInv`** (module docstring). -/
theorem sched.update_timestamp.place (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hRV : RunVcpuInv st H.tcbs s) :
    sched.update_timestamp st ar s a ⦃ s1 _ => SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      RunVcpuInv st H.tcbs s1 ⦄ := by
  have C := D.ch
  have hT := sched.update_timestamp.chainDK hA a D
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap C.del.os
    C.hc0 C.del.vr C.del.wu
  have q := C.blk.1.choose_spec.choose_spec
  refine WP.spec_mono (WP.spec_and (WP.spec_and hT hK) (sched.update_timestamp.rvSt hA a q.tcbs (q.nodes _ q.cur))) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, hr⟩
  exact ⟨Pz.keepO ok k2, hRV.rvSt hr⟩

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

/-- **A run from `S2` to `s'`** (the `S1aRunK` of `s2_run_exists`). -/
abbrev S2Run (r mt sl : U64) (uw : U64 → U64) (s' : BS) : Prop :=
  S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) (witS r wNow mt sl uw) s'

/-- **A run of two entries from `S2`: the first `Yield`, then an interrupt entry, under the sufficient-budget hypothesis** (module docstring): the first entry is the `Yield` syscall `syscall bst AR1 (witS r wNow mt sl uw) a SysYield false = ok (x, s', a')`, the second the interrupt entry
`handle_interrupt_entry s' a1 irq = ok (s'', a'')`, and `S2Run s''` is the `S1aRunK` that ends with the `intrExit` constructor over the run to `s'`. -/
theorem s2_run2_suff (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    ∃ s' : BS, (∃ x a', syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysYield false = ok (x, s', a')) ∧
      S2Run r mt sl uw s' ∧
    ∀ a1 : WA, sched.update_timestamp bst AR1 s' a1 ⦃ s1 a1' => BudgetSuff bst AR1 s1 a1' ⦄ → -- audit:sat-ok a1 is the arch state of the second entry, the hypothesis is the branch condition BudgetSuff [V?] (not witnessed at S2)
      ∃ (irq : U64) (s'' : BS) (a'' : WA), syscall.handle_interrupt_entry bst AR1 s' a1 irq = ok (s'', a'') ∧
        S2Run r mt sl uw s'' := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hpre := s2_prefixB (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have hspec := WP.spec_and (syscall.syscall.yield.entD Wit2.ar1_total a D Pz hU hC ni hRV hpre)
    (syscall.syscall.yield.place Wit2.ar1_total a D Pz hU hC ni hRV hpre)
  obtain ⟨⟨x, s', a'⟩, e, h⟩ := spec_exists_u hspec
  simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩, Pz'⟩ := h
  have Run1 : S2Run r mt sl uw s' := S1aRunK.first Pz (S1aStepAny.sys (S1aEntryOK.yield hpre) e)
  refine ⟨s', ⟨x, a', e⟩, Run1, fun a1 hsuf => ?_⟩
  have hpre2 : sched.update_timestamp bst AR1 s' a1 ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧
      SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
        witExtra (bwv (RRb + 64)) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ⦄ := WP.spec_mono (WP.spec_and hsuf (sched.update_timestamp.place Wit2.ar1_total a1 c Pz' hrv))
    fun r h => by
      obtain ⟨s1, a1'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨⟨s'', a''⟩, e2, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (S1aExitState.intr (s := s') Wit2.ar1_total a1 0#u64 ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩ hpre2) fun _ _ => trivial)
  exact ⟨0#u64, s'', a'', e2, S1aRunK.intrExit Run1 hpre2 e2⟩

end

end Fl4ProofsA64.P3.Wit
