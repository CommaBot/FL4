/-
P1 (aarch64, Wave 21 slot 1, rule R): **the kernel-base-keeping chain `S1aKD` and the three stage twins that sit below `S1aEntryRpWVG`**.
Moved here unchanged from `S1aKsbD` (same names, namespace and statements; `S1aKsbD` imports this file) so that `S1aEntryRpWVG` and the entries above it can host the
`ksb`-keeping twins and state their original theorems as one-line corollaries without an import cycle:
`S1aKD` (+ `refl` / `tr` / `mk`), `RpPI.ksb`, `S1aChainD.ofRpPIK`, `sched.update_timestamp.chainDK`, `syscall.budget_ok.chainDK`, `faults.handle_fault.chainDK`.
Named premises: none new ([P] `P0.ArchTotal` as the stages). No [J]/[W]/[S]; no free `∀ σ` hook.
-/
import Fl4ProofsA64.P1.S1aEntryStagesB
import Fl4ProofsA64.P1.S1aBudgetSuff
import Fl4ProofsA64.P1.S1aEntryRpWVD
import Fl4ProofsA64.P1.S1aCTime
import Fl4ProofsA64.P1.FastVmLocal

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The chain with `DelIn` and the kernel base kept** (module docstring). -/
def S1aKD (H : Heap) (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s0 s : S) : Prop :=
  ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s ∧ L.ksb s = L.ksb s0

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

theorem S1aKD.refl {s : S} (D : CD Ub s) : KD Ub s s := ⟨Ub, subset_rfl, D, rfl⟩

/-- **Compose**: a step from the middle state (with its own chain) after a step into it. -/
theorem S1aKD.tr {s0 s1 s2 : S} {Ub1 : Set U64} (hs : Ub1 ⊆ Ub) (k : L.ksb s1 = L.ksb s0) (h : KD Ub1 s1 s2) :
    KD Ub s0 s2 :=
  let ⟨Ub2, h2, D2, k2⟩ := h
  ⟨Ub2, h2.trans hs, D2, k2.trans k⟩

theorem S1aKD.mk {s0 s : S} (h : ∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s) (k : L.ksb s = L.ksb s0) : KD Ub s0 s :=
  let ⟨Ub', hs, D'⟩ := h
  ⟨Ub', hs, D', k⟩

/-- **`RpPI`'s kernel-base fact** (the `ksb` field of its `RpPost`). -/
theorem RpPI.ksb {s0 s : S} (P : RpPI st H Cs OS Vc ia ie Ac s0 s) : L.ksb s = L.ksb s0 :=
  P.1.2.2.2.2.1.1.1

theorem S1aChainD.ofRpPIK {s0 s : S} (D : CD Ub s0) (P : RpPI st H Cs OS Vc ia ie Ac s0 s) : KD Ub s0 s :=
  S1aKD.mk (D.ofRpPI P) P.ksb

set_option maxHeartbeats 8000000 in
theorem sched.update_timestamp.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) :
    sched.update_timestamp st ar s a ⦃ s' _ => KD Ub s s' ⦄ := by
  have C := D.ch
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.chainD hA a D)
    (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  exact S1aKD.mk hh.1 hh.2.1.2.2.1.1

set_option maxHeartbeats 8000000 in
theorem syscall.budget_ok.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) {Q : S → A → Prop} (D : CD Ub s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => BudgetSuff st ar s1 a1 ∧ Q s1 a1 ⦄) :
    syscall.budget_ok st ar s a ⦃ b s' a' => b = true ∧ KD Ub s s' ∧ Q s' a' ⦄ := by
  unfold syscall.budget_ok
  refine WP.spec_bind (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨K1, hsuf, hQ⟩ := h1
  obtain ⟨sc, c, e1, e2, e3⟩ := hsuf
  have e := Fl4ProofsA64.P1.check_budget_restart_suf ar e1 e2 e3
  simp [e]
  exact ⟨K1, hQ⟩

theorem faults.handle_fault.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (i : U64) (f : error.Fault) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s) :
    faults.handle_fault st ar s a i f ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (faults.handle_fault.rpwv hA a i f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks D.I.irq
    hc hrun hRV) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact D.ofRpPIK P

end Fl4ProofsA64.P1.W7.R.ST
