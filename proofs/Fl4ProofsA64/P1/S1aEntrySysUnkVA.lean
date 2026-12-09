/-
P1 (aarch64, A64-P1 entry composition, Wave 15 slot 4): **`handle_unknown_syscall` on `SysVMEnter`** (closes one of the two `[S]` exclusions of `S1aEntrySysUnkA`).

On A64 `vcpu.enter` is the identity (`fl4-core/src/arch/aarch64/vcpu.rs`: `ok (_s, _a)`), so the `SysVMEnter` arm is
`virtualization`, `vcpu.bound` (a read), `budget_ok.chainD`, the identity, `finish.chain`; with no virtualization or no bound VCPU it is `unknown_syscall_fault.chain`.
No `Vcpu` write, so no new walk bundle.
Named premises: [P] `P0.ArchTotal`; per-run nested `⦃ ⦄` facts about the states this run reaches (`UnkPreV`: the budget fact with `RunVcpuInv`, and the fault facts
of `unknown_syscall_fault.chain`). Not built as a witness (the same open item as `UnkPre`). No new [J]/[W]/[S]; no free `∀ σ` hook.
New file only; `S1aEntrySysUnkA` is untouched.
Wave 21 (rule R): also hosts `handle_unknown_syscall.chainVK` (moved from `S1aKsbUnkB`); `chainV` is its corollary.
-/
import Fl4ProofsA64.P1.S1aEntrySysUnkA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- The unknown-syscall fault's per-run fact (`unknown_syscall_fault.chain`'s premise). -/
def UnkFaultFact (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (H : Heap) (Ac Cs OS : Set U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (number : Std.I64) (s : S) (a : A) : Prop :=
  sched.update_timestamp st ar s a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
    SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
    L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ∧
    faults.handle_fault st ar s2 a2 (L.curW s2) (.UnknownSyscall (IScalar.hcast .U64 number)) ⦃ s3 _ =>
      RunVcpuInv st H.tcbs s3 ⦄ ⦄

/-- **The per-run premise of the `SysVMEnter` arm** (module docstring). -/
def UnkPreV (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (H : Heap) (Ac Cs OS : Set U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (number : Std.I64) (s : S) (a : A) : Prop :=
  ar.virtualization a ⦃ i =>
    (i != 0#u64 → vcpu.bound st s (L.curW s) ⦃ i1 =>
      (i1 != 0#u64 → sched.update_timestamp st ar s a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ⦄) ∧
      (i1 = 0#u64 → UnkFaultFact st ar H Ac Cs OS extra slot number s a) ⦄) ∧
    (i = 0#u64 → UnkFaultFact st ar H Ac Cs OS extra slot number s a) ⦄

theorem vm_ne : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugPutChar ∧
    fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugDumpScheduler ∧
    fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysSetTLSBase ∧
    fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugNameThread := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SysDebugPutChar, fl4_abi.syscall.SysDebugDumpScheduler,
      fl4_abi.syscall.SysSetTLSBase, fl4_abi.syscall.SysDebugNameThread]
    decide

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`) on `SysVMEnter` maps a chain state to a chain state, the kernel base kept.** -/
theorem syscall.handle_unknown_syscall.chainVK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hV : number = fl4_abi.syscall.SysVMEnter)
    (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPreV st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨nPC, nDS, nTLS, nNT⟩ := vm_ne
  have nPC' : number ≠ fl4_abi.syscall.SysDebugPutChar := by rw [hV]; exact nPC
  have nDS' : number ≠ fl4_abi.syscall.SysDebugDumpScheduler := by rw [hV]; exact nDS
  have nTLS' : number ≠ fl4_abi.syscall.SysSetTLSBase := by rw [hV]; exact nTLS
  have nNT' : number ≠ fl4_abi.syscall.SysDebugNameThread := by rw [hV]; exact nNT
  have eP : fl4_abi.config.PRINTING = true := by simp [fl4_abi.config.PRINTING]
  have eD : fl4_abi.config.DEBUG_BUILD = true := by simp [fl4_abi.config.DEBUG_BUILD]
  have eT : fl4_abi.config.SET_TLS_BASE_SELF = true := by simp [fl4_abi.config.SET_TLS_BASE_SELF]
  unfold syscall.handle_unknown_syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  simp only [eP, eD, eT, ↓reduceIte]
  rw [if_neg nPC', if_neg nDS']
  refine WP.spec_bind (syscall.debug_syscall.chainDK hA a number nNT' D Pz) ?_
  rintro ⟨b, s1, a1⟩ ⟨hT, hF⟩
  cases b
  swap
  · obtain ⟨Ub', hs, D', k⟩ := hT rfl
    exact (WP.spec_ok _).2 ⟨Ac, _, hs, D'.ch, k⟩
  obtain ⟨e1, e2⟩ := hF rfl
  subst e1 e2
  simp only [Bool.false_eq_true, ↓reduceIte, if_neg nTLS', if_pos hV]
  refine WP.spec_bind hpre ?_
  intro i ⟨hv1, hv0⟩
  by_cases hi : (i != 0#u64) = true
  · rw [if_pos hi]
    refine WP.spec_bind (hv1 hi) ?_
    intro i1 ⟨hb1, hb0⟩
    by_cases hb : (i1 != 0#u64) = true
    · rw [if_pos hb]
      refine WP.spec_bind (syscall.budget_ok.chainDK hA a1 D (hb1 hb)) ?_
      rintro ⟨b', s2, a2⟩ ⟨hb', ⟨Ub2, hs2, D2, k2⟩, hRV⟩
      subst hb'
      refine WP.spec_bind (Pₘ := fun r : S × A => r.1 = s2 ∧ r.2 = a2) ((WP.spec_ok _).2 ⟨rfl, rfl⟩) ?_
      rintro ⟨s3, a3⟩ ⟨e3, e4⟩
      obtain rfl : s3 = s2 := e3
      obtain rfl : a3 = a2 := e4
      refine WP.spec_bind (syscall.finish.chainK hA _ D2 hRV) ?_
      rintro ⟨s4, a4⟩ h
      simp only [WP.uncurry'_pair] at h
      obtain ⟨Ac', Ub', hs, c, k⟩ := h
      exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs2 (hs hx), c, k.trans k2⟩
    · rw [if_neg hb]
      have hb0' : i1 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hb)
      simp only [lift, bind_ok]
      exact syscall.unknown_syscall_fault.chainK hA _ _ D (hb0 hb0')
  · rw [if_neg hi]
    have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simpa using hi)
    simp only [lift, bind_ok]
    exact syscall.unknown_syscall_fault.chainK hA _ _ D (hv0 hi0)

set_option maxHeartbeats 16000000 in
/-- **`handle_unknown_syscall` (`fast = false`) on `SysVMEnter` maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_unknown_syscall.chainV (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64) (hV : number = fl4_abi.syscall.SysVMEnter)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPreV st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.handle_unknown_syscall.chainVK hA a number hV D Pz hpre) ?_
  rintro ⟨b, s', a'⟩ ⟨Ac', Ub', hs, c, -⟩
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
