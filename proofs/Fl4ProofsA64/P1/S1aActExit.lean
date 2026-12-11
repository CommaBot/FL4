import Fl4ProofsA64.P1.S1aActEntD
import Fl4ProofsA64.P1.S1aActUserB

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **the two-entry composition `Yield; user; Yield`** (leaf; the first composition theorem).

* **`S1aEntryState extra slot s`**: what `yield.entD` starts from — the chain with `DelIn` (some `Ac`, `Ub`), the invoked slot's `SysPlace` (`extra`, `slot`: the
  next entry's per-run argument), `UserOK`, `CurRun`, `idle ≠ cur`, [J] `RunVcpuInv`.
* **`S1aExitState s'`**: what `yield.entD` ends in — the chain with `DelIn` (some `Ac'`, `Ub'`), `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv`.
* **`S1aExitState.user`**: an exit state, `idle ≠ cur` (the next entry is not from the idle thread: a condition on the way the next entry is taken, like `nvm`,
  `S1aActNvm`), a user step on frame memory (`S1aActUserB`: a set `W ⊆ Uq` of live frame words, **[W]** the user writes only such words) and the next entry's
  `SysPlace` give an entry state.
* **`yield.user.yield`**: `Yield; user; Yield`: after the first `Yield` entry from an entry state, every user step on frame memory and every next `Yield` entry (its
  own clock and flag premise) ends in an exit state.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (inside the states); each entry's clock and flag premise; [W] `hW` (the user's write set); `SysPlace` and `idle ≠ cur`
at the second entry. The user step is a `WritesIn`: it leaves every word outside `W` unchanged, so it does not change the saved register context in the
current thread's TCB, the CPU or the kernel-state base, and contains no interrupt or preemption (saving the registers at a trap is not modelled). The second entry
uses the same `extra` and `slot` as the first. No theorem here shows that some state satisfies `S1aEntryState`. No `[S]`. The state definitions carry no `Ub` / `Ac`: the shrinking column set and the SC set of one entry are existentials of the next.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The state a `Yield` entry starts from** (module docstring). -/
def S1aEntryState {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt U : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (K : capability.Cap → Prop) (Ty : S → Prop) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) : Prop :=
  (∃ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) ∧
    SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot ∧ UserOK st H.tcbs Cs H.omega H U s ∧
    CurRun st s ∧ L.idleW s ≠ L.curW s ∧ RunVcpuInv st H.tcbs s

/-- **The state a `Yield` entry ends in** (module docstring). -/
def S1aExitState {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Pt Pp Tb Hr Te Kt U : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) : Prop :=
  (∃ (Ac Ub : Set U64), S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) ∧
    S1aStepEnt st H Cs OS U ia ie s ∧ SchedAct st s ∧ CurRun st s ∧ RunVcpuInv st H.tcbs s

/-- **A user step on frame memory takes an exit state to an entry state** (module docstring; [W] `hW`). -/
theorem S1aExitState.user {s s' : S} (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s)
    (ni : L.idleW s ≠ L.curW s) {W : Set U64} (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b)
    (w : WritesIn st s s' (fun b => b ∈ W)) (hP : SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot) :
    S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s' := by
  obtain ⟨⟨Ac, Ub, D⟩, hSE, -, hC, hRV⟩ := E
  obtain ⟨⟨Ub', -, D'⟩, hU', hC', ni', hRV'⟩ := S1aUserStepB.entry D hSE.2.2.2.2.1 hC ni hRV hW w
  exact ⟨⟨Ac, Ub', D'⟩, hP, hU', hC', ni', hRV'⟩

/-- **`Yield; user; Yield`** (module docstring). -/
theorem syscall.syscall.yield.user.yield (hA : P0.ArchTotal ar) {s : S} (a : A)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      L.idleW s' ≠ L.curW s' → ∀ {W : Set U64}, (∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s' b) →
        ∀ s'' : S, WritesIn st s' s'' (fun b => b ∈ W) →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s'' extra slot → ∀ a2 : A,
          (obj.Tcb.reg st (L.curW s'') s'' layout.reg.NEXT_IP ⦃ next =>
            obj.Tcb.set_reg st (L.curW s'') s'' layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
              obj.Tcb.flags st (L.curW s'') s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
                sched.update_timestamp st ar s1 a2 ⦃ s2 a3 => BudgetSuff st ar s2 a3 ⦄ ⦄ ⦄ ⦄) →
          syscall.syscall st ar s'' a2 fl4_abi.syscall.SysYield false ⦃ _ s3 _ =>
            S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s3 ⦄ ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
  refine WP.spec_mono (syscall.syscall.yield.entD hA a D Pz hU hC ni hRV hpre) fun r h => ?_
  obtain ⟨x, y, z⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨hSE, hsa, hcr, hrv⟩, hch⟩ := h
  intro ni' W hW s'' w hP a2 hpre2
  have E1 : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty y :=
    ⟨by obtain ⟨Ac', Ub', -, c⟩ := hch; exact ⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩
  obtain ⟨⟨Ac2, Ub2, D2⟩, hP2, hU2, hC2, ni2, hRV2⟩ := S1aExitState.user (extra := extra) (slot := slot) E1 ni' hW w hP
  refine WP.spec_mono (syscall.syscall.yield.entD hA a2 D2 hP2 hU2 hC2 ni2 hRV2 hpre2) fun r2 h2 => ?_
  obtain ⟨x2, y2, z2⟩ := r2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨⟨hSE2, hsa2, hcr2, hrv2⟩, Ac3, Ub3, -, c3⟩ := h2
  exact ⟨⟨Ac3, Ub3, c3⟩, hSE2, hsa2, hcr2, hrv2⟩

end Fl4ProofsA64.P1.W7.R.ST
