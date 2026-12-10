import Fl4ProofsA64.P1.S1aActEntVg

/-!
P1 (aarch64, Wave 30 slot 5): **the VCPU guest-exit entry with the exit chain** (prefix `enrn_`).

* **`syscall.handle_vcpu_run_exit.entD`**: `update_timestamp`, `complete_run` of the current thread (`eek_completeRun_chainDK`), `check_budget` (`BudgetSuff` makes it the identity),
  `finish` (`finish.entDK`). The three words `complete_run`'s chain lemma asks of the start state (`hcsc`, `hna`, `hnb`) come from `CurRun`.
* **`syscall.handle_vcpu_run_exit.exit`**: from an entry state, an exit state.

**Premises**: `UserOK`, the entry state's `CurRun`, and the per-run `hpre`: [J] `RunVcpuInv` after `update_timestamp` and after `complete_run`, `BudgetSuff` after
`complete_run`, and **one `[S]`**: `SchedAct` after `complete_run` (`complete_run` of the current thread in `TS_RUNNING_VM` ends in `set_thread_state TS_RUNNING`;
`complete_run.pre` exports the middle state but not the written `RUN_VCPU` word, and re-deriving `SchedAct` copies its ~85 lines). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **The VCPU guest-exit entry with the exit chain** (module docstring). -/
theorem syscall.handle_vcpu_run_exit.entD (hA : P0.ArchTotal ar) {s : S} (a : A) (stop w1 w2 w3 : U64) (D : CD Ub s)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ∧ SchedAct st s2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_vcpu_run_exit
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨Ub1, hs1, D1, k1⟩, hRV1, hcr⟩, ck⟩ := h1
  have C1 : CurRun st s1 := hC.of_keep ck
  have ni1 : L.idleW s1 ≠ L.curW s1 := by rw [ck.1, ck.2.1]; exact ni
  have f := C1 ni1
  have hna : ∀ y ∈ H.tcbs, L.actionW s1 ≠ y := fun y hy e =>
    ne0_of_heap D1.ch.sys.ly.h0 hy (by rw [← e]; exact f.1)
  have hnb : ¬ BlockedR (L.mem s1 (stA (L.curW s1))) := fun h => h.elim f.2.2.1 f.2.2.2.1
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s1 := ect
  subst ect'
  refine WP.spec_bind (WP.spec_and (eek_completeRun_chainDK hA a1 stop w1 w2 w3 D1 f.2.2.2.2.2.2 hna hnb hRV1) hcr) ?_
  rintro ⟨s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨⟨Ac2, Ub2, hs2, D2, k2⟩, hsuf, hRV2, hsA2⟩ := h2
  refine WP.spec_bind (sched.check_budget.suff hsuf) ?_
  rintro ⟨b, s3, a3⟩ ⟨e1, e2⟩
  simp only at e1 e2
  subst e1 e2
  exact WP.spec_mono (finish.entDK hA a3 D2 hRV2 hsA2 hU (k2.trans k1)) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Ac', Ub', fun x hx => hs1 (hs2 (hsub hx)), c⟩

/-- **The VCPU guest-exit entry from an entry state ends in an exit state** (module docstring; the `[S]` is in `hpre`). -/
theorem syscall.handle_vcpu_run_exit.exit (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (stop w1 w2 w3 : U64)
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => RunVcpuInv st H.tcbs s1 ∧
      vcpu.complete_run st ar s1 a1 (L.curW s1) stop w1 w2 w3 ⦃ s2 a2 =>
        BudgetSuff st ar s2 a2 ∧ RunVcpuInv st H.tcbs s2 ∧ SchedAct st s2 ⦄ ⦄) :
    syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3 ⦃ s' _ =>
      S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, hU, hC, ni, -⟩ := E
  refine WP.spec_mono (syscall.handle_vcpu_run_exit.entD hA a stop w1 w2 w3 D hU hC ni hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
