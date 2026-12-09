/-
P1 (aarch64, Wave 18 slot 1, stage 1a part 3): **`finish` and `after_invocation` with the kernel base kept**.

* (Wave 21, rule R: `vcpu.check.swCK` and `syscall.finish.chainK` now live in S1aEntryStagesA, where `swC` / `finish.chain` are their one-line corollaries.)
* **`syscall.mcs_preemption_point.chainDK`**, **`syscall.check_interrupt.chainDK`**, **`syscall.after_invocation.chainDK`**: S1aEntryAfterInvA's with `S1aKD`.
Named premises: [P] `P0.ArchTotal`; per-run facts as the stage theorems. No new [S]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

set_option maxHeartbeats 16000000 in
/-- **`mcs_preemption_point` maps a chain state with `DelIn` to one, the kernel base kept** (S1aEntryAfterInvA's, with `S1aKD`). -/
theorem syscall.mcs_preemption_point.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : McsPre st ar H Ac s a) :
    syscall.mcs_preemption_point st ar s a ⦃ s' _ => KD Ub s s' ⦄ := by
  have h := D.ch.blk
  have h0 := D.ch.sys.ly.h0
  unfold syscall.mcs_preemption_point
  refine WP.spec_bind hpre ?_
  intro ct hct
  refine WP.spec_bind hct ?_
  intro b ⟨h1, h2⟩
  split
  · rename_i hb
    refine WP.spec_bind (sched.check_budget.suff (h1 hb)) ?_
    rintro ⟨x, s1, a1⟩ ⟨e1, e2⟩
    change s1 = s at e1
    subst e1
    exact (WP.spec_ok _).2 (S1aKD.refl D)
  · rename_i hb
    refine WP.spec_bind (h2 (by simpa using hb)) ?_
    intro sc hsc
    refine WP.spec_bind hsc ?_
    intro b1 hq
    split
    · rename_i hb1
      obtain ⟨hcsc, hna, hcA, hcb, hRV⟩ := hq hb1
      step with sched.consumed.spec as ⟨c⟩
      refine WP.spec_mono (sched.charge_budget.sw hA a c D.I D.ch.sys D.ch.sym h Pz D.ch.hks hcsc hna hcA hcb hRV) fun r W => ?_
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at W ⊢
      exact D.ofSWK W
    · step with LawfulStore.cur_cpu_spec as ⟨cpu, ecpu⟩
      step with obj.node_set.spec as ⟨s2, e2⟩
      try simp only [WP.spec_ok, WP.uncurry'_pair]
      subst e2 ecpu
      have q := h.1.choose_spec.choose_spec
      have cv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
      obtain ⟨d, b2⟩ := nodeW_step 0#u64 h h0 D.ch.sym D.ch.sys.vr (by rw [cv]; unfold LowFree; omega) (by rw [cv]; omega)
        (by rw [cv]; omega) (writesIn_wr (nodeAt_aligned (q.nodes _ q.cur) (by rw [cv]; omega) (by rw [cv])))
      have X := D.ofSWK (SW.dmd0 D.I Pz.core0 D.ch.hks (SW.start D.ch.sys D.ch.sym h) d b2)
      first | exact X | exact (WP.spec_ok _).2 X

theorem syscall.check_interrupt.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64) (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : (irq != syscall.NO_IRQ) = true →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot ∧ RunVcpuInv st H.tcbs s) :
    syscall.check_interrupt st ar s a irq ⦃ s' _ => KD Ub s s' ⦄ := by
  unfold syscall.check_interrupt
  split
  · rename_i hn
    obtain ⟨Pz, hRV⟩ := hpre hn
    exact interrupt.handle_interrupt.chainDK hA a irq D Pz hRV
  · exact (WP.spec_ok _).2 (S1aKD.refl D)

set_option maxHeartbeats 8000000 in
/-- **`after_invocation` maps a chain state with `DelIn` to one, the kernel base kept** (S1aEntryAfterInvA's, with `S1aKD`). -/
theorem syscall.after_invocation.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (r : core.result.Result Unit error.Exc)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : ∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s a ∧
      syscall.mcs_preemption_point st ar s a ⦃ s1 a1 => ar.take_pending_irq a1 ⦃ irq a2 =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ ⦄) :
    syscall.after_invocation st ar s a r ⦃ _ s' _ => KD Ub s s' ⦄ := by
  rcases r with u | e
  · unfold syscall.after_invocation
    exact (WP.spec_ok _).2 (S1aKD.refl D)
  · unfold syscall.after_invocation
    obtain ⟨hm, hq⟩ := hpre e rfl
    refine WP.spec_bind (WP.spec_and (syscall.mcs_preemption_point.chainDK hA a D Pz hm) hq) ?_
    rintro ⟨s1, a1⟩ ⟨⟨Ub1, hs1, D1, k1⟩, hq1⟩
    refine WP.spec_bind hq1 ?_
    rintro ⟨irq, a2⟩ hirq
    refine WP.spec_bind (syscall.check_interrupt.chainDK hA a2 irq D1 hirq) ?_
    rintro ⟨s2, a3⟩ h2
    exact (WP.spec_ok _).2 (S1aKD.tr hs1 k1 h2)

end Fl4ProofsA64.P1.W7.R.ST
