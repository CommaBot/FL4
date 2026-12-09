/-
P1 (aarch64, Wave 18 slot 1, stage 1a part 3): **`finish` and `after_invocation` with the kernel base kept**.

* **`vcpu.check.swCK`**: S1aEntryStagesA's `vcpu.check.swC` with `L.ksb s' = L.ksb s` (the `RQ` post's `WritesIn`).
* **`syscall.finish.chainK`**: `syscall.finish.chain` with `L.ksb s' = L.ksb s` (`SW.1.ksb` of the schedule and activation walks).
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
/-- **`vcpu::check` of the current thread at the end of a walk, over the chain, the kernel base kept** (module docstring). -/
theorem vcpu.check.swCK (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0)
    (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  obtain ⟨Dc, I⟩ := D
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have R := W.1
  have h := R.blk
  have h0 := R.sys.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hvx := I.vty.keep W.2.2
  have fux : FrUb st Uq OS s := R.xv.2 _ I.fu
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt := by rw [R.ksb]; exact I.del.vr
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (hvx.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => hvx.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of' I.del.heap fux R.sys (I.del.vc.bcov _ hct)
      ((RunB.osk I.del.os I.del.sca I.del.vc h ((w.mono fun b hb => rnn_runW hUF hct hb).mono
        fun _ hb => Or.inl hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' x ∧ L.ksb x = L.ksb s := fun {x} c d hvm => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have fB : WritesIn st s x (RunB st H Cs Vc OS s s) := f.mono fun _ hb => Or.inl hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 R.sym R.sys.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    obtain ⟨S', Y'⟩ := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (hvx.w hb).2.1) h I.del.sca hp0 hp0
      R.sys d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have k : OSKeep st OS s x := RunB.osk I.del.os I.del.sca I.del.vc h fB
    have A' := ArmQIAt.ofRunBK I.del.heap hvr' hks' (TabF.of hvr' q R.sys.ly.ksw hc0) h fB k ⟨S', Y'⟩ hb'.blk
    have xc' := R.xc.trans (XC.keep k A'.2.1)
    have xv' := R.xv.trans (XV.keep A'.2.2 k)
    have Q' := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) ⟨S', Y'⟩ ⟨Ac', hb'.blk⟩ xc' xv'.1.toVs
    obtain ⟨Ub', hs', c'⟩ := Dc.ofKeepA ⟨Q'.1, Q'.2, xv'.1, W.2.1.trans' k⟩ hb'.blk
    exact ⟨Ac', Ub', hs', c', f.1⟩
  by_cases hvm : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM
  · have hnb : ¬ BlockedR (L.mem s (stA (L.curW s))) := by
      rw [hvm]; simp [BlockedR, Blocked, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]
    have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
    by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
    · exact WP.spec_mono (vcpu.check.rq0 hA c0 (RQ.refl s) hct hv0 hW' hUs a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
    · have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (hvx.run _ hct).resolve_left hv0
      exact WP.spec_mono (vcpu.check.rq hA c0 (RQ.refl s) hct rfl hvc hW' hUs hBuf a) fun r hr => by
        obtain ⟨s', a'⟩ := r
        try simp only [WP.uncurry'_pair] at hr ⊢
        exact fin hr.1 hr.2 hvm
  · unfold vcpu.check
    step with obj.Tcb.state.spec as ⟨i, ei⟩
    rw [if_pos (by rw [ei]; exact bne_iff_ne.mpr hvm)]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨Ub', hs', c'⟩ := Dc.ofSW W
    exact ⟨Ac, Ub', hs', c', by first | trivial | rfl⟩



set_option maxHeartbeats 16000000 in
/-- **`syscall::finish` maps a chain state to a chain state, the kernel base kept** (module docstring). -/
theorem syscall.finish.chainK (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) (hRV : RunVcpuInv st H.tcbs s) :
    syscall.finish st ar s a ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV)
    (sched.schedule.inv hA s a Q Rq q hB hS hX (WP.spec_mono (timer.fire.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) hRV)
      fun r hr => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨⟨Q', R', q'⟩, hB', hX', hS', -⟩ := hr.1.1.blk
        exact ⟨⟨Q', R', q'⟩, hB', hS', hX'⟩))) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨W1, -, -, -, -, hA1, ea1, hcs1⟩ := hh
  obtain ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, -⟩ := id W1.1.blk
  have E1 : EntryInv st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 :=
    ⟨⟨Q1, R1, q1⟩, hB1, hX1, hS1, hX1.2.2.tm, hA1,
      fun e => notT_small (v := 0#u64) q1.tcbs (by simp) (by rw [← ea1, e]; exact q1.curT), fun _ => hcs1⟩
  refine WP.spec_bind (WP.spec_and (sched.activate_thread.sw hA a1 D.I D.ch.hc0 D.ch.hks W1)
    (sched.activate_thread.entry hA s1 a1 E1)) ?_
  rintro ⟨s2, a2⟩ hh2
  simp only [WP.uncurry'_pair] at hh2 ⊢
  obtain ⟨⟨W2, ea2⟩, E2⟩ := hh2
  have q2 := W2.1.blk.1.choose_spec.choose_spec
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s2 := et
  subst e
  refine WP.spec_mono (vcpu.check.swCK hA a2 D W2 E2.2.2.2.2.2.2.2 (fun y hy e => ?hna)) ?post
  case post =>
    rintro ⟨s', a'⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', hs, c, k⟩ := h
    exact ⟨Ac', Ub', hs, c, k.trans W2.1.ksb⟩
  case hna =>
    rcases ea2 with e2 | e2
    · rw [e2, ea1] at e; exact notT_small (v := 0#u64) q2.tcbs (by simp) (by rw [e]; exact hy)
    · rw [e2] at e; exact notT_small (v := 1#u64) q2.tcbs (by simp) (by rw [e]; exact hy)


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
