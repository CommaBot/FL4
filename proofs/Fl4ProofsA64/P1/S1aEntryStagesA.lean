/-
P1 (aarch64, A64-P1 entry composition, E2): **the scheduler-side stages over the chain**.

The stage theorems `schedule.sw`, `activate_thread.sw`, `switch_to_thread.dmd` consume `DelIn` at the walk's start state and a walk bundle `SW s0 s`
(`RpW ∧ OSKeep ∧ VKeep`), not the `S1aStepR2K` post. So the chain that crosses a stage carries `DelIn` too (the abstract `K` / `Ty` stay parameters
of the structure; nothing about them is assumed beyond `DelIn`'s own fields):
* **`DelIn.ofSW`**: `DelIn` at the end of a walk, from `DelIn` at its start: `del` / `fin` / `tyk` by `ksb` kept, `vty` by `VKeep`, `ty` by `tyk`
  and the walk's `VsKeep`, `irq` by `IrqN.oka`, `vcc` / `fu` from the walk's `ArmQIAt` / `XV`; `kl`, `kv`, `s2`, `ts` are state-free.
* **`S1aChain.ofSW`**, **`S1aChainD`** (`S1aChain ∧ DelIn`), **`S1aChainD.ofSW`**.
* **`sched.schedule.chainD`**, **`sched.activate_thread.chainD`**, **`sched.switch_to_thread.chainD`**.
Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (`schedule`), and `switch_to_thread`'s per-state facts, as in the stage theorems. No new [J]/[W]/`Ty`.
Wave 21 (rule R): also hosts `vcpu.check.swCK` and `syscall.finish.chainK` (the kernel-base-keeping twins, moved from `S1aKsbFin`); `swC` / `finish.chain` are their one-line corollaries.
-/
import Fl4ProofsA64.P1.S1aEntryChain
import Fl4ProofsA64.P1.S1aCFinish

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`DelIn` at the end of a walk** (module docstring). -/
theorem DelIn.ofSW {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := W.1.ksb
  have kp := W.1.keepPost W.2.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := kp.2.2.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep W.2.2
      ty := I.tyk s0 s I.ty vs
      irq := ?_
      vcc := kp.1.2.2.2.1 I.vcc
      fu := W.1.xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
  · rw [hk]; exact I.irq.oka I.del.irq (OKA.of_osk W.2.1)

/-- **A walk keeps the chain** (`S1aChain.ofKeep` on the walk's keep post). -/
theorem S1aChain.ofSW {s0 s : S}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s0) (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s :=
  C.ofKeep (W.1.keepPost W.2.1) W.1.blk

/-- **The chain with the deletion inputs** (module docstring). -/
structure S1aChainD {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (Ac : Set U64)
    (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) : Prop where
  ch : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s
  I : DelIn st ar H Cs OS Vc Uq Pt K Ty s

theorem S1aChainD.ofSW {s0 s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0)
    (W : SW st H Cs OS Vc ia ie Ac s0 s) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s :=
  let ⟨Ub', hs, c⟩ := D.ch.ofSW W
  ⟨Ub', hs, ⟨c, D.I.ofSW W⟩⟩

/-- **`schedule` maps a chain state to a chain state.** -/
theorem sched.schedule.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) (hRV : RunVcpuInv st H.tcbs s) :
    sched.schedule st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.schedule.sw hA a D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W

/-- **`activate_thread` maps a chain state to a chain state.** -/
theorem sched.activate_thread.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.activate_thread st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.activate_thread.sw hA a D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk)) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W.1

/-- **`switch_to_thread` maps a chain state to a chain state** (a `DMD 0` step; the thread's per-state facts as in `.dmd`). -/
theorem sched.switch_to_thread.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (t : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (ht : t ∈ H.tcbs) (hbd : L.mem s (scA t) ≠ 0#u64) (hta : L.mem s (scA t) ∈ Ac) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (sched.switch_to_thread.dmd hA 0#u64 a t D.ch.blk D.ch.sys.ly.h0 D.ch.sym D.ch.sys.vr ht hbd hta)
    fun r d => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at d ⊢
      exact D.ofSW (SW.dmd0 D.I D.ch.hc0 D.ch.hks (SW.start D.ch.sys D.ch.sym D.ch.blk) d.1 d.2)


/-- **`S1aChain.ofKeep` with a free SC set in `BlkOK`** (the chain's `Ac` only occurs in its `blk` field). -/
theorem S1aChain.ofKeepA {s q : S} {Ac' : Set U64}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    C.r2.ofImage mem.1 vs (.ofSame C.r2.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) (C.fu.keepO slots) (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (C.sep.keep slots)
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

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
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := {
      w := dm.w
      lv := fun z hp _ hl => by
        by_cases hz : z = L.curW s
        · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
        · exact dm.lv z hz hp hl
      idle := dm.idle
      isc := dm.isc
      vr := dm.vr
      sym := dm.sym }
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
/-- **`vcpu::check` of the current thread at the end of a walk, over the chain** (`vcpu.check.swS`'s proof). -/
theorem vcpu.check.swC (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0)
    (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (vcpu.check.swCK hA a D W hcsc hna) ?_
  rintro ⟨s', a'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨Ac', Ub', hs, c, -⟩ := h
  exact ⟨Ac', Ub', hs, c⟩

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
/-- **`syscall::finish` maps a chain state to a chain state** (`syscall.finish.s1a`'s proof; per-state fact [J] `RunVcpuInv`). -/
theorem syscall.finish.chain (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) (hRV : RunVcpuInv st H.tcbs s) :
    syscall.finish st ar s a ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  refine WP.spec_mono (syscall.finish.chainK hA a D hRV) ?_
  rintro ⟨s', a'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨Ac', Ub', hs, c, -⟩ := h
  exact ⟨Ac', Ub', hs, c⟩

end Fl4ProofsA64.P1.W7.R.ST
