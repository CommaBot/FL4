/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c6): **`handle_interrupt`** to the S1a step post.

* **`interrupt.handle_interrupt.sw`**: QueueEntry's `handle_interrupt.bxi` cases over the walk bundle `SW`: a signal
  IRQ's notification (the IRQ slot is an `OS` slot, `DelIn.irq`; its cap typed by the slot's `SlotTy`, so the
  notification is a heap notification named by that slot) is signalled (MdbSigL's `send_signal.dmd`, QueueSignal's
  `send_signal.tinv0`); a timer IRQ writes the node's `REPROGRAM` and `ARMED` words (`nodeW_step`); a reschedule IPI
  is `reschedule_required` (a queue step, `SW.q`); every other branch only touches the interrupt controller.
* **`interrupt.handle_interrupt.s1a`**: closed by `S1aStepR2K.ofRpPost`.
* **`vcpu.handle_vgic_maintenance.s1a`**: no write, or the current thread's fault (`handle_fault.s1a`).
* **`vcpu.handle_vppi_event.s1a`**: the virtual timer's `VPPI_MASKED` word (a VCPU-word `DFB` step, MdbVcArmQ's
  AckVPPI route) to the Reply-walk bundle, then the current thread's fault (`handle_fault.rpw`).
* **`vcpu.complete_run.s1a`**: the VCPU run's completion for the current thread (MdbRunQ's `vcpu.check.rq` run
  branch), closed as S1aCFinish's `vcpu.check.s1a`; per-state facts as there (the `Cur0` parts).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5, as `handle_interrupt.bxi`). The IRQ slot cap
typing that `handle_interrupt.bxi` takes as `hirq` is derived here from `SysPlace.ty`.
-/
import Fl4ProofsA64.P1.S1aCRecv
import Fl4ProofsA64.P1.S1aCFinish

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

section top
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

set_option maxHeartbeats 16000000 in
/-- **`handle_interrupt` keeps the walk bundle** (module docstring). -/
theorem interrupt.handle_interrupt.sw (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hRV : RunVcpuInv st H.tcbs s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have h0 := B.ly.h0
  have hc0 := Pz.core0
  have W : SW st H Cs OS Vc ia ie Ac s s := SW.start B Y h
  have q := h.1.choose_spec.choose_spec
  unfold interrupt.handle_interrupt
  step with layout.irq.MAX.spec as ⟨mx, emx⟩
  split
  · refine WP.spec_bind (hA.mask_irq a irq true) fun a1 _ => ?_
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 W
  step with P0.interrupt.irq_state.p0 st s irq hST as ⟨v⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => SW st H Cs OS Vc ia ie Ac s r.1) ?_ ?_
  · split
    · rename_i hle _
      step with interrupt.irq_slot.val as ⟨sl, esl⟩
      subst esl
      have hirq' : irq.val < 5376 := by
        have : mx.val = 5375 := by rw [emx]; rfl
        simp at hle; omega
      have hy : irqSlotA (L.ksb s) irq ∈ OS := I.del.irq.1 irq hirq'
      have hty := (Pz.ty _ hy).capTy.1.1
      rw [capA_eq, bind_ok]
      refine WP.spec_bind (Pₘ := fun r : S × A => SW st H Cs OS Vc ia ie Ac s r.1) ?_ ?_
      · split
        all_goals try exact (WP.spec_ok _).2 W
        rename_i ptr badge b x hcx
        split
        · obtain ⟨hn, hH⟩ := hty.2.1 ptr badge b x hcx
          refine WP.spec_mono (WP.spec_and (notification.send_signal.dmd hA a ptr badge h hn hH h0 Y B.vr
            (fun y hy' hb => hRV.blocked hy' hb)) (notification.send_signal.tinv0 hA s a ptr badge h hn hH hRV)) ?_
          rintro ⟨s', a'⟩ hr
          simp only [WP.uncurry'_pair] at hr ⊢
          exact W.dmd I hc0 hks (fun k hk _ => by
            rw [hH] at hk; cases hk; exact ⟨_, hy, by rw [hcx]; exact names_ntfn⟩) hr.1 hr.2
        · exact (WP.spec_ok _).2 W
      · rintro ⟨s3, a2⟩ h3
        try simp only [WP.uncurry'_pair]
        refine WP.spec_bind (hA.mask_irq a2 irq true) fun a3 _ => ?_
        exact (WP.spec_ok _).2 h3
    split
    · step with LawfulStore.cur_cpu_spec as ⟨c, ec⟩
      step with obj.node_set.spec as ⟨s2, e2⟩
      step with obj.node_set.spec as ⟨s3, e3⟩
      try simp only [WP.spec_ok]
      subst ec
      have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
      have av : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
      have w2 : WritesIn st s s2 (· = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) := by
        rw [e2]; exact writesIn_wr (nodeAt_aligned (q.nodes _ q.cur) (by rw [rp]; omega) (by rw [rp]))
      obtain ⟨d2, b2⟩ := nodeW_step 0#u64 h h0 Y B.vr (by rw [rp]; unfold LowFree; omega)
        (by rw [rp]; omega) (by rw [rp]; omega) w2
      have W2 := W.dmd0 I hc0 hks d2 b2
      have q2 := b2.1.choose_spec.choose_spec
      have ecpu : L.cpu s2 = L.cpu s := by rw [e2]; simp only [LawfulStore.cpu_wr]
      have w3 : WritesIn st s2 s3 (· = L.nodeAt s2 (L.cpu s2) layout.node.ARMED) := by
        rw [e3, ← ecpu]; exact writesIn_wr (nodeAt_aligned (q2.nodes _ q2.cur) (by rw [av]; omega) (by rw [av]))
      obtain ⟨d3, b3⟩ := nodeW_step 0#u64 b2 h0 W2.1.sym W2.1.sys.vr (by rw [av]; unfold LowFree; omega)
        (by rw [av]; omega) (by rw [av]; omega) w3
      exact W2.dmd0 I hc0 hks d3 b3
    split
    · unfold smp.handle_ipi
      refine WP.spec_bind (P0.layout.irq.id.p0 irq) fun ri _ => ?_
      split
      · obtain ⟨⟨Q, R, h1⟩, hB, -, -, hSg⟩ := id h
        refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s Q R h1 hB hSg)
          (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s h1)) ?_
        rintro s1 ⟨⟨p1, -, -, -⟩, f1⟩
        exact (WP.spec_ok _).2 (W.q I hc0 hks p1 f1)
      · exact (WP.spec_ok _).2 W
    · refine WP.spec_bind (Pₘ := fun _ : A => True) ?_ fun t _ => (WP.spec_ok _).2 W
      split
      · exact WP.spec_mono (hA.mask_irq a irq true) fun _ _ => trivial
      · exact (WP.spec_ok _).2 trivial
  · rintro ⟨s1, a1⟩ h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 h1

/-- **`handle_interrupt` keeps the S1a step post** (`handle_interrupt.sw`, `S1aStepR2K.ofRpPost`). -/
theorem interrupt.handle_interrupt.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (interrupt.handle_interrupt.sw hA a irq I B Y h hks Pz hRV) fun r W' => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W' ⊢
    exact S1aStepR2K.ofRpPost I W'.1.post C Df R sep KC

set_option maxHeartbeats 8000000 in
/-- **`complete_run` of the current thread keeps the S1a step post** (MdbRunQ's `vcpu.check.rq` run branch:
`complete_run.ub` / `.rnv` from the run VCPU (`DelIn.vty.run`) and the run frame (`runBuf_of`), closed as
`vcpu.check.s1a`; a thread with no run VCPU writes nothing). [J] `RunVcpuInv` gives `TS_RUNNING_VM` for a nonzero
`RUN_VCPU`. -/
theorem vcpu.complete_run.s1a (hA : P0.ArchTotal ar) {s : S} (a : A) (stop m1 m2 m3 : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s))
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) (hnb : ¬ BlockedR (L.mem s (stA (L.curW s)))) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    vcpu.complete_run st ar s a (L.curW s) stop m1 m2 m3 ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have h0 := B.ly.h0
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ H.tcbs := q.curT
  have c0 : C0 s s := ⟨hcsc, Ac, BlkOK.bxi h, rfl, rfl, Or.inl rfl, hna, hnb, WritesIn.refl _ _⟩
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U0 (L.curW s) (L.ksb s)) → RunBuf st U0 x' (L.curW s) :=
    fun x' w => runBuf_of I B (I.del.vc.bcov _ hct)
      ((RunW.osk I h (w.mono fun b hb => rnn_runW hUF hct hb)).capA (I.del.vc.bcov _ hct))
  have fin : ∀ {x : S}, (C0 s x) → RQ st H Cs Vc U0 (L.curW s) s x →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM → S1aStepR2K st Cs Ub Kt KLv ia ie n x := fun {x} c d hvm => by
    have f : WritesIn st s x (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
    have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s x :=
      DMU.ofTc h h0 Y B.vr f d.lv d.ep (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY])
    have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s x := ⟨dm.w, fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (by rw [hvm]; simp [sched.TS_RUNNING_VM, sched.TS_INACTIVE])⟩
      · exact dm.lv z hz hp hl, dm.idle, dm.isc, dm.vr, dm.sym⟩
    have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
      rw [h0] at hk; cases hk
    have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) h I.del.sca hp0 hp0 B d0
    obtain ⟨Ac', hb'⟩ := c.bxi
    have A' := ArmQIAt.ofRunW0 I B hks hc0 h f hS' hb'.blk
    exact S1aStepR2K.ofKeep' ⟨A'.1, A'.2.1.toDel, A'.2.2, RunW.osk I h f⟩ I.del.vr I.fu I.vcc C Kc Df R sep KC
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hW' v hv o ho h8).2.1, (hW' v hv o ho h8).2.2⟩
  by_cases hv0 : L.mem s (runVcpuA (L.curW s)) = 0#u64
  · unfold vcpu.complete_run
    rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
    simp only [lift, bind_ok, L.read_eq]
    have hv0' : L.mem s (core.num.U64.wrapping_add (L.curW s) 3672#u64) = 0#u64 := hv0
    rw [if_pos hv0']
    refine (WP.spec_ok _).2 ?_
    exact S1aStepR2K.ofKeep' (S1aKeep.ofDMD (Vc' := Vc) (Ub := Uq) (Pt := Pt) (p := 0#u64) B Y h I.del.heap
      I.del.os I.del.sca hc0 I.del.vr hks (fun k hk => by rw [h0] at hk; cases hk) (DMD.refl 0#u64 h h0 Y B.vr) h)
      I.del.vr I.fu I.vcc C Kc Df R sep KC
  · have hvm := hRV _ hct hv0
    have hvc : L.mem s (runVcpuA (L.curW s)) ∈ Vc := (I.vty.run _ hct).resolve_left hv0
    have hbuf := hBuf s (WritesIn.refl _ _)
    refine WP.spec_mono (WP.spec_and (vcpu.complete_run.ub hA c0 a _ stop m1 m2 m3 hct hvm (fun _ => hW' _ hvc) hUs
      hbuf) (vcpu.complete_run.rnv hA c0 hW' hUs a _ stop m1 m2 m3 hct (fun _ => hvc) (fun _ => hbuf))) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    try simp only [WP.uncurry'_pair] at hr ⊢
    exact fin hr.1.1.cur (RQ.ofV h hct hUs hWv hr.2 hr.1.1.idle) hvm

set_option maxHeartbeats 8000000 in
/-- **`handle_vgic_maintenance` keeps the S1a step post**: nothing is written, or the current thread's fault
(`handle_fault.s1a`; per-state facts as there). -/
theorem vcpu.handle_vgic_maintenance.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (eisr : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    (WP.spec_ok _).2 (S1aStepR2K.ofRpPost I (RpW.start B Y h).post C Df R sep KC)
  have HF : ∀ f, faults.handle_fault st ar s a (L.curW s) f ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    fun f => faults.handle_fault.s1a hA a _ f I B Y h hks Pz hc hrun hRV C Df R sep KC
  unfold vcpu.handle_vgic_maintenance
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with P0.vcpu.bound.p0 st s _ hST as ⟨v⟩
  split
  · exact ok0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    · refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun r _ => ?_
      · split
        · step with P0.core.num.U64.trailing_zeros.spec as ⟨i2, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
        · exact (WP.spec_ok _).2 trivial
      · obtain ⟨idx, iv⟩ := r
        exact HF _
  · exact ok0

set_option maxHeartbeats 16000000 in
/-- **`handle_vppi_event` keeps the S1a step post**: nothing is written, or (for the virtual timer) the bound VCPU's
`VPPI_MASKED` word — a VCPU-word `DFB` step (MdbVcArmQ's AckVPPI route: `SysL.dfB`, `ArmQIAt.ofRunW0`, `RunW.osk`),
giving the Reply-walk bundle — then the current thread's fault (`handle_fault.rpw`), closed by
`S1aStepR2K.ofRpPost`. Per-state facts as `handle_fault.s1a`, the current thread runnable (`SysL.dfB`'s). -/
theorem vcpu.handle_vppi_event.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq_id : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrn : Runnable (L.mem s (stA (L.curW s))))
    (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    vcpu.handle_vppi_event st ar s a irq_id ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have q := h.1.choose_spec.choose_spec
  have hct := hc.mem
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := fun e => by
    rw [e] at hrn; exact not_runnable_inactive hrn
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
    (WP.spec_ok _).2 (S1aStepR2K.ofRpPost I (RpW.start B Y h).post C Df R sep KC)
  have HF1 : ∀ (s1 : S) (a1 : A), RpW st H Cs OS Vc ia ie Ac s s1 → CanBlock st H.tcbs Ac s1 (L.curW s) →
      L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE → RunVcpuInv st H.tcbs s1 →
      faults.handle_fault st ar s1 a1 (L.curW s) (.VppiEvent irq_id) ⦃ s' _ =>
        S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ := fun s1 a1 R1 hc1 hr1 hRV1 =>
    WP.spec_mono (faults.handle_fault.rpw hA a1 _ _ Pz R1 I.del.sca I.ts hks I.del.vr hc1 hr1 hRV1) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact S1aStepR2K.ofRpPost I P C Df R sep KC
  unfold vcpu.handle_vppi_event
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have ect' : ct = L.curW s := ect
  subst ect'
  step with vcpu.bound.spec as ⟨v, ev⟩
  split
  · exact ok0
  rename_i hv0
  step with P0.sched.is_schedulable.p0 st s _ hST as ⟨b⟩
  split
  · step with P0.obj.Tcb.in_queues.p0 st _ s hST as ⟨i1⟩
    split
    · exact ok0
    have hvc : v ∈ Vc := by
      rcases I.vty.bnd _ hct with e0 | e0
      · exact absurd (ev.trans e0) hv0
      · rw [ev]; exact e0
    have hw : VcWords H.omega H.frame v := (I.vty.obj v hvc).1
    have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => ⟨(I.vty.w hb).2.1, (I.vty.w hb).2.2⟩
    have VW : ∀ val : U64, RpW st H Cs OS Vc ia ie Ac s (L.wr s (wa v vcpu.VPPI_MASKED) val) ∧
        CanBlock st H.tcbs Ac (L.wr s (wa v vcpu.VPPI_MASKED) val) (L.curW s) ∧
        L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
        RunVcpuInv st H.tcbs (L.wr s (wa v vcpu.VPPI_MASKED) val) := fun val => by
      have hx := hw vcpu.VPPI_MASKED (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
      have w := writesIn_wr (st := st) (s := s) (v := val) hx.1
      obtain ⟨b1, -, -, -, ea1, fl1, nd1, -⟩ :=
        Fl4ProofsA64.P1.blk_of_capw h w fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩
      have d : DFB st H Cs (L.curW s) ∅ (VcW Vc) s (L.wr s (wa v vcpu.VPPI_MASKED) val) :=
        DFB.ofBw (LvC.of_blk h) (w.mono fun b e => by
          rw [e]; exact vcw_of hvc (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])) hWv
      have hS := SysL.dfB Pz (BlkOK.bxi h) hrn (fun _ h => absurd h (Set.notMem_empty _))
        (fun b hb => (I.vty.w hb).2) (fun x hx b h1 h2 hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) B Y d
      have f : WritesIn st s (L.wr s (wa v vcpu.VPPI_MASKED) val) (RunW st H Cs Vc OS s s) :=
        d.w.mono fun b hb => dfbv_runW hb
      obtain ⟨-, tk, ak⟩ := ArmQIAt.ofRunW0 I B hks Pz.core0 h f hS b1
      have k := RunW.osk I h f
      have st1 : ∀ y ∈ H.tcbs, L.mem (L.wr s (wa v vcpu.VPPI_MASKED) val) (stA y) = L.mem s (stA y) :=
        fun y hy => by rw [stA_eq]; exact fl1 y hy _ (by simp) (by simp) (by simp)
      have ii1 : L.idleW (L.wr s (wa v vcpu.VPPI_MASKED) val) = L.idleW s := by
        unfold LawfulStore.idleW; rw [LawfulStore.cpu_wr, nodeAt_wr]
        exact nd1 _ q.cur _ (by rw [idle8]; omega) (by rw [idle8])
      refine ⟨⟨hS.1, hS.2, b1, XC.keep k tk, XV.keep ak k,
        (RpW.start (Vc := Vc) (Ac := Ac) B Y h).xs.keep fun z hz => k.capA hz⟩, ?_, ?_, ?_⟩
      · exact hc.mrsc (by rw [inqA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)) (st1 _ hct)
          (by rw [ea1]; exact hc.na) ii1 (Or.inl (by rw [scA_eq]; exact fl1 _ hct _ (by simp) (by simp) (by simp)))
      · rw [st1 _ hct]; exact hrun
      · exact hRV.keep st1 fun y hy => fl1 y hy 3672#u64 (by simp) (by simp) (by simp)
    refine WP.spec_bind (Pₘ := fun s1 => RpW st H Cs OS Vc ia ie Ac s s1 ∧
      CanBlock st H.tcbs Ac s1 (L.curW s) ∧ L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧
      RunVcpuInv st H.tcbs s1) ?_ fun s1 hh => ?_
    · split
      · simp only [lift, bind_ok, L.read_eq, L.write_eq]
        exact (WP.spec_ok _).2 (VW _)
      · exact (WP.spec_ok _).2 ⟨RpW.start B Y h, hc, hrun, hRV⟩
    · step with LawfulStore.cur_cpu_spec as ⟨c1, _⟩
      step with P0.layout.irq.of.p0 as ⟨i2⟩
      refine WP.spec_bind (hA.mask_irq a i2 true) fun a1 _ => ?_
      exact HF1 s1 a1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  · exact ok0

end top

end Fl4ProofsA64.P1.W7.R.ST
