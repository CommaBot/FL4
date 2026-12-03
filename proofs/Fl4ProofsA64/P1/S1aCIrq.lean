/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c6): **`handle_interrupt`** to the S1a step post.

* **`interrupt.handle_interrupt.sw`**: QueueEntry's `handle_interrupt.bxi` cases over the walk bundle `SW`: a signal
  IRQ's notification (the IRQ slot is an `OS` slot, `DelIn.irq`; its cap typed by the slot's `SlotTy`, so the
  notification is a heap notification named by that slot) is signalled (MdbSigL's `send_signal.dmd`, QueueSignal's
  `send_signal.tinv0`); a timer IRQ writes the node's `REPROGRAM` and `ARMED` words (`nodeW_step`); a reschedule IPI
  is `reschedule_required` (a queue step, `SW.q`); every other branch only touches the interrupt controller.
* **`interrupt.handle_interrupt.s1a`**: closed by `S1aStepR2K.ofRpPost`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5, as `handle_interrupt.bxi`). The IRQ slot cap
typing that `handle_interrupt.bxi` takes as `hirq` is derived here from `SysPlace.ty`.
-/
import Fl4ProofsA64.P1.S1aCRecv

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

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

end top

end Fl4ProofsA64.P1.W7.R.ST
