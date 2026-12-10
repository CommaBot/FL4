import Fl4ProofsA64.P1.S1aCIrq
import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.QueueBind

/-!
P1 (aarch64, Wave 30 slot 5): **`handle_interrupt` keeps [J] `RunVcpuInv`** (prefix `hir_`).

* **`RunVcpuInv.wrNodeW`**: a write of a node word keeps `RunVcpuInv` (a node word is no TCB word: `node_ne_field`).
* **`interrupt.handle_interrupt.rvi`**: the arms of `handle_interrupt.sw` (S1aCIrq): the out-of-range line and the no-op arms keep the state;
  `IRQ_SIGNAL` is `notification.send_signal.rvi` (RunVcpuKeep); `IRQ_TIMER` is the two node-word writes (`wrNodeW`); `IRQ_IPI` is
  `reschedule_required`, which keeps every `STATE` word (`reschedule_required.sch`'s `Keeps`) and every `RUN_VCPU` word (`reschedule_required.rv0`).

**Premises**: those of `handle_interrupt.sw` (the chain-state facts). No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {T : Set U64}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A write of a node word keeps `RunVcpuInv`** (module docstring). -/
theorem RunVcpuInv.wrNodeW {s : S} {c off v : U64} (hRV : RunVcpuInv st T s) (hT : TcbPlaced T)
    (hN : NodePlaced st T s c) (hlt : off.val < 4288) (h8 : off.val % 8 = 0) :
    RunVcpuInv st T (L.wr s (L.nodeAt s c off) v) := by
  refine hRV.keep (fun y hy => ?_) (fun y hy => ?_)
  · rw [stA_eq]
    exact L.mem_wr_ne (nodeAt_aligned hN hlt h8) (field_aligned (hT _ hy) (by decide) (by decide))
      (fun e => node_ne_field hN hlt hy (hT _ hy) (by decide) (UScalar.eq_of_val_eq e))
  · show L.mem _ (core.num.U64.wrapping_add y 3672#u64) = _
    exact L.mem_wr_ne (nodeAt_aligned hN hlt h8) (field_aligned (hT _ hy) (by decide) (by decide))
      (fun e => node_ne_field hN hlt hy (hT _ hy) (by decide) (UScalar.eq_of_val_eq e))

section
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

set_option maxHeartbeats 16000000 in
/-- **`handle_interrupt` keeps [J] `RunVcpuInv`** (module docstring). -/
theorem interrupt.handle_interrupt.rvi (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hRV : RunVcpuInv st H.tcbs s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have q := h.1.choose_spec.choose_spec
  unfold interrupt.handle_interrupt
  step with layout.irq.MAX.spec as ⟨mx, emx⟩
  split
  · refine WP.spec_bind (hA.mask_irq a irq true) fun a1 _ => ?_
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 hRV
  step with P0.interrupt.irq_state.p0 st s irq hST as ⟨v⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => RunVcpuInv st H.tcbs r.1) ?_ ?_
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
      refine WP.spec_bind (Pₘ := fun r : S × A => RunVcpuInv st H.tcbs r.1) ?_ ?_
      · split
        all_goals try exact (WP.spec_ok _).2 hRV
        rename_i ptr badge b x hcx
        split
        · obtain ⟨hn, hH⟩ := hty.2.1 ptr badge b x hcx
          exact notification.send_signal.rvi hA s a ptr badge h hn hH hRV
        · exact (WP.spec_ok _).2 hRV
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
      have hN := q.nodes _ q.cur
      have hRV2 : RunVcpuInv st H.tcbs s2 := by
        rw [e2]; exact RunVcpuInv.wrNodeW hRV q.tcbs hN (by rw [rp]; omega) (by rw [rp])
      have hN2 : NodePlaced st H.tcbs s2 (L.cpu s2) := by rw [e2]; simpa only [LawfulStore.cpu_wr] using hN.wr
      have ecpu : L.cpu s2 = L.cpu s := by rw [e2]; simp only [LawfulStore.cpu_wr]
      rw [e3, ← ecpu]
      exact RunVcpuInv.wrNodeW hRV2 q.tcbs hN2 (by rw [av]; omega) (by rw [av])
    split
    · unfold smp.handle_ipi
      refine WP.spec_bind (P0.layout.irq.id.p0 irq) fun ri _ => ?_
      split
      · obtain ⟨⟨Q, R, h1⟩, hB, -, -, hSg⟩ := id h
        refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s Q R h1 hB hSg)
          (sched.reschedule_required.rv0 s h1)) ?_
        rintro s1 ⟨⟨-, -, -, hk⟩, hr⟩
        exact (WP.spec_ok _).2 (hRV.keep hk.1 hr)
      · exact (WP.spec_ok _).2 hRV
    · refine WP.spec_bind (Pₘ := fun _ : A => True) ?_ fun t _ => (WP.spec_ok _).2 hRV
      split
      · exact WP.spec_mono (hA.mask_irq a irq true) fun _ _ => trivial
      · exact (WP.spec_ok _).2 trivial
  · rintro ⟨s1, a1⟩ h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 h1

end

end Fl4ProofsA64.P1.W7.R.ST
