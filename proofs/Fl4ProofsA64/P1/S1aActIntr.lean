import Fl4ProofsA64.P1.S1aCIrq
import Fl4ProofsA64.P1.S1aActSig2
import Fl4ProofsA64.P1.S1aActPrim2

/-!
P1 (aarch64, Wave 30 slot 5): **`handle_interrupt` keeps `SchedAct`** (prefix `hia_`).

* **`SchedAct.wrNodeW`**: a write of any node word other than `CUR_THREAD`, `IDLE_THREAD`, `SCHED_ACTION` keeps `SchedAct` and the current thread
  (`SchedAct.wrReprogram` with the offset a parameter: the same proof, the `REPROGRAM` literals replaced by the hypotheses on `off`).
* **`interrupt.handle_interrupt.schedAct`**: the arms of `handle_interrupt.sw` (S1aCIrq) — out-of-range line and no-op arms keep the state; `IRQ_SIGNAL` is
  `notification.send_signal.schedAct` (S1aActSig2) on the notification of an `IRQ` handler cap (the same lookup as `.sw`); `IRQ_TIMER` is two node-word writes
  (`REPROGRAM`, `ARMED`: `wrNodeW`); `IRQ_IPI` is `reschedule_required` (`reschedule_required.schedAct`) or nothing.

**Premises**: those of `handle_interrupt.sw` and `SchedAct s`. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {T : Set U64}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

section
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

/-- **A node-word write keeps `SchedAct` and the current thread** (module docstring). -/
theorem SchedAct.wrNodeW {s : S} {c off v : U64} (hs : SchedAct st s) (hT : TcbPlaced T) (hcT : L.curW s ∈ T)
    (hN : NodePlaced st T s c) (hN' : NodePlaced st T s (L.cpu s))
    (hlt : off.val < 4288) (h8 : off.val % 8 = 0) (h16 : off.val ≠ 16) (h0 : off.val ≠ 0) (h88 : off.val ≠ 8) :
    L.curW (L.wr s (L.nodeAt s c off) v) = L.curW s ∧ SchedAct st (L.wr s (L.nodeAt s c off) v) := by
  have ea : L.actionW (L.wr s (L.nodeAt s c off) v) = L.actionW s := by
    unfold LawfulStore.actionW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    by_cases hcc : c = L.cpu s
    · rw [hcc, rd_node_wr_node hN' hlt (by rw [act_val]; omega) h8 (by rw [act_val]),
        if_neg (by rw [act_val]; omega)]
    · exact rd_node_wr_node_cpu hN' hN hlt (by rw [act_val]; omega) h8
        (by rw [act_val]) hcc
  have ec : L.curW (L.wr s (L.nodeAt s c off) v) = L.curW s := by
    unfold LawfulStore.curW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    by_cases hcc : c = L.cpu s
    · rw [hcc, rd_node_wr_node hN' hlt (by rw [curth0]; omega) h8 (by rw [curth0]),
        if_neg (by rw [curth0]; omega)]
    · exact rd_node_wr_node_cpu hN' hN hlt (by rw [curth0]; omega) h8
        (by rw [curth0]) hcc
  have ei : L.idleW (L.wr s (L.nodeAt s c off) v) = L.idleW s := by
    unfold LawfulStore.idleW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    by_cases hcc : c = L.cpu s
    · rw [hcc, rd_node_wr_node hN' hlt (by rw [idle8]; omega) h8 (by rw [idle8]),
        if_neg (by rw [idle8]; omega)]
    · exact rd_node_wr_node_cpu hN' hN hlt (by rw [idle8]; omega) h8
        (by rw [idle8]) hcc
  have hne : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s c off) v) (core.num.U64.wrapping_add (L.curW s) K) =
        L.mem s (core.num.U64.wrapping_add (L.curW s) K) := fun K hK hK8 =>
    L.mem_wr_ne (nodeAt_aligned hN hlt h8) (field_aligned (hT _ hcT) hK hK8)
      (fun e => node_ne_field hN hlt hcT (hT _ hcT) hK (UScalar.eq_of_val_eq e))
  refine ⟨ec, hs.ofKey ?_⟩
  simp only [ActKey, ea, ec, ei]
  rw [stA_eq, inqA_eq, hne 3328#u64 (by decide) (by decide), hne 3592#u64 (by decide) (by decide)]

set_option maxHeartbeats 16000000 in
/-- **`handle_interrupt` keeps `SchedAct`** (module docstring). -/
theorem interrupt.handle_interrupt.schedAct (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (irq : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => SchedAct st s' ⦄ := by
  have hST : P0.StoreTotal st := L.total
  have q := h.1.choose_spec.choose_spec
  unfold interrupt.handle_interrupt
  step with layout.irq.MAX.spec as ⟨mx, emx⟩
  split
  · refine WP.spec_bind (hA.mask_irq a irq true) fun a1 _ => ?_
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 hs
  step with P0.interrupt.irq_state.p0 st s irq hST as ⟨v⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => SchedAct st r.1) ?_ ?_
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
      refine WP.spec_bind (Pₘ := fun r : S × A => SchedAct st r.1) ?_ ?_
      · split
        all_goals try exact (WP.spec_ok _).2 hs
        rename_i ptr badge b x hcx
        split
        · obtain ⟨hn, hH⟩ := hty.2.1 ptr badge b x hcx
          exact notification.send_signal.schedAct hA s a ptr badge h hn hH (fun y hy' hb => hRV.blocked hy' hb) hs
        · exact (WP.spec_ok _).2 hs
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
      obtain ⟨c2, hs2⟩ : L.curW s2 = L.curW s ∧ SchedAct st s2 := by
        rw [e2]
        exact SchedAct.wrNodeW hs q.tcbs q.curT hN hN (by rw [rp]; omega) (by rw [rp]) (by rw [rp]; omega)
          (by rw [rp]; omega) (by rw [rp]; omega)
      have hN2 : NodePlaced st H.tcbs s2 (L.cpu s2) := by rw [e2]; simpa only [LawfulStore.cpu_wr] using hN.wr
      have ecpu : L.cpu s2 = L.cpu s := by rw [e2]; simp only [LawfulStore.cpu_wr]
      rw [e3, ← ecpu]
      exact (SchedAct.wrNodeW hs2 q.tcbs (by rw [c2]; exact q.curT) hN2 hN2 (by rw [av]; omega) (by rw [av])
        (by rw [av]; omega) (by rw [av]; omega) (by rw [av]; omega)).2
    split
    · unfold smp.handle_ipi
      refine WP.spec_bind (P0.layout.irq.id.p0 irq) fun ri _ => ?_
      split
      · obtain ⟨⟨Q, R, h1⟩, hB, -, -, hSg⟩ := id h
        refine WP.spec_bind (sched.reschedule_required.schedAct s Q R h1 hB hSg) ?_
        intro s1 h1'
        exact (WP.spec_ok _).2 h1'
      · exact (WP.spec_ok _).2 hs
    · refine WP.spec_bind (Pₘ := fun _ : A => True) ?_ fun t _ => (WP.spec_ok _).2 hs
      split
      · exact WP.spec_mono (hA.mask_irq a irq true) fun _ _ => trivial
      · exact (WP.spec_ok _).2 trivial
  · rintro ⟨s1, a1⟩ h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (hA.ack_irq a1 irq) fun a2 _ => ?_
    exact (WP.spec_ok _).2 h1

end

end Fl4ProofsA64.P1.W7.R.ST
