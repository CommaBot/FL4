import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.QueueRestart

/-!
P1 (aarch64, A64-P1 Wave-25 slot 4): **`SchedAct` through `release_enqueue`, `postpone` and `possible_switch_to`** (second batch of the
invariant's leaf lemmas; `S1aActPrim` has `dequeue`, `release_remove`, `enqueue`, `append`, `reschedule_required`).

* **`SchedAct.wrReprogram`**: a write of a node's `REPROGRAM` word keeps `SchedAct` (the key words are other words of the same node or
  TCB fields).
* **`SchedAct.wrOut`**: a write outside every TCB and node keeps `SchedAct`.
* **`sched.release_enqueue.schedAct`**: needs the edge hypothesis `cur = t → action ≠ 0` (it sets the thread's `Q_RELEASE` flag).
* **`sched.postpone.schedAct`**: `dequeue`; `release_enqueue`; `set_reprogram_on`, with the same edge hypothesis on the SC's thread.
* **`sched.possible_switch_to.schedAct`**: with `cur ≠ t`. Its three branches are `enqueue t`, `reschedule_required; enqueue t` and
  `set_action t`, none of which touches the current thread when `t` is another thread. At `t = cur` the first branch
  (`domain t ≠ cur_domain ∨ affinity t ≠ cpu`) would enqueue the current thread, so the lemma cannot drop `cur ≠ t` without an affinity
  and domain fact the invariants do not state.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **A write of a node word other than `CUR_THREAD`, `IDLE_THREAD`, `SCHED_ACTION` keeps `SchedAct` and the current thread** (`wrReprogram` with the offset a parameter). -/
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

/-- **A write of a node's `REPROGRAM` word keeps `SchedAct`** (the five key words are other words). -/
theorem SchedAct.wrReprogram {s : S} {c v : U64} (hs : SchedAct st s) (hT : TcbPlaced T) (hcT : L.curW s ∈ T)
    (hN : NodePlaced st T s c) (hN' : NodePlaced st T s (L.cpu s)) :
    SchedAct st (L.wr s (L.nodeAt s c layout.node.REPROGRAM) v) :=
  (SchedAct.wrNodeW hs hT hcT hN hN' (by rw [repr_val]; omega) (by rw [repr_val]) (by rw [repr_val]; omega)
    (by rw [repr_val]; omega) (by rw [repr_val]; omega)).2

/-- **A write outside every TCB and every node keeps `SchedAct`** (the five key words are TCB fields and words of the current node). -/
theorem SchedAct.wrOut {s : S} {b v : U64} (hs : SchedAct st s) (hT : TcbPlaced T) (hcT : L.curW s ∈ T)
    (hN : NodePlaced st T s (L.cpu s)) (hcs : L.cpu s ∈ Cs) (hb : OutsideObjs st T Cs s b) :
    SchedAct st (L.wr s b v) := by
  refine hs.ofKey ?_
  have hn : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b := fun o ho e => by
    have hv := nodeAt_val hN ho
    rw [e] at hv
    rcases hb.2.2 _ hcs with h | h <;> omega
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s b v) (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 =>
    L.mem_wr_ne hb.1 (nodeAt_aligned hN ho h8) (fun e => hn o ho (UScalar.eq_of_val_eq e.symm))
  have ea : L.actionW (L.wr s b v) = L.actionW s := by
    unfold LawfulStore.actionW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  have ec : L.curW (L.wr s b v) = L.curW s := by
    unfold LawfulStore.curW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  have ei : L.idleW (L.wr s b v) = L.idleW s := by
    unfold LawfulStore.idleW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  have hne : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s b v) (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K hK hK8 => L.mem_wr_ne hb.1 (field_aligned (hT _ hcT) hK hK8)
      (fun e => out_ne_field hb hcT (hT _ hcT) hK e.symm)
  simp only [ActKey, ea, ec, ei]
  rw [stA_eq, inqA_eq, hne 3328#u64 (by decide) (by decide), hne 3592#u64 (by decide) (by decide)]

/-- **`release_enqueue` keeps `SchedAct`, if the operated thread is not current at the resume action.** -/
theorem sched.release_enqueue.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hs : SchedAct st s)
    (hcur : L.curW s = t → L.actionW s ≠ 0#u64) :
    sched.release_enqueue st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hc := h.aff t ht
  refine WP.spec_mono (sched.release_enqueue.foot s t _ h.tcbs ht (h.notR ht hr0 hc) (h.nodes _ hc) (h.nodes _ h.cur)
    (h.release _ hc)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: R (L.mem s (affA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memTR hc hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht prel hw
  exact hs.qstep h.curT f hi ea ec fun e h0 _ _ _ => absurd h0 (hcur e)

/-- **`postpone` keeps `SchedAct`, if the SC's thread is not current at the resume action** (`dequeue`; `release_enqueue`;
`set_reprogram_on`). -/
theorem sched.postpone.schedAct (s : S) (sc : obj.Sc) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : L.mem s (scTcbA sc) ∈ T)
    (hr0 : (L.mem s (inqA (L.mem s (scTcbA sc))) &&& sched.Q_RELEASE) = 0#u64)
    (hcore : OutsideObjs st T Cs s (scCoreA sc)) (hcs : L.mem s (scCoreA sc) ∈ Cs) (hs : SchedAct st s)
    (hcur : L.curW s = L.mem s (scTcbA sc) → L.actionW s ≠ 0#u64) :
    sched.postpone st s sc ⦃ s' => SchedAct st s' ⦄ := by
  unfold sched.postpone
  step with obj.Sc.tcb.spec as ⟨t, t_post⟩
  subst t_post
  set t := L.mem s (scTcbA sc) with ht_def
  have hT := h.tcbs
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hN := h.nodes _ hc
  have hN' := h.nodes _ h.cur
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.dequeue.inv s t Q R h ht)
    (sched.dequeue.foot s t _ hT ht hp hN hN' ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1))
    (sched.dequeue.schedAct s t Q R h hS ht hs)) ?_
  rintro s1 ⟨⟨h1, hw1, -⟩, hs1⟩
  have hW1 : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f1, -, ea1, ec1, -⟩ := qfoot_keep h hS hW1 hc ht p128 hw1
  have hS1 := hS.fr f1
  have core1 : L.mem s1 (scCoreA sc) = L.mem s (scCoreA sc) :=
    hw1.mem_eq hcore.1 (qfoot_out hT hW1 hN hN' ht hc h.cur hcore)
  have hr1 : (L.mem s1 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hcn
    exact h.notR ht hr0 (h1.aff t ht) ((h1.released t ht).1 hcn)
  have hT1 := h1.tcbs
  have hc1 := h1.aff t ht
  have hN1 := h1.nodes _ hc1
  have hN1' := h1.nodes _ h1.cur
  refine WP.spec_bind (WP.spec_and (sched.release_enqueue.foot s1 t _ hT1 ht (h1.notR ht hr1 hc1) hN1 hN1'
    (h1.release _ hc1))
    (sched.release_enqueue.schedAct s1 t _ R h1 hS1 ht hr1 hs1
      (fun e => by rw [ea1]; exact hcur (ec1.symm.trans e)))) ?_
  rintro s2 ⟨⟨hw2, -⟩, hs2⟩
  have hW2 : ∀ w ∈ t :: R (L.mem s1 (affA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h1.memTR hc1 hw
  obtain ⟨-, -, -, ec2, -⟩ := qfoot_keep h1 hS1 hW2 hc1 ht prel hw2
  have core2 : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    (hw2.mem_eq hcore.1 (qfoot_out hT1 hW2 hN1 hN1' ht hc1 h1.cur (hcore.ksb hw1.1))).trans core1
  step with obj.Sc.cpu.spec as ⟨cpu, cpu_post⟩
  rw [core2] at cpu_post
  subst cpu_post
  refine WP.spec_mono (sched.set_reprogram_on.spec s2 _) fun s3 e3 => ?_
  subst e3
  have hksb : L.ksb s2 = L.ksb s := hw2.1.trans hw1.1
  have hN2 : NodePlaced st T s2 (L.mem s (scCoreA sc)) := (h.nodes _ hcs).ksb hksb
  have hN2' : NodePlaced st T s2 (L.cpu s2) := by
    rw [hw2.2.1, hw1.2.1]; exact (h.nodes _ h.cur).ksb hksb
  exact hs2.wrReprogram hT (by rw [ec2, ec1]; exact h.curT) hN2 hN2'

/-- **`possible_switch_to` keeps `SchedAct`, for a thread other than the current one** (module docstring: at `t = cur` its first branch
would enqueue the current thread). -/
theorem sched.possible_switch_to.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac)
    (hs : SchedAct st s) (hne : L.curW s ≠ t) :
    sched.possible_switch_to st s t ⦃ s' => SchedAct st s' ⦄ := by
  unfold sched.possible_switch_to
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hi0
  have hbd : L.mem s (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
  step with sched.in_release_queue.spec as ⟨b, b_post⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hb
  have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
    not_not.1 (fun hc => hb (by rw [b_post]; exact decide_eq_true hc))
  unfold sched.cur_domain
  step with obj.ks_get.spec as ⟨i1, _⟩
  step with obj.Tcb.domain.spec as ⟨i2, _⟩
  split
  · exact sched.enqueue.schedAct s t Q R h hS ht hs (fun e => absurd e hne)
  step with obj.Tcb.affinity.spec as ⟨i3, _⟩
  step with LawfulStore.cur_cpu_spec as ⟨i4, _⟩
  split
  · exact sched.enqueue.schedAct s t Q R h hS ht hs (fun e => absurd e hne)
  step with sched.action.spec as ⟨i5, _⟩
  split
  · refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s Q R h hB hS)
      (sched.reschedule_required.schedAct s Q R h hB hS)) ?_
    rintro s1 ⟨⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, -, ec1, k1⟩, hs1⟩
    exact sched.enqueue.schedAct s1 t Q1 R1 h1 (hS.fr f1) ht hs1 (fun e => absurd (ec1.symm.trans e) hne)
  · refine WP.spec_mono (sched.set_action.sch s t Q R h hB hS (Or.inr (Or.inr ht))
      (fun _ => ⟨hrun, fun c hc => h.notR ht hr0 hc⟩) (fun _ => hbd)
      (fun e => absurd (e ▸ ht) (notT_small h.tcbs (by simp))) (fun _ => hta hbd)) fun s' h' => ?_
    intro h0
    have e0 : t = 0#u64 := h'.2.1.symm.trans h0
    rw [e0] at ht
    exact absurd ht (notT_small h.tcbs (by simp))

end

end Fl4ProofsA64.P1
