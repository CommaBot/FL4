import Fl4ProofsA64.P1.S1aActIpcR
import Fl4ProofsA64.P1.S1aActPst
import Fl4ProofsA64.P1.QueueReplyX
/-!
P1 (aarch64, A64-P1 Wave-27 slot 4): **`SchedAct` leaves over the receive and reply paths**, instantiating the predicate-parameterised
walks `endpoint.receive_from_sender.ipcP` and `ipc.do_reply_transfer.bxiP` (Rule R).
* `PC st t0` = `SchedAct ∧ CurNeW st t0` (at the resume action a non-idle current thread is not `t0`, the woken / replied-to
  thread), the carried predicate; `PC.of_frames` keeps it from the action / current / idle frames.
* Proved hook lemmas: `PC.ep_dequeue`, `PC.unblock_sporadic`, `PC.unblock_check`, `PC.do_ipc_transfer`, `PC.set_thread_state`
  (`sched.schedule_tcb.keys`, `sched.set_thread_state.keys`), `PC.clear_fault`, `PC.handle_fault_reply`, `PC.possible_switch_to`
  (`sched.enqueue.keys`, `sched.possible_switch_to.keys`), `PC.donate_hook` (from a `donate` lemma given as a parameter).
* **`endpoint.receive_from_sender.schedAct`**: one named premise **[S] `hRP`** (`reply_push` keeps `PC` for a caller that is not
  current; needs `donate` at `action = 0`, `PC.donate_hook`, and the `hWΩ`/`hBr` hooks of `reply_push.ipcAP`). W28.
* **`ipc.do_reply_transfer.schedAct`**: two named premises **[S] `hRR`** (`reply_remove`: the donation of its `reply_pop` arm) and
  **[S] `hTL`** (`reply_tail`: `handle_timeout` goes through the unsplit `send_fault_ipc` walk). W28.
* For `receive_ipc.invP` with `P := SchedAct`: `endpoint.take_reply.schedAct`, `notification.maybe_return_sched_context.schedAct`.
  `receive_ipc.schedAct` is **not** delivered: `wait_for_sender` (hook `hWS`: a 60-line walk), `complete_signal` (hook `hcs`) and the
  `[S] hRP` are missing, and `invP`'s `hcs` hook has no `RecvPre` premise (the `RunVcpuInv` of `complete_signal.ipc` needs it).
-/
open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st) in
/-- The carried fact: at the resume action, a non-idle current thread is not `t0`. -/
def CurNeW (t0 : U64) (s : S) : Prop := L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t0

variable (st) in
/-- `SchedAct` together with `CurNeW`: the predicate the leaves carry through the hooks. -/
def PC (t0 : U64) (s : S) : Prop := SchedAct st s ∧ CurNeW st t0 s

theorem PC.of_frames {t0 : U64} {s s' : S} (h : PC st t0 s) (ea : L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64)
    (ec : L.curW s' = L.curW s) (ei : L.idleW s' = L.idleW s)
    (es : L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s)))
    (eq : L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s))) : PC st t0 s' :=
  ⟨h.1.keep' ea ec ei es eq, fun (h0 : L.actionW s' = 0#u64) (hn : L.idleW s' ≠ L.curW s') => by
    have h0' : L.actionW s = 0#u64 := by
      rcases ea with e | e
      · rw [← e]; exact h0
      · exact absurd h0 e
    rw [ei, ec] at hn; rw [ec]; exact h.2 h0' hn⟩

/-- `ep_dequeue` of the head sender keeps `PC` (hook `hDQ` of `receive_from_sender.ipcP`). -/
theorem PC.ep_dequeue {t0 : U64} (s : S) (e hd : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hdT : hd ∈ T) (hds : L.mem s (stA hd) = sched.TS_BLOCKED_ON_SEND)
    (hbe : L.mem s (blockA hd) = e) (hP : PC st t0 s) :
    Pres (PC st t0) id (endpoint.ep_dequeue st s e hd) := by
  subst hbe
  refine fun Qp hq => WP.spec_and hq (WP.spec_mono (endpoint.ep_dequeue.inv s hd Q R h hdT (by simp) (Or.inl hds)) ?_)
  rintro s' ⟨-, f, -, nd, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hP.of_frames (Or.inl (nd _ (by rw [act_val]; omega) (by rw [act_val])))
    (nd _ (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)

theorem CurNeW.of_frames {t0 : U64} {s s' : S} (h : CurNeW st t0 s) (ea : L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64)
    (ec : L.curW s' = L.curW s) (ei : L.idleW s' = L.idleW s) : CurNeW st t0 s' :=
  fun (h0 : L.actionW s' = 0#u64) (hn : L.idleW s' ≠ L.curW s') => by
    have h0' : L.actionW s = 0#u64 := by
      rcases ea with e | e
      · rw [← e]; exact h0
      · exact absurd h0 e
    rw [ei, ec] at hn; rw [ec]; exact h h0' hn

/-- `schedule_tcb` leaves the current and idle words and either keeps the action or makes it non-zero. -/
theorem sched.schedule_tcb.keys (s : S) (t : obj.Tcb) (hN : NodePlaced st T s (L.cpu s)) :
    sched.schedule_tcb st s t ⦃ s' => (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ∧ L.curW s' = L.curW s ∧
      L.idleW s' = L.idleW s ⦄ := by
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, rfl⟩
      · refine WP.spec_mono (sched.set_action.spec s _) fun s' e => ?_
        subst e
        refine ⟨Or.inr ?_, ?_, ?_⟩
        · rw [actionW_wr_act hN, choose_val]; decide
        · unfold LawfulStore.curW
          simp only [LawfulStore.cpu_wr, nodeAt_wr]
          rw [rd_node_wr_node hN (by rw [act_val]; omega) (by rw [curth0]; omega) (by rw [act_val]) (by rw [curth0]),
            if_neg (by rw [act_val, curth0]; omega)]
        · unfold LawfulStore.idleW
          simp only [LawfulStore.cpu_wr, nodeAt_wr]
          rw [rd_node_wr_node hN (by rw [act_val]; omega) (by rw [idle8]; omega) (by rw [act_val]) (by rw [idle8]),
            if_neg (by rw [act_val, idle8]; omega)]
    · exact (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, rfl⟩
  · exact (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, rfl⟩

/-- `set_thread_state` leaves the current and idle words and either keeps the action or makes it non-zero. -/
theorem sched.set_thread_state.keys {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t : obj.Tcb)
    (v : U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) :
    sched.set_thread_state st s t v ⦃ s' => (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ∧ L.curW s' = L.curW s ∧
      L.idleW s' = L.idleW s ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  obtain ⟨ea, ec, ei, -⟩ := wr_state_keys h ht
  refine WP.spec_mono (sched.schedule_tcb.keys (L.wr s (stA t) v) t
    (by rw [LawfulStore.cpu_wr]; exact (h.nodes _ h.cur).ksb (L.ksb_wr _ _ _))) ?_
  rintro s' ⟨ha, hc, hi⟩
  refine ⟨?_, hc.trans ec, hi.trans ei⟩
  rcases ha with e | e
  · exact Or.inl (e.trans ea)
  · exact Or.inr e

/-- `set_thread_state` keeps `PC`. -/
theorem PC.set_thread_state {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t v : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hP : PC st t0 s) :
    Pres (PC st t0) id (sched.set_thread_state st s t v) := fun Qp hq =>
  WP.spec_and hq (WP.spec_mono (WP.spec_and (sched.set_thread_state.schedAct s t v h ht hP.1)
    (sched.set_thread_state.keys s t v h ht)) fun _ hh => ⟨hh.1, hP.2.of_frames hh.2.1 hh.2.2.1 hh.2.2.2⟩)

/-- `unblock_sporadic` keeps `PC`. -/
theorem PC.unblock_sporadic {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (hP : PC st t0 s) :
    Pres (PC st t0) id (endpoint.unblock_sporadic st s t) := by
  refine fun Qp hq => WP.spec_and hq (WP.spec_mono (endpoint.unblock_sporadic.all s t h hB hX hS hSg ht) ?_)
  rintro s' ⟨-, -, -, -, -, ea, ec, ei, f, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hP.of_frames (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp)

/-- The message transfer keeps `PC`. -/
theorem PC.do_ipc_transfer {t0 : U64} {A : Type _} {ar : machine.Arch A} {U : Set U64} {G : S → Prop}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (s : S) (a : A) (snd ep badge : U64) (grant : Bool) (rcv : U64) (hsnd : snd ∈ T) (hrcv : rcv ∈ T)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s) (hG : G s)
    (hP : PC st t0 s) : Pres (PC st t0) id (ipc.do_ipc_transfer st ar s a snd ep badge grant rcv) := by
  refine fun Qp hq => WP.spec_and hq (WP.spec_mono (hxf Ac X Q R s a snd ep badge grant rcv hsnd hrcv h hB hX hS hSg hU hG) ?_)
  rintro s' ⟨-, -, -, -, -, ⟨ea, ec, ei, -, f, -⟩, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hP.of_frames (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (fun _ => by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (fun _ => by simp)

/-- `unblock_check` keeps `PC`. -/
theorem PC.unblock_check {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t i : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (i_post : i = L.mem s (scA t))
    (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) (hP : PC st t0 s) :
    Pres (PC st t0) id (sporadic.unblock_check st s i) := by
  refine fun Qp hq => WP.spec_and hq
    (WP.spec_mono (sporadic.unblock_check.all s t i h hB hX hS hSg ht i_post hi0 hiA) ?_)
  rintro s' ⟨-, -, -, -, -, ea, ec, ei, f, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hP.of_frames (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp)

/-- Clearing a thread's fault word keeps `PC`. -/
theorem PC.clear_fault {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (i : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : i ∈ T) (hP : PC st t0 s) :
    PC st t0 (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) := by
  rw [show faultA i = core.num.U64.wrapping_add i 3376#u64 from rfl]
  obtain ⟨ea, ec, ei, es, eq⟩ := wr_tcb_keys (K := 3376#u64) (v := fl4_abi.consts.fault.NullFault) h.tcbs ht
    (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp)
  have hcT : L.curW s ∈ T := h.curT
  exact hP.of_frames (Or.inl ea) ec ei (es _ hcT) (eq _ hcT)

/-- The fault reply (`handle_fault_reply`) keeps `PC`: it writes only the receiver's user context. -/
theorem PC.handle_fault_reply {t0 : U64} {A : Type _} {ar : machine.Arch A} {X : Set U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (a : A) (rcv snd : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : rcv ∈ T) (hP : PC st t0 s) :
    Pres (PC st t0) (fun r => r.2.1) (faults.handle_fault_reply st ar s a rcv snd) := by
  refine fun Qp hq => WP.spec_and hq (WP.spec_mono (faults.handle_fault_reply.rf (ar := ar) (s := s) (a := a) (rcv := rcv)
    (snd := snd) h.tcbs hr) ?_)
  intro r w
  have hU : UserOK st T Cs Ω H (∅ : Set U64) s := fun b hb => absurd hb (by simp)
  obtain ⟨f, -, hnd, -⟩ := xfer_keep h hU w
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem r.2.1 (L.nodeAt r.2.1 (L.cpu r.2.1) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [w.2.1, nodeAt_of_ksb w.1]; exact hnd _ h.cur o ho h8
  have hcT : L.curW s ∈ T := h.curT
  refine hP.of_frames (Or.inl (nd _ (by rw [act_val]; omega) (by rw [act_val])))
    (nd _ (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp)

/-- `enqueue` leaves the action, current and idle words. -/
theorem sched.enqueue.keys (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) :
    sched.enqueue st s t ⦃ s' => L.actionW s' = L.actionW s ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.enqueue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  obtain ⟨-, -, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht p128 hw
  exact ⟨ea, ec, ei⟩

/-- `possible_switch_to` leaves the current and idle words and either keeps the action or makes it non-zero. -/
theorem sched.possible_switch_to.keys (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac) :
    sched.possible_switch_to st s t ⦃ s' => (L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64) ∧
      L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ⦄ := by
  unfold sched.possible_switch_to
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  split
  · exact (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, rfl⟩
  rename_i hi0
  have hbd : L.mem s (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
  step with sched.in_release_queue.spec as ⟨b, b_post⟩
  split
  · exact (WP.spec_ok _).2 ⟨Or.inl rfl, rfl, rfl⟩
  rename_i hb
  have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
    not_not.1 (fun hc => hb (by rw [b_post]; exact decide_eq_true hc))
  unfold sched.cur_domain
  step with obj.ks_get.spec as ⟨i1, _⟩
  step with obj.Tcb.domain.spec as ⟨i2, _⟩
  split
  · exact WP.spec_mono (sched.enqueue.keys s t Q R h hS ht) fun _ ⟨a, c, i⟩ => ⟨Or.inl a, c, i⟩
  step with obj.Tcb.affinity.spec as ⟨i3, _⟩
  step with LawfulStore.cur_cpu_spec as ⟨i4, _⟩
  split
  · exact WP.spec_mono (sched.enqueue.keys s t Q R h hS ht) fun _ ⟨a, c, i⟩ => ⟨Or.inl a, c, i⟩
  step with sched.action.spec as ⟨i5, _⟩
  split
  · refine WP.spec_bind (sched.reschedule_required.sch s Q R h hB hS) ?_
    rintro s1 ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ea1, ec1, -⟩
    refine WP.spec_mono (sched.enqueue.keys s1 t Q1 R1 h1 (hS.fr f1) ht) ?_
    rintro s' ⟨a, c, i⟩
    exact ⟨Or.inr (by rw [a, ea1]; decide), c.trans ec1, i.trans f1.idle⟩
  · refine WP.spec_mono (sched.set_action.sch s t Q R h hB hS (Or.inr (Or.inr ht))
      (fun _ => ⟨hrun, fun c hc => h.notR ht hr0 hc⟩) (fun _ => hbd)
      (fun e => absurd (e ▸ ht) (notT_small h.tcbs (by simp))) (fun _ => hta hbd)) fun s' h' => ?_
    refine ⟨Or.inr fun h0 => ?_, h'.2.2.1, h'.1.fr.idle⟩
    have e0 : t = 0#u64 := h'.2.1.symm.trans h0
    rw [e0] at ht
    exact notT_small h.tcbs (by simp) ht

/-- `possible_switch_to` of the carried thread keeps `PC`. -/
theorem PC.possible_switch_to {t0 : U64} (s : S) (t : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac) (ht0 : t = t0)
    (hP : PC st t0 s) : Pres (PC st t0) id (sched.possible_switch_to st s t) := by
  subst ht0
  refine fun Qp hq => WP.spec_and hq (WP.spec_mono (WP.spec_and
    (sched.possible_switch_to.schedAct' s t Q R h hB hS ht hrun hta hP.1 hP.2)
    (sched.possible_switch_to.keys s t Q R h hB hS ht hrun hta)) fun _ hh => ⟨hh.1, hP.2.of_frames hh.2.1 hh.2.2.1 hh.2.2.2⟩)

/-- **`receive_from_sender` keeps `SchedAct`** (leaf of `ipcP`, `P := PC st (head sender)`). **[S] `hRP`**: `reply_push` keeps `PC`
when its caller `hd` (blocked on send) is not current: the SC donation at `action = 0`; W28 (`donate` + `PC.donate_hook`). -/
theorem endpoint.receive_from_sender.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {U : Set U64} {G : S → Prop} (hxf : XferOK st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A)
    (thread e reply : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : ∀ s1, H e = some .ep → (L.epState s e = 1#u64 ∨ L.epState s e = 2#u64) →
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → G s1)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s thread)
    (hH : H e = some .ep) (hst : L.epState s e ≠ 0#u64 ∧ L.epState s e ≠ 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hRP : ∀ (X : Set U64) (s1 : S) (a1 : A) (hd thread reply : U64) (cd : Bool) (Q : U64 → U64 → List U64)
      (R : U64 → List U64), SchedQueuesInvX st T Cs Ω H X s1 Q R → BoundInv st T Ac s1 →
      XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 → hd ∈ T →
      L.mem s1 (stA hd) = sched.TS_BLOCKED_ON_SEND → CanBlock st T Ac s1 thread → thread ≠ hd → reply ≠ 0#u64 →
      reply ∈ Rp → L.mem s1 (rTcbA reply) = 0#u64 → L.mem s1 (runVcpuA thread) = 0#u64 →
      PC st (L.epQ s e).head s1 → Pres (PC st (L.epQ s e).head) Prod.fst (ipc.reply_push st ar s1 a1 hd thread reply cd)) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ := by
  have hst1 : L.epState s e = 1#u64 := by
    rcases ep_state3 h hH with e0 | e0 | e0
    · exact absurd e0 hst.1
    · exact e0
    · exact absurd e0 hst.2
  obtain ⟨hdT, hbe, hds, -⟩ := ep_head h hH (Or.inl rfl) hst1
  have hds := hds rfl
  have hcur : CurNeW st (L.epQ s e).head s := fun h0 _ =>
    SchedAct.curNe (t := (L.epQ s e).head) hs hB (by rw [hds]; exact Or.inl rfl) h0
  refine WP.spec_mono (endpoint.receive_from_sender.ipcP hA hxf (L.epQ s e).head (PC st (L.epQ s e).head)
    (fun s e hd Q R h hdT hH hhd hds hbe hP => PC.ep_dequeue s e hd Q R h hdT hds hbe hP)
    (fun X s a snd ep badge grant rcv Q R hsnd hrcv h hB hX hS hSg hU hG hP =>
      PC.do_ipc_transfer hxf.toA s a snd ep badge grant rcv hsnd hrcv h hB hX hS hSg hU hG hP)
    (fun X s t Q R h hB hX hS hSg ht hP => PC.unblock_sporadic s t h hB hX hS hSg ht hP)
    (fun X s a hd thread reply cd Q R h hB hX hS hSg hdT hds hc hne h0 hrp hrt hrv hP =>
      hRP X s a hd thread reply cd Q R h hB hX hS hSg hdT hds hc hne h0 hrp hrt hrv hP)
    (fun X s t v Q R h ht hP => PC.set_thread_state s t v h ht hP)
    (fun s t Q R h hB hSg ht hrun hsc ht0 hP => PC.possible_switch_to s t Q R h hB hSg ht hrun hsc ht0 hP)
    s a thread e reply Q R hG h hB hX hS hSg hU hc hH hst hr hRV hvm rfl ⟨hs, hcur⟩) fun _ hh => ⟨hh.1, hh.2.1⟩

/-- **`take_reply` keeps `SchedAct`** (hook `hTR` of `receive_ipc.invP`): only its `cancel_ipc` of the blocked thread writes. -/
theorem endpoint.take_reply.schedAct {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (t : U64)
    (reply_cap : capability.Cap) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hcap : ∀ p g, reply_cap = .Reply p g → p ∈ Rp) (hs : SchedAct st s) :
    endpoint.take_reply st ar s a t reply_cap ⦃ reply s' _ => SchedAct st s' ⦄ := by
  unfold endpoint.take_reply
  split
  case h_5 p g =>
    have hp := hcap p g rfl
    step with obj.Reply.tcb.blk as ⟨i, ei⟩
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 hs
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with tcb_ne.blk as ⟨b1, eb1⟩
    split
    · rename_i hb1
      obtain ⟨-, hiT, -, hst2⟩ := hX.2.1.back p hp (by rw [← ei]; exact hi0)
      rw [← ei] at hiT hst2
      have hne : L.actionW s = 0#u64 → L.curW s ≠ i := by
        rcases hst2 with e | e
        · exact SchedAct.curNeR hs hB (by rw [e]; exact Or.inr rfl) (by rw [e]; exact not_runnable_reply)
        · exact SchedAct.curNeR hs hB (by rw [e]; exact Or.inl (Or.inr (Or.inl rfl)))
            (by rw [e]; exact not_runnable_of_blocked (Or.inr (Or.inl rfl)))
      refine WP.spec_bind (ipc.cancel_ipc.schedAct s a i Q R h hiT hB hX hSg.sub hs hne) ?_
      rintro ⟨s1, a1⟩ h1
      exact (WP.spec_ok _).2 h1
    · exact (WP.spec_ok _).2 hs
  all_goals exact (WP.spec_ok _).2 hs

/-- **`maybe_return_sched_context` keeps `SchedAct`** (hook `hMR` of `receive_ipc.invP`). -/
theorem notification.maybe_return_sched_context.schedAct (s : S) (n t : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (hout : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.actionW s ≠ t)
    (hidle : L.idleW s ≠ t) (hs : SchedAct st s) :
    notification.maybe_return_sched_context st s n t ⦃ s' => SchedAct st s' ⦄ := by
  have hta := h.tcbs t ht
  unfold notification.maybe_return_sched_context
  step with obj.Ntfn.sc.any as ⟨i, _⟩
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hb
  have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  split
  · rename_i hii
    have hsc : L.mem s (scA t) = i := by rw [← ei1, hii]
    step with obj.Tcb.set_sc.wr as ⟨s1, e1⟩
    step with obj.Sc.set_tcb.wr as ⟨s2, e2⟩
    have key := unbind_state h hB hX hS hSg ht hout hidle hsc hi0
    rw [← e1, ← e2] at key
    obtain ⟨k1, kB, kB3, k3, k4, k5, q2, st2, a2, i2, r2, sa2, ks2⟩ := key
    step with sched.cur_thread.spec as ⟨t1, et1⟩
    step with tcb_eq.blk as ⟨b1, eb1⟩
    split
    · by_cases ha0 : L.actionW s2 = 0#u64
      · refine WP.spec_mono (sched.reschedule_required.resume s2 ha0) fun s3 e3 => ?_
        subst e3
        intro h0
        rw [actionW_wr_act (k1.nodes _ k1.cur)] at h0
        exact absurd h0 (by decide)
      · exact sched.reschedule_required.schedAct s2 Q R k1 (kB fun _ => ha0) k5
    · -- `t` is not current: two writes outside the key words
      have hw1 := wr_tcb_keys (K := 3464#u64) (v := 0#u64) h.tcbs ht (h.nodes _ h.cur) (by simp) (by simp) (by simp)
        (by simp)
      rw [← scA_eq] at hw1
      obtain ⟨-, ec1, -⟩ := hw1
      have hs1 : SchedAct st s1 := by
        rw [e1, scA_eq]
        exact hs.wrTcb h.tcbs h.curT ht (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp)
      obtain ⟨hiS, -, -⟩ := hX.2.2.bound t ht (by rw [hsc]; exact hi0)
      rw [hsc] at hiS
      have hm := h.omega _ (hSg.sub _ (hX.1.fixW i hiS).1)
      have hN1 : NodePlaced st T s1 (L.cpu s1) := by
        rw [e1, LawfulStore.cpu_wr]; exact (h.nodes _ h.cur).ksb (L.ksb_wr _ _ _)
      refine (WP.spec_ok _).2 ?_
      rw [e2]
      refine SchedAct.wrOut (Cs := Cs) hs1 h.tcbs ?_ hN1 ?_ ?_
      · rw [e1, ec1]; exact h.curT
      · rw [e1, LawfulStore.cpu_wr]; exact h.cur
      · rw [e1]; exact hm.ksb (L.ksb_wr _ _ _)
  · exact (WP.spec_ok _).2 hs
/-- **The donation hook of `ipc.reply_push.ipcAP` for `P := PC st t0`**, from a `donate` lemma given as the parameter `hdon`
(Slot 3's `schedcontext.donate.schedActP`). -/
theorem PC.donate_hook {t0 : U64} {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (caller callee : U64)
    (hdon : ∀ (s6 : S) (a : A) (sc dst c : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s6 → sc ∈ Scs → dst ∈ T → c ∈ T →
      dst ≠ c → L.mem s6 (runVcpuA dst) = 0#u64 → SchedAct st s6 →
      schedcontext.donate st ar s6 a sc dst ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s6 ∧
        L.idleW s' = L.idleW s6 ∧ (L.actionW s' = L.actionW s6 ∨ L.actionW s' ≠ 0#u64) ⦄)
    (hne : callee ≠ caller) (s6 : S) (r' : S × A) (Q6 : U64 → U64 → List U64) (R6 : U64 → List U64)
    (h6 : SchedQueuesInv st T Cs Ω H s6 Q6 R6) (hB : BoundInv st T Ac s6) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s6)
    (hS : SCsOK st T Ω Sg Scs Z Ac s6) (hSg : SgOK st Ω Sg s6) (hsc : L.mem s (scA caller) ∈ Scs) (hce : callee ∈ T)
    (hcl : caller ∈ T) (hrv : L.mem s6 (runVcpuA callee) = 0#u64)
    (heq : schedcontext.donate st ar s6 a (L.mem s (scA caller)) callee = ok r') (hP : PC st t0 s6) :
    PC st t0 r'.1 := by
  have hr := hdon s6 a (L.mem s (scA caller)) callee caller ⟨⟨Q6, R6, h6⟩, hB, hX, hS, hSg⟩ hsc hce hcl hne hrv hP.1
  rw [heq] at hr
  obtain ⟨hs', ec, ei, ea⟩ := (WP.spec_ok _).1 hr
  exact ⟨hs', hP.2.of_frames ea ec ei⟩
variable {P3Ok : S → Prop} {U : Set U64}

/-- **`do_reply_transfer` keeps `SchedAct`** (leaf of `bxiP`, `P := PC st (replied-to thread)`). **[S] `hRR`**: `reply_remove` keeps
`PC` (the donation of its `reply_pop` arm); **[S] `hTL`**: the `reply_tail` keeps `PC` (`handle_timeout` goes through the unsplit
`send_fault_ipc` walk). Both W28. -/
theorem ipc.do_reply_transfer.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (E : XferHyps st T Cs Ω H Sg Rp Scs Nt Z U P3Ok)
    (tmoAny : ∀ (Ac : Set U64) (s : S) (t : U64), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → t ∈ T →
      obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (userOK : ∀ (Ac : Set U64) (s : S), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → UserOK st T Cs Ω H U s)
    (rvAt : ∀ (Ac : Set U64) (s : S), XG st T Cs Ω H Sg Scs Z P3Ok s → BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s →
      RunVcpuInv st T s)
    (s : S) (a : A) (ct r : U64) (grant : Bool) (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hr : r ∈ Rp)
    (hct : ct ∈ T) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (hs : SchedAct st s)
    (hRR : ∀ (s1 : S) (a1 : A) (r1 i1 : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 → r1 ∈ Rp → i1 ∈ T →
      L.mem s1 (rTcbA r1) = i1 → L.mem s1 (stA i1) = sched.TS_BLOCKED_ON_REPLY → RunVcpuInv st T s1 →
      PC st (L.mem s (rTcbA r)) s1 → Pres (PC st (L.mem s (rTcbA r))) Prod.fst (ipc.reply_remove st ar s1 a1 r1 i1))
    (hTL : ∀ (s1 : S) (a1 : A) (i1 ft : U64), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s1 → RTail st T Ac s1 i1 →
      UserOK st T Cs Ω H U s1 → XG st T Cs Ω H Sg Scs Z P3Ok s1 → i1 = L.mem s (rTcbA r) →
      PC st (L.mem s (rTcbA r)) s1 → Pres (PC st (L.mem s (rTcbA r))) Prod.fst (replyTailProg ar st s1 a1 i1 ft)) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := by
  have hT := h.1.choose_spec.choose_spec.tcbs
  have hcT := h.1.choose_spec.choose_spec.curT
  have hcur0 : CurNeW st (L.mem s (rTcbA r)) s := by
    by_cases h0 : L.mem s (rTcbA r) = 0#u64
    · intro _ _ e
      exact (hT _ hcT).ne0 (by show (L.curW s).val = 0; rw [e.trans h0]; rfl)
    · obtain ⟨-, -, -, hst2⟩ := h.2.2.1.2.1.back r hr h0
      intro h0a _
      rcases hst2 with e | e
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inr rfl) (by rw [e]; exact not_runnable_reply) h0a
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inl (Or.inr (Or.inl rfl)))
          (by rw [e]; exact not_runnable_of_blocked (Or.inr (Or.inl rfl))) h0a
  refine WP.spec_mono (ipc.do_reply_transfer.bxiP hA E tmoAny userOK rvAt (L.mem s (rTcbA r))
    (PC st (L.mem s (rTcbA r)))
    hRR
    (fun s t i Q R q hB hX hS hSg ht ipost hi0 hiA hP => PC.unblock_check s t i q hB hX hS hSg ht ipost hi0 hiA hP)
    (fun s a snd ep badge grant rcv Q R hsnd hrcv q hB hX hS hSg hU hG hP =>
      PC.do_ipc_transfer (xferOK_ofA hA E) s a snd ep badge grant rcv hsnd hrcv q hB hX hS hSg hU hG hP)
    (fun s a rcv snd hb hr' hsnd hP => PC.handle_fault_reply s a rcv snd hb.1.choose_spec.choose_spec hr' hP)
    (fun s i v hb hi hP => PC.set_thread_state s i v hb.1.choose_spec.choose_spec hi hP)
    (fun s i hb hi hP => PC.clear_fault s i hb.1.choose_spec.choose_spec hi hP)
    hTL s a ct r grant h hr hct hG rfl ⟨hs, hcur0⟩) fun _ hh => ⟨hh.1, hh.2.1⟩

end
end Fl4ProofsA64.P1
