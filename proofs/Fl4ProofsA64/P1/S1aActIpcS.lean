import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.QueueXfer
import Fl4ProofsA64.P1.QueueFinCur
/-!
P1 (aarch64, A64-P1 Wave-26 slot 3): **`SchedAct` through the sub-steps of `endpoint.send_ipc`**.

* **`SchedBut st t`**: the five words `SchedAct` reads are kept, except that the current thread's `STATE` may change when it is `t`.
  **`SchedBut.wr`**: a write of a word of `t` other than `IN_QUEUES`.
* **`SchedAct.block`**: after `SchedBut st t` writes, `schedule_tcb t` restores `SchedAct` (the blocking thread may be current).
* **`sched.set_blocked_on_reply.schedAct`**, **`endpoint.send_block.schedAct`** (the writes of the blocking send up to `schedule_tcb`),
  **`endpoint.send_ipc.block.schedAct`** (the whole blocking arm).
* **`SchedAct.epFoot`**: a write inside an endpoint / notification queue footprint; **`ep_append`**, **`ep_dequeue`** follow.
* **`reply_unlink`**, **`do_ipc_transfer`** (from `XferOKA`), **`SchedAct.wrΩ`** (reply and SC words), **`donate.schedAct_ne`**
  (at a non-zero action; the `action = 0` donation from the current thread is not covered).

Waking the receiver uses `set_thread_state.schedAct` (`S1aActPrim`), `unblock_sporadic.schedAct` (`S1aActSig`) and
`possible_switch_to.schedAct'` (`S1aActPst`). No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st) in
def SchedBut (t : U64) (s s' : S) : Prop :=
  L.actionW s' = L.actionW s ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧
    L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) ∧
    (L.curW s ≠ t → L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s))) ∧ L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s

theorem SchedBut.trans {t : U64} {s1 s2 s3 : S} (h1 : SchedBut st t s1 s2) (h2 : SchedBut st t s2 s3) :
    SchedBut st t s1 s3 := by
  obtain ⟨a1, c1, i1, q1, s1', k1, p1⟩ := h1
  obtain ⟨a2, c2, i2, q2, s2', k2, p2⟩ := h2
  rw [c1] at q2 s2'
  exact ⟨a2.trans a1, c2.trans c1, i2.trans i1, q2.trans q1, fun h => (s2' h).trans (s1' h), k2.trans k1, p2.trans p1⟩

theorem SchedBut.wr {s : S} {t K v : U64} (hT : TcbPlaced T) (hcT : L.curW s ∈ T) (ht : t ∈ T)
    (hN : NodePlaced st T s (L.cpu s)) (hK : K.val < 4096) (hK8 : K.val % 8 = 0) (h2 : K.val ≠ 3592) :
    SchedBut st t s (L.wr s (core.num.U64.wrapping_add t K) v) := by
  have hta := hT t ht
  have hfa : Aligned (core.num.U64.wrapping_add t K) := field_aligned hta hK hK8
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v) (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) :=
    fun o ho h8 => L.mem_wr_ne hfa (nodeAt_aligned hN ho h8)
      (fun e => node_ne_field (K := K) hN ho ht hta hK (UScalar.eq_of_val_eq e).symm)
  have tf : ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → (t = L.curW s → K.val ≠ K'.val) →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v) (core.num.U64.wrapping_add (L.curW s) K') =
        L.mem s (core.num.U64.wrapping_add (L.curW s) K') := fun K' hK' hK8' hne =>
    L.mem_wr_ne hfa (field_aligned (hT _ hcT) hK' hK8')
      (fun e => field_ne (K1 := K) (K2 := K') hta (hT _ hcT) hK hK' hne (UScalar.eq_of_val_eq e))
  refine ⟨act_wr_field hN ht hta rfl hK hK8, ?_, ?_, ?_, fun hne => ?_, L.ksb_wr _ _ _, L.cpu_wr _ _ _⟩
  · unfold LawfulStore.curW; simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  · unfold LawfulStore.idleW; simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  · rw [inqA_eq]; exact tf _ (by simp) (by simp) (fun _ => by simpa using h2)
  · rw [stA_eq]; exact tf _ (by simp) (by simp) (fun e => absurd e.symm hne)

/-- Blocking `t` (which may be current): the writes, then `schedule_tcb t`, which leaves the resume action if `t` is
current. -/
theorem SchedAct.block {s s1 : S} (t : obj.Tcb) (h : SchedAct st s) (b : SchedBut st t s s1)
    (hN : NodePlaced st T s (L.cpu s)) : sched.schedule_tcb st s1 t ⦃ s' => SchedAct st s' ⦄ := by
  obtain ⟨ea, ec, ei, eq, es, ek, ep⟩ := b
  refine sched.schedule_tcb.schedAct (T := T) s1 t (by rw [ep]; exact hN.ksb ek) (fun h0 hn => ?_) (fun h0 hn htc => ?_)
  · rw [ea] at h0; rw [ei, ec] at hn; rw [ec, eq]; exact (h h0 hn).2
  · rw [ea] at h0; rw [ei, ec] at hn; rw [ec] at htc ⊢; rw [es htc.symm]; exact (h h0 hn).1

theorem sched.set_blocked_on_reply.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (t : obj.Tcb) (r : U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    sched.set_blocked_on_reply st s t r ⦃ s' => SchedAct st s' ⦄ := by
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  rw [stA_eq] at e1
  have b1 : SchedBut st t s s1 := e1 ▸ SchedBut.wr hT hcT ht hN (by simp) (by simp) (by simp)
  have hN1 : NodePlaced st T s1 (L.cpu s1) := by rw [b1.2.2.2.2.2.2]; exact hN.ksb b1.2.2.2.2.2.1
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr s1 t r) fun s2 e2 => ?_
  have b2 : SchedBut st t s1 s2 := e2 ▸ SchedBut.wr hT (by rw [b1.2.1]; exact hcT) ht hN1 (by simp) (by simp) (by simp)
  exact hs.block t (b1.trans b2) hN

/-- The blocking arm of `send_ipc` up to `schedule_tcb` (`ep_append.schedAct` follows). -/
theorem endpoint.send_block.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (t : obj.Tcb) (ep badge f : U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 ep
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      sched.schedule_tcb st s4 t) ⦃ s' => SchedAct st s' ⦄ := by
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have step : ∀ (x : S) (K v : U64), SchedBut st t s x → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3592 →
      SchedBut st t s (L.wr x (core.num.U64.wrapping_add t K) v) := fun x K v b hK hK8 h2 =>
    b.trans (SchedBut.wr hT (by rw [b.2.1]; exact hcT) ht
      (by rw [b.2.2.2.2.2.2]; exact hN.ksb b.2.2.2.2.2.1) hK hK8 h2)
  have b0 : SchedBut st t s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  rw [stA_eq] at e1
  have b1 : SchedBut st t s s1 := e1 ▸ step s _ _ b0 (by simp) (by simp) (by simp)
  refine WP.spec_bind (obj.Tcb.set_block_obj.wr s1 t ep) fun s2 e2 => ?_
  have b2 : SchedBut st t s s2 := e2 ▸ step s1 _ _ b1 (by simp [blockA]) (by simp [blockA]) (by simp [blockA])
  refine WP.spec_bind (obj.Tcb.set_block_badge.wr s2 t badge) fun s3 e3 => ?_
  have b3 : SchedBut st t s s3 := e3 ▸ step s2 _ _ b2 (by simp) (by simp) (by simp)
  refine WP.spec_bind (obj.Tcb.set_block_flags.wr s3 t f) fun s4 e4 => ?_
  have b4 : SchedBut st t s s4 := e4 ▸ step s3 _ _ b3 (by simp) (by simp) (by simp)
  exact hs.block t b4 hN

/-- A write inside the queue footprint of an endpoint or notification. -/
theorem SchedAct.epFoot {X : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64} {e : U64}
    {W : List U64} (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hH : H e = some .ep ∨ H e = some .ntfn)
    (hW : ∀ w ∈ W, w ∈ T) (w : WritesIn st s s' (EpFoot W e)) (hs : SchedAct st s) : SchedAct st s' := by
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 hH
  obtain ⟨kf, -, kn⟩ := epfoot_keep h hEW he hW w
  have hcT : L.curW s ∈ T := h.curT
  refine hs.keep' (Or.inl (kn _ (by rw [act_val]; omega) (by rw [act_val])))
    (kn _ (by rw [curth0]; omega) (by rw [curth0])) (kn _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact kf _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact kf _ hcT _ (by simp) (by simp) (by simp) (by simp)

/-- `ep_append`, with `ep_append.foot`'s hypotheses. -/
theorem endpoint.ep_append.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (ep : U64)
    (t : obj.Tcb) (state : U64) (xs : List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hH : H ep = some .ep)
    (hE : EpPlaced T ep) (hq : QueueRel (L.mem s) T .Ep (L.epQ s ep) xs) (ht : t ∈ T) (hn : t ∉ xs)
    (hs : SchedAct st s) : endpoint.ep_append st s ep t state ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (endpoint.ep_append.foot s ep t state xs h.tcbs hE hq ht hn) fun s' w => ?_
  refine SchedAct.epFoot h (Or.inl hH) (fun y hy => ?_) w hs
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ht
  · exact hq.mem y hy

/-- `ep_append` keeps every `STATE` word. -/
theorem endpoint.ep_append.stKeep {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (ep : U64)
    (t : obj.Tcb) (state : U64) (xs : List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hH : H ep = some .ep)
    (hE : EpPlaced T ep) (hq : QueueRel (L.mem s) T .Ep (L.epQ s ep) xs) (ht : t ∈ T) (hn : t ∉ xs) :
    endpoint.ep_append st s ep t state ⦃ s' => ∀ y ∈ T, L.mem s' (stA y) = L.mem s (stA y) ⦄ := by
  refine WP.spec_mono (endpoint.ep_append.foot s ep t state xs h.tcbs hE hq ht hn) fun s' w y hy => ?_
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : ep ∈ E := (hEW.2.2.2.2.2.2.2.1 ep).2 (Or.inl hH)
  obtain ⟨kf, -, -⟩ := epfoot_keep h hEW he (fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht
    · exact hq.mem y hy) w
  rw [stA_eq]; exact kf y hy _ (by simp) (by simp) (by simp) (by simp)

theorem endpoint.ep_dequeue.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (htX : t ∉ X)
    (hb : Blocked (L.mem s (stA t))) (hs : SchedAct st s) :
    endpoint.ep_dequeue st s (L.mem s (blockA t)) t ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (endpoint.ep_dequeue.inv s t Q R h ht htX hb) ?_
  rintro s' ⟨-, f, -, nd, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hs.keep' (Or.inl (nd _ (by rw [act_val]; omega) (by rw [act_val])))
    (nd _ (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)

/-- `reply_unlink`, with `reply_unlink.inv`'s hypotheses; `t` not current at the resume action. -/
theorem ipc.reply_unlink.schedAct {X : Set U64} (s : S) (r : obj.Reply) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T)
    (hO : ObjsOK st Ω Sg Rp Scs Nt Z s) (hsub : ∀ b ∈ Sg, b ∈ Ω) (hr : r ∈ Rp) (ht0 : L.mem s (rTcbA r) = t)
    (hnr : ¬ Runnable (L.mem s (stA t))) (hx : t ∈ X ∨ ¬ Blocked (L.mem s (stA t))) (hs : SchedAct st s)
    (hne : L.actionW s = 0#u64 → L.curW s ≠ t) :
    ipc.reply_unlink st s r t ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (ipc.reply_unlink.inv s r t Q R h ht hO hsub hr ht0 hnr hx) ?_
  rintro s' ⟨-, -, k, -⟩
  exact hs.keepT h.curT k hne

/-- `do_ipc_transfer` keeps the action, current and idle words and every TCB word from `STATE` up (but the sender's
`FAULT_W1`). -/
theorem ipc.do_ipc_transfer.schedAct {A : Type _} {ar : machine.Arch A} {U : Set U64} {G : S → Prop}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U G) {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (s : S) (a : A) (snd ep badge : U64) (grant : Bool) (rcv : U64) (hsnd : snd ∈ T) (hrcv : rcv ∈ T)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s) (hG : G s)
    (hs : SchedAct st s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ T := h.curT
  refine WP.spec_mono (hxf Ac X Q R s a snd ep badge grant rcv hsnd hrcv h hB hX hS hSg hU hG) ?_
  rintro s' ⟨-, -, -, -, -, ⟨ea, ec, ei, -, f, -⟩, -⟩
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (fun _ => by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (fun _ => by simp)

/-- A write of a word of `Ω` (reply and SC words). -/
theorem SchedAct.wrΩ {X : Set U64} {s : S} {b v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hb : b ∈ Ω) (hs : SchedAct st s) : SchedAct st (L.wr s b v) :=
  hs.wrOut h.tcbs h.curT (h.nodes _ h.cur) h.cur (h.omega _ hb)

/-- `donate` at a non-zero action leaves a non-zero action (`donate.curR`). -/
theorem schedcontext.donate.schedAct_ne {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc dst c : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hsc : sc ∈ Scs) (hdst : dst ∈ T) (hc : c ∈ T)
    (hne : dst ≠ c) (hrv : L.mem s (runVcpuA dst) = 0#u64) (ha : L.actionW s ≠ 0#u64) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => SchedAct st s' ⦄ := by
  refine WP.spec_mono (schedcontext.donate.curR hA s a sc dst c h hsc hdst hc hne hrv) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  intro h0
  rcases hh.2.2.2.1 with e | e
  · exact absurd (e.symm.trans h0) ha
  · rw [e] at h0; exact absurd h0 (by decide)

/-- The writes of the blocking arm of `send_ipc` (the queue facts after `schedule_tcb` as `send_ipc.blockFoot`), with the sender's new
`STATE` (W28: `endpoint.send_ipc.blockArm.schedAct` below is the corollary without it). -/
theorem endpoint.send_ipc.blockArm.schedAct' {A : Type _} (s : S) (a : A) (t e badge f : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hc : CanBlock st T Ac s t) (hH : H e = some .ep) (hs : SchedAct st s) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => SchedAct st s' ∧ L.mem s' (stA t) = sched.TS_BLOCKED_ON_SEND ⦄ := by
  have ht := hc.mem
  have hta := h.tcbs t ht
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have step : ∀ (x : S) (K v : U64), SchedBut st t s x → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3592 →
      SchedBut st t s (L.wr x (core.num.U64.wrapping_add t K) v) := fun x K v b hK hK8 h2 =>
    b.trans (SchedBut.wr hT (by rw [b.2.1]; exact hcT) ht
      (by rw [b.2.2.2.2.2.2]; exact hN.ksb b.2.2.2.2.2.1) hK hK8 h2)
  have b0 : SchedBut st t s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  step with obj.Tcb.set_state.spec as ⟨s1, e1⟩
  step with obj.Tcb.set_block_obj.wr as ⟨s2, e2⟩
  step with obj.Tcb.set_block_badge.wr as ⟨s3, e3⟩
  step with obj.Tcb.set_block_flags.wr as ⟨s4, e4⟩
  have h1 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s1 Q R := by
    rw [e1]; exact blk_set_state h hc
  have h2 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s2 Q R := by
    rw [e2]; exact inv_wr_fieldX (K := 3336#u64) h1 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h3 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s3 Q R := by
    rw [e3]; exact inv_wr_fieldX (K := 3344#u64) h2 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  have h4 : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s4 Q R := by
    rw [e4]; exact inv_wr_fieldX (K := 3352#u64) h3 ht (Or.inr rfl) (by simp) (by simp) (by simp)
  rw [stA_eq] at e1
  have b4 : SchedBut st t s s4 := by
    have b1 : SchedBut st t s s1 := e1 ▸ step s _ _ b0 (by simp) (by simp) (by simp)
    have b2 : SchedBut st t s s2 := e2 ▸ step s1 _ _ b1 (by simp [blockA]) (by simp [blockA]) (by simp [blockA])
    have b3 : SchedBut st t s s3 := e3 ▸ step s2 _ _ b2 (by simp) (by simp) (by simp)
    exact e4 ▸ step s3 _ _ b3 (by simp) (by simp) (by simp)
  have w4 : WritesIn st s s4 (BlkFoot st s t 0#u64) := by
    rw [e4, e3, e2, e1]
    exact blk_wr_field hta (blk_wr_field hta (blk_wr_field hta (blk_wr_field (K := 3328#u64) hta
      (WritesIn.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)
  have v4 : L.mem s4 (stA t) = sched.TS_BLOCKED_ON_SEND := by
    rw [e4, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e3, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1, stA_eq]
    exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  refine WP.spec_bind (WP.spec_and (sched.schedule_tcb.blk s4 t h4 (by rw [v4]; exact blocked_not_runnable (Or.inl rfl)))
    (hs.block t b4 hN)) ?_
  rintro s5 ⟨⟨h5, e5, -⟩, hs5⟩
  obtain ⟨w5, -, st5, -, -, -⟩ := blk_sched h4 ht w4 b4.1 e5
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 e heE
  obtain ⟨kf, -, -, ke⟩ := blkfoot_keep h hEW ht (fun h0 => absurd rfl h0) w5
  have hqe : L.epQ s5 e = L.epQ s e := by simp only [LawfulStore.epQ, (ke e heE).1, (ke e heE).2]
  have hq5 : QueueRel (L.mem s5) T .Ep (L.epQ s5 e) (EQ e) :=
    { nodup := hq.nodup, mem := hq.mem, head := by rw [hqe]; exact hq.head, last := by rw [hqe]; exact hq.last
      seg := hq.seg.congr fun y hy =>
        ⟨kf y (hq.mem y hy) (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]) (fun _ => by simp [prevOff]),
         kf y (hq.mem y hy) (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff]) (fun _ => by simp [nextOff])⟩ }
  have hn : t ∉ EQ e := fun hm => hc.nb (hEW.2.2.2.1 e heE t hm).2.2
  refine WP.spec_bind (WP.spec_and (endpoint.ep_append.schedAct s5 e t obj.EP_SEND (EQ e) h5 hH hE hq5 ht hn hs5)
    (endpoint.ep_append.stKeep s5 e t obj.EP_SEND (EQ e) h5 hH hE hq5 ht hn))
    fun s6 ⟨hs6, st6⟩ => (WP.spec_ok _).2 ⟨hs6, by rw [st6 t ht, st5, v4]⟩

theorem endpoint.send_ipc.blockArm.schedAct {A : Type _} (s : S) (a : A) (t e badge f : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hc : CanBlock st T Ac s t) (hH : H e = some .ep) (hs : SchedAct st s) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => SchedAct st s' ⦄ :=
  WP.spec_mono (endpoint.send_ipc.blockArm.schedAct' s a t e badge f Q R h hc hH hs) fun _ hh => hh.1

/-- **`send_ipc` on an idle or sending endpoint** keeps `SchedAct`, the blocking sender in `BLOCKED_ON_SEND` (W28; `block.schedAct` below is
the corollary without it). -/
theorem endpoint.send_ipc.block.schedAct' {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (hc : blocking = true → CanBlock st T Ac s t)
    (hH : H e = some .ep) (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64) (hs : SchedAct st s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ∧ (blocking = true → L.mem s' (stA t) = sched.TS_BLOCKED_ON_SEND) ⦄ := by
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · split
    · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
        exact WP.spec_mono (endpoint.send_ipc.blockArm.schedAct' s a t e badge _ Q R h (hc ‹_›) hH hs)
          fun _ hh => ⟨hh.1, fun _ => hh.2⟩
    · rename_i hnb
      simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hs, fun hb => absurd hb hnb⟩
  · split
    · split
      · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
          exact WP.spec_mono (endpoint.send_ipc.blockArm.schedAct' s a t e badge _ Q R h (hc ‹_›) hH hs)
          fun _ hh => ⟨hh.1, fun _ => hh.2⟩
      · rename_i hnb
        simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hs, fun hb => absurd hb hnb⟩
    · exfalso
      rename_i h1 h2
      rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
      rcases hst0 with e0 | e0 <;> rw [← hv] at e0 <;> contradiction

/-- **`send_ipc` on an idle or sending endpoint** (the sender blocks, or returns if non-blocking) keeps `SchedAct`, with
`send_ipc.block`'s hypotheses. -/
theorem endpoint.send_ipc.block.schedAct {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (hc : blocking = true → CanBlock st T Ac s t)
    (hH : H e = some .ep) (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64) (hs : SchedAct st s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SchedAct st s' ⦄ :=
  WP.spec_mono (endpoint.send_ipc.block.schedAct' ar s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R h hc hH hst0 hs) fun _ hh => hh.1

end

end Fl4ProofsA64.P1
