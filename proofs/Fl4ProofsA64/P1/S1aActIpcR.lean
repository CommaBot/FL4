import Fl4ProofsA64.P1.S1aActSig

/-!
P1 (aarch64, A64-P1 Wave-26 slot 4): **`SchedAct` through the steps of the receive and reply paths** (leaf lemmas, no composite
walk; the generic lemmas are `S1aActSig`'s).

* **`SchedAct.wrOmega`**: a write of a heap word of `Ω` (reply, SC, notification and endpoint words).
* **`endpoint.ep_dequeue.schedAct`**, **`endpoint.ep_append.schedAct`**: endpoint queue links and endpoint words.
* **`faults.clear_fault.schedAct`**, **`ipc.reply_unlink.schedAct`**: unconditional.
* **`recv_block.schedAct`**: the blocking arm of `wait_for_sender` up to its `schedule_tcb`: the thread (typically the current one)
  gets `BlockedOnRecv`; if it is current at the resume action, `schedule_tcb` leaves that action.
* **`sched.set_blocked_on_reply.schedAct`** (`reply_push`'s step on the caller), **`ipc.reply_remove_tcb.schedAct`** (not current at
  the resume action).
* **`sporadic.unblock_check.schedAct`**: refill ring writes (`complete_signal`, `do_reply_transfer`).
* **`SchedAct.curNeR`**: a thread blocked in the wider sense (`BlockedR`, so also on a reply: the caller being replied to) is not the
  current one at the resume action.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

theorem SchedAct.wrOmega {X : Set U64} {s : S} {b v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (hs : SchedAct st s) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hb : b ∈ Ω) : SchedAct st (L.wr s b v) :=
  hs.wrOut h.tcbs h.curT (h.nodes _ h.cur) h.cur (h.omega _ hb)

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

/-- `ep_append` of a thread being blocked (`ep_append_kw`'s hypotheses). -/
theorem endpoint.ep_append.schedAct {s : S} {e t state : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s Q R) (ht : t ∈ T) (hH : H e = some .ep)
    (hs : SchedAct st s) : endpoint.ep_append st s e t state ⦃ s' => SchedAct st s' ⦄ := by
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 e he
  have htn : t ∉ EQ e := fun hm => (hEW.2.2.2.1 e he t hm).1 (Or.inr rfl)
  refine WP.spec_mono (endpoint.ep_append.foot s e t state (EQ e) h.tcbs hE hq ht htn) fun s' w => ?_
  have hW : ∀ y ∈ t :: EQ e, y ∈ T := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht
    · exact hq.mem y hy
  obtain ⟨f, -, nd⟩ := epfoot_keep h hEW he hW w
  have hcT : L.curW s ∈ T := h.curT
  refine hs.keep' (Or.inl (nd _ (by rw [act_val]; omega) (by rw [act_val])))
    (nd _ (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)

theorem faults.clear_fault.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    faults.clear_fault st s t ⦃ s' => SchedAct st s' ⦄ := by
  unfold faults.clear_fault
  refine WP.spec_mono (obj.Tcb.set_fault_type.spec s t _) fun s' e => ?_
  subst e
  rw [show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl]
  exact hs.wrTcb h.tcbs h.curT ht (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp)

theorem ipc.reply_unlink.schedAct {X : Set U64} (s : S) (r : obj.Reply) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T)
    (hO : ObjsOK st Ω Sg Rp Scs Nt Z s) (hsub : ∀ b ∈ Sg, b ∈ Ω) (hr : r ∈ Rp) (hs : SchedAct st s) :
    ipc.reply_unlink st s r t ⦃ s' => SchedAct st s' ⦄ := by
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s1, s1_post⟩
  subst s1_post
  have hrΩ := hsub _ (hO.tcbW hr)
  obtain ⟨h1, -⟩ := wr_omega (v := 0#u64) h hrΩ
  exact sched.set_thread_state.schedAct _ t _ h1 ht (hs.wrOmega h hrΩ)

/-- A write of a TCB word other than `STATE` / `IN_QUEUES` keeps the action, current and idle words and every thread's two words. -/
theorem wr_tcb_keys {s : S} {t K v : U64} (hT : TcbPlaced T) (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s))
    (hK : K.val < 4096) (hK8 : K.val % 8 = 0) (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3592) :
    let s' := L.wr s (core.num.U64.wrapping_add t K) v
    L.actionW s' = L.actionW s ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧
      (∀ y ∈ T, L.mem s' (stA y) = L.mem s (stA y)) ∧ (∀ y ∈ T, L.mem s' (inqA y) = L.mem s (inqA y)) := by
  intro s'
  have hta := hT t ht
  have hfa : Aligned (core.num.U64.wrapping_add t K) := field_aligned hta hK hK8
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    simp only [s', LawfulStore.cpu_wr, nodeAt_wr]
    exact L.mem_wr_ne hfa (nodeAt_aligned hN ho h8)
      (fun e => node_ne_field (K := K) hN ho ht hta hK (UScalar.eq_of_val_eq e).symm)
  have tf : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → K.val ≠ K'.val →
      L.mem s' (core.num.U64.wrapping_add y K') = L.mem s (core.num.U64.wrapping_add y K') := fun y hy K' hK' hK8' hne =>
    L.mem_wr_ne hfa (field_aligned (hT y hy) hK' hK8')
      (fun e => field_ne (K1 := K) (K2 := K') hta (hT y hy) hK hK' (fun _ => hne) (UScalar.eq_of_val_eq e))
  refine ⟨?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · unfold LawfulStore.actionW; exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  · unfold LawfulStore.curW; exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  · unfold LawfulStore.idleW; exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  · rw [stA_eq]; exact tf y hy _ (by simp) (by simp) (by simpa using h1)
  · rw [inqA_eq]; exact tf y hy _ (by simp) (by simp) (by simpa using h2)

/-- The blocking arm of `wait_for_sender` up to its `schedule_tcb`. -/
theorem recv_block.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (ep r : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_RECV
      let s2 ← obj.Tcb.set_block_obj st t s1 ep
      let s3 ← obj.Tcb.set_reply_obj st t s2 r
      sched.schedule_tcb st s3 t) ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (obj.Tcb.set_block_obj.wr _ t ep) fun s2 e2 => ?_
  subst e2
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr _ t r) fun s3 e3 => ?_
  subst e3
  have hcT : L.curW s ∈ T := h.curT
  obtain ⟨ea, ec, ei, hinq, hst, -⟩ := wr_state_keys (v := sched.TS_BLOCKED_ON_RECV) h ht
  have hN1 : NodePlaced st T (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV)
      (L.cpu (L.wr s (stA t) sched.TS_BLOCKED_ON_RECV)) := by
    rw [LawfulStore.cpu_wr]; exact (h.nodes _ h.cur).ksb (L.ksb_wr _ _ _)
  rw [blockA_eq, show replyA t = core.num.U64.wrapping_add t 3360#u64 from rfl]
  set s1 := L.wr s (stA t) sched.TS_BLOCKED_ON_RECV with hs1
  obtain ⟨ea2, ec2, ei2, st2, q2⟩ :=
    wr_tcb_keys (K := 3336#u64) (v := ep) h.tcbs ht hN1 (by simp) (by simp) (by simp) (by simp)
  set s2 := L.wr s1 (core.num.U64.wrapping_add t 3336#u64) ep with hs2
  have hN2 : NodePlaced st T s2 (L.cpu s2) := by
    rw [hs2, LawfulStore.cpu_wr]; exact hN1.ksb (L.ksb_wr _ _ _)
  obtain ⟨ea3, ec3, ei3, st3, q3⟩ :=
    wr_tcb_keys (K := 3360#u64) (v := r) h.tcbs ht hN2 (by simp) (by simp) (by simp) (by simp)
  set s3 := L.wr s2 (core.num.U64.wrapping_add t 3360#u64) r with hs3
  have hN3 : NodePlaced st T s3 (L.cpu s3) := by
    rw [hs3, LawfulStore.cpu_wr]; exact hN2.ksb (L.ksb_wr _ _ _)
  have eA : L.actionW s3 = L.actionW s := ea3.trans (ea2.trans ea)
  have eC : L.curW s3 = L.curW s := ec3.trans (ec2.trans ec)
  have eI : L.idleW s3 = L.idleW s := ei3.trans (ei2.trans ei)
  refine sched.schedule_tcb.schedAct s3 t hN3 (fun h0 hn => ?_) (fun h0 hn htc => ?_)
  · rw [eA] at h0; rw [eI, eC] at hn
    rw [eC, q3 _ hcT, q2 _ hcT, hinq _ hcT]; exact (hs h0 hn).2
  · rw [eA] at h0; rw [eI, eC] at hn; rw [eC] at htc ⊢
    rw [st3 _ hcT, st2 _ hcT, hst _ hcT htc.symm]; exact (hs h0 hn).1

theorem sporadic.unblock_check.schedAct {X : Set U64} (s : S) (t i : U64) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (i_post : i = L.mem s (scA t)) (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) (hs : SchedAct st s) :
    sporadic.unblock_check st s i ⦃ s' => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ T := h.curT
  refine WP.spec_mono (sporadic.unblock_check.all s t i h hB hX hS hSg ht i_post hi0 hiA) ?_
  rintro s' ⟨-, -, -, -, -, ea, ec, ei, f, -⟩
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp)

/-- `SchedAct.curNe` for `BlockedR` (the idle thread is not blocked, nor blocked on a reply; a non-idle current one is runnable). -/
theorem SchedAct.curNeR {s : S} {t : U64} (h : SchedAct st s) (hB : BoundInv st T Ac s)
    (hb : BlockedR (L.mem s (stA t))) (hnr : ¬ Runnable (L.mem s (stA t))) :
    L.actionW s = 0#u64 → L.curW s ≠ t := fun h0 e => by
  by_cases hi : L.idleW s = L.curW s
  · exact hB.idleNB (by rw [hi, e]; exact hb)
  · exact hnr (e ▸ (h h0 hi).1)

/-- `set_blocked_on_reply` (`reply_push`'s step on the caller). -/
theorem sched.set_blocked_on_reply.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (r : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    sched.set_blocked_on_reply st s t r ⦃ s' => SchedAct st s' ⦄ := by
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr _ t r) fun s2 e2 => ?_
  subst e2
  have hcT : L.curW s ∈ T := h.curT
  obtain ⟨ea, ec, ei, hinq, hst, -⟩ := wr_state_keys (v := sched.TS_BLOCKED_ON_REPLY) h ht
  have hN1 : NodePlaced st T (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY)
      (L.cpu (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY)) := by
    rw [LawfulStore.cpu_wr]; exact (h.nodes _ h.cur).ksb (L.ksb_wr _ _ _)
  rw [show replyA t = core.num.U64.wrapping_add t 3360#u64 from rfl]
  set s1 := L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY with hs1
  obtain ⟨ea2, ec2, ei2, st2, q2⟩ :=
    wr_tcb_keys (K := 3360#u64) (v := r) h.tcbs ht hN1 (by simp) (by simp) (by simp) (by simp)
  set s2 := L.wr s1 (core.num.U64.wrapping_add t 3360#u64) r with hs2
  have hN2 : NodePlaced st T s2 (L.cpu s2) := by
    rw [hs2, LawfulStore.cpu_wr]; exact hN1.ksb (L.ksb_wr _ _ _)
  have eA : L.actionW s2 = L.actionW s := ea2.trans ea
  have eC : L.curW s2 = L.curW s := ec2.trans ec
  have eI : L.idleW s2 = L.idleW s := ei2.trans ei
  refine sched.schedule_tcb.schedAct s2 t hN2 (fun h0 hn => ?_) (fun h0 hn htc => ?_)
  · rw [eA] at h0; rw [eI, eC] at hn
    rw [eC, q2 _ hcT, hinq _ hcT]; exact (hs h0 hn).2
  · rw [eA] at h0; rw [eI, eC] at hn; rw [eC] at htc ⊢
    rw [st2 _ hcT, hst _ hcT htc.symm]; exact (hs h0 hn).1

/-- `reply_remove_tcb` of a thread that is not current at the resume action (`SchedAct.curNeR` for one blocked on a reply). -/
theorem ipc.reply_remove_tcb.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T)
    (hO : ObjsOK st Ω Sg Rp Scs Nt Z s) (hsub : ∀ b ∈ Sg, b ∈ Ω) (hR : ReplyT st Rp Scs s t) (hhd : RHead st Rp s)
    (hnr : ¬ Runnable (L.mem s (stA t))) (hx : t ∈ X ∨ ¬ Blocked (L.mem s (stA t)))
    (hs : SchedAct st s) (hne : L.actionW s = 0#u64 → L.curW s ≠ t) :
    ipc.reply_remove_tcb st s t ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (ipc.reply_remove_tcb.inv s t Q R h ht hO hsub hR hhd hnr hx) ?_
  rintro s' ⟨-, -, k, -⟩
  exact hs.keepT h.curT k hne

end

end Fl4ProofsA64.P1
