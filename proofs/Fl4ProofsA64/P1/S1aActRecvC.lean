import Fl4ProofsA64.P1.S1aActRecvB
import Fl4ProofsA64.P1.S1aActSendRv

/-!
P1 (aarch64, A64-P1 Wave-29 slot 2): **the arm-restricted `Recv` entry from the start state** (`recv.entCN`), with
[J] `RunVcpuInv` at the exit.

* **`handle_recv.rvi`**: on the receive arms (`RecvN`) `handle_recv` keeps `RunVcpuInv`, which discharges the
  per-run premise `handle_recv ⦃ RunVcpuInv ⦄` of `recv.entN` / `recv.entBN`. The blocking, polling and
  active-notification arms write the `STATE` word only of the caller, which runs no VCPU (`Rv0`). Over
  `wait_for_sender.invP`, `receive_ipc.invPR`, `complete_signal.P`, `receive_signal.P` and `handle_recv.armP`.
* **`syscall.syscall.recv.entCN`**: start-state premises (`D`, `SysPlace`, `UserOK`, `CurRun`, `idle ≠ cur`, caller
  not in `TS_RUNNING_VM`) to `S1aStepEnt ∧ SchedAct ∧ CurRun ∧ RunVcpuInv` at the exit, blocking arm included. Left
  per run: the entry prefix's returns, the trap flag, `BudgetSuff` and the arm conditions `RecvN`. Nothing is asked
  of the notification state words: the active branch only needs the state not to be 0 or 1 (an empty queue).

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`. Covers neither a waiting sender nor a
fault.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st) in
/-- [J] `RunVcpuInv`, with the thread `t` running no VCPU (so its `STATE` word may be written). -/
def Rv0 (T : Set U64) (t : U64) (s : S) : Prop := RunVcpuInv st T s ∧ L.mem s (runVcpuA t) = 0#u64

theorem Rv0.rvSt {s s' : S} {t : U64} (h : Rv0 st T t s) (ht : t ∈ T) (f : RvSt st T s s') : Rv0 st T t s' :=
  ⟨h.1.rvSt f, (f t ht).2.trans h.2⟩

/-- A write of `t`'s `STATE` word. -/
theorem Rv0.wr_st {s : S} {t v : U64} (h : Rv0 st T t s) (hT : TcbPlaced T) (ht : t ∈ T) :
    Rv0 st T t (L.wr s (stA t) v) := by
  rw [stA_eq]
  have ha : Aligned (core.num.U64.wrapping_add t 3328#u64) := field_aligned (hT t ht) (by simp) (by simp)
  have rv : ∀ y ∈ T, L.mem (L.wr s (core.num.U64.wrapping_add t 3328#u64) v) (runVcpuA y) = L.mem s (runVcpuA y) :=
    fun y hy => L.mem_wr_ne ha (field_aligned (K := 3672#u64) (hT y hy) (by simp) (by simp))
      (fun e => field_ne (K1 := 3328#u64) (K2 := 3672#u64) (hT t ht) (hT y hy) (by simp) (by simp) (fun _ => by simp)
        (UScalar.eq_of_val_eq e))
  refine ⟨h.1.keep' rv fun y hy => ?_, (rv t ht).trans h.2⟩
  by_cases e : y = t
  · exact Or.inr (e ▸ h.2)
  · refine Or.inl ?_
    rw [stA_eq]
    exact L.mem_wr_ne ha (field_aligned (K := 3328#u64) (hT y hy) (by simp) (by simp))
      (fun e' => field_ne (K1 := 3328#u64) (K2 := 3328#u64) (hT t ht) (hT y hy) (by simp) (by simp)
        (fun x => absurd x.symm e) (UScalar.eq_of_val_eq e'))

/-- `schedule_tcb` writes at most the node's action word. -/
theorem sched.schedule_tcb.rvst (s : S) (t : obj.Tcb) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) :
    sched.schedule_tcb st s t ⦃ s' => RvSt st T s s' ⦄ := by
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 (RvSt.refl _)
      · refine WP.spec_mono (sched.set_action.spec s _) fun s' e => ?_
        subst e
        have w : ∀ (v : U64), ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
            L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) v) (core.num.U64.wrapping_add y K) =
              L.mem s (core.num.U64.wrapping_add y K) := fun v y hy K hK hK8 =>
          L.mem_wr_ne (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])) (field_aligned (hT y hy) hK hK8)
            (fun e => node_ne_field hN (by rw [act_val]; omega) hy (hT y hy) hK (UScalar.eq_of_val_eq e))
        exact fun y hy => ⟨by rw [stA_eq]; exact w _ y hy _ (by simp) (by simp), w _ y hy 3672#u64 (by simp) (by simp)⟩
    · exact (WP.spec_ok _).2 (RvSt.refl _)
  · exact (WP.spec_ok _).2 (RvSt.refl _)

/-- The head of both blocking arms: `STATE`, the block object, then (endpoint) the reply object, then `schedule_tcb`. -/
theorem blockHead.rvi {X : Set U64} (s : S) (t v e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hr : Rv0 st T t s) :
    (do
      let s1 ← obj.Tcb.set_state st t s v
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      sched.schedule_tcb st s2 t) ⦃ s' => Rv0 st T t s' ⦄ ∧
    ∀ r, (do
      let s1 ← obj.Tcb.set_state st t s v
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_reply_obj st t s2 r
      sched.schedule_tcb st s3 t) ⦃ s' => Rv0 st T t s' ⦄ := by
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  have r1 := hr.wr_st (v := v) hT ht
  have r2 := r1.rvSt ht (RvSt.wr_field (K := 3336#u64) (v := e) hT ht (by simp) (by simp) (by simp) (by simp))
  have hN2 : ∀ x : S, L.ksb x = L.ksb s → L.cpu x = L.cpu s → NodePlaced st T x (L.cpu x) := fun x k c => by
    rw [c]; exact hN.ksb k
  have fin : ∀ x : S, L.ksb x = L.ksb s → L.cpu x = L.cpu s → Rv0 st T t x →
      sched.schedule_tcb st x t ⦃ s' => Rv0 st T t s' ⦄ := fun x k c hx =>
    WP.spec_mono (sched.schedule_tcb.rvst x t hT (hN2 x k c)) fun _ f => hx.rvSt ht f
  constructor
  · refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (obj.Tcb.set_block_obj.wr _ t e) fun s2 e2 => ?_
    subst e2
    rw [blockA_eq]
    exact fin _ (by simp only [L.ksb_wr]) (by simp only [LawfulStore.cpu_wr]) r2
  · intro r
    refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (obj.Tcb.set_block_obj.wr _ t e) fun s2 e2 => ?_
    subst e2
    refine WP.spec_bind (obj.Tcb.set_reply_obj.wr _ t r) fun s3 e3 => ?_
    subst e3
    rw [blockA_eq, show replyA t = core.num.U64.wrapping_add t 3360#u64 from rfl]
    exact fin _ (by simp only [L.ksb_wr]) (by simp only [LawfulStore.cpu_wr])
      (r2.rvSt ht (RvSt.wr_field (K := 3360#u64) (v := r) hT ht (by simp) (by simp) (by simp) (by simp)))

/-- Appending to an endpoint or notification queue keeps the `STATE` and `RUN_VCPU` words. -/
theorem epFoot.rvst {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {e t : U64} {xs : List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hH : H e = some .ep ∨ H e = some .ntfn)
    (hq : QueueRel (L.mem s) T .Ep (L.epQ s e) xs)
    (ht : t ∈ T) (w : WritesIn st s s' (EpFoot (t :: xs) e)) : RvSt st T s s' := by
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 hH
  obtain ⟨kf, -, -⟩ := epfoot_keep h hEW he (fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht
    · exact hq.mem y hy) w
  exact RvSt.of_fld kf

/-- **`wait_for_sender` keeps `Rv0`** (hook `hWS` of `receive_ipc.invPR`). -/
theorem endpoint.wait_for_sender.rvi (s : S) (t e : U64) (blocking : Bool) (reply : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (hc : blocking = true → CanBlock st T Ac s t)
    (hH : H e = some .ep) (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = t))
    (hs : Rv0 st T t s) :
    endpoint.wait_for_sender st s t e blocking reply ⦃ s' => Rv0 st T t s' ⦄ := by
  refine WP.spec_mono (endpoint.wait_for_sender.invP s t e blocking reply (Rv0 st T t) Q R h hB hX hS hSg ht hc hH hst0 hr hs
    (fun _ => fun _ hq => WP.spec_and hq ((blockHead.rvi s t _ e Q R h ht hs).2 reply))
    (fun s4 h4 _ hm hp4 => hp4.rvSt ht (RvSt.wr_out h4.tcbs (h4.omega _ hm)))
    (fun s5 xs hp5 h5 hE hq hn => fun _ hq' => WP.spec_and hq'
      (WP.spec_mono (endpoint.ep_append.foot s5 e t obj.EP_RECV xs h5.tcbs hE hq ht hn) fun _ w =>
        hp5.rvSt ht (epFoot.rvst h5 (Or.inl hH) hq ht w)))
    (fun _ => hs.rvSt ht (RvSt.wr_field (K := 256#u64) h.tcbs ht (by simp) (by simp) (by simp) (by simp)))) ?_
  exact fun _ hh => hh.2

/-- `unblock_check` keeps `Rv0`. -/
theorem sporadic.unblock_check.rvi {X : Set U64} (s : S) (t i : U64) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (i_post : i = L.mem s (scA t))
    (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) (hs : Rv0 st T t s) :
    sporadic.unblock_check st s i ⦃ s' => Rv0 st T t s' ⦄ :=
  WP.spec_mono (sporadic.unblock_check.all s t i h hB hX hS hSg ht i_post hi0 hiA)
    fun _ ⟨_, _, _, _, _, _, _, _, f, _⟩ => hs.rvSt ht (RvSt.of_fld fun y hy K a b _ _ => f y hy K a b)

/-- **`receive_signal` keeps `Rv0`**, on a notification of `Nt`. -/
theorem notification.receive_signal.rvi {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (blocking : Bool) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hnN : n ∈ Nt) (hn : H n = some .ntfn) (hr : Rv0 st T t s) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => Rv0 st T t s' ⦄ := by
  have ht := hc.mem
  refine WP.spec_mono (notification.receive_signal.P hA s a t n blocking Q R h hB hX hS hSg hc hnN hn hr.2
    (Rv0 st T t) hr (fun _ => fun _ hq => WP.spec_and hq (blockHead.rvi s t _ n Q R h ht hr).1)
    (fun s3 xs hp3 h3' hE hq hn' => fun _ hq' => WP.spec_and hq'
      (WP.spec_mono (notification.ntfn_append.foot s3 n t xs h3'.tcbs hE hq ht hn') fun _ w =>
        hp3.rvSt ht (epFoot.rvst h3' (Or.inr hn) hq ht w)))
    (fun s4 h4 hB4 hX4 hS4 hSg4 hout hid hp4 => fun _ hq => WP.spec_and hq (WP.spec_mono
      (WP.spec_and (notification.maybe_return_sched_context.rvi s4 n t Q R h4 hB4 hX4 hS4 hSg4 ht hout hid hp4.1)
        (notification.maybe_return_sched_context.rv s4 n t Q R h4 hB4 hX4 hS4 hSg4 ht hout hid))
      fun _ x => ⟨x.1, (x.2 t ht).trans hp4.2⟩))
    (fun _ => hr.rvSt ht (RvSt.wr_field (K := 256#u64) h.tcbs ht (by simp) (by simp) (by simp) (by simp)))
    (fun _ _ rs => hr.rvSt ht rs)
    fun s3 i1 _ _ h3 hB3 hX3 hS3 hSg3 e1 e0 eA p3 =>
      sporadic.unblock_check.rvi s3 t i1 h3 hB3 hX3 hS3 hSg3 ht e1 e0 eA p3) fun r x => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at x ⊢
    exact x.2

/-- `take_reply` keeps every `RUN_VCPU` word (`take_reply.rvi`'s walk). -/
theorem endpoint.take_reply.rv {A : Type _} (ar : machine.Arch A) (s : S) (a : A) (t : U64)
    (cap : capability.Cap) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hcap : ∀ p g, cap = .Reply p g → p ∈ Rp) :
    endpoint.take_reply st ar s a t cap ⦃ _ s' _ => ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  unfold endpoint.take_reply
  split
  case h_5 p g =>
    have hp := hcap p g rfl
    step with obj.Reply.tcb.blk as ⟨i, ei⟩
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    split
    · exact (WP.spec_ok _).2 fun _ _ => rfl
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with tcb_ne.blk as ⟨b1, eb1⟩
    split
    · obtain ⟨-, hiT, -, -⟩ := hX.2.1.back p hp (by rw [← ei]; exact hi0)
      rw [← ei] at hiT
      refine WP.spec_bind (ipc.cancel_ipc.all s a i Q R h hiT hB hX hSg.sub) ?_
      rintro ⟨s1, a1⟩ ⟨-, -, -, -, -, -, k1, -⟩
      try simp only [WP.uncurry'_pair]
      exact (WP.spec_ok _).2 fun y hy => k1.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)
        (fun _ => ⟨by simp, by simp⟩)
    · exact (WP.spec_ok _).2 fun _ _ => rfl
  all_goals exact (WP.spec_ok _).2 fun _ _ => rfl

/-- **`receive_ipc` keeps `Rv0`**, given the same of `receive_from_sender` (`hRFS`, a waiting sender). -/
theorem endpoint.receive_ipc.rvi {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A) (t : U64)
    (cap : capability.Cap) (blocking : Bool) (reply_cap : capability.Cap) (e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hptr : capability.Cap.ptr cap = ok e) (hH : H e = some .ep)
    (hcap : ∀ p g, reply_cap = .Reply p g → p ∈ Rp) (hNt : ∀ n ∈ Nt, H n = some .ntfn) (hr : Rv0 st T t s)
    (hRFS : ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s2 → CanBlock st T Ac s2 t →
      (r ≠ 0#u64 → r ∈ Rp ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = t)) → L.ksb s2 = L.ksb s →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a t reply_cap s2 → Rv0 st T t s2 →
      endpoint.receive_from_sender st ar s2 a2 t e r ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ Rv0 st T t s' ⦄) :
    endpoint.receive_ipc st ar s a t cap blocking reply_cap ⦃ s' _ => Rv0 st T t s' ⦄ := by
  refine WP.spec_mono (endpoint.receive_ipc.invPR ar s a t cap blocking reply_cap e (Rv0 st T t)
    (fun s a Q R h hB hX _ hSg _ hcap hP => fun _ hq => WP.spec_and hq (WP.spec_mono
      (WP.spec_and (endpoint.take_reply.rvi ar s a t reply_cap Q R h hB hX hSg hcap hP.1)
        (endpoint.take_reply.rv ar s a t reply_cap Q R h hB hX hSg hcap)) fun r x => by
          obtain ⟨r0, s', a'⟩ := r
          simp only [WP.uncurry'_pair] at x ⊢
          exact ⟨x.1, (x.2 t hc.mem).trans hP.2⟩))
    (fun s n Q R h hB hX hS hSg ht hout hidle hP => fun _ hq => WP.spec_and hq (WP.spec_mono
      (WP.spec_and (notification.maybe_return_sched_context.rvi s n t Q R h hB hX hS hSg ht hout hidle hP.1)
        (notification.maybe_return_sched_context.rv s n t Q R h hB hX hS hSg ht hout hidle))
      fun _ x => ⟨x.1, (x.2 t ht).trans hP.2⟩))
    (fun s reply Q R h hB hX hS hSg ht hc hH hst0 hr hP => fun _ hq =>
      WP.spec_and hq (endpoint.wait_for_sender.rvi s t e blocking reply Q R h hB hX hS hSg ht hc hH hst0 hr hP))
    Q R h hB hX hS hSg hc hptr hH hcap
    (fun s1 a1 n hok hc1 hn hn0 _ _ hs1 => by
      obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := hok
      subst hn
      obtain ⟨hn1, hn2, hn3⟩ := BoundNtfnOK.of_inv hNt hc1.mem hX1 hS1 hSg1 hn0
      refine notification.complete_signal.P hA s1 a1 _ t Q1 R1 h1 hB1 hX1 hS1 hSg1 hc1.mem
        hc1.nq hc1.nr hc1.na hc1.ni hn1 hn2 hn3 (fun _ h0 hS => ?_) hs1.2 (Rv0 st T t) hs1
        (fun _ _ rs => hs1.rvSt hc1.mem rs) fun s3 i1 _ _ h3 hB3 hX3 hS3 hSg3 e1 e0 eA p3 =>
          sporadic.unblock_check.rvi s3 t i1 h3 hB3 hX3 hS3 hSg3 hc1.mem e1 e0 eA p3
      exfalso
      rcases hS with e | e | e | e | ⟨e1, e2⟩ | e
      · exact e hc1.nq
      · exact e hc1.nr
      · exact hc1.na e
      · exact hc1.ni e
      · exact hB1.resume e1 (by rw [e2]; exact h0)
      · rcases e with e | e
        · exact hc1.nb e
        · exact hc1.nrp e)
    (fun s2 a2 r hok hc2 hr2 kb _ h0 h2 hp hP => hRFS s2 a2 r hok hc2 hr2 kb h0 h2 hp hP)
    hr) fun r x => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at x ⊢
      exact x.2

/-- **`handle_recv` keeps `RunVcpuInv`** on the receive arms. -/
theorem syscall.handle_recv.rvi {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A) (blk rep : Bool)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hc : CanBlock st T Ac s (L.curW s))
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)
    (hRV : RunVcpuInv st T s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hArm : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ c, r = .Ok c ∧ RecvArm c ⦄)
    (hRep : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ q g, r = .Ok (.Reply q g) ⦄)
    (hbd : ∀ p, obj.Ntfn.bound_tcb st p s ⦃ bd => bd = 0#u64 ∨ bd = L.curW s ⦄)
    (hIdle : ∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ Rp) → H e = some .ep →
      ∀ s2 : S, RecvPre st ar s a (L.curW s) rc s2 → L.epState s2 e = 0#u64 ∨ L.epState s2 e = 2#u64) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => RunVcpuInv st T s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have r0 : Rv0 st T (L.curW s) s := ⟨hRV, hRV.zero hc.mem hvm⟩
  refine syscall.handle_recv.armP s a blk rep hlk hArm hRep hbd _ (fun _ => True)
    (fun cptr => WP.spec_mono (hlk cptr) fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun c rc e hp hH _ hr => WP.spec_mono (endpoint.receive_ipc.rvi hA s a _ c blk rc e Q R h0 hB hX hS hSg hc hp hH hr
      hNt r0 (fun s2 _ _ _ _ _ _ h0' h2' hp2 _ => absurd (hIdle rc e hr hH s2 hp2) (by
        rintro (e0 | e0)
        · exact h0' e0
        · exact h2' e0))) fun r x => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at x ⊢
        exact x.1)
    (fun n hn hH => WP.spec_mono (notification.receive_signal.rvi hA s a _ n blk Q R h0 hB hX hS hSg hc hn hH
      r0) fun r x => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at x ⊢
        exact x.1)

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- What the entry prefix of a receive leaves at the post-prefix state, `handle_recv`'s two facts included. -/
def RecvQG {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk rep : Bool) (s2 : S) (a2 : A) : Prop :=
  SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
    L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧
    RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
    syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄

set_option maxHeartbeats 16000000 in
/-- **The entry prefix of a receive from the start-state facts**, over any per-run arm `Arm`. -/
theorem syscall.syscall.recv.pre (hA : P0.ArchTotal ar) {s : S} (a : A) {blk rep : Bool}
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s) {Arm : S → A → Prop}
    (harm : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, CD Ub2 s2 → SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot →
      UserOK st H.tcbs Cs H.omega H U s2 → SchedAct st s2 → CanBlock st H.tcbs Ac s2 (L.curW s2) →
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE →
      RunVcpuInv st H.tcbs s2 → L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM → Arm s2 a2 →
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            Arm s2 a2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (RecvQG st ar H Cs OS Ac extra slot blk rep s2 a2 ∧ SchedAct st s2) ⦄ ⦄ ⦄ ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => Arm s2 a2 ∧ RunVcpuInv st H.tcbs s2)
    (fun _ _ _ _ _ rv q => ⟨q, rv⟩) hpre
  exact syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => RecvQG st ar H Cs OS Ac extra slot blk rep s2 a2 ∧ SchedAct st s2)
    (fun s2 a2 d Pz2 hU2 k q => by
      obtain ⟨_, -, D2⟩ := d
      obtain ⟨hArm, hRV2⟩ := q
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      have hc := CanBlock.ofCur D2.ch.sys D2.ch.blk C2 ni2
      have hrun := Runnable.ne_inactive (C2 ni2).2.1
      have hvm := k.nvm nvm
      have hs2 := SchedAct.ofCurKeep hs k
      exact ⟨⟨Pz2, hc, hrun, hRV2, hvm, harm D2 Pz2 hU2 hs2 hc hrun hRV2 hvm hArm⟩, hs2⟩) hR

set_option maxHeartbeats 16000000 in
/-- **The dispatch of a receive at the post-prefix state.** -/
theorem syscall.dispatch_syscall.recv.pre (hA : P0.ArchTotal ar) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    {Ub2 : Set U64} {s2 : S} {a2 : A} (hQ : RecvQG st ar H Cs OS Ac extra slot blk rep s2 a2 ∧ SchedAct st s2)
    (D2 : CD Ub2 s2) :
    syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ∧ SchedAct st s3 ⦄ := by
  obtain ⟨⟨Pz2, hc, hrun, hRV2, hvm, hh⟩, -⟩ := hQ
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  step with obj.Tcb.reg.spec as ⟨reply⟩
  have k2 : syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 a3 => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ∧
      SchedAct st s3 ⦄ :=
    WP.spec_mono (WP.spec_and (syscall.handle_recv.chainDK hA a2 blk rep D2 Pz2 hc hrun hRV2 hvm) hh) fun r h => by
      obtain ⟨s3, a3⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2.2, h.2.1⟩
  rcases hnum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait]
    exact k2

/-- The four receive syscall numbers are in range. -/
theorem syscall.recv_range {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false)) :
    ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
  rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
      fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]

set_option maxHeartbeats 16000000 in
/-- **The receive entry from the start state, over any per-run arm** `Arm`: `harm` says `handle_recv` keeps `SchedAct` and
`RunVcpuInv` at the post-prefix state. -/
theorem syscall.syscall.recv.entPA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s) {Arm : S → A → Prop}
    (harm : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, CD Ub2 s2 → SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot →
      UserOK st H.tcbs Cs H.omega H U s2 → SchedAct st s2 → CanBlock st H.tcbs Ac s2 (L.curW s2) →
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE →
      RunVcpuInv st H.tcbs s2 → L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM → Arm s2 a2 →
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            Arm s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hP := syscall.syscall.recv.pre hA a D Pz hU hC ni nvm hRV harm hpre
  have hN := syscall.syscall.recv.entN hA a hnum D Pz
    (WP.spec_mono hP fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨b0, ⟨-, b2, b3, b5, b6, b7⟩, -⟩ := hr
        exact ⟨b0, b2, b3, b5, b6, WP.spec_mono b7 fun r h => by
          obtain ⟨s3, a3⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact h.2⟩⟩) hU
  have hmm := syscall.recv_range hnum
  refine WP.spec_mono (WP.spec_and (WP.spec_and hN
    (syscall.syscall.gen.schedAct hA a hmm D Pz hP
      (fun hQ hsa D2 => WP.spec_mono (syscall.dispatch_syscall.recv.pre hA hnum ⟨hQ, hsa⟩ D2) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3)))
    (syscall.syscall.gen.rv hA a hmm D Pz hP (fun hQ D2 => WP.spec_mono (syscall.dispatch_syscall.recv.pre hA hnum hQ D2) fun r h => by
      obtain ⟨s3, a3⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2.1⟩))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- `recv.entPA` for a `harm` that also takes the notification states (kept: the fact travels inside `Arm`). -/
theorem syscall.syscall.recv.entP (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s) {Arm : S → A → Prop}
    (harm : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, CD Ub2 s2 → SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot →
      UserOK st H.tcbs Cs H.omega H U s2 → SchedAct st s2 → CanBlock st H.tcbs Ac s2 (L.curW s2) →
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE → (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) →
      RunVcpuInv st H.tcbs s2 → L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM → Arm s2 a2 →
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ Arm s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.recv.entPA hA a hnum D Pz hU hC ni nvm hRV
    (Arm := fun s2 a2 => (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧ Arm s2 a2)
    (fun D2 Pz2 hU2 hs2 hc hrun hRV2 hvm h => harm D2 Pz2 hU2 hs2 hc hrun h.1 hRV2 hvm h.2) hpre

set_option maxHeartbeats 16000000 in
/-- **On the receive arms `RecvN`, `handle_recv` keeps `SchedAct` and [J] `RunVcpuInv`** (`recv.entP`'s `harm` hook). -/
theorem RecvN.harm (hA : P0.ArchTotal ar) {blk rep : Bool} {Ub2 : Set U64} {s2 : S} {a2 : A} (D2 : CD Ub2 s2)
    (Pz2 : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot) (hs2 : SchedAct st s2)
    (hc : CanBlock st H.tcbs Ac s2 (L.curW s2))
    (hRV2 : RunVcpuInv st H.tcbs s2) (hvm : L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM) (hRS : RecvN st H ar s2 a2) :
    syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  have hcO : L.curW s2 ∈ OS := by
    have := D2.I.ts _ hc.mem 0#u64 (by simp)
    rwa [slotIdx0] at this
  have hlk : ∀ cptr, cspace.lookup_cap st s2 (L.curW s2) cptr ⦃ r => ∀ c, r = .Ok c →
      CapTyped H H.replies H.ntfns c ⦄ :=
    fun cptr => WP.spec_mono (cspace.lookup_cap.os (s := s2) Pz2.ty hcO cptr) fun r hr c e => by
      obtain ⟨x, -, -, ht⟩ := hr c e
      exact ht
  exact WP.spec_mono (WP.spec_and
    (syscall.handle_recv.schedActN hA (fun n hn => hn) s2 a2 blk rep D2.ch.blk hs2 hc hlk hRV2 hvm
      hRS.1 hRS.2.1 hRS.2.2.1 hRS.2.2.2)
    (syscall.handle_recv.rvi hA (fun n hn => hn) s2 a2 blk rep D2.ch.blk hc hlk hRV2 hvm
      hRS.1 hRS.2.1 hRS.2.2.1 hRS.2.2.2)) fun r h => by
    obtain ⟨s3, a3⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h

/-- **The arm-restricted `Recv` / `NBRecv` / `Wait` / `NBWait` entry from the start state** (module docstring). -/
theorem syscall.syscall.recv.entCN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RecvN st H ar s2 a2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  exact syscall.syscall.recv.entPA hA a hnum D Pz hU hC ni nvm hRV (Arm := fun s2 a2 => RecvN st H ar s2 a2)
    (fun D2 Pz2 _ hs2 hc _ hRV2 hvm hRS => RecvN.harm hA D2 Pz2 hs2 hc hRV2 hvm hRS) hpre

end Fl4ProofsA64.P1.W7.R.ST
