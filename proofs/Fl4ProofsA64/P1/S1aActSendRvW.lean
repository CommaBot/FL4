import Fl4ProofsA64.P1.S1aActSendERv
import Fl4ProofsA64.P1.S1aActIpcS

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **[J] `RunVcpuInv` through the whole of `endpoint.send_ipc`**, without `XferOKA`.

* **`endpoint.send_ipc.blockArm.rvi`**: the blocking arm (the invariant steps are those of `blockArm.schedAct'`).
* **`endpoint.send_ipc.rvC`**: every arm; the receiving arm by `rcvAPC` with `P := RVK`, the transfer premise `hXfer` speaking only of this
  call (`do_ipc_transfer.xferCall`'s conclusion).

No `[S]`; [J] `RunVcpuInv` at the start, the sender not in `TS_RUNNING_VM`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **The blocking arm of `send_ipc` keeps [J] `RunVcpuInv`** when the sender runs no VCPU. -/
theorem endpoint.send_ipc.blockArm.rvi {A : Type _} (s : S) (a : A) (t e badge f : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hc : CanBlock st T Ac s t) (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hz : L.mem s (runVcpuA t) = 0#u64) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => RunVcpuInv st T s' ⦄ := by
  have ht := hc.mem
  have hT := h.tcbs
  have hta := hT t ht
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
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have bst : ∀ (x : S) (K v : U64), SchedBut st t s x → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3592 →
      SchedBut st t s (L.wr x (core.num.U64.wrapping_add t K) v) := fun x K v b hK hK8 h2 =>
    b.trans (SchedBut.wr hT (by rw [b.2.1]; exact hcT) ht
      (by rw [b.2.2.2.2.2.2]; exact hN.ksb b.2.2.2.2.2.1) hK hK8 h2)
  have b0 : SchedBut st t s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  rw [stA_eq] at e1
  have b4 : SchedBut st t s s4 := by
    have b1 : SchedBut st t s s1 := e1 ▸ bst s _ _ b0 (by simp) (by simp) (by simp)
    have b2 : SchedBut st t s s2 := e2 ▸ bst s1 _ _ b1 (by simp [blockA]) (by simp [blockA]) (by simp [blockA])
    have b3 : SchedBut st t s s3 := e3 ▸ bst s2 _ _ b2 (by simp) (by simp) (by simp)
    exact e4 ▸ bst s3 _ _ b3 (by simp) (by simp) (by simp)
  have w4 : WritesIn st s s4 (BlkFoot st s t 0#u64) := by
    rw [e4, e3, e2, e1]
    exact blk_wr_field hta (blk_wr_field hta (blk_wr_field hta (blk_wr_field (K := 3328#u64) hta
      (WritesIn.refl _ _) (by simp)) (by simp)) (by simp)) (by simp)
  have v4 : L.mem s4 (stA t) = sched.TS_BLOCKED_ON_SEND := by
    rw [e4, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e3, fld_wr_ne' hta rfl (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp),
      e2, fld_wr_ne' hta (blockA_eq t) (stA_eq t) (by simp) (by simp) (by simp) (by simp) (by simp), e1, stA_eq]
    exact L.mem_wr_same (field_aligned hta (by simp) (by simp))
  refine WP.spec_bind (sched.schedule_tcb.blk s4 t h4 (by rw [v4]; exact blocked_not_runnable (Or.inl rfl))) ?_
  rintro s5 ⟨h5, e5, -⟩
  -- every `RUN_VCPU` word and the other threads' `STATE` are kept up to `s5`
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have w45 := (blk_sched h4 ht w4 b4.1 e5).1
  obtain ⟨w5, -, -, ke⟩ := blkfoot_keep h hEW ht (fun h0 => absurd rfl h0) w45
  have rv5 : ∀ y ∈ T, L.mem s5 (runVcpuA y) = L.mem s (runVcpuA y) :=
    fun y hy => w5 y hy 3672#u64 (by simp) (by simp) (fun _ => by simp)
  have hRV5 : RunVcpuInv st T s5 := fun y hy h0 => by
    by_cases ey : y = t
    · exact absurd ((rv5 y hy).trans (ey ▸ hz)) h0
    · rw [stA_eq, w5 y hy _ (by simp) (by simp) (fun e' => absurd e' ey), ← stA_eq]
      exact hRV y hy (by rw [← rv5 y hy]; exact h0)
  -- the append writes queue links only
  have heE : e ∈ E := (hEW.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 e heE
  have hn : t ∉ EQ e := fun hm => hc.nb (hEW.2.2.2.1 e heE t hm).2.2
  have kq : ∀ y ∈ EQ e, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s5 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
    fun y hy K hK hK8 => w5 y (hq.mem y hy) K hK hK8 (fun e' => absurd (e' ▸ hy) hn)
  have hqe : L.epQ s5 e = L.epQ s e := by simp only [LawfulStore.epQ, (ke e heE).1, (ke e heE).2]
  have hq5 : QueueRel (L.mem s5) T .Ep (L.epQ s5 e) (EQ e) :=
    { nodup := hq.nodup, mem := hq.mem, head := by rw [hqe]; exact hq.head, last := by rw [hqe]; exact hq.last
      seg := hq.seg.congr fun y hy =>
        ⟨kq y hy (prevOff .Ep) (by simp [prevOff]) (by simp [prevOff]),
         kq y hy (nextOff .Ep) (by simp [nextOff]) (by simp [nextOff])⟩ }
  refine WP.spec_bind (endpoint.ep_append.foot s5 e t obj.EP_SEND (EQ e) h5.tcbs hE hq5 ht hn) fun s6 w6 => ?_
  obtain ⟨E5, EQ5, hEW5⟩ := h5.eps
  obtain ⟨kf, -, -⟩ := epfoot_keep h5 hEW5 ((hEW5.2.2.2.2.2.2.2.1 e).2 (Or.inl hH)) (fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ht
    · exact hq.mem y hy) w6
  refine (WP.spec_ok _).2 (hRV5.keep (fun y hy => ?_) (fun y hy => ?_))
  · rw [stA_eq]; exact kf y hy _ (by simp) (by simp) (by simp) (by simp)
  · exact kf y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)

/-- **`send_ipc` keeps [J] `RunVcpuInv`** (module docstring). `hvm`: the sender is not in `TS_RUNNING_VM`. -/
theorem endpoint.send_ipc.rvC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (s : S) (a : A) (blocking do_call : Bool)
    (badge : U64) (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hXfer : L.epState s e = 2#u64 → ∀ (X : Set U64) (s1 : S),
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → SchedQueuesInvX st T Cs Ω H X s1 Q R →
      BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 →
      UserOK st T Cs Ω H U s1 →
      ipc.do_ipc_transfer st ar s1 a t e badge can_grant (L.epQ s e).head
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ⦄)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64)
    (hH : H e = some .ep) (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => RunVcpuInv st T s' ⦄ := by
  have ht := hc.mem
  have hz : L.mem s (runVcpuA t) = 0#u64 := hRV.zero ht hvm
  rcases ep_state3 h hH with e0 | e0 | e0
  rotate_right
  · obtain ⟨hdT, -, -, hds⟩ := ep_head h hH (Or.inr rfl) e0
    have hds := hds rfl
    have hdt : (L.epQ s e).head ≠ t := fun e' => hc.nb (by rw [← e', hds]; exact Or.inr (Or.inl rfl))
    refine WP.spec_mono (endpoint.send_ipc.rcvAPC hA s a blocking do_call badge can_grant can_grant_reply can_donate t e Q R
      h hB hX hS hSg hU hc hdon hH hRV e0 (RVK st T s) (RVK.refl s hRV) ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ hh => hh.2.1
    · -- `ep_dequeue`
      intro s1 he hdT' hbe' hds' hp
      have he' : endpoint.ep_dequeue st s (L.mem s (blockA (L.epQ s e).head)) (L.epQ s e).head = ok s1 := by rw [hbe']; exact he
      obtain ⟨-, f, -⟩ := spec_of_eq (endpoint.ep_dequeue.inv s (L.epQ s e).head Q R h hdT' (by simp)
        (Or.inr (Or.inl hds'))) he'
      exact hp.rvSt fun y hy => ⟨by rw [stA_eq]; exact f y hy _ (by simp) (by simp) (by simp) (by simp),
        f y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)⟩
    · -- the transfer
      intro X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1 hp
      refine WP.spec_mono (hXfer e0 X s1 eq1 h1 hB1 hX1 hS1 hSg1 hU1) fun s2 x => ⟨x, ?_⟩
      obtain ⟨-, -, -, -, -, -, -, -, f, -⟩ := x
      exact hp.rvSt fun y hy => ⟨by rw [stA_eq]; exact f y hy _ (by simp) (by simp) (by simp) (by simp),
        f y hy 3672#u64 (by simp) (by simp) (by simp) (by simp)⟩
    · -- `reply_unlink`
      intro X i s2 s3 h2 hO hsub hi hit hnrun hx hid2 hdT' he hp
      obtain ⟨-, e3, k, -⟩ := spec_of_eq (ipc.reply_unlink.inv s2 i (L.epQ s e).head Q R h2 hdT' hO hsub hi hit hnrun hx) he
      have z : L.mem s2 (runVcpuA (L.epQ s e).head) = 0#u64 :=
        hp.1.zero hdT' fun ev => hnrun (by rw [ev]; exact Or.inr (Or.inr rfl))
      refine hp.step (hp.1.keepT k (Or.inr z)) fun y hy => ?_
      exact k.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)
    · -- `reply_push`
      intro s3 cd i r hP3 hi hdT' hdt' hdi he hp
      obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
      obtain ⟨hdX, hiR, hiz⟩ := hpu3 hi
      have hi0 : i ≠ 0#u64 := by simpa using hi
      have hnb3 : ¬ Blocked (L.mem s3 (stA t)) := by rw [st3]; exact hc.nb
      have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
      have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
      have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
      have hnrp3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [st3]; exact hc.nrp
      have hcold3 : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_RECV :=
        ⟨hnrp3, fun e' => hnb3 (Or.inr (Or.inl e'))⟩
      obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT' hnr3
      have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
        rw [sc3] at h0 ⊢; exact hc.ac h0
      have z3 : L.mem s3 (runVcpuA t) = 0#u64 := hp.1.zero ht (by rw [st3]; exact hvm)
      have key := spec_of_eq (ipc.reply_push.rvi hA s3 a t (L.epQ s e).head i cd Q R h3
        (fun y hy => absurd (hXc3 y hy ▸ hy) hdX) (Or.inr hnb3) hB3 hX3 hS3 hSg3 ht htq3 htr3 na3 hidle3 hcold3 hiR hi0 hiz
        hdT' hdt' dq dr da (by rw [ei3]; exact hdi) htA3 rv3 z3 hp.1) he
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at key ⊢
      exact hp.step key.1 key.2
    · -- the `INACTIVE` write
      intro s3 i r hP3 _ _ _ he hp
      obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, -⟩ := hP3
      have z3 : L.mem s3 (runVcpuA t) = 0#u64 := hp.1.zero ht (by rw [st3]; exact hvm)
      have key : (do let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
                     ok (s5, a) : Result (S × A)) ⦃ r => RVK st T s r.1 ⦄ := by
        refine WP.spec_bind (sched.set_thread_state.state s3 t sched.TS_INACTIVE Q R h3 ht hX3.1 hSg3.sub) fun s4 ⟨_, k⟩ => ?_
        exact (WP.spec_ok _).2 (hp.step (hp.1.keepT k (Or.inr z3)) fun y hy =>
          k.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩))
      exact spec_of_eq (r := r) key he
    · -- the direct donation
      intro hcd s3 i r hP3 hdT' hdt' hdi he hp
      obtain ⟨X3, h3, hB3, hX3, hS3, hSg3, hXc3, hx3, hnr3, hz3, hin3, hpu3, st3, iq3, sc3, na3, ei3, shd3, rv3⟩ := hP3
      have htq3 : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by rw [iq3]; exact hc.nq
      have htr3 : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by rw [iq3]; exact hc.nr
      have hidle3 : L.idleW s3 ≠ t := by rw [ei3]; exact hc.ni
      have htA3 : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac := fun h0 => by
        rw [sc3] at h0 ⊢; exact hc.ac h0
      obtain ⟨dq, dr, da⟩ := blocked_out h3 hdT' hnr3
      have key : (do let i2 ← obj.Tcb.sc st (L.epQ s e).head s3
                     if i2 = 0#u64 then do
                         let i3 ← obj.Tcb.sc st t s3
                         schedcontext.donate st ar s3 a i3 (L.epQ s e).head
                       else ok (s3, a) : Result (S × A)) ⦃ r => RVK st T s r.1 ⦄ := by
        step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
        split
        · rename_i hi2
          step with obj.Tcb.sc.spec as ⟨i3, ei3'⟩
          refine WP.spec_mono (schedcontext.donate.rvi hA s3 a i3 (L.epQ s e).head t Q R h3 hB3 hX3 hS3 hSg3 ht ei3'.symm
            (by rw [ei3', sc3]; exact hdon hcd) ⟨htq3, htr3, na3⟩ hidle3 hdT' (by rw [← ei2, hi2]) dq dr da hdt'
            (by rw [ei3']; exact htA3 (by rw [sc3]; exact hdon hcd)) (by rw [ei3]; exact hdi) rv3 hp.1) fun r hh => ?_
          obtain ⟨s', a'⟩ := r
          simp only [WP.uncurry'_pair] at hh ⊢
          exact hp.step hh.1 hh.2
        · exact (WP.spec_ok _).2 hp
      exact spec_of_eq (r := r) key he
    · -- the receiver wakes
      intro s4 a1 r hdT' _ _ hP4 he hp
      obtain ⟨X4, ⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4, hXc4, hx4, hnr4, hdA4⟩ := id hP4
      have z : L.mem s4 (runVcpuA (L.epQ s e).head) = 0#u64 :=
        (hp.2 _ hdT').trans (hRV.blocked hdT' (by rw [hds]; exact Or.inr (Or.inl rfl)))
      have key : (do let s5 ← sched.set_thread_state st s4 (L.epQ s e).head sched.TS_RUNNING
                     let s6 ← endpoint.unblock_sporadic st s5 (L.epQ s e).head
                     let s7 ← sched.possible_switch_to st s6 (L.epQ s e).head
                     ok (s7, a1) : Result (S × A)) ⦃ r => RVK st T s r.1 ⦄ := by
        refine WP.spec_bind (sts_all s4 (L.epQ s e).head _ Q4 R4 h4 hB4 hX4 hS4 hSg4 hdT' not_blocked_running running_ne hx4
          hnr4 ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩) fun s5 hh => ?_
        obtain ⟨h5, hB5, hX5, hS5, hSg5, -, k5⟩ := hh
        have P5 : RVK st T s s5 := hp.step (hp.1.keepT k5 (Or.inr z)) fun y hy =>
          k5.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)
        have h5' := h5.congrX (excT_congr hXc4)
        refine WP.spec_bind (endpoint.unblock_sporadic.all s5 (L.epQ s e).head h5' hB5 hX5 hS5 hSg5 hdT') fun s6 hh => ?_
        obtain ⟨h6, hB6, -, -, hSg6, -, -, -, f6, -⟩ := hh
        have P6 : RVK st T s s6 := P5.rvSt fun y hy =>
          ⟨by rw [stA_eq]; exact f6 y hy _ (by simp) (by simp), f6 y hy 3672#u64 (by simp) (by simp)⟩
        refine WP.spec_bind (WP.spec_and
          (sched.possible_switch_to.fld (K := 3328#u64) s6 (L.epQ s e).head h6 hB6 hSg6 hdT' (by simp) (by simp) (by simp)
            (by simp))
          (sched.possible_switch_to.fld (K := 3672#u64) s6 (L.epQ s e).head h6 hB6 hSg6 hdT' (by simp) (by simp) (by simp)
            (by simp))) fun s7 hh => ?_
        exact (WP.spec_ok _).2 (P6.rvSt fun y hy => ⟨by rw [stA_eq]; exact hh.1 y hy, hh.2 y hy⟩)
      exact spec_of_eq (r := r) key he
  all_goals
    unfold endpoint.send_ipc
    step with obj.Ep.state.spec as ⟨v, hv⟩
    split
    · split
      · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
          exact endpoint.send_ipc.blockArm.rvi s a t e badge _ Q R h hc hH hRV hz
      · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hRV
    · split
      · split
        · cases can_grant <;> cases can_grant_reply <;> cases do_call <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, lift] <;>
            exact endpoint.send_ipc.blockArm.rvi s a t e badge _ Q R h hc hH hRV hz
        · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hRV
      · exfalso
        rename_i h1 h2
        rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
        rw [← hv] at e0
        first | exact h1 e0 | exact h2 e0

end

end Fl4ProofsA64.P1
