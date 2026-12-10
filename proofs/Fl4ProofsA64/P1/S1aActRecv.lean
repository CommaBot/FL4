import Fl4ProofsA64.P1.S1aActIpcR2
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.QueueXferA

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4): **`SchedAct` through the receive entry**, instantiating the predicate-parameterised walks
`endpoint.wait_for_sender.invP`, `endpoint.receive_ipc.invP` and `notification.receive_signal.blockP` (QueueBlock, Rule R, W28).
* **`endpoint.wait_for_sender.schedAct`**: `P := SchedAct`; the hooks are the leaves `recv_block.schedAct` (the blocking head,
  `wfsHead`), `SchedAct.wrΩ` (the reply object's TCB word), `endpoint.ep_append.schedAct` and `SchedAct.wrTcb` (the polling
  `set_reg`). No premise.
* **`notification.maybe_donate_sched_context.schedAct'`**: `schedAct` without the `hne` premise (`BoundInv.resume` gives it).
* **`ntfn_take.schedAct`** (badge write, notification idle, SC donation, with a continuation) and **`notification.complete_signal.schedAct`**:
  the walk of `complete_signal.ipc` carrying `SchedAct`. No `[S]`. (About 45 lines of `.ipc`'s frame facts are re-derived here.)
* **`ntfnHead.schedAct`**, **`notification.ntfn_append.schedAct`**, **`notification.receive_signal.schedAct`**: the blocking and polling arms through
  `receive_signal.blockP`, the active arm through `ntfn_take.schedAct` and `unblock_check.schedAct`. Premises as `receive_signal.ipc`. No `[S]`.
* **`endpoint.receive_ipc.schedAct`**: `P := SchedAct`; `take_reply.schedAct`, `maybe_return_sched_context.schedAct`,
  `wait_for_sender.schedAct` for the hooks, `complete_signal.schedAct` for the notification end. Premises of `receive_ipc.ipc` ([J] `hRV`,
  [J] `hvm`, `hNt`) and **[S] `hRFS`**: `receive_from_sender` keeps `SchedAct` and the `BlkOK` invariants (Slot 3's
  `receive_from_sender.schedAct'` of `S1aActIpcR3`, with no `[S]`, instantiates it).
* **`syscall.handle_recv.schedAct`**: `handle_recv.bxiA`'s dispatch walk (cap lookups, then `receive_ipc` / `receive_signal` / a cap fault) with
  the exits' `SchedAct` leaves. Two named premises: **[S] `hCF`** (`cap_fault_recv` keeps `SchedAct`; `handle_fault.schedAct` is not delivered)
  and **[S] `hRFS`** (as above, over the reply cap and endpoint the dispatch names). [J] `hRV`, `hvm`, and the notification states as `bxiA`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`wait_for_sender` keeps `SchedAct`** (hook `hWS` of `receive_ipc.invP`). -/
theorem endpoint.wait_for_sender.schedAct (s : S) (t e : U64) (blocking : Bool) (reply : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (hc : blocking = true → CanBlock st T Ac s t)
    (hH : H e = some .ep) (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = t))
    (hs : SchedAct st s) :
    endpoint.wait_for_sender st s t e blocking reply ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (endpoint.wait_for_sender.invP s t e blocking reply (SchedAct st) Q R h hB hX hS hSg ht hc hH hst0 hr hs
    (fun _ => fun Qp hq => WP.spec_and hq (recv_block.schedAct s t e reply Q R h ht hs))
    (fun s4 h4 _ hm hp4 => SchedAct.wrΩ h4 hm hp4)
    (fun s5 xs hp5 h5 hE hq hn => fun Qp hq' => WP.spec_and hq' (endpoint.ep_append.schedAct s5 e t obj.EP_RECV xs h5 hH hE hq ht hn hp5))
    (fun _ => hs.wrTcb h.tcbs h.curT ht (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp))) ?_
  exact fun _ hh => hh.2

/-- `maybe_donate_sched_context` keeps `SchedAct`, with no premise on the receiver being off the current thread: the resume
action's current thread has an SC (`BoundInv.resume`), so it is not donated to (`maybe_donate_sched_context.schedAct`
needs it when `scA t = 0`). -/
theorem notification.maybe_donate_sched_context.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scTcbA (L.mem s (ntfnScA n))) = 0#u64 →
      L.mem s (scA t) = 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧ L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs ∧
        (Sch st s t → L.mem s (ntfnScA n) ∈ Ac))
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ s' _ => SchedAct st s' ⦄ := by
  by_cases h0 : L.mem s (scA t) = 0#u64
  · exact notification.maybe_donate_sched_context.schedAct hA s a t n Q R h hB hX hS hSg ht htq htr hta' hti hns hrv hs
      (fun ha e => hB.resume ha (by rw [e]; exact h0))
  · unfold notification.maybe_donate_sched_context
    step with obj.Tcb.sc.spec as ⟨i, ei⟩
    split
    · rename_i hi; exact absurd (by rw [← ei, hi]) h0
    · exact (WP.spec_ok _).2 hs

/-- The common head of `complete_signal` and `receive_signal`'s active branch: the notification's badge goes to the thread's
badge register, the notification becomes idle, and its SC is donated (`maybe_donate_sched_context`). The continuation `k`
sees `BlkOK` and `SchedAct`. -/
theorem ntfn_take.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n t : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t) (hn : H n = some .ntfn) (hnΩ : ntfnScA n ∈ Ω)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧
      L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs)
    (hdA : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scA t) = 0#u64 → Sch st s t → L.mem s (ntfnScA n) ∈ Ac)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s)
    (hact : L.epState s n = 2#u64) (k : S × A → Result (S × A))
    (hk : ∀ (s3 : S) (a1 : A), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 → SchedAct st s3 →
      k (s3, a1) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄) :
    (do
      let b1 ← obj.Ntfn.badge st n s
      let s1 ← obj.Tcb.set_reg st t s layout.reg.BADGE b1
      let s2 ← obj.Ntfn.set_state st n s1 obj.NTFN_IDLE
      notification.maybe_donate_sched_context st ar s2 a t n >>= k) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
        SchedAct st s' ⦄ := by
  have hT := h.tcbs
  have hta := hT t ht
  have hN := h.nodes _ h.cur
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hn)
  obtain ⟨hE, -, -⟩ := hEW.1 n he
  step with obj.Ntfn.badge.any as ⟨b1, _⟩
  refine WP.spec_bind (obj.Tcb.set_reg.badge s t b1 hta) fun s1 e1 => ?_
  subst e1
  obtain ⟨h1, hB1, hX1, hS1, hSg1⟩ := badge_all (v := b1) h hB hX hS hSg ht
  have hs1 : SchedAct st (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) :=
    hs.wrTcb h.tcbs h.curT ht hN (by simp) (by simp) (by simp) (by simp)
  have ha1 : Aligned (core.num.U64.wrapping_add t 256#u64) := field_aligned hta (by simp) (by simp)
  have f1 : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 256) →
      L.mem (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) (core.num.U64.wrapping_add y K) =
        L.mem s (core.num.U64.wrapping_add y K) := fun y hy K hK hK8 hne =>
    L.mem_wr_ne ha1 (field_aligned (hT y hy) hK hK8)
      (fun e => field_ne hta (hT y hy) (by simp) hK (fun e' => by subst e'; exact fun h' => hne rfl h'.symm)
        (UScalar.eq_of_val_eq e))
  have o1 : ∀ x ∈ Ω, L.mem (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) x = L.mem s x := fun x hx =>
    L.mem_wr_ne ha1 (h.omega x hx).1 (fun e => out_ne_field (h.omega x hx) ht hta (by simp) e)
  have ts1 : L.mem (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) (epTSA n) = L.mem s (epTSA n) :=
    L.mem_wr_ne ha1 (ep_aligned hE).2 (by
      rw [field_val hta (by simp), epTSA_val hE]; have := hE.disj t ht; simp; omega)
  have hact1 : L.epState (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) n = 2#u64 := by
    simp only [LawfulStore.epState]; rw [ts1]; exact hact
  have ei1 : L.idleW (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) = L.idleW s := by
    unfold LawfulStore.idleW; rw [LawfulStore.cpu_wr, nodeAt_wr]
    exact L.mem_wr_ne ha1 (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
      (fun e => node_ne_field (K := 256#u64) hN (by rw [idle8]; omega) ht hta (by simp) (UScalar.eq_of_val_eq e).symm)
  set s1 := L.wr s (core.num.U64.wrapping_add t 256#u64) b1 with hs1def
  refine WP.spec_bind (obj.Ntfn.set_state.val s1 n _) fun s2 e2 => ?_
  subst e2
  obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, o2, ea2, ei2, ec2⟩ := ntfn_idle_all h1 hB1 hX1 hS1 hSg1 hn hact1
  set s2 := L.wr s1 (epTSA n) ((L.mem s1 (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) with hs2def
  have hs2 : SchedAct st s2 := hs1.keep' (Or.inl ea2) ec2 ei2
    (by rw [stA_eq]; exact f2 _ h1.curT _ (by simp) (by simp) (by simp) (by simp))
    (by rw [inqA_eq]; exact f2 _ h1.curT _ (by simp) (by simp) (by simp) (by simp))
  have F : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 → (y = t → K.val ≠ 256) →
      L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) :=
    fun y hy K hK hK8 h1' h2' h3' => (f2 y hy K hK hK8 h1' h2').trans (f1 y hy K hK hK8 h3')
  have O : ∀ x ∈ Ω, L.mem s2 x = L.mem s x := fun x hx => (o2 x hx).trans (o1 x hx)
  have iq2 : L.mem s2 (inqA t) = L.mem s (inqA t) := by
    rw [inqA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have sc2 : L.mem s2 (scA t) = L.mem s (scA t) := by
    rw [scA_eq]; exact F t ht _ (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)
  have ea2' : L.actionW s2 = L.actionW s := by
    rw [ea2, hs1def, act_wr_field hN ht hta rfl (by simp) (by simp)]
  have hc2 : L.mem s2 (ntfnScA n) = L.mem s (ntfnScA n) := O _ hnΩ
  have rv2 : L.mem s2 (runVcpuA t) = 0#u64 :=
    (F t ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => by simp)).trans hrv
  have hnsD : L.mem s2 (ntfnScA n) ≠ 0#u64 → L.mem s2 (scTcbA (L.mem s2 (ntfnScA n))) = 0#u64 →
      L.mem s2 (scA t) = 0#u64 → L.mem s2 (ntfnScA n) ∈ Scs ∧ L.mem s2 (scCoreA (L.mem s2 (ntfnScA n))) ∈ Cs ∧
        (Sch st s2 t → L.mem s2 (ntfnScA n) ∈ Ac) := fun h0 _ _ => by
    rw [hc2] at h0 ⊢
    obtain ⟨c1, c3⟩ := hns h0
    obtain ⟨-, hcΩ⟩ := objs_omega hX.1 hSg.sub
    refine ⟨c1, by rw [O _ (hcΩ _ c1).2.1]; exact c3, fun hS2t => hdA h0 (by rw [← sc2]; assumption) ?_⟩
    have f21 : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s2 (core.num.U64.wrapping_add t K) = L.mem s1 (core.num.U64.wrapping_add t K) :=
      fun K a1 a2 a3 a4 => f2 t ht K a1 a2 a3 a4
    have hS1t : Sch st s1 t := Sch.of_eq
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      (fun hf => by rwa [inqA_eq, f21 _ (by simp) (by simp) (by simp) (by simp)] at hf)
      ea2 ei2 ec2 (by rw [stA_eq]; exact f21 _ (by simp) (by simp) (by simp) (by simp)) hS2t
    exact Sch.wr_field h ht (by simp) (by simp) (by simp) ht hS1t
  have hti2 : L.idleW s2 ≠ t := by rw [ei2, ei1]; exact hti
  have hta2 : L.actionW s2 ≠ t := by rw [ea2']; exact hta'
  refine WP.spec_bind (WP.spec_and (notification.maybe_donate_sched_context.ipc hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
    (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2)
    (notification.maybe_donate_sched_context.schedAct' hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
    (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2 hs2)) ?_
  rintro ⟨s3, a1⟩ ⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, hs3⟩
  exact hk s3 a1 ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ hs3

/-- **`complete_signal` keeps `SchedAct`** (with the `BlkOK` invariants): `complete_signal.ipc`'s walk with the `SchedAct`
frames of its two writes (`set_reg BADGE`, `Ntfn.set_state IDLE`), `maybe_donate_sched_context.schedAct'` and
`sporadic.unblock_check.schedAct`. -/
theorem notification.complete_signal.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n t : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t) (hn : H n = some .ntfn) (hnΩ : ntfnScA n ∈ Ω)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧
      L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs)
    (hdA : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scA t) = 0#u64 → Sch st s t → L.mem s (ntfnScA n) ∈ Ac)
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    notification.complete_signal st ar s a n t ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := by
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q, R, h⟩, hB, hX, hS, hSg⟩, hs⟩
  unfold notification.complete_signal
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · exact ok0
  step with obj.Ntfn.state.spec as ⟨i, ei⟩
  split
  · exact ok0
  rename_i hia
  have hact : L.epState s n = 2#u64 := by rw [← ei]; exact ntfn_active_ne hia
  refine ntfn_take.schedAct hA s a n t Q R h hB hX hS hSg ht htq htr hta' hti hn hnΩ hns hdA (hRV.zero ht hvm) hs hact _ ?_
  intro s3 a1 hok3 hs3
  obtain ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ := hok3
  try dsimp only
  try simp only [WP.uncurry'_pair]
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, hs3⟩
  step with obj.Tcb.sc.spec as ⟨i1, ei1'⟩
  step with sporadic.sc_sporadic.spec as ⟨b2, eb2⟩
  split
  · rename_i hb2
    step with obj.Ntfn.sc.val as ⟨i2, _⟩
    split
    · step with sched.cur_sc.spec as ⟨c4, _⟩
      step with sc_ne.spec as ⟨b3⟩
      split
      · have hi1S : i1 ∈ Scs := (hX3.2.2.bound t ht (by rw [← ei1']; exact (eb2 hb2).1)).1 |> fun h => by
          rw [← ei1'] at h; exact h
        have hiA := hS3.spor i1 hi1S (eb2 hb2).2
        refine WP.spec_bind (WP.spec_and (sporadic.unblock_check.all s3 t i1 h3 hB3 hX3 hS3 hSg3 ht ei1' (eb2 hb2).1 hiA)
          (sporadic.unblock_check.schedAct s3 t i1 h3 hB3 hX3 hS3 hSg3 ht ei1' (eb2 hb2).1 hiA hs3)) fun s5 hh => ?_
        obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, hs5⟩ := hh
        exact (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩, hs5⟩
      · exact ok3
    · exact ok3
  · exact ok3

/-- The head of `receive_signal`'s blocking branch keeps `SchedAct` (the thread is blocked and descheduled). -/
theorem ntfnHead.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t n : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    ntfnHead st s t n ⦃ s' => SchedAct st s' ⦄ := by
  have hT := h.tcbs
  have hcT : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have step : ∀ (x : S) (K v : U64), SchedBut st t s x → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3592 →
      SchedBut st t s (L.wr x (core.num.U64.wrapping_add t K) v) := fun x K v b hK hK8 h2 =>
    b.trans (SchedBut.wr hT (by rw [b.2.1]; exact hcT) ht
      (by rw [b.2.2.2.2.2.2]; exact hN.ksb b.2.2.2.2.2.1) hK hK8 h2)
  have b0 : SchedBut st t s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  unfold ntfnHead
  refine WP.spec_bind (obj.Tcb.set_state.spec s t _) fun s1 e1 => ?_
  rw [stA_eq] at e1
  have b1 : SchedBut st t s s1 := e1 ▸ step s _ _ b0 (by simp) (by simp) (by simp)
  refine WP.spec_bind (obj.Tcb.set_block_obj.wr s1 t n) fun s2 e2 => ?_
  have b2 : SchedBut st t s s2 := e2 ▸ step s1 _ _ b1 (by simp [blockA]) (by simp [blockA]) (by simp [blockA])
  exact hs.block t b2 hN

/-- `ntfn_append`, with `ntfn_append.foot`'s hypotheses. -/
theorem notification.ntfn_append.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (n : U64) (t : obj.Tcb) (xs : List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hH : H n = some .ntfn)
    (hE : EpPlaced T n) (hq : QueueRel (L.mem s) T .Ep (L.epQ s n) xs) (ht : t ∈ T) (hn : t ∉ xs)
    (hs : SchedAct st s) : notification.ntfn_append st s n t ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (notification.ntfn_append.foot s n t xs h.tcbs hE hq ht hn) fun s' w => ?_
  refine SchedAct.epFoot h (Or.inr hH) (fun y hy => ?_) w hs
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ht
  · exact hq.mem y hy

/-- **`receive_signal` keeps `SchedAct`** (with the `BlkOK` invariants), on a notification of `Nt` that is not in the state 3:
the blocking and polling arms through `receive_signal.blockP`, the active arm through `ntfn_take.schedAct` and
`sporadic.unblock_check.schedAct`. -/
theorem notification.receive_signal.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (blocking : Bool) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hnN : n ∈ Nt) (hn : H n = some .ntfn) (h3 : L.epState s n ≠ 3#u64)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ := by
  have ht := hc.mem
  by_cases e01 : L.epState s n = 0#u64 ∨ L.epState s n = 1#u64
  · refine WP.spec_mono (notification.receive_signal.blockP ar s a t n blocking (SchedAct st) Q R h hB hX hS hSg ht
      (fun _ => hc) hc.ni hn e01 hs (fun _ => fun _ hq => WP.spec_and hq (ntfnHead.schedAct s t n h ht hs))
      (fun s3 xs hp3 h3' hE hq hn' => fun _ hq' =>
        WP.spec_and hq' (notification.ntfn_append.schedAct s3 n t xs h3' hn hE hq ht hn' hp3))
      (fun s4 h4 hB4 hX4 hS4 hSg4 hout hid hp4 => fun _ hq =>
        WP.spec_and hq (notification.maybe_return_sched_context.schedAct s4 n t Q R h4 hB4 hX4 hS4 hSg4 ht hout hid hp4))
      (fun _ => hs.wrTcb h.tcbs h.curT ht (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp))) ?_
    intro r hh
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hh ⊢
    exact hh
  have hact : L.epState s n = 2#u64 := by
    have := (L.mem s (epTSA n)).val
    push_neg at e01
    simp only [LawfulStore.epState] at e01 h3 ⊢
    apply UScalar.eq_of_val_eq
    have hb : (L.mem s (epTSA n) &&& 3#u64).val < 4 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have e0 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 0 := fun e => e01.1 (UScalar.eq_of_val_eq e)
    have e1 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 1 := fun e => e01.2 (UScalar.eq_of_val_eq e)
    have e3 : (L.mem s (epTSA n) &&& 3#u64).val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq e)
    show (L.mem s (epTSA n) &&& 3#u64).val = 2
    omega
  have hnΩ : ntfnScA n ∈ Ω := hSg.sub _ (hX.1.ntW n hnN)
  have hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧
      L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs := fun h0 => by
    obtain ⟨hc', -⟩ := hX.2.2.nsc n hnN h0
    exact ⟨hc', hX.2.2.core _ hc'⟩
  have hdA : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scA t) = 0#u64 → Sch st s t → L.mem s (ntfnScA n) ∈ Ac := by
    intro _ h0 hS'
    exfalso
    rcases hS' with e | e | e | e | ⟨e1, e2⟩ | e
    · exact e hc.nq
    · exact e hc.nr
    · exact hc.na e
    · exact hc.ni e
    · exact hB.resume e1 (by rw [e2]; exact h0)
    · rcases e with e | e
      · exact hc.nb e
      · exact hc.nrp e
  unfold notification.receive_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  rw [if_neg (by rw [hv, hact, ntfn_idle_val]; decide), if_neg (by rw [hv, hact, ntfn_wait_val']; decide)]
  refine ntfn_take.schedAct hA s a n t Q R h hB hX hS hSg ht hc.nq hc.nr hc.na hc.ni hn hnΩ hns hdA hrv hs hact _ ?_
  intro s3 a1 hok3 hs3
  obtain ⟨⟨Q3, R3, h3'⟩, hB3, hX3, hS3, hSg3⟩ := hok3
  try dsimp only
  try simp only [WP.uncurry'_pair]
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h3'⟩, hB3, hX3, hS3, hSg3⟩, hs3⟩
  step with obj.Tcb.sc.spec as ⟨i1, ei1⟩
  step with sched.cur_sc.spec as ⟨c4, _⟩
  step with sc_ne.spec as ⟨b3⟩
  split
  · step with sporadic.sc_sporadic.spec as ⟨b2, eb2⟩
    split
    · rename_i hb2
      have hi1S : i1 ∈ Scs := (hX3.2.2.bound t ht (by rw [← ei1]; exact (eb2 hb2).1)).1 |> fun h => by
        rw [← ei1] at h; exact h
      have hiA := hS3.spor i1 hi1S (eb2 hb2).2
      refine WP.spec_bind (WP.spec_and (sporadic.unblock_check.all s3 t i1 h3' hB3 hX3 hS3 hSg3 ht ei1 (eb2 hb2).1 hiA)
        (sporadic.unblock_check.schedAct s3 t i1 h3' hB3 hX3 hS3 hSg3 ht ei1 (eb2 hb2).1 hiA hs3)) fun s5 hh => ?_
      obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, hs5⟩ := hh
      exact (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩, hs5⟩
    · exact ok3
  · exact ok3

/-- **`receive_ipc` keeps `SchedAct`** (with the `BlkOK` invariants), given the premises of `receive_ipc.ipc` that its
`complete_signal` end needs (**[J] `hRV`**, **[J] `hvm`**, `hNt`) and **[S] `hRFS`** (`receive_from_sender` keeps `SchedAct`
and `BlkOK`: Slot 3's `receive_from_sender.schedAct'` instantiates it). -/
theorem endpoint.receive_ipc.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A) (t : U64)
    (cap : capability.Cap) (blocking : Bool) (reply_cap : capability.Cap) (e : U64)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hptr : capability.Cap.ptr cap = ok e) (hH : H e = some .ep)
    (hcap : ∀ p g, reply_cap = .Reply p g → p ∈ Rp) (hNt : ∀ n ∈ Nt, H n = some .ntfn)
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hRFS : ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s2 → CanBlock st T Ac s2 t →
      (r ≠ 0#u64 → r ∈ Rp ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = t)) →
      L.ksb s2 = L.ksb s → ¬ BlockedR (L.mem s2 (stA (L.idleW s2))) →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a t reply_cap s2 → SchedAct st s2 →
      endpoint.receive_from_sender st ar s2 a2 t e r ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄) :
    endpoint.receive_ipc st ar s a t cap blocking reply_cap ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ :=
  endpoint.receive_ipc.invP ar s a t cap blocking reply_cap e (SchedAct st)
    (fun s a Q R h hB hX hS hSg hc hcap hP => fun _ hq =>
      WP.spec_and hq (endpoint.take_reply.schedAct s a t reply_cap Q R h hB hX hSg hcap hP))
    (fun s n Q R h hB hX hS hSg ht hout hidle hP => fun _ hq =>
      WP.spec_and hq (notification.maybe_return_sched_context.schedAct s n t Q R h hB hX hS hSg ht hout hidle hP))
    (fun s reply Q R h hB hX hS hSg ht hc hH hst0 hr hP => fun _ hq =>
      WP.spec_and hq (endpoint.wait_for_sender.schedAct s t e blocking reply Q R h hB hX hS hSg ht hc hH hst0 hr hP))
    Q R h hB hX hS hSg hc hptr hH hcap
    (fun s1 a1 n hok hc1 hn hn0 _ hp1 hs1 => by
      obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := hok
      subst hn
      obtain ⟨hn1, hn2, hn3⟩ := BoundNtfnOK.of_inv hNt hc1.mem hX1 hS1 hSg1 hn0
      refine notification.complete_signal.schedAct hA s1 a1 _ t Q1 R1 h1 hB1 hX1 hS1 hSg1 hc1.mem hc1.nq hc1.nr hc1.na
        hc1.ni hn1 hn2 hn3 (fun _ h0 hS => ?_) (RecvPre.rvi Q R h hB hX hS hSg hc hcap hRV hp1)
        (by rw [RecvPre.stt Q R h hB hX hS hSg hc hcap hp1]; exact hvm) hs1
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
    hRFS hs

/-- **`handle_recv` keeps `SchedAct`** (with the `BlkOK` invariants): `bxiA`'s dispatch walk (cap lookups, then `receive_ipc`,
`receive_signal` or a cap fault) with the exits' `SchedAct` leaves. Two named premises: **[S] `hCF`** (`cap_fault_recv` keeps
`SchedAct`: `handle_fault.schedAct` is not delivered) and **[S] `hRFS`** (`receive_from_sender` keeps `SchedAct` and `BlkOK`
at the `RecvPre` states: Slot 3's `schedAct'`). [J] `hRV`, `hvm`, as in `handle_recv.bxiA`. -/
theorem syscall.handle_recv.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A) (blk rep : Bool)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) (hc : CanBlock st T Ac s (L.curW s))
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)
    (h3 : ∀ n ∈ Nt, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st T s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hCF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄)
    (hRFS : ∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ Rp) → H e = some .ep →
      ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s2 → CanBlock st T Ac s2 (L.curW s) →
      (r ≠ 0#u64 → r ∈ Rp ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = L.curW s)) →
      L.ksb s2 = L.ksb s → ¬ BlockedR (L.mem s2 (stA (L.idleW s2))) →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a (L.curW s) rc s2 → SchedAct st s2 →
      endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
        SchedAct st s' ⦄) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩, hs⟩
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∀ p g, rc = .Reply p g → p ∈ Rp) →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
        SchedAct st s' ⦄ := fun c rc e hp hH hr =>
    endpoint.receive_ipc.schedAct hA s a _ c blk rc e Q R h0 hB hX hS hSg hc hp hH hr hNt hRV hvm hs (hRFS rc e hr hH)
  have RS : ∀ n, n ∈ Nt → H n = some .ntfn → notification.receive_signal st ar s a (L.curW s) n blk ⦃ s' _ =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := fun n hn hH =>
    notification.receive_signal.schedAct hA s a _ n blk Q R h0 hB hX hS hSg hc hn hH (h3 n hn) (hRV.zero hc.mem hvm) hs
  have CF := hCF
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (hlk cptr) fun r hr => ?_
  split
  · rename_i c
    have hct := hr c rfl
    split
    all_goals first | exact CF _ _ | skip
    · -- an endpoint cap
      rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (hlk rptr) fun r1 hr1 => ?_
          split
          · rename_i c1
            have hct1 := hr1 c1 rfl
            split
            all_goals first | exact CF _ _ | skip
            exact RI _ _ p rfl hpH (fun q g e => hct1.2.2 q g e)
          · split
            all_goals first | exact ok0 | exact CF _ _
        · exact RI _ _ p rfl hpH (fun q g e => by cases e)
      · exact CF _ _
    · -- a notification cap
      rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      refine WP.spec_bind (obj.Ntfn.bound_tcb.val s p) fun bd _ => ?_
      split
      · split
        · split
          · exact CF _ _
          · exact RS p hpN hpH
        · exact RS p hpN hpH
      · exact CF _ _
  · split
    all_goals first | exact ok0 | exact CF _ _

end

end Fl4ProofsA64.P1
