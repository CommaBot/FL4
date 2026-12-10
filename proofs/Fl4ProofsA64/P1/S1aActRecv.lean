import Fl4ProofsA64.P1.S1aActRecvP

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4): **`SchedAct` through the receive entry**, instantiating `wait_for_sender.invP`, `receive_ipc.invPR`,
`receive_signal.blockP` (QueueBlock, Rule R, W28).
* **`ntfn_take.schedAct`**, **`complete_signal.schedAct`**, **`receive_signal.schedAct`** are corollaries of the `…P` walks
  (`S1aActRecvP`, W29), which also hold `maybe_donate_sched_context.schedAct'`.
* **`wait_for_sender.schedAct`**: no premise.
* **`ntfnHead.schedAct`**, **`ntfn_append.schedAct`**, **`receive_signal.schedAct`**: premises as `receive_signal.ipc`, no `[S]`.
* **`receive_ipc.schedAct`**: premises of `receive_ipc.ipc` ([J] `hRV`, [J] `hvm`, `hNt`) and **[S] `hRFS`** (`receive_from_sender` keeps
  `SchedAct ∧ BlkOK`; Slot 3's `receive_from_sender.schedAct'` instantiates it).
* **`handle_recv.schedAct`**: `handle_recv.bxiA`'s dispatch walk (re-walked, about 55 lines) with the exits' leaves; **[S] `hCF`**
  (`cap_fault_recv` keeps `SchedAct`; Slot 5's `handle_fault.schedAct` instantiates it) and **[S] `hRFS`**.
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

/-- `ntfn_take.P` with the post `BlkOK ∧ SchedAct`. -/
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
  exact ntfn_take.P hA s a n t Q R h hB hX hS hSg ht htq htr hta' hti hn hnΩ hns hdA hrv hact k _
    fun s3 a1 hok hs3 _ => hk s3 a1 hok (hs3 hs)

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
  exact notification.complete_signal.P hA s a n t Q R h hB hX hS hSg ht htq htr hta' hti hn hnΩ hns hdA (hRV.zero ht hvm)
    (SchedAct st) hs (fun _ f _ => f hs) fun s3 i1 _ _ h3 hB3 hX3 hS3 hSg3 e1 e0 eA p3 =>
      sporadic.unblock_check.schedAct s3 t i1 h3 hB3 hX3 hS3 hSg3 ht e1 e0 eA p3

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
`receive_signal.P` over the `SchedAct` hooks. -/
theorem notification.receive_signal.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (blocking : Bool) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hnN : n ∈ Nt) (hn : H n = some .ntfn) (h3 : L.epState s n ≠ 3#u64)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      SchedAct st s' ⦄ := by
  have ht := hc.mem
  exact notification.receive_signal.P hA s a t n blocking Q R h hB hX hS hSg hc hnN hn h3 hrv (SchedAct st) hs
    (fun _ => fun _ hq => WP.spec_and hq (ntfnHead.schedAct s t n h ht hs))
    (fun s3 xs hp3 h3' hE hq hn' => fun _ hq' =>
      WP.spec_and hq' (notification.ntfn_append.schedAct s3 n t xs h3' hn hE hq ht hn' hp3))
    (fun s4 h4 hB4 hX4 hS4 hSg4 hout hid hp4 => fun _ hq =>
      WP.spec_and hq (notification.maybe_return_sched_context.schedAct s4 n t Q R h4 hB4 hX4 hS4 hSg4 ht hout hid hp4))
    (fun _ => hs.wrTcb h.tcbs h.curT ht (h.nodes _ h.cur) (by simp) (by simp) (by simp) (by simp))
    (fun _ f _ => f hs) fun s3 i1 _ _ h3 hB3 hX3 hS3 hSg3 e1 e0 eA p3 =>
      sporadic.unblock_check.schedAct s3 t i1 h3 hB3 hX3 hS3 hSg3 ht e1 e0 eA p3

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
  endpoint.receive_ipc.invPR ar s a t cap blocking reply_cap e (SchedAct st)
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

/-- **`handle_recv` keeps `SchedAct`**: `bxiA`'s dispatch walk (cap lookups, then `receive_ipc`, `receive_signal` or a cap fault) with
the exits' `SchedAct` leaves. Named premises: **[S] `hCF`** (`cap_fault_recv` keeps `SchedAct`) and **[S] `hRFS`**
(`receive_from_sender` keeps `SchedAct` and `BlkOK` at the `RecvPre` states). [J] `hRV`, `hvm`, as in `handle_recv.bxiA`. -/
theorem syscall.handle_recv.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A) (blk rep : Bool)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) (hc : CanBlock st T Ac s (L.curW s))
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)
    (h3 : ∀ n ∈ Nt, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st T s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hCF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => SchedAct st s' ⦄)
    (hRFS : ∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ Rp) → H e = some .ep →
      ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s2 → CanBlock st T Ac s2 (L.curW s) →
      (r ≠ 0#u64 → r ∈ Rp ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = L.curW s)) →
      L.ksb s2 = L.ksb s → ¬ BlockedR (L.mem s2 (stA (L.idleW s2))) →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a (L.curW s) rc s2 → SchedAct st s2 →
      endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
        SchedAct st s' ⦄) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => SchedAct st s' ⦄ := (WP.spec_ok _).2 hs
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∀ p g, rc = .Reply p g → p ∈ Rp) →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => SchedAct st s' ⦄ := fun c rc e hp hH hr =>
    WP.spec_mono (endpoint.receive_ipc.schedAct hA s a _ c blk rc e Q R h0 hB hX hS hSg hc hp hH hr hNt hRV hvm hs
      (hRFS rc e hr hH)) fun r h => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact h.2
  have RS : ∀ n, n ∈ Nt → H n = some .ntfn → notification.receive_signal st ar s a (L.curW s) n blk ⦃ s' _ =>
      SchedAct st s' ⦄ := fun n hn hH =>
    WP.spec_mono (notification.receive_signal.schedAct hA s a _ n blk Q R h0 hB hX hS hSg hc hn hH (h3 n hn)
      (hRV.zero hc.mem hvm) hs) fun r h => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact h.2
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
