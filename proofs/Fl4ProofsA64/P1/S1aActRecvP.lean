import Fl4ProofsA64.P1.S1aActIpcR2
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.QueueXferA

/-!
P1 (aarch64, A64-P1 Wave-29 slot 2): **the receive walks for any predicate** (split from `S1aActRecv`, Rule R).
`ntfn_take.P`, `complete_signal.P` and `receive_signal.P` keep any `P` that their steps keep; `S1aActRecv` gets the `SchedAct`
lemmas from them and `S1aActRecvC` the `RunVcpuInv` ones. `maybe_donate_sched_context.schedAct'` (W28) moves here with them.
No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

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
sees `BlkOK`, `SchedAct` (when it holds at `s`) and the kept `STATE` / `RUN_VCPU` words (`RvSt`). -/
theorem ntfn_take.P {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n t : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t) (hn : H n = some .ntfn) (hnΩ : ntfnScA n ∈ Ω)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧
      L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs)
    (hdA : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scA t) = 0#u64 → Sch st s t → L.mem s (ntfnScA n) ∈ Ac)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hact : L.epState s n = 2#u64) (k : S × A → Result (S × A)) (Post : S → Prop)
    (hk : ∀ (s3 : S) (a1 : A), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s3 → (SchedAct st s → SchedAct st s3) →
      RvSt st T s s3 → k (s3, a1) ⦃ s' _ => Post s' ⦄) :
    (do
      let b1 ← obj.Ntfn.badge st n s
      let s1 ← obj.Tcb.set_reg st t s layout.reg.BADGE b1
      let s2 ← obj.Ntfn.set_state st n s1 obj.NTFN_IDLE
      notification.maybe_donate_sched_context st ar s2 a t n >>= k) ⦃ s' _ => Post s' ⦄ := by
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
  have rs1 : RvSt st T s (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) :=
    RvSt.wr_field hT ht (by simp) (by simp) (by simp) (by simp)
  have hs1 : SchedAct st s → SchedAct st (L.wr s (core.num.U64.wrapping_add t 256#u64) b1) := fun hs =>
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
  have hs2 : SchedAct st s → SchedAct st s2 := fun hs => (hs1 hs).keep' (Or.inl ea2) ec2 ei2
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
  have hD : notification.maybe_donate_sched_context st ar s2 a t n ⦃ s' _ => SchedAct st s → SchedAct st s' ⦄ := by
    by_cases hs : SchedAct st s
    · exact WP.spec_mono (notification.maybe_donate_sched_context.schedAct' hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
        (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2 (hs2 hs)) fun r h => by
          obtain ⟨s', a'⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact fun _ => h
    · refine WP.spec_mono (notification.maybe_donate_sched_context.rvst hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
        (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2) fun r _ => by
          obtain ⟨s', a'⟩ := r
          simp only [WP.uncurry'_pair]
          exact fun h => absurd h hs
  refine WP.spec_bind (WP.spec_and (WP.spec_and (notification.maybe_donate_sched_context.ipc hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
    (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2) hD)
    (notification.maybe_donate_sched_context.rvst hA s2 a t n Q R h2 hB2 hX2 hS2 hSg2 ht
    (by rw [iq2]; exact htq) (by rw [iq2]; exact htr) hta2 hti2 hnsD rv2)) ?_
  rintro ⟨s3, a1⟩ ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, hs3⟩, rs3⟩
  exact hk s3 a1 ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ hs3 ((rs1.trans (RvSt.of_fld f2)).trans rs3)

/-- **`complete_signal` keeps any `P`** that the notification take (`SchedAct` moved, `STATE` / `RUN_VCPU` kept) and
`unblock_check` keep (with the `BlkOK` invariants). -/
theorem notification.complete_signal.P {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n t : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t) (hn : H n = some .ntfn) (hnΩ : ntfnScA n ∈ Ω)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧
      L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs)
    (hdA : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scA t) = 0#u64 → Sch st s t → L.mem s (ntfnScA n) ∈ Ac)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (P : S → Prop) (hP0 : P s)
    (hTake : ∀ s3 : S, (SchedAct st s → SchedAct st s3) → RvSt st T s s3 → P s3)
    (hUB : ∀ (s3 : S) (i1 : U64) (Q R), SchedQueuesInv st T Cs Ω H s3 Q R → BoundInv st T Ac s3 →
      XInv st T Cs Ω Sg Rp Scs Nt Z s3 → SCsOK st T Ω Sg Scs Z Ac s3 → SgOK st Ω Sg s3 → i1 = L.mem s3 (scA t) →
      i1 ≠ 0#u64 → i1 ∈ Ac → P s3 → sporadic.unblock_check st s3 i1 ⦃ s' => P s' ⦄) :
    notification.complete_signal st ar s a n t ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s' ⦄ := by
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q, R, h⟩, hB, hX, hS, hSg⟩, hP0⟩
  unfold notification.complete_signal
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · exact ok0
  step with obj.Ntfn.state.spec as ⟨i, ei⟩
  split
  · exact ok0
  rename_i hia
  have hact : L.epState s n = 2#u64 := by rw [← ei]; exact ntfn_active_ne hia
  refine ntfn_take.P hA s a n t Q R h hB hX hS hSg ht htq htr hta' hti hn hnΩ hns hdA hrv hact _
    (fun s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s') ?_
  intro s3 a1 hok3 hs3 rs
  have p3 := hTake s3 hs3 rs
  obtain ⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩ := hok3
  try dsimp only
  try simp only [WP.uncurry'_pair]
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h3⟩, hB3, hX3, hS3, hSg3⟩, p3⟩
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
          (hUB s3 i1 Q3 R3 h3 hB3 hX3 hS3 hSg3 ei1' (eb2 hb2).1 hiA p3)) fun s5 hh => ?_
        obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, p5⟩ := hh
        exact (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩, p5⟩
      · exact ok3
    · exact ok3
  · exact ok3

/-- **`receive_signal` keeps any `P`** that its steps keep (`receive_signal.blockP`'s hooks, the notification take, and
`unblock_check`), on a notification of `Nt` that is not in the state 3. -/
theorem notification.receive_signal.P {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (blocking : Bool) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hc : CanBlock st T Ac s t)
    (hnN : n ∈ Nt) (hn : H n = some .ntfn) (h3 : L.epState s n ≠ 3#u64)
    (hrv : L.mem s (runVcpuA t) = 0#u64) (P : S → Prop) (hP0 : P s)
    (hBlk : blocking = true → Pres P id (ntfnHead st s t n))
    (hEA : ∀ (s3 : S) (xs : List U64), P s3 →
      SchedQueuesInvX st T Cs Ω H {y | y ∈ (∅ : Set U64) ∨ y = t} s3 Q R → EpPlaced T n →
      QueueRel (L.mem s3) T .Ep (L.epQ s3 n) xs → t ∉ xs → Pres P id (notification.ntfn_append st s3 n t))
    (hMR : ∀ s4 : S, SchedQueuesInv st T Cs Ω H s4 Q R → BoundInv st T Ac s4 → XInv st T Cs Ω Sg Rp Scs Nt Z s4 →
      SCsOK st T Ω Sg Scs Z Ac s4 → SgOK st Ω Sg s4 →
      ((L.mem s4 (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s4 (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.actionW s4 ≠ t) → L.idleW s4 ≠ t → P s4 → Pres P id (notification.maybe_return_sched_context st s4 n t))
    (hSR : blocking = false → P (L.wr s (core.num.U64.wrapping_add t 256#u64) 0#u64))
    (hTake : ∀ s3 : S, (SchedAct st s → SchedAct st s3) → RvSt st T s s3 → P s3)
    (hUB : ∀ (s3 : S) (i1 : U64) (Q R), SchedQueuesInv st T Cs Ω H s3 Q R → BoundInv st T Ac s3 →
      XInv st T Cs Ω Sg Rp Scs Nt Z s3 → SCsOK st T Ω Sg Scs Z Ac s3 → SgOK st Ω Sg s3 → i1 = L.mem s3 (scA t) →
      i1 ≠ 0#u64 → i1 ∈ Ac → P s3 → sporadic.unblock_check st s3 i1 ⦃ s' => P s' ⦄) :
    notification.receive_signal st ar s a t n blocking ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s' ⦄ := by
  have ht := hc.mem
  by_cases e01 : L.epState s n = 0#u64 ∨ L.epState s n = 1#u64
  · refine WP.spec_mono (notification.receive_signal.blockP ar s a t n blocking P Q R h hB hX hS hSg ht
      (fun _ => hc) hc.ni hn e01 hP0 hBlk hEA hMR hSR) ?_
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
  refine ntfn_take.P hA s a n t Q R h hB hX hS hSg ht hc.nq hc.nr hc.na hc.ni hn hnΩ hns hdA hrv hact _
    (fun s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s') ?_
  intro s3 a1 hok3 hs3 rs
  have p3 := hTake s3 hs3 rs
  obtain ⟨⟨Q3, R3, h3'⟩, hB3, hX3, hS3, hSg3⟩ := hok3
  try dsimp only
  try simp only [WP.uncurry'_pair]
  have ok3 : (ok (s3, a1) : Result (S × A)) ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ P s' ⦄ :=
    (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h3'⟩, hB3, hX3, hS3, hSg3⟩, p3⟩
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
        (hUB s3 i1 Q3 R3 h3' hB3 hX3 hS3 hSg3 ei1 (eb2 hb2).1 hiA p3)) fun s5 hh => ?_
      obtain ⟨⟨h5, hB5, hX5, hS5, hSg5, -⟩, p5⟩ := hh
      exact (WP.spec_ok _).2 ⟨⟨⟨Q3, R3, h5⟩, hB5, hX5, hS5, hSg5⟩, p5⟩
    · exact ok3
  · exact ok3

end

end Fl4ProofsA64.P1
