import Fl4ProofsA64.P1.S1aActPrim2
import Fl4ProofsA64.P1.QueueSignal
import Fl4ProofsA64.P1.QueueDecSc
/-!
P1 (aarch64, A64-P1 Wave-26 slot 3): **`SchedAct` through the pieces of `send_signal`**.

* **`SchedAct.keep'`**: `SchedAct` is kept when the current and idle threads and the current thread's `STATE` / `IN_QUEUES` words are kept
  and the action is kept or left non-zero.
* **`SchedAct.keepT`**: across a cancel / state change of thread `t` (`KeepT0`), if `t` is not current at the resume action.
* **`SchedAct.wrTcb`, `set_reg.schedAct`**: a write of a TCB word other than `STATE` / `IN_QUEUES` (so every register write).
* **`SchedAct.curNe`**: a blocked thread is not current at the resume action.
* Steps of `send_signal`: `cancel_ipc`, `ntfn_dequeue`, `set_state` / `set_badge` / `set_active`, `kick_guest`, `donate` (SC with
  no thread), `resume`, `maybe_donate_sched_context`, `unblock_sporadic` (`set_thread_state` is in `S1aActPrim`,
  the weakened `possible_switch_to` in slot 4's file).

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

theorem SchedAct.keep' {s s' : S} (h : SchedAct st s) (ea : L.actionW s' = L.actionW s ∨ L.actionW s' ≠ 0#u64)
    (ec : L.curW s' = L.curW s) (ei : L.idleW s' = L.idleW s)
    (es : L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s)))
    (eq : L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s))) : SchedAct st s' := by
  intro h0 hn
  rcases ea with ea | ea
  · rw [ei, ec] at hn; rw [ec, es, eq]; exact h (ea ▸ h0) hn
  · exact absurd h0 ea

theorem SchedAct.keepT {s s' : S} {t : U64} (h : SchedAct st s) (hcT : L.curW s ∈ T)
    (k : KeepT st T Cs Rp Scs Nt t s s') (hne : L.actionW s = 0#u64 → L.curW s ≠ t) : SchedAct st s' := by
  have ec : L.curW s' = L.curW s := k.nd _ (Or.inl curth0)
  have ei : L.idleW s' = L.idleW s := k.nd _ (Or.inr (Or.inl idle8))
  intro h0 hn
  have h0' : L.actionW s = 0#u64 := by
    rcases k.act with e | e
    · rw [← e]; exact h0
    · rw [e] at h0; exact absurd h0 (by decide)
  rw [ei, ec] at hn
  have hc := hne h0'
  rw [ec, stA_eq, inqA_eq, k.fld _ hcT 3328#u64 (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hc),
    k.fld _ hcT 3592#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩), ← stA_eq, ← inqA_eq]
  exact h h0' hn

theorem SchedAct.wrTcb {s : S} {t K v : U64} (h : SchedAct st s) (hT : TcbPlaced T) (hcT : L.curW s ∈ T) (ht : t ∈ T)
    (hN : NodePlaced st T s (L.cpu s)) (hK : K.val < 4096) (hK8 : K.val % 8 = 0) (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3592) :
    SchedAct st (L.wr s (core.num.U64.wrapping_add t K) v) := by
  have hta := hT t ht
  have hfa : Aligned (core.num.U64.wrapping_add t K) := field_aligned hta hK hK8
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v) (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) :=
    fun o ho h8 => L.mem_wr_ne hfa (nodeAt_aligned hN ho h8)
      (fun e => node_ne_field (K := K) hN ho ht hta hK (UScalar.eq_of_val_eq e).symm)
  have tf : ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → K.val ≠ K'.val →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v) (core.num.U64.wrapping_add (L.curW s) K') =
        L.mem s (core.num.U64.wrapping_add (L.curW s) K') := fun K' hK' hK8' hne =>
    L.mem_wr_ne hfa (field_aligned (hT _ hcT) hK' hK8')
      (fun e => field_ne (K1 := K) (K2 := K') hta (hT _ hcT) hK hK' (fun _ => hne) (UScalar.eq_of_val_eq e))
  refine h.keep' (Or.inl (act_wr_field hN ht hta rfl hK hK8)) ?_ ?_ ?_ ?_
  · unfold LawfulStore.curW; simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  · unfold LawfulStore.idleW; simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  · rw [stA_eq]; exact tf _ (by simp) (by simp) (by simpa using h1)
  · rw [inqA_eq]; exact tf _ (by simp) (by simp) (by simpa using h2)

/-- A register write of any TCB (register words end before the `STATE` word). -/
theorem obj.Tcb.set_reg.schedAct {s : S} (t r v : U64) (h : SchedAct st s) (hT : TcbPlaced T) (hcT : L.curW s ∈ T)
    (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s)) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (obj.Tcb.set_reg.wrS s t r v (hT t ht) hr) ?_
  rintro s' ⟨K, hK, rfl⟩
  exact h.wrTcb hT hcT ht hN (by omega) (by omega) (by omega) (by omega)

/-- A blocked thread is not the current thread at the resume action (non-idle: the current thread is runnable; idle: the
idle thread is not blocked). -/
theorem SchedAct.curNe {s : S} {t : U64} (h : SchedAct st s) (hB : BoundInv st T Ac s) (hb : Blocked (L.mem s (stA t))) :
    L.actionW s = 0#u64 → L.curW s ≠ t := fun h0 e => by
  by_cases hi : L.idleW s = L.curW s
  · exact hB.idleNB (by rw [hi, e]; exact Or.inl hb)
  · exact not_runnable_of_blocked hb (e ▸ (h h0 hi).1)

/-- `cancel_ipc` of a thread that is not current at the resume action (`SchedAct.curNe` for a blocked one). -/
theorem ipc.cancel_ipc.schedAct {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T)
    (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hsub : ∀ b ∈ Sg, b ∈ Ω)
    (hs : SchedAct st s) (hne : L.actionW s = 0#u64 → L.curW s ≠ t) :
    ipc.cancel_ipc st ar s a t ⦃ s' _ => SchedAct st s' ⦄ := by
  refine WP.spec_mono (ipc.cancel_ipc.all s a t Q R h ht hB hX hsub) ?_
  rintro ⟨s', a'⟩ ⟨-, -, -, -, -, -, k, -⟩
  exact hs.keepT h.curT k hne

/-- `ntfn_dequeue` writes queue links only. -/
theorem notification.ntfn_dequeue.schedAct {X : Set U64} (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (htX : t ∉ X)
    (hb : Blocked (L.mem s (stA t))) (hs : SchedAct st s) :
    notification.ntfn_dequeue st s (L.mem s (blockA t)) t ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (notification.ntfn_dequeue.inv s t Q R h ht htX hb) ?_
  rintro s' ⟨-, f, -, nd, -⟩
  have hcT : L.curW s ∈ T := h.curT
  refine hs.keep' (Or.inl (nd _ (by rw [act_val]; omega) (by rw [act_val])))
    (nd _ (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)

/-- The state word of a notification that is not waiting. -/
theorem obj.Ntfn.set_state.schedAct {s : S} {n w : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hH : H n = some .ntfn) (hs : SchedAct st s) :
    obj.Ntfn.set_state st n s w ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (obj.Ntfn.set_state.val s n w) fun s' e => ?_
  subst e
  obtain ⟨E, EQ, hEW⟩ := h.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hH)
  obtain ⟨hE, -, hq⟩ := hEW.1 n he
  obtain ⟨-, a2⟩ := ep_aligned hE
  set v := (L.mem s (epTSA n) &&& ~~~3#u64) ||| (w &&& 3#u64)
  have hwr : WritesIn st s (L.wr s (epTSA n) v) (EpFoot (EQ n) n) :=
    (writesIn_wr a2).mono fun b hb => Or.inr (Or.inr hb)
  obtain ⟨kf, -, kn⟩ := epfoot_keep h hEW he (fun y hy => hq.mem y hy) hwr
  have hcT : L.curW s ∈ T := h.curT
  refine hs.keep' (Or.inl (kn _ (by rw [act_val]; omega) (by rw [act_val])))
    (kn _ (by rw [curth0]; omega) (by rw [curth0])) (kn _ (by rw [idle8]; omega) (by rw [idle8])) ?_ ?_
  · rw [stA_eq]; exact kf _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact kf _ hcT _ (by simp) (by simp) (by simp) (by simp)

/-- The badge word of a notification (the active path of `send_signal`). -/
theorem obj.Ntfn.set_badge.schedAct {s : S} {n v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hm : ntfnBdA n ∈ Ω) (hs : SchedAct st s) :
    obj.Ntfn.set_badge st n s v ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (obj.Ntfn.set_badge.wr s n v) fun s' e => ?_
  subst e
  exact hs.wrOut h.tcbs h.curT (h.nodes _ h.cur) h.cur (h.omega _ hm)

theorem notification.set_active.schedAct (s : S) (n badge : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hn : n ∈ Nt) (hH : H n = some .ntfn)
    (hst : L.epState s n ≠ 1#u64) (hs : SchedAct st s) :
    notification.set_active st s n badge ⦃ s' => SchedAct st s' ⦄ := by
  unfold notification.set_active
  refine WP.spec_bind (WP.spec_and (obj.Ntfn.set_state.val s n _) (obj.Ntfn.set_state.schedAct h hH hs)) fun s1 h1 => ?_
  obtain ⟨e1, hs1⟩ := h1
  subst e1
  obtain ⟨h1, -⟩ := ntfn_state_all (w := obj.NTFN_ACTIVE) h hB hX hS hSg hH hst (Or.inr ntfn_active_and)
  exact obj.Ntfn.set_badge.schedAct h1 (hSg.sub _ (hX.1.ntB n hn).1) hs1

/-- `kick_guest` (`remote_tcb_stall`) keeps the local node and every TCB word. -/
theorem notification.kick_guest.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (t : obj.Tcb) (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) :
    notification.kick_guest st ar s a t ⦃ s' _ => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  unfold notification.kick_guest
  refine WP.spec_mono (smp.remote_tcb_stall.bxi hA s a t h) ?_
  rintro ⟨s', a'⟩ ⟨-, ea, ec, ei, -, f, -⟩
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp)

/-- `donate` of an SC with no thread (`maybe_donate_sched_context`'s case): no dequeue, no reschedule. -/
theorem schedcontext.donate.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc dst : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hSg : SgOK st Ω Sg s) (hsc : sc ∈ Scs) (hdst : dst ∈ T)
    (htc0 : L.mem s (scTcbA sc) = 0#u64) (hrv : L.mem s (runVcpuA dst) = 0#u64) (hs : SchedAct st s) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => SchedAct st s' ∧ L.curW s' = L.curW s ∧
      L.actionW s' = L.actionW s ⦄ := by
  have hm : scTcbA sc ∈ Ω := hSg.sub _ (hX.1.fixW sc hsc).1
  have hcT : L.curW s ∈ T := h.curT
  unfold schedcontext.donate
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · try simp only [Aeneas.Std.bind_ok]
    refine WP.spec_mono (donate_tail.frame hA s a sc dst h (XInv.dbg hX) hX.1 hSg.sub hsc hdst (hX.2.2.core sc hsc)
      hrv) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨ec, ei', ea, -, f⟩ := donW_keeps h.tcbs h.nodes h.cur (h.omega _ hm) hdst hr.1
    refine ⟨hs.keep' (Or.inl ea) ec ei' ?_ ?_, ec, ea⟩
    · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)
    · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)
  · rename_i hb; exfalso; exact hb (by rw [eb, ei, htc0]; rfl)

/-- `resume` (a `postpone` of the SC's thread, if schedulable and not ready), with `resume.all`'s hypotheses. -/
theorem schedcontext.resume.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (sc : obj.Sc) (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R)
    (hSg : SgOK st Ω Sg s)
    (hsc : sc ≠ 0#u64 → L.mem s (scTcbA sc) ≠ 0#u64 →
      L.mem s (scTcbA sc) ∈ T ∧ OutsideObjs st T Cs s (scCoreA sc) ∧ L.mem s (scCoreA sc) ∈ Cs ∧
        L.actionW s ≠ L.mem s (scTcbA sc))
    (hs : SchedAct st s) (hne : L.actionW s = 0#u64 → L.curW s ≠ L.mem s (scTcbA sc)) :
    schedcontext.resume st ar s a sc ⦃ s' _ => SchedAct st s' ⦄ := by
  unfold schedcontext.resume
  step with obj.Sc.is_null.spec as ⟨b, b_post⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hs
  rename_i hb
  have hsc0 : sc ≠ 0#u64 := by simpa [b_post] using hb
  step with obj.Sc.tcb.spec as ⟨i, i_post⟩
  step with obj.Tcb.is_null.spec as ⟨b1, b1_post⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hs
  rename_i hb1
  have hi0 : L.mem s (scTcbA sc) ≠ 0#u64 := by rw [← i_post]; simpa [b1_post] using hb1
  obtain ⟨hiT, hcore, hcs, -⟩ := hsc hsc0 hi0
  step with sched.is_schedulable.spec' as ⟨b2, b2_post⟩
  split
  · rename_i hb2
    obtain ⟨-, -, hr0, -⟩ := b2_post hb2
    rw [i_post] at hr0
    have post := sched.postpone.schedAct s sc Q R h hSg hiT hr0 hcore hcs hs (fun e h0 => hne h0 e)
    step with sporadic.ready.spec as ⟨b3⟩
    split
    · step with sporadic.sufficient.ok (st := st) hA as ⟨b4⟩
      split
      · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hs
      · exact WP.spec_bind post fun s1 h1 => by simpa using h1
    · exact WP.spec_bind post fun s1 h1 => by simpa using h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]; exact hs

/-- `maybe_donate_sched_context`, with `maybe_donate_sched_context.tinv`'s hypotheses. -/
theorem notification.maybe_donate_sched_context.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (t n : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scTcbA (L.mem s (ntfnScA n))) = 0#u64 →
      L.mem s (scA t) = 0#u64 → L.mem s (ntfnScA n) ∈ Scs ∧ L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs ∧
        (Sch st s t → L.mem s (ntfnScA n) ∈ Ac))
    (hrv : L.mem s (runVcpuA t) = 0#u64) (hs : SchedAct st s) (hne : L.actionW s = 0#u64 → L.curW s ≠ t) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ s' _ => SchedAct st s' ⦄ := by
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => SchedAct st s' ⦄ := (WP.spec_ok _).2 hs
  unfold notification.maybe_donate_sched_context
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  split
  · rename_i hi
    step with obj.Ntfn.sc.val as ⟨i1, ei1⟩
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · exact ok0
    rename_i hb
    have hi10 : i1 ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with obj.Sc.tcb.spec as ⟨i2, ei2⟩
    split
    · rename_i hi2
      have htc0 : L.mem s (scTcbA i1) = 0#u64 := by rw [← ei2, hi2]
      obtain ⟨hS1, hcore1, hin1⟩ := hns (by rw [← ei1]; exact hi10) (by rw [← ei1]; exact htc0) (by rw [← ei, hi])
      rw [← ei1] at hS1 hin1 hcore1
      refine WP.spec_bind (WP.spec_and (schedcontext.donate.unbound hA s a i1 t Q R h hB hX hS hSg ht htq htr hS1
        hi10 htc0 hcore1 hin1 (by rw [← ei, hi]) hti hrv)
        (schedcontext.donate.schedAct hA s a i1 t Q R h hX hSg hS1 ht htc0 hrv hs)) ?_
      rintro ⟨s4, a4⟩ ⟨⟨⟨⟨Q4, R4, h4⟩, -, hX4, -, hSg4⟩, -, -, -, sc4, tc4, ea4⟩, hs4, ec4, ea4'⟩
      try simp only [WP.uncurry'_pair]
      refine schedcontext.resume.schedAct hA s4 a4 i1 Q4 R4 h4 hSg4 (fun _ _ => ?_) hs4
        (fun h0 => by rw [ec4, tc4]; exact hne (ea4'.symm.trans h0))
      obtain ⟨-, -, hc4⟩ := hX4.2.2.bound t ht (by rw [sc4]; exact hi10)
      rw [sc4] at hc4
      rw [tc4]
      exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 i1 hS1).2.1, hc4, by rw [ea4]; exact hta'⟩
    · exact ok0
  · exact ok0

theorem endpoint.unblock_sporadic.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (ht : t ∈ T) (hs : SchedAct st s) :
    endpoint.unblock_sporadic st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ T := h.curT
  refine WP.spec_mono (endpoint.unblock_sporadic.all s t h hB hX hS hSg ht) ?_
  rintro s' ⟨-, -, -, -, -, ea, ec, ei, f, -⟩
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp)

end

end Fl4ProofsA64.P1
