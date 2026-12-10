import Fl4ProofsA64.P1.S1aActPrim2
import Fl4ProofsA64.P1.QueueBudget
import Fl4ProofsA64.P1.QueueKeeps
import Fl4ProofsA64.P1.QueueYield

/-!
P1 (aarch64, A64-P1 Wave-26 slot 2): **`SchedAct` through composite scheduler steps whose middle may break it**.

* **`sched.reschedule_required.act1`**: if `reschedule_required` returns `ok s'` then `actionW s' = 1` (its last statement is
  `set_action choose-new`). A branch that ends with it satisfies `SchedAct` at its exit whatever happened before; the lemmas below show
  that such a branch ends with that call by inverting the `ok` equation of the whole run.
* **`sched.set_priority.schedAct`**, **`sched.set_domain.schedAct`**, **`schedcontext.unbind_tcb.schedAct`**,
  **`schedcontext.yield_switches.schedAct`**: `SchedAct s → step ⦃ SchedAct ⦄`, with premises the step's existing `.all` / `.blk` / `.blkF`
  / `.blkY` lemma takes (`yield_switches` also: `ct` is the current thread, which is how `yield_to` calls it).

No new `[J]`/`[P]`/`[W]`/`[S]` premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

private theorem actc2_bind {α β : Type _} {m : Result α} {f : α → Result β} {y : β} (h : Std.bind m f = ok y) :
    ∃ a, m = ok a ∧ f a = ok y := by
  cases m <;> simp_all

private theorem actc2_of_ok {α : Type _} {m : Result α} {P : α → Prop} {y : α} (h : m ⦃ r => P r ⦄) (e : m = ok y) : P y := by
  rw [e] at h; exact (WP.spec_ok _).1 h

private theorem actc2_and_ok {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    m ⦃ r => P r ∧ m = ok r ⦄ := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

private theorem actc2_inj {α : Type _} {x y : α} (e : (ok x : Result α) = ok y) : y = x :=
  actc2_of_ok (P := fun r => r = x) ((WP.spec_ok _).2 rfl) e

/-- **A successful `reschedule_required` leaves the action `choose-new`.** -/
theorem sched.reschedule_required.act1 {s s' : S} (e : sched.reschedule_required st s = ok s')
    (hN : NodePlaced st T s' (L.cpu s')) : L.actionW s' = 1#u64 := by
  unfold sched.reschedule_required at e
  obtain ⟨act, -, e⟩ := actc2_bind e
  obtain ⟨s1, -, e⟩ := actc2_bind e
  have e' := actc2_of_ok (sched.set_action.spec s1 sched.ACTION_CHOOSE_NEW) e
  subst e'
  have hN1 : NodePlaced st T s1 (L.cpu s1) := by
    rw [LawfulStore.cpu_wr] at hN
    exact hN.ksb (L.ksb_wr _ _ _).symm
  rw [actionW_wr_act hN1, choose_val]

/-- A state that a successful `reschedule_required` leaves satisfies `SchedAct`. -/
private theorem actc2_rr {s s' : S} (e : sched.reschedule_required st s = ok s') (hN : NodePlaced st T s' (L.cpu s')) :
    SchedAct st s' := by
  intro h0 _
  rw [sched.reschedule_required.act1 e hN] at h0
  exact absurd h0 (by decide)

/-- **A write of a TCB field other than `STATE` and `IN_QUEUES`** keeps the five key words. -/
private theorem actc2_field {X : Set U64} {s : S} {t K v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (h1 : K.val ≠ 3328) (h2 : K.val ≠ 3592) :
    ActKey st (L.wr s (core.num.U64.wrapping_add t K) v) = ActKey st s := by
  have hT := h.tcbs
  have al : Aligned (core.num.U64.wrapping_add t K) := field_aligned (hT t ht) hK hK8
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v)
        (L.nodeAt (L.wr s (core.num.U64.wrapping_add t K) v) (L.cpu (L.wr s (core.num.U64.wrapping_add t K) v)) o) =
        L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    refine L.mem_wr_ne al (nodeAt_aligned (h.nodes _ h.cur) ho h8) fun e => ?_
    exact node_ne_field (K := K) (h.nodes _ h.cur) ho ht (hT t ht) hK (UScalar.eq_of_val_eq e).symm
  have ea : L.actionW (L.wr s (core.num.U64.wrapping_add t K) v) = L.actionW s := by
    unfold LawfulStore.actionW; exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  have ec : L.curW (L.wr s (core.num.U64.wrapping_add t K) v) = L.curW s := by
    unfold LawfulStore.curW; exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  have ei : L.idleW (L.wr s (core.num.U64.wrapping_add t K) v) = L.idleW s := by
    unfold LawfulStore.idleW; exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  have hne : ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → K.val ≠ K'.val →
      L.mem (L.wr s (core.num.U64.wrapping_add t K) v) (core.num.U64.wrapping_add (L.curW s) K') =
        L.mem s (core.num.U64.wrapping_add (L.curW s) K') := fun K' hK' hK8' hne' =>
    L.mem_wr_ne al (field_aligned (hT _ h.curT) hK' hK8') fun e =>
      field_ne (K1 := K) (K2 := K') (hT t ht) (hT _ h.curT) hK hK' (fun _ => hne') (UScalar.eq_of_val_eq e)
  simp only [ActKey, ea, ec, ei]
  rw [stA_eq, inqA_eq, hne 3328#u64 (by decide) (by decide) h1, hne 3592#u64 (by decide) (by decide) h2]

/-! ## `set_priority` -/

private theorem actc2_prio_run {s s' : S} {t : obj.Tcb} {prio : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hs : SchedAct st s) (hN : NodePlaced st T s' (L.cpu s'))
    (e : (do
      let b ← sched.queued st s t
      if b = true then do
        let s1 ← sched.dequeue st s t
        let s2 ← obj.Tcb.set_prio st t s1 prio
        let s3 ← sched.enqueue st s2 t
        sched.reschedule_required st s3
      else do
        let t1 ← sched.cur_thread st s
        let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t1
        if b1 = true then do
          let s1 ← sched.dequeue st s t
          let s2 ← obj.Tcb.set_prio st t s1 prio
          let s3 ← sched.enqueue st s2 t
          sched.reschedule_required st s3
        else obj.Tcb.set_prio st t s prio) = ok s') : SchedAct st s' := by
  obtain ⟨b, -, e⟩ := actc2_bind e
  split at e
  · obtain ⟨s1, -, e⟩ := actc2_bind e
    obtain ⟨s2, -, e⟩ := actc2_bind e
    obtain ⟨s3, -, e⟩ := actc2_bind e
    exact actc2_rr e hN
  · obtain ⟨t1, -, e⟩ := actc2_bind e
    obtain ⟨b1, -, e⟩ := actc2_bind e
    split at e
    · obtain ⟨s1, -, e⟩ := actc2_bind e
      obtain ⟨s2, -, e⟩ := actc2_bind e
      obtain ⟨s3, -, e⟩ := actc2_bind e
      exact actc2_rr e hN
    · have e' := actc2_of_ok (obj.Tcb.set_prio.spec s t prio) e
      subst e'
      exact hs.ofKey (actc2_field h ht (K := 3448#u64) (by decide) (by decide) (by decide) (by decide))

private theorem actc2_prio_blocked {s s' : S} {t : obj.Tcb} {prio : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hb : Blocked (L.mem s (stA t))) (hs : SchedAct st s)
    (reorder : S → U64 → obj.Tcb → Result S)
    (hfoot : ∀ (s : S) (ep : U64) (xs : List U64), TcbPlaced T → EpPlaced T ep →
      QueueRel (L.mem s) T .Ep (L.epQ s ep) xs → t ∈ xs → reorder s ep t ⦃ s' => WritesIn st s s' (EpFoot xs ep) ⦄)
    (e : (do
      let s1 ← obj.Tcb.set_prio st t s prio
      let i ← obj.Tcb.block_obj st t s1
      reorder s1 i t) = ok s') : SchedAct st s' := by
  obtain ⟨s1, e1, e⟩ := actc2_bind e
  obtain ⟨i, ei, e⟩ := actc2_bind e
  have e1' := actc2_of_ok (obj.Tcb.set_prio.spec s t prio) e1
  subst e1'
  have h1 := inv_wr_prio h ht hq0 hv
  have hs1 : SchedAct st (L.wr s (prioA t) prio) :=
    hs.ofKey (actc2_field h ht (K := 3448#u64) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨-, hstt⟩ := prio_wr_eps (prio := prio) h ht
  have ei' := actc2_of_ok (obj.Tcb.block_obj.spec _ t) ei
  subst ei'
  obtain ⟨E, EQ, hEW⟩ := h1.eps
  obtain ⟨he, hmem⟩ := hEW.2.2.2.2.1 t ht (by simp) (by rw [hstt]; exact hb)
  obtain ⟨hE, -, hq⟩ := hEW.1 _ he
  have hw := actc2_of_ok (hfoot _ _ _ h1.tcbs hE hq hmem) e
  obtain ⟨kf, -, kn⟩ := epfoot_keep h1 hEW he hq.mem hw
  have ea : L.actionW s' = L.actionW (L.wr s (prioA t) prio) := by
    unfold LawfulStore.actionW; exact kn _ (by rw [act_val]; omega) (by rw [act_val])
  have ec : L.curW s' = L.curW (L.wr s (prioA t) prio) := by
    unfold LawfulStore.curW; exact kn _ (by rw [curth0]; omega) (by rw [curth0])
  have eid : L.idleW s' = L.idleW (L.wr s (prioA t) prio) := by
    unfold LawfulStore.idleW; exact kn _ (by rw [idle8]; omega) (by rw [idle8])
  have hcT : L.curW (L.wr s (prioA t) prio) ∈ T := h1.curT
  refine hs1.ofKey ?_
  simp only [ActKey, ea, ec, eid]
  rw [stA_eq, inqA_eq, kf _ hcT 3328#u64 (by simp) (by simp) (by simp) (by simp),
    kf _ hcT 3592#u64 (by simp) (by simp) (by simp) (by simp)]

/-- **`set_priority` keeps `SchedAct`** (premises of `sched.set_priority.all`). -/
theorem sched.set_priority.schedAct (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hbcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) → L.mem s (scA t) ≠ 0#u64)
    (hacur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) → L.mem s (scA t) ∈ Ac)
    (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hSg : SgOK st Ω Sg s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hs : SchedAct st s) :
    sched.set_priority st s t prio ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (actc2_and_ok
    (sched.set_priority.all (Sg := Sg) s t prio Q R h ht hv hcur hbcur hacur hB hX hSg hS)) ?_
  rintro s' ⟨⟨⟨Q', h'⟩, -⟩, e⟩
  have hN := h'.nodes _ h'.cur
  unfold sched.set_priority at e
  obtain ⟨sv, esv, e⟩ := actc2_bind e
  have esv' := actc2_of_ok (obj.Tcb.state.spec (st := st) s t) esv
  subst esv'
  split at e
  · exact actc2_prio_run h ht hs hN e
  split at e
  · exact actc2_prio_run h ht hs hN e
  split at e
  · exact actc2_prio_run h ht hs hN e
  have hnr : ¬ Runnable (L.mem s (stA t)) := by rintro (er | er | er) <;> contradiction
  have hq0 := notQ_of_not_runnable h ht hnr
  have fe := fun (s : S) ep xs hT hE hq hm => endpoint.reorder_ep.foot (st := st) (T := T) s ep t xs hT hE hq hm
  have fn := fun (s : S) ep xs hT hE hq hm => notification.reorder_ntfn.foot (st := st) (T := T) s ep t xs hT hE hq hm
  split at e
  · exact actc2_prio_blocked h ht hv hq0 (Or.inr (Or.inl ‹_›)) hs _ fe e
  split at e
  · exact actc2_prio_blocked h ht hv hq0 (Or.inl ‹_›) hs _ fe e
  split at e
  · exact actc2_prio_blocked h ht hv hq0 (Or.inr (Or.inr ‹_›)) hs _ fn e
  have e' := actc2_of_ok (obj.Tcb.set_prio.spec s t prio) e
  subst e'
  exact hs.ofKey (actc2_field h ht (K := 3448#u64) (by decide) (by decide) (by decide) (by decide))

/-! ## `set_domain` -/

/-- **`set_domain` keeps `SchedAct`** (premises of `sched.set_domain.blkF`). -/
theorem sched.set_domain.schedAct (s : S) (t : obj.Tcb) (d : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (ht : t ∈ T) (hs : SchedAct st s) :
    sched.set_domain st s t d ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (actc2_and_ok (sched.set_domain.blkF s t d h ht)) ?_
  rintro s' ⟨⟨⟨⟨Q', R', h'⟩, -⟩, -⟩, e⟩
  have hN := h'.nodes _ h'.cur
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  unfold sched.set_domain at e
  obtain ⟨s1, e1, e⟩ := actc2_bind e
  obtain ⟨s2, e2, e⟩ := actc2_bind e
  obtain ⟨b, eb, e⟩ := actc2_bind e
  obtain ⟨s3, e3, e⟩ := actc2_bind e
  obtain ⟨ct, ect, e⟩ := actc2_bind e
  obtain ⟨b1, eb1, e⟩ := actc2_bind e
  split at e
  · exact actc2_rr e hN
  rename_i hnb
  have e' := actc2_inj e
  rw [e']
  have hct : ct = L.curW s3 := actc2_of_ok (P := fun v => v = L.curW s3) (sched.cur_thread.spec (st := st) s3) ect
  have hne : t ≠ L.curW s3 := by
    intro he
    have := actc2_of_ok (tcb_eq.blk t ct) eb1
    exact hnb (by rw [this, decide_eq_true_eq, hct]; exact he)
  have hs1 := actc2_of_ok (sched.dequeue.schedAct (Sg := Sg) s t Q R h0 hSg ht hs) e1
  obtain ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, -, -⟩ := actc2_of_ok (sched.dequeue.sch (Sg := Sg) s t Q R h0 hB hSg ht) e1
  have b1k : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 := ⟨⟨Q1, R1, h1⟩, hB1, hX.fr f1, hS.fr f1, hSg.fr f1⟩
  have hw : obj.Tcb.set_domain st t s1 d ⦃ r => ∃ K : U64, K.val = 3432 ∧
      r = L.wr s1 (core.num.U64.wrapping_add t K) d ⦄ := by
    unfold obj.Tcb.set_domain layout.tcb.DOMAIN
    unfold layout.tcb.F
    step as ⟨K, hK⟩
    step*
    subst_vars
    exact ⟨_, by simp_all, rfl⟩
  obtain ⟨K, hK, e2'⟩ := actc2_of_ok hw e2
  have hs2 : SchedAct st s2 := by
    rw [e2']; exact hs1.ofKey (actc2_field h1 ht (by omega) (by omega) (by omega) (by omega))
  obtain ⟨⟨⟨Q2, R2, h2⟩, hB2, hX2, hS2, hSg2⟩, -⟩ := actc2_of_ok (obj.Tcb.set_domain.blk s1 t d b1k ht) e2
  have hb' := actc2_of_ok (sched.is_schedulable.spec' s2 t) eb
  split at e3
  · rename_i hbt
    obtain ⟨hrun, hbd, hrl, hrm⟩ := hb' hbt
    have hA2 : L.mem s2 (scA t) ∈ Ac := (hS2.act _ (hX2.2.2.bound t ht hbd).1).2 hrm
    obtain ⟨-, -, ec3, -⟩ := actc2_of_ok (sched.enqueue.sch (Sg := Sg) s2 t Q2 R2 h2 hB2 hSg2 ht (fun _ => hrl)
      (fun _ => hrun) (fun _ => hbd) (fun _ => hA2)) e3
    exact actc2_of_ok (sched.enqueue.schedAct (Sg := Sg) s2 t Q2 R2 h2 hSg2 ht hs2
      (fun hc => absurd (hc.symm.trans ec3.symm) hne)) e3
  · rw [actc2_inj e3]; exact hs2

/-! ## `yield_switches` -/

/-- **`yield_switches` keeps `SchedAct`** (premises of `schedcontext.yield_switches.blkY`, and `ct` is the current thread). -/
theorem schedcontext.yield_switches.schedAct (s : S) (sc ct : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hsc : sc ∈ Scs) (hct : ct ∈ T) (hi0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ ct)
    (hrun : Runnable (L.mem s (stA ct))) (hbd : L.mem s (scA ct) ≠ 0#u64) (hba : L.mem s (scA ct) ∈ Ac)
    (hr : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64) (hcur : ct = L.curW s) (hs : SchedAct st s) :
    schedcontext.yield_switches st s sc ct ⦃ r => SchedAct st r.2 ⦄ := by
  refine WP.spec_mono (actc2_and_ok (schedcontext.yield_switches.blkY s sc ct h hsc hct hi0 hne hrun hbd hba hr)) ?_
  rintro r ⟨⟨⟨⟨Q', R', h'⟩, -⟩, -⟩, e⟩
  have hN := h'.nodes _ h'.cur
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  unfold schedcontext.yield_switches at e
  obtain ⟨i, ei, e⟩ := actc2_bind e
  have ei' := actc2_of_ok (obj.Sc.tcb.spec (st := st) s sc) ei
  have hiT : i ∈ T := by rw [ei']; exact hX.2.2.yt.1 sc hsc hi0
  have hic : L.curW s ≠ i := by rw [← hcur, ei']; exact hne.symm
  have rq : ∀ s1 s2 : S, sched.dequeue st s i = ok s1 → sched.enqueue st s1 i = ok s2 → SchedAct st s2 := by
    intro s1 s2 e1 e2
    have hs1 := actc2_of_ok (sched.dequeue.schedAct (Sg := Sg) s i Q R h0 hSg hiT hs) e1
    obtain ⟨⟨⟨Q1, R1, h1⟩, -, f1⟩, -, ec1⟩ := actc2_of_ok (sched.dequeue.sch (Sg := Sg) s i Q R h0 hB hSg hiT) e1
    exact actc2_of_ok (sched.enqueue.schedAct (Sg := Sg) s1 i Q1 R1 h1 (hSg.fr f1) hiT hs1
      (fun hc => absurd (ec1.symm.trans hc) hic)) e2
  obtain ⟨b, -, e⟩ := actc2_bind e
  split at e
  swap
  · rw [actc2_inj e]; exact hs
  obtain ⟨i1, -, e⟩ := actc2_bind e
  obtain ⟨i2, -, e⟩ := actc2_bind e
  split at e
  · obtain ⟨s1, e1, e⟩ := actc2_bind e
    obtain ⟨s2, e2, e⟩ := actc2_bind e
    rw [actc2_inj e]; exact rq s1 s2 e1 e2
  obtain ⟨i3, -, e⟩ := actc2_bind e
  obtain ⟨i4, -, e⟩ := actc2_bind e
  split at e
  · obtain ⟨s1, e1, e⟩ := actc2_bind e
    obtain ⟨s2, e2, e⟩ := actc2_bind e
    rw [actc2_inj e]; exact rq s1 s2 e1 e2
  obtain ⟨s1, -, e⟩ := actc2_bind e
  obtain ⟨s2, -, e⟩ := actc2_bind e
  obtain ⟨s3, -, e⟩ := actc2_bind e
  obtain ⟨s4, -, e⟩ := actc2_bind e
  obtain ⟨s5, -, e⟩ := actc2_bind e
  obtain ⟨s6, e6, e⟩ := actc2_bind e
  rw [actc2_inj e] at hN ⊢
  exact actc2_rr e6 hN

/-! ## `unbind_tcb` -/

/-- **`unbind_tcb` keeps `SchedAct`** (premises of `schedcontext.unbind_tcb.blk`). -/
theorem schedcontext.unbind_tcb.schedAct (s : S) (sc : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hsc : sc ∈ Scs) (hsc0 : sc ≠ 0#u64) (hna : L.mem s (scTcbA sc) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA sc))
    (hidle : L.mem s (scTcbA sc) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA sc)) (hs : SchedAct st s) :
    schedcontext.unbind_tcb st s sc ⦃ s' => SchedAct st s' ⦄ := by
  refine WP.spec_mono (actc2_and_ok (schedcontext.unbind_tcb.blk s sc h hsc hsc0 hna hidle)) ?_
  rintro s' ⟨-, e⟩
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  unfold schedcontext.unbind_tcb at e
  obtain ⟨t, et, e⟩ := actc2_bind e
  have et' := actc2_of_ok (obj.Sc.tcb.spec (st := st) s sc) et
  obtain ⟨b, eb, e⟩ := actc2_bind e
  split at e
  · rw [actc2_inj e]; exact hs
  rename_i hb
  have ht0 : t ≠ 0#u64 := fun hz => hb (by rw [actc2_of_ok (obj.Tcb.is_null.spec t) eb, decide_eq_true_eq]; exact hz)
  have htT : t ∈ T := by rw [et']; exact hX.2.2.yt.1 sc hsc (by rw [← et']; exact ht0)
  obtain ⟨t1, -, e⟩ := actc2_bind e
  obtain ⟨b1, -, e⟩ := actc2_bind e
  obtain ⟨s1, e1, e⟩ := actc2_bind e
  have step1 : SchedAct st s1 ∧ (∃ Q1 R1, SchedQueuesInv st T Cs Ω H s1 Q1 R1) ∧ BoundInv st T Ac s1 ∧
      Fr st T Sg s s1 := by
    split at e1
    · obtain ⟨⟨hq, hB1, f1⟩, -⟩ := actc2_of_ok (sched.reschedule_required.sch (Sg := Sg) s Q R h0 hB hSg) e1
      exact ⟨actc2_of_ok (sched.reschedule_required.schedAct (Sg := Sg) s Q R h0 hB hSg) e1, hq, hB1, f1⟩
    · have e' := actc2_inj e1
      subst e'
      exact ⟨hs, ⟨Q, R, h0⟩, hB, Fr.refl _ _⟩
  obtain ⟨hs1, ⟨Q1, R1, h1⟩, hB1, f1⟩ := step1
  obtain ⟨s2, e2, e⟩ := actc2_bind e
  have hSg1 := hSg.fr f1
  have hs2 := actc2_of_ok (sched.dequeue.schedAct (Sg := Sg) s1 t Q1 R1 h1 hSg1 htT hs1) e2
  obtain ⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, -, -⟩ := actc2_of_ok (sched.dequeue.sch (Sg := Sg) s1 t Q1 R1 h1 hB1 hSg1 htT) e2
  obtain ⟨s3, e3, e⟩ := actc2_bind e
  have hSg2 := hSg1.fr f2
  have hs3 := actc2_of_ok (sched.release_remove.schedAct (Sg := Sg) s2 t Q2 R2 h2 hSg2 htT hs2) e3
  obtain ⟨⟨⟨Q3, R3, h3⟩, -, f3⟩, -⟩ := actc2_of_ok (sched.release_remove.sch (Sg := Sg) s2 t Q2 R2 h2 hB2 hSg2 htT) e3
  have hSg3 := hSg2.fr f3
  have hX3 := ((hX.fr f1).fr f2).fr f3
  obtain ⟨s4, e4, e⟩ := actc2_bind e
  have e4' := actc2_of_ok (obj.Tcb.set_sc.wr s3 t 0#u64) e4
  have e5' := actc2_of_ok (obj.Sc.set_tcb.wr s4 sc 0#u64) e
  have k4 : ActKey st s4 = ActKey st s3 := by
    rw [e4', scA_eq]; exact actc2_field h3 htT (by decide) (by decide) (by decide) (by decide)
  have hs4 : SchedAct st s4 := hs3.ofKey k4
  have ec4 : L.curW s4 = L.curW s3 := congrArg (fun k => k.2.1) k4
  have ksb4 : L.ksb s4 = L.ksb s3 := by rw [e4']; exact L.ksb_wr _ _ _
  have cpu4 : L.cpu s4 = L.cpu s3 := by rw [e4']; exact LawfulStore.cpu_wr _ _ _
  rw [e5']
  exact SchedAct.wrOut hs4 h3.tcbs (by rw [ec4]; exact h3.curT) (by rw [cpu4]; exact (h3.nodes _ h3.cur).ksb ksb4)
    (by rw [cpu4]; exact h3.cur) ((h3.omega _ (hSg3.sub _ (hX3.1.fixW sc hsc).1)).ksb ksb4)

end

end Fl4ProofsA64.P1
