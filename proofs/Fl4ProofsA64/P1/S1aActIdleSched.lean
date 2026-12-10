import Fl4ProofsA64.P1.S1aActIdlePrim3
import Fl4ProofsA64.P1.QueueSchedule

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` through `sched::schedule`** (fifth leaf of the idle invariant's price; the analogue of `S1aActSched` /
`S1aActSw` for `SchedAct`), over `sched.schedule.midG` (QueueSchedule, Wave 32: the dispatch's link from the state after `awaken` to the state it starts from).

* **`obj.ks_set.idleInv`**, **`sched.set_reprogram.idleInv`**, **`sched.next_domain.idleInv`**: the writes of `next_domain` are words of `Ω` / the current node's
  `REPROGRAM` word (`IdleInv.wrOut`, `wrNode`).
* **`sched.choose_thread.idleInv0`**, **`sched.schedule_choose_new_thread.idleInv0`**: the head of the best ready queue is not the idle thread (its `Q_QUEUED` bit is clear,
  the queue members' are set), or the idle thread becomes current; the result keeps `IdleInv0` (`IdleCsc` is for `switch_sched_context`).
* **`cand_choose.idleInv0`**: the switch-to candidate (runnable, hence not idle) is appended / enqueued, the action becomes `CHOOSE_NEW`, then a thread is chosen.
* **`sched.schedule.idleInv`**: `schedule` keeps `IdleInv`, from `IdleInv` at its start and the `awaken` hook `hawk` (`IdleInv s → awaken ⦃ IdleInv ⦄`: `timer::fire` needs
  "the idle thread is in no timer tree", not stated by the chain; the rest of `awaken` releases queue heads, not idle by the `Q_RELEASE` bit). The exit's `IdleCsc` is
  `midG`'s `cscW = scA cur`; `IdleInv0` through the tail is `IdleInv0.free` over `SchedMidE`'s closure.

Premises: `hfire` (as `sched.schedule.mid`), [S] `hawk`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **`ks_set` keeps `IdleInv`** (a word of `Ω` below the nodes). -/
theorem obj.ks_set.idleInv (s : S) (o v : U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s)
    (ho : o.val < 223488) (h8 : o.val % 8 = 0) (hI : IdleInv st s) : obj.ks_set st s o v ⦃ s' => IdleInv st s' ⦄ :=
  WP.spec_mono (obj.ks_set.spec s o v) fun s' e => by
    subst e
    exact IdleInv.wrOut h.tcbs (h.nodes _ h.cur) h.cur h.idleT hI (h.omega _ (hS.ksΩ o ho h8))

/-- **`set_reprogram` keeps `IdleInv`.** -/
theorem sched.set_reprogram.idleInv (s : S) (h : SchedQueuesInv st T Cs Ω H s Q R) (hI : IdleInv st s) :
    sched.set_reprogram st s ⦃ s' => IdleInv st s' ⦄ :=
  WP.spec_mono (sched.set_reprogram.spec s) fun s' e => by
    subst e
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    exact IdleInv.wrNode h.tcbs (h.nodes _ h.cur) (h.nodes _ h.cur) h.idleT hI (by rw [rp]; omega) (by rw [rp])
      (fun _ => by rw [rp]; omega)

/-- **`next_domain` keeps `IdleInv`** (`next_domain.sch` with the idle invariant beside it). -/
theorem sched.next_domain.idleInv (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (hI : IdleInv st s) :
    sched.next_domain st s ⦃ s' => Post st T Cs Ω H Sg Ac s s' ∧ IdleInv st s' ⦄ := by
  have : P0.StoreTotal st := L.total
  unfold sched.next_domain
  step with obj.ks_get.spec as ⟨i, _⟩
  step as ⟨idx, _⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun idx1 _ => ?_
  refine WP.spec_bind (WP.spec_and (ks_set.sch s Q R h hB hS (o := layout.ks.DOM_SCHED_IDX) (v := idx1)
    (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX]))
    (obj.ks_set.idleInv s _ _ h hS (by simp [layout.ks.DOM_SCHED_IDX]) (by simp [layout.ks.DOM_SCHED_IDX]) hI)) ?_
  rintro s1 ⟨⟨⟨h1, hB1, f1⟩, -, -⟩, hI1⟩
  refine WP.spec_bind (WP.spec_and (sched.set_reprogram.sch s1 Q R h1 hB1 (hS.fr f1))
    (sched.set_reprogram.idleInv s1 h1 hI1)) ?_
  rintro s2 ⟨⟨⟨h2, hB2, f2⟩, -, -⟩, hI2⟩
  refine WP.spec_bind (WP.spec_and (ks_set.sch s2 Q R h2 hB2 ((hS.fr f1).fr f2) (o := layout.ks.WORK_UNITS) (v := 0#u64)
    (by simp [layout.ks.WORK_UNITS]) (by simp [layout.ks.WORK_UNITS]))
    (obj.ks_set.idleInv s2 _ _ h2 ((hS.fr f1).fr f2) (by simp [layout.ks.WORK_UNITS]) (by simp [layout.ks.WORK_UNITS]) hI2)) ?_
  rintro s3 ⟨⟨⟨h3, hB3, f3⟩, -, -⟩, hI3⟩
  have hS3 := ((hS.fr f1).fr f2).fr f3
  step with sched.dom_sched_domain.spec as ⟨d⟩
  step with sched.dom_sched_duration.spec as ⟨t⟩
  refine WP.spec_bind (WP.spec_and (ks_set.sch s3 Q R h3 hB3 hS3 (o := layout.ks.CUR_DOMAIN) (v := d)
    (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]))
    (obj.ks_set.idleInv s3 _ _ h3 hS3 (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]) hI3)) ?_
  rintro s4 ⟨⟨⟨h4, hB4, f4⟩, -, -⟩, hI4⟩
  refine WP.spec_mono (WP.spec_and (ks_set.sch s4 Q R h4 hB4 (hS3.fr f4) (o := layout.ks.DOMAIN_TIME) (v := t)
    (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
    (obj.ks_set.idleInv s4 _ _ h4 (hS3.fr f4) (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]) hI4)) ?_
  rintro s5 ⟨⟨⟨h5, hB5, f5⟩, -, -⟩, hI5⟩
  exact ⟨⟨⟨Q, R, h5⟩, hB5, f1.trans (f2.trans (f3.trans (f4.trans f5)))⟩, hI5⟩

/-- **`choose_thread` keeps `IdleInv0`** (module docstring). -/
theorem sched.choose_thread.idleInv0 (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (hI : IdleInv st s) :
    sched.choose_thread st ar s a ⦃ s' _ => IdleInv0 st s' ⦄ := by
  unfold sched.choose_thread
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with LawfulStore.cur_cpu_spec as ⟨cpu, cpu_post⟩
  subst cpu_post
  unfold sched.bitmap_dom
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with l1_off_zero as ⟨i1, i1_post⟩
  subst i1_post
  step with obj.node_get.spec as ⟨i2, i2_post⟩
  split
  · have hne : L.l1W s (L.cpu s) ≠ 0#u64 := by
      rw [show L.l1W s (L.cpu s) = i2 from i2_post.symm]; simpa using ‹(i2 != 0#u64) = true›
    refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (h.nodes _ h.cur) (h.ready _ h.cur).2 hne) ?_
    rintro p ⟨hp, hpne, -⟩
    step with sched.rq_head_off.spec as ⟨off, off_post, off_post1⟩
    step with sched.q_get.spec as ⟨q, q_post⟩
    have hq : q = L.rqQ s (L.cpu s) p := by rw [q_post, off_post1, off_post]; rfl
    have hrel := (h.ready _ h.cur).1.rel p hp
    have hmem : q.head ∈ Q (L.cpu s) p := by rw [hq, hrel.head]; exact headD_mem hpne _
    have htT : q.head ∈ T := hrel.mem _ hmem
    have hqq : (L.mem s (inqA q.head) &&& sched.Q_QUEUED) ≠ 0#u64 := by
      obtain ⟨e1, e2⟩ := h.inQ _ h.cur p hp _ hmem
      exact (h.queued _ htT).2 (by rw [e1, e2]; exact hmem)
    have hne' : L.idleW s ≠ q.head := fun e => by
      have := hI.1.2.1
      rw [e] at this
      exact hqq this
    exact sched.switch_to_thread.idleInv0 hA s a q.head Q R h hB hS htT hI hne'
  · unfold sched.switch_to_idle_thread
    step with sched.idle_thread.spec' as ⟨idle, idle_post⟩
    refine WP.spec_bind (set_kernel_vm_root_same (st := st) hA s a) ?_
    rintro ⟨s1, a1⟩ e
    simp only [WP.uncurry'_pair] at e
    subst s1
    refine WP.spec_bind (sched.set_cur_thread.spec s idle) ?_
    rintro s2 e2
    simp only [WP.spec_ok, WP.uncurry'_pair]
    subst e2
    exact IdleInv0.wrCur h.tcbs (h.nodes _ h.cur) h.idleT hI.1

/-- **`schedule_choose_new_thread` keeps `IdleInv0`.** -/
theorem sched.schedule_choose_new_thread.idleInv0 {Scs : Set U64} {Z : U64 → Nat} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hI : IdleInv st s) :
    sched.schedule_choose_new_thread st ar s a ⦃ s' _ => IdleInv0 st s' ⦄ := by
  unfold sched.schedule_choose_new_thread
  step with sched.domain_time.spec as ⟨i⟩
  refine WP.spec_bind (Pₘ := fun s1 => Post st T Cs Ω H Sg Ac s s1 ∧ IdleInv st s1) ?_ ?_
  · split
    · exact WP.spec_mono (sched.next_domain.idleInv s Q R h hB hS.sg hI) fun s1 h1 => h1
    · exact (WP.spec_ok _).2 ⟨⟨⟨Q, R, h⟩, hB, Fr.refl _ _⟩, hI⟩
  rintro s1 ⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, hI1⟩
  exact sched.choose_thread.idleInv0 hA s1 a Q1 R1 h1 hB1 (hS.fr f1).sg hI1

/-- **A write of a word of a node other than the idle-thread word keeps `IdleInv0`.** -/
theorem IdleInv0.wrNode {s : S} {c v off : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hNc : NodePlaced st T s c)
    (hidT : L.idleW s ∈ T) (hI : IdleInv0 st s) (hlt : off.val < 4288) (h8 : off.val % 8 = 0)
    (hoff : c = L.cpu s → off.val ≠ 8) : IdleInv0 st (L.wr s (L.nodeAt s c off) v) := by
  have w := writesIn_wr (st := st) (s := s) (v := v) (nodeAt_aligned hNc hlt h8)
  exact hI.ofKey (IdleKey0.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8]))
    (fun e => nodeAt_ne_gen hN hNc (by rw [idle8]; omega) hlt (fun hc => by rw [idle8]; have := hoff hc.symm; omega) e)
    (by rw [stA_eq]; exact field_aligned (hT _ hidT) (by simp) (by simp))
    (fun e => node_ne_field hNc hlt hidT (hT _ hidT) (K := 3328#u64) (by simp) (by rw [stA_eq] at e; exact e.symm))
    (field_aligned (hT _ hidT) (K := 3592#u64) (by simp) (by simp))
    (fun e => node_ne_field hNc hlt hidT (hT _ hidT) (K := 3592#u64) (by simp) e.symm))

/-- **`set_action` keeps `IdleInv0`.** -/
theorem sched.set_action.idleInv0 (s : S) (v : U64) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hidT : L.idleW s ∈ T)
    (hI : IdleInv0 st s) : sched.set_action st s v ⦃ s' => IdleInv0 st s' ⦄ :=
  WP.spec_mono (sched.set_action.spec s v) fun s' e => by
    subst e
    exact IdleInv0.wrNode hT hN hN hidT hI (by rw [act_val]; omega) (by rw [act_val]) (fun _ => by rw [act_val]; omega)

/-- **`cand_choose` keeps `IdleInv0`**: the candidate is runnable, hence not the idle thread. -/
theorem cand_choose.idleInv0 {Scs : Set U64} {Z : U64 → Nat} (hA : P0.ArchTotal ar) (s : S) (a : A) (act : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hact : L.actionW s = act) (hT : act ∈ T) (hI : IdleInv st s) (app : Bool) :
    (do
      let s5 ← if app then sched.append st s act else sched.enqueue st s act
      let s6 ← sched.set_action st s5 sched.ACTION_CHOOSE_NEW
      sched.schedule_choose_new_thread st ar s6 a) ⦃ s' _ => IdleInv0 st s' ⦄ := by
  have hok := h.actOK (hact ▸ hT)
  rw [hact] at hok
  have hr : (L.mem s (inqA act) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hc
    exact hok.2 _ (h.aff act hT) ((h.released act hT).1 hc)
  have hbd : L.mem s (scA act) ≠ 0#u64 := by have := hB.act (hact ▸ hT); rw [hact] at this; exact this
  have hne : L.idleW s ≠ act := fun e => hI.1.1 (e ▸ hok.1)
  refine WP.spec_bind (Pₘ := fun s5 => Post st T Cs Ω H Sg Ac s s5 ∧ IdleInv st s5) ?_ ?_
  · split
    · exact WP.spec_mono (WP.spec_and (sched.append.sch s act Q R h hB hS.sg hT (fun _ => hr) (fun _ => hok.1) (fun _ => hbd)
        (fun _ => by have := hB.actA (hact ▸ hT); rwa [hact] at this)) (sched.append.idleInv s act Q R h hS.sg hT hI hne))
        fun s5 h5 => ⟨h5.1.1, h5.2⟩
    · exact WP.spec_mono (WP.spec_and (sched.enqueue.sch s act Q R h hB hS.sg hT (fun _ => hr) (fun _ => hok.1) (fun _ => hbd)
        (fun _ => by have := hB.actA (hact ▸ hT); rwa [hact] at this)) (sched.enqueue.idleInv s act Q R h hS.sg hT hI hne))
        fun s5 h5 => ⟨h5.1.1, h5.2⟩
  rintro s5 ⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, hI5⟩
  rw [choose_val]
  refine WP.spec_bind (WP.spec_and (sched.set_action.sch s5 1#u64 Q5 R5 h5 hB5 (hS.fr f5).sg (Or.inr (Or.inl rfl))
    (fun hT => absurd hT (one_notT h)) (fun hT => absurd hT (one_notT h)) (fun e => by simp at e)
    (fun hT => absurd hT (one_notT h))) (sched.set_action.idleInv s5 _ h5.tcbs (h5.nodes _ h5.cur) h5.idleT hI5)) ?_
  rintro s6 ⟨⟨⟨⟨Q6, R6, h6⟩, hB6, f6⟩, -, -, -⟩, hI6⟩
  exact sched.schedule_choose_new_thread.idleInv0 hA s6 a Q6 R6 h6 hB6 ((hS.fr f5).fr f6) hI6

/-- **`schedule` keeps `IdleInv`** (module docstring). -/
theorem sched.schedule.idleInv {Rp Scs Nt : Set U64} {Z : U64 → Nat} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ⦄)
    (hI : IdleInv st s) (hawk : IdleInv st s → sched.awaken st ar s a ⦃ s' _ => IdleInv st s' ⦄) :
    sched.schedule st ar s a ⦃ s' _ => IdleInv st s' ⦄ := by
  have hgood : sched.awaken st ar s a ⦃ r => Good st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ⦄ := by
    unfold sched.awaken
    refine WP.spec_bind hfire ?_
    rintro ⟨s1, a1⟩ ⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (sched.awaken_loop.sch s1 _ Q1 R1 h1 hB1 hS1.sg) ?_
    rintro s2 ⟨P2, -⟩
    exact (WP.spec_ok _).2 (P2.good hS1 hX1)
  refine WP.spec_mono (sched.schedule.midG hA s a Q R h hB hS hX hfire) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨-, -, -, -, -, -, hcs, ⟨s1, a1, ⟨s3, a2⟩, s4, Q3, R3, haw, hdisp, h3, hsa4, htail⟩, -⟩ := hr
  have hI1 : IdleInv st s1 := by
    have h1 := hawk hI
    rw [haw] at h1
    simpa only [WP.spec_ok, WP.uncurry'_pair] using h1
  have hG1 := hgood
  rw [haw] at hG1
  obtain ⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩ : Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 := by
    simpa only [WP.spec_ok, WP.uncurry'_pair] using hG1
  have key : ∀ {m : Result (S × A)}, m ⦃ r => IdleInv0 st r.1 ⦄ → m = ok (s3, a2) → IdleInv0 st s3 := by
    intro m hm e
    rw [e] at hm
    simpa only [WP.spec_ok] using hm
  have hI3 : IdleInv0 st s3 := by
    rcases hdisp with ⟨e0, e⟩ | ⟨s4', Q4, R4, h4, hB4, hS4, lk, hr4⟩
    · cases e
      exact hI1.1
    · have hI4 : IdleInv st s4' := by
        rcases lk with rfl | ⟨hrun, he⟩
        · exact hI1
        · have hne : L.idleW s1 ≠ L.curW s1 := fun e => hI1.1.1 (e ▸ hrun)
          have h5 := sched.enqueue.idleInv s1 (L.curW s1) Q1 R1 h1 hS1.sg h1.curT hI1 hne
          rw [he] at h5
          simpa only [WP.spec_ok] using h5
      rcases hr4 with e | ⟨hT, ⟨app, e⟩ | e⟩
      · exact key (WP.spec_mono (sched.schedule_choose_new_thread.idleInv0 hA s4' a1 Q4 R4 h4 hB4 hS4 hI4)
          fun r hr => by obtain ⟨x, y⟩ := r; exact hr) e
      · exact key (WP.spec_mono (cand_choose.idleInv0 hA s4' a1 _ Q4 R4 h4 hB4 hS4 rfl hT hI4 app)
          fun r hr => by obtain ⟨x, y⟩ := r; exact hr) e
      · have hne : L.idleW s4' ≠ L.actionW s4' := fun e' => hI4.1.1 (by rw [e']; exact (h4.actOK hT).1)
        exact key (WP.spec_mono (sched.switch_to_thread.idleInv0 hA s4' a1 _ Q4 R4 h4 hB4 hS4.sg hT hI4 hne)
          fun r hr => by obtain ⟨x, y⟩ := r; exact hr) e
  have hI4 : IdleInv0 st s4 := by
    have h5 := sched.set_action.idleInv0 s3 0#u64 h3.tcbs (h3.nodes _ h3.cur) h3.idleT hI3
    rw [hsa4] at h5
    simpa only [WP.spec_ok] using h5
  refine ⟨htail (IdleInv0 st) (fun x y Q' R' hq w p => IdleInv0.free hq w p) hI4, fun hid => ?_⟩
  rw [hid]
  exact hcs

end

end Fl4ProofsA64.P1
