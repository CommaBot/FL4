-- AArch64 port of Fl4Proofs.P1.QueueBudgetG (proofs/scratch/a64/port.py): the x86_64 text, re-checked
-- over Fl4CoreA64. Edits beyond the renaming are marked `-- a64:`.
/-
P1: the budget checks (`end_timeslice`, `charge_budget`, `check_budget`,
`mcs_preemption_point`) keep, besides `BXI`, any property `G` of the states
that `KW` steps keep, when their timeout faults keep it (`TmoKG`).  With
`G := XG` (QueueEntry) this is what the IRQ handler slots' typedness
(`EntryHyps.irqcap`, stated at `XG` states) needs after a preemption point
or a budget check.

Wave 33 (Rule R): `allGP` versions take `BudPrimG G` (the queue operations the checks run, and the narrow footprint `BudNW`)
instead of a `KW`-footprint closure `hGF`, and `end_timeslice`/`charge_budget` need `TmoKG` only when `cto = true` (a timeout
fault is raised only then).  The `allG` statements are unchanged: corollaries through `BudPrimG.ofFoot`.  Named premises: none.
-/
import Fl4ProofsA64.P1.QueueFootS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A} {Ac : Set U64}

/-- The timeout faults keep the invariants and `G` (from any state where
the invariants and `G` hold). -/
def TmoKG (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (T Cs Ω : Set U64)
    (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat) (Ac : Set U64) (G : S → Prop) : Prop :=
  ∀ (s : S) (a : A) (f : error.Fault) (Q : U64 → U64 → List U64) (R : U64 → List U64),
    SchedQueuesInv st T Cs Ω H s Q R → BoundInv st T Ac s → XInv st T Cs Ω Sg Rp Scs Nt Z s → SgOK st Ω Sg s →
    SCsOK st T Ω Sg Scs Z Ac s → G s →
    faults.handle_timeout st ar s a (L.curW s) f ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄

/-- The words a budget check writes outside the queue operations: the SC words, the current node's `CONSUMED` and
`REPROGRAM` words. -/
def BudNW (st : machine.Store S) [L : LawfulStore st] (Scs : Set U64) (Z : U64 → Nat) (s0 : S) (b : U64) : Prop :=
  ChgW st Scs Z s0 b ∨ b = L.nodeAt s0 (L.cpu s0) layout.node.REPROGRAM

/-- **What a property `G` of the states must keep for the budget checks (Rule R, `allGP`)**: the queue operations the
checks run (`append` of the current thread, `postpone` of its SC, `reschedule_required`), and the narrow footprint
`BudNW`.  For `G` kept by every `KW` step it is `BudPrimG.ofFoot`. -/
structure BudPrimG (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap)
    (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat) (Ac : Set U64) (G : S → Prop) : Prop where
  app : ∀ (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64), SchedQueuesInv st T Cs Ω H s Q R →
    SgOK st Ω Sg s → CurOK st T s → G s → sched.append st s (L.curW s) ⦃ s' => G s' ⦄
  post : ∀ (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64), SchedQueuesInv st T Cs Ω H s Q R →
    XInv st T Cs Ω Sg Rp Scs Nt Z s → SgOK st Ω Sg s → CurOK st T s → G s →
    sched.postpone st s (L.cscW s) ⦃ s' => G s' ⦄
  resched : ∀ (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64), SchedQueuesInv st T Cs Ω H s Q R →
    BoundInv st T Ac s → SgOK st Ω Sg s → G s → sched.reschedule_required st s ⦃ s' => G s' ⦄
  node : ∀ (s1 s2 : S) (Q : U64 → U64 → List U64) (R : U64 → List U64), SchedQueuesInv st T Cs Ω H s1 Q R →
    XInv st T Cs Ω Sg Rp Scs Nt Z s1 → G s1 → WritesIn st s1 s2 (BudNW st Scs Z s1) → G s2

/-- `postpone` of the current SC's thread: a `KW` footprint. -/
theorem end_suff.post_kw (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hc : CurOK st T s) :
    sched.postpone st s (L.cscW s) ⦃ s' => Foot st T Cs Sg Scs Z (EH H) s s' ⦄ := by
  have hcT : L.curW s ∈ T := h.curT
  obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
  rw [← hc.csc] at hSc htc hcore
  have hco : OutsideObjs st T Cs s (scCoreA (L.cscW s)) := h.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
  exact sched.postpone.kw s _ Q R h (by rw [htc]; exact hcT) (by rw [htc]; exact hc.rel) hco hcore

/-- `end_suff`'s footprint: `append` or `postpone`. -/
theorem end_suff.foot (hA : P0.ArchTotal ar) (s : S) (a : A) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hc : CurOK st T s) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a))
      ⦃ s' _ => Foot st T Cs Sg Scs Z (EH H) s s' ⦄ := by
  have hcT : L.curW s ∈ T := h.curT
  have P : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => Foot st T Cs Sg Scs Z (EH H) s s' ⦄ :=
    WP.spec_bind (end_suff.post_kw s Q R h hX hSg hc)
      fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  have Ap : (do let s1 ← sched.append st s (L.curW s); ok (s1, a)) ⦃ s' _ => Foot st T Cs Sg Scs Z (EH H) s s' ⦄ :=
    WP.spec_bind (sched.append.kw s _ h hcT) fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  step with sporadic.ready.spec as ⟨b⟩
  split
  · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
    split
    · exact Ap
    · exact P
  · exact P

/-- **A property `G` kept by `KW` steps satisfies `BudPrimG`.** -/
theorem BudPrimG.ofFoot {Ac : Set U64} {G : S → Prop}
    (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) :
    BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G where
  app s Q R h _ _ g := WP.spec_mono (sched.append.kw s _ h h.curT) fun _ f => hGF _ _ g f
  post s Q R h hX hSg hc g := WP.spec_mono (end_suff.post_kw s Q R h hX hSg hc) fun _ f => hGF _ _ g f
  resched s Q R h _ _ g := WP.spec_mono (sched.reschedule_required.kw (Sg := Sg) (Scs := Scs) (Z := Z) (Es := EH H) s h)
    fun _ f => hGF _ _ g f
  node s1 s2 Q R h _ g w := hGF _ _ g (Foot.of w fun b hb => by
    have hc := h.cur
    rcases hb with (⟨c, hc', hin⟩ | e) | e
    · exact kw_sc hc' hin
    · rw [e]; exact kw_node hc (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
    · rw [e]; exact kw_node hc (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]))

/-- `end_suff` keeps `G`, a property `KW` steps keep. -/
theorem end_suffGP (hA : P0.ArchTotal ar) (s : S) (a : A) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hc : CurOK st T s)
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a))
      ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ := by
  have P : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => G s' ⦄ :=
    WP.spec_bind (PG.post s Q R h hX hSg hc hG) fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  have Ap : (do let s1 ← sched.append st s (L.curW s); ok (s1, a)) ⦃ s' _ => G s' ⦄ :=
    WP.spec_bind (PG.app s Q R h hSg hc hG) fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
  have F : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ => G s' ⦄ := by
    step with sporadic.ready.spec as ⟨b⟩
    split
    · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
      split
      · exact Ap
      · exact P
    · exact P
  exact WP.spec_mono (WP.spec_and (end_suff hA s a Q R h hB hX hSg hS hc) F)
    fun r hr => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      exact hr

/-- seL4 `endTimeslice`. -/
theorem sched.end_timeslice.allGP (hA : P0.ArchTotal ar) (s : S) (a : A) (cto : Bool)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hc : CurOK st T s)
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s)
    (htmo : cto = true → TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ := by
  have E := end_suffGP hA s a Q R h hB hX hSg hS hc PG hG
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact P0.faults.valid_timeout_handler.p0 st s _ L.total
    · simp
  split
  · split
    · exact E
    · split
      · step with P0.obj.Sc.badge.p0 st _ s L.total as ⟨badge⟩
        exact htmo (by assumption) s a _ Q R h hB hX hSg hS hG
      · exact E
  · exact E

/-- seL4 `chargeBudget` keeps the invariants, when the current SC is the
current thread's (if it is schedulable), the current thread is not the
switch-to candidate, and timeout faults keep them. -/
theorem sched.charge_budget.allGP (hA : P0.ArchTotal ar) (s : S) (a : A) (used : U64) (cto : Bool)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s)
    (htmo : cto = true → TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ := by
  have hcS : L.cscW s ∈ Scs := hX.2.2.cur
  have hcT0 : L.curW s ∈ T := h.curT
  have hW : RefillsWF st s (L.cscW s) (Z (L.cscW s)) := hS.wf hcS hcA
  unfold sched.charge_budget
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  have e1 : sc = L.cscW s := sc_post
  subst e1
  step with sched.idle_sc.spec as ⟨s1⟩
  step with sc_ne.spec as ⟨b⟩
  -- the ring and the SC's `CONSUMED` word
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st s s2 (fun b => InRing (L.cscW s) (Z (L.cscW s)) b ∨
      b = core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) ∧ RefillsWF st s2 (L.cscW s) (Z (L.cscW s))) ?_ ?_
  · split
    · step with sporadic.is_round_robin.spec as ⟨b1⟩
      refine WP.spec_bind (Pₘ := fun s3 => RefillsWF st s3 (L.cscW s) (Z (L.cscW s)) ∧
          WritesIn st s s3 (InRing (L.cscW s) (Z (L.cscW s)))) ?_ ?_
      · split
        · step with obj.Sc.refill_head.spec as ⟨hi, hi_post⟩
          step with obj.Sc.refill_tail.spec as ⟨ti, ti_post⟩
          step with sporadic.get.spec as ⟨hh, hh_post⟩
          step with sporadic.get.spec as ⟨tt, tt_post⟩
          step as ⟨i, _⟩
          step with sporadic.put.spec as ⟨s4, s4_post⟩
          subst hi_post ti_post s4_post
          have h4 := hW.putS (r := { hh with amount := i }) hW.head_lt
          have w4 := hW.frame_putS (r := { hh with amount := i }) hW.head_lt
          obtain ⟨h8, -, -⟩ := hW.bounds
          have hfit : (L.cscW s).val + 96 + 16 * (L.rhead s (L.cscW s)).val + 16 ≤ 2 ^ 64 := by
            have := hW.bounds.2.2; have := hW.inside; have := hW.head_lt; have := hW.le_abs
            have := absMax_lt (Z (L.cscW s)); obtain ⟨-, hm, -⟩ := hW.bounds; omega
          have htl : (L.rtail s (L.cscW s)).val < (L.rmax (L.putS s (L.cscW s) (L.rhead s (L.cscW s))
              { hh with amount := i }) (L.cscW s)).val := by
            rw [rmax_putS h8 hfit]; exact hW.tail_lt
          step with sporadic.put.spec as ⟨s5, s5_post⟩
          subst s5_post
          exact ⟨h4.putS htl, w4.trans1 (h4.frame_putS htl)⟩
        · exact WP.spec_mono (WP.spec_and (sporadic.budget_check.wf hA a used hW rfl)
            (sporadic.budget_check.fr hA a used hW rfl)) fun s3 hh3 => hh3
      · rintro s3 ⟨h3, w3⟩
        step with obj.Sc.consumed.spec as ⟨ci⟩
        step as ⟨total, _⟩
        step with obj.Sc.set_consumed.spec as ⟨s4, s4_post⟩
        subst s4_post
        have hal : Aligned (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) := by
          obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
          obtain ⟨h8, -, -⟩ := sc_lo hP hz
          unfold Aligned; rw [sc_word_val hP hz (by simp [layout.sc.CONSUMED])]; simp [layout.sc.CONSUMED]; omega
        exact ⟨(w3.trans (writesIn_wr hal)).mono fun b hb => by
          rcases hb with hb | hb
          · exact Or.inl hb
          · exact Or.inr hb, h3.wr_cons⟩
    · simp only [WP.spec_ok]; exact ⟨WritesIn.refl _ _, hW⟩
  rintro s2 ⟨w2, wf2⟩
  have hS2 := SCsOK.ringc h hS hX hcS w2 wf2
  obtain ⟨h2, hB2, hX2, hSg2, ea2, ec2, ecs2, f2⟩ := ring_bx h hB hX hSg hcS w2
  -- the node's `CONSUMED`
  step with sched.set_consumed.spec as ⟨s3, s3_post⟩
  rw [show L.nodeA s2 layout.node.CONSUMED = L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED from rfl] at s3_post
  obtain ⟨h3, hB3, hX3, hSg3, ea3, ec3, ecs3, f3⟩ := node_bx (o := layout.node.CONSUMED) (v := 0#u64) h2 hB2 hX2 hSg2
    (by simp [layout.node.CONSUMED, LowFree]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have hS3 : SCsOK st T Ω Sg Scs Z Ac (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) := by
    have hN2 := h2.nodes _ h2.cur
    obtain ⟨-, hc⟩ := objs_omega hX2.1 hS2.sub
    have hco : (layout.node.CONSUMED).val = 40 := by simp [layout.node.CONSUMED]
    refine SCsOK.wr h2 hS2 hX2 (nodeAt_aligned hN2 (by rw [hco]; omega) (by rw [hco])) (fun y hy => ?_) ?_
      (fun c hc' => ?_) (fun c hc' => out_ne_node (h2.omega _ (spor_omega hX2.1 hc')) h2.cur hN2 (by rw [hco]; omega))
      (fun c hc' e => absurd e (out_ne_node (h2.omega _ (hS2.sub _ (hX2.1.repW c hc'))) h2.cur hN2 (by rw [hco]; omega)))
    · rw [scA_eq]; exact fun e => node_ne_field hN2 (by rw [hco]; omega) hy (h2.tcbs y hy) (by simp)
        (UScalar.eq_of_val_eq e)
    · intro e
      simp only [LawfulStore.nodeA] at e
      rw [nodeAt_val hN2 (by rw [hco]; omega), nodeAt_val hN2 (by simp [layout.node.CUR_SC]), hco] at e
      simp [layout.node.CUR_SC] at e
    · obtain ⟨-, -, c3, c4, c5⟩ := hc c hc'
      exact ⟨out_ne_node (h2.omega _ c3) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c4) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c5) h2.cur hN2 (by rw [hco]; omega)⟩
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3
  have W3 : WritesIn st s s3 (ChgW st Scs Z s) := by
    obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
    obtain ⟨-, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hN2 := h2.nodes _ h2.cur
    have wn : WritesIn st s2 s3 (fun b => b = L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) := by
      rw [s3_post]; exact writesIn_wr (nodeAt_aligned hN2 (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
    refine (w2.trans wn).mono fun b hb => ?_
    rcases hb with (hh | rfl) | rfl
    · exact Or.inl ⟨_, hcS, hh.inSC⟩
    · exact Or.inl ⟨_, hcS, by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
    · exact Or.inr (by rw [nodeAt_of_ksb w2.1, w2.2.1])
  have G3 : G s3 := PG.node _ _ Q R h hX hG (W3.mono fun b hb => Or.inl hb)
  have K3 : CurK st s s3 := CurK.of h.tcbs hcT0 (ec3.trans ec2) ((f3 _ hcT0).1.trans (f2 _ hcT0).1)
    (Or.inl (ea3.trans ea2))
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have hcT : L.curW s ∈ T := h.curT
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec3, ec2, (f3 _ hcT).1, (f2 _ hcT).1]
    have hc : CurOK st T s3 := ⟨hrun, hbd, hrl, by
      rw [ecs3, ecs2, esc]; exact hcsc (by rw [← esc]; exact hbd), by rw [ea3, ea2, ec3, ec2]; exact hna, hrm⟩
    refine WP.spec_bind (sched.end_timeslice.allGP hA s3 a cto Q R h3 hB3 hX3 hSg3 hS3 hc PG G3 htmo) ?_
    rintro ⟨s4, a1⟩ ⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hSg4, hS4⟩, g4⟩
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (PG.resched s4 Q4 R4 h4 hB4 hSg4 g4)) ?_
    rintro s5 ⟨⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, ea5, ec5, -⟩, g5⟩
    refine WP.spec_bind (WP.spec_and (sched.set_reprogram.sch s5 Q5 R5 h5 hB5 (hSg4.fr f5))
      (sched.set_reprogram.spec s5)) ?_
    rintro s6 ⟨⟨⟨h6, hB6, f6⟩, ea6, ec6⟩, e6⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have g6 : G s6 := by
      rw [e6]
      exact PG.node _ _ Q5 R5 h5 (hX4.fr f5) g5 ((writesIn_wr (nodeAt_aligned (h5.nodes _ h5.cur) (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM]))).mono fun b hb => Or.inr hb)
    exact ⟨⟨⟨Q5, R5, h6⟩, hB6, (hX4.fr f5).fr f6, (hSg4.fr f5).fr f6, (hS4.fr f5).fr f6⟩, g6⟩
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨⟨⟨Q, R, h3⟩, hB3, hX3, hSg3, hS3⟩, G3⟩

/-- seL4 `checkBudget`. -/
theorem sched.check_budget.allGP (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.check_budget st ar s a ⦃ r s' _ => (BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s') ∧ (r = true → s' = s) ⦄ := by
  unfold sched.check_budget
  step with sched.cur_sc.spec as ⟨sc⟩
  step with sched.consumed.spec as ⟨c⟩
  step with sporadic.sufficient.ok (st := st) hA as ⟨b⟩
  split
  · unfold sched.is_cur_domain_expired
    simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
    have hnd : ¬ ((1#u64) > (1#u64)) := by simp
    simp only [hnd, ↓reduceIte, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    have hb : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s := ⟨⟨Q, R, h⟩, hB, hX, hSg, hS⟩
    first
      | exact ⟨hb, hG, fun _ => trivial⟩
      | exact ⟨⟨hb, hG⟩, fun _ => trivial⟩
      | exact ⟨⟨hb, hG⟩, fun _ => rfl⟩
      | exact ⟨hb, hG, fun _ => rfl⟩
      | exact ⟨hb, hG⟩
  · refine WP.spec_bind (sched.charge_budget.allGP hA s a c true Q R h hB hX hSg hS hcsc hna hcA PG hG (fun _ => htmo)) ?_
    rintro ⟨s1, a1⟩ h1
    try simp only [WP.uncurry'_pair] at h1
    obtain ⟨hb1, g1⟩ := h1
    refine (WP.spec_ok _).2 ?_
    try simp only [WP.uncurry'_pair]
    first
      | exact ⟨⟨hb1, g1⟩, fun e => absurd e (by simp)⟩
      | exact ⟨hb1, g1, fun e => absurd e (by simp)⟩
      | exact ⟨hb1, g1⟩

/-- seL4 `mcsPreemptionPoint`.  The current SC is charged only when it is
active: either the current thread is schedulable and runs on it (or it is
active anyway), or `sc_active` was checked.  `hcur` is what holds inside a
kernel entry: the current SC is active, or the current thread has no other
SC than it (it may have lost its SC, e.g. after the SC was deleted). -/
theorem syscall.mcs_preemption_point.allGP (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s)
    (hcur : L.cscW s ∈ Ac ∨ L.mem s (scA (L.curW s)) = L.cscW s ∨ L.mem s (scA (L.curW s)) = 0#u64)
    {G : S → Prop} (PG : BudPrimG st T Cs Ω H Sg Rp Scs Nt Z Ac G) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    syscall.mcs_preemption_point st ar s a ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ := by
  unfold syscall.mcs_preemption_point
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have ect : ct = L.curW s := ct_post
  subst ect
  step with sched.is_schedulable.spec' as ⟨b, eb⟩
  split
  · rename_i hb
    obtain ⟨-, hbd, -, hrm⟩ := eb hb
    have hcA : L.cscW s ∈ Ac := by
      rcases hcur with e | e | e
      · exact e
      · rw [← e]; exact (hS.act _ (hX.2.2.bound _ h.curT hbd).1).2 hrm
      · exact absurd e hbd
    refine WP.spec_bind (sched.check_budget.allGP hA s a Q R h hB hX hSg hS hcsc hna hcA PG hG htmo) ?_
    rintro ⟨r, s1, a1⟩ h1
    exact (WP.spec_ok _).2 h1.1
  · step with sched.cur_sc.spec as ⟨c, ec⟩
    step with sporadic.sc_active.val as ⟨b1, eb1⟩
    split
    · rename_i hb1
      have hcA : L.cscW s ∈ Ac := (hS.act _ hX.2.2.cur).2 (by
        have := eb1 hb1; rwa [ec] at this)
      step with sched.consumed.spec as ⟨u⟩
      exact sched.charge_budget.allGP hA s a u false Q R h hB hX hSg hS hcsc hna hcA PG hG (fun h => absurd h (by simp))
    · step with LawfulStore.cur_cpu_spec as ⟨cpu, cpu_post⟩
      subst cpu_post
      step with obj.node_set.spec as ⟨s2, e2⟩
      subst e2
      exact ⟨consumed0_bxi h hB hX hSg hS, PG.node _ _ Q R h hX hG ((writesIn_wr (nodeAt_aligned (h.nodes _ h.cur)
        (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))).mono fun b hb => Or.inl (Or.inr hb))⟩

/-- `end_suff` keeps `G`, a property `KW` steps keep. -/
theorem end_suffG (hA : P0.ArchTotal ar) (s : S) (a : A) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hc : CurOK st T s)
    {G : S → Prop} (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) (hG : G s) :
    (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a))
      ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ :=
  end_suffGP hA s a Q R h hB hX hSg hS hc (BudPrimG.ofFoot hGF) hG

/-- seL4 `endTimeslice`. -/
theorem sched.end_timeslice.allG (hA : P0.ArchTotal ar) (s : S) (a : A) (cto : Bool)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hc : CurOK st T s)
    {G : S → Prop} (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ :=
  sched.end_timeslice.allGP hA s a cto Q R h hB hX hSg hS hc (BudPrimG.ofFoot hGF) hG (fun _ => htmo)

/-- seL4 `chargeBudget` keeps the invariants, when the current SC is the
current thread's (if it is schedulable), the current thread is not the
switch-to candidate, and timeout faults keep them. -/
theorem sched.charge_budget.allG (hA : P0.ArchTotal ar) (s : S) (a : A) (used : U64) (cto : Bool)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {G : S → Prop} (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ :=
  sched.charge_budget.allGP hA s a used cto Q R h hB hX hSg hS hcsc hna hcA (BudPrimG.ofFoot hGF) hG (fun _ => htmo)

/-- seL4 `checkBudget`. -/
theorem sched.check_budget.allG (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {G : S → Prop} (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    sched.check_budget st ar s a ⦃ r s' _ => (BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s') ∧ (r = true → s' = s) ⦄ :=
  sched.check_budget.allGP hA s a Q R h hB hX hSg hS hcsc hna hcA (BudPrimG.ofFoot hGF) hG htmo

/-- seL4 `mcsPreemptionPoint`.  The current SC is charged only when it is
active: either the current thread is schedulable and runs on it (or it is
active anyway), or `sc_active` was checked.  `hcur` is what holds inside a
kernel entry: the current SC is active, or the current thread has no other
SC than it (it may have lost its SC, e.g. after the SC was deleted). -/
theorem syscall.mcs_preemption_point.allG (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hSg : SgOK st Ω Sg s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s)
    (hcur : L.cscW s ∈ Ac ∨ L.mem s (scA (L.curW s)) = L.cscW s ∨ L.mem s (scA (L.curW s)) = 0#u64)
    {G : S → Prop} (hGF : ∀ s1 s2 : S, G s1 → Foot st T Cs Sg Scs Z (EH H) s1 s2 → G s2) (hG : G s)
    (htmo : TmoKG st ar T Cs Ω H Sg Rp Scs Nt Z Ac G) :
    syscall.mcs_preemption_point st ar s a ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ G s' ⦄ :=
  syscall.mcs_preemption_point.allGP hA s a Q R h hB hX hSg hS hcsc hna hcur (BudPrimG.ofFoot hGF) hG htmo

end

end Fl4ProofsA64.P1
