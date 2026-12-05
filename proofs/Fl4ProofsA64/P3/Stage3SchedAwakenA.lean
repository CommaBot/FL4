/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **the release-walk footprint**. `awaken_loop_stepA` is a sibling of
`awaken_loop_refinesA` (`P3/ScAwakenA`, statement unchanged) that also exports `MFrA Z m s s' σ τ` (the walk writes only the
MCS words: `release_remove` and `possible_switch_to` are `MFrA` / `SWrA` steps, chained by `MFrA.trans`) and the spec frame
`awaken_presA` (`P3/SpecFrameSchedA`).

No premise; new module.
-/
import Fl4ProofsA64.P3.ScAwakenA
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

set_option maxHeartbeats 600000 in
/-- The concrete release walk drains exactly the ready prefix. Its
strict fuel margin follows from placement and the queue's distinct
non-sentinel TCB addresses. -/
theorem awaken_loop_stepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (idle : IdleThreadsA m σ) :
    sched.awaken_loop st s layout.WALK_FUEL ⦃ s' => ∃ τ Q' R',
      awaken (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) {Z with Q := Q', R := R'} m κ s' τ ∧
      τ.kheap = σ.kheap ∧ (∀ t ∈ τ.releaseQueue, t ∈ σ.releaseQueue) ∧
      MFrA (st := st) Z m s s' σ τ ⦄ := by
  unfold sched.awaken_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val) (inv := fun x => ∃ ρ Q R,
    YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ x.1 ρ ∧
    ρ.releaseQueue.length < x.2.val ∧ awaken (Z := Unit) σ = awaken (Z := Unit) ρ ∧
    ρ.kheap = σ.kheap ∧ (∀ t ∈ ρ.releaseQueue, t ∈ σ.releaseQueue) ∧
    MFrA (st := st) Z m s x.1 σ ρ)
  · rintro ⟨sk, fuel⟩ ⟨ρ, Q, R, Hk, len, loopEq, heap, sub, F⟩
    dsimp only at *
    unfold sched.awaken_loop.body
    have pos : fuel > 0#u64 := by rw [gt_iff_val]; simp; omega
    rw [if_pos pos]
    obtain ⟨prev, dec, val⟩ := spec_ex_fd (U64.sub_spec (x := fuel) (y := 1#u64) (by scalar_tac))
    rw [dec, bind_ok, L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec sk _ _), bind_ok]
    have rel := Hk.sched.core.release _ Hk.sched.sch.cpuCs
    have words : L.mem sk (L.nodeAt sk (L.cpu sk) layout.node.RELEASE_HEAD) = (R (L.cpu sk)).headD 0#u64 := rel.head
    rw [words]
    cases list : R (L.cpu sk) with
    | nil =>
      rw [eq_of_spec_fd (obj.Tcb.is_null.spec _)]
      simp only [List.headD_nil, decide_true, bind_ok, ↓reduceIte, WP.spec_ok]
      have empty : ρ.releaseQueue = [] := by
        have e : ρ.releaseQueue = (R (L.cpu sk)).map specPtr := Hk.sched.rest.rel
        rw [e, list]
        rfl
      refine ⟨ρ, Q, R, ?_, Hk, heap, sub, F⟩
      rw [loopEq]
      unfold awaken
      exact wl_doneSc (by rw [readReleaseEmptyA empty]; simp [the_someA])
    | cons t rest =>
      have tr : t ∈ R (L.cpu sk) := by rw [list]; exact List.mem_cons_self
      have ht : t ∈ Z.T := rel.mem _ tr
      have hon : L.mem sk (affA t) = L.cpu sk := Hk.sched.core.inR _ Hk.sched.sch.cpuCs _ tr
      have t0 := (tcb_ne01Sc (Hk.sched.core.tcbs t ht)).1
      have null : obj.Tcb.is_null t = ok false := by
        rw [eq_of_spec_fd (obj.Tcb.is_null.spec t)]
        simp [t0]
      simp only [List.headD_cons, null, bind_ok, Bool.false_eq_true, ↓reduceIte]
      have q : ρ.releaseQueue = specPtr t :: rest.map specPtr := by
        have e : ρ.releaseQueue = (R (L.cpu sk)).map specPtr := Hk.sched.rest.rel
        rw [e, list]
        rfl
      have hm : specPtr t ∈ ρ.releaseQueue := by rw [q]; exact List.mem_cons_self
      obtain ⟨x, p, y, n, hx, hsc, hy, active⟩ := Hk.sched.inv.relSc _ hm
      obtain ⟨x', hx', hword⟩ := Hk.sched.sch.tcb t ht
      rw [hx] at hx'; cases hx'
      have c0 : L.mem sk (scA t) ≠ 0#u64 := by
        intro e
        rw [hword, optScA, if_pos e] at hsc
        cases hsc
      let sc := L.mem sk (scA t)
      have scEq : p = scNameA m sc := by
        rw [hword, optScA, if_neg c0] at hsc
        exact (Option.some.inj hsc).symm
      subst p
      rw [eq_of_spec_fd (obj.Tcb.sc.spec sk t), bind_ok]
      refine WP.spec_bind (ready_refinesA Hk.sched.scr Hk.sched.sch.time (Hk.sched.rest.scMem t ht c0) hy active) ?_
      intro b hb
      rw [getScRefillReady_eqA hy (Hk.sched.inv.ne hy active)] at hb
      have ready : refillReady ρ.curTime (refillHd y) = b :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hb))).1
      have read := readReleaseHeadA q hx hsc hy (Hk.sched.inv.ne hy active)
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨ρ, Q, R, ?_, Hk, heap, sub, F⟩
        rw [loopEq]
        unfold awaken
        exact wl_doneSc (by rw [read, ready]; simp [the_someA])
      | true =>
        simp only [↓reduceIte]
        let mid := releaseRemoveStA ρ (specPtr t)
        have run : runnable x.tcbState = true := by
          obtain ⟨w, hw, hr⟩ := Hk.sched.run.2 _ hm
          rw [hx] at hw; cases hw; exact hr
        have ni : NotIdleScA m (scNameA m sc) := by
          refine Hk.sched.inv.tcbScNotIdle _ x _ hx hsc ?_
          intro c hc e
          have no := idle c hc x (by rw [heap] at hx; rwa [← e])
          rw [no] at run
          cases run
        refine WP.spec_bind (release_remove_refines_localA Hk.sched ht hon) ?_
        rintro s1 ⟨R1, _, H1, W1⟩
        have F1 : MFrA (st := st) Z m s s1 σ mid := F.trans W1 rfl rfl
        have a1 : SchedSRA st {Z with Q := Q, R := R1} m κ s1 mid :=
          H1.toA (fun x1 p1 y1 n1 hx1 hsc1 hy1 _ _ => by
            change ρ.kheap (specPtr t) = some (.tcb x1) at hx1
            rw [hx] at hx1; cases hx1
            rw [hsc] at hsc1; cases hsc1
            change ρ.kheap (scNameA m sc) = some (.schedContext y1 n1) at hy1
            rw [hy] at hy1; cases hy1
            exact ⟨ready, Hk.sched.inv.suff hy active ni⟩)
        have local1 : L.mem s1 (affA t) = L.cpu s1 := yieldAffKeepA Hk.sched a1 ht ht hon
        obtain ⟨S1, M1, Y1⟩ := yieldQueueFrameA Hk.sched Hk.states Hk.mcp Hk.links (σ' := mid) rfl W1.wr
        refine WP.spec_bind (possible_switch_to_refines_releaseA a1 t ht local1
          (fun w hw => by change ρ.kheap (specPtr t) = _ at hw; rw [hx] at hw; cases hw; exact run) S1) ?_
        rintro s2 ⟨τ, Q2, sw, heap2, rel2, W2, H2⟩
        have F2 : MFrA (st := st) Z m s s2 σ τ := F1.trans (MFrA.of_sw heap2 W2) rfl rfl
        rw [WP.spec_ok]
        obtain ⟨S2, M2, Y2⟩ := yieldQueueFrameA a1 S1 M1 Y1 heap2 (W2.mono fun _ w => Or.inr w)
        have tail : mid.releaseQueue = rest.map specPtr := by
          have nodup : (R (L.cpu sk)).Nodup := rel.nodup
          rw [list, List.nodup_cons] at nodup
          change tcbSchedDequeue _ ρ.releaseQueue = _
          rw [q]
          unfold tcbSchedDequeue
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false]
          exact List.filter_eq_self.2 fun u hu => decide_eq_true (fun e =>
            nodup.1 (mem_map_specPtrSc.1 (e ▸ hu)))
        refine ⟨⟨τ, Q2, R1, ⟨H2, S2, M2, Y2⟩, ?_, ?_, heap2.trans heap, ?_, F2⟩, ?_⟩
        · rw [rel2, tail, List.length_map]
          rw [q, List.length_cons, List.length_map] at len
          scalar_tac
        · rw [loopEq]
          unfold awaken
          exact wl_stepSc (by rw [read, ready, the_someA]) (wakeReleaseStepA q sw)
        · intro u hu
          rw [rel2, tail] at hu
          exact sub u (by rw [q]; exact List.mem_cons_of_mem _ hu)
        · scalar_tac
  · exact ⟨σ, Z.Q, Z.R, H, releaseLenA H.sched.toSchedSRN, rfl, rfl, fun _ h => h, MFrA.refl Z m s σ⟩


/-- **The wake phase with its footprints.** `FF` is the frame the [J] `timer.fire` premise gives (a relation between the
states before and after the timer pass: the ledger's G2 / "JOIN ntfn signal"); the release walk then adds `MFrA` and
`SchedFrameA`. -/
theorem awaken_stepA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit}
    {FF : S → S → State Unit → State Unit → Prop}
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.awaken st ar s a ⦃ r => ∃ s1 σ1 τ Q' R',
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧ awaken (Z := Unit) σ1 = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) {Z with Q := Q', R := R'} m κ r.1 τ ∧
      MFrA (st := st) Z m s1 r.1 σ1 τ ∧ SchedFrameA σ1 τ ⦄ := by
  unfold sched.awaken
  refine WP.spec_bind fireF ?_
  rintro ⟨s1, a1⟩ ⟨σ1, Q, R, fires, H1, idle, F⟩
  refine WP.spec_bind (awaken_loop_stepA H1 idle) ?_
  rintro s2 ⟨τ, Q', R', waking, H2, -, -, Fr⟩
  rw [WP.spec_ok]
  refine ⟨s1, σ1, τ, Q', R', F, fires, waking, H2, (MFrA.refl Z m s1 σ1).trans Fr rfl rfl, ?_⟩
  have hm : ((), τ) ∈ (awaken (Z := Unit) σ1).1 := by rw [waking]; exact Set.mem_singleton _
  exact awaken_presA σ1 _ hm


end

end Fl4ProofsA64.P3.Sched
