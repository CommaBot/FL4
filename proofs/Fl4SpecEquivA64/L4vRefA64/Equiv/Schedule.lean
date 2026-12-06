/-
Equivalence proofs for `Fl4SpecA64/Schedule.lean` against `L4vRefA64.Spec.Schedule_A`
and the patched `complete_yield_to_p` overlay (downstream of Delta #2).

Includes:
- Unconditional direct equivalences for `idle`, `domainEndMarker`, `switchToThread`,
  `guardedSwitchTo`, `switchToIdleThread`, `decDomainTime`, `setNextInterrupt`,
  `readTcbRefillReady`, `readReleaseQNonEmptyAndReady`, `tcbReleaseDequeue`,
  `maxNonEmptyQueue` (proving `setMax = holMax` on every non-empty `Set (BitVec 8)`),
  `chooseThread`, `isHighestPrio`, `scheduleSwitchThreadFastfail`, `checkDomainTime`,
  `domainScheduleConfigure`, and `domainSetStart`.
- Guarded direct equivalences for `nextDomain` (under `DomainListSafe`), `awaken`
  (under `AwakenSafe`, using `mrel_whileLoop_guarded` + preservation lemma),
  `switchSchedContext` / `scAndTimer` (under `CommitTimeSafe`), and `schedule`.
- Patched equivalences `patched_schedContextYieldTo_equiv` and
  `patched_invokeSchedContext_equiv` (composing `complete_yield_to_p`).
-/
import L4vRefA64.Equiv.Arch

namespace L4vRefA64.Equiv.Schedule

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.ArchVCPU
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.TcbAcc
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Arch
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Pure `Schedule_A` helpers and finite `BitVec 8` maximum -/

theorem idle_iff (st : Structures_A.thread_state) :
    Schedule_A.idle st = true ↔ Fl4SpecA64.idle (embThreadState st) := by
  cases st <;> simp [Schedule_A.idle, Fl4SpecA64.idle, embThreadState, holEq_eq_true]

theorem domainEndMarker_eq :
    Fl4SpecA64.domainEndMarker = Schedule_A.domain_end_marker := rfl

private theorem bitvec8_existsUnique_max (S : Set (BitVec 8)) (hne : ∃ p, p ∈ S) :
    ∃! m : BitVec 8, m ∈ S ∧ ∀ x ∈ S, x ≤ m := by
  have hex : ∀ k : Nat, (∃ x ∈ S, x.toNat < k) →
      ∃ m ∈ S, m.toNat < k ∧ ∀ x ∈ S, x.toNat < k → x ≤ m := by
    intro k
    induction k with
    | zero => rintro ⟨x, _, hlt⟩; omega
    | succ k ih =>
      intro h
      by_cases htop : BitVec.ofNat 8 k ∈ S ∧ k < 256
      · refine ⟨BitVec.ofNat 8 k, htop.1,
          by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop.2], ?_⟩
        intro x hx hxk
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop.2]
        omega
      · have hlt : ∃ x ∈ S, x.toNat < k := by
          rcases h with ⟨x, hx, hxk⟩
          by_cases hEq : x.toNat = k
          · exfalso; apply htop
            have hk : k < 256 := by have := x.isLt; omega
            have hxb : x = BitVec.ofNat 8 k := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, hEq]
            exact ⟨hxb ▸ hx, hk⟩
          · exact ⟨x, hx, by omega⟩
        rcases ih hlt with ⟨m, hmS, hmk, hmax⟩
        refine ⟨m, hmS, by omega, fun x hx hxk => ?_⟩
        by_cases hEq : x.toNat = k
        · exfalso; apply htop
          have hk : k < 256 := by have := x.isLt; omega
          have hxb : x = BitVec.ofNat 8 k := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, hEq]
          exact ⟨hxb ▸ hx, hk⟩
        · exact hmax x hx (by omega)
  rcases hne with ⟨p, hp⟩
  rcases hex 256 ⟨p, hp, p.isLt⟩ with ⟨m, hmS, _, hmax⟩
  refine ⟨m, ⟨hmS, fun x hx => hmax x hx x.isLt⟩, fun m' ⟨hm'S, hmax'⟩ => ?_⟩
  exact BitVec.le_antisymm (hmax m' hm'S m'.isLt) (hmax' m hmS)

private theorem holBind_holReturn_sched {σ α β : Type} (a : α) (f : α → HolNonDet σ β) :
    holBind (holReturn a) f = f a := by
  funext s
  apply Prod.ext
  · ext x; simp [holBind, holReturn]
  · simp [holBind, holReturn]

private theorem nonDet_bind_pure_sched {σ α β : Type} (a : α) (f : α → NonDet σ β) :
    ((pure a : NonDet σ α) >>= f) = f a := by
  funext s
  apply Prod.ext
  · ext x; simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]
  · simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]

private theorem nonDet_bind_assoc_sched {σ α β γ : Type}
    (m : NonDet σ α) (f : α → NonDet σ β) (g : β → NonDet σ γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  apply Prod.ext
  · ext x
    simp only [Bind.bind, NonDet.bind, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, h1, h2⟩, h3⟩; exact ⟨(a, s1), h1, (b, s2), h2, h3⟩
    · rintro ⟨⟨a, s1⟩, h1, ⟨b, s2⟩, h2, h3⟩; exact ⟨(b, s2), ⟨(a, s1), h1, h2⟩, h3⟩
  · simp only [Bind.bind, NonDet.bind]
    apply propext
    constructor
    · rintro (⟨h1 | ⟨⟨a, s1⟩, h1, h2⟩⟩ | ⟨⟨b, s2⟩, ⟨⟨a, s1⟩, h1, h2⟩, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨(a, s1), h1, Or.inl h2⟩
      · exact Or.inr ⟨(a, s1), h1, Or.inr ⟨(b, s2), h2, h3⟩⟩
    · rintro (h1 | ⟨⟨a, s1⟩, h1, h2 | ⟨⟨b, s2⟩, h2, h3⟩⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨(a, s1), h1, h2⟩)
      · exact Or.inr ⟨(b, s2), ⟨(a, s1), h1, h2⟩, h3⟩

theorem setMax_bitvec8_eq_holMax (S : Set (BitVec 8)) (hne : ∃ p, p ∈ S) :
    Fl4SpecA64.setMax S = holMax S := by
  obtain ⟨m, hm, huniq⟩ := bitvec8_existsUnique_max S hne
  have h1 : Fl4SpecA64.setMax S = m := by
    unfold Fl4SpecA64.setMax Fl4SpecA64.The
    split_ifs with h
    · exact huniq _ (Classical.choose_spec h).1
    · exfalso; exact h ⟨m, hm, huniq⟩
  have h2 : holMax S = m := by
    unfold holMax holThe
    split_ifs with h
    · have hx := (Classical.choose_spec h).1
      generalize Classical.choose h = x at hx ⊢
      simp only [decide_eq_true_eq, HolOrd.leVal] at hx
      exact huniq x hx
    · exfalso
      apply h
      refine ⟨m, ?_, fun y hy => ?_⟩
      · simp only [decide_eq_true_eq, HolOrd.leVal]; exact hm
      · simp only [decide_eq_true_eq, HolOrd.leVal] at hy; exact huniq y hy
  rw [h1, h2]

theorem maxNonEmptyQueue_eq (queues : Priority → ReadyQueue) (hne : ∃ prio, queues prio ≠ []) :
    Fl4SpecA64.maxNonEmptyQueue queues = Schedule_A.max_non_empty_queue queues := by
  unfold Fl4SpecA64.maxNonEmptyQueue Schedule_A.max_non_empty_queue
  have hS : ({prio | queues prio ≠ []} : Set (BitVec 8)) =
      holCollect (fun prio => holNot (holEq (queues prio) [])) := by
    ext prio; simp [holCollect, holNot_eq_true, holEq_eq_true]
  rw [← hS, setMax_bitvec8_eq_holMax _ hne]

theorem maxNonEmptyQueue_ne_nil (queues : Priority → ReadyQueue) (hne : ∃ prio, queues prio ≠ []) :
    Schedule_A.max_non_empty_queue queues ≠ [] := by
  rw [← maxNonEmptyQueue_eq queues hne]
  unfold Fl4SpecA64.maxNonEmptyQueue Fl4SpecA64.setMax Fl4SpecA64.The
  obtain ⟨m, hm, huniq⟩ := bitvec8_existsUnique_max {prio | queues prio ≠ []} hne
  split_ifs with h
  · exact (Classical.choose_spec h).1.1
  · exfalso; exact h ⟨m, hm, huniq⟩

section SchedMonad
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

theorem isHighestPrio_iff (d : Domain) (p : Priority)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) :
    Schedule_A.is_highest_prio d p sH = true ↔ Fl4SpecA64.isHighestPrio d p sL := by
  unfold Schedule_A.is_highest_prio Fl4SpecA64.isHighestPrio
  rw [hs.readyQueues_eq]
  simp only [holDisj_eq_true, holAll_eq_true, holEq_eq_true, holLe_eq_true, HolOrd.leVal, ge_iff_le]
  by_cases hall : ∀ prio, sH.ready_queues d prio = []
  · simp [hall]
  · have hne : ∃ prio, sH.ready_queues d prio ≠ [] := by
      by_contra h; exact hall (fun prio => by by_contra h'; exact h ⟨prio, h'⟩)
    have hS : ({prio | sH.ready_queues d prio ≠ []} : Set (BitVec 8)) =
        holCollect (fun prio => holNot (holEq (sH.ready_queues d prio) [])) := by
      ext prio; simp [holCollect, holNot_eq_true, holEq_eq_true]
    rw [← hS, setMax_bitvec8_eq_holMax _ hne]

/-! ## Basic thread switching and domain helpers -/

theorem switchToThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (t : ObjRef) :
    MRel SR Eq
      (Schedule_A.switch_to_thread t) (Fl4SpecA64.switchToThread t) := by
  unfold Schedule_A.switch_to_thread Fl4SpecA64.switchToThread
  refine mrel_bind (mrel_get (Rs := SR)) fun s1H s1L hs1 => ?_
  refine mrel_kbind (mrel_assert (by
    have hgt := getTcb_equiv t s1H s1L hs1
    cases h1 : KHeap_A.get_tcb t s1H <;> cases h2 : Fl4SpecA64.getTcb t s1L <;>
      simp [h1, h2, OptRel, holNot_eq_true, holEq_eq_true] at hgt ⊢)) ?_
  refine mrel_kbind (archSwitchToThread_equiv hc hop t) ?_
  refine mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq t) ?_
  exact mrel_modify fun _ _ hs => { hs with curThread_eq := rfl }

theorem guardedSwitchTo_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) (thread : ObjRef) :
    MRel SR Eq
      (Schedule_A.guarded_switch_to thread) (Fl4SpecA64.guardedSwitchTo thread) := by
  unfold Schedule_A.guarded_switch_to Fl4SpecA64.guardedSwitchTo
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun scH scL hsc => ?_
  subst hsc
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases scH <;> simp [OptRel])) fun _ _ _ => ?_
  refine mrel_bind (mrel_gets (Rs := SR) (Ra := Eq) fun _ _ hs => (schedulable_eq hs thread).symm) fun bH bL hb => ?_
  subst hb
  refine mrel_kbind (mrel_assert Iff.rfl) ?_
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curDomain_eq.symm) fun dH dL hd => ?_
  subst hd
  refine mrel_bind (threadGet_equiv (fun _ => rfl) thread) fun ndH ndL hnd => ?_
  subst hnd
  refine mrel_kbind (mrel_assert (by rw [holEq_eq_true]; exact Iff.rfl)) ?_
  exact switchToThread_equiv hc hop thread

theorem switchToIdleThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Schedule_A.switch_to_idle_thread (tv_z := ZH))
      (Fl4SpecA64.switchToIdleThread (Z := ZL)) := by
  unfold Schedule_A.switch_to_idle_thread Fl4SpecA64.switchToIdleThread
  refine mrel_bind (mrel_gets fun _ _ hs => hs.idleThread_eq.symm) fun tH tL ht => ?_
  subst ht
  refine mrel_kbind (archSwitchToIdleThread_equiv hc hop) ?_
  exact mrel_modify fun _ _ hs => { hs with curThread_eq := rfl }

theorem decDomainTime_equiv :
    MRel SR Eq
      (Schedule_A.dec_domain_time (tv_z := ZH))
      (Fl4SpecA64.decDomainTime (Z := ZL)) := by
  unfold Schedule_A.dec_domain_time Fl4SpecA64.decDomainTime
  exact mrel_modify fun _ _ hs => { hs with
    domainTime_eq := by simp [Structures_A.abstract_state.domain_time_update, hs.domainTime_eq, HolSub.subVal, HolOne.oneVal] }

theorem domainScheduleConfigure_equiv (index : Nat) (domain : Domain) (duration : DomainDuration) :
    MRel SR Eq
      (Schedule_A.domain_schedule_configure index domain duration)
      (Fl4SpecA64.domainScheduleConfigure index domain duration) := by
  unfold Schedule_A.domain_schedule_configure Fl4SpecA64.domainScheduleConfigure
  exact mrel_modify fun _ _ hs => { hs with
    domainList_eq := by simp [Structures_A.abstract_state.domain_list_update, hs.domainList_eq, holListUpdate_eq] ; rfl }

theorem domainSetStart_equiv (hop : OpaqueRel RestRel) (index : Nat) :
    MRel SR Eq
      (Schedule_A.domain_set_start index) (Fl4SpecA64.domainSetStart index) := by
  unfold Schedule_A.domain_set_start Fl4SpecA64.domainSetStart
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with domainStartIndex_eq := rfl }) ?_
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with domainTime_eq := rfl }) ?_
  refine mrel_bind (mrel_gets (Ra := Eq) fun _ _ hs => by simp only [holComp, holSize_list, hs.domainList_eq]; rfl) fun nH nL hn => ?_
  subst hn
  refine mrel_kbind (mrel_modify fun _ _ hs => { hs with domainIndex_eq := rfl }) ?_
  exact rescheduleRequired_equiv hop

/-- Side condition for `next_domain`: the incremented and start indices are within `domain_list`. -/
def DomainListSafe (sH : Structures_A.state ZH) : Prop :=
  sH.domain_index + 1 < sH.domain_list.length ∧ sH.domain_start_index < sH.domain_list.length

private theorem the_getElem?_eq_holNth {α : Type} [Nonempty α] [Inhabited α] (xs : List α) (i : Nat) (h : i < xs.length) :
    the xs[i]? = holNth xs i := by
  simp [the, holNth, holTheOpt, List.getElem?_eq_getElem h]

theorem nextDomain_equiv {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hdom : DomainListSafe sH) :
    MRelStep SR Eq
      (Schedule_A.next_domain sH) (Fl4SpecA64.nextDomain sL) := by
  unfold Schedule_A.next_domain Fl4SpecA64.nextDomain
  have hstep1 : MRelStep SR Eq
      (holModify (fun s =>
        holLet (HolAdd.addVal s.domain_index (HolOne.oneVal (α := Nat))) fun index_inc =>
          holLet (holIf (holEq (holNth s.domain_list index_inc) Schedule_A.domain_end_marker)
            s.domain_start_index index_inc) fun index' =>
            holLet (holNth s.domain_list index') fun dom_entry =>
              Structures_A.abstract_state.reprogram_timer_update (fun _ => true)
                (Structures_A.abstract_state.domain_time_update (fun _ => holUcast (w := 64) dom_entry.2)
                  (Structures_A.abstract_state.cur_domain_update (fun _ => dom_entry.1)
                    (Structures_A.abstract_state.domain_index_update (fun _ => index') s)))) sH)
      (NonDet.modify (fun s : State ZL =>
        let indexInc := s.domainIndex + 1
        let index' := if the s.domainList[indexInc]? = domainEndMarker then s.domainStartIndex else indexInc
        let domEntry := the s.domainList[index']?
        { s with domainIndex := index', curDomain := domEntry.1, domainTime := ucast 64 domEntry.2,
                 reprogramTimer := true }) sL) := by
    have hinc : sH.domain_index + 1 < sH.domain_list.length := hdom.1
    have hst : sH.domain_start_index < sH.domain_list.length := hdom.2
    have hnth1 : the sL.domainList[sL.domainIndex + 1]? = holNth sH.domain_list (sH.domain_index + 1) := by
      rw [hs.domainList_eq, hs.domainIndex_eq]
      exact the_getElem?_eq_holNth sH.domain_list (sH.domain_index + 1) hinc
    have hidxEq : (if the sL.domainList[sL.domainIndex + 1]? = domainEndMarker
        then sL.domainStartIndex else sL.domainIndex + 1) =
        holIf (holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
          Schedule_A.domain_end_marker) sH.domain_start_index (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))) := by
      rw [hnth1, hs.domainStartIndex_eq, hs.domainIndex_eq, domainEndMarker_eq]
      change (if holNth sH.domain_list (sH.domain_index + 1) = Schedule_A.domain_end_marker
        then sH.domain_start_index else sH.domain_index + 1) = _
      by_cases hc : holNth sH.domain_list (sH.domain_index + 1) = Schedule_A.domain_end_marker
      · have hT : holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
            Schedule_A.domain_end_marker = true := by simpa [holEq_eq_true, HolAdd.addVal, HolOne.oneVal] using hc
        rw [ite_eq_left_iff.mpr (fun h => absurd hc h), hT, holIf_true]
      · have hF : holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
            Schedule_A.domain_end_marker = false := by
          rw [Bool.eq_false_iff]; simpa [holEq_eq_true, HolAdd.addVal, HolOne.oneVal] using hc
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc), hF, holIf_false]; rfl
    have hidxLt : (holIf (holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
        Schedule_A.domain_end_marker) sH.domain_start_index (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat)))) <
        sH.domain_list.length := by
      by_cases hc : holNth sH.domain_list (sH.domain_index + 1) = Schedule_A.domain_end_marker
      · have hT : holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
            Schedule_A.domain_end_marker = true := by simpa [holEq_eq_true, HolAdd.addVal, HolOne.oneVal] using hc
        rw [hT, holIf_true]; exact hst
      · have hF : holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
            Schedule_A.domain_end_marker = false := by
          rw [Bool.eq_false_iff]; simpa [holEq_eq_true, HolAdd.addVal, HolOne.oneVal] using hc
        rw [hF, holIf_false]; exact hinc
    have hentry : the sL.domainList[if the sL.domainList[sL.domainIndex + 1]? = domainEndMarker
          then sL.domainStartIndex else sL.domainIndex + 1]? =
        holNth sH.domain_list (holIf (holEq (holNth sH.domain_list (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))))
          Schedule_A.domain_end_marker) sH.domain_start_index (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat)))) := by
      rw [hidxEq, hs.domainList_eq]
      exact the_getElem?_eq_holNth sH.domain_list _ hidxLt
    have hrel_step : SR
        (holLet (HolAdd.addVal sH.domain_index (HolOne.oneVal (α := Nat))) fun index_inc =>
          holLet (holIf (holEq (holNth sH.domain_list index_inc) Schedule_A.domain_end_marker)
            sH.domain_start_index index_inc) fun index' =>
            holLet (holNth sH.domain_list index') fun dom_entry =>
              Structures_A.abstract_state.reprogram_timer_update (fun _ => true)
                (Structures_A.abstract_state.domain_time_update (fun _ => holUcast (w := 64) dom_entry.2)
                  (Structures_A.abstract_state.cur_domain_update (fun _ => dom_entry.1)
                    (Structures_A.abstract_state.domain_index_update (fun _ => index') sH))))
        (let indexInc := sL.domainIndex + 1
         let index' := if the sL.domainList[indexInc]? = domainEndMarker then sL.domainStartIndex else indexInc
         let domEntry := the sL.domainList[index']?
         { sL with
           domainIndex := index'
           curDomain := domEntry.1
           domainTime := ucast 64 domEntry.2
           reprogramTimer := true }) :=
      { hs with
        domainIndex_eq := hidxEq
        curDomain_eq := congrArg Prod.fst hentry
        domainTime_eq := by dsimp only [holLet]; rw [hentry]; rfl
        reprogramTimer_eq := rfl }
    refine ⟨by simp [holModify, NonDet.modify], ?_, ?_⟩
    · intro aH sH' hm
      simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      obtain ⟨_, hs'⟩ := hm; cases aH; subst hs'
      exact ⟨(), _, by simp [NonDet.modify], rfl, hrel_step⟩
    · intro aL sL' hm
      simp only [NonDet.modify, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      obtain ⟨_, hs'⟩ := hm; cases aL; subst hs'
      exact ⟨(), _, by simp [holModify], rfl, hrel_step⟩
  refine mrelStep_bind hstep1 fun _ _ _ s1H s1L hs1 => ?_
  refine doExtendedOp_equiv (RestRel := RestRel) ?_ s1H s1L hs1
  exact mrel_modify fun sH' sL' h => { h with
    exst_rel := by
      have hex := h.exst_rel
      simp only [FunRel] at hex ⊢
      have hcdt : sL'.exst.cdtListInternal = sH'.more.exst.cdt_list_internal := by
        simpa [embDetExt] using congrArg DetExt.cdtListInternal hex
      simp [embDetExt, Deterministic_A.trans_state,
        Deterministic_A.det_ext.work_units_completed_internal_update,
        Structures_A.abstract_state.extend, Structures_A.abstract_state.truncate,
        Structures_A.state.fields, Structures_A.state.exst,
        Fl4SpecA64.transState, Fl4SpecA64.workUnitsCompletedUpdate, HolZero.zeroVal, hcdt] }

/-! ## Timer reprogramming (`setNextInterrupt`, `switchSchedContext`, `scAndTimer`) -/

theorem setNextInterrupt_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Schedule_A.set_next_interrupt (tv_z := ZH))
      (Fl4SpecA64.setNextInterrupt (Z := ZL)) := by
  unfold Schedule_A.set_next_interrupt Fl4SpecA64.setNextInterrupt
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curTime_eq.symm) fun tmH tmL htm => ?_; subst htm
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun thH thL hth => ?_; subst hth
  refine mrel_bind (getTcbObjRef_equiv (fun _ => rfl) thH) fun scH scL hsc => ?_; subst hsc
  refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases scH <;> simp [OptRel])) fun scpH scpL hscp => ?_; subst hscp
  refine mrel_bind (getRefillHead_equiv scpH) fun rH rL hr => ?_; subst hr
  refine mrel_bind (mrel_return (Ra := Eq) rfl) fun ni1H ni1L hni1 => ?_; subst hni1
  have htail : ∀ ni2 : BitVec 64,
      MRel SR Eq
        (holBind (holGets Structures_A.abstract_state_ext.release_queue) fun rq =>
          holBind (holIf (holEq rq []) (holReturn ni2)
            (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context (holHd rq)) fun rqsc_opt =>
              holBind (holAssertOpt rqsc_opt) fun rqsc_ptr =>
                holBind (KHeap_A.get_refill_head rqsc_ptr) fun rlq_head_refill =>
                  holFunApp holReturn (holMin rlq_head_refill.r_time ni2))) fun ni3 =>
            holFunApp Structures_A.do_machine_op (MachineOps.setDeadline (HolSub.subVal ni3 Arch_Structs_B.timerPrecision)))
        (do
          let rq ← NonDet.gets fun s : State ZL => s.releaseQueue
          let ni3 ← if rq = [] then pure ni2 else do
            let rqscOpt ← getTcbObjRef Tcb.tcbSchedContext (the rq.head?)
            let rqscPtr ← NonDet.assertOpt rqscOpt
            let rlqHeadRefill ← getRefillHead rqscPtr
            pure (min rlqHeadRefill.rTime ni2)
          doMachineOp <| setDeadline (ni3 - timerPrecision)) := by
    intro ni2
    refine mrel_bind (mrel_gets (Rs := SR) (Ra := Eq) fun _ _ hs => hs.releaseQueue_eq.symm) fun rqH rqL hrq => ?_; subst hrq
    cases rqH with
    | nil =>
      simp only [holEq, decide_true, ↓reduceIte, holIf_true]
      refine mrel_bind (mrel_return (Ra := Eq) rfl) fun ni3H ni3L hni3 => ?_; subst hni3
      rw [timerPrecision_eq hop]
      exact mrel_doMachineOp (setDeadline_equiv hop _)
    | cons hd tl =>
      simp only [holEq, List.cons_ne_nil, decide_false, ↓reduceIte, holIf_false, holHd, List.head?_cons, the,
        KHeap.holBind_assoc]
      refine mrel_bind (getTcbObjRef_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) (fun _ => rfl) hd) fun rscH rscL hrsc => ?_; subst hrsc
      refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases rscH <;> simp [OptRel])) fun rpH rpL hrp => ?_; subst hrp
      refine mrel_bind (getRefillHead_equiv rpH) fun rrH rrL hrr => ?_; subst hrr
      have hmin : min rrH.r_time ni2 = holMin rrH.r_time ni2 := by
        by_cases hle : rrH.r_time ≤ ni2 <;> simp [holMin, HolOrd.leVal, Min.min, hle]
      refine mrel_bind (mrel_return (Ra := Eq) hmin.symm) fun ni3H ni3L hni3 => ?_; subst hni3
      rw [timerPrecision_eq hop]
      exact mrel_doMachineOp (setDeadline_equiv hop _)
  by_cases hnd : 1 < Fl4SpecA64.numDomains
  · have hndH : holLt (HolOne.oneVal (α := Nat)) Kernel_Config.numDomains = true := by
      simp only [holLt_eq_true, HolOrd.ltVal, HolOne.oneVal, ← hc.numDomains_eq]; exact hnd
    simp only [hndH, holIf_true, hnd, ↓reduceIte, KHeap.holBind_assoc]
    refine mrel_bind (mrel_gets (Rs := SR) (Ra := Eq) fun _ _ hs => hs.domainTime_eq.symm) fun dtH dtL hdt => ?_; subst hdt
    have hmin : min ni1H (tmH + dtH) = holMin ni1H (HolAdd.addVal tmH dtH) := by
      by_cases hle : ni1H ≤ tmH + dtH <;> simp [holMin, HolOrd.leVal, HolAdd.addVal, Min.min, hle]
    refine mrel_bind (mrel_return (Ra := Eq) hmin.symm) fun ni2H ni2L hni2 => ?_; subst hni2
    exact htail ni2H
  · have hndH : holLt (HolOne.oneVal (α := Nat)) Kernel_Config.numDomains = false := by
      simp only [holLt, HolOrd.ltVal, HolOne.oneVal, ← hc.numDomains_eq, decide_eq_false_iff_not]; exact hnd
    simp only [hndH, holIf_false, hnd, ↓reduceIte]
    refine mrel_bind (mrel_return (Ra := Eq) rfl) fun ni2H ni2L hni2 => ?_; subst hni2
    exact htail ni2H

/-- Side condition for `switch_sched_context`: if `commit_time` is invoked (`reprogram = true`),
the state satisfies `CommitTimeSafe`. -/
def SwitchScSafe (sH : Structures_A.state ZH) : Prop :=
  ∀ csc s1 ct s2 scOpt s3 scp s4 sc' s5 u s6 rep s7,
    (csc, s1) ∈ (holGets (fun s : Structures_A.state ZH => s.cur_sc) sH).1 →
    (ct, s2) ∈ (holGets (fun s : Structures_A.state ZH => s.cur_thread) s1).1 →
    (scOpt, s3) ∈ (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context ct s2).1 →
    (scp, s4) ∈ (holAssertOpt scOpt s3).1 →
    (sc', s5) ∈ (KHeap_A.get_sched_context csc s4).1 →
    (u, s6) ∈ (holWhen (holNot (holEq scp csc))
      (holBind (holModify (Structures_A.abstract_state.reprogram_timer_update (fun _ => true)))
        (holKBind (Sporadic_A.if_cond_refill_unblock_check (some scp) none none))) s5).1 →
    (rep, s7) ∈ (holGets (fun s : Structures_A.state ZH => s.reprogram_timer) s6).1 →
    rep = true → CommitTimeSafe s7

theorem switchSchedContext_equiv (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SwitchScSafe sH) :
    MRelStep SR Eq
      (Schedule_A.switch_sched_context sH) (Fl4SpecA64.switchSchedContext sL) := by
  unfold Schedule_A.switch_sched_context Fl4SpecA64.switchSchedContext
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curSc_eq.symm) sH sL hs)
    fun cscH cscL hcsc s1H s1L hs1 hm1 => ?_; subst hcsc
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curThread_eq.symm) s1H s1L hs1)
    fun ctH ctL hct s2H s2L hs2 hm2 => ?_; subst hct
  refine mrelStep_bind_mem (getTcbObjRef_equiv (fun _ => rfl) ctH s2H s2L hs2)
    fun scOptH scOptL hscOpt s3H s3L hs3 hm3 => ?_; subst hscOpt
  refine mrelStep_bind_mem (mrel_assertOpt (Ra := Eq) (by cases scOptH <;> simp [OptRel]) s3H s3L hs3)
    fun scpH scpL hscp s4H s4L hs4 hm4 => ?_; subst hscp
  refine mrelStep_bind_mem (getSchedContext_equiv cscH s4H s4L hs4)
    fun sc'H sc'L hsc' s5H s5L hs5 hm5 => ?_; subst hsc'
  refine mrelStep_bind_mem
    (mrel_when (by simp [holNot_eq_true, holEq_eq_true]) (fun _ =>
      mrel_kbind (mrel_modify fun _ _ h => { h with reprogramTimer_eq := rfl })
        (ifConstantBandwidthRefillUnblockCheck_equiv (some scpH))) s5H s5L hs5)
    fun uH uL _ s6H s6L hs6 hm6 => ?_
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.reprogramTimer_eq.symm) s6H s6L hs6)
    fun repH repL hrep s7H s7L hs7 hm7 => ?_; subst hrep
  have hctStep : MRelStep SR Eq
      (holWhen repH SchedContext_A.commit_time s7H)
      (NonDet.when (repH = true) Fl4SpecA64.commitTime s7L) := by
    cases repH with
    | false =>
      simp only [holWhen, NonDet.when, Bool.false_eq_true, ↓reduceIte]
      exact mrel_return rfl s7H s7L hs7
    | true =>
      simp only [holWhen, NonDet.when, ↓reduceIte]
      exact commitTime_equiv hop hs7 (hsafe cscH s1H ctH s2H scOptH s3H scpH s4H sc'H s5H uH s6H true s7H
        hm1 hm2 hm3 hm4 hm5 hm6 hm7 rfl)
  refine mrelStep_bind hctStep fun _ _ _ s8H s8L hs8 => ?_
  exact mrel_modify (fun _ _ h => { h with curSc_eq := rfl }) s8H s8L hs8

theorem scAndTimer_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : SwitchScSafe sH) :
    MRelStep SR Eq
      (Schedule_A.sc_and_timer sH) (Fl4SpecA64.scAndTimer sL) := by
  unfold Schedule_A.sc_and_timer Fl4SpecA64.scAndTimer
  refine mrelStep_bind (switchSchedContext_equiv hop hs hsafe) fun _ _ _ s1H s1L hs1 => ?_
  refine mrelStep_bind (mrel_gets (fun _ _ h => h.reprogramTimer_eq.symm) s1H s1L hs1)
    fun repH repL hrep s2H s2L hs2 => ?_; subst hrep
  refine mrel_when (Rs := SR) Iff.rfl (fun _ => ?_) s2H s2L hs2
  refine mrel_kbind (setNextInterrupt_equiv hc hop) ?_
  exact mrel_modify fun _ _ h => { h with reprogramTimer_eq := rfl }

/-! ## Release queue and `awaken` -/

theorem readTcbRefillReady_equiv (t : ObjRef) :
    LookupRel SR Eq
      (Schedule_A.read_tcb_refill_ready t) (Fl4SpecA64.readTcbRefillReady t) := by
  unfold Schedule_A.read_tcb_refill_ready Fl4SpecA64.readTcbRefillReady
  refine lookup_bind (readTcbObjRef_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      (fH := Structures_A.tcb_ext.tcb_sched_context) (fL := Tcb.tcbSchedContext) (fun _ => rfl) t)
    fun oH oL ho => ?_; subst ho
  refine lookup_bind (Ra := Eq) (fun _ _ _ => by cases oH <;> simp [holOAssertOpt, Lookup.oassertOpt, holOFail, holOReturn, Lookup.ofail, Lookup.oreturn, OptRel])
    fun pH pL hp => ?_; subst hp
  refine lookup_bind (readScRefillReady_equiv pH) fun bH bL hb => ?_; subst hb
  exact lookup_oreturn rfl

theorem readReleaseQNonEmptyAndReady_equiv :
    LookupRel SR Eq
      (Schedule_A.read_release_q_non_empty_and_ready (tv_z := ZH))
      (Fl4SpecA64.readReleaseQNonEmptyAndReady (Z := ZL)) := by
  unfold Schedule_A.read_release_q_non_empty_and_ready Fl4SpecA64.readReleaseQNonEmptyAndReady
  refine lookup_bind (Rs := SR) (Ra := Eq)
    (fun _ _ hs => by simp [holAsks, Lookup.asks, hs.releaseQueue_eq, OptRel])
    fun rqH rqL hrq => ?_; subst hrq
  cases rqH with
  | nil =>
    intro sH sL _
    simp [holEq, holIf_true, holOReturn, Lookup.oreturn, OptRel]
  | cons hd tl =>
    intro sH sL hs
    simp only [holEq, List.cons_ne_nil, ↓reduceIte, holHd, List.head?_cons, the]
    exact readTcbRefillReady_equiv hd sH sL hs

theorem tcbReleaseDequeue_equiv (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Schedule_A.tcb_release_dequeue (tv_z := ZH))
      (Fl4SpecA64.tcbReleaseDequeue (Z := ZL)) := by
  intro sH sL hs
  unfold Schedule_A.tcb_release_dequeue Fl4SpecA64.tcbReleaseDequeue
  refine mrelStep_bind (mrel_gets (fun _ _ h => h.releaseQueue_eq.symm) sH sL hs)
    fun rqH rqL hrq s1H s1L hs1 => ?_; subst hrq
  cases rqH with
  | nil =>
    refine mrelStep_bind_mem (mrel_assert (by simp [holNot_eq_true, holEq_eq_true]) s1H s1L hs1)
      fun _ _ _ s2H s2L hs2 hm2 => ?_
    simp [holAssert, holNot, holEq] at hm2
  | cons hd tl =>
    refine mrelStep_bind (mrel_assert (by simp [holNot_eq_true, holEq_eq_true]) s1H s1L hs1)
      fun _ _ _ s2H s2L hs2 => ?_
    simp only [holHd, List.head?_cons, the]
    exact (mrel_kbind (tcbReleaseRemove_equiv hd) (possibleSwitchTo_equiv hop hd)) s2H s2L hs2

/-- Side condition for `awaken`: every thread in `release_queue` has a valid TCB + SC with non-empty refills. -/
def AwakenSafe (sH : Structures_A.state ZH) : Prop :=
  ∀ t ∈ sH.release_queue, Schedule_A.read_tcb_refill_ready t sH ≠ none

private theorem tcbReleaseDequeue_preserves_awakenSafe
    {sH sH' : Structures_A.state ZH}
    (hsafe : AwakenSafe sH)
    (hmem : ((), sH') ∈ (Schedule_A.tcb_release_dequeue sH).1) :
    AwakenSafe sH' := by
  have hget_eq : ∀ {α : Type} {f : Structures_A.state ZH → Option α} {sx sy : Structures_A.state ZH} {a},
      (a, sy) ∈ (holGetsThe f sx).1 → sy = sx := by
    intro α f sx sy a h
    unfold holGetsThe holAssertOpt at h
    cases hf : f sx <;> simp [hf, holFail, holReturn, Set.mem_singleton_iff] at h
    exact h.2
  have hthread_get : ∀ {α : Type} [Nonempty α] {f : Structures_A.tcb → α} {t : ObjRef}
      {sx sy : Structures_A.state ZH} {a},
      (a, sy) ∈ (KHeap_A.thread_get f t sx).1 → sy = sx := by
    intro α _ f t sx sy a h
    unfold KHeap_A.thread_get at h
    rcases h with ⟨⟨_, s1⟩, h1, h2⟩
    have := hget_eq h1; subst this
    simp only [holReturn, holFunApp, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    exact h2.2
  have htsa : ∀ {sx sy : Structures_A.state ZH} {f t u},
      (u, sy) ∈ (KHeap_A.tcb_sched_action f t sx).1 →
      sy.kheap = sx.kheap ∧ sy.cur_time = sx.cur_time ∧ sy.release_queue = sx.release_queue := by
    intro sx sy f t u hm'
    unfold KHeap_A.tcb_sched_action KHeap_A.get_tcb_queue KHeap_A.set_tcb_queue at hm'
    rcases hm' with ⟨⟨_, s1a⟩, h1a, ⟨_, s2a⟩, h2a, ⟨_, s3a⟩, h3a, ⟨_, s4a⟩, h4a, h5a⟩
    have := hthread_get h1a; subst this
    have := hthread_get h2a; subst this
    rcases h3a with ⟨⟨_, s30⟩, h30, h31⟩
    simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h30
    have := h30.2; subst this
    simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h31
    have := h31.2; subst this
    simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h4a
    have := h4a.2; subst this
    simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at h5a
    have := h5a.2; subst this
    exact ⟨rfl, rfl, rfl⟩
  have hssa : ∀ {sx sy : Structures_A.state ZH} {act' u},
      (u, sy) ∈ (KHeap_A.set_scheduler_action act' sx).1 →
      sy.kheap = sx.kheap ∧ sy.cur_time = sx.cur_time ∧ sy.release_queue = sx.release_queue := by
    intro sx sy act' u hm'
    unfold KHeap_A.set_scheduler_action at hm'
    simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at hm'
    have := hm'.2; subst this
    exact ⟨rfl, rfl, rfl⟩
  have hrr_pres : ∀ {sx sy : Structures_A.state ZH} {u},
      (u, sy) ∈ (KHeap_A.reschedule_required sx).1 →
      sy.kheap = sx.kheap ∧ sy.cur_time = sx.cur_time ∧ sy.release_queue = sx.release_queue := by
    intro sx sy u hm'
    unfold KHeap_A.reschedule_required at hm'
    rcases hm' with ⟨⟨act, s1⟩, h1, ⟨_, s2⟩, h2, h3⟩
    simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h1
    have hs1 : s1 = sx := h1.2; subst s1
    have h2eq : s2.kheap = sx.kheap ∧ s2.cur_time = sx.cur_time ∧ s2.release_queue = sx.release_queue := by
      cases act with
      | resume_cur_thread =>
        simp only [Structures_A.case_scheduler_action, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h2
        have := h2.2; subst s2; exact ⟨rfl, rfl, rfl⟩
      | choose_new_thread =>
        simp only [Structures_A.case_scheduler_action, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h2
        have := h2.2; subst s2; exact ⟨rfl, rfl, rfl⟩
      | switch_thread t =>
        simp only [Structures_A.case_scheduler_action] at h2
        rcases h2 with ⟨⟨sched, sa⟩, ha, hb⟩
        simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at ha
        have hsa : sa = sx := ha.2; subst sa
        cases sched with
        | false =>
          simp only [holWhen, holFunApp, Bool.false_eq_true, ↓reduceIte, holReturn,
            Set.mem_singleton_iff, Prod.mk.injEq] at hb
          have := hb.2; subst s2; exact ⟨rfl, rfl, rfl⟩
        | true =>
          simp only [holWhen, holFunApp, ↓reduceIte] at hb
          rcases hb with ⟨⟨scOpt, sb⟩, hsb, ⟨scp, sc⟩, hsc, ⟨_, sd⟩, hsd, ⟨_, se⟩, hse, ⟨_, sf⟩, hsf, hsg⟩
          have := hthread_get hsb; subst sb
          unfold holAssertOpt at hsc
          cases scOpt with
          | none => simp [holFail] at hsc
          | some _ =>
            simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hsc
            have := hsc.2; subst sc
            have := hget_eq hsd; subst sd
            have := hget_eq hse; subst se
            simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at hsf
            have := hsf.2.2; subst sf
            exact htsa hsg
    have h3eq := hssa h3
    exact ⟨h3eq.1.trans h2eq.1, h3eq.2.1.trans h2eq.2.1, h3eq.2.2.trans h2eq.2.2⟩
  have hk_ct_rq : sH'.kheap = sH.kheap ∧ sH'.cur_time = sH.cur_time ∧
      ∀ t ∈ sH'.release_queue, t ∈ sH.release_queue := by
    unfold Schedule_A.tcb_release_dequeue at hmem
    rcases hmem with ⟨⟨rq, s1⟩, h1, ⟨_, s2⟩, h2, ⟨_, s3⟩, hrem, hps⟩
    simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h1
    have hs1 : s1 = sH := h1.2; subst s1
    simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at h2
    have hs2 : s2 = sH := h2.2.2; subst s2
    have hrem_eq : s3.kheap = sH.kheap ∧ s3.cur_time = sH.cur_time ∧
        ∀ t ∈ s3.release_queue, t ∈ sH.release_queue := by
      unfold KHeap_A.tcb_release_remove at hrem
      rcases hrem with ⟨⟨qs, sa⟩, ha, ⟨_, sb⟩, hb, ⟨qsp, sc⟩, hc, hd⟩
      simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at ha
      obtain ⟨hqs, hsa⟩ := ha; subst sa
      have hsb : sb.kheap = sH.kheap ∧ sb.cur_time = sH.cur_time ∧ sb.release_queue = sH.release_queue := by
        unfold holFunApp holWhen at hb
        split at hb
        · simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at hb
          have := hb.2; subst sb; exact ⟨rfl, rfl, rfl⟩
        · simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hb
          have := hb.2; subst sb; exact ⟨rfl, rfl, rfl⟩
      simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hc
      obtain ⟨hqsp, hsc⟩ := hc; subst sc
      simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at hd
      have := hd.2; subst s3
      refine ⟨hsb.1, hsb.2.1, fun t ht => ?_⟩
      simp only [Structures_A.abstract_state.release_queue_update, hqsp,
        KHeap_A.tcb_sched_dequeue, holListFilter, List.mem_filter] at ht
      exact hqs ▸ ht.1
    have hps_eq : sH'.kheap = s3.kheap ∧ sH'.cur_time = s3.cur_time ∧ sH'.release_queue = s3.release_queue := by
      unfold KHeap_A.possible_switch_to at hps
      rcases hps with ⟨⟨scOpt, sa⟩, ha, ⟨inq, sb⟩, hb, hrest⟩
      have := hthread_get ha; subst sa
      simp only [holGets, holFunApp, Set.mem_singleton_iff, Prod.mk.injEq] at hb
      have := hb.2; subst sb
      dsimp only at hrest
      by_cases hwt : holConj (holNot (holEq scOpt none)) (holNot inq) = true
      · simp only [holFunApp, holWhen, hwt, ↓reduceIte] at hrest
        rcases hrest with ⟨⟨curDom, sc⟩, hc', ⟨tDom, sd⟩, hd, ⟨act, se⟩, he, hf⟩
        simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hc'
        have := hc'.2; subst sc
        have := hthread_get hd; subst sd
        simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at he
        have := he.2; subst se
        by_cases hdom : holNot (holEq tDom curDom) = true
        · simp only [hdom, holIf_true] at hf
          exact htsa hf
        · have hdomF : holNot (holEq tDom curDom) = false := Bool.eq_false_iff.mpr hdom
          simp only [hdomF, holIf_false] at hf
          by_cases hact : holNot (holEq act .resume_cur_thread) = true
          · simp only [hact, holIf_true] at hf
            rcases hf with ⟨⟨_, sx⟩, hx, hy⟩
            have hx' := hrr_pres hx
            have hy' := htsa hy
            exact ⟨hy'.1.trans hx'.1, hy'.2.1.trans hx'.2.1, hy'.2.2.trans hx'.2.2⟩
          · have hactF : holNot (holEq act .resume_cur_thread) = false := Bool.eq_false_iff.mpr hact
            simp only [hactF, holIf_false] at hf
            exact hssa hf
      · have hwf : holConj (holNot (holEq scOpt none)) (holNot inq) = false := Bool.eq_false_iff.mpr hwt
        simp only [holFunApp, holWhen, hwf, Bool.false_eq_true, ↓reduceIte, holReturn,
          Set.mem_singleton_iff, Prod.mk.injEq] at hrest
        have hsH' := hrest.2; rw [hsH']; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hps_eq.1.trans hrem_eq.1, hps_eq.2.1.trans hrem_eq.2.1, fun t ht => hrem_eq.2.2 t (hps_eq.2.2 ▸ ht)⟩
  intro t ht
  have ht0 := hk_ct_rq.2.2 t ht
  have hrr := hsafe t ht0
  have heq : Schedule_A.read_tcb_refill_ready t sH' = Schedule_A.read_tcb_refill_ready t sH := by
    have h1 : KHeap_A.read_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context t sH' =
        KHeap_A.read_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context t sH := by
      simp [KHeap_A.read_tcb_obj_ref, KHeap_A.thread_read, KHeap_A.get_tcb, KHeap_A.read_object,
        holOLiftM, holOBind, holOReturn, holSwp, holCaseOption, hk_ct_rq.1]
    have h2 : ∀ p, KHeap_A.read_sc_refill_ready p sH' = KHeap_A.read_sc_refill_ready p sH := fun p => by
      unfold KHeap_A.read_sc_refill_ready KHeap_A.read_refill_head KHeap_A.read_sched_context KHeap_A.read_object
      simp only [holOBind, holAsks, holOAssert, holFunApp, holSwp, hk_ct_rq.1, hk_ct_rq.2.1]
      cases sH.kheap p with
      | none => rfl
      | some ko =>
        cases ko <;> try (simp [Structures_A.case_kernel_object, holOFail])
        rename_i sc n
        simp only [holOReturn]
        by_cases hne : sc.sc_refills = [] <;> simp [hne, holOFail, holOReturn]
    unfold Schedule_A.read_tcb_refill_ready
    simp only [holOBind, h1, holOAssertOpt]
    cases KHeap_A.read_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context t sH with
    | none => rfl
    | some o => cases o with
      | none => simp [holOFail]
      | some p => simp only [holOReturn, h2 p]
  rw [heq]; exact hrr

theorem awaken_equiv (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : AwakenSafe sH) :
    MRelStep SR Eq
      (Schedule_A.awaken sH) (Fl4SpecA64.awaken sL) := by
  unfold Schedule_A.awaken Fl4SpecA64.awaken
  have h := mrel_whileLoop_guarded
    (Rs := fun (sH : Structures_A.state ZH) (sL : State ZL) => SR sH sL ∧ AwakenSafe sH)
    (Ra := Eq)
    (CH := fun _ s => holTheOpt (Schedule_A.read_release_q_non_empty_and_ready s))
    (CL := fun _ s => the (Fl4SpecA64.readReleaseQNonEmptyAndReady s) = true)
    (BH := fun _ => Schedule_A.tcb_release_dequeue)
    (BL := fun _ => Fl4SpecA64.tcbReleaseDequeue)
    (rH := ()) (rL := ())
    (by
      intro _ _ _ s1H s1L ⟨hs1, hp⟩
      have hlr := readReleaseQNonEmptyAndReady_equiv s1H s1L hs1
      have hne : Schedule_A.read_release_q_non_empty_and_ready s1H ≠ none := by
        unfold Schedule_A.read_release_q_non_empty_and_ready
        simp only [holOBind, holAsks]
        cases hq : s1H.release_queue with
        | nil => simp [holEq, holIf_true, holOReturn]
        | cons hd tl =>
          simp only [holEq, List.cons_ne_nil, holHd]
          exact hp hd (by simp [hq])
      cases hH : Schedule_A.read_release_q_non_empty_and_ready s1H with
      | none => exact absurd hH hne
      | some bH =>
        cases hL : Fl4SpecA64.readReleaseQNonEmptyAndReady s1L with
        | none => simp [hH, hL, OptRel] at hlr
        | some bL =>
          simp only [hH, hL, OptRel] at hlr
          subst hlr
          simp [holTheOpt, the])
    (by
      intro _ _ _ s1H s1L ⟨hs1, hp⟩ _
      obtain ⟨hf, h1, h2⟩ := tcbReleaseDequeue_equiv hop s1H s1L hs1
      refine ⟨hf, ?_, ?_⟩
      · intro aH s2H hm
        obtain ⟨aL, s2L, hmL, ha, hs2⟩ := h1 aH s2H hm
        exact ⟨aL, s2L, hmL, ha, hs2, tcbReleaseDequeue_preserves_awakenSafe hp hm⟩
      · intro aL s2L hmL
        obtain ⟨aH, s2H, hm, ha, hs2⟩ := h2 aL s2L hmL
        exact ⟨aH, s2H, hm, ha, hs2, tcbReleaseDequeue_preserves_awakenSafe hp hm⟩)
    rfl sH sL ⟨hs, hsafe⟩
  exact ⟨h.1,
    fun aH sH' hm => let ⟨aL, sL', hmL, ha, hs', _⟩ := h.2.1 aH sH' hm; ⟨aL, sL', hmL, ha, hs'⟩,
    fun aL sL' hmL => let ⟨aH, sH', hm, ha, hs', _⟩ := h.2.2 aL sL' hmL; ⟨aH, sH', hm, ha, hs'⟩⟩

/-! ## `chooseThread`, `scheduleSwitchThreadFastfail`, `scheduleChooseNewThread`, `checkDomainTime`, `schedule` -/

theorem chooseThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Schedule_A.choose_thread (tv_z := ZH)) (Fl4SpecA64.chooseThread (Z := ZL)) := by
  unfold Schedule_A.choose_thread Fl4SpecA64.chooseThread
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curDomain_eq.symm) fun dH dL hd => ?_; subst hd
  refine mrel_bind (mrel_gets (Rs := SR) (Ra := Eq) fun _ _ hs => by rw [hs.readyQueues_eq]) fun qH qL hq => ?_; subst hq
  refine mrel_if (by simp [holAll_eq_true, holEq_eq_true])
    (fun _ => switchToIdleThread_equiv hc hop)
    (fun hnot => by
      have hne : ∃ prio, qH prio ≠ [] := by
        by_contra h; exact hnot (fun prio => by by_contra h'; exact h ⟨prio, h'⟩)
      rw [maxNonEmptyQueue_eq qH hne]
      have hqne := maxNonEmptyQueue_ne_nil qH hne
      cases hm : Schedule_A.max_non_empty_queue qH with
      | nil => exact absurd hm hqne
      | cons hd tl =>
        simp only [holHd, List.head?_cons, the]
        exact guardedSwitchTo_equiv hc hop hd)

theorem scheduleSwitchThreadFastfail_equiv (ct it : ObjRef) (ctPrio targetPrio : Priority) :
    MRel SR Eq
      (Schedule_A.schedule_switch_thread_fastfail ct it ctPrio targetPrio)
      (Fl4SpecA64.scheduleSwitchThreadFastfail ct it ctPrio targetPrio) := by
  unfold Schedule_A.schedule_switch_thread_fastfail Fl4SpecA64.scheduleSwitchThreadFastfail
  refine mrel_return ?_
  apply Bool.eq_iff_iff.mpr
  simp only [holImp_eq_true, holNot_eq_true, holLt_eq_true, HolOrd.ltVal, decide_eq_true_eq]
  by_cases h : ct = it <;> simp [h]

theorem checkDomainTime_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel) :
    MRel SR Eq
      (Schedule_A.check_domain_time (tv_z := ZH)) (Fl4SpecA64.checkDomainTime (Z := ZL)) := by
  unfold Schedule_A.check_domain_time Fl4SpecA64.checkDomainTime
  refine mrel_bind (mrel_gets fun _ _ hs => (isCurDomainExpired_eq hc hs).symm) fun eH eL he => ?_
  subst he
  exact mrel_when Iff.rfl fun _ =>
    mrel_kbind (mrel_modify fun _ _ hs => { hs with reprogramTimer_eq := rfl })
      (rescheduleRequired_equiv hop)

theorem scheduleChooseNewThread_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hdom : sH.domain_time = 0 → ∀ s2, ((), s2) ∈ (Arch_A.arch_prepare_next_domain sH).1 → DomainListSafe s2) :
    MRelStep SR Eq
      (Schedule_A.schedule_choose_new_thread sH) (Fl4SpecA64.scheduleChooseNewThread sL) := by
  unfold Schedule_A.schedule_choose_new_thread Fl4SpecA64.scheduleChooseNewThread
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.domainTime_eq.symm) sH sL hs)
    fun dtH dtL hdt s1H s1L hs1 hm1 => ?_; subst hdt
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
  obtain ⟨hdt0, hs1eq⟩ := hm1
  subst hdt0; rw [hs1eq] at hs1 ⊢
  have hstep : MRelStep SR Eq
      (holWhen (holEq sH.domain_time (HolZero.zeroVal (α := BitVec 64)))
        (holBind Arch_A.arch_prepare_next_domain (holKBind Schedule_A.next_domain)) sH)
      (NonDet.when (sH.domain_time = 0) (do Fl4SpecA64.archPrepareNextDomain; Fl4SpecA64.nextDomain) s1L) := by
    by_cases h0 : sH.domain_time = 0
    · simp only [h0, holEq, HolZero.zeroVal, ↓reduceIte, holWhen, NonDet.when]
      refine mrelStep_bind_mem (archPrepareNextDomain_equiv hop sH s1L hs1)
        fun _ _ _ s2H s2L hs2 hm2 => ?_
      exact nextDomain_equiv hs2 (hdom h0 s2H hm2)
    · have h0F : holEq sH.domain_time (HolZero.zeroVal (α := BitVec 64)) = false := by
        simp only [holEq, HolZero.zeroVal, decide_eq_false_iff_not]; exact h0
      simp only [h0, h0F, holWhen, NonDet.when, Bool.false_eq_true, ↓reduceIte]
      exact mrel_return rfl sH s1L hs1
  refine mrelStep_bind hstep fun _ _ _ s2H s2L hs2 => ?_
  refine mrelStep_bind (chooseThread_equiv hc hop s2H s2L hs2) fun _ _ _ s3H s3L hs3 => ?_
  exact setSchedulerAction_equiv .resume_cur_thread s3H s3L hs3

/-- Combined side condition for `Schedule_A.schedule`:
1. `AwakenSafe sH` (release queue entries have valid TCBs/SCs with non-empty refills),
2. `DomainListSafe` holds at `next_domain` whenever `domain_time = 0` is reached, and
3. `SwitchScSafe` holds at `sc_and_timer`. -/
def ScheduleSafe (sH : Structures_A.state ZH) : Prop :=
  AwakenSafe sH ∧
  (∀ s1, ((), s1) ∈ (Schedule_A.awaken sH).1 →
    ∀ s2, ((), s2) ∈ (Schedule_A.check_domain_time s1).1 →
      (s2.scheduler_action = .choose_new_thread →
        ∀ s', ((), s') ∈ (holWhen (KHeap_A.schedulable s2.cur_thread s2)
            (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue s2.cur_thread) s2).1 →
          s'.domain_time = 0 →
            ∀ s'', ((), s'') ∈ (Arch_A.arch_prepare_next_domain (tv_z := ZH) s').1 → DomainListSafe s'') ∧
      (∀ cand, s2.scheduler_action = .switch_thread cand →
        ∀ sa, ((), sa) ∈ (holWhen (KHeap_A.schedulable s2.cur_thread s2)
            (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue s2.cur_thread) s2).1 →
          ∀ it sb tp sc cp sd ff se cd sf hi sg,
            (it, sb) ∈ (holGets (fun s : Structures_A.state ZH => s.idle_thread) sa).1 →
            (tp, sc) ∈ (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority cand sb).1 →
            (cp, sd) ∈ (holIf (holNot (holEq s2.cur_thread it))
              (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority s2.cur_thread)
              (holReturn (HolZero.zeroVal (α := BitVec 8))) sc).1 →
            (ff, se) ∈ (Schedule_A.schedule_switch_thread_fastfail s2.cur_thread it cp tp sd).1 →
            (cd, sf) ∈ (holGets (fun s : Structures_A.state ZH => s.cur_domain) se).1 →
            (hi, sg) ∈ (holGets (Schedule_A.is_highest_prio cd tp) sf).1 →
            (holConj ff (holNot hi) = true →
              ∀ sh, ((), sh) ∈ (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue cand sg).1 →
                ∀ si, ((), si) ∈ (KHeap_A.set_scheduler_action .choose_new_thread sh).1 →
                  si.domain_time = 0 →
                    ∀ s'', ((), s'') ∈ (Arch_A.arch_prepare_next_domain (tv_z := ZH) si).1 → DomainListSafe s'') ∧
            (holConj ff (holNot hi) = false →
              holConj (KHeap_A.schedulable s2.cur_thread s2) (holEq cp tp) = true →
              ∀ sh, ((), sh) ∈ (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append cand sg).1 →
                ∀ si, ((), si) ∈ (KHeap_A.set_scheduler_action .choose_new_thread sh).1 →
                  si.domain_time = 0 →
                    ∀ s'', ((), s'') ∈ (Arch_A.arch_prepare_next_domain (tv_z := ZH) si).1 → DomainListSafe s'')) ∧
      ∀ s3,
        (s2.scheduler_action = .resume_cur_thread ∧ s3 = s2 ∨
         s2.scheduler_action = .choose_new_thread ∧
           ((), s3) ∈ (holBind (holWhen (KHeap_A.schedulable s2.cur_thread s2)
             (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue s2.cur_thread))
             (holKBind Schedule_A.schedule_choose_new_thread) s2).1 ∨
         ∃ cand, s2.scheduler_action = .switch_thread cand ∧
           ((), s3) ∈ (holBind (holWhen (KHeap_A.schedulable s2.cur_thread s2)
             (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue s2.cur_thread)) (holKBind
             (holBind (holGets fun s => s.idle_thread) fun it =>
               holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority cand) fun target_prio =>
                 holBind (holIf (holNot (holEq s2.cur_thread it))
                   (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority s2.cur_thread)
                   (holReturn (HolZero.zeroVal (α := BitVec 8)))) fun ct_prio =>
                   holBind (Schedule_A.schedule_switch_thread_fastfail s2.cur_thread it ct_prio target_prio) fun fastfail =>
                     holBind (holGets fun s => s.cur_domain) fun cur_dom =>
                       holBind (holGets (Schedule_A.is_highest_prio cur_dom target_prio)) fun highest =>
                         holIf (holConj fastfail (holNot highest))
                           (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue cand) (holKBind
                             (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                           (holIf (holConj (KHeap_A.schedulable s2.cur_thread s2) (holEq ct_prio target_prio))
                             (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append cand) (holKBind
                               (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                             (holBind (Schedule_A.guarded_switch_to cand) (holKBind (KHeap_A.set_scheduler_action .resume_cur_thread)))))) s2).1) →
        SwitchScSafe s3)

theorem schedule_equiv (hc : ConfigRel) (hop : OpaqueRel RestRel)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hsafe : ScheduleSafe sH) :
    MRelStep SR Eq
      (Schedule_A.schedule sH) (Fl4SpecA64.schedule sL) := by
  unfold Schedule_A.schedule Fl4SpecA64.schedule
  refine mrelStep_bind_mem (awaken_equiv hop hs hsafe.1) fun _ _ _ s1H s1L hs1 hm1 => ?_
  refine mrelStep_bind_mem (checkDomainTime_equiv hc hop s1H s1L hs1) fun _ _ _ s2H s2L hs2 hm2 => ?_
  have ⟨hdomChoose, hdomSwitch, hswAll⟩ := hsafe.2 s1H hm1 s2H hm2
  refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curThread_eq.symm) s2H s2L hs2)
    fun ctH ctL hct s2aH s2aL hs2a hm2a => ?_; subst hct
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm2a
  obtain ⟨hct0, hs2aeq⟩ := hm2a; subst hct0; rw [hs2aeq] at hs2a ⊢
  refine mrelStep_bind_mem (mrel_gets (Rs := SR) (Ra := Eq) (fun _ _ h => (schedulable_eq h s2H.cur_thread).symm) s2H s2aL hs2a)
    fun schH schL hsch s2bH s2bL hs2b hm2b => ?_; subst hsch
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm2b
  obtain ⟨hsch0, hs2beq⟩ := hm2b; subst hsch0; rw [hs2beq] at hs2b ⊢
  refine mrelStep_bind_mem (mrel_gets (Ra := FunRel embSchedulerAction) (fun _ _ h => h.schedulerAction_eq) s2H s2bL hs2b)
    fun actH actL hact s2cH s2cL hs2c hm2c => ?_; subst hact
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm2c
  obtain ⟨hact0, hs2ceq⟩ := hm2c; subst hact0; rw [hs2ceq] at hs2c ⊢
  cases hact_eq : s2H.scheduler_action with
  | resume_cur_thread =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction, holBind_holReturn_sched]
    exact scAndTimer_equiv hc hop hs2c (hswAll s2H (Or.inl ⟨hact_eq, rfl⟩))
  | choose_new_thread =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction, KHeap.holBind_assoc]
    refine mrelStep_bind_mem
      (mrel_when Iff.rfl (fun _ => tcbSchedAction_equiv tcbSchedEnqueue_eq s2H.cur_thread) s2H s2cL hs2c)
      fun u' _ _ s'H s'L hs' hm' => ?_
    cases u'
    refine mrelStep_bind_mem (scheduleChooseNewThread_equiv hc hop hs' (hdomChoose hact_eq s'H hm'))
      fun _ _ _ s3H s3L hs3 hm3 => ?_
    exact scAndTimer_equiv hc hop hs3 (hswAll s3H (Or.inr (Or.inl ⟨hact_eq, ⟨((), s'H), hm', hm3⟩⟩)))
  | switch_thread cand =>
    simp only [Structures_A.case_scheduler_action, embSchedulerAction]
    have hbranch : MRelStep SR Eq
        (holBind (holWhen (KHeap_A.schedulable s2H.cur_thread s2H)
          (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue s2H.cur_thread)) (holKBind
          (holBind (holGets fun s => s.idle_thread) fun it =>
            holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority cand) fun target_prio =>
              holBind (holIf (holNot (holEq s2H.cur_thread it))
                (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority s2H.cur_thread)
                (holReturn (HolZero.zeroVal (α := BitVec 8)))) fun ct_prio =>
                holBind (Schedule_A.schedule_switch_thread_fastfail s2H.cur_thread it ct_prio target_prio) fun fastfail =>
                  holBind (holGets fun s => s.cur_domain) fun cur_dom =>
                    holBind (holGets (Schedule_A.is_highest_prio cur_dom target_prio)) fun highest =>
                      holIf (holConj fastfail (holNot highest))
                        (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue cand) (holKBind
                          (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                        (holIf (holConj (KHeap_A.schedulable s2H.cur_thread s2H) (holEq ct_prio target_prio))
                          (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append cand) (holKBind
                            (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                          (holBind (Schedule_A.guarded_switch_to cand) (holKBind (KHeap_A.set_scheduler_action .resume_cur_thread)))))) s2H)
        (Fl4SpecA64.scheduleSwitchThreadBranch cand s2H.cur_thread (KHeap_A.schedulable s2H.cur_thread s2H) s2cL) := by
      unfold Fl4SpecA64.scheduleSwitchThreadBranch
      refine mrelStep_bind_mem (mrel_when Iff.rfl (fun _ => tcbSchedAction_equiv tcbSchedEnqueue_eq s2H.cur_thread) s2H s2cL hs2c)
        fun ua _ _ saH saL hsa hma => ?_
      cases ua
      refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.idleThread_eq.symm) saH saL hsa)
        fun itH itL hit sbH sbL hsb hmb => ?_; subst hit
      refine mrelStep_bind_mem (threadGet_equiv (fun _ => rfl) cand sbH sbL hsb)
        fun tpH tpL htp scH scL hsc hmc => ?_; subst htp
      have hcont : ∀ (cpH : BitVec 8) (sdH : Structures_A.state ZH) (sdL : State ZL), SR sdH sdL →
          (cpH, sdH) ∈ (holIf (holNot (holEq s2H.cur_thread itH))
            (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority s2H.cur_thread)
            (holReturn (HolZero.zeroVal (α := BitVec 8))) scH).1 →
          MRelStep SR Eq
            ((holBind (Schedule_A.schedule_switch_thread_fastfail s2H.cur_thread itH cpH tpH) fun fastfail =>
              holBind (holGets fun s => s.cur_domain) fun cur_dom =>
                holBind (holGets (Schedule_A.is_highest_prio cur_dom tpH)) fun highest =>
                  holIf (holConj fastfail (holNot highest))
                    (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue cand) (holKBind
                      (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                    (holIf (holConj (KHeap_A.schedulable s2H.cur_thread s2H) (holEq cpH tpH))
                      (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_append cand) (holKBind
                        (holBind (KHeap_A.set_scheduler_action .choose_new_thread) (holKBind Schedule_A.schedule_choose_new_thread))))
                      (holBind (Schedule_A.guarded_switch_to cand) (holKBind (KHeap_A.set_scheduler_action .resume_cur_thread))))) sdH)
            ((do
              let fastfail ← scheduleSwitchThreadFastfail s2H.cur_thread itH cpH tpH
              let curDom ← NonDet.gets fun s : State ZL => s.curDomain
              let highest ← NonDet.gets fun s => decide (isHighestPrio curDom tpH s)
              if fastfail = true ∧ ¬highest = true then do
                tcbSchedAction tcbSchedEnqueue cand
                setSchedulerAction .chooseNewThread
                scheduleChooseNewThread
              else if KHeap_A.schedulable s2H.cur_thread s2H = true ∧ cpH = tpH then do
                tcbSchedAction tcbSchedAppend cand
                setSchedulerAction .chooseNewThread
                scheduleChooseNewThread
              else do
                guardedSwitchTo cand
                setSchedulerAction .resumeCurThread) sdL) := by
        intro cpH sdH sdL hsd hmd
        refine mrelStep_bind_mem (scheduleSwitchThreadFastfail_equiv s2H.cur_thread itH cpH tpH sdH sdL hsd)
          fun ffH ffL hff seH seL hse hme => ?_; subst hff
        refine mrelStep_bind_mem (mrel_gets (fun _ _ h => h.curDomain_eq.symm) seH seL hse)
          fun cdH cdL hcd sfH sfL hsf hmf => ?_; subst hcd
        refine mrelStep_bind_mem (mrel_gets (fun _ _ h => (Bool.eq_iff_iff.mpr (by
            rw [decide_eq_true_iff]; exact isHighestPrio_iff cdH tpH h))) sfH sfL hsf)
          fun hiH hiL hhi sgH sgL hsg hmg => ?_; subst hhi
        have ⟨hsw1, hsw2⟩ := hdomSwitch cand hact_eq saH hma itH sbH tpH scH cpH sdH ffH seH cdH sfH hiH sgH
          hmb hmc hmd hme hmf hmg
        by_cases h1 : holConj ffH (holNot hiH) = true
        · have h1L : ffH = true ∧ ¬hiH = true := by simpa [holConj_eq_true, holNot_eq_true] using h1
          rw [h1, holIf_true, ite_eq_left h1L]
          refine mrelStep_bind_mem (tcbSchedAction_equiv tcbSchedEnqueue_eq cand sgH sgL hsg)
            fun uh _ _ shH shL hsh hmh => ?_
          cases uh
          refine mrelStep_bind_mem (setSchedulerAction_equiv .choose_new_thread shH shL hsh)
            fun ui _ _ siH siL hsi hmi => ?_
          cases ui
          exact scheduleChooseNewThread_equiv hc hop hsi (hsw1 h1 shH hmh siH hmi)
        · have h1F : holConj ffH (holNot hiH) = false := Bool.eq_false_iff.mpr h1
          have h1LF : ¬(ffH = true ∧ ¬hiH = true) := by simpa [holConj_eq_true, holNot_eq_true] using h1
          rw [h1F, holIf_false, ite_eq_right h1LF]
          by_cases h2 : holConj (KHeap_A.schedulable s2H.cur_thread s2H) (holEq cpH tpH) = true
          · have h2L : KHeap_A.schedulable s2H.cur_thread s2H = true ∧ cpH = tpH := by
              simpa [holConj_eq_true, holEq_eq_true] using h2
            rw [h2, holIf_true, ite_eq_left h2L]
            refine mrelStep_bind_mem (tcbSchedAction_equiv tcbSchedAppend_eq cand sgH sgL hsg)
              fun uh _ _ shH shL hsh hmh => ?_
            cases uh
            refine mrelStep_bind_mem (setSchedulerAction_equiv .choose_new_thread shH shL hsh)
              fun ui _ _ siH siL hsi hmi => ?_
            cases ui
            exact scheduleChooseNewThread_equiv hc hop hsi (hsw2 h1F h2 shH hmh siH hmi)
          · have h2F : holConj (KHeap_A.schedulable s2H.cur_thread s2H) (holEq cpH tpH) = false :=
              Bool.eq_false_iff.mpr h2
            have h2LF : ¬(KHeap_A.schedulable s2H.cur_thread s2H = true ∧ cpH = tpH) := by
              simpa [holConj_eq_true, holEq_eq_true] using h2
            rw [h2F, holIf_false, ite_eq_right h2LF]
            exact (mrel_kbind (guardedSwitchTo_equiv hc hop cand)
              (setSchedulerAction_equiv .resume_cur_thread)) sgH sgL hsg
      by_cases hci : s2H.cur_thread = itH
      · have hF : holNot (holEq s2H.cur_thread itH) = false := by simp [holNot, holEq, hci]
        rw [hF, holIf_false, ite_eq_right_iff.mpr (fun h => absurd hci h)]
        refine mrelStep_bind_mem
          (mrel_return (Rs := SR) (Ra := Eq) (aH := HolZero.zeroVal (α := BitVec 8)) (aL := (0 : BitVec 8)) rfl scH scL hsc)
          fun cpH cpL hcp sdH sdL hsd hmd => ?_
        subst hcp
        exact hcont cpH sdH sdL hsd (by rw [hF, holIf_false]; exact hmd)
      · have hT : holNot (holEq s2H.cur_thread itH) = true := by simp [holNot, holEq, hci]
        rw [hT, holIf_true, ite_eq_left_iff.mpr (fun h => absurd hci h)]
        refine mrelStep_bind_mem (threadGet_equiv (fun _ => rfl) s2H.cur_thread scH scL hsc)
          fun cpH cpL hcp sdH sdL hsd hmd => ?_
        subst hcp
        exact hcont cpH sdH sdL hsd (by rw [hT, holIf_true]; exact hmd)
    refine mrelStep_bind_mem hbranch fun _ _ _ s3H s3L hs3 hm3 => ?_
    exact scAndTimer_equiv hc hop hs3 (hswAll s3H (Or.inr (Or.inr ⟨cand, hact_eq, hm3⟩)))

/-! ## Patched `sched_context_yield_to_p` & `invoke_sched_context_p` (composing `complete_yield_to_p`) -/

def sched_context_yield_to_p (sc_ptr : ObjRef) : HolNonDet (Structures_A.state ZH) (List Word) :=
  holBind (KHeap_A.get_sc_obj_ref Structures_A.sched_context_ext.sc_yield_from sc_ptr) fun sc_yf_opt =>
    holBind (holWhen (holNot (holEq sc_yf_opt none))
      (holBind (complete_yield_to_p (holTheOpt sc_yf_opt)) (holKBind
        (holBind (KHeap_A.get_sc_obj_ref Structures_A.sched_context_ext.sc_yield_from sc_ptr) fun sc_yf_opt' =>
          holAssert (holEq sc_yf_opt' none))))) (holKBind
      (holBind (SchedContext_A.sched_context_resume sc_ptr) (holKBind
        (holBind (holBind (KHeap_A.get_sc_obj_ref Structures_A.sched_context_ext.sc_tcb sc_ptr) fun sc_tcb_opt =>
          holBind (holAssertOpt sc_tcb_opt) fun tcb_ptr =>
            holBind (holGets (KHeap_A.schedulable tcb_ptr)) fun sched =>
              holIf sched
                (holBind (holGets fun s => s.cur_thread) fun ct_ptr =>
                  holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority tcb_ptr) fun prios =>
                    holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_priority ct_ptr) fun ct_prios =>
                      holIf (holLt prios ct_prios)
                        (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_dequeue tcb_ptr) (holKBind
                          (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue tcb_ptr) (holKBind
                            (holReturn true)))))
                        (holBind (KHeap_A.thread_set (Structures_A.tcb.tcb_yield_to_update (fun _ => some sc_ptr)) ct_ptr) (holKBind
                          (holBind (KHeap_A.update_sched_context sc_ptr (Structures_A.sched_context.sc_yield_from_update (fun _ => some ct_ptr))) (holKBind
                            (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_dequeue tcb_ptr) (holKBind
                              (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue ct_ptr) (holKBind
                                (holBind (KHeap_A.tcb_sched_action KHeap_A.tcb_sched_enqueue tcb_ptr) (holKBind
                                  (holBind KHeap_A.reschedule_required (holKBind (holReturn false))))))))))))))
                (holReturn true)) fun return_now =>
          holIf return_now (SchedContext_A.return_consumed sc_ptr) (holReturn [])))))

def invoke_sched_context_p : Invocations_A.sched_context_invocation → HolNonDet (Structures_A.state ZH) (List Word)
  | .InvokeSchedContextConsumed sc_ptr => SchedContext_A.return_consumed sc_ptr
  | .InvokeSchedContextBind sc_ptr cap =>
    match cap with
    | .ThreadCap tcb_ptr => holBind (SchedContext_A.sched_context_bind_tcb sc_ptr tcb_ptr) (holKBind (holReturn []))
    | .NotificationCap ntfn _ _ => holBind (IpcCancel_A.sched_context_bind_ntfn sc_ptr ntfn) (holKBind (holReturn []))
    | _ => holFail
  | .InvokeSchedContextUnbindObject sc_ptr cap =>
    match cap with
    | .ThreadCap _ => holBind (IpcCancel_A.sched_context_unbind_tcb sc_ptr) (holKBind (holReturn []))
    | .NotificationCap _ _ _ => holBind (IpcCancel_A.sched_context_unbind_ntfn sc_ptr) (holKBind (holReturn []))
    | _ => holFail
  | .InvokeSchedContextUnbind sc_ptr =>
    holBind (IpcCancel_A.sched_context_unbind_all_tcbs sc_ptr) (holKBind
      (holBind (IpcCancel_A.sched_context_unbind_ntfn sc_ptr) (holKBind
        (holBind (IpcCancel_A.sched_context_unbind_reply sc_ptr) (holKBind (holReturn []))))))
  | .InvokeSchedContextYieldTo sc_ptr => sched_context_yield_to_p sc_ptr

theorem patched_schedContextYieldTo_equiv (hop : OpaqueRel RestRel) (scPtr : ObjRef) :
    MRel SR Eq
      (sched_context_yield_to_p scPtr) (Fl4SpecA64.schedContextYieldTo scPtr) := by
  unfold sched_context_yield_to_p Fl4SpecA64.schedContextYieldTo
  refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scPtr) fun yfH yfL hyf => ?_; subst hyf
  refine mrel_kbind (mrel_when (by simp [holNot_eq_true, holEq_eq_true]) (fun hne => by
    cases yfH with
    | none => exact absurd rfl hne
    | some yf =>
      simp only [holTheOpt, the]
      refine mrel_kbind (patched_completeYieldTo_equiv hop yf) ?_
      refine mrel_bind (getScObjRef_equiv (fun _ => rfl) scPtr) fun yf2H yf2L hyf2 => ?_; subst hyf2
      exact mrel_assert (by simp [holEq_eq_true]))) ?_
  refine mrel_kbind (schedContextResume_equiv hop scPtr) ?_
  refine mrel_bind (Ra := Eq) (by
    refine mrel_bind (getScObjRef_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) (fun _ => rfl) scPtr) fun tH tL ht => ?_; subst ht
    refine mrel_bind (mrel_assertOpt (Ra := Eq) (by cases tH <;> simp [OptRel])) fun tpH tpL htp => ?_; subst htp
    refine mrel_bind (mrel_gets (Rs := SR) (Ra := Eq) fun _ _ hs => (schedulable_eq hs tpH).symm) fun schH schL hsch => ?_; subst hsch
    refine mrel_if Iff.rfl (fun _ => ?_) (fun _ => mrel_return rfl)
    refine mrel_bind (mrel_gets fun _ _ hs => hs.curThread_eq.symm) fun ctH ctL hct => ?_; subst hct
    refine mrel_bind (threadGet_equiv (fun _ => rfl) tpH) fun pH pL hp => ?_; subst hp
    refine mrel_bind (threadGet_equiv (fun _ => rfl) ctH) fun cpH cpL hcp => ?_; subst hcp
    refine mrel_if (by simp [holLt_eq_true, HolOrd.ltVal])
      (fun _ =>
        mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tpH)
          (mrel_kbind (tcbSchedAction_equiv tcbSchedEnqueue_eq tpH) (mrel_return rfl)))
      (fun _ =>
        mrel_kbind (threadSet_equiv (fun _ => rfl) ctH)
          (mrel_kbind (updateSchedContext_equiv (fun _ => rfl) scPtr)
            (mrel_kbind (tcbSchedAction_equiv tcbSchedDequeue_eq tpH)
              (mrel_kbind (tcbSchedAction_equiv tcbSchedEnqueue_eq ctH)
                (mrel_kbind (tcbSchedAction_equiv tcbSchedEnqueue_eq tpH)
                  (mrel_kbind (rescheduleRequired_equiv hop) (mrel_return rfl))))))))
    fun rnH rnL hrn => ?_; subst hrn
  exact mrel_if Iff.rfl (fun _ => returnConsumed_equiv hop scPtr) (fun _ => mrel_return rfl)

theorem patched_invokeSchedContext_equiv (hop : OpaqueRel RestRel)
    (iv : Invocations_A.sched_context_invocation) :
    MRel SR Eq
      (invoke_sched_context_p iv) (Fl4SpecA64.invokeSchedContext (embSchedContextInv iv)) := by
  cases iv with
  | InvokeSchedContextConsumed scPtr => exact returnConsumed_equiv hop scPtr
  | InvokeSchedContextBind scPtr cap =>
    unfold invoke_sched_context_p Fl4SpecA64.invokeSchedContext embSchedContextInv
    cases cap <;> try exact mrel_fail
    · exact mrel_kbind (schedContextBindNtfn_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr _) (mrel_return rfl)
    · exact mrel_kbind (schedContextBindTcb_equiv hop scPtr _) (mrel_return rfl)
  | InvokeSchedContextUnbindObject scPtr cap =>
    unfold invoke_sched_context_p Fl4SpecA64.invokeSchedContext embSchedContextInv
    cases cap <;> try exact mrel_fail
    · exact mrel_kbind (schedContextUnbindNtfn_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr) (mrel_return rfl)
    · exact mrel_kbind (schedContextUnbindTcb_equiv hop scPtr) (mrel_return rfl)
  | InvokeSchedContextUnbind scPtr =>
    unfold invoke_sched_context_p Fl4SpecA64.invokeSchedContext embSchedContextInv
    exact mrel_kbind (schedContextUnbindAllTcbs_equiv hop scPtr)
      (mrel_kbind (schedContextUnbindNtfn_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr)
        (mrel_kbind (schedContextUnbindReply_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr) (mrel_return rfl)))
  | InvokeSchedContextYieldTo scPtr => exact patched_schedContextYieldTo_equiv hop scPtr

end SchedMonad

end
end L4vRefA64.Equiv.Schedule
