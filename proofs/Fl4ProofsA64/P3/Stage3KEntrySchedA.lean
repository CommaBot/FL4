/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 1): **the record across `schedule`**.

`JStage3A.acrossSchedA`: from the record at the entry (for A64 P1's walk of `schedule`), the record and `FireRecA` at
the post-fire state `σ1`, the schedule tail `σ1 → τ` with its footprint (`MFrA`, `SchedFrameA`, `schedule_exitA`) and
`YieldQueueRelA` at `τ`, the record holds at `τ`, at a hardware root related to the new arch state.
The schedule may advance the domain (`next_domain`): the record's `domOK` at `τ` is the refinement's `NdOKA`
(`schedule_exitA`), and the record step is taken over the write set widened by the domain-schedule words `DomW`
(`JStage3A.of_schedWrD`, `j57_stepDA`, `ent_stepDA`).

Named premises:
* [P] `ArRootKeepA ar AR` (`scheduleRecA`): the root writes, `set_deadline` and `send_reschedule` keep the arch
  state `AR`-related to some hardware root (`AR` is the platform's abstract relation).
* [J] `hC` (the weakened `ct_not_in_q` at the post-fire record, `JStage3A.sinv.ctQ` since record edit #8a).

New module.
-/
import Fl4ProofsA64.P3.Stage3IdleSchedA
import Fl4ProofsA64.P3.Stage3SchedTailQA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.Stage3SchedBindA
import Fl4ProofsA64.P3.Stage3SchedCtQA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.DelPoolKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The scheduler inputs at the fired state**: `ScheduleInputsA`'s `selection` / `tail` asked only at states
carrying the fire step's predicate `FF`, together with the frame of the release walk (and of the selection). -/
structure ScheduleFiredInputsA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (a : A)
    (σ : State Unit) (ar : machine.Arch A) (timer : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView)
    (AR : A → HwRootA → Prop) (FF : S → S → State Unit → State Unit → Prop) : Prop where
  oneDomain : numDomains = 1
  minAgree : fl4MinBudget = MIN_BUDGET
  selection : ∀ (r : S × A) s1 σ1 σ2 Q R,
    FF s s1 σ σ1 → sched.awaken st ar s a = ok r →
    fl4TimerFires σ σ1 → awaken (Z := Unit) σ1 = ({((), σ2)}, False) →
    YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ2 →
    MFrA (st := st) Z m s1 r.1 σ1 σ2 →
    ScheduleSelectionInputsA (st := st) {Z with Q := Q, R := R} m κ r.1 r.2 σ2 AR
  tail : ∀ (start selected : S × A) s1 σ1 σ2 σ3 Q R Q',
    FF s s1 σ σ1 → sched.awaken st ar s a = ok start →
    scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected →
    fl4TimerFires σ σ1 → awaken (Z := Unit) σ1 = ({((), σ2)}, False) →
    MFrA (st := st) Z m s1 start.1 σ1 σ2 →
    fl4SelectAction layout.NUM_DOMAIN_SCHEDULES.val σ2 = ({((), σ3)}, False) →
    MFrDA (st := st) {Z with Q := Q, R := R} m start.1 selected.1 σ2 σ3 →
    YieldQueueRelA (st := st) {Z with Q := Q', R := R, curOf := Function.update Z.curOf m.curCore σ3.curThread}
      m κ selected.1 σ3 →
    ScheduleTailInputsA (st := st) {Z with Q := Q', R := R, curOf := Function.update Z.curOf m.curCore σ3.curThread}
      m κ selected.1 selected.2 σ3 ar timer view

/-- **The scheduler with its post-fire state, footprint and spec frame**, from the inputs at the fired state:
`schedule_tailMemA` and `schedule_stepA` together, and the other cores' current threads are kept. -/
theorem schedule_exitFA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {tm : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    {FF : S → S → State Unit → State Unit → Prop}
    (inputs : ScheduleFiredInputsA (st := st) Z m κ s a σ ar tm view AR FF)
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ s1 σ1 τ Q R Tcur Ccur,
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ∧
      MFrDA (st := st) Z m s1 r.1 σ1 τ ∧ SchedFrameA σ1 τ ∧ (∀ k, k ≠ m.curCore → Tcur k = Z.curOf k) ∧
      (∀ Q' R', SchedSRN st {Z with Q := Q', R := R'} m κ s1 σ1 → NdOKA (st := st) s1 σ1 →
        NdOKA (st := st) r.1 τ) ⦄ := by
  rw [schedule_phasesA]
  refine WP.spec_bind (reachedResultA (awaken_stepA fireF)) ?_
  rintro ⟨sA, aA⟩ ⟨wake, sF, σ1, σ2, Q, R, FFh, fires, waking, wakeRel, Fa, Sa⟩
  simp only [uncurry_apply_pair]
  have steps := inputs.selection (sA, aA) sF σ1 σ2 Q R FFh wake fires waking wakeRel Fa
  refine WP.spec_bind (reachedResultA (select_action_refinesA wakeRel P steps.action steps.domain steps.roots)) ?_
  rintro ⟨s2, a2⟩ ⟨selected, σ3, Q', _, selection, _, H2, frame, ndSel⟩
  simp only [uncurry_apply_pair]
  have ready := inputs.tail (sA, aA) (s2, a2) sF σ1 σ2 σ3 Q R Q' FFh wake selected fires waking Fa selection frame H2
  refine WP.spec_mono (schedule_tail_refinesA H2 view inputs.oneDomain inputs.minAgree ready) ?_
  rintro r ⟨τ, C, tail, H3, Ftail⟩
  have ndTail : ∀ Q'' R'', SchedSRN st {Z with Q := Q'', R := R''} m κ sF σ1 → NdOKA (st := st) sF σ1 →
      NdOKA (st := st) r.1 τ := fun _ _ HF N0 => by
    have NA : NdOKA (st := st) sA σ2 :=
      N0.keepS HF (domKeep_ofQA _ waking) Fa.wr.1 Fa.wr.2.1 fun b hb hd => Fa.wr.2.2 b hb fun h => by
        refine stepW_domA HF (Or.inl ?_) hd
        exact h
    have D : DomKeepA σ3 τ :=
      ((inferInstance : QInst (setSchedulerAction (Z := Unit) .resumeCurThread >>= fun _ => fl4ScAndTimer view)).pres
        σ3 _ tail).dom
    exact NdOKA.keepF (st := st) (ndSel NA) D H2.sched.toSchedSRN Ftail
  refine ⟨sF, σ1, τ, Q', R, _, C, FFh, fires, ?_, H3, ?_, ?_, fun k hk => Function.update_of_ne hk _ _, ndTail⟩
  · unfold SchedTail
    rw [nd_bind_oneSc waking, nd_bind_oneSc (checkDomainTime_single_specA σ2 inputs.oneDomain)]
    unfold fl4SelectThread
    rw [nd_bind_assocSc, nd_bind_oneSc selection]
    exact tail
  · exact (Fa.transD frame rfl rfl).transA Ftail rfl rfl
  · have Sb : SchedFrameA σ2 σ3 := by
      have hm : ((), σ3) ∈ (fl4SelectAction (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ2).1 := by
        rw [selection]; exact Set.mem_singleton _
      exact fl4SelectAction_presA _ σ2 _ hm
    have Sc : SchedFrameA σ3 τ :=
      (inferInstance : SPresInst (setSchedulerAction (Z := Unit) .resumeCurThread >>= fun _ => fl4ScAndTimer view)).pres
        σ3 _ tail
    exact PreO.trans Sa (PreO.trans Sb Sc)

/-- `schedule_exitFA` with the inputs asked at every post-fire state. -/
theorem schedule_exitA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {tm : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    {FF : S → S → State Unit → State Unit → Prop}
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ s1 σ1 τ Q R Tcur Ccur,
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ∧
      MFrDA (st := st) Z m s1 r.1 σ1 τ ∧ SchedFrameA σ1 τ ∧ (∀ k, k ≠ m.curCore → Tcur k = Z.curOf k) ∧
      (∀ Q' R', SchedSRN st {Z with Q := Q', R := R'} m κ s1 σ1 → NdOKA (st := st) s1 σ1 →
        NdOKA (st := st) r.1 τ) ⦄ :=
  schedule_exitFA P view ⟨inputs.oneDomain, inputs.minAgree,
    fun r _ σ1 σ2 Q R _ wake fires waking H2 _ => inputs.selection r σ1 σ2 Q R wake fires waking H2,
    fun start selected _ σ1 σ2 σ3 Q R Q' _ wake sel fires waking _ selection frame H3 =>
      inputs.tail start selected σ1 σ2 σ3 Q R Q' wake sel fires waking selection frame H3⟩ fireF

/-! ## Words off the scheduler write set -/

/-- A scheduler write inside a typed object that is not an IRQ-node slot is one of a TCB's four scheduler words. -/
theorem mwr_inThA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA} (hp : Z.th p = some k) (hk : k ≠ .cnode 0)
    (lo : p.val ≤ b.val) (hi : b.val < p.val + k.size) (h : MWrA (st := st) Z m σ s b) :
    k = .tcb ∧ (b.val - p.val = 3464 ∨ b.val - p.val = 3480 ∨ b.val - p.val = 3488 ∨ b.val - p.val = 3592) := by
  have ni : ¬ IrqNodeA (L.ksb s) p := by
    rintro ⟨i, hi, e⟩
    rw [e, H.place.irq i hi] at hp
    exact hk (Option.some.inj hp).symm
  rcases h with ⟨c, hc, x, n, hx, hin⟩ | h | ⟨u, hu, e⟩
  · rcases (H.scp.out c hc x n hx b hin).1 p k hp with h | h <;> omega
  · have ks := SKsA.ks h
    rcases H.place.ks p k hp ni with h | h <;> omega
  · have hin := H.swr_tcb_in hu e
    have hu' := (H.thT u).2 hu
    by_cases c : u = p
    · subst c
      rw [hu'] at hp
      refine ⟨(Option.some.inj hp).symm, ?_⟩
      have hfit := (H.core.tcbs u hu).fits
      have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := by
        intro K hK; rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      rcases e with e | e | e | e
      · change b = wa u 3464#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3480#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3488#u64 at e
        rw [e, hv _ (by simp)]; simp
      · change b = wa u 3592#u64 at e
        rw [e, hv _ (by simp)]; simp
    · have sz : ObjKindA.tcb.size = 4096 := rfl
      rcases H.place.apart u p _ _ hu' hp c with h | h <;> omega

/-- A TCB word other than the four scheduler words is off the scheduler write set. -/
theorem tcbK_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) : ¬ MWrA (st := st) Z m σ s (wa t K) := by
  intro w
  have hv : (wa t K).val = t.val + K.val := field_val (H.core.tcbs t ht) hK
  have sz : ObjKindA.tcb.size = 4096 := rfl
  have := (mwr_inThA H ((H.thT t).2 ht) (by intro e; cases e) (by omega) (by omega) w).2
  omega

/-- A word of an `other` object is off the scheduler write set. -/
theorem other_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {len : Nat} (hp : Z.th p = some (.other len))
    (lo : p.val ≤ b.val) (hi : b.val < p.val + len) : ¬ MWrA (st := st) Z m σ s b := fun w => by
  have := (mwr_inThA H hp (by intro e; cases e) lo hi w).1
  cases this

/-- The notification relation's footprint is off the scheduler write set. -/
theorem nfoot_offMWrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {N : Set U64}
    (H : SchedSRN st Z m κ s σ) (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact other_offMWrA H (hN n hn) hlo (by omega)
  have hta := H.core.tcbs t ht
  rcases h with h | h | h | h | h | h <;> rw [h] <;>
    simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq, Notif.prevEp_eq] <;>
    exact tcbK_offMWrA H ht (by simp) (by simp)

/-! ## The record at a new hardware root -/

/-- **`JStage3A` at a new arch state and hardware root**: nothing else changes. -/
theorem JStage3A.of_hwA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {s : S} {a a' : A}
    {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {hw : HwRootA} (har : AR a' hw) :
    JStage3A st AR { Z with hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a' σ m := by
  have w : WritesIn st s s (fun _ => False) := WritesIn.refl s _
  have hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, False → VsR (L.ksb s) Pt b := fun _ _ _ _ _ h => h.elim
  obtain ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ := J.j7
  exact JStage3A.of_vsWrite (hw := hw) (a' := a') J w hP (fun _ h => h.elim) (VsSpecA.refl' σ) (fun _ _ _ h => h)
    (JAtZAX.of_hwA J.j har) J.sys J.vsOk J.bufVs J.sq J.poolOff J.unmPt.hwA J.j5
    ⟨Pt, Ub, vr, pn, arm, capc, vc, df, hicap, link, vcks, fu, ual, vcu, R⟩ J.symL J.j5.2.1

/-! ## The arch relation across `schedule` -/

/-- **[P] The arch operations of `schedule` after the timer pass keep the arch state related** to some hardware root
(`MRKeepA` style, over every arch state; `AR` is the platform's abstract relation). -/
structure ArRootKeepA {A C : Type} (arI : machine.Arch A) (AR : A → C → Prop) : Prop where
  set_vspace : ∀ a x y c, AR a c → arI.set_vspace a x y ⦃ a' => ∃ c', AR a' c' ⦄
  set_stage2_vspace : ∀ a x y c, AR a c → arI.set_stage2_vspace a x y ⦃ a' => ∃ c', AR a' c' ⦄
  set_high_vspace : ∀ a x y c, AR a c → arI.set_high_vspace a x y ⦃ a' => ∃ c', AR a' c' ⦄
  set_deadline : ∀ a d c, AR a c → arI.set_deadline a d ⦃ a' => ∃ c', AR a' c' ⦄
  send_reschedule : ∀ a x c, AR a c → arI.send_reschedule a x ⦃ a' => ∃ c', AR a' c' ⦄

/-- Every returning run of `r` ends in an arch state satisfying `P`. -/
def AKA {S A : Type} (P : A → Prop) (r : Result (S × A)) : Prop := ∀ v, r = ok v → P v.2

namespace AKA
variable {S A : Type} {P : A → Prop}

theorem ret (s : S) {a : A} (h : P a) : AKA P (ok (s, a)) := fun v e => by
  rw [← ok_inj_ff e]; exact h

theorem bind {α : Type} {m : Result α} {f : α → Result (S × A)} (h : ∀ x, AKA P (f x)) :
    AKA P (Std.bind m f) := fun v e => by
  obtain ⟨x, -, e⟩ := bind_eq_ok e
  exact h x v e

theorem arch {m : Result A} {f : A → Result (S × A)} (h : ∀ a, m = ok a → P a) (k : ∀ a, P a → AKA P (f a)) :
    AKA P (Std.bind m f) := fun v e => by
  obtain ⟨x, ex, e⟩ := bind_eq_ok e
  exact k x (h x ex) v e

theorem step {S' : Type} {m : Result (S' × A)} {f : S' × A → Result (S × A)} (h : AKA P m)
    (k : ∀ s a, P a → AKA P (f (s, a))) : AKA P (Std.bind m f) := fun v e => by
  obtain ⟨⟨s, a⟩, ex, e⟩ := bind_eq_ok e
  exact k s a (h _ ex) v e

end AKA

theorem reachedA_of_specA {α : Type} {r : Result α} {Q : α → Prop} (h : r ⦃ Q ⦄) : ∀ v, r = ok v → Q v :=
  fun v e => by rw [e, WP.spec_ok] at h; exact h

section walk
variable {S A C : Type} (st : machine.Store S) {ar : machine.Arch A} {AR : A → C → Prop} (K : ArRootKeepA ar AR)
include K

local notation "P" => fun a => ∃ c, AR a c

theorem ArRootKeepA.vs {a : A} {x y : U64} (h : ∃ c, AR a c) : ∀ a', ar.set_vspace a x y = ok a' → ∃ c, AR a' c :=
  let ⟨c, h⟩ := h; reachedA_of_specA (K.set_vspace a x y c h)

theorem ArRootKeepA.s2 {a : A} {x y : U64} (h : ∃ c, AR a c) :
    ∀ a', ar.set_stage2_vspace a x y = ok a' → ∃ c, AR a' c :=
  let ⟨c, h⟩ := h; reachedA_of_specA (K.set_stage2_vspace a x y c h)

theorem ArRootKeepA.hi {a : A} {x y : U64} (h : ∃ c, AR a c) :
    ∀ a', ar.set_high_vspace a x y = ok a' → ∃ c, AR a' c :=
  let ⟨c, h⟩ := h; reachedA_of_specA (K.set_high_vspace a x y c h)

theorem ArRootKeepA.pair {a : A} {x y z : U64} {q : Prop} [Decidable q] (h : ∃ c, AR a c) :
    ∀ a', (if q then (do let a2 ← ar.set_high_vspace a 0#u64 y; ar.set_vspace a2 x y)
      else (do let a2 ← ar.set_vspace a x y; ar.set_high_vspace a2 z y)) = ok a' → ∃ c, AR a' c := by
  intro a' e
  split at e
  · obtain ⟨a2, e2, e⟩ := bind_eq_ok e
    exact K.vs (K.hi h _ e2) _ e
  · obtain ⟨a2, e2, e⟩ := bind_eq_ok e
    exact K.hi (K.vs h _ e2) _ e

theorem ArRootKeepA.kroot (s : S) {a : A} (h : ∃ c, AR a c) : AKA P (vspace.set_kernel_vm_root st ar s a) := by
  unfold vspace.set_kernel_vm_root
  exact AKA.bind fun _ => AKA.arch (K.hi h) fun _ h => AKA.arch (K.vs h) fun _ h => AKA.ret _ h

theorem ArRootKeepA.stage2 (s : S) {a : A} (t : U64) (h : ∃ c, AR a c) :
    AKA P (vspace.set_stage2_root st ar s a t) := by
  unfold vspace.set_stage2_root
  refine AKA.bind fun _ => AKA.bind fun c => ?_
  cases c
  all_goals
    repeat' (first
      | exact AKA.ret _ h
      | exact AKA.arch (K.s2 h) fun _ h' => AKA.ret _ h'
      | refine AKA.bind fun _ => ?_
      | split)

theorem ArRootKeepA.vmRoot (s : S) {a : A} (t : U64) (h : ∃ c, AR a c) :
    AKA P (vspace.set_vm_root st ar s a t) := by
  unfold vspace.set_vm_root
  refine AKA.bind fun i => ?_
  split
  · exact AKA.step (K.kroot st _ h) fun s1 a1 h1 => K.stage2 st _ _ h1
  refine AKA.bind fun _ => AKA.bind fun c => ?_
  refine AKA.step ?_ fun s2 a1 h1 => ?_
  · cases c
    all_goals
      repeat' (first
        | exact K.kroot st _ h
        | exact AKA.ret _ h
        | refine AKA.arch (K.pair h) fun _ h' => AKA.ret _ h'
        | refine AKA.arch (K.hi h) fun _ h' => AKA.arch (K.vs h') fun _ h'' => AKA.ret _ h''
        | refine AKA.bind fun _ => ?_
        | split)
  · try simp only [uncurry_apply_pair]
    repeat' (first
      | exact AKA.ret _ h1
      | exact K.stage2 st _ _ h1
      | refine AKA.bind fun _ => ?_
      | split)

theorem ArRootKeepA.switchT (s : S) {a : A} (t : U64) (h : ∃ c, AR a c) :
    AKA P (sched.switch_to_thread st ar s a t) := by
  unfold sched.switch_to_thread
  exact AKA.step (K.vmRoot st _ _ h) fun _ _ h => AKA.bind fun _ => AKA.bind fun _ => AKA.ret _ h

theorem ArRootKeepA.chooseNew (s : S) {a : A} (h : ∃ c, AR a c) :
    AKA P (sched.schedule_choose_new_thread st ar s a) := by
  unfold sched.schedule_choose_new_thread sched.choose_thread
  refine AKA.bind fun _ => AKA.bind fun _ => AKA.bind fun _ => AKA.bind fun _ => AKA.bind fun _ =>
    AKA.bind fun _ => AKA.bind fun _ => ?_
  split
  · exact AKA.bind fun _ => AKA.bind fun _ => AKA.bind fun _ => K.switchT st _ _ h
  · unfold sched.switch_to_idle_thread
    exact AKA.bind fun _ => AKA.step (K.kroot st _ h) fun _ _ h => AKA.bind fun _ => AKA.ret _ h

theorem ArRootKeepA.nextIrq (s : S) {a : A} (h : ∃ c, AR a c) : AKA P (sched.set_next_interrupt st ar s a) := by
  unfold sched.set_next_interrupt
  have dl : ∀ d a', ar.set_deadline a d = ok a' → ∃ c, AR a' c := fun d =>
    let ⟨c, h⟩ := h; reachedA_of_specA (K.set_deadline a d c h)
  repeat' (first
    | exact AKA.ret _ h
    | exact AKA.arch (dl _) fun _ h' => AKA.ret _ h'
    | refine AKA.bind fun _ => ?_
    | split)

theorem ArRootKeepA.pending (s : S) {a : A} (h : ∃ c, AR a c) : AKA P (smp.send_pending st ar s a) := by
  unfold smp.send_pending
  have sr : ∀ x a', ar.send_reschedule a x = ok a' → ∃ c, AR a' c := fun x =>
    let ⟨c, h⟩ := h; reachedA_of_specA (K.send_reschedule a x c h)
  repeat' (first
    | exact AKA.ret _ h
    | exact AKA.arch (sr _) fun _ h' => AKA.ret _ h'
    | refine AKA.bind fun _ => ?_
    | split)

/-- **`schedule` after the timer pass keeps the arch state related.** -/
theorem ArRootKeepA.schedule {s : S} {a : A} {f v : S × A} (fire : timer.fire st ar s a = ok f)
    (h : ∃ c, AR f.2 c) (run : sched.schedule st ar s a = ok v) : ∃ c, AR v.2 c := by
  refine (?_ : AKA P (sched.schedule st ar s a)) v run
  unfold sched.schedule sched.awaken
  rw [fire]
  simp only [bind_ok]
  obtain ⟨s1, a1⟩ := f
  try simp only [uncurry_apply_pair]
  refine AKA.step (AKA.bind fun _ => AKA.ret _ h) fun s2 a2 h2 => ?_
  try simp only [uncurry_apply_pair]
  refine AKA.bind fun _ => AKA.bind fun act => ?_
  refine AKA.step ?_ fun s3 a3 h3 => ?_
  · repeat' (first
      | exact AKA.ret _ h2
      | exact K.chooseNew st _ h2
      | exact K.switchT st _ _ h2
      | refine AKA.bind fun _ => ?_
      | split)
  · try simp only [uncurry_apply_pair]
    refine AKA.bind fun _ => AKA.step ?_ fun s5 a5 h5 => ?_
    · unfold sched.switch_sched_context
      repeat' (first
        | exact AKA.ret _ h3
        | refine AKA.bind fun _ => ?_)
    try simp only [uncurry_apply_pair]
    refine AKA.bind fun _ => AKA.bind fun _ => AKA.step ?_ fun _ _ h6 => ?_
    · split
      · exact AKA.step (K.nextIrq st _ h5) fun _ _ h => AKA.bind fun _ => AKA.ret _ h
      · exact AKA.ret _ h5
    try simp only [uncurry_apply_pair]
    exact K.pending st _ h6

end walk

/-! ## The record across `schedule` -/

/-! ## Footprints off the domain-schedule words, and the record steps over the wider write set -/

/-- A word of a typed object that is not an IRQ-node slot is off `DomW`. -/
theorem th_domA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA} (hp : Z.th p = some k) (hk : k ≠ .cnode 0)
    (lo : p.val ≤ b.val) (hi : b.val < p.val + k.size) : ¬ DomW (L.ksb s) b := by
  intro hd
  have := H.place.ks p k hp (fun hn => hk (H.place.irqK hp hn))
  have hksz : ksSizeA = 788736 := rfl
  unfold DomW at hd
  omega

/-- A word of a TCB of `T` is off `DomW` (from the scheduler relation). -/
theorem tcbK_domSA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) : ¬ DomW (L.ksb s) (wa t K) := by
  have hv : (wa t K).val = t.val + K.val := field_val (H.core.tcbs t ht) hK
  have sz : ObjKindA.tcb.size = 4096 := rfl
  exact th_domA H ((H.thT t).2 ht) (by intro e; cases e) (by omega) (by omega)

/-- The notification relation's footprint is off `DomW`. -/
theorem nfoot_domA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {N : Set U64}
    (H : SchedSRN st Z m κ s σ) (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ DomW (L.ksb s) b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact th_domA H (hN n hn) (by intro e; cases e) hlo (show b.val < n.val + 64 by omega)
  have hta := H.core.tcbs t ht
  rcases h with h | h | h | h | h | h <;> rw [h] <;>
    simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq, Notif.prevEp_eq] <;>
    exact tcbK_domSA H ht (by simp)

/-- The endpoint relation's footprint is off `DomW`. -/
theorem efoot_domA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {N E R : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) {b : U64}
    (hb : EFoot Z.T E R Bf b) : ¬ DomW (L.ksb s) b := by
  have sz : ObjKindA.tcb.size = 4096 := rfl
  rcases hb with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h
  · exact th_domA H (P.endpoint e he) (by intro e; cases e) (by omega) (show b.val < e.val + 16 by omega)
  · exact th_domA H (P.reply r hr) (by intro e; cases e) (by omega) (show b.val < r.val + 32 by omega)
  · obtain ⟨hlo, hoff⟩ := h
    unfold TOffN at hoff
    exact th_domA H ((H.thT t).2 ht) (by intro e; cases e) hlo (by omega)
  · unfold TL at h
    exact th_domA H ((H.thT t).2 ht) (by intro e; cases e) (by omega) (by omega)
  · obtain ⟨p, len, hp, hlo, hhi⟩ := P.buffer b h
    exact th_domA H hp (by intro e; cases e) hlo hhi

set_option maxHeartbeats 1000000 in
/-- `j57_stepNWA` over a scheduler step that may write the domain-schedule words. -/
theorem JStage3A.j57_stepDA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {s s' : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepWA (st := st) Z m σ s b ∨ DomW (L.ksb s) b)) (σ' : State Unit) :
    J5A st Z H OS s' σ' m ∧ J7A st (J7R2A st ar nA) Z H OS s' σ' m := by
  have osk := J.osKeep_stepDA w
  have kb : L.ksb s' = L.ksb s := w.1
  have irqW : ∀ i : U64, i.val < 5376 →
      L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) := by
    intro i hi
    have hv := irqWordA_val J.sr.ksFit hi
    have hkb := J.sr.toSchedSRN.ksb_al
    refine w.mem_eq ?_ (fun h => h.elim (J.irq_offStepA hi) (J.irq_domA hi))
    show (irqWordA (L.ksb s) i).val % 8 = 0
    unfold Aligned at hkb
    omega
  refine ⟨J.j5_keepA osk kb irqW σ', J7PpKA.keep (st := st) _ _ _ _ _ σ σ' _ J.j7 kb osk ?_⟩
  intro Pt Ub vr b hb
  refine w.mem_eq (vr.al _ hb) (fun h' => h'.elim ?_ (J.omega_domA (vr.ks b hb)))
  by_cases h : AsW (L.ksb s) b
  · obtain ⟨o, o1, o2, -, e⟩ := h
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepA (by omega) (by omega)
  · exact J.vsr_offStepA vr hb h

/-- `ent_stepNWA` over a scheduler step that may write the domain-schedule words. -/
theorem JStage3A.ent_stepDA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {nA : U64} {s s' : S} {a : A} {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepWA (st := st) Z m σ s b ∨ DomW (L.ksb s) b))
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' := by
  have kb : L.ksb s' = L.ksb s := w.1
  refine ppEntA3 J.sys.ent blk kb (utVsPt_keepA J.sys.ent.vs kb fun b hb => ?_).1
  have vr := J.vsOk
  refine w.mem_eq (vr.al _ hb) (fun h' => h'.elim ?_ (J.omega_domA (vr.ks b hb)))
  by_cases h : AsW (L.ksb s) b
  · obtain ⟨o, o1, o2, -, e⟩ := h
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepA (by omega) (by omega)
  · exact J.vsr_offStepA vr hb h

set_option maxHeartbeats 4000000 in
/-- **The record across `schedule`** (module docstring). -/
theorem JStage3A.acrossSchedA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s s1 s' : S} {a a1 a' : A} {σ σ1 τ : State Unit} {m : McState}
    {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hcore : m.curCore < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {Qf : U64 → U64 → List U64} {Rf : U64 → List U64}
    (J1 : JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
      fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m)
    (R1 : FireRecA σ1)
    (hC : σ1.schedulerAction = .resumeCurThread → ∀ d p, σ1.curThread ∉ σ1.readyQueues d p)
    (run : sched.schedule st ar s a = ok (s', a'))
    (tail : ((), τ) ∈ (SchedTail kLimitA view σ1).1)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {Tcur Ccur : Fl4SpecA64.CoreId → ObjRef}
    (H3 : YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ s' τ)
    (FD : MFrDA (st := st) { Z with Q := Qf, R := Rf } m s1 s' σ1 τ) (SF : SchedFrameA σ1 τ)
    (hdom : NdOKA (st := st) s' τ)
    (hcurOf : ∀ k, k ≠ m.curCore → Tcur k = Z.curOf k)
    {hw : HwRootA} (har : AR a' hw) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
      N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m := by
  -- A64 P1's walk of the whole `schedule`, from the entry record
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  have W : SW st H Z.Cs OS Z.V ia ie Ac s s' := by
    obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
    have I := J.delIn hA hPl W
    have h := sched.schedule.sw (st := st) (ar := ar) hA a I J.sys.sysl J.symL J.blkA hc0 J.ko
      (J.tcbs ▸ J.runVcpu)
    rw [run, WP.spec_ok] at h
    simpa only [WP.uncurry'_pair] using h
  have SB : SBindA σ1 τ := schedTail_bindA _ _ tail
  obtain ⟨fia, own⟩ := schedTail_ctQ _ _ R1 hC tail
  have hc : HcA τ := by
    have h := fl4ScAndTimer_hc view
    obtain ⟨⟨⟨⟩, σ2⟩, -, t⟩ := mem_bindA.1 tail
    obtain ⟨⟨⟨⟩, σ3⟩, -, t⟩ := mem_bindA.1 t
    obtain ⟨⟨⟨⟩, σ4⟩, -, t⟩ := mem_bindA.1 t
    exact h σ4 trivial _ t
  have SK : SKeepA σ1 τ := FD.keep
  have HS : SpecSchedA σ1 τ := SF.1
  have SSz : SSzA σ1 τ := SF.2.1
  have hum := SF.2.2
  -- the TCBs are kept
  have tK : ∀ p x, σ1.kheap p = some (.tcb x) → τ.kheap p = some (.tcb x) := fun p x h => by
    obtain ⟨y, hy, o, e⟩ := SK.tcb p x h
    obtain ⟨x0, h0, es⟩ := SB.tcb p y hy
    rw [h] at h0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj h0)
    have : y = x := by
      subst e
      cases x
      simp only at es ⊢
      rw [es]
    rw [hy, this]
  have tB : ∀ p x, τ.kheap p = some (.tcb x) → σ1.kheap p = some (.tcb x) := fun p x h => by
    obtain ⟨y, hy⟩ := HS.tcbBack h
    rw [tK p y hy] at h
    rw [hy, KernelObject.tcb.inj (Option.some.inj h)]
  have scF : ∀ p x k, σ1.kheap p = some (.schedContext x k) →
      ∃ y, τ.kheap p = some (.schedContext y k) ∧ y.scReplies = x.scReplies ∧ y.scTcb = x.scTcb := by
    intro p x k h
    have : ∃ y j, τ.kheap p = some (.schedContext y j) := by
      rcases HS.kh p with e | ⟨u, u', e1, -⟩ | ⟨o, o', e1, e2, f⟩
      · exact ⟨x, k, e.trans h⟩
      · rw [h] at e1; cases e1
      · rw [h] at e1; cases e1
        rcases f with ⟨_, _, y', n', -, rfl⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
        · exact ⟨y', n', e2⟩
        all_goals cases e
    obtain ⟨y, j, hy⟩ := this
    obtain ⟨y0, h0, r, t⟩ := SB.sc p y j hy
    rw [h] at h0
    have h1 := Option.some.inj h0
    injection h1 with e1 e2
    subst e1 e2
    exact ⟨y, hy, r, t⟩
  -- the write set
  have w : WritesIn st s1 s' (fun b => SchedStepWA (st := st) { Z with Q := Qf, R := Rf } m σ1 s1 b ∨
      DomW (L.ksb s1) b) :=
    FD.wr.mono fun _ h => h.elim (fun h => Or.inl (schedStepW_mwr h)) Or.inr
  have N1 := J1.sr.toSchedSRN
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s1 (wa t K) :=
    fun t ht K h1 h2 h3 => FD.wr.mem_eq (field_aligned (N1.core.tcbs t ht) h1 h2)
      (fun h => h.elim (tcbK_offMWrA N1 ht h1 h3) (tcbK_domSA N1 ht h1))
  have kb : L.ksb s' = L.ksb s1 := FD.wr.1
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl := by
    obtain ⟨Q0, R0, h⟩ := W.1.blk.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H3.sched.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J1.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s1).val + 788736 ≤ 2 ^ 64 := J1.sys.ent.ksw
    have ev : (wa (L.ksb s1) (AtOff i)).val = (L.ksb s1).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s1 (wa (L.ksb s1) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (fun h => h.elim (J1.asid_offStepA (by omega) (by omega)) (asid_domA (by omega)))
      have h32 := J1.j.1.ksbAl
      show (wa (L.ksb s1) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have hP := J1.iplaced
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') τ := by
    exact J1.ep.frame hP.e (fun b ha hb => FD.wr.mem_eq ha fun h =>
      h.elim (endpFootOffWrite N1 J1.ipcPlace hb) (efoot_domA N1 J1.ipcPlace hb)) (epFrameOfMcsA (st := st) (s' := s1) N1 J1.ipcPlace (MFrA.ofParts (WritesIn.refl _ _) FD.keep FD.sz) hum).2
  have kv : Notif.KView σ1 τ := by
    refine ⟨fun p x hx => SK.obj p _ hx (by intro _ _ e; cases e) (by intro _ e; cases e), fun p x hx => ?_⟩
    exact ⟨x, tK p x hx, rfl, rfl, rfl⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') τ :=
    J1.ntfn.frame hP.n (fun b hb hf => FD.wr.mem_eq hb fun h =>
      h.elim (nfoot_offMWrA N1 J1.ipcPlace.notification hf) (nfoot_domA N1 J1.ipcPlace.notification hf)) kv
  have reply : ReplyStackRelA (L.mem s') Rp Z.C τ (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun c _ x k hk => ?_) (fun r hr x hx => ?_)
    · obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s1 (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine FD.wr.mem_eq ?_ (fun h => h.elim
          (other_offMWrA N1 (J1.ipcPlace.reply r hr) (by omega) (by omega))
          (th_domA N1 (J1.ipcPlace.reply r hr) (by intro e; cases e) (by omega)
            (show (wa r o).val < r.val + 32 by omega)))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    · obtain ⟨y, hy, r, -⟩ := scF _ _ _ hk
      exact ⟨y, k, hy, r⟩
    · obtain ⟨x0, h0⟩ := J1.ep.reply r hr
      have h1 := SK.obj _ _ h0.1 (by intro _ _ e; cases e) (by intro _ e; cases e)
      rw [h1] at hx
      obtain rfl := KernelObject.reply.inj (Option.some.inj hx)
      exact ⟨x0, h0.1, rfl⟩
  have bufCover : BufCover st Z.T Bf s' τ :=
    J1.bufCover_wA FD.wr (fun t ht K hK h => h.elim (tcbK_offMWrA N1 ht (by omega) (by omega))
        (tcbK_domSA N1 ht (by omega)))
      (fun p x h => ⟨x, tK p x h, rfl, rfl⟩)
  have bq : BlkQueuedA Z.T E N (L.mem s') τ :=
    J1.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u hu x hx => Or.inr ⟨x, tB _ x hx, rfl⟩)
      (fun p y h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
      (fun p y h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
  have rv : RunVcpuInv st Z.T s' := J1.runVcpu.rvSt fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp)
    · exact tw y hy 3672#u64 (by simp) (by simp) (by simp)
  have scCov : ScCovA Z.C m τ := fun p x k h => by
    obtain ⟨y, hy⟩ := SSz p x k h
    exact J1.scCov p y k hy
  have f3 : ∀ c < fl4A64Platform.numNodes, ∃ x, τ.kheap (m.idleThreadOf c) = some (.tcb x) ∧
      x.tcbState = .idleThreadState := fun c hc => by
    obtain ⟨x, hx, hs⟩ := J1.sidle.f3 c hc
    exact ⟨x, tK _ x hx, hs⟩
  have idle : τ.idleThread = σ1.idleThread := SB.idle
  have IK : IdleScK σ1 τ := schedTail_idleScA _ _ tail
  have sidle : SIdleA τ m fl4A64Platform.numNodes := by
    have vt : ∀ c < fl4A64Platform.numNodes,
        vtCapA τ (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA τ (m.idleThreadOf c) = none := fun c hc => by
      obtain ⟨x, hx, -⟩ := J1.sidle.f3 c hc
      exact idleVtSameA ((tK _ x hx).trans hx.symm) (J1.sidle.idleSlot c hc) (J1.sidle.idleBound c hc)
    refine ⟨f3, fun y k hy => ?_, fun p y k hy he => ?_, J1.sidle.f6.of_eq HS.specCapAt, fun y k hy => ?_,
      fun c hc => (vt c hc).1, fun c hc => (vt c hc).2⟩
    rotate_left 2
    · obtain ⟨z, hz, hm⟩ := IK.rm y k hy
      refine ⟨?_, (IK.rdy (J1.sidle.rdyA J1.sinv)).1 y k hy⟩
      have a := (J1.sidle.f7 z k hz).1
      unfold scActive at a ⊢; rw [hm]; exact a
    · obtain ⟨y0, h0, r, -⟩ := SB.sc _ y k hy
      rw [r]; exact J1.sidle.f4 y0 k h0
    · obtain ⟨y0, h0, -, t⟩ := SB.sc _ y k hy
      exact J1.sidle.f5 p y0 k h0 (by rw [← t, he, idle])
  have run3 := H3.sched.run
  have idleQ : ∀ d p, ∀ c < fl4A64Platform.numNodes, m.idleThreadOf c ∉ τ.readyQueues d p := by
    intro d p c hc hm
    obtain ⟨x, hx, hr⟩ := run3.1 d p _ hm
    obtain ⟨y, hy, hs⟩ := f3 c hc
    rw [hy] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    rw [hs] at hr
    cases hr
  have curT : τ.curThread = specPtr (L.curW s') := H3.sched.sch.curThread
  obtain ⟨xc, hxc, -⟩ := H3.sched.sch.tcb (L.curW s') H3.sched.curT
  have ctQ : ∀ d p, τ.curThread ∉ τ.readyQueues d p := by
    intro d p hm
    by_cases hd : d = 0
    swap
    · rw [H3.sched.rest.rqDom d p hd] at hm; cases hm
    subst hd
    have hpv : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val = p.toNat := by
      show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have hp256 : (⟨BitVec.ofNat 64 p.toNat⟩ : U64).val < 256 := by rw [hpv]; exact p.isLt
    have e := H3.sched.rest.rq ⟨BitVec.ofNat 64 p.toNat⟩ hp256
    rw [hpv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    have hm0 := hm
    rw [e, curT, List.mem_map] at hm
    obtain ⟨u, hu, eu⟩ := hm
    have := specPtr_inj eu
    subst this
    have pw := (H3.sched.core.inQ _ H3.sched.sch.cpuCs _ hp256 _ hu).2
    obtain ⟨x, hx, dom, -, pr⟩ := H3.sched.rest.prio (L.curW s') H3.sched.curT
    have ep : x.tcbPriority = p := by
      apply BitVec.eq_of_toNat_eq
      rw [← pr, pw, hpv]
    rcases own with o | o
    · obtain ⟨y, hy, hr⟩ := run3.1 0 p _ hm0
      obtain ⟨z, hz, hs⟩ := J1.sinv.idleTcb
      rw [o, idle, tK _ z hz] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      rw [hs] at hr
      cases hr
    · have := o x (by rw [curT]; exact hx)
      rw [dom, ep] at this
      exact this hm0
  have sinv : SInvXA τ m fl4A64Platform.numNodes := by
    refine
      { mc := J1.sinv.mc
        view := ?_
        curTcb := ⟨xc, by rw [curT]; exact hxc⟩
        idleTcb := ?_
        onlyIdle := fun t x h => J1.sinv.onlyIdle t x (tB t x h)
        idleSc := ?_
        curSc := ?_
        ctQ := fun _ => ctQ
        idleQ := idleQ
        rq := run3.1
        rls := fun t ht => let ⟨x, h, _⟩ := run3.2 t ht; ⟨x, h⟩
        rpos := ?_
        irqN := ?_
        zc := IK.zc J1.sinv.zc
        rlsRun := fun t ht => run3.2 t ht
        curScReady := (IK.rdy (J1.sidle.rdyA J1.sinv)).2
        faultSt := fun p y hy hf => J1.sinv.faultSt p y (tB p y hy) hf }
    · show τ.idleThread = m.idleThreadOf m.curCore
      rw [idle]; exact J1.sinv.view
    · obtain ⟨x, hx, hs⟩ := J1.sinv.idleTcb
      exact ⟨x, by rw [idle]; exact tK _ x hx, hs⟩
    · obtain ⟨x, y, k, hx, e, hy, t⟩ := J1.sinv.idleSc
      obtain ⟨y', hy', -, t'⟩ := scF _ _ _ hy
      exact ⟨x, y', k, by rw [idle]; exact tK _ x hx, e, hy', by rw [t', t, idle]⟩
    · have e := hc xc (by rw [curT]; exact hxc)
      obtain ⟨x, hx, sc⟩ := H3.sched.sch.tcb (L.curW s') H3.sched.curT
      rw [hxc] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      rw [sc] at e
      by_cases z : L.mem s' (scA (L.curW s')) = 0#u64
      · rw [optScA, if_pos z] at e; cases e
      rw [optScA, if_neg z] at e
      obtain ⟨y, k, hy, -⟩ := H3.sched.scr.sc _ (H3.sched.rest.scMem _ H3.sched.curT z)
      exact ⟨y, k, by rw [← Option.some.inj e]; exact hy⟩
    · intro p y k h act
      obtain ⟨c, hcC, rfl⟩ := scCov p y k h
      obtain ⟨y', k', hy, R⟩ := H3.sched.scr.sc c hcC
      rw [h] at hy
      have h1 := Option.some.inj hy
      injection h1 with e1 e2
      subst e1 e2
      have pos : 0 < y.scRefillMax := of_decide_eq_true act
      have R1 := R.act (by rw [R.max]; omega)
      rw [R1.refills]
      intro e
      exact refills_neL R1.wf (List.map_eq_nil_iff.1 e)
    · have cn : ∀ p k t, σ1.kheap p = some (.cnode k t) ↔ τ.kheap p = some (.cnode k t) := by
        intro p k t
        refine ⟨fun h => SK.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e), fun h => ?_⟩
        rcases HS.kh p with e | ⟨_, _, -, e2, -⟩ | ⟨_, _, -, e2, f⟩
        · rw [← e]; exact h
        · rw [h] at e2; cases e2
        · rw [h] at e2; cases e2
          rcases f with ⟨_, _, _, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩ <;> cases e
      have cap : ∀ p o b c, τ.kheap p = some o → capOf o b = some c →
          ∃ o0, σ1.kheap p = some o0 ∧ capOf o0 b = some c := by
        intro p o b c ho hc
        cases o with
        | cnode k t => exact ⟨_, (cn p k t).2 ho, hc⟩
        | tcb x => exact ⟨_, tB p x ho, hc⟩
        | _ => cases hc
      have ct : ∀ n p, capTableAt n p τ ↔ capTableAt n p σ1 := fun n p => by
        unfold Fl4SpecA64.capTableAt
        exact exists_congr fun cs => and_congr (cn p n cs).symm Iff.rfl
      refine
        { node := ?_
          slot := fun irq hi o b c ho hc => ?_
          ref := fun p o b c ho hc => ?_ }
      · have h := J1.sinv.irqN.node
        unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 at h ⊢
        simp only [HS.irqN, ct]
        exact h
      · rw [HS.irqN] at ho
        obtain ⟨o0, h0, c0⟩ := cap _ _ _ _ ho hc
        exact J1.sinv.irqN.slot irq hi o0 b c h0 c0
      · rw [HS.irqN]
        obtain ⟨o0, h0, c0⟩ := cap _ _ _ _ ho hc
        exact J1.sinv.irqN.ref p o0 b c h0 c0
  have j := JStage3A.j57_stepDA J1 w τ
  have J2 := JStage3A.of_schedWrD (J5 := J5A st) (Rj := J7R2A st ar hPl.ipa) J1 (Q := Q) (Rl := Rl) (curOf := Tcur)
    (curScOf := Ccur) (s' := s') (a' := a1) (σ' := τ) w HS SSz (schedTail_qnA _ _ tail) hum J1.j.1.ar hcurOf
    (fun t ht y hy => J1.bufAl t ht y (tB _ y hy))
    ⟨JStage3A.ent_stepDA J1 w W.1.blk, W.1.sys⟩ sq poolOff H3.sched scCov ep ntfn reply bufCover
    (J1.idleNoFault.of_skeep SK) H3.mcp H3.links sinv sidle rv bq W.1.sym (SchedValidB.toA fia.1 fia.2) j.1 j.2 hdom
  exact JStage3A.of_hwA J2 har

set_option maxHeartbeats 1000000 in
/-- **The record through the whole local scheduler**, given the fires loop `fireR` (`fire_recA`, or one that also
carries a predicate `X` to the post-fire state): `schedule` returns, the spec `fl4Schedule` has the outcome `τ` (a
post-fire state `σ1`, then the tail), and the record holds at `τ`. The inputs of the selection and the tail are
`ScheduleInputsA` given its `fire` field. -/
theorem JStage3A.scheduleRecFA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {X : State Unit → Prop}
    (fireR : timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ X σ1 ⦄)
    (hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    (arK : ArRootKeepA ar AR) :
    sched.schedule st ar s a ⦃ r => ∃ (f : S × A) (σ1 τ : State Unit) (Qf : U64 → U64 → List U64)
      (Rf : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧
      FireRecA σ1 ∧ X σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ r.1 τ ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have F0 : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      (timer.fire st ar s a = ok r ∧
        JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
          fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ X σ1) ⦄ := by
    refine WP.spec_mono (reachedResultA fireR) ?_
    rintro r ⟨er, σ1, Q, Rl, hf, J1, R1, X1⟩
    refine ⟨σ1, Q, Rl, hf, J1.yieldQueueA, fun c hc x hx => ?_, er, J1, R1, X1⟩
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hs]; rfl
  have inputs := hSched (WP.spec_mono F0 fun _ ⟨σ1, Q, R, h1, h2, h3, _⟩ => ⟨σ1, Q, R, h1, h2, h3⟩)
  have T := schedule_exitA arch view inputs
    (FF := fun _ s1 _ σ1 => ∃ (a1 : A) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      timer.fire st ar s a = ok (s1, a1) ∧
      JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m ∧ FireRecA σ1 ∧ X σ1)
    (WP.spec_mono F0 fun r ⟨σ1, Q, R, h1, h2, h3, ef, J1, R1, X1⟩ => ⟨σ1, Q, R, h1, h2, h3, r.2, Q, R, ef, J1, R1, X1⟩)
  refine WP.spec_mono (reachedResultA T) ?_
  rintro r ⟨run, s1, σ1, τ, Q, Rl, Tcur, Ccur, ⟨a1, Qf, Rf, ef, J1, R1, X1⟩, hf, tail, H3, F, SF, hcur, nd⟩
  obtain ⟨hw, har⟩ := arK.schedule st ef ⟨_, J1.j.1.ar⟩ run
  have J2 := JStage3A.acrossSchedA hA hPl hcore J J1 R1 J1.sinv.ctQ run tail H3
    (MFrDA.ofParts F.wr F.keep F.sz) SF (nd _ _ J1.sr.toSchedSRN J1.domOK) hcur har
  exact ⟨(s1, a1), σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, X1, hf, tail,
    fl4Schedule_of_tail kLimitA view hf tail, H3, J2⟩

set_option maxHeartbeats 1000000 in
/-- `scheduleRecFA` at `fire_recA`: from the entry record and `SwA`, `schedule` returns, the spec
`fl4Schedule` has the outcome `τ` (a post-fire state `σ1`, then the tail), and the record holds at `τ`. The inputs of
the selection and the tail are `ScheduleInputsA` given its `fire` field (proved here). -/
theorem JStage3A.scheduleRecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    (arK : ArRootKeepA ar AR) :
    sched.schedule st ar s a ⦃ r => ∃ (f : S × A) (σ1 τ : State Unit) (Qf : U64 → U64 → List U64)
      (Rf : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧
      FireRecA σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ r.1 τ ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have F : timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ True ⦄ :=
    WP.spec_mono (JStage3A.fire_recA hA hPl J hcore hSw hSig) fun _ ⟨σ1, Q, Rl, h, J1, R1⟩ => ⟨σ1, Q, Rl, h, J1, R1, trivial⟩
  refine WP.spec_mono (JStage3A.scheduleRecFA hA hPl arch hCs J F hSched arK) ?_
  rintro r ⟨f, σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, -, h⟩
  exact ⟨f, σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, h⟩

end

end

end Fl4ProofsA64.P3.Sched
