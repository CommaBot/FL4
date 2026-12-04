/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 3): **the tail inputs, and `schedule` from the
record with `hSched` derived**.

* `JStage3A.tailA`: `ScheduleTailInputsA` from the record at the post-fire state: `context` and the `OffOKA` /
  `OffReadyA` part of `charge` are derived.
* `JStage3A.schedFiredA`: `ScheduleFiredInputsA` at the fires loop's predicate `FiredFFA`.
* `JStage3A.scheduleRecFFA`: `JStage3A.scheduleRecFA` with the inputs asked only at the fired state.
* `JStage3A.scheduleExitFA`: `JStage3A.scheduleExitA` with `hSched` replaced by `SchedGapA`.

Named premises (`SchedGapA`, each asked only at states reached by the executed steps):
* [J] `domOK`: `NdOKA` at the entry state (record edit #8b; carried across the release walk here);
* [J] `idleSlot`, `idleBound`: the idle thread's vtable slot 1 is null and it has no bound VCPU at the post-fire
  state (record edit #8b `SIdleA`; the rest of `IdleVtA` and `VsRootOKA` are derived, `P3/Stage3KEntryRootA`);
* [J] `idleActive`: the idle SC is active (record edit #8b);
* [J] `own`: the charged current SC is no idle SC and its owner is not in the release queue;
* [J] `silent`: the pending-IPI words are zero after the context switch (record edit #8b `ipiZero`, not carried
  across the walk);
* [P] `ticks`, `timer`: the platform's time constants and timer-queue view;
* `oneDomain`, `minAgree`: the build's domain count and minimum budget;
* [S] `numNodes = 1`.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryRootA
import Fl4ProofsA64.P3.Stage3KEntryDomSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The incoming unblock check changes no object but the target's. -/
theorem incomingStep_onlyA (target : ObjRef) {σ σ' : State Unit} (ne : target ≠ σ.curSc)
    (h : scheduleIncomingStepA σ target σ = ({((), σ')}, False)) : OnlyScA target σ σ' := by
  have P : PresR (OnlyScA target) (do
      NonDet.modify fun r : State Unit => {r with reprogramTimer := true}
      ifConstantBandwidthRefillUnblockCheck (some target)) := by
    refine PresR.bind (PresR.modify _ fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩, fun _ _ => rfl⟩) fun _ => ?_
    have c : PresR (OnlyScA target) (refillUnblockCheck (Z := Unit) target) := refillUnblockCheck_onlyA
    unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM
    opres
  unfold scheduleIncomingStepA NonDet.when at h
  rw [if_pos ne] at h
  exact P σ ((), σ') (by rw [h]; exact Set.mem_singleton _)

/-- [J] The part of the outgoing charge that the record and the body's exports do not give. -/
def ChargeOwnerA (m : McState) (σ : State Unit) : Prop :=
  ∀ target t σ', σ.kheap σ.curThread = some (.tcb t) → t.tcbSchedContext = some target →
    scheduleIncomingStepA { σ with schedulerAction := .resumeCurThread } target
      { σ with schedulerAction := .resumeCurThread } = ({((), σ')}, False) →
    ∀ x n, σ'.kheap σ'.curSc = some (.schedContext x n) → scActive x = true → σ'.curSc ≠ idleScPtr →
      σ'.consumedTime ≠ 0 →
      NotIdleScA m σ'.curSc ∧ ∃ owner, (x.scTcb = none ∨ x.scTcb = some owner) ∧ owner ∉ σ'.releaseQueue

/-- **`ScheduleTailInputsA` from the record at the post-fire state** (module docstring). `σ3` is the selection's
outcome. -/
theorem JStage3A.tailA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s1 s3 : S} {a1 a3 : A}
    {σ1 σ2 σ3 : State Unit} {m : McState} {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    {limit : Nat}
    (J1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s1 a1 σ1 m)
    (R1 : FireRecA σ1) (B1 : BodyExitA σ1) (oneDomain : numDomains = 1)
    (waking : awaken (Z := Unit) σ1 = ({((), σ2)}, False))
    (selection : fl4SelectAction limit σ2 = ({((), σ3)}, False))
    {Z3 : XSetsA} (H3 : YieldQueueRelA (st := st) Z3 m κ s3 σ3)
    (idleActive : ∀ y k, σ1.kheap idleScPtr = some (.schedContext y k) → scActive y = true)
    (own : ChargeOwnerA m σ3)
    (ticks : ScCfgTimeAgreeA ar a3)
    (timer : ∀ C σ0 s0 s4 σ4, sched.set_action st s3 sched.ACTION_RESUME_CURRENT = ok s0 →
      sched.switch_sched_context st ar s0 a3 = ok (s4, a3) →
      fl4SwitchSchedContext (Z := Unit) σ0 = ({((), σ4)}, False) →
      σ0 = { σ3 with schedulerAction := .resumeCurThread } → MFrA (st := st) Z3 m s3 s4 σ3 σ4 →
      YieldQueueRelA (st := st) { Z3 with curScOf := C } m κ s4 σ4 → σ4.reprogramTimer = true →
      ScheduleTimerInputsA (st := st) s4 σ4 view ∧ SniHypA ar tm a3 (L.cpu s4).val)
    (silent : ∀ s0 s4, sched.set_action st s3 sched.ACTION_RESUME_CURRENT = ok s0 →
      sched.switch_sched_context st ar s0 a3 = ok (s4, a3) → SilentScheduleIpiA (st := st) s4) :
    ScheduleTailInputsA (st := st) Z3 m κ s3 a3 σ3 ar tm view := by
  have h21 : ((), σ2) ∈ (awaken (Z := Unit) σ1).1 := by rw [waking]; exact Set.mem_singleton _
  have h31 : ((), σ2) ∈ (checkDomainTime (Z := Unit) σ2).1 := by
    rw [checkDomainTime_single_specA σ2 oneDomain]; exact Set.mem_singleton _
  let σr : State Unit := { σ3 with schedulerAction := .resumeCurThread }
  have h41 : ((), σr) ∈ (fl4SelectThread (Z := Unit) limit σ2).1 := by
    unfold fl4SelectThread
    rw [nd_bind_oneSc selection]
    exact Set.mem_singleton _
  obtain ⟨hF, hI, hS, hRR⟩ := R1
  have fia : FIA σr :=
    selectThread_fia limit σ2 ⟨awaken_fia σ1 hF _ h21, hSw_of hF hS hRR h21 h31⟩ _ h41
  have q : QKeepA σ1 σr := PreO.trans (awaken_qkA σ1 _ h21) (fl4SelectThread_qkA limit σ2 _ h41)
  have kh : σ3.kheap = σ1.kheap := q.kh
  have csc : σ3.curSc = σ1.curSc := q.csc
  have used : σ3.consumedTime = σ1.consumedTime := q.used
  have time : σ3.curTime = σ1.curTime := q.time
  have idle : σ3.idleThread = σ1.idleThread := q.idle
  have cur : σ3.curThread = specPtr (L.curW s3) := H3.sched.sch.curThread
  obtain ⟨t, ht, link⟩ := H3.sched.sch.tcb (L.curW s3) H3.sched.curT
  rw [← cur] at ht
  have ht1 : σ1.kheap σ3.curThread = some (.tcb t) := by rw [← kh]; exact ht
  have bound : ∃ p y k, t.tcbSchedContext = some p ∧ σ1.kheap p = some (.schedContext y k) ∧
      scActive y = true ∧ σ3.curThread ∉ σ3.releaseQueue := by
    by_cases e : σ3.curThread = σ3.idleThread
    · obtain ⟨x, y, k, hx, es, hy, -⟩ := J1.sinv.idleSc
      rw [← idle, ← e, ht1] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      refine ⟨_, y, k, es, hy, idleActive y k hy, fun hm => ?_⟩
      obtain ⟨u, hu, hr⟩ := H3.sched.run.2 _ hm
      obtain ⟨z, hz, hs⟩ := J1.sinv.idleTcb
      rw [e, idle, kh] at hu
      rw [hu] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      rw [hs] at hr
      cases hr
    · obtain ⟨⟨x, p, hx, es, y, k, hy, ha⟩, nr⟩ := fia.1.act rfl e
      change σ3.kheap σ3.curThread = _ at hx
      change σ3.kheap p = _ at hy
      rw [ht] at hx
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
      exact ⟨p, y, k, es, by rw [← kh]; exact hy, ha, nr⟩
  obtain ⟨p, y, k, es, hy, ha, nr⟩ := bound
  have nz : L.mem s3 (scA (L.curW s3)) ≠ 0#u64 := by
    intro z
    rw [es, optScA, if_pos z] at link
    cases link
  have pName : p = scNameA m (L.mem s3 (scA (L.curW s3))) := by
    rw [es, optScA, if_neg nz] at link
    exact Option.some.inj link
  have context : ScheduleContextInputsA (st := st) Z3 m s3 σ3 := by
    refine ⟨⟨t, ht, H3.sched.rest.scMem _ H3.sched.curT nz, by rw [es, pName]⟩, fun x j hx _ => ?_⟩
    rw [← pName, kh, hy] at hx
    have inj := Option.some.inj hx
    injection inj with e1 _
    refine ⟨e1 ▸ ha, fun u hu z hz bad => ?_⟩
    rw [← pName] at bad
    rw [kh] at hz
    obtain ⟨y1, k1, hy1, o1⟩ := J1.sr.inv.back u z p hz bad
    obtain ⟨y2, k2, hy2, o2⟩ := J1.sr.inv.back _ t p ht1 es
    rw [hy1] at hy2
    have inj2 := Option.some.inj hy2
    injection inj2 with e2 _
    rw [e2, o2] at o1
    exact nr (Option.some.inj o1 ▸ hu)
  refine ⟨context, ?_, ticks, timer, silent⟩
  intro s0 σ0 s4 σ4 H0 e0 _ _ _ step _ x j hx hax ni hu
  have word : scNameA m (L.mem s0 (scA (L.curW s0))) = p := by
    have c0 : σ0.curThread = specPtr (L.curW s0) := H0.sched.sch.curThread
    obtain ⟨t0, ht0, link0⟩ := H0.sched.sch.tcb (L.curW s0) H0.sched.curT
    rw [← c0, e0] at ht0
    change σ3.kheap σ3.curThread = _ at ht0
    rw [ht] at ht0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj ht0)
    rw [es] at link0
    unfold optScA at link0
    split at link0
    · cases link0
    · exact (Option.some.inj link0).symm
  rw [word] at step
  subst e0
  obtain ⟨nI, owner⟩ := own p t σ4 ht es step x j hx hax ni hu
  have same : σ4.curSc = σ1.curSc ∧ σ4.consumedTime = σ1.consumedTime ∧ σ4.curTime = σ1.curTime ∧
      σ4.kheap σ4.curSc = σ1.kheap σ1.curSc := by
    by_cases c : p = σ3.curSc
    · have : σ4 = { σ3 with schedulerAction := .resumeCurThread } := by
        unfold scheduleIncomingStepA NonDet.when at step
        split at step
        · rename_i ne
          exact (ne c).elim
        · exact ((Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst step))).2).symm
      subst this
      exact ⟨csc, used, time, by change σ3.kheap σ3.curSc = _; rw [kh, csc]⟩
    · have o := incomingStep_onlyA (σ := { σ3 with schedulerAction := .resumeCurThread }) p c step
      have e1 : σ4.curSc = σ3.curSc := o.csc
      refine ⟨e1.trans csc, o.used.trans used, o.time.trans time, ?_⟩
      rw [e1, o.other _ (Ne.symm c)]
      change σ3.kheap σ3.curSc = _
      rw [kh, csc]
  obtain ⟨c1, u1, t1, k1⟩ := same
  have hx1 : σ1.kheap σ1.curSc = some (.schedContext x j) := by rw [← k1]; exact hx
  have budget := B1.budget x j hx1 (Or.inr hax)
  have ready : OffReadyA σ4 := fun y' k' hy' => by
    rw [k1] at hy'
    rw [u1, t1]
    exact budget.1 y' k' hy'
  have off : OffOKA σ4 := fun pos y' k' hy' act' => by
    rw [k1] at hy'
    rw [u1] at pos ⊢
    rw [t1]
    exact budget.2 pos y' k' hy' (fun ne => act' (by rw [c1]; exact ne))
  exact ⟨off, ready, nI, owner⟩

/-- What the fires loop's outcome carries to the scheduler's phases. -/
def FiredFFA (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st] (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S)
    (m : McState) (s : S) (a : A) (X : State Unit → Prop) (s1 : S) (σ1 : State Unit) : Prop :=
  ∃ (a1 : A) (Q : U64 → U64 → List U64) (R : U64 → List U64),
    timer.fire st ar s a = ok (s1, a1) ∧
    JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s1 a1 σ1 m ∧
    FireRecA σ1 ∧ X σ1

/-- **The premises left on the scheduler's inputs** (module docstring). -/
structure SchedGapA (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (a : A) (σ : State Unit)
    (ar : machine.Arch A) (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) : Prop where
  oneDomain : numDomains = 1
  minAgree : fl4MinBudget = MIN_BUDGET
  domOK : NdOKA (st := st) s σ
  idleSlot : ∀ σ1, fl4TimerFires σ σ1 → vtCapA σ1 σ1.idleThread = some .nullCap
  idleBound : ∀ σ1, fl4TimerFires σ σ1 → vcpuOfA σ1 σ1.idleThread = none
  idleActive : ∀ σ1, fl4TimerFires σ σ1 → ∀ y k, σ1.kheap idleScPtr = some (.schedContext y k) → scActive y = true
  own : ∀ σ1 σ2 σ3, fl4TimerFires σ σ1 → awaken (Z := Unit) σ1 = ({((), σ2)}, False) →
    fl4SelectAction layout.NUM_DOMAIN_SCHEDULES.val σ2 = ({((), σ3)}, False) → ChargeOwnerA m σ3
  ticks : ∀ a', ScCfgTimeAgreeA ar a'
  timer : ∀ (start selected : S × A) (Z3 : XSetsA) σ3, sched.awaken st ar s a = ok start →
    scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected →
    ∀ C σ0 s0 s4 σ4, sched.set_action st selected.1 sched.ACTION_RESUME_CURRENT = ok s0 →
      sched.switch_sched_context st ar s0 selected.2 = ok (s4, selected.2) →
      fl4SwitchSchedContext (Z := Unit) σ0 = ({((), σ4)}, False) →
      σ0 = { σ3 with schedulerAction := .resumeCurThread } → MFrA (st := st) Z3 m selected.1 s4 σ3 σ4 →
      YieldQueueRelA (st := st) { Z3 with curScOf := C } m κ s4 σ4 → σ4.reprogramTimer = true →
      ScheduleTimerInputsA (st := st) s4 σ4 view ∧ SniHypA ar tm selected.2 (L.cpu s4).val
  silent : ∀ (start selected : S × A), sched.awaken st ar s a = ok start →
    scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected →
    ∀ s0 s4, sched.set_action st selected.1 sched.ACTION_RESUME_CURRENT = ok s0 →
      sched.switch_sched_context st ar s0 selected.2 = ok (s4, selected.2) → SilentScheduleIpiA (st := st) s4

/-- **`ScheduleFiredInputsA` from the record at the fired state** (module docstring). -/
theorem JStage3A.schedFiredA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S}
    {s : S} {a : A} {σ : State Unit} {m : McState} {tm : A → Nat → DeadlineViewA}
    {view : State Unit → Fl4TimerView}
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view)
    (domW : ∀ r : S × A, sched.awaken st ar s a = ok r → DomWordsA (st := st) s r.1 ∧
      (L.ksb s).val + ksSizeA ≤ 2 ^ 64 ∧ (L.ksb s).val % 8 = 0 ∧ (L.cpu s).val < 128) :
    ScheduleFiredInputsA (st := st) Z m κ s a σ ar tm view AR
      (fun _ s1 σ0 σ1 => σ0 = σ → fl4TimerFires σ σ1 →
        FiredFFA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) m s a BodyExitA s1 σ1) := by
  refine ⟨G.oneDomain, G.minAgree, ?_, ?_⟩
  · intro r s1 σ1 σ2 Q R FF wake fires waking H2 F
    obtain ⟨a1, Qf, Rf, ef, J1, R1, -⟩ := FF rfl fires
    have SF : SchedFrameA σ1 σ2 :=
      (inferInstance : SPresInst (awaken (Z := Unit))).pres σ1 ((), σ2) (by rw [waking]; exact Set.mem_singleton _)
    exact JStage3A.selectionA (Z := Z) (Q := Qf) (R := Rf) J1 hCs h1 R1 waking H2 ⟨F.wr, F.keep, F.sz⟩ SF
      (awaken_archA ef wake)
      (by
        obtain ⟨W, fit, al, cpu⟩ := domW r wake
        exact NdOKA.keep G.domOK ((fl4TimerFires_domA fires).trans
          (awaken_domA σ1 ((), σ2) (by rw [waking]; exact Set.mem_singleton _))) W fit al cpu)
      (JStage3A.vsRootOK J1) (JStage3A.idleVtOf J1 (G.idleSlot σ1 fires) (G.idleBound σ1 fires))
  · intro start selected s1 σ1 σ2 σ3 Q R Q' FF wake sel fires waking _ selection _ H3
    obtain ⟨a1, Qf, Rf, -, J1, R1, B1⟩ := FF rfl fires
    exact JStage3A.tailA J1 R1 B1 G.oneDomain waking selection H3 (G.idleActive σ1 fires)
      (G.own σ1 σ2 σ3 fires waking selection) (G.ticks _) (G.timer start selected _ σ3 wake sel)
      (G.silent start selected wake sel)

/-- The release walk (timer fires, then `awaken_loop`) keeps the concrete domain words. -/
theorem JStage3A.awaken_domWordsA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hcore : m.curCore < fl4A64Platform.numNodes) (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄) :
    ∀ r : S × A, sched.awaken st ar s a = ok r → DomWordsA (st := st) s r.1 := by
  have T : sched.awaken st ar s a ⦃ r => DomWordsA (st := st) s r.1 ⦄ := by
    unfold sched.awaken
    refine WP.spec_bind (JStage3A.fire_budgetDomA hA hPl J hcore hSw B hSig) ?_
    rintro ⟨s1, a1⟩ ⟨σ1, Q, Rl, -, J1, -, -, D1⟩
    obtain ⟨⟨Q1, R1, q⟩, hB, -, hSg, hS⟩ := J1.sys.ent.bxi
    refine WP.spec_bind (sched.awaken_loop.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := EH H)
      s1 _ Q1 R1 q hB hSg) ?_
    intro s2 F
    rw [WP.spec_ok]
    exact D1.trans (domWords_of_footA q hS hSg J1.sr.toSchedSRN.ksb_al (WritesIn.mono F fun _ h => Or.inl h))
  intro r h
  rw [h, WP.spec_ok] at T
  exact T

set_option maxHeartbeats 1000000 in
/-- `JStage3A.scheduleRecFA` with the selection and tail inputs asked only at the fired state. -/
theorem JStage3A.scheduleRecFFA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (fireR : timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ∧ BodyExitA σ1 ⦄)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view) (arK : ArRootKeepA ar AR)
    (domW : ∀ r : S × A, sched.awaken st ar s a = ok r → DomWordsA (st := st) s r.1) :
    sched.schedule st ar s a ⦃ r => ∃ (f : S × A) (σ1 τ : State Unit) (Qf : U64 → U64 → List U64)
      (Rf : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Qf, R := Rf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧
      FireRecA σ1 ∧ BodyExitA σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      YieldQueueRelA (st := st) { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur } m κ r.1 τ ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have F0 : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      (σ = σ → fl4TimerFires σ σ1 → FiredFFA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) m s a BodyExitA r.1 σ1) ⦄ := by
    refine WP.spec_mono (reachedResultA fireR) ?_
    rintro r ⟨er, σ1, Q, Rl, hf, J1, R1, X1⟩
    refine ⟨σ1, Q, Rl, hf, J1.yieldQueueA, fun c hc x hx => ?_, fun _ _ => ⟨r.2, Q, Rl, er, J1, R1, X1⟩⟩
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hs]; rfl
  have inputs := JStage3A.schedFiredA (AR := AR) (H := H) (OS := OS) (U := U) (Ac := Ac) (Pp := Pp) (Tb := Tb)
    (Lv := Lv) (ia := ia) (ie := ie) (N := N) (E := E) (Rp := Rp) (Bf := Bf) (stack := stack)
    (n := fl4A64Platform.numNodes) (J5 := J5A st) (Rj := J7R2A st ar hPl.ipa) hCs h1 G
    (fun r h => by
      have hc : (L.cpu s).val < 128 := by
        obtain ⟨nn, -, hn, hcs⟩ := J.sr.toSchedSRN.csN
        have := (hcs _).1 J.sr.sch.cpuCs
        omega
      exact ⟨domW r h, J.sr.ksFit, J.sr.toSchedSRN.ksb_al, hc⟩)
  have T := schedule_exitFA arch view inputs F0
  refine WP.spec_mono (reachedResultA T) ?_
  rintro r ⟨run, s1, σ1, τ, Q, Rl, Tcur, Ccur, FF, hf, tail, H3, F, SF, hcur⟩
  obtain ⟨a1, Qf, Rf, ef, J1, R1, B1⟩ := FF rfl hf
  obtain ⟨hw, har⟩ := arK.schedule st ef ⟨_, J1.j.1.ar⟩ run
  have J2 := JStage3A.acrossSchedA hA hPl hcore J J1 R1 J1.sinv.ctQ run tail H3
    ⟨F.wr, F.keep, F.sz⟩ SF hcur har
  exact ⟨(s1, a1), σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, ef, J1, R1, B1, hf, tail,
    fl4Schedule_of_tail kLimitA view hf tail, H3, J2⟩

set_option maxHeartbeats 1000000 in
/-- `JStage3A.scheduleExitA` with `hSched` derived: the record at the `fl4Schedule` outcome and the exit facts, from
the record, `SwA`, `BodyExitA` and `SchedGapA`. -/
theorem JStage3A.scheduleExitFA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view)
    (arK : ArRootKeepA ar AR)
    (idleHead : ∀ τ, ((), τ) ∈ (fl4Schedule kLimitA view σ).1 →
      ∀ y k, τ.kheap idleScPtr = some (.schedContext y k) → refillReady τ.curTime (refillHd y) = true) :
    sched.schedule st ar s a ⦃ r => ∃ (τ : State Unit) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
      (Tcur Ccur : Fl4SpecA64.CoreId → ObjRef) (hw : HwRootA),
      ((), τ) ∈ (fl4Schedule kLimitA view σ).1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl, curOf := Tcur, curScOf := Ccur, hw := hw } H OS U Ac Pp Tb Lv ia ie
        N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ∧
      CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧ (τ.curSc ≠ idleScPtr → NotIdleScA m τ.curSc) ∧
      ValidMachineTimeA τ ∧ τ.schedulerAction = .resumeCurThread ∧
      (∀ x, τ.kheap τ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState) ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  refine WP.spec_mono (JStage3A.scheduleRecFFA hA hPl arch hCs h1 J
    (JStage3A.fire_budgetA hA hPl J hcore hSw B hSig) G arK
    (JStage3A.awaken_domWordsA hA hPl J hcore hSw B hSig)) ?_
  rintro r ⟨f, σ1, τ, Qf, Rf, Q, Rl, Tcur, Ccur, hw, -, J1, R1, B1, -, tail, sch, -, J2⟩
  exact ⟨τ, Q, Rl, Tcur, Ccur, hw, sch, J2, exitFactsA h1 J1 J2 R1 B1 tail (idleHead τ sch)⟩

end

end

end Fl4ProofsA64.P3.Sched
