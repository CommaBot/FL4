/-
P3 (aarch64, A64-P3-MCS gen 2): **`schedule_tcb` refines `set_thread_state_act`** over the scheduler relation with
the SC relation (x86 `P3/SchedTcb`'s `schedulable_eq` / `SchedRel.set_action` / `schedule_tcb_refines`, ported), the
`scheduleTcb` contract of the IPC line's `SchedOpsA` / `SchedOpsEA`.

* **`SchedSRA st Z m s σ`** — the `SR` the scheduler contracts are proved for (ruling 21:31Z item 2): `JAtZA`'s
  scheduler part (`SchedRelA`, `SchedRestA`, and the placement facts of `JAtZA` they need: `thT`, `place`, `csN`,
  `ksFit`, `curT`) ∧ `ScStateRelA` ∧ `ScPlacedA`, plus `relCur`, the current thread's release bit (x86
  `SchedRel.lists`' `released`: A64 P1's release queue of the current core is `Z.R`, `SchedRestA.rel`).
  `JAtZA.toSchedSRA` builds it from `JAtZA`.
* **`stsActA`** — the outcome of l4v's `set_thread_state_act` (the IPC line's `NtfnSpecA.stsAct`, the same text:
  `rfl` at the join).
* **`is_schedulable_eqA`** (FL4's `is_schedulable` as a decision of its words) and **`schedulable_eqA`** (x86
  `schedulable_eq`): it is the spec's `schedulable` of a thread of `Z.T` whose release bit is related.
* **`SchedSRA.set_action`** (x86 `SchedRel.set_action`): writing the current core's `SCHED_ACTION` word keeps
  `SchedSRA` with the spec's action replaced by the word's (`actOfA`); every other word the relation reads is a node
  word at another offset, a TCB field (outside the kernel-state block, `PlaceA.ks`), a global word, or an SC word
  (`ScStateRelA.wr_ks`).
* **`schedule_tcb_refinesA`** (x86 `schedule_tcb_refines`, `SchedHyps.scheduleTcb`): `sched::schedule_tcb t` writes at
  most the action word (`WritesIn … (· = action word)`, from which the IPC footprints' `FootEq` follows) and
  `SchedSRA` holds of `stsActA σ (specPtr t)` after.

No named premise. `relCur` is the one field that is not a projection of `JAtZA` / `ScStateRelA` / `ScPlacedA`: it is
A64 P1's queue invariant (`SchedQueuesInvX`'s release queue with its `IN_QUEUES` bits) read at the current thread,
which `JAtZA` does not carry (open question for the join).
-/
import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P3.FrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side -/

section Spec
open Fl4SpecA64

/-- The outcome of `set_thread_state_act t` (= the IPC line's `stsAct`). -/
def stsActA (σ : State Unit) (t : ObjRef) : State Unit :=
  if t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true
  then { σ with schedulerAction := .chooseNewThread } else σ

theorem stsActA_eq_self {σ : State Unit} {t : ObjRef}
    (h : ¬ (t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true)) :
    stsActA σ t = σ := by
  unfold stsActA; simp only [h, ↓reduceIte]

end Spec

/-! ## The relation -/

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The scheduler relation with the SC relation** (module docstring; the `SR` of `SchedOpsA`). -/
structure SchedSRA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  sch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m
  rest : SchedRestA (L := L) Z s σ m
  scr : ScStateRelA st Z.C m s σ
  scp : ScPlacedA Z.th (L.ksb s) Z.C m σ
  /-- `JAtZA.thT`. -/
  thT : ∀ t, Z.th t = some .tcb ↔ t ∈ Z.T
  /-- `JAtZA.place`. -/
  place : PlaceA Z.th (L.ksb s)
  /-- `JAtZA.csN`. -/
  csN : ∃ n, 0 < n ∧ n ≤ 128 ∧ ∀ c : U64, c ∈ Z.Cs ↔ c.val < n
  /-- `JAtZA.ksFit`. -/
  ksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64
  /-- `JAtZA.curT` at the current core. -/
  curT : L.curW s ∈ Z.T
  /-- The current thread's release bit is its membership of the release queue (A64 P1's queue invariant). -/
  relCur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr (L.curW s) ∉ σ.releaseQueue

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`SchedSRA` from `JAtZA`**, the SC relation and placement, and the current thread's release bit. -/
theorem JAtZA.toSchedSRA {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m) (h : ScStateRelA st Z.C m s σ)
    (P : ScPlacedA Z.th (L.ksb s) Z.C m σ)
    (hrel : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr (L.curW s) ∉ σ.releaseQueue) :
    SchedSRA st Z m s σ :=
  ⟨J.sch, J.rest, h, P, J.thT, J.place, J.csN, J.ksFit, J.curT _ J.sch.cpuCs, hrel⟩

/-! ## `is_schedulable` is `schedulable` -/

theorem runnable_iffA {w : U64} {ts : Fl4SpecA64.ThreadState} (h : w.val = tsCodeA ts) :
    (w = sched.TS_RUNNING ∨ w = sched.TS_RESTART ∨ w = sched.TS_RUNNING_VM) ↔ Fl4SpecA64.runnable ts = true := by
  obtain ⟨e1, e2, -⟩ := ts_vals
  have e8 : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
  rw [e1, e2, e8]
  have v : ∀ k : U64, w = k ↔ w.val = k.val := fun k => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  rw [v, v, v, h]
  cases ts <;> first
    | (simp [tsCodeA, Fl4SpecA64.runnable]; done)
    | (rename_i e; cases e; simp [tsCodeA, Fl4SpecA64.runnable, Fl4SpecA64.ExtThreadState.runnable])

theorem maxA_eqSc (c : U64) : maxA c = wa c 72#u64 := by unfold maxA layout.sc.REFILL_MAX; rfl

/-- The release bit (x86 `rel_bit_iff`). -/
theorem rel_bit_iffSc (x : U64) : (x &&& sched.Q_RELEASE = 0#u64) ↔ x.val &&& 2 = 0 := by
  have e : sched.Q_RELEASE = 2#u64 := by unfold sched.Q_RELEASE; rfl
  rw [e]; constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- FL4's `is_schedulable` as a decision of its words. -/
theorem is_schedulable_eqA (s : S) (t : U64) :
    sched.is_schedulable st s t = ok (decide ((L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
      L.mem s (stA t) = sched.TS_RUNNING_VM) ∧ L.mem s (scA t) ≠ 0#u64 ∧
      L.rmax s (L.mem s (scA t)) > 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)) := by
  unfold sched.is_schedulable
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s t)]
  simp only [bind_ok]
  by_cases h1 : Runnable (L.mem s (stA t))
  · have h1' : L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
        L.mem s (stA t) = sched.TS_RUNNING_VM := h1
    rw [decide_eq_true h1']
    simp only [↓reduceIte]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)]
    simp only [bind_ok]
    rw [eq_of_spec_fd (obj.Sc.is_null.spec _)]
    simp only [bind_ok]
    by_cases h2 : L.mem s (scA t) = 0#u64
    · simp [h1', h2]
    · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      unfold sporadic.sc_active
      rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s _)]
      simp only [bind_ok]
      by_cases h3 : L.rmax s (L.mem s (scA t)) > 0#u64
      · simp only [h3, decide_true, ↓reduceIte]
        rw [eq_of_spec_fd (sched.in_release_queue.spec (L := L) s t)]
        simp [h1', h2, h3]
        exact (rel_bit_iffSc _).symm
      · simp [h1', h2, h3]
  · have h1' : ¬ (L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
        L.mem s (stA t) = sched.TS_RUNNING_VM) := h1
    rw [decide_eq_false h1']
    simp [h1']

open Fl4Spec Fl4SpecA64 in
/-- **`is_schedulable` computes `schedulable`** (x86 `schedulable_eq`), for a thread of `Z.T` whose release bit is
its membership of the release queue. -/
theorem schedulable_eqA {Z : XSetsA} {m : McState} {s : S} {σ : State Unit} (H : SchedSRA st Z m s σ) {t : U64}
    (ht : t ∈ Z.T) (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr t ∉ σ.releaseQueue) :
    decide ((L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
      L.mem s (stA t) = sched.TS_RUNNING_VM) ∧ L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) > 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) = schedulable (specPtr t) σ := by
  obtain ⟨x, hk, h1, h3⟩ := H.sch.tcb t ht
  unfold schedulable
  apply decide_eq_decide.2
  have p1 : optPred (fun ts => runnable ts = true) (optMapSome (tcbsOf σ) Tcb.tcbState) (specPtr t) ↔
      runnable x.tcbState = true := by
    simp [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hk]
  have p2 : optPred (fun sc => scActive sc = true)
      (optMap (optMap (tcbsOf σ) Tcb.tcbSchedContext) (scsOf σ)) (specPtr t) ↔
      (L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) > 0#u64) := by
    by_cases h0 : L.mem s (scA t) = 0#u64
    · have h3' : x.tcbSchedContext = none := by rw [h3, h0]; simp [optScA]
      simp [optPred, optMap, tcbsOfKh, tcbOf, hk, h3', h0]
    · have h3' : x.tcbSchedContext = some (scRenA m (L.mem s (scA t))) := by rw [h3]; simp [optScA, h0]
      obtain ⟨y, n, hky, e⟩ := H.rest.refillMax _ (H.rest.scMem t ht h0)
      have hr : L.rmax s (L.mem s (scA t)) > 0#u64 ↔ 0 < y.scRefillMax := by
        rw [e, GT.gt, UScalar.lt_equiv, LawfulStore.rmax, maxA_eqSc]; simp
      rw [hr]
      simp [optPred, optMap, tcbsOfKh, tcbOf, hk, h3', scsOfKh, hky, scOf, scActive, activeSc, h0]
  rw [p1, p2, ← hrel, ← runnable_iffA h1]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, ⟨b, c⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

/-! ## Writing the action word -/

theorem nodeAt_valSc {s : S} {c o : U64} (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (hc : c.val < 128)
    (ho : o.val < 4288) : (L.nodeAt s c o).val = (L.ksb s).val + 223488 + c.val * 4288 + o.val := by
  unfold ksSizeA at hf
  have hk := (L.ksb s).hBounds
  simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    U64.size_def, U64.numBits, UScalar.size] at hk ⊢
  omega

/-- **Writing the current core's action word keeps `SchedSRA`** (x86 `SchedRel.set_action`), the spec's action
being the word's. -/
theorem SchedSRA.set_action {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m s σ) (w : U64) {a : Fl4SpecA64.SchedulerAction} (ha : a = actOfA w) :
    SchedSRA st Z m (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w)
      { σ with schedulerAction := a } := by
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb : (L.ksb s).val % 8 = 0 := by
    have h0 : (0#u64 : U64).val < 5376 := by simp
    have h1 := H.place.align _ _ (H.place.irq 0#u64 h0)
    rw [irqSlotA_val hf h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
      show (0#u64 : U64).val = 0 from rfl] at h1
    omega
  have hcpu0 := hcl _ H.sch.cpuCs
  have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
  have hAv : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 16 := by
    rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) hf hcpu0 (by rw [hsa]; simp), hsa]; simp
  have hA : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by unfold Aligned; rw [hAv]; omega
  have hks : L.ksb (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) = L.ksb s := L.ksb_wr _ _ _
  have hcpu : L.cpu (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) = L.cpu s := L.cpu_wr _ _ _
  have keep : ∀ b, Aligned b → b.val ≠ (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b :=
    fun b hb hne => L.mem_wr_ne hA hb (fun e => hne e.symm)
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w)
        (L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 h16
    have hv := nodeAt_valSc (s := s) hf (hcl c hc) ho
    rw [nodeAt_ksb hks]
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have tcbK : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have hth := (H.thT t).2 ht
    have hal : t.val % 8 = 0 := H.place.al8 hth (Or.inl rfl)
    have hfit := H.place.fit _ _ hth
    have hout := H.place.ks _ _ hth (by
      rintro ⟨i, hi, e⟩
      have h2 := H.place.irq i hi
      rw [← e, hth] at h2
      injection h2 with h2
      cases h2)
    simp only [ObjKindA.size] at hfit hout
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; unfold ksSizeA at hout; omega
  have ksbK : ∀ K : U64, K.val < 223488 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK h8
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have hsc' := H.scr.wr_ks H.scp hA (by rw [hAv]; unfold ksSizeA; omega) w
  have hscS : ScStateRelA st Z.C m (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w)
      { σ with schedulerAction := a } := ⟨hsc'.sc⟩
  have hct : L.curW (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) = L.curW s := by
    show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [hcpu]; exact nodeK _ H.sch.cpuCs layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])
  have stK : ∀ t ∈ Z.T, L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (stA t) = L.mem s (stA t) :=
    fun t ht => tcbK t ht layout.tcb.STATE (by simp [layout.tcb.STATE, layout.tcb.F]) (by simp [layout.tcb.STATE, layout.tcb.F])
  have scK : ∀ t ∈ Z.T, L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (scA t) = L.mem s (scA t) :=
    fun t ht => tcbK t ht 3464#u64 (by simp) (by simp)
  refine
    { sch := ?_, rest := ?_, scr := hscS, scp := ?_, thT := H.thT, place := by rw [hks]; exact H.place,
      csN := H.csN, ksFit := by rw [hks]; exact hf, curT := by rw [hct]; exact H.curT, relCur := ?_ }
  · exact
      { core := by rw [hcpu]; exact H.sch.core
        cpuCs := by rw [hcpu]; exact H.sch.cpuCs
        curOfW := fun c hc => by
          rw [nodeK c hc layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
            (by simp [layout.node.CUR_THREAD])]
          exact H.sch.curOfW c hc
        curScOfW := fun c hc => by
          rw [nodeK c hc layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
          exact H.sch.curScOfW c hc
        cur := H.sch.cur
        csc := H.sch.csc
        idle := by
          show σ.idleThread = specPtr (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.IDLE_THREAD))
          rw [hcpu, nodeK _ H.sch.cpuCs layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
            (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idle
        idleOf := fun c hc => by
          rw [nodeK c hc layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
            (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idleOf c hc
        idleScOf := fun c hc => by
          rw [nodeK c hc layout.node.IDLE_SC (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])
            (by simp [layout.node.IDLE_SC])]
          exact H.sch.idleScOf c hc
        act := by
          show a = actOfA (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.SCHED_ACTION))
          rw [hcpu, nodeAt_ksb hks, L.mem_wr_same hA]; exact ha
        time := by
          show σ.curTime = (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.CUR_TIME)).bv
          rw [hcpu, nodeK _ H.sch.cpuCs layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
            (by simp [layout.node.CUR_TIME])]
          exact H.sch.time
        aff := fun t ht => by
          rw [show affA t = wa t 3520#u64 from rfl, tcbK t ht 3520#u64 (by simp) (by simp)]; exact H.sch.aff t ht
        affT := H.sch.affT
        tcb := fun t ht => by
          obtain ⟨x, h1, h2, h3⟩ := H.sch.tcb t ht
          exact ⟨x, h1, by rw [stK t ht]; exact h2, by rw [scK t ht]; exact h3⟩
        sc := ScStateRelA.schedSc hscS
        scOff := H.sch.scOff }
  · exact
      { rq := by rw [hcpu]; exact H.rest.rq
        rqDom := H.rest.rqDom
        rel := by rw [hcpu]; exact H.rest.rel
        consumed := by
          rw [hcpu, nodeK _ H.sch.cpuCs layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
            (by simp [layout.node.CONSUMED])]
          exact H.rest.consumed
        repr := by
          rw [hcpu, nodeK _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])
            (by simp [layout.node.REPROGRAM])]
          exact H.rest.repr
        curDom := by rw [hks, ksbK 8#u64 (by simp) (by simp)]; exact H.rest.curDom
        domTime := by rw [hks, ksbK 16#u64 (by simp) (by simp)]; exact H.rest.domTime
        prio := fun t ht => by
          obtain ⟨x, h1, h2, h3, h4⟩ := H.rest.prio t ht
          refine ⟨x, h1, h2, ?_, ?_⟩
          · rw [show domA t = wa t 3432#u64 from rfl, tcbK t ht 3432#u64 (by simp) (by simp)]; exact h3
          · rw [show prioA t = wa t 3448#u64 from rfl, tcbK t ht 3448#u64 (by simp) (by simp)]; exact h4
        scMem := fun t ht h => by rw [scK t ht] at h ⊢; exact H.rest.scMem t ht h
        refillMax := ScStateRelA.refillMax hscS }
  · rw [hks]; exact ScPlacedA.of_kheap H.scp fun _ _ => rfl
  · rw [hct, show L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (inqA (L.curW s)) =
      L.mem s (inqA (L.curW s)) from tcbK _ H.curT 3592#u64 (by simp) (by simp)]
    exact H.relCur

/-! ## `schedule_tcb` -/

/-- **`schedule_tcb` refines `set_thread_state_act`** (x86 `schedule_tcb_refines`; `SchedOpsA.scheduleTcb` /
`SchedOpsEA.scheduleTcb` with `SR := SchedSRA`): FL4 writes at most the current core's action word. -/
theorem schedule_tcb_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m s σ) (t : U64) :
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      SchedSRA st Z m s' (stsActA σ (specPtr t)) ⦄ := by
  have hcur : σ.curThread = specPtr (L.curW s) := H.sch.curThread
  have hres0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by unfold sched.ACTION_RESUME_CURRENT; rfl
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro t1 rfl
  refine WP.spec_bind (obj.Tcb.eq.spec _ _) ?_
  rintro b rfl
  by_cases e1 : t = L.curW s
  · subst e1
    simp only [show decide (L.curW s = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = true from
      decide_eq_true rfl, ↓reduceIte]
    refine WP.spec_bind (sched.action.spec s) ?_
    rintro i rfl
    by_cases e2 : L.actionW s = sched.ACTION_RESUME_CURRENT
    · have hres : σ.schedulerAction = .resumeCurThread := by
        rw [H.sch.act, e2, hres0]; simp [actOfA]
      simp only [e2, ↓reduceIte]
      rw [is_schedulable_eqA, bind_ok, schedulable_eqA H H.curT H.relCur]
      by_cases e3 : Fl4SpecA64.schedulable (specPtr (L.curW s)) σ = true
      · simp only [e3, ↓reduceIte, WP.spec_ok]
        refine ⟨WritesIn.refl _ _, ?_⟩
        rw [stsActA_eq_self (by intro h; exact h.2.2 e3)]; exact H
      · simp only [e3, Bool.false_eq_true, ↓reduceIte]
        refine WP.spec_mono (sched.set_action.spec s _) ?_
        rintro s' rfl
        have e4 : stsActA σ (specPtr (L.curW s)) = { σ with schedulerAction := .chooseNewThread } := by
          unfold stsActA
          rw [if_pos ⟨hcur.symm, hres, e3⟩]
        rw [e4]
        refine ⟨writesIn_wr (s := s) (v := sched.ACTION_CHOOSE_NEW) ?_, H.set_action _ ?_⟩
        · obtain ⟨n, -, hn, hcs⟩ := H.csN
          have hc := (hcs _).1 H.sch.cpuCs
          unfold Aligned
          have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
          rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) H.ksFit (by omega) (by rw [hsa]; simp)]
          have hkb : (L.ksb s).val % 8 = 0 := by
            have h0 : (0#u64 : U64).val < 5376 := by simp
            have h1 := H.place.align _ _ (H.place.irq 0#u64 h0)
            rw [irqSlotA_val H.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
              show (0#u64 : U64).val = 0 from rfl] at h1
            omega
          simp [layout.node.SCHED_ACTION]; omega
        · rw [show sched.ACTION_CHOOSE_NEW = 1#u64 by unfold sched.ACTION_CHOOSE_NEW; rfl]; simp [actOfA]
    · simp only [e2, ↓reduceIte, WP.spec_ok]
      refine ⟨WritesIn.refl _ _, ?_⟩
      have hnr : σ.schedulerAction ≠ .resumeCurThread := by
        intro h; rw [H.sch.act] at h
        apply e2; rw [hres0]
        unfold actOfA at h
        by_cases w0 : L.actionW s = 0#u64
        · exact w0
        · rw [if_neg w0] at h; split_ifs at h
      rw [stsActA_eq_self (by intro h; exact hnr h.2.1)]; exact H
  · rw [show decide (t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = false from decide_eq_false e1]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨WritesIn.refl _ _, ?_⟩
    rw [stsActA_eq_self (by intro h; exact e1 (specPtr_inj (h.1.trans hcur)))]; exact H

end

end

end Fl4ProofsA64.P3.Sched
