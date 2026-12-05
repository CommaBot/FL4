/-
P3 (aarch64, A64-P3 non-vacuity witness 2b): **`hGap` of `kernelEntry_recGA`, discharged from the record**.

`hGap` asks `SchedGapFreeA` at every state the body reaches. Its three platform fields are facts of the arch; its
`timer` field is about the state `s4` that `schedule` reaches after the SC switch. Nothing here is specific to a
witness state:

* `gapViewA`: the timer view of the model: constant, the `ARMED` word and the earliest custom timer of the `s4` that the
  body's end state determines (the program from the body's end to the SC switch is deterministic);
* `switch_factsA`: from the record at the body's end, `s4` runs core 0 and its current thread has an active SC. It runs
  the scheduler's refinement (`timer.fire`, `awaken`, select, switch) once more, up to `s4`;
* `schedGapFreeA_recA`: `SchedGapFreeA` at any record state;
* `wit2b_hGapA`: the premise `hGap` of `kernelEntry_recGA` / `kernelEntrySend_recGA` at the model arch `AR1`.

Premises of `wit2b_hGapA`: [P] `OpaqueWA`, `ArchSwFA` (inhabited for the model arch on the `ArchSwFA` line), [S] `hCs`.
New module.
-/
import Fl4ProofsA64.P3.Stage3SysTopA
import Fl4ProofsA64.P3.A64Wit2ArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-! ## The view -/

/-- `schedule` from the body's end state `r` up to the SC switch (the `s4` of `SchedGapFreeA.timer`). -/
def gapPhaseA (st : machine.Store S) (ar : machine.Arch A) [LawfulStore st] (r : S × A) : Result S := do
  let start ← sched.awaken st ar r.1 r.2
  let sel ← scheduleSelectActionA (st := st) (ar := ar) start.1 start.2
  let s0 ← sched.set_action st sel.1 sched.ACTION_RESUME_CURRENT
  let sw ← sched.switch_sched_context st ar s0 sel.2
  ok sw.1

/-- What a timer view shows of the concrete state `s`. -/
def ViewOfA (st : machine.Store S) [L : LawfulStore st] (s : S) (v : Fl4TimerView) : Prop :=
  v.armed = (L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)).bv ∧
    ∀ e, fl4_core_a64.timer.earliest st s = ok e → v.earliest = e.bv

/-- **The timer view** of the run whose body is `body` (module docstring). -/
def gapViewA (st : machine.Store S) (ar : machine.Arch A) [LawfulStore st] (body : Result (S × A)) :
    State Unit → Fl4TimerView := fun _ =>
  @Classical.epsilon _ ⟨⟨0, 0⟩⟩ fun v => ∀ r s4, body = ok r → gapPhaseA st ar r = ok s4 → ViewOfA st s4 v

theorem viewOf_existsA (s : S) : ∃ v, ViewOfA st s v := by
  by_cases h : ∃ e, fl4_core_a64.timer.earliest st s = ok e
  · obtain ⟨e, he⟩ := h
    refine ⟨⟨(L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)).bv, e.bv⟩, rfl, fun e' h' => ?_⟩
    rw [he] at h'
    rw [ok_inj_ff h']
  · exact ⟨⟨(L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)).bv, 0⟩, rfl, fun e he => (h ⟨e, he⟩).elim⟩

theorem gapView_specA {body : Result (S × A)} {r : S × A} {s4 : S} (hb : body = ok r)
    (hp : gapPhaseA st ar r = ok s4) (σ : State Unit) : ViewOfA st s4 (gapViewA st ar body σ) := by
  have ex : ∃ v, ∀ r' s', body = ok r' → gapPhaseA st ar r' = ok s' → ViewOfA st s' v := by
    obtain ⟨v, hv⟩ := viewOf_existsA (st := st) s4
    refine ⟨v, fun r' s' hb' hp' => ?_⟩
    rw [hb] at hb'
    rw [← ok_inj_ff hb', hp] at hp'
    rw [← ok_inj_ff hp']
    exact hv
  exact Classical.epsilon_spec ex r s4 hb hp

theorem earliest_okA (s : S) : ∃ e, fl4_core_a64.timer.earliest st s = ok e := by
  unfold fl4_core_a64.timer.earliest
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok,
    eq_of_spec_fd (obj.Tcb.is_null.spec _), bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, eq_of_spec_fd (obj.Tcb.timer_deadline.val s _)⟩

/-! ## The state at the SC switch -/

private theorem resumeWordA' : (.resumeCurThread : SchedulerAction) = actOfA sched.ACTION_RESUME_CURRENT := by
  unfold sched.ACTION_RESUME_CURRENT actOfA
  decide

private theorem setActionResumeA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) :
    sched.set_action st s sched.ACTION_RESUME_CURRENT ⦃ s' =>
      YieldQueueRelA (st := st) Z m κ s' { σ with schedulerAction := .resumeCurThread } ∧
      MFrA (st := st) Z m s s' σ { σ with schedulerAction := .resumeCurThread } ⦄ := by
  refine WP.spec_mono (sched.set_action.spec s _) ?_
  rintro s' rfl
  have f := H.sched.toSchedSRN.act_wr sched.ACTION_RESUME_CURRENT
  obtain ⟨states, mcp, links⟩ := yieldQueueFrameA (σ' := { σ with schedulerAction := .resumeCurThread })
    H.sched H.states H.mcp H.links rfl (f.mono fun _ w => Or.inr w)
  exact ⟨⟨H.sched.set_action _ resumeWordA' (fun t e => by cases e), states, mcp, links⟩, MFrA.of_sw rfl f⟩

/-- The context of the selection's outcome holds after the action reset (`ScScheduleA`'s private lemma). -/
private theorem contextResetA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s1 : S} {σ : State Unit}
    (H1 : YieldQueueRelA (st := st) Z m κ s1 { σ with schedulerAction := .resumeCurThread })
    (context : ScheduleContextInputsA (st := st) Z m s σ) :
    ScheduleContextInputsA (st := st) Z m s1 { σ with schedulerAction := .resumeCurThread } := by
  obtain ⟨t, ht, hc, link⟩ := context.selected
  obtain ⟨t', htb, fromWord⟩ := H1.sched.sch.tcb (L.curW s1) H1.sched.curT
  have hh : σ.kheap σ.curThread = some (.tcb t') := by rw [H1.sched.sch.curThread]; exact htb
  obtain rfl := KernelObject.tcb.inj (Option.some.inj (ht.symm.trans hh))
  have nz : L.mem s1 (scA (L.curW s1)) ≠ 0#u64 := by
    intro e
    rw [fromWord, optScA, if_pos e] at link
    cases link
  have word : L.mem s1 (scA (L.curW s1)) = L.mem s (scA (L.curW s)) := by
    refine H1.sched.scp.inj _ (H1.sched.rest.scMem _ H1.sched.curT nz) _ hc ?_
    rw [fromWord, optScA, if_neg nz] at link
    exact Option.some.inj link
  refine ⟨⟨t, ht, by rw [word]; exact hc, by rw [word]; exact link⟩, ?_⟩
  rw [word]
  exact context.refresh

set_option maxHeartbeats 1000000 in
/-- **The concrete state after the SC switch** (module docstring): core 0, and the current thread has a related SC with
a nonzero refill capacity. -/
theorem switch_factsA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (oneDomain : numDomains = 1) (minAgree : fl4MinBudget = MIN_BUDGET) (ticks : ∀ a', ScCfgTimeAgreeA ar a')
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (B : BodyOKA σ m) {start selected : S × A} {s0 s4 : S}
    (wake : sched.awaken st ar s a = ok start)
    (sel : scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected)
    (e0 : sched.set_action st selected.1 sched.ACTION_RESUME_CURRENT = ok s0)
    (e4 : sched.switch_sched_context st ar s0 selected.2 = ok (s4, selected.2)) :
    (L.cpu s4).val = 0 ∧ L.mem s4 (scA (L.curW s4)) ≠ 0#u64 ∧
      (L.rmax s4 (L.mem s4 (scA (L.curW s4)))).val ≠ 0 := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := fun a =>
    WP.spec_mono (ticks a).minBudget fun _ h => h.trans minAgree
  have fireR := JStage3A.fire_budgetA hA hPl J hcore B.sw B.toBodyExitA
    (JStage3A.fireSigA hA hPl hCs h1 hmb hmax htu)
  have F0 : fl4_core_a64.timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) { Z with Q := Q, R := R } m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      (σ = σ → fl4TimerFires σ σ1 → FiredFFA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) m s a BodyExitA r.1 σ1) ⦄ := by
    refine WP.spec_mono (reachedResultA fireR) ?_
    rintro r ⟨er, σ1, Q, Rl, hf, J1, R1, X1⟩
    refine ⟨σ1, Q, Rl, hf, J1.yieldQueueA, fun c hc x hx => ?_, fun _ _ => ⟨r.2, Q, Rl, er, J1, R1, X1⟩⟩
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc
    rw [hy] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    rw [hs]; rfl
  obtain ⟨r, er, sF, σ1, σ2, Q, R, FFh, fires, waking, wakeRel, Fa, SF⟩ := spec_ex_fd (awaken_stepA (FF := fun _ s1 σ0 σ1 => σ0 = σ → fl4TimerFires σ σ1 →
      FiredFFA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) m s a BodyExitA s1 σ1) F0)
  rw [wake] at er
  obtain rfl := ok_inj_ff er
  obtain ⟨a1, Qf, Rf, ef, J1, R1, B1⟩ := FFh rfl fires
  have steps := JStage3A.selectionA (Z := Z) (Q := Qf) (R := Rf) J1 hCs h1 R1 waking wakeRel (MFrA.ofParts Fa.wr Fa.keep Fa.sz) SF
    (awaken_archA ef wake) (JStage3A.vsRootOK J1) (JStage3A.idleVtOf J1 J1.idleGapA.1 J1.idleGapA.2.1)
  obtain ⟨r2, er2, σ3, Q', _, selection, _, H3, _, _⟩ :=
    spec_ex_fd (select_action_refinesA wakeRel arch steps.action steps.domain steps.roots)
  rw [sel] at er2
  obtain rfl := ok_inj_ff er2
  have core := JStage3A.tailCoreA J1 R1 B1 h1 oneDomain waking selection H3
  obtain ⟨t0, e0', H0, F0'⟩ := spec_ex_fd (setActionResumeA H3)
  rw [e0] at e0'
  obtain rfl := ok_inj_ff e0'
  have ready := contextResetA H0 core.1
  obtain ⟨t, ht, hc, link⟩ := ready.selected
  have account := switch_sched_context_refinesA (a := selected.2) H0 ht hc rfl link ready.refresh
    (fun s1 σ1' H1 F1 h => core.2 s0 _ s1 σ1' H0 rfl F0' H1 F1 h) minAgree (ticks _)
  obtain ⟨r4, e4', τ, sw, -, H4, -⟩ := spec_ex_fd account
  rw [e4] at e4'
  obtain rfl := ok_inj_ff e4'
  have cpu : (L.cpu s4).val = 0 := by
    have := hCs _ H4.sched.sch.cpuCs
    change (L.cpu s4).val < fl4A64Platform.numNodes at this
    omega
  -- the selected thread's SC is active before the switch, and the switch keeps that
  have mem : ((), τ) ∈ (fl4SwitchSchedContext (Z := Unit)
      { σ3 with schedulerAction := .resumeCurThread }).1 := by rw [sw]; exact Set.mem_singleton _
  have K : ActKeepA { σ3 with schedulerAction := .resumeCurThread } τ :=
    (inferInstance : APresInst (fl4SwitchSchedContext (Z := Unit))).pres _ _ mem
  obtain ⟨y, n, hy, rel⟩ := H0.sched.scr.sc _ hc
  have act : scActive y = true := by
    by_cases sp : y.scSporadic = true
    · have w := rel.sporadic.symm.trans sp
      have ne := rel.spor (of_decide_eq_true w)
      rw [rel.max] at ne
      simpa [scActive, activeSc, Nat.pos_iff_ne_zero] using ne
    · exact (ready.refresh y n hy sp).1
  obtain ⟨y', hy', act'⟩ := K.2.2.2.2.2.2 _ y n hy
  have cur : τ.curThread = specPtr (L.curW s4) := H4.sched.sch.curThread
  have htτ : τ.kheap (specPtr (L.curW s4)) = some (.tcb t) := by
    rw [← cur, K.2.1]
    exact (K.2.2.2.1 _ t).2 ht
  obtain ⟨x4, hx4, link4⟩ := H4.sched.sch.tcb (L.curW s4) H4.sched.curT
  obtain rfl := KernelObject.tcb.inj (Option.some.inj (htτ.symm.trans hx4))
  have nz : L.mem s4 (scA (L.curW s4)) ≠ 0#u64 := by
    intro z
    rw [link, optScA, if_pos z] at link4
    cases link4
  refine ⟨cpu, nz, ?_⟩
  have hname : scNameA m (L.mem s0 (scA (L.curW s0))) = scNameA m (L.mem s4 (scA (L.curW s4))) := by
    rw [link, optScA, if_neg nz] at link4
    exact Option.some.inj link4
  obtain ⟨z, k, hz, rel4⟩ := H4.sched.scr.sc _ (H4.sched.rest.scMem _ H4.sched.curT nz)
  rw [← hname, hy'] at hz
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
  rw [rel4.max]
  have := act'.trans act
  simpa [scActive, activeSc, Nat.pos_iff_ne_zero] using this

/-! ## `SchedGapFreeA` from the record -/

/-- **`SchedGapFreeA` at a record state** (module docstring), with the view `gapViewA` of the run that reached it. -/
theorem schedGapFreeA_recA {AR : A → HwRootA → Prop} {Cs : Set U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {body : Result (S × A)}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (oneDomain : numDomains = 1) (minAgree : fl4MinBudget = MIN_BUDGET) (ticks : ∀ a', ScCfgTimeAgreeA ar a')
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (sni : ∀ a', SniHypA ar tm a' 0) (hb : body = ok (s, a))
    (R : A64RelS3fx st AR ar hPl.ipa fl4A64Platform.numNodes Cs s a σ m) :
    SchedGapFreeA st m s a σ ar tm (gapViewA st ar body) := by
  obtain ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hZ, J, B⟩ := R
  refine ⟨oneDomain, minAgree, ticks, ?_⟩
  intro start selected Z3 σ3 wake sel C σ0 s0 s4 σ4 e0 e4 sw _ _ hY _
  have hCs' : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes := fun c hc => hCs c (hZ ▸ hc)
  obtain ⟨cpu, nz, rm⟩ := switch_factsA hA hPl arch hCs' h1 oneDomain minAgree ticks hmax htu J B wake sel e0 e4
  refine ⟨?_, cpu ▸ sni selected.2⟩
  obtain ⟨κ4, Y⟩ := hY
  have phase : gapPhaseA st ar (s, a) = ok s4 := by
    unfold gapPhaseA
    rw [wake, bind_ok, sel, bind_ok, e0, bind_ok, e4, bind_ok]
  have view := gapView_specA (st := st) (ar := ar) hb phase σ4
  obtain ⟨earliest, he⟩ := earliest_okA (st := st) s4
  refine ⟨earliest, he, view.2 _ he, view.1, ?_⟩
  obtain ⟨x, hx, link⟩ := Y.sched.sch.tcb (L.curW s4) Y.sched.curT
  have cur : σ4.curThread = specPtr (L.curW s4) := Y.sched.sch.curThread
  rw [← cur] at hx
  have mem : ((), σ4) ∈ (fl4SwitchSchedContext (Z := Unit) σ0).1 := by rw [sw]; exact Set.mem_singleton _
  have hc : x.tcbSchedContext = some σ4.curSc := fl4SwitchSchedContext_hc σ0 trivial ((), σ4) mem x hx
  have hname : scNameA m (L.mem s4 (scA (L.curW s4))) = σ4.curSc := by
    rw [hc, optScA, if_neg nz] at link
    exact (Option.some.inj link).symm
  obtain ⟨y, n, hy, rel⟩ := Y.sched.scr.sc _ (Y.sched.rest.scMem _ Y.sched.curT nz)
  rw [hname] at hy
  refine ⟨x, y, n, hx, hc, hy, ?_⟩
  rw [rel.max] at rm
  simpa [scActive, activeSc, Nat.pos_iff_ne_zero] using rm

end

end

end Fl4ProofsA64.P3.Sched

/-! ## The model arch -/

namespace Fl4ProofsA64.P3.Wit2
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`hGap` of `kernelEntry_recGA` at the model arch** (module docstring). For `kernelEntrySend_recGA` take
`e := .syscall number rep call` and `Cs := Z.Cs`. -/
theorem wit2b_hGapA (O : OpaqueWA) {AR' : WA → HwRootA → Prop} (arch : ArchSwFA st AR1) {Cs : Set U64}
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) {m : McState} (s : S) (a : WA) (σ : State Unit)
    (e : KEventA) :
    ∀ s' a' τ, kBodyA st AR1 s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' AR1 ar1_plat.ipa fl4A64Platform.numNodes Cs s' a' τ m m' →
      SchedGapFreeA st m' s' a' τ AR1 witTm (gapViewA st AR1 (kBodyA st AR1 s a e)) :=
  fun _ _ _ eb _ _ R => schedGapFreeA_recA ar1_total ar1_plat arch hCs O.nodes O.nd O.hag (ar1_cfgTime O) O.max
    ar1_ticksToUs ar1_sni eb R.2

end

end Fl4ProofsA64.P3.Wit2
