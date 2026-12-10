/-
P3 (aarch64, A64-P4 S3b, fourth mid-point corollary): **the record between the preemption budget step and the
interrupt**. `afterPreempt_midA` is `afterPreemptA` (same premises, same proof) with `PreemptMidA` added to the post:
the record at the state `mcs_preemption_point` reached, the spec budget step to it and the interrupt run from it.
Additive: no existing statement changes. No new premise. New module.
-/
import Fl4ProofsA64.P3.Stage3HPreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- The point between the budget step and the interrupt of a preempted invocation (module docstring). -/
def PreemptMidA {S : Type} (st : machine.Store S) [LawfulStore st] {A : Type} (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) (nA : U64) (n : Nat) (Cs : Set U64) (m : McState) (s : S) (a : A) (σ : State Unit)
    (pending : SMonad Unit Unit) (υ : State Unit) : Prop :=
  ∃ (r : S × A) (τm : State Unit), syscall.mcs_preemption_point st ar s a = ok r ∧
    A64RelS3 st AR ar nA n Cs r.1 r.2 τm m ∧
    ((), τm) ∈ (fl4PreemptionPath (Z := Unit) (Fl4Spec.NonDet.pure ()) σ).1 ∧ ((), υ) ∈ (pending τm).1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem budgetMem_checkA {σ τ : State Unit} {b : Bool} (h : schedulable σ.curThread σ = true)
    (mem : (b, τ) ∈ (fl4CheckBudget (Z := Unit) σ).1) :
    ((), τ) ∈ (fl4PreemptionPath (Z := Unit) (Fl4Spec.NonDet.pure ()) σ).1 := by
  unfold fl4PreemptionPath
  refine mem_bindA.2 ⟨(σ.curThread, σ), rfl, mem_bindA.2 ⟨(true, σ), by rw [← h]; rfl, ?_⟩⟩
  dsimp only
  rw [if_pos rfl]
  exact mem_bindA.2 ⟨(b, τ), mem, rfl⟩

theorem budgetMem_chargeA {σ τ : State Unit} (h : schedulable σ.curThread σ = false)
    (hact : getScActive (Z := Unit) σ.curSc σ = ({(true, σ)}, False))
    (mem : ((), τ) ∈ (fl4ChargeBudget (Z := Unit) σ.consumedTime false σ).1) :
    ((), τ) ∈ (fl4PreemptionPath (Z := Unit) (Fl4Spec.NonDet.pure ()) σ).1 := by
  unfold fl4PreemptionPath
  refine mem_bindA.2 ⟨(σ.curThread, σ), rfl, mem_bindA.2 ⟨(false, σ), by rw [← h]; rfl, ?_⟩⟩
  dsimp only
  rw [if_neg Bool.false_ne_true]
  refine mem_bindA.2 ⟨(σ.curSc, σ), rfl, mem_bindA.2 ⟨(true, σ), by rw [hact]; rfl, ?_⟩⟩
  dsimp only
  rw [if_pos rfl]
  exact mem_bindA.2 ⟨(σ.consumedTime, σ), rfl, mem_bindA.2 ⟨((), τ), mem, rfl⟩⟩

theorem budgetMem_clearA {σ : State Unit} (h : schedulable σ.curThread σ = false)
    (hact : getScActive (Z := Unit) σ.curSc σ = ({(false, σ)}, False)) :
    ((), {σ with consumedTime := 0}) ∈ (fl4PreemptionPath (Z := Unit) (Fl4Spec.NonDet.pure ()) σ).1 := by
  unfold fl4PreemptionPath
  refine mem_bindA.2 ⟨(σ.curThread, σ), rfl, mem_bindA.2 ⟨(false, σ), by rw [← h]; rfl, ?_⟩⟩
  dsimp only
  rw [if_neg Bool.false_ne_true]
  refine mem_bindA.2 ⟨(σ.curSc, σ), rfl, mem_bindA.2 ⟨(false, σ), by rw [hact]; rfl, ?_⟩⟩
  dsimp only
  rw [if_neg Bool.false_ne_true]
  exact mem_bindA.2 ⟨((), {σ with consumedTime := 0}), rfl, rfl⟩

/-- `afterInvocationPreempt_refinesA` keeping the mid point. -/
theorem afterInvocationPreempt_midA {AR : A → HwRootA → Prop} {nA : U64} {n : Nat} {Cs : Set U64} {m' : McState}
    {s : S} {a : A} {σ : State Unit} {pending : SMonad Unit Unit} {Final : S → A → State Unit → Prop}
    {t : U64} (thread : sched.cur_thread st s = ok t)
    (eligible : sched.is_schedulable st s t = ok (schedulable σ.curThread σ))
    (check : schedulable σ.curThread σ = true → sched.check_budget st ar s a ⦃ r =>
      ∃ τ, (r.1, τ) ∈ (fl4CheckBudget σ).1 ∧ A64RelS3 st AR ar nA n Cs r.2.1 r.2.2 τ m' ⦄)
    (readSC : schedulable σ.curThread σ = false → ∃ (sc : U64) (active : Bool),
      sched.cur_sc st s = ok sc ∧ sporadic.sc_active st s sc = ok active ∧
        getScActive σ.curSc σ = ({(active, σ)}, False))
    (consumed : sched.consumed st s = ok ⟨σ.consumedTime⟩)
    (charge : schedulable σ.curThread σ = false → getScActive σ.curSc σ = ({(true, σ)}, False) →
      sched.charge_budget st ar s a ⟨σ.consumedTime⟩ false ⦃ r =>
        StepPostA (fun s' a' τ => A64RelS3 st AR ar nA n Cs s' a' τ m') (fl4ChargeBudget σ.consumedTime false) σ r ⦄)
    (clear : schedulable σ.curThread σ = false → getScActive σ.curSc σ = ({(false, σ)}, False) →
      (do let cpu ← st.cur_cpu s
          let s' ← obj.node_set st s cpu layout.node.CONSUMED 0#u64
          ok (s', a)) ⦃ r => A64RelS3 st AR ar nA n Cs r.1 r.2 {σ with consumedTime := 0} m' ⦄)
    (take : ∀ r τ, syscall.mcs_preemption_point st ar s a = ok r → A64RelS3 st AR ar nA n Cs r.1 r.2 τ m' →
      (do let (irq, a') ← ar.take_pending_irq r.2
          syscall.check_interrupt st ar r.1 a' irq) ⦃ out => StepPostA Final pending τ out ⦄) :
    syscall.after_invocation st ar s a (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA (fun s' a' υ => Final s' a' υ ∧
          PreemptMidA st ar AR nA n Cs m' s a σ pending υ) (fl4PreemptionPath pending) σ r.2 ⦄ := by
  refine afterInvocationPreempt_refinesA
    (Rel := fun s' a' τ => A64RelS3 st AR ar nA n Cs s' a' τ m' ∧
      ((), τ) ∈ (fl4PreemptionPath (Z := Unit) (Fl4Spec.NonDet.pure ()) σ).1)
    thread eligible (fun h => WP.spec_mono (check h) fun r ⟨τ, mem, R⟩ => ⟨τ, mem, R, budgetMem_checkA h mem⟩)
    readSC consumed
    (fun h hact => WP.spec_mono (charge h hact) fun r ⟨τ, mem, R⟩ => ⟨τ, mem, R, budgetMem_chargeA h hact mem⟩)
    (fun h hact => WP.spec_mono (clear h hact) fun r R => ⟨R, budgetMem_clearA h hact⟩)
    (fun r τ seen R => WP.spec_mono (take r τ seen R.1) fun out ⟨υ, tail, F⟩ =>
      ⟨υ, tail, F, r, τ, seen, R.1, R.2, tail⟩)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`afterPreemptA` with the mid point** (module docstring). -/
theorem afterPreempt_midA {Cs : Set U64} {Clock : A → MachineState → Prop} {poll : SMonad Unit (Option Word)}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) (K : IrqArchA ar AR (fun _ _ => True))
    (hMax : kernelConfig.maxIRQ = 5375) (hpoll : PollAgreeA ar AR poll) (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hnd : numDomains = 1) (hn : n = fl4A64Platform.numNodes)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (clk : Clock a σ.machineState)
    (hX : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ m → BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hSend : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hRel : A64RelPS3fx st AR ar nA n Cs s a σ m) (hPre : PreExitA σ)
    (line : ∀ (r : S × A) (τ : State Unit) (irq : U64) (a' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s a = ok r → A64RelS3 st AR ar nA n Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineBaseA st r.1 irq) :
    syscall.after_invocation st ar s a (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA (fun s' a' υ => A64RelS3 st AR ar nA n Cs s' a' υ m ∧
          PreemptMidA st ar AR nA n Cs m s a σ (pendingIrqA poll preemptServiceA) υ)
        (fl4PreemptionPath (pendingIrqA poll preemptServiceA)) σ
        r.2 ⦄ := by
  subst hn
  obtain ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, eCs, J, P⟩ := hRel
  obtain ⟨noSwitch, hnq, hsc, hrel, hrun, hown, hch⟩ := hPre
  have rec_ : ∀ s' a' τ, JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
      s' a' τ → BodyOKA τ m → A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' τ m := by
    rintro s' a' τ ⟨Q, Rl, co, cs, J1⟩ B
    exact A64RelS3.ofJ J1 B eCs
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hon : L.mem s (affA (L.curW s)) = L.cpu s := J.sr.curOn
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  have hCsZ : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes := by rw [eCs]; exact hCs
  have hcore := J.curScOnCoreA hCsZ one
  have hni := P.scNotIdle
  have eligible : sched.is_schedulable st s (L.curW s) = ok (schedulable σ.curThread σ) := by
    rw [is_schedulable_eqA, schedulable_eqA J.sr.toSchedSRN htZ (J.sr.toSchedSRN.relOn htZ hon) J.stEqA, ct]
  obtain ⟨y, k, hk0, R⟩ := J.sr.scr.sc _ J.sr.cscC
  have hk : σ.kheap σ.curSc = some (.schedContext y k) := by
    rw [J.sr.toSchedSRN.currentScA]; exact hk0
  have idleT : ∃ x, σ.kheap σ.idleThread = some (.tcb x) ∧ runnable x.tcbState = false := by
    obtain ⟨x, hx, hs⟩ := J.sinv.idleTcb
    exact ⟨x, hx, by rw [hs]; rfl⟩
  -- an unschedulable current thread is not resumed
  have chosen : schedulable σ.curThread σ = false → σ.schedulerAction = .chooseNewThread := by
    intro hun
    cases hact : σ.schedulerAction with
    | chooseNewThread => rfl
    | switchThread u => exact absurd hact (noSwitch u)
    | resumeCurThread =>
      exfalso
      obtain ⟨t, ht⟩ := J.sinv.curTcb
      have hr := hrun hact t ht
      have hni' : σ.curThread ≠ σ.idleThread := fun e => by
        obtain ⟨x, hx, hn⟩ := idleT
        rw [← e, ht] at hx; cases hx; rw [hr] at hn; cases hn
      obtain ⟨⟨x, p, hx, hp, yp, kp, hyp, hya⟩, hnr⟩ := J.schedValid.act hact hni'
      rw [ht] at hx; cases hx
      have ep : p = σ.curSc := by
        rcases hsc t ht with e | e
        · rw [e] at hp; cases hp
        · exact Option.some.inj (hp.symm.trans e)
      have := cfgSchedulableA ht hp hyp hr hya hnr
      rw [hun] at this; cases this
  have take := take_ofA (poll := poll) (nA := nA) hA hPl hnA K hCs one hMax
    (fun a' => WP.spec_mono (hmb a') fun mb h => h.trans hag) hmax htu hpoll line
  refine afterInvocationPreempt_midA (m' := m) (nA := nA) (Cs := Cs) (AR := AR) (pending := pendingIrqA poll preemptServiceA)
    (Final := fun s' a' υ => A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' υ m)
    (cur_thread_ok s) eligible ?check ?readSC ?consumed ?charge ?clear take
  case readSC =>
    intro _
    obtain ⟨active, ea, e⟩ := spec_existsA (sc_active_refinesA J.sr.scr J.sr.cscC hk0)
    refine ⟨L.cscW s, active, eq_of_spec_fd (sched.cur_sc.spec s), ea, ?_⟩
    rw [J.sr.toSchedSRN.currentScA]; exact e
  case consumed =>
    rw [eq_of_spec_fd (sched.consumed.specA s)]
    exact congrArg ok (by rw [J.sr.rest.consumed]; rfl)
  case check =>
    intro hs
    obtain ⟨t, ht⟩ := J.sinv.curTcb
    obtain ⟨hr, -, p, yp, kp, hp, hyp, hya⟩ := schedulable_tcbExA hs ht
    have ep : p = σ.curSc := by
      rcases hsc t ht with e | e
      · rw [e] at hp; cases hp
      · exact Option.some.inj (hp.symm.trans e)
    rw [ep] at hp hyp
    have ey : yp = y := by rw [hk] at hyp; cases hyp; rfl
    have hAx : scActive y = true := ey ▸ hya
    have hipc : ipcQueuedThreadState t.tcbState = false := by
      cases h : t.tcbState <;> rw [h] at hr <;> first | rfl | (cases hr)
    have I : CurInvA σ := ⟨⟨t, ht, hp, hipc⟩, J.sinv.curSc, fun _ y' n' h' => by
      rw [hk] at h'; cases h'; exact hAx, hrel⟩
    have Idle : ActIdleA σ := by
      refine ⟨fun u h => absurd h (noSwitch u), ?_⟩
      obtain ⟨x, yi, ki, hx, hb, -, -⟩ := J.sinv.idleSc
      obtain ⟨x', hx', hs'⟩ := J.sinv.idleTcb
      have ex : x' = x := by rw [hx] at hx'; cases hx'; rfl
      refine ⟨x, hx, hb, ex ▸ hs', fun h => ?_⟩
      obtain ⟨z, hz, hzr⟩ := J.sinv.rlsRun _ h
      rw [hx'] at hz; cases hz
      rw [hs'] at hzr; cases hzr
    have Fc := J.chargeFactsA hk hAx hsc hrel hon
    have H0 := J.yieldQueueA
    by_cases hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False)
    swap
    · -- a sufficient head: nothing changes
      have suff : sched.check_budget st ar s a ⦃ r => r = (true, s, a) ∧
          fl4CheckBudget (Z := Unit) σ = ({(true, σ)}, False) ∧ (OffReadyA σ → OffOKA σ) ⦄ := by
        unfold sched.check_budget
        rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok]
        have dec := entryBudgetDecisionA H0.sched.toSchedSRN I J.sinv.mc a (hmb a)
        rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok] at dec
        refine WP.spec_bind dec ?_
        rintro b ⟨e, off⟩
        have hb : b = true := by
          cases b
          · exact absurd e hex
          · rfl
        subst hb
        simp only [↓reduceIte, is_cur_domain_expired_eqA, bind_ok, WP.spec_ok]
        refine ⟨rfl, ?_, off rfl⟩
        unfold fl4CheckBudget
        rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc e, if_pos rfl, nd_gets_bindSc]
        simp [Fl4Spec.NonDet.gets, Fl4Spec.NonDet.pure, isCurDomainExpired, hnd]
      refine WP.spec_mono suff ?_
      rintro r ⟨er, es, off⟩
      subst er
      refine ⟨σ, by rw [es]; exact Set.mem_singleton _, rec_ _ _ _ J.toQA ?_⟩
      exact ⟨⟨P.validTime, fun y' n' h' hg hc => ⟨P.ready y' n' h' hg hc, off (P.ready y' n' h' hg hc)⟩, P.ctAct⟩,
        P.sw, P.scNotIdle, P.owner⟩
    · have done : sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
          JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
            r.2.1 r.2.2 τ ⦄ := by
        have T' := J.entryValidA (Clock := Clock)
        by_cases hns : NoTimeoutA σ.consumedTime σ
        · exact J.checkBudgetNoSendPreA noSwitch I Idle hcore hni hnq clk T' hag (hmb a) (hLimit a) hex hns hA Fc
        by_cases hR : TimeoutRecvA st Z E s σ
        · obtain ⟨xt, slot, ep', hbg, sd, rv, g, gr, d, q, hkt, hslot, hsl, hcap, hgc, he, hke⟩ := hR
          refine WP.spec_mono (J.checkBudgetOfChargeA I (hmb a) hex hns fun used hu =>
            J.chargeSendRecvCoreA noSwitch I Idle hcore hni hCsZ one hag (hmb a) (hLimit a) hmax htu hconv hnq used
              (J.chargeP1PreA hA Fc noSwitch hnq used true) (hX Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ eCs J)
              hu hkt hslot hsl hcap hgc he hke) ?_
          rintro r ⟨τ, h, Q, -⟩
          exact ⟨τ, h, Q⟩
        · exact hSend Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ eCs J Fc noSwitch hnq I Idle clk hex hns hR
      refine WP.spec_mono done ?_
      rintro r ⟨τ, h, Q⟩
      exact ⟨τ, by rw [h]; exact Set.mem_singleton _,
        rec_ _ _ _ Q (bodyOKA_chargedPreA P (fl4CheckBudget_chargedA hs hex h))⟩
  case charge =>
    intro hun hact
    refine WP.spec_mono (J.chargeUnschedPreA noSwitch hni hnq hsc hrel hown hun hact hch hon hA hag (hmb a)
      (hLimit a) ⟨σ.consumedTime⟩) ?_
    rintro r ⟨τ, h, Q, hc0, ea, ec, et, em⟩
    refine ⟨τ, by rw [h]; exact Set.mem_singleton _, rec_ _ _ _ Q (bodyOKA_chargedPreA P ?_)⟩
    exact ⟨hc0, ea.trans (chosen hun), ec, et, congrArg (·.lastMachineTime) em⟩
  case clear =>
    intro hun _
    refine WP.spec_mono (clearConsumedWriteA (st := st) s a) ?_
    rintro r ⟨e1, e2⟩
    rw [e1, e2]
    exact rec_ _ _ _ J.clearConsumedRecA (bodyOKA_chargedPreA P ⟨rfl, chosen hun, rfl, rfl, rfl⟩)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {n : Nat} {s : S} {a : A} {m : McState}

/-- **`HPreA.ofEnv` keeping the mid point**: same premises. -/
theorem hPre_mid_ofEnvA {Z : XSetsA} {Clock : A → MachineState → Prop} {pending : SMonad Unit Unit}
    {call : Fl4SpecA64.Syscall} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (XP : ExitPlatA st ar Z)
    (E : HPreEnvA st AR ar hPl n Z.Cs m Clock pending s a call) {calling blocking donate : Bool} {s' : S} {a' : A}
    {τ : State Unit}
    (hd : DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
      (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
      (L.mem s (regWA (L.curW s) layout.reg.CAP)))
    (hh : syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Err error.Exc.Preempted, s', a'))
    (h : A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ PreExitA τ ∧ Clock a' τ.machineState) :
    syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA (fun s'' a'' υ => A64RelS3 st AR ar hPl.ipa n Z.Cs s'' a'' υ m ∧
          PreemptMidA st ar AR hPl.ipa n Z.Cs m s' a' τ pending υ) (fl4PreemptionPath pending) τ r.2 ⦄ := by
  obtain ⟨poll, hpoll, hpend, line⟩ := E.poll
  subst hpend
  obtain ⟨⟨m', hg, hRel⟩, hPre, clk⟩ := h
  have hn := E.hn
  subst hn
  refine WP.spec_mono (afterPreempt_midA (m := m') hA hPl rfl E.irq.K E.irq.hMax hpoll XP.env.hCs XP.env.h1 XP.hnd rfl
    XP.hag (fun a' => WP.spec_mono (XP.env.hmb a') fun mb h => h.trans XP.hag.symm) E.hLimit XP.env.hmax XP.env.htu
    XP.hconv clk (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J => BufOffXA.ofBufOff st J.bufOff)
    (E.hSend calling blocking donate s' a' τ hd hh m' ⟨hg, hRel⟩ hPre clk) hRel hPre
    (fun r τ2 irq a2 τ3 h1 h2 => line s' a' r τ2 irq a2 τ3 h1 (A64RelS3.grow hg h2))) ?_
  rintro r ⟨e, τ4, mem, R, rr, τm, seen, Rm, bm, tail⟩
  exact ⟨e, τ4, mem, A64RelS3.grow hg R, rr, τm, seen, A64RelS3.grow hg Rm, bm, tail⟩

end

end

end Fl4ProofsA64.P3
