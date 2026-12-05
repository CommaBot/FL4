/-
P3 (aarch64, A64-P3 Stage-3 integration, G3): **`after_invocation` of a preempted invocation** (`afterPreemptA`): the
body of the callers' plug-in `hPre` (`sendBodyScopeA`, `cnodeCopyBodyA`, `VsBodyA`, `sendBodyErrA`), from
`A64RelPS3` and `PreExitA`: `check_budget` for a schedulable current thread, else `charge_budget … false` for an active
current SC, else the clear of the consumed time, then the pending interrupt.

* `SendPA`: the timeout-fault plug-in without a waiting receiver, free of the scheduler action.
* **`hSendO_of_hSendP`**: it gives `kentryChargeIrqSendA`'s `hSendO`, so the kernel-entry assembly discharges one term.
* **`afterPreemptA`**.

The pending interrupt is **`take_ofA`** (`P3/Stage3PreemptIrqA`): `pending := pendingIrqA poll preemptServiceA`,
`JStage3A.handleInterruptA` at the polled state. The old [J] `take` is gone.

Named premises: [J] **`CurScChargeableA`** (`chargeable`) (must be discharged before merge); the interrupt entry's
set, the same definitions and tags (`P3/Stage3PreemptIrqA`): [P] `PollAgreeA` (`hpoll`), [P] `IrqArchA` (`K`), [P]
`hMax`, [P] `ArchPlat` (`hPl`, `nA = hPl.ipa`), `line` (`IrqLineA`: [P] `num`, [J] `active`, [S] `noResched`,
`reserved`). [J] `T`, `hX`, `hSend`
(`SendPA`); [S] `hnd` (one domain); [P] `hA`, `hCs`, `one`, `hag`, `hmb`, `hLimit`, `hmax`, `htu`, `hconv`, `clk`.
-/
import Fl4ProofsA64.P3.Stage3PreemptChargeA
import Fl4ProofsA64.P3.Stage3BudgetFalseA
import Fl4ProofsA64.P3.Stage3PartialA
import Fl4ProofsA64.P3.Stage3PreemptIrqA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- The body-end facts after a charge: no consumed time, `choose_new_thread` pending. -/
theorem bodyOKA_chargedPreA {σ τ : State Unit} {m : McState} (P : BodyPPA σ m) (C : ChargedA σ τ) : BodyOKA τ m := by
  refine ⟨⟨?_, fun y n _ _ h => ?_, fun h => ?_⟩, fun t e => ?_, fun h => ?_, fun y n _ _ _ h => absurd C.used h⟩
  · have := P.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [C.time, C.lmt]; exact this
  · rcases h with h | h
    · exact absurd C.used h
    · rw [C.act] at h; cases h
  · rw [C.act] at h; cases h
  · rw [C.act] at e; cases e
  · rw [C.csc] at h ⊢; exact P.scNotIdle h

/-- A `check_budget` on an insufficient head from a schedulable current thread charges. -/
theorem fl4CheckBudget_chargedA {σ τ : State Unit} {b : Bool} (h : schedulable σ.curThread σ = true)
    (spec : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (e : fl4CheckBudget (Z := Unit) σ = ({(b, τ)}, False)) : ChargedA σ τ := by
  have h1 : (b, τ) ∈ (fl4CheckBudget (Z := Unit) σ).1 := by rw [e]; exact Set.mem_singleton _
  unfold fl4CheckBudget at h1
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rw [nd_gets_bindSc] at h1
  obtain ⟨⟨⟨⟩, σ2⟩, h2, h3⟩ := mem_bindA.1 h1
  have e3 : (b, τ) = (false, σ2) := h3
  obtain ⟨-, es⟩ := Prod.mk.inj e3
  subst es
  exact fl4ChargeBudget_doneA h h2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- [J] **The timeout send without a waiting receiver, at the record**: `kentryChargeIrqSendA`'s `hSendO` without the
timestamp equation, with `ChargeEntryA` replaced by the facts free of the scheduler action. -/
def SendPA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA)
    (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) : Prop :=
  ∀ s1 a1 σ1,
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
    ChargeFactsA st Ac s1 → (∀ u, σ1.schedulerAction ≠ .switchThread u) →
    (∀ d p, σ1.curThread ∉ σ1.readyQueues d p) → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
    fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
    ¬ NoTimeoutA σ1.consumedTime σ1 → ¬ TimeoutRecvA st Z E s1 σ1 →
    sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`SendPA` gives `kentryChargeIrqSendA`'s `hSendO`.** -/
theorem hSendO_of_hSendP {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (h : SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock) :
    ∀ s1 a1 σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 → ¬ TimeoutRecvA st Z E s1 σ1 →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄ := by
  intro s1 a1 σ1 e1 J1 En1 CI1 Act1 Cl1 hex hns hR
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
      e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  exact h s1 a1 σ1 J1 ⟨En1.cA, fun r => ⟨(En1.run r).1, (En1.run r).2.1⟩⟩ sw1 (J1.sinv.ctQ (J1.resumeA En1.act))
    CI1 Act1 Cl1 hex hns hR

set_option maxHeartbeats 4000000 in
/-- **`after_invocation` of a preempted invocation** (module docstring): the conclusion is the callers' `hPre` body.
[J] `take` (record with `BodyOKA`, `mcs_preemption_point` equation; no `PartFrA`: fallback in the module docstring) and
[J] `hch` (`chargeable`) must be discharged before merge. -/
theorem afterPreemptA {Cs : Set U64} {Clock : A → MachineState → Prop} {poll : SMonad Unit (Option Word)}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) (K : IrqArchA ar AR (fun _ _ => True))
    (hMax : kernelConfig.maxIRQ = 5375) (hpoll : PollAgreeA ar AR poll) (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hnd : numDomains = 1) (hn : n = fl4A64Platform.numNodes)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (clk : Clock a σ.machineState)
    (T : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ m → EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hX : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ m → BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hSend : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock)
    (hRel : A64RelPS3 st AR ar nA n Cs s a σ m) (hPre : PreExitA σ) (hch : CurScChargeableA σ)
    (line : ∀ (r : S × A) (τ : State Unit) (irq : U64) (a' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s a = ok r → A64RelS3 st AR ar nA n Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineA st r.1 irq) :
    syscall.after_invocation st ar s a (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ StepPostA (fun s' a' υ => A64RelS3 st AR ar nA n Cs s' a' υ m)
        (fl4PreemptionPath (pendingIrqA poll preemptServiceA)) σ
        r.2 ⦄ := by
  subst hn
  obtain ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, eCs, J, P⟩ := hRel
  obtain ⟨noSwitch, hnq, hsc, hrel, hrun, hown⟩ := hPre
  have rec_ : ∀ s' a' τ, JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
      s' a' τ → BodyOKA τ m → A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' τ m := by
    rintro s' a' τ ⟨Q, Rl, co, cs, J1⟩ B
    exact ⟨{ Z with Q := Q, R := Rl, curOf := co, curScOf := cs }, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf,
      stack, κ, eCs, J1, B⟩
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
  refine afterInvocationPreempt_refinesA (pending := pendingIrqA poll preemptServiceA)
    (Rel := fun s' a' υ => A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' υ m)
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
        have T' := T Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ eCs J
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
        · exact hSend Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ eCs s a σ J Fc noSwitch hnq I Idle clk hex hns hR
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

end

end Fl4ProofsA64.P3
