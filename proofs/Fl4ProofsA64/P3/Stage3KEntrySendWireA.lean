/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the entries' exhausted-budget branch with the
timeout send to a waiting receiver** (`hSend` of `kentryChargeIrqA` / `kentryChargeRestartA`, waiting-receiver case).

* `TimeoutRecvA`: the case selector (the current thread's timeout handler slot holds an endpoint cap whose endpoint
  has a waiting receiver); `BufOffXA`: the buffer words off the J7 VSpace words.
* **`JStage3A.checkBudgetSendRecvA`** (`check_budget`) and **`JStage3A.checkBudgetRestartSendRecvA`**
  (`check_budget_restart`: the current thread is blocked after the send, so no Restart).
* **`kentryChargeIrqSendA`**, **`kentryChargeRestartSendA`**: `kentryChargeIrqA` / `kentryChargeRestartA` with
  `hSend` discharged under `TimeoutRecvA`; the other send cases (no receiver: record edit #8c) stay the named premise
  `hSendO`.

Named premises: `kentryChargeIrqA`'s [J] `T`, `hni`; [P] `hA`, `hCs`, `one`, `hag`, `hmb`, `hLimit`; lift 2b's [P]
`hmax`, `htu`, `hconv`; [J] `hX` (`BufOffXA` at every record state: the J7 VSpace words are off the IPC buffers); [J] `hSendO` (the timeout send without a waiting
receiver). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntrySendA
import Fl4ProofsA64.P3.Stage3KEntryRestartA
import Fl4ProofsA64.P3.Stage3EntryValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The waiting-receiver case of the timeout send** at a state (module docstring). -/
def TimeoutRecvA (Z : XSetsA) (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (xt : Tcb) (slot ep hbg : U64) (sd rv g gr : Bool) (d : U64) (q : List ObjRef),
    σ.kheap σ.curThread = some (.tcb xt) ∧ obj.Tcb.slot (L.curW s) layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot ∧
    IsSlotA Z.th slot ∧ capA st s slot = .Endpoint ep hbg sd rv g gr ∧
    tcbCnodeMap xt (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)) ∧
    ep ∈ E ∧ σ.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q)))

variable (st) in
/-- [J] The IPC buffer words are off the J7 VSpace words. -/
def BufOffXA (Z : XSetsA) (H : Heap) (OS Pp Tb : Set U64) (Lv : U64 → Nat) (Bf : Set (U64 × Word)) (s : S) :
    Prop :=
  (∀ Pt Ub, FrUb st Ub OS s → VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → ∀ b, VsR (L.ksb s) Pt b → ¬ BufW Bf b)

end

section rec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`check_budget` on an exhausted head refill, from the record across `charge_budget … true`** (`CH`, with the
current thread blocked after it). -/
theorem JStage3A.checkBudgetOfChargeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : CurInvA σ) (hMin : Fl4MinBudgetAgreeA ar a)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : ¬ NoTimeoutA σ.consumedTime σ)
    (CH : ∀ used : U64, ¬ NoTimeoutA used.bv σ → sched.charge_budget st ar s a used true ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv true σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      τ.curThread = σ.curThread ∧ ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ r.1 = false ∧ τ.curThread = σ.curThread ∧
      ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  have H0 := J.yieldQueueA
  let used := L.mem s (L.nodeA s layout.node.CONSUMED)
  have hUsed : σ.consumedTime = used.bv := H0.sched.rest.consumed
  unfold sched.check_budget
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok]
  have dec := entryBudgetDecisionA H0.sched.toSchedSRN I J.sinv.mc a hMin
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok] at dec
  refine WP.spec_bind dec ?_
  rintro b ⟨e, -⟩
  have hb : b = false := by
    have q := e.symm.trans hex
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst q))).1
  subst hb
  have spec : fl4CheckBudget (Z := Unit) σ =
      (fl4ChargeBudget used.bv true >>= fun _ => (pure false : SMonad Unit Bool)) σ := by
    unfold fl4CheckBudget
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nd_gets_bindSc, hUsed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (CH used (by rw [← hUsed]; exact hns)) ?_
  rintro ⟨s1, a1⟩ ⟨τ, h, -, JQ, hc, hnr⟩
  change ok (false, s1, a1) ⦃ _ ⦄
  rw [WP.spec_ok]
  refine ⟨τ, ?_, JQ, rfl, hc, hnr⟩
  rw [spec, nd_bind_oneSc h]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`check_budget` at the record on an exhausted head refill taking the timeout send to a waiting receiver.** -/
theorem JStage3A.checkBudgetSendRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) (hX : BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : ¬ NoTimeoutA σ.consumedTime σ) (hR : TimeoutRecvA st Z E s σ) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ r.1 = false ∧ τ.curThread = σ.curThread ∧
      ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄ := by
  obtain ⟨xt, slot, ep, hbg, sd, rv, g, gr, d, q, hkt, hslot, hsl, hcap, hgc, he, hk⟩ := hR
  exact J.checkBudgetOfChargeA I hMin hex hns fun used hu =>
    J.chargeSendRecvA noSwitch I Idle hcore hni hCs one hag hMin hLimit hmax htu hconv hA En hX used hu hkt hslot
      hsl hcap hgc he hk

set_option maxHeartbeats 2000000 in
/-- **`check_budget_restart` from `check_budget`'s outcome with the current thread blocked** (`CB`): no Restart. -/
theorem JStage3A.checkBudgetRestartOfCheckA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (CB : sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ r.1 = false ∧ τ.curThread = σ.curThread ∧
      ∀ x, τ.kheap τ.curThread = some (.tcb x) → runnable x.tcbState = false ⦄) :
    sched.check_budget_restart st ar s a ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ := by
  unfold sched.check_budget_restart
  refine WP.spec_bind CB ?_
  rintro ⟨r, s1, a1⟩ ⟨τ, h, ⟨Q, Rl, co, cs, J1⟩, hr, -, hnr⟩
  dsimp only at h J1 hr
  subst hr
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (sched.cur_thread.spec s1) ?_
  intro t ht
  change t = L.curW s1 at ht
  subst ht
  simp only [Bool.false_eq_true, ↓reduceIte]
  have cT1 : τ.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  obtain ⟨x, hkτ⟩ := J1.sinv.curTcb
  have c1 := (J1.ep.at_tcb J1.sr.curT (x := x) (by rw [← cT1]; exact hkτ)).st
  have hrx : ¬ runnable x.tcbState = true := by rw [hnr x hkτ]; simp
  have spec : ∀ {τ' : State Unit}, (NonDet.when (¬(false = true) ∧ runnable x.tcbState = true)
      (setThreadState (Z := Unit) τ.curThread .restart)) τ = ({((), τ')}, False) →
      fl4CheckBudgetRestart (Z := Unit) σ = ({(false, τ')}, False) := by
    intro τ' hw
    unfold fl4CheckBudgetRestart
    rw [nd_bind_oneSc h, nd_gets_bindSc, nd_bind_oneSc (show getThreadState (Z := Unit) τ.curThread τ =
      ({(x.tcbState, τ)}, False) from threadGet_eqSc _ hkτ), nd_bind_oneSc hw]
    rfl
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s1 (L.curW s1))]
  simp only [bind_ok]
  have hrun : ¬ Fl4ProofsA64.P1.Runnable (L.mem s1 (stA (L.curW s1))) := fun e => hrx ((runnable_iffA c1).1 e)
  rw [decide_eq_false (show ¬ (_ ∨ _ ∨ _) from hrun)]
  simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  refine ⟨τ, spec ?_, Q, Rl, co, cs, J1⟩
  unfold NonDet.when
  rw [if_neg (fun e => hrx e.2)]
  rfl

set_option maxHeartbeats 2000000 in
/-- **`check_budget_restart` at the record taking the timeout send to a waiting receiver**: the current thread is
blocked after the send, so no Restart. -/
theorem JStage3A.checkBudgetRestartSendRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) (hX : BufOffXA st Z H OS Pp Tb Lv Bf s)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : ¬ NoTimeoutA σ.consumedTime σ) (hR : TimeoutRecvA st Z E s σ) :
    sched.check_budget_restart st ar s a ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ :=
  J.checkBudgetRestartOfCheckA
    (J.checkBudgetSendRecvA noSwitch I Idle hcore hni hCs one hag hMin hLimit hmax htu hconv hA En hX hex hns hR)

set_option maxHeartbeats 1000000 in
/-- **The interrupt entry's exhausted-budget branch with the waiting-receiver timeout send** (module docstring). -/
theorem kentryChargeIrqSendA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hA : P0.ArchTotal ar) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) → JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → BufOffXA st Z H OS Pp Tb Lv Bf s1)
    (hSendO : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 → ¬ TimeoutRecvA st Z E s1 σ1 →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget st ar) fl4CheckBudget := by
  refine kentryChargeIrqA noSwitch hni hCs one hag hmb hLimit (fun s1 a1 σ1 J1 => J1.entryValidA) hA fun s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns => ?_
  by_cases hR : TimeoutRecvA st Z E s1 σ1
  · have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
        e1)))).2.symm
    have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
    have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
    refine WP.spec_mono (J1.checkBudgetSendRecvA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 hCs one hag (hmb a1)
      (hLimit a1) hmax htu hconv hA En1 (hX s1 a1 σ1 hu e1 J1) hex hns hR) ?_
    rintro r ⟨τ, h, Q, -⟩
    exact ⟨τ, h, Q⟩
  · exact hSendO s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns hR

set_option maxHeartbeats 1000000 in
/-- **The syscall and fault entries' exhausted-budget branch with the waiting-receiver timeout send** (module
docstring). -/
theorem kentryChargeRestartSendA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hA : P0.ArchTotal ar) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) → JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → BufOffXA st Z H OS Pp Tb Lv Bf s1)
    (hSendO : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 → ¬ TimeoutRecvA st Z E s1 σ1 →
      sched.check_budget_restart st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart := by
  refine kentryChargeRestartA noSwitch hni hCs one hag hmb hLimit (fun s1 a1 σ1 J1 => J1.entryValidA) hA
    fun s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns => ?_
  by_cases hR : TimeoutRecvA st Z E s1 σ1
  · have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
        e1)))).2.symm
    have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
    have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
    exact J1.checkBudgetRestartSendRecvA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 hCs one hag (hmb a1)
      (hLimit a1) hmax htu hconv hA En1 (hX s1 a1 σ1 hu e1 J1) hex hns hR
  · exact hSendO s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns hR

end rec

end

end Fl4ProofsA64.P3
