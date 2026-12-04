/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the fault entries' `deliver`** (`handle_fault` of the
current thread after the budget prefix), wired to Lift 2b's `JSyscallA.faultRecvA` / `faultDonateA` / `faultNullA`.

* `JSyscallA.budgetOkSysA`: `syscall.budget_ok` at the syscall-entry record. Its `true` result is at a
  `JSyscallA` again (the timestamp keeps the action, the current thread and its SC; `OffOKA` from the sufficient head);
  `JSyscallA.budgetOkTrueA` states that at a reached `true` outcome. The `false` branch is `hCharge` as before and its
  result is `false` (`fl4CheckBudgetRestart_falseA`).
* `JSyscallA.deliverFaultA`: `handle_fault` of the current thread for a fault of `UsrFaultA` (user, VM and unknown
  syscall faults), by the handler cap's scope `FaultNullCaseA` / `FaultRecvCaseA` / `FaultDonateCaseA` /
  `FaultNoDonCaseA` (a reply push to a receiver with its own SC, `JSyscallA.faultNoDonA`) /
  `FaultBlockCaseA` (no receiver: the thread blocks, `JSyscallA.faultBlockA`), or by the named `FaultDeliverA` for the
  scopes no arm covers.
* `userException_recFA`, `vmFault_recFA`, `unknownSyscall_recFA`: the three entries at `FaultRelA` (the record, with the
  reply stack free: the donating arm pushes a reply). Every delivery arm keeps the body end (`Sched.BodyEndA`), and
  the entries' `finish` receives `Sched.BodyOKA` at the body's end state unless the budget prefix answered `false`.

The unknown-syscall fault is `handle_fault` with `UnknownSyscall` through the same arms (`usrFault_unkA`), with one new
premise: `FaultOKA` of an unknown syscall is `rbo = none ∨ TRAP_SYSCALLS clear`, so the entry takes `hTrap`
([J], the faulting thread's `TRAP_SYSCALLS` flag is clear at the post-prefix state).

Named premises: [J] `hcase` (the handler cap's scope at the post-prefix state; its last disjunct is the delivery
itself, for the uncovered scopes); [J] `hTrap`; [J] `hCharge` (the budget branch, `KEntryChargeA`); `finish`.
-/
import Fl4ProofsA64.P3.Stage3KEntryBudgetSysA
import Fl4ProofsA64.P3.Stage3FaultArmA
import Fl4ProofsA64.P3.Stage3FaultNoDonArmA
import Fl4ProofsA64.P3.Stage3SendBlkArmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-! ## `handle_fault` of the current thread -/

section fault
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The environment the fault arms read (their [P] and [S] premises on the platform and the architecture). -/
structure FaultEnvA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (Z : XSetsA) : Prop where
  hA : P0.ArchTotal ar
  hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes
  h1 : fl4A64Platform.numNodes = 1
  hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄
  hmax : maxTicksToUs = core.num.U64.MAX.bv
  htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄

variable (st) in
/-- [S] The current thread's fault handler is `Null` (`JSyscallA.faultNullA`). -/
def FaultNullCaseA (s : S) (σ : State Unit) : Prop :=
  capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null ∧
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)

variable (st) in
/-- [S] The handler endpoint holds waiting receivers and no reply is pushed (`JSyscallA.faultRecvA`). -/
def FaultRecvCaseA (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (p badge : U64) (sd rv g gr : Bool) (d : U64) (q : List ObjRef),
    capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr ∧
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False) ∧
    p ∈ E ∧ σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) ∧
    ((g = false ∧ gr = false) ∨ ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      ∀ e r dd, y.tcbState ≠ .blockedOnReceive e (some r) dd)

variable (st) in
/-- [S] The handler endpoint holds a waiting receiver with a reply object and no SC; the reply is pushed
(`JSyscallA.faultDonateA`). -/
def FaultDonateCaseA (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (p badge : U64) (sd rv g gr : Bool) (d : U64) (q : List ObjRef),
    capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr ∧
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False) ∧
    p ∈ E ∧ σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) ∧ (g = true ∨ gr = true) ∧
    (∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd) ∧
    L.mem s (wa (L.curW s) 3664#u64) = 0#u64

variable (st) in
/-- [S] The handler endpoint holds a waiting receiver with a reply object and its own SC; the reply is pushed and
nothing is donated (`JSyscallA.faultNoDonA`). -/
def FaultNoDonCaseA (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (p badge : U64) (sd rv g gr : Bool) (d : U64) (q : List ObjRef),
    capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr ∧
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False) ∧
    p ∈ E ∧ σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) ∧ (g = true ∨ gr = true) ∧
    (∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)

variable (st) in
/-- [S] No receiver waits on the handler endpoint: it is idle or holds waiting senders, and the faulted thread blocks
on it (`JSyscallA.faultBlockA`). -/
def FaultBlockCaseA (E : Set U64) (s : S) (σ : State Unit) : Prop :=
  ∃ (p badge : U64) (sd rv g gr : Bool) (x : Endpoint),
    capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr ∧
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False) ∧
    p ∈ E ∧ σ.kheap (specPtr p) = some (.endpoint x) ∧ CanBlockA false x

/-- **The record after a fault delivery**: the entry record, with the reply stack free (a donated reply is pushed). -/
def FaultRelA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (s : S) (a : A) (σ : State Unit) : Prop :=
  ∃ stack' : U64 → List U64, JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ
    fl4A64Platform.numNodes nA m s a σ

/-- **The delivery goal** of the entries' `deliver`, at a state. -/
def FaultDeliverA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (fe : error.Fault) (f : Fl4SpecA64.Fault) (s : S) (a : A) (σ : State Unit) : Prop :=
  (do let t ← sched.cur_thread st s; faults.handle_fault st ar s a t fe) ⦃ r =>
    StepPostA (fun s' a' σ' => FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s' a' σ' ∧
        Sched.BodyEndA σ σ' m)
      (do let t ← Fl4Spec.NonDet.gets fun k : State Unit => k.curThread; handleFault t f) σ r ⦄

theorem faultWords_tflA {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) (s : S) (ty w0 w1 w2 : U64) :
    L.mem (faultWordsA st s t ty w0 w1 w2) (tTflA t) = L.mem s (tTflA t) :=
  (faultWords_wrG (st := st) hP ht s ty w0 w1 w2).mem_eq
    (field_aligned (K := 3456#u64) (hP t ht) (by simp) (by simp))
    (not_faultWA (hP t ht) (hP t ht) (by simp) (by simp))

set_option maxHeartbeats 2000000 in
/-- **`handle_fault` of the current thread at the syscall-entry record**, for a fault of `UsrFaultA`. -/
theorem JSyscallA.deliverFaultA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fl4SpecA64.Fault} (F : UsrFaultA st (L.curW s) fe ty w0 w1 w2 f)
    (hOk : ∀ (rbo : Option ObjRef) (x : Tcb),
      FaultOKA (L := L) (faultWordsA st s (L.curW s) ty w0 w1 w2) (L.curW s) rbo x f)
    (hcase : FaultNullCaseA st s σ ∨ FaultRecvCaseA st E s σ ∨ FaultDonateCaseA st E s σ ∨ FaultNoDonCaseA st E s σ ∨
      FaultBlockCaseA st E s σ ∨ FaultDeliverA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m fe f s a σ) :
    FaultDeliverA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m fe f s a σ := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨x, hkx, -⟩ := J.ep.tcb _ htZ
  have fin : ∀ (σ2 : State Unit) (s2 : S) (stack' : U64 → List U64),
      ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 →
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) →
      Sched.BodyEndA σ σ2 m →
      (∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m) →
      FaultDeliverA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m fe f s a σ := by
    rintro σ2 s2 stack' hm hf B ⟨Q, Rl, J2⟩
    unfold FaultDeliverA
    refine WP.spec_bind (sched.cur_thread.spec s) ?_
    intro t ht
    have ht' : t = L.curW s := ht
    subst ht'
    rw [hf, WP.spec_ok]
    refine ⟨σ2, ?_, ⟨stack', Q, Rl, Z.curOf, Z.curScOf, J2⟩, B⟩
    rw [nd_gets_bindSc]
    exact hm
  rcases hcase with ⟨hcap, hgc⟩ | ⟨p, badge, sd, rv, g, gr, d, q, hcap, hgc, hp, hk, hnp⟩ |
    ⟨p, badge, sd, rv, g, gr, d, q, hcap, hgc, hp, hk, hg, hrcv, hV⟩ |
    ⟨p, badge, sd, rv, g, gr, d, q, hcap, hgc, hp, hk, hg, hrcv⟩ |
    ⟨p, badge, sd, rv, g, gr, x', hcap, hgc, hp, hk, hc⟩ | h
  · obtain ⟨σ2, s2, hm, hf, B, J2⟩ := J.faultNullA Env.hA hPl Env.hCs Env.h1 fe f hcap hgc
    exact fin σ2 s2 stack hm hf B J2
  · obtain ⟨σ2, s2, hm, hf, W, Q, Rl, J2⟩ := J.faultRecvA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu F hOk
      hcap hgc hp hk hnp
    exact fin σ2 s2 stack hm hf (Sched.BodyEndA.ofWakeA J J2 W) ⟨Q, Rl, J2⟩
  · obtain ⟨σ2, s2, hm, hf, W, Q, Rl, r, -, J2⟩ := J.faultDonateA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu
      F hOk hcap hgc hp hk hg hrcv hV
    exact fin σ2 s2 _ hm hf (Sched.BodyEndA.ofWakeA J J2 W) ⟨Q, Rl, J2⟩
  · obtain ⟨σ2, s2, hm, hf, W, Q, Rl, J2⟩ := J.faultNoDonA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu F
      hOk hcap hgc hp hk hg hrcv
    exact fin σ2 s2 stack hm hf (Sched.BodyEndA.ofWakeA J J2 W) ⟨Q, Rl, J2⟩
  · obtain ⟨σ2, s2, hm, hf, B, J2⟩ := J.faultBlockA Env.hA hPl Env.hCs Env.h1 Env.hmb Env.hmax Env.htu F hcap hgc
      hp hk hc
    exact fin σ2 s2 stack hm hf B J2
  · exact h

end fault

/-! ## The entries -/

section entries
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {Final : S → A → State Unit → Prop}

/-- The record at a fault entry with the premises of the budget prefix (`P3/Stage3KEntryBudgetRecA`). -/
structure KEntryFaultInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (nA : U64) (m : McState) (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) :
    Prop where
  J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
    (J7A st (J7R2A st ar nA)) s a σ m
  hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b
  P : NowAgreeA ar Clock
  hClock : Clock a σ.machineState
  hnd : numDomains = 1
  C : CounterStepA σ
  /-- [P] (ruling (c)) The raw counter oracle is monotone. -/
  hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1)
  hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState
  hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄
  hmb : ∀ a', Fl4MinBudgetAgreeA ar a'

/-- **The record at a fault entry's body end**: `FaultRelA`, and `Sched.BodyOKA` unless the budget prefix answered
`false` (that branch's facts are the budget charge's, [J] `hCharge`). `σ0` is the entry state. -/
def FaultEndA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (σ0 : State Unit) (s : S) (a : A) (σ : State Unit) : Prop :=
  FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s a σ ∧
    (Sched.BodyOKA σ m ∨ fl4BudgetOk (Z := Unit) σ0 = ({(false, σ)}, False))

/-- The budget prefix at a fault entry, with the relation `FaultEndA`. -/
private theorem faultBudgetA (hPl : ArchPlat ar)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ, fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      FaultEndA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m σ r.2.1 r.2.2 τ ⦄ :=
  WP.spec_mono (I.J.budgetOkSysA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 e J1 En V CI R Act Cl suf)) fun r h => by
    obtain ⟨τ, e, Q, hs⟩ := h
    refine ⟨τ, e, ⟨stack, Q⟩, ?_⟩
    obtain ⟨b, s1, a1⟩ := r
    cases b
    · exact Or.inr e
    · exact Or.inl (hs rfl).1.bodyOKA

/-- **User exception entry at the record, with `handle_fault` wired** (module docstring). -/
theorem userException_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number code : U64) (limit : Nat)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.UserException number code)
          (.userException number.bv code.bv) s' a' τ)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.userException number.bv code.bv) σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ →
      (Sched.BodyOKA τ m ∨ fl4BudgetOk (Z := Unit) σ = ({(false, τ)}, False)) →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ r =>
      StepPostA Final (fl4BudgetFault (.userException number.bv code.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  userExceptionEntry_refinesA number code limit view (faultBudgetA hPl I hCharge)
    (fun s' a' τ eq bspec _ => by
      have JS := I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
        (fun s1 a1 σ1 e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 e J1 En V CI R Act Cl suf) eq bspec |>.1
      exact WP.spec_mono (JS.deliverFaultA hPl Env (usrFault_userA (L.curW s') number code) (fun _ _ => trivial) (hcase s' a' τ JS))
        fun _ ⟨υ, mem, h, B⟩ => ⟨υ, mem, h, Or.inl B.1⟩)
    (fun s' a' τ mem h => finish s' a' τ mem h.1 h.2)

/-- **VM fault entry at the record, with `handle_fault` wired.** -/
theorem vmFault_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (addr esr : U64) (limit : Nat)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) (fl4VmFault addr.bv esr.bv) s' a' τ)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (fl4VmFault addr.bv esr.bv) σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ →
      (Sched.BodyOKA τ m ∨ fl4BudgetOk (Z := Unit) σ = ({(false, τ)}, False)) →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vm_fault st ar s a addr esr ⦃ r =>
      StepPostA Final (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  vmFaultEntry_refinesA addr esr limit view (faultBudgetA hPl I hCharge)
    (fun s' a' τ eq bspec _ => by
      have JS := I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
        (fun s1 a1 σ1 e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 e J1 En V CI R Act Cl suf) eq bspec |>.1
      exact WP.spec_mono (JS.deliverFaultA hPl Env (usrFault_vmA (L.curW s') addr esr) (fun _ _ => trivial) (hcase s' a' τ JS))
        fun _ ⟨υ, mem, h, B⟩ => ⟨υ, mem, h, Or.inl B.1⟩)
    (fun s' a' τ mem h => finish s' a' τ mem h.1 h.2)

/-- **Unknown syscall entry at the record, with `handle_fault` wired.** `hTrap` [J]: the faulting thread's
`TRAP_SYSCALLS` flag is clear at the post-prefix state (the receiver's buffer, if any, is then irrelevant to
`FaultOKA`). -/
theorem unknownSyscall_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : U64) (limit : Nat)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hTrap : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      (L.mem s' (tTflA (L.curW s')) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.UnknownSyscall number)
          (.unknownSyscallException number.bv) s' a' τ)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ →
      (Sched.BodyOKA τ m ∨ fl4BudgetOk (Z := Unit) σ = ({(false, τ)}, False)) →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ r => r.1 = false ∧
      StepPostA Final (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish limit view) σ r.2 ⦄ :=
  unknownSyscallFault_refinesA number limit view (faultBudgetA hPl I hCharge)
    (fun s' a' τ eq bspec _ => by
      have JS := I.J.budgetOkTrueA I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
        (fun s1 a1 σ1 e J1 En V CI R Act Cl suf => hCharge s1 a1 σ1 e J1 En V CI R Act Cl suf) eq bspec |>.1
      refine WP.spec_mono (JS.deliverFaultA hPl Env (usrFault_unkA (L.curW s') number) (fun rbo x => Or.inr ?_)
        (hcase s' a' τ JS)) fun _ ⟨υ, mem, h, B⟩ => ⟨υ, mem, h, Or.inl B.1⟩
      rw [faultWords_tflA JS.sr.core.tcbs JS.sr.curT]
      exact hTrap s' a' τ JS)
    (fun s' a' τ mem h => finish s' a' τ mem h.1 h.2)

end entries

end

end Fl4ProofsA64.P3
