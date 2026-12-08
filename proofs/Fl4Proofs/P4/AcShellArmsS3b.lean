/-
P4 (DESIGN.md §9), X2 W4, x86: **`DecPost` per capability kind** for the invocation shell (`AcShellS3b`): the decoder's
inversion joined to the performed arm. Covered here: endpoint, Reply, SchedControl, Domain, IRQHandler (IRQControl: next). S2f's:
CNode, Untyped, arch. Premises: the policy flags, [P] constants.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcFinKppCarry
import Fl4Proofs.P4.AcShellS3b
import Fl4Proofs.P4.AcPerformArmsS3b
-- (dropped: AcCancelBadgedS3b)
-- (dropped: AcIrqFl4S3b)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

theorem BufFactsA.carry {t : ObjRef} (h : BufFactsA σ t) (C : Carry t0 σ σp) : BufFactsA σp t := by
  obtain ⟨x, hx, al, nw⟩ := h
  obtain ⟨st, hx', -⟩ := C.tcbF t x hx
  exact ⟨_, hx', al, nw⟩

theorem VfhSpecA.carry (h : VfhSpecA σ) (C : Carry t0 σ σp) : VfhSpecA σp := by
  intro t x' hk
  obtain ⟨x, h0, st, rfl, -⟩ := C.tcbB t x' hk
  exact h t x h0

/-- The facts at the invocation's start that every arm shares. -/
structure ArmFacts (aag : PASX L) (σ : State Unit) : Prop where
  pas : PasRefined aag σ
  ipc : IpcInvA σ
  vfh : VfhSpecA σ
  own : aag.objAbs σ.curThread = aag.subject
  tcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState
  buf : BufFactsA σ σ.curThread
  kk : FinK'' σ

section
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}

/-- [W→S2f/L3-len] Every performed invocation's normal reply has at most four words (A64 `fl4PerformInvocation_short`
without the SMC call; the arch part is S2f's). -/
def PerfShort : Prop := ∀ (block call donate : Bool) (oper : Fl4Invocation) (σp : State Unit),
  ∀ y ∈ ((fl4PerformInvocation block call donate oper : PMonad Unit (List Data)) σp).1,
    ∀ rep, y.1 = .ok rep → rep.length ≤ 4

/-- **`DecPost` for a read-only decoder run**: only `Integrity ∧ PasRefined` of the performed arm is left. -/
theorem decPost_ro (hS : PerfShort) (F : ArmFacts aag σ)     (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (perf : ∀ oper, (Except.ok oper, σ) ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1 → ∀ σp : State Unit, Carry σ.curThread σ σp →
        σp.curDomain = σ.curDomain → PasRefined aag σp →
      ∀ y ∈ ((fl4PerformInvocation blocking calling donate oper : PMonad Unit (List Data)) σp).1,
        Integrity aag σp y.2 ∧ PasRefined aag y.2) :
    DecPost aag σ blocking calling donate r s' := by
  have es : s' = σ :=
    (roe_fl4DecodeInvocation first label args capIndex slot cap ex buffer).ro σ _ h
  subst es
  refine ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, fun oper er σp C hcd hpp y hy => ?_⟩
  subst er
  have R := perf oper h σp C hcd hpp y hy
  refine ⟨R.1, R.2, fun rep hr => ?_⟩
  exact Or.inl (hS _ _ _ _ _ y hy rep hr)

/-- A decoder that only fails. -/
theorem decPost_fail (hS : PerfShort) (F : ArmFacts aag σ)     (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1)
    (no : ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) : DecPost aag σ blocking calling donate r s' :=
  decPost_ro hS F h fun oper ho => absurd ho (no oper σ)

theorem throw_no {α : Type} {e : SyscallError} {a : α} {s : State Unit} :
    (Except.ok a, s) ∉ ((NonDetE.throwError e : SEMonad Unit α) σ).1 := fun h => by
  have : (Except.ok a, s) = ((Except.error e : Except SyscallError α), σ) := h
  cases (Prod.mk.inj this).1

/-- The normal results of `m` satisfy `P`. -/
def OkP {α : Type} (P : α → Prop) (m : SEMonad Unit α) : Prop :=
  ∀ σ : State Unit, ∀ x ∈ (m σ).1, ∀ a, x.1 = Except.ok a → P a

theorem OkP.bind {α β : Type} {P : β → Prop} {m : SEMonad Unit α} {f : α → SEMonad Unit β}
    (h : ∀ a, OkP P (f a)) : OkP P (m >>= f) := fun σ x hx b hb => by
  rcases bindE_mem hx with ⟨a, s1, -, g⟩ | ⟨e, s1, -, g⟩
  · exact h a s1 x g b hb
  · rw [g] at hb; cases hb

theorem OkP.returnOk {α : Type} {P : α → Prop} (a : α) (h : P a) : OkP P (NonDetE.returnOk a : SEMonad Unit α) :=
  fun σ x hx b hb => by
    have : x = (Except.ok a, σ) := hx
    rw [this] at hb
    cases hb; exact h

theorem domainConfigure_notSet (args : List Data) :
    OkP (fun i => ∀ p d, i ≠ DomainInvocation.invokeDomainSet p d)
      (decodeDomainScheduleConfigure args : SEMonad Unit DomainInvocation) := by
  unfold decodeDomainScheduleConfigure
  repeat' (first
    | exact OkP.returnOk _ (fun _ _ e => by cases e)
    | refine OkP.bind (fun _ => ?_))

theorem domainStart_notSet (args : List Data) :
    OkP (fun i => ∀ p d, i ≠ DomainInvocation.invokeDomainSet p d)
      (decodeDomainScheduleSetStart args : SEMonad Unit DomainInvocation) := by
  unfold decodeDomainScheduleSetStart
  repeat' (first
    | exact OkP.returnOk _ (fun _ _ e => by cases e)
    | refine OkP.bind (fun _ => ?_))

variable (hS : PerfShort) (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
    (h : (r, s') ∈ ((fl4DecodeInvocation first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include hS F LU h

theorem decPost_endpoint (hm : aag.mayEditReadyQueues) {p : ObjRef} {b : Badge} {R : CapRights}
    (hc : cap = .endpointCap p b R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · rename_i hs
    have e := returnOkE_mem ho
    have eo := Except.ok.inj (Prod.mk.inj e).1
    subst eo
    exact perform_endpoint hm hpp F.ipc C F.own LU.cap hs hy
  · exact absurd ho throw_no

theorem decPost_reply (hm : aag.mayEditReadyQueues) {p : ObjRef} {R : CapRights}
    (hc : cap = .replyCap p R) : DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  have e := returnOkE_mem ho
  have eo := Except.ok.inj (Prod.mk.inj e).1
  subst eo
  exact perform_reply_t hm hpp F.ipc C F.own (F.vfh.carry C) LU.cap hy


theorem decPost_schedControl (hmq : aag.mayEditReadyQueues) (hc : cap = .schedControlCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  refine perform_schedControl hmq F.pas hpp (fun c hcm => ?_) hi hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
  exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap

theorem decPost_domain [X86HwP] (hmq : aag.mayEditReadyQueues) (hmd : aag.mayChangeDomains) (hc : cap = .domainCap) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have set : ∀ ptr d, inv = .invokeDomainSet ptr d → aag.objAbs ptr = aag.subject := fun ptr d ei => by
    unfold decodeDomainInvocation at hi
    generalize genInvocationType label = g at hi
    cases g with
    | domainSetSet =>
      obtain ⟨-, p', d', ei', own⟩ := decodeDomainSet_owned F.pas
        (fun c hcm => HeldOwned.of_slot (LU.extra c hcm).own (LU.extra c hcm).cap) hi
      rw [ei] at ei'
      simp only [DomainInvocation.invokeDomainSet.injEq] at ei'
      rw [ei'.1]; exact own
    | domainScheduleConfigure => exact absurd ei (domainConfigure_notSet args σ _ hi inv rfl ptr d)
    | domainScheduleSetStart => exact absurd ei (domainStart_notSet args σ _ hi inv rfl ptr d)
    | _ => exact absurd hi throw_no
  unfold fl4PerformInvocation at hy
  obtain ⟨a, s1, ha, e⟩ := liftE_mem hy
  have ey : y.2 = s1 := (Prod.mk.inj e).2
  obtain ⟨⟨u, s2⟩, h1, h2⟩ := bind_mem ha
  have e2 : s1 = s2 := (Prod.mk.inj (pure_mem h2)).2
  rw [ey, e2]
  exact invokeDomain_of_mayChange hmq hpp.wf hmd _ (fun t d' ei => set t d' ei)
    σp hpp _ h1


theorem decPost_irqHandler [X86HwP] {irq : Irq} (hc : cap = .irqHandlerCap irq)
    (hm : aag.mayEditReadyQueues) :
    DecPost aag σ blocking calling donate r s' := by
  refine decPost_ro hS F h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  exact perform_irqHandler F.pas hpp C (HeldOwned.of_slot LU.cap.own LU.cap.cap)
    (fun c hcm => ⟨(LU.extra c hcm).own, (LU.extra c hcm).cap⟩) hm (F.kk.carry C) hi hy


end

end

end Fl4Proofs.P4
