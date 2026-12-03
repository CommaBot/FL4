import Fl4Proofs.P3.VmEntryS3TopR
import Fl4Proofs.P3.SInvXV
import Fl4Proofs.P3.VmEntryS3Budget
import Fl4Proofs.P3.VmEntryS3Untyped
import Fl4Proofs.P3.VmEntryS3Oracle
import Fl4Proofs.P3.VmRecvFin
import Fl4Proofs.P3.VmFinFrontS3
import Fl4Proofs.P3.P3JCapDom
import Fl4Proofs.P3.XTopJointKEntry27b
import Fl4Proofs.P3.XTopJointKEntry36E
import Fl4Proofs.P3.P3JThSsp
import Fl4Proofs.P3.JBootQ1Disp
import Fl4Proofs.P3.XTopJointKEntryU14

/-!
P3 (line mmuAD, Stage 3, 3.4): **the start record of the syscall entry** and its spec-only transport across the
`FaultIP` write and the passing budget step (`BudgetAt σ σb true`) to `DispFactsS3` at the dispatch pair.

* `StartS3`: the entry-state facts. `X` is the carried bundle without the native scope, `SInvXV` (it supplies `SpecGlob`,
  `valid_irq_handlers`, the masks, `EpQAll`, `OffReady`, `FaultIP` TCB shape); the rest are the entry facts the
  existing transports (`BudgetAt.gpmOutAndUtInv/utZeroSpec/devRange`) ask for. `air` and `core` are asked at the
  dispatch pair; `core` only at the executing core, the current thread and the invoked capability pointer.
* `StartS3.idleVt`: [J] the idle vtable fact (`IdleVtS`, the native carried spec fact of the finish).
* `StartS3.dispFacts`: `DispFactsS3` at the dispatch pair.
* `StartS3.finFacts`: the finish facts at every finish state the entry reaches (`PostPrefixFinJ`), from the start
  record and the entry state (P3/VmFinFrontS3).

No named premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

section Spec
open Fl4Spec

theorem getCap_pair_iff (σ : State Unit) (o : ObjRef) (c : CnodeIndex) (a : Cap) :
    getCap (Z := Unit) (o, c) σ = ({(a, σ)}, False) ↔ capOpt (σ.kheap o) c = some a := by
  unfold getCap getObject
  cases h : σ.kheap o with
  | none =>
    simp [nd_bind_apply, NonDet.getsThe, readObject, h, NonDet.assertOpt, NonDet.fail, capOpt]
  | some obj =>
    cases obj <;> simp [nd_bind_apply, NonDet.getsThe, readObject, h, NonDet.assertOpt, NonDet.fail, capOpt,
      NonDet.pure, NonDet.assert]
    case cnode sz cs =>
      by_cases hw : wellFormedCnodeN sz cs
      · cases hc : cs c <;> simp [hw, hc, NonDet.pure, NonDet.fail]
      · simp [hw]
    case tcb t =>
      cases hc : tcbCnodeMap t c <;> simp [NonDet.pure, NonDet.fail]

/-- The IO port invariant at a dispatch state (the `FaultIP` write keeps every cap, the budget step the allocated
ports). -/
theorem BudgetAt.ioPorts (hnd : Fl4Spec.numDomains = 1) {σ σb : State Unit} {x : Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb x)) (h : BudgetAt σ σb true) (hP : SpecIoPorts σ) : SpecIoPorts σb := by
  obtain ⟨⟨σu, hu, ebu⟩, ek, -⟩ := BudgetAt.shape27 hnd hk h
  have hE := Sched.updateTimeStamp_eq' hnd
    (doMachineOp_single (getCurrentTime_eq (faultIPSt σ σ.curThread x).machineState))
  rw [hE] at hu
  have e : σu = _ := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
  have ha : σb.archState = σ.archState := by rw [ebu, e]; rfl
  intro sl f l o hg
  obtain ⟨o', i⟩ := sl
  have hc := (getCap_pair_iff σb o' i _).1 hg
  rw [budgetAt_capOpt hnd h] at hc
  obtain ⟨h1, h2⟩ := hP (o', i) f l o ((getCap_pair_iff σ o' i _).2 hc)
  exact ⟨h1, fun p hp1 hp2 => by rw [ha]; exact h2 p hp1 hp2⟩

end Spec

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop)

/-- **The finish facts at every finish state the entry reaches**: `FinishFactsS3` (`VmOrc`, `DomListOK`,
`FpuOwnOK`, `IdleVt`) after the budget stop, after `fl4HandleSyscallVF` (every outcome of the invocation arms and the
receive / yield arms) and after `preemptionPathVF`, pinned by `KFrontF` as the native `KFinEv8`. Proved by
`StartS3.finFacts`. -/
def PostPrefixFinJ (on rc : Fl4Spec.ObjRef → Bool) (n : I64) (c : Fl4Spec.Syscall) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) : Prop :=
  ∀ x ∈ (specFrontVF on rc c σ).1, ∀ (s' : S) (a' : A), KFrontF (L := L) arI n s a s' a' →
    VEAnyS (L := L) arI AR s' a' x.2 → FinishFactsS3 (st := st) on rc s' x.2

variable {arI AR MR}

/-- **The start record of the syscall entry** (module docstring). -/
structure StartS3 (n : I64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop where
  /-- [J] the carried spec bundle at the entry, without the native scope (`SInvXV`). -/
  X : SInvXV σ
  /-- the current thread is not the idle thread. -/
  ct : σ.curThread ≠ σ.idleThread
  /-- [J] `valid_ioports`. -/
  ports : SpecIoPorts σ
  /-- [J] RAM Untyped zeroing. -/
  uz : SInvR.G5.SpecUtZ σ
  /-- [J] the device range. -/
  df : SInvDV.DevRangeS σ
  /-- [J] the global-PML4 exclusion. -/
  dp : SInvGp.GpmOutV σ
  /-- [J] the Untyped view's well-formedness. -/
  ut : SInvU.UtInv'' σ
  /-- [J] the refill-sum bound (the fast path). -/
  rv : SInvR.RV σ
  /-- [P] `ArchIrqRel` at every dispatch pair of the entry. -/
  air : ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit), KFrontB (L := L) arI s a s2 a2 → BudgetAt σ σb true →
    ArchIrqRel arI a2 σb
  /-- [S] the inherited core restrictions at every dispatch pair of the entry, on the executing core, for the current
  thread and the capability pointer system call `n` invokes. -/
  core : ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit), KFrontB (L := L) arI s a s2 a2 →
    BudgetAt σ σb true → InvokesCap n → ∀ ct, sched.cur_thread st s2 = ok ct →
      SelectedCoreScope (L.cpu s2) (L.mem s2) σb ct (invokedCptr st s2 ct n)
  /-- [J] the idle thread's vtable slot holds the null cap. -/
  idleVt : SInvIV.IdleVtS σ

variable (arI AR MR)

/-- **The dispatch-state facts at the dispatch pair from the start record** (spec-only transport across the
`FaultIP` write and the passing budget step; `MR` at the pair is `budget_ok_mr`'s). -/
theorem StartS3.dispFacts [P1.PlainStore st] (hnd : Fl4Spec.numDomains = 1)
    {n : I64}
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s s2 : S} {a a2 : A} {σ σb : Fl4Spec.State Unit}
    {Zb : XSets} {Hb : P1.Heap} {Csb Acb : Set U64} {Lstb : U64 → List U64} {Db : Set U64}
    (St : StartS3 (L := L) (st := st) (arI := arI) n s a σ)
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (Jb : JAtZB (L := L) arI AR Zb Hb Csb Acb Lstb Db s2 a2 σb)
    (hKF : KFrontB (L := L) arI s a s2 a2) (hBA : BudgetAt σ σb true)
    (hMR : MR a2 σb.machineState) :
    DispFactsS3 (st := st) arI MR (v3OnCore st s) (v3RemCur st s) n s2 a2 σb := by
  obtain ⟨x0, hk0, -⟩ := St.X.sb.1.2
  have hni : Entered σ := St.X.entered St.ct
  obtain ⟨-, ek, ect, -, -, eq⟩ := BudgetAt.shape27 hnd hk0 hBA
  obtain ⟨hnib, hsg⟩ := dispEnteredSgXV hnd St.X St.ct hBA
  obtain ⟨-, hnfb⟩ := SInvAll.sinvB_dispXV (x' := Notif.setReg x0 .faultIP (x0.tcbArch.tcbContext.userRegs .nextIP - 2))
    St.X.sb St.ct hk0 rfl rfl ek ect
  have hD := hBA.dispatchReadiness hnd hk0 hni St.X.sb.1.1.vmt St.X.offReady St.X.ctQ
  obtain ⟨-, -, hOb, -⟩ := hD
  have ek' : σb.kheap = Function.update σ.kheap σ.curThread
      (some (.tcb (Notif.setReg x0 .faultIP (x0.tcbArch.tcbContext.userRegs .nextIP - 2)))) := ek
  refine ⟨hsg, BudgetAt.ioPorts hnd hk0 hBA St.ports, vih_disp hnd hk0 hBA St.X.sb.1.1.vih,
    St.air s2 a2 σb hKF hBA, ⟨hMR, hBA.vmt hnd, BudgetAt.vimD hnd St.X.sb.1.1.vim hk0 hBA⟩,
    epQPre_of_sinvXV hnd St.X.sb hni St.X.epQAll hBA, hOb.rd0, hnfb,
    BudgetAt.utZeroSpec hBA hnd hk0 St.uz, SInvR.G5.BudgetAt.devRange St.df hBA,
    (BudgetAt.gpmOutAndUtInv hBA St.dp St.ut).1, (BudgetAt.gpmOutAndUtInv hBA St.dp St.ut).2, ?_,
    St.core s2 a2 σb hKF hBA⟩
  refine J.vmOrcOfEntry Jb ?_
  intro t xt hk _
  by_cases e : t = σ.curThread
  · subst e; exact ⟨x0, hk0⟩
  · rw [ek', Function.update_of_ne e] at hk
    exact ⟨xt, hk⟩

/-- **The finish facts at every finish state the entry reaches**, from the start record and the entry state
(the spec facts: P3/VmFinFrontS3; the oracle pair is the entry's). -/
theorem StartS3.finFacts (hnd : Fl4Spec.numDomains = 1) {on rc : Fl4Spec.ObjRef → Bool} {n : I64}
    {c : Fl4Spec.Syscall} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (St : StartS3 (L := L) (st := st) (arI := arI) n s a σ)
    (hon : on = v3OnCore st s) (hrc : rc = v3RemCur st s)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    PostPrefixFinJ (L := L) (st := st) arI AR on rc n c s a σ := by
  intro x hx s' a' _ hV
  have A := St.X.sb.1.1
  obtain ⟨hD, hFo, hVt⟩ := FinFront.specFrontVF_f3 hnd on rc c (St.X.sb.entryJ St.ct).ctAct ⟨A.nq, A.epq⟩ A.ut A.live
    A.ft A.sg A.idleOut St.idleVt A.dom x hx
  have hR := FinFront.specFrontVF_rvm on rc c σ x hx
  have hO : VmOrc st on rc s σ := by
    subst hon hrc
    exact J.1.1.vmOrcOfEntry J.1.1 (fun t xt hk _ => ⟨xt, hk⟩)
  rcases hV with ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩ | ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', _, J'⟩
  · exact ⟨J.1.1.vmOrcAcross J'.1.1 hO hR, hD, hFo, SInvR.G5.idleVt_of J'.1.1.idleTcb hVt⟩
  · exact ⟨J.1.1.vmOrcAcrossR J'.1.1 hO hR, hD, hFo, SInvR.G5.idleVt_of J'.1.1.idleTcb hVt⟩

end

end

end Fl4Proofs.P3
