/-
P3 (AArch64, A64-P3 DelBodyA slice 1): **the body invariant across the deletion loop's own steps** (spec level):
`cap_swap_for_delete` (`capSwapForDelete_skA`), `post_cap_deletion` of an IRQ handler cap (`postCapIrq_dlA`) and the
preemption point (`ppBody_okA` / `ppBody_preA`). The zombie and emptying steps are `setCap_skA` / `emptySlot_skA`.

The preemption point moves the clock, so it is not a `DelStepA` step: `OffReadyA` survives because the head's
`rTime + consumed` stays below the new time; on `Ok` the active SC passed the sufficiency check, which gives `OffOKA`
([P] `fl4MinBudget = MIN_BUDGET`); on `Preempted` only `BodyPreA` remains.

Named premises: [P] `hag : fl4MinBudget = MIN_BUDGET`; [S] `numDomains = 1`; [P] the raw counter is the clock
(`hNow`). New module.
-/
import Fl4ProofsA64.P3.Stage3DelFinVcpuA
import Fl4ProofsA64.P3.Stage3DelBodyHookA
import Fl4ProofsA64.P3.ScTimeA
import Fl4ProofsA64.P3.ScSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The swap and post-deletion steps -/

theorem setCdt_skA (t : Cdt) : PresR DSkA (setCdt (Z := Unit) t) := by
  intro σ r hr
  unfold setCdt at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain rfl : y = (σ, σ) := hy
  obtain rfl : r = ((), _) := hr
  exact DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem setOriginal_skA (sl : CslotPtr) (v : Bool) : PresR DSkA (setOriginal (Z := Unit) sl v) := by
  unfold setOriginal
  refine PresR.bind (PresR.gets _) fun _ => PresR.modify _ fun σ => ?_
  exact DSkA.of_kheap ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem doExtendedOp_eqU (eop : DetExtMonad Unit) : PresR (@Eq (State Unit)) (doExtendedOp (Z := Unit) eop) := by
  unfold doExtendedOp
  refine PresR.bind PresR.get fun _ => PresR.bind (PresR.selectF _) fun _ => PresR.modify _ fun σ => ?_
  cases σ; rfl

theorem capSwapForDelete_skA (sl1 sl2 : CslotPtr) : PresR DSkA (capSwapForDelete (Z := Unit) sl1 sl2) := by
  unfold capSwapForDelete capSwap
  refine PresR.when (PresR.bind (PresR.ofEq' (getCap_eqPres _)) fun _ =>
    PresR.bind (PresR.ofEq' (getCap_eqPres _)) fun _ => ?_)
  refine PresR.bind (setCap_skA _ _) fun _ => PresR.bind (setCap_skA _ _) fun _ => PresR.bind (PresR.gets _) fun _ =>
    PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.pure _) fun _ =>
      PresR.bind (setCdt_skA _) fun _ => PresR.bind (PresR.ofEq' (doExtendedOp_eqU _)) fun _ =>
        PresR.bind (PresR.gets _) fun _ => PresR.bind (setOriginal_skA _ _) fun _ => setOriginal_skA _ _

theorem capInsert_skA (c : Cap) (s d : CslotPtr) : PresR DSkA (capInsert (Z := Unit) c s d) := by
  unfold capInsert setUntypedCapAsFull updateCdt
  repeat' (first
    | exact PresR.ofEq' (getCap_eqPres _)
    | exact PresR.ofEq' (doExtendedOp_eqU _)
    | exact setCap_skA _ _
    | exact setCdt_skA _
    | exact setOriginal_skA _ _
    | exact PresR.gets _
    | exact PresR.get
    | exact PresR.pure _
    | exact PresR.assert _
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.ite' ?_ ?_
    | dsimp only)

theorem postCapIrq_dlA (irq : Irq) : NdDlA (postCapDeletion (Z := Unit) (.irqHandlerCap irq)) := by
  unfold postCapDeletion deletedIrqHandler setIrqState
  exact NdDlA.bind (NdDlA.modify fun _ => dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl) fun _ =>
    NdDlA.machine (maskInterrupt_mlkA _ _)

/-! ## The preemption point -/

/-- What a clock-moving exit of the preemption point keeps, and its new time words. -/
structure PpTickA (σ σ' : State Unit) : Prop where
  kheap : σ'.kheap = σ.kheap
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  rel : σ'.releaseQueue = σ.releaseQueue
  act : σ'.schedulerAction = σ.schedulerAction
  rq : σ'.readyQueues = σ.readyQueues
  time : σ'.curTime = rawNextA σ.machineState
  cons : σ'.consumedTime = σ.consumedTime + (rawNextA σ.machineState - σ.curTime)

/-- The sufficiency check an `Ok` exit passed. -/
def PpFitA (σ : State Unit) : Prop :=
  readScActive (Z := Unit) σ.curSc σ = some true ∧
    readScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = some true

private theorem mem_liftE_bindA {α β ε : Type} {m : NonDet (State Unit) α} {f : α → NonDetE (State Unit) ε β}
    {σ : State Unit} {r : Except ε β × State Unit}
    (h : r ∈ (((NonDetE.liftE m : NonDetE (State Unit) ε α) >>= f).run σ).1) :
    ∃ x ∈ (m σ).1, r ∈ ((f x.1).run x.2).1 := by
  rw [ExceptT.run_bind] at h
  unfold NonDetE.liftE at h
  rw [ExceptT.run_lift] at h
  obtain ⟨y, hy, h⟩ := mem_bindA.1 h
  obtain ⟨x, hx, hy⟩ := mem_bindA.1 hy
  obtain rfl : y = (Except.ok x.1, x.2) := hy
  exact ⟨x, hx, h⟩

/-- **The outcomes of the spec preemption point** (module docstring). -/
theorem preemptionPoint_casesA {σ σ' : State Unit} {e : Except Unit Unit} (hnd : numDomains = 1)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (h : (e, σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1) :
    (e = .ok () ∧ σ' = σ) ∨ (PpTickA σ σ' ∧ (e = .ok () → PpFitA σ')) := by
  unfold preemptionPoint at h
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  rw [← doExtendedOp_eqU _ σ x hx] at h
  unfold orChoiceE at h
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  obtain rfl : x = (σ, σ) := hx
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  rw [show x.2 = σ from hx.2] at h
  obtain ⟨⟨rv, w⟩, s1⟩ := x
  dsimp only at h
  split at h
  swap
  · have e1 : (e, σ') = (Except.ok (), σ) := h
    exact Or.inl ⟨(Prod.mk.inj e1).1, (Prod.mk.inj e1).2⟩
  right
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  rw [← doExtendedOp_eqU _ σ x hx] at h
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, fl4UpdateTimestamp_eqA σ] at hx
  rw [show x = ((), _) from hx] at h
  dsimp only at h
  generalize eτ : fl4TimestampState (rawNextA σ.machineState)
    { σ with machineState := rawStateA σ.machineState } = τ at h
  have tick : ∀ ms : MachineState, PpTickA σ { τ with machineState := ms } := fun ms => by
    subst eτ; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x, hx, h⟩ := mem_liftE_bindA h
  have eirq : ∃ ms, x.2 = { τ with machineState := ms } := by
    unfold doMachineOp at hx
    obtain ⟨p, hp, hx⟩ := mem_bindA.1 hx
    obtain rfl : p = (τ.machineState, τ) := hp
    obtain ⟨q, hq, hx⟩ := mem_bindA.1 hx
    have e2 : q.2 = τ := hq.2
    obtain ⟨⟨y, ms⟩, s2⟩ := q
    dsimp only at e2 hx
    rw [e2] at hx
    obtain ⟨c, hc, hx⟩ := mem_bindA.1 hx
    obtain rfl : c = ((), { τ with machineState := ms }) := hc
    have e3 : x = (y, { τ with machineState := ms }) := hx
    exact ⟨ms, by rw [e3]⟩
  obtain ⟨ms, ems⟩ := eirq
  rw [ems] at h
  obtain ⟨y1, hy1, h⟩ := mem_liftE_bindA h
  rw [show y1.2 = { τ with machineState := ms } from (Set.mem_singleton_iff.1 hy1 ▸ rfl)] at h
  obtain ⟨y2, hy2, h⟩ := mem_liftE_bindA h
  obtain rfl : y2 = (({ τ with machineState := ms } : State Unit).curSc, { τ with machineState := ms }) := hy2
  obtain ⟨y3, hy3, h⟩ := mem_liftE_bindA h
  obtain rfl : y3 = (({ τ with machineState := ms } : State Unit).consumedTime, { τ with machineState := ms }) := hy3
  obtain ⟨y4, hy4, h⟩ := mem_liftE_bindA h
  dsimp only at hy4 h
  have e4 : y4.2 = { τ with machineState := ms } ∧
      readScActive (Z := Unit) τ.curSc { τ with machineState := ms } = some y4.1 := by
    unfold getScActive NonDet.getsThe at hy4
    change y4 ∈ (NonDet.assertOpt (readScActive (Z := Unit) τ.curSc { τ with machineState := ms })
      { τ with machineState := ms }).1 at hy4
    cases hr : readScActive (Z := Unit) τ.curSc { τ with machineState := ms } with
    | none => rw [hr] at hy4; exact absurd hy4 (Set.notMem_empty _)
    | some b =>
      rw [hr] at hy4
      obtain rfl : y4 = (b, _) := hy4
      exact ⟨rfl, rfl⟩
  rw [e4.1] at h
  obtain ⟨y5, hy5, h⟩ := mem_liftE_bindA h
  obtain rfl : y5 = (readScRefillSufficient (Z := Unit) τ.curSc τ.consumedTime { τ with machineState := ms },
      { τ with machineState := ms }) := hy5
  dsimp only at h
  unfold NonDetE.whenE at h
  split at h
  · have e6 : (e, σ') = (Except.error (), { τ with machineState := ms }) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e6
    exact ⟨tick ms, fun c => by cases c⟩
  · rename_i hn
    have e6 : (e, σ') = (Except.ok (), { τ with machineState := ms }) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e6
    refine ⟨tick ms, fun _ => ?_⟩
    have hg : y4.1 = true ∧ readScRefillSufficient (Z := Unit) τ.curSc τ.consumedTime
        { τ with machineState := ms } = some true := by
      by_contra c
      exact hn (Or.inr (Or.inr c))
    exact ⟨by rw [← hg.1]; exact e4.2, hg.2⟩

/-- `DelOwnA` across a clock tick. -/
theorem DelOwnA.tickA {σ σ' : State Unit} (h : DelOwnA σ) (t : PpTickA σ σ') : DelOwnA σ' := by
  refine ⟨?_, h.2.keep (ChKA.ofKheap t.cur t.csc t.kheap)⟩
  have h1 := h.1
  unfold DelOwn0A at h1 ⊢
  rw [t.kheap, t.csc, t.rel]
  exact h1

/-- The check's SC: active, with a sufficient head. -/
theorem PpFitA.sc {σ : State Unit} (h : PpFitA σ) : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k) ∧
    scActive y = true ∧ MIN_BUDGET ≤ refillCapacity σ.consumedTime (refillHd y) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : Option.bind (readSchedContext (Z := Unit) σ.curSc σ) (fun sc => some (scActive sc)) = some true := h1
  have h2' : Option.bind (Option.bind (readSchedContext (Z := Unit) σ.curSc σ) (fun sc =>
        Option.bind (Lookup.oassert (sc.scRefills ≠ []) σ) (fun _ => some (refillHd sc))))
      (fun hd => some (refillSufficient σ.consumedTime hd)) = some true := h2
  have ex : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k) := by
    have e0 : readSchedContext (Z := Unit) σ.curSc σ = Option.bind (σ.kheap σ.curSc) (fun ko => (match ko with
        | .schedContext sc _ => Lookup.oreturn sc
        | _ => Lookup.ofail) σ) := rfl
    cases hk : σ.kheap σ.curSc with
    | none => rw [e0, hk] at h1'; cases h1'
    | some ko =>
      cases ko with
      | schedContext y k => exact ⟨y, k, rfl⟩
      | _ => rw [e0, hk] at h1'; cases h1'
  obtain ⟨y, k, hk⟩ := ex
  rw [readSchedContext_eqA hk] at h1' h2'
  simp only [Option.bind_some, Option.some.injEq] at h1' h2'
  refine ⟨y, k, hk, h1', ?_⟩
  cases ha : Lookup.oassert (y.scRefills ≠ []) σ with
  | none => rw [ha] at h2'; cases h2'
  | some u =>
    rw [ha] at h2'
    simp only [Option.bind_some, Option.some.injEq] at h2'
    exact of_decide_eq_true h2'

section
variable {σ σ' : State Unit} {m : McState} {ct : ObjRef}

/-- `OffReadyA` across a tick that does not move the time back. -/
theorem PpTickA.offReady (t : PpTickA σ σ') (hmono : σ.curTime ≤ rawNextA σ.machineState)
    (R : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) →
      (refillHd y).rTime.toNat + σ.consumedTime.toNat ≤ σ.curTime.toNat)
    {y : SchedContext} {k : Nat} (hy : σ.kheap σ.curSc = some (.schedContext y k)) :
    (refillHd y).rTime.toNat + σ'.consumedTime.toNat ≤ σ'.curTime.toNat := by
  have hS := R y k hy
  rw [t.cons, t.time, BitVec.toNat_add, BitVec.toNat_sub_of_le hmono]
  have hnat := BitVec.le_def.1 hmono
  have hSize := (rawNextA σ.machineState).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The preempted exit's body facts after a tick. -/
theorem ppBody_preA (B : DelBodyInvA ct m σ) (t : PpTickA σ σ') (hmono : σ.curTime ≤ rawNextA σ.machineState)
    (V : ValidMachineTimeA σ') (own : DelOwnA σ') : DelBodyPreA ct m σ' := by
  obtain ⟨B, hct, hns, BB, PS⟩ := B
  have PS' : DelPreSchedA ct σ' := by
    refine ⟨fun d p => by rw [t.rq]; exact PS.1 d p, fun x hx => ?_, by rw [t.rel]; exact PS.2.2.1,
      fun hr x hx => PS.2.2.2 (t.act ▸ hr) x (t.kheap ▸ hx)⟩
    rw [t.kheap] at hx
    rw [t.csc]; exact PS.2.1 x hx
  refine ⟨⟨V, fun y n hk hg z j hz => ?_, fun h x hx => ?_, fun u e => ?_, fun h => ?_,
    fun y n hk ha hni _ => own.1 y n hk ha hni⟩, t.cur.trans hct, fun u e => hns u (t.act ▸ e), PS', own⟩
  · rw [t.kheap, t.csc] at hk hz
    rw [t.csc] at hg
    exact t.offReady hmono (fun w i hw => (BB y n hk hg).1 w i hw) hz
  · rw [t.act] at h
    rw [t.kheap, t.cur] at hx
    exact B.ctAct h x hx
  · rw [t.act] at e; exact absurd e (hns u)
  · rw [t.csc] at h ⊢; exact B.scNotIdle h

/-- The `Ok` exit's body invariant after a tick. -/
theorem ppBody_okA (B : DelBodyInvA ct m σ) (t : PpTickA σ σ') (hmono : σ.curTime ≤ rawNextA σ.machineState)
    (hag : fl4MinBudget = MIN_BUDGET) (F : PpFitA σ') (V : ValidMachineTimeA σ')
    (own : DelOwnA σ') : DelBodyInvA ct m σ' := by
  have P := ppBody_preA B t hmono V own
  have hns : ∀ u, σ'.schedulerAction ≠ .switchThread u := fun u e => B.2.2.1 u (t.act ▸ e)
  suffices BB' : DelBudA σ' from
    ⟨⟨⟨V, fun y n hk hg _ => BB' y n hk hg, P.1.ctAct⟩, P.1.sw, P.1.scNotIdle, P.1.owner⟩, P.2.1, hns, BB', P.2.2.2.1⟩
  refine fun y n hk hg => ⟨P.1.ready y n hk hg, fun _ z j hz _ => ?_⟩
  obtain ⟨w, i, hw, ha, hsuf⟩ := F.sc
  rw [hw] at hz
  obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
  have hr := P.1.ready w i hw (Or.inr ha) w i hw
  have hlt := σ'.curTime.isLt
  have e : ((refillHd w).rTime + σ'.consumedTime).toNat = (refillHd w).rTime.toNat + σ'.consumedTime.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [hag]; exact hsuf, ?_, ?_⟩
  · unfold refillReady'
    rw [decide_eq_true_eq, BitVec.le_def, e]; exact hr
  · unfold refillReady refillReady'
    have e0 : ((refillHd w).rTime + 0).toNat = (refillHd w).rTime.toNat := by simp
    rw [decide_eq_true_eq, BitVec.le_def, e0]; omega

end

end

end Fl4ProofsA64.P3
