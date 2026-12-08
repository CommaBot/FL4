/-
P4 (DESIGN.md §9), confidentiality **C4, `RdGood` / `recDel_fin` on `DetExt`** (the unary invariants of the recursive delete, transported along `trunc`).

`recDelZ_trunc` (`ConfTruncSim`) turns an outcome of the real `rec_del` (with its preemption points) at `Z = DetExt` into an outcome of `recDelGA` at `Z = Unit` from the truncated start; `AcFinRec.recDel_fin` gives that
outcome `RdGood`. `PasRefined` is invariant under `trunc` (`pasRefined_trunc`: the policy relations read the abstract state only), so `RdGoodD` is `RdGood` of the truncation with `PasRefined` read at the `DetExt` states.
`RdGoodD` has `PasRefined` and `K` (at the truncation) of the outcome state and `RdRes`; **`Integrity` is not transported** (the relational induction of `ConfInvRecDel` uses `PasRefined`/`K`; a `trunc` transfer of the `IntegritySubjects` fields is
not needed by any consumer in this line).

Named premises: `hFn` [P] (the `DetExt` finaliser truncates to the `Unit` one `FnU`, which is `FinOk`: the `FinOk`/`FinStable` of `AcFinRec`). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTruncSim
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.AcConf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem recDelFZ_unit (Fn : FinFnA) : recDelFZ (Z := Unit) Fn = recDelFGA Fn := rfl

theorem recDelZ_unit (Fn : FinFnA) : recDelZ (Z := Unit) Fn = recDelGA Fn := by
  unfold recDelZ recDelGA
  rw [recDelFZ_unit]

/-! ### `PasRefined` is invariant under `trunc` -/

theorem vsReach_trunc_mp {σ : State DetExt} {q : ObjRef} {sh : Nat} (h : VsReach (trunc σ) q sh) : VsReach σ q sh := by
  induction h with
  | pool hi p f h1 h2 => exact .pool hi p f h1 h2
  | root pl sh r ko _ h2 h3 ih => exact .root pl sh r ko ih h2 h3
  | child q sh ko e p _ h2 h3 h4 h5 h6 ih => exact .child q sh ko e p ih h2 h3 h4 h5 h6

theorem vsReach_trunc_mpr {σ : State DetExt} {q : ObjRef} {sh : Nat} (h : VsReach σ q sh) : VsReach (trunc σ) q sh := by
  induction h with
  | pool hi p f h1 h2 => exact .pool hi p f h1 h2
  | root pl sh r ko _ h2 h3 ih => exact .root pl sh r ko ih h2 h3
  | child q sh ko e p _ h2 h3 h4 h5 h6 ih => exact .child q sh ko e p ih h2 h3 h4 h5 h6

theorem stateVrefs_trunc (σ : State DetExt) (q : ObjRef) : stateVrefs (trunc σ) q = stateVrefs σ q := by
  ext x
  constructor
  · rintro ⟨sh, ko, h1, h2, h3⟩; exact ⟨sh, ko, vsReach_trunc_mp h1, h2, h3⟩
  · rintro ⟨sh, ko, h1, h2, h3⟩; exact ⟨sh, ko, vsReach_trunc_mpr h1, h2, h3⟩

theorem stateObjsToPolicy_trunc {σ : State DetExt} {x : ObjRef} {a : Auth} {y : ObjRef} :
    StateObjsToPolicy (trunc σ) x a y ↔ StateObjsToPolicy σ x a y := by
  constructor <;> intro h <;> cases h <;> first
    | (apply StateObjsToPolicy.caps <;> assumption)
    | (apply StateObjsToPolicy.untyped <;> assumption)
    | (apply StateObjsToPolicy.threadSt <;> assumption)
    | (apply StateObjsToPolicy.bound <;> assumption)
    | (apply StateObjsToPolicy.cdt <;> assumption)
    | (apply StateObjsToPolicy.cdtDel <;> assumption)
    | (apply StateObjsToPolicy.hrefTcb <;> assumption)
    | (apply StateObjsToPolicy.hrefVcpu <;> assumption)
    | (apply StateObjsToPolicy.runTcb <;> assumption)
    | (apply StateObjsToPolicy.runVcpu <;> assumption)
    | (apply StateObjsToPolicy.scTcb <;> assumption)
    | (apply StateObjsToPolicy.tcbSc <;> assumption)
    | (apply StateObjsToPolicy.ntfnSc <;> assumption)
    | (apply StateObjsToPolicy.replyCapTcb <;> assumption)
    | (apply StateObjsToPolicy.scReply <;> assumption)
    | (apply StateObjsToPolicy.replyTcb <;> assumption)
    | (apply StateObjsToPolicy.vref; simp only [stateVrefs_trunc] at *; assumption)
    | (apply StateObjsToPolicy.scYieldFrom <;> assumption)

theorem stateAsidsToPolicy_trunc {aag : PASA L} {σ : State DetExt} {l : L} {a : Auth} {l' : L} :
    StateAsidsToPolicy aag (trunc σ) l a l' ↔ StateAsidsToPolicy aag σ l a l' := by
  constructor <;> intro h <;> cases h <;> first
    | (apply StateAsidsToPolicy.asid <;> assumption)
    | (apply StateAsidsToPolicy.pool <;> assumption)
    | (apply StateAsidsToPolicy.lookup <;> assumption)

theorem stateIrqsToPolicy_trunc {aag : PASA L} {σ : State DetExt} {l : L} {a : Auth} {l' : L} :
    StateIrqsToPolicy aag (trunc σ) l a l' ↔ StateIrqsToPolicy aag σ l a l' := by
  constructor <;> intro h <;> cases h <;> (apply StateIrqsToPolicy.controlled <;> assumption)

theorem pasRefined_trunc {aag : PASA L} {σ : State DetExt} : PasRefined aag (trunc σ) ↔ PasRefined aag σ := by
  constructor
  · intro h
    exact { wf := h.wf, irqMap := h.irqMap, domMap := h.domMap, objs := fun x a y hh => h.objs x a y (stateObjsToPolicy_trunc.2 hh),
            asids := fun l a l' hh => h.asids l a l' (stateAsidsToPolicy_trunc.2 hh),
            irqs := fun l a l' hh => h.irqs l a l' (stateIrqsToPolicy_trunc.2 hh),
            replyCapLabel := h.replyCapLabel, recvReplyLabel := h.recvReplyLabel, replyGrantLabel := h.replyGrantLabel }
  · intro h
    exact { wf := h.wf, irqMap := h.irqMap, domMap := h.domMap, objs := fun x a y hh => h.objs x a y (stateObjsToPolicy_trunc.1 hh),
            asids := fun l a l' hh => h.asids l a l' (stateAsidsToPolicy_trunc.1 hh),
            irqs := fun l a l' hh => h.irqs l a l' (stateIrqsToPolicy_trunc.1 hh),
            replyCapLabel := h.replyCapLabel, recvReplyLabel := h.recvReplyLabel, replyGrantLabel := h.replyGrantLabel }

/-! ### `RdGood` on `DetExt` -/

/-- The postcondition at a `DetExt` outcome state. -/
def FinPostD (aag : PASA L) (K : State Unit → Prop) (σ' : State DetExt) : Prop := PasRefined aag σ' ∧ K (trunc σ')

/-- The induction statement of `rec_del` at `DetExt`. -/
def RdGoodD (aag : PASA L) (K : State Unit → Prop) (c : RecDelCall) (σ : State DetExt)
    (y : Except Unit (Bool × Cap) × State DetExt) : Prop :=
  PasRefined aag σ → K (trunc σ) → RdPre aag c → FinPostD aag K y.2 ∧ RdRes aag c y.1

/-- **`recDel_fin` on `DetExt`** (preemption-free executions). -/
theorem recDel_fin_D {aag : PASA L} {K : State Unit → Prop} {FnU : FinFnA} {FnD : Cap → Bool → SMonad DetExt (Cap × Cap)}
    (hF : FinOk aag K FnU) (hS : FinStable aag K) (hFn : ∀ cap b, TS (FnD cap b) (FnU cap b)) {c : RecDelCall} {σ : State DetExt}
    {y : Except Unit (Bool × Cap) × State DetExt} (hy : y ∈ ((recDelZ FnD c).run σ).1) : RdGoodD aag K c σ y := by
  intro hp hk hpre
  have h1 := recDelZ_trunc hFn c σ y.1 y.2 hy
  rw [recDelZ_unit] at h1
  have h2 := recDel_fin hF hS (σ := trunc σ) (y := (y.1, trunc y.2)) h1 (pasRefined_trunc.2 hp) hk hpre
  exact ⟨⟨pasRefined_trunc.1 h2.1.2.1, h2.1.2.2⟩, h2.2⟩

/-- **`RdCtx.good` of `ConfInvRecDel`** (E2's `[W]` at `DetExt`, the shape `(PasRefined ∧ K) ∧ RdRes`) for the real `rec_del` at `DetExt`, from the unary invariants at `Unit`
(`FinOk`, `FinStable` for `finaliseCap`) and the truncation premise `hFn` [P] for the finaliser; the `DetExt` loop invariant is `K` of the truncation. -/
theorem rdCtx_good_of_trunc {aag : PASA L} {K : State Unit → Prop} (hF : FinOk aag K finaliseCap) (hS : FinStable aag K)
    (hFn : ∀ cap b, TS (finaliseCap cap b : SMonad DetExt (Cap × Cap)) (finaliseCap cap b : SMonad Unit (Cap × Cap)))
    (c : RecDelCall) (σ : State DetExt) (y : Except Unit (Bool × Cap) × State DetExt) (hy : y ∈ ((recDel c : PMonad DetExt (Bool × Cap)).run σ).1)
    (hp : PasRefined aag σ) (hk : K (trunc σ)) (hpre : RdPre aag c) : (PasRefined aag y.2 ∧ K (trunc y.2)) ∧ RdRes aag c y.1 :=
  recDel_fin_D hF hS hFn hy hp hk hpre

/-! ### The other `RdCtx` obligations of `ConfInvRecDel` at `DetExt`, by truncation -/

theorem capPolicyOk_trunc {aag : PASA L} {σ : State DetExt} {x : ObjRef} {c : Cap} : CapPolicyOk aag (trunc σ) x c ↔ CapPolicyOk aag σ x c := by
  constructor
  · intro h
    exact { objs := h.objs, untyped := h.untyped, reply := h.reply, replyLbl := h.replyLbl, replyGrantOk := h.replyGrantOk, asid := h.asid,
            irq := h.irq }
  · intro h
    exact { objs := h.objs, untyped := h.untyped, reply := h.reply, replyLbl := h.replyLbl, replyGrantOk := h.replyGrantOk, asid := h.asid,
            irq := h.irq }

/-- **`RdCtx.setCap`**: a cap write of the recursion keeps `PasRefined` (`setCap_step`, generic in `Z`) and `K` (`FinStable.setCap` at the truncation). -/
theorem rdCtx_setCap_of_trunc {aag : PASA L} {K : State Unit → Prop} (hS : FinStable aag K) (σ : State DetExt) (c : Cap) (slot : CslotPtr)
    (x : Unit × State DetExt) (hp : PasRefined aag σ) (hk : K (trunc σ)) (hz : ZombieOrNull c) (hc : CapPolicyOk aag σ slot.1 c)
    (hown : aag.objAbs slot.1 = aag.subject) (hx : x ∈ ((setCap c slot : SMonad DetExt Unit) σ).1) : PasRefined aag x.2 ∧ K (trunc x.2) := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨b, hb, hx'⟩ := tsl_setCap c (p, cref) σ x.1 x.2 hx
  subst hb
  exact ⟨(setCap_step hp hown hc hx).2.1, hS.setCap (trunc σ) c (p, cref) (x.1, trunc x.2) (pasRefined_trunc.2 hp) hk hz hown hx'⟩

/-- **`RdCtx.pp`**: the preemption point keeps `PasRefined` and `K` (`preemptionPoint_fin` at the truncation, `tse_preemptionPoint`). -/
theorem rdCtx_pp_of_trunc {aag : PASA L} {K : State Unit → Prop} (hS : FinStable aag K) (σ : State DetExt) (y : Except Unit Unit × State DetExt)
    (hp : PasRefined aag σ) (hk : K (trunc σ)) (hy : y ∈ ((preemptionPoint : PMonad DetExt Unit) σ).1) :
    PasRefined aag y.2 ∧ K (trunc y.2) := by
  obtain ⟨b, hb, hy'⟩ := tse_preemptionPoint σ y.1 y.2 hy
  subst hb
  have h := preemptionPoint_fin hS (pasRefined_trunc.2 hp) hk hy'
  exact ⟨pasRefined_trunc.1 h.2.1, h.2.2⟩

/-- **`RdCtx.fin`**: the finaliser keeps `PasRefined` and `K`, leaves a null cap or Zombie, and its clean-up cap names the subject's IRQs
(`FinOk` at the truncation; `hFn` [P]). -/
theorem rdCtx_fin_of_trunc {aag : PASA L} {K : State Unit → Prop} (hF : FinOk aag K finaliseCap)
    (hFn : ∀ cap b, TS (finaliseCap cap b : SMonad DetExt (Cap × Cap)) (finaliseCap cap b : SMonad Unit (Cap × Cap)))
    (cap : Cap) (σ : State DetExt) (slot : CslotPtr) (hp : PasRefined aag σ) (hk : K (trunc σ)) (hh : HolderOkA σ slot.1)
    (hc : capsOfState σ slot = some cap) (hown : aag.objAbs slot.1 = aag.subject)
    (x : (Cap × Cap) × State DetExt) (hx : x ∈ ((finaliseCap cap (decide (isFinalCap' cap σ)) : SMonad DetExt (Cap × Cap)) σ).1) :
    PasRefined aag x.2 ∧ K (trunc x.2) ∧ ZombieOrNull x.1.1 ∧ CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2 := by
  obtain ⟨b, hb, hx'⟩ := hFn cap _ σ x.1 x.2 hx
  subst hb
  have hfin : decide (isFinalCap' cap (trunc σ)) = decide (isFinalCap' cap σ) := by simp only [isFinalCap'_trunc]
  rw [← hfin] at hx'
  have h := hF cap (trunc σ) slot (pasRefined_trunc.2 hp) hk hh hc hown (x.1, trunc x.2) hx'
  exact ⟨pasRefined_trunc.1 h.2.1, h.2.2.1, h.2.2.2.1, capPolicyOk_trunc.1 h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### `CurScBound` and `GuardedPasDomain` through the loop invariant -/

/-- MCS `cur_sc_tcb_are_bound` (l4v `cur_sc_tcb_are_bound`): the current thread's scheduling context is the current scheduling context. -/
def CurScBound {Z : Type} (σ : State Z) : Prop :=
  ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x.tcbSchedContext = some σ.curSc

theorem curScBound_trunc {σ : State DetExt} : CurScBound (trunc σ) ↔ CurScBound σ := Iff.rfl

theorem guardedPasDomain_trunc {aag : PASA L} {σ : State DetExt} : GuardedPasDomain aag (trunc σ) ↔ GuardedPasDomain aag σ := Iff.rfl

/-- **The loop invariant `K` carries `CurScBound` and `GuardedPasDomain`** (`hK` [P], part of the finaliser instance's `K`): every `DetExt` outcome of `rec_del` keeps them. -/
theorem recDel_inv_D {aag : PASA L} {K : State Unit → Prop} {FnU : FinFnA} {FnD : Cap → Bool → SMonad DetExt (Cap × Cap)}
    (hK : ∀ σ, K σ → CurScBound σ ∧ GuardedPasDomain aag σ) (hF : FinOk aag K FnU) (hS : FinStable aag K)
    (hFn : ∀ cap b, TS (FnD cap b) (FnU cap b)) {c : RecDelCall} {σ : State DetExt} {y : Except Unit (Bool × Cap) × State DetExt}
    (hy : y ∈ ((recDelZ FnD c).run σ).1) (hp : PasRefined aag σ) (hk : K (trunc σ)) (hpre : RdPre aag c) :
    CurScBound y.2 ∧ GuardedPasDomain aag y.2 :=
  hK (trunc y.2) (recDel_fin_D hF hS hFn hy hp hk hpre).1.2

end

end Fl4ProofsA64.P4
