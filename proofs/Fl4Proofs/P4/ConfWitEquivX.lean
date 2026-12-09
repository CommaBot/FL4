/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0, the equivalence witnesses**: on `σX 0` / `σX 1` and `σXi 0` / `σXi 1`
(`State DetExt`), jointly `PasRefined` on both sides, `ReadsEquivX`, `AffectsEquivX` for `lo` (which the subject can affect),
`GlobalsEquivX`, `SchedEqX`, and the two states differ (the hidden thread's priority). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitWorldX
import Fl4Proofs.P4.ConfEquivRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The hidden thread's priority changes no other object. -/
theorem xwe_lookup (q q' : Priority) (extra : List (ObjRef × KernelObject)) (p : ObjRef) (h : p ≠ xwp_t2) :
    (xww_objs q ++ extra).lookup p = (xww_objs q' ++ extra).lookup p := by
  have e : (p == xwp_t2) = false := beq_eq_false_iff_ne.2 h
  simp only [xww_objs, List.cons_append, List.lookup_cons, e]

/-- Witness states that differ only at the hidden thread agree on every set of labels inside `lo`. -/
theorem xwe_states {a b : List (ObjRef × KernelObject)} (h : ∀ p, p ≠ xwp_t2 → a.lookup p = b.lookup p)
    {P : ExL → Prop} (hP : ∀ l, P l → l = ExL.lo) :
    StatesEquivForLabelsX wAagSX P (xww_state (Z := DetExt) a) (xww_state b) := by
  have ne : ∀ p, P (wAagSX.objAbs p) → p ≠ xwp_t2 := fun p hp e => by
    subst e
    have := hP _ hp
    rw [xwp_hi (p := xwp_t2) (by decide)] at this
    cases this
  exact
    { kheap := fun p hp => h p (ne p hp), machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩, cdt := fun _ _ => rfl,
      cdtList := fun _ _ => rfl, isOriginal := fun _ _ => rfl, irqStates := fun _ _ => rfl, irqNode := fun _ _ => rfl,
      x64Irq := fun _ _ => rfl, irqMasks := rfl, ioPorts := fun _ _ => rfl, readyQueues := fun _ _ => rfl,
      asids := fun _ _ _ => ⟨rfl, fun _ hp => (by cases hp)⟩, fpu := fun _ _ => rfl, releaseQueue := rfl }

/-- `lo` is affectable, so `AffectsEquivX wAagSX lo` is not vacuous. -/
theorem xwe_canAffect : wAagSX.canAffectLabel ExL.lo := ⟨ExL.lo, SubjectAffects.lrefl, SubjectReads.lrefl⟩

/-- Everything a confidentiality witness needs of a pair of states. -/
def xwe_Joint (s t : State DetExt) : Prop :=
  PasRefined wAagSX s ∧ PasRefined wAagSX t ∧ ReadsEquivX wAagSX s t ∧ AffectsEquivX wAagSX ExL.lo s t ∧
  GlobalsEquivX s t ∧ SchedEqX wAagSX s t ∧ s ≠ t

theorem xwe_joint {a b : List (ObjRef × KernelObject)} (h : ∀ p, p ≠ xwp_t2 → a.lookup p = b.lookup p)
    (ha : PasRefined wAagSX (xww_state (Z := DetExt) a)) (hb : PasRefined wAagSX (xww_state (Z := DetExt) b))
    (ne : xww_state (Z := DetExt) a ≠ xww_state b) : xwe_Joint (xww_state a) (xww_state b) := by
  have r : ReadsEquivX wAagSX (xww_state (Z := DetExt) a) (xww_state b) :=
    { states := fun d hd => xwe_states h (fun l e => by subst e; exact xwp_reads_lo hd), curThread := rfl, curDomain := rfl,
      schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl, domSched := rfl,
      curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl,
      idleSc := rfl, x64Plat := rfl, x64NumIoapics := rfl, x64IoapicNirqs := rfl }
  have i : tcbOf (xww_state (Z := DetExt) a) idleThreadPtr = tcbOf (xww_state (Z := DetExt) b) idleThreadPtr := by
    have k : (xww_state (Z := DetExt) a).kheap idleThreadPtr = (xww_state (Z := DetExt) b).kheap idleThreadPtr :=
      h _ (by decide)
    unfold tcbOf; rw [k]
  have g : GlobalsEquivX (xww_state (Z := DetExt) a) (xww_state b) := by
    refine ⟨rfl, h initGlobalPml4 (by decide), ⟨rfl, fun t t' ht ht' => ?_, ?_⟩, rfl, fun _ => rfl⟩
    · change tcbOf (xww_state (Z := DetExt) a) idleThreadPtr = some t at ht
      change tcbOf (xww_state (Z := DetExt) b) idleThreadPtr = some t' at ht'
      rw [← i, ht] at ht'; cases ht'; rfl
    · change (∃ t, tcbOf (xww_state (Z := DetExt) a) idleThreadPtr = some t) ↔
        ∃ t, tcbOf (xww_state (Z := DetExt) b) idleThreadPtr = some t
      rw [i]
  exact ⟨ha, hb, r, fun _ => xwe_states h (fun _ x => xwp_reads_lo x), g, r.sched, ne⟩

theorem xwe_witness : PolicyWfNI wAagSX ∧ wAagSX.canAffectLabel ExL.lo ∧
    xwe_Joint (σX 0) (σX 1) ∧ xwe_Joint (σXi 0) (σXi 1) := by
  have q : (0 : Priority) ≠ 1 := by decide
  refine ⟨xwp_wfNI, xwe_canAffect, ?_, ?_⟩
  · exact xwe_joint (fun p h => by simpa using xwe_lookup 0 1 [] p h) (xww_refined 0) (xww_refined 1) (xww_ne q).1
  · exact xwe_joint (xwe_lookup 0 1 xww_idleObjs) (xww_refinedI 0) (xww_refinedI 1) (xww_ne q).2

/-- In the `σXi` pair the idle thread exists, so the idle part of `GlobalsEquivX` is not vacuous. -/
theorem xwe_idle : ∃ t, tcbOf (σXi (Z := DetExt) 0) idleThreadPtr = some t := ⟨xww_idleTcb, rfl⟩

end

end Fl4Proofs.P4
