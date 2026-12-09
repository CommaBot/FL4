/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2g: the domain-switch witness, part 1 (the worlds)**. Two worlds `xsd_st false` / `xsd_st true`:
`xwp_t1` (low) is current, its domain time is `0`, the domain schedule is `lo → hi`, and the high domain's ready queue holds the one
hidden thread `xwp_t2`. The worlds differ only at `xwp_t2` (its FPU-disabled flag). Here: `PasRefined`, `ReadsEquivX`, `AffectsEquivX`,
`AwRelX` (the entry of `schedule`), the queue facts `QDom`, and the one concrete schedule data the later steps use.
-/
import Fl4Proofs.P4.ConfWitArchSwX
import Fl4Proofs.P4.ConfWitSchedX
import Fl4Proofs.P4.ConfSchedMainX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The domain schedule: `lo`, `hi`, end marker. -/
def xsd_dl : List (Domain × DomainDuration) := [(xwp_loD, 5), (xwp_hiD, 5), (0, 0)]

/-- The only non-empty ready queue: the hidden thread, in the high domain at priority `0`. -/
def xsd_rq : Domain → Priority → ReadyQueue := fun d p => if d = xwp_hiD ∧ p = 0 then [xwp_t2] else []

/-- The world: `xwp_t1` current in `lo`, no FPU owner, the domain time up; `b` is the hidden thread's FPU-disabled flag. -/
def xsd_st (b : Bool) : State DetExt :=
  { xaw_st 0 b xwp_loD none with domainTime := 0, domainList := xsd_dl, readyQueues := xsd_rq }

theorem xsd_refined (b : Bool) : PasRefined wAagSX (xsd_st b) :=
  PasRefined.of_same (xaw_refined 0 b xwp_loD none) rfl rfl rfl rfl

theorem xsd_ne : xsd_st false ≠ xsd_st true := fun h => by
  have := congrArg (fun s => s.kheap xwp_t2) h
  simp [xsd_st, xaw_st, xww_state, xaw_objs, xaw_t2, xww_tcb, List.lookup_cons,
    show (xwp_t2 == xwp_t1) = false ∧ (xwp_t2 == xwp_s1) = false ∧ (xwp_t2 == xwp_n1) = false ∧ (xwp_t2 == xwp_v1) = false by decide] at this

theorem xsd_none : ∀ z, (none : Option ObjRef) = some z → z = xwp_t2 := fun _ h => by cases h

/-- Lifting a pair of `xaw_st` worlds to the `xsd_st` worlds changes only fields the two share. -/
theorem xsd_joint : ReadsEquivX wAagSX (xsd_st false) (xsd_st true) ∧ AffectsEquivX wAagSX ExL.lo (xsd_st false) (xsd_st true) := by
  obtain ⟨_, _, r, af, _⟩ := xaw_joint (q := 0) (q' := 0) (b := false) (b' := true) (cd := xwp_loD) xsd_none xsd_none
    (fun h => by
      have := congrArg (fun s => s.kheap xwp_t2) h
      simp [xaw_st, xww_state, xaw_objs, xaw_t2, xww_tcb, List.lookup_cons,
        show (xwp_t2 == xwp_t1) = false ∧ (xwp_t2 == xwp_s1) = false ∧ (xwp_t2 == xwp_n1) = false ∧ (xwp_t2 == xwp_v1) = false by decide] at this)
  exact ⟨{ r with states := fun d hd => { (r.states d hd) with readyQueues := fun _ _ => rfl }, domainTime := rfl, domSched := rfl },
    fun hc => { (af hc) with readyQueues := fun _ _ => rfl }⟩

theorem xsd_inv (b : Bool) : AwInvX wAagSX ExL.lo (xsd_st b) := by
  have h : ∀ x ∈ xaw_objs 0 b, xww_ObjL wAagSX x.1 x.2 := fun x hx => (xaw_ok 0 b x hx).1
  have rq : (xsd_st b).releaseQueue = [] := rfl
  have sa : (xsd_st b).schedulerAction = .resumeCurThread := rfl
  refine ⟨?_, ?_, fun p x hk => ?_, ?_, ?_, fun t x sc hk hsc hr => ?_⟩
  · intro t ht; rw [rq] at ht; cases ht
  · rw [rq]; exact List.Pairwise.nil
  · exact (h _ (xww_mem hk)).1
  · intro p hp; rw [sa] at hp; cases hp
  · intro t ht; rw [rq] at ht; cases ht
  · have := (h _ (xww_mem hk))
    simp only [xww_ObjL] at this
    have e := this.2.2.2.1 sc hsc
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs t) at hr
    change SubjectReads wAagSX.policy wAagSX.subject (wAagSX.objAbs sc)
    rw [e]; exact hr

theorem xsd_awRel : AwRelX wAagSX ExL.lo (xsd_st false) (xsd_st true) :=
  ⟨xsd_joint.1.sched, xsd_joint.2, rfl, Or.inl rfl, xsd_inv false, xsd_inv true⟩

theorem xsd_k1 (b : Bool) : (xsd_st b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := xaw_k1 0 b xwp_loD none
theorem xsd_k2 (b : Bool) : (xsd_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := xaw_k2 0 b xwp_loD none

theorem xsd_qdom (b : Bool) : QDom (xsd_st b) := fun d p t ht => by
  change t ∈ xsd_rq d p at ht
  unfold xsd_rq at ht
  split_ifs at ht with hc
  · have e : t = xwp_t2 := by simpa using ht
    subst e
    exact ⟨xaw_t2 0 b, xsd_k2 b, by rw [hc.1]; rfl⟩
  · cases ht

theorem xsd_dom (b : Bool) : ∀ p x, (xsd_st b).kheap p = some (.tcb x) → wAagSX.objAbs p ∈ wAagSX.domainAbs x.tcbDomain :=
  (xsd_refined b).domMap

theorem xsd_fpu (b : Bool) : XasFpuDom (xsd_st b) := fun _ h => by cases h

end

end Fl4Proofs.P4
