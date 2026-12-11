/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0, the two-domain witness policy** `wAagSX`: labels `ExL.lo` (the subject) and `ExL.hi`,
the diagonal authority graph (no edge between labels), domain `xwp_hiD` owned by `hi` and every other by `lo`; `hi` owns the objects of
`xwp_hiObjs` (its thread, context, notification, VCPU and the idle thread and context addresses). `PolicyWfNI`, the label facts later
witnesses use, and negative examples. No [J]/[P]/[W].
-/
import Fl4AcBase.ConfPolicy
import Fl4Proofs.P4.AcDefs

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- The subject's thread, context, notification and VCPU. -/
def xwp_t1 : ObjRef := 0xA00000#64
def xwp_s1 : ObjRef := 0xA01000#64
def xwp_n1 : ObjRef := 0xA02000#64
def xwp_v1 : ObjRef := 0xA03000#64
/-- The hidden thread, context, notification and VCPU. -/
def xwp_t2 : ObjRef := 0xB00000#64
def xwp_s2 : ObjRef := 0xB01000#64
def xwp_n2 : ObjRef := 0xB02000#64
def xwp_v2 : ObjRef := 0xB03000#64

def xwp_hiObjs : List ObjRef := [xwp_t2, xwp_s2, xwp_n2, xwp_v2, idleThreadPtr, idleScPtr]

def xwp_loD : Domain := 0
def xwp_hiD : Domain := 1

/-- Every authority stays within its label. -/
def xwp_gD : AuthGraph ExL := {x | x.1 = x.2.2}

/-- The x86 I/O port labels: every port is the subject's. -/
instance xwp_ioAbs : HasIoAbs ExL := ⟨fun _ => ExL.lo⟩

/-- The witness policy (module docstring). -/
def wAagSX : PASX ExL where
  objAbs := fun p => if p ∈ xwp_hiObjs then ExL.hi else ExL.lo
  asidAbs := fun _ => ExL.lo
  irqAbs := fun _ => ExL.lo
  policy := xwp_gD
  subject := ExL.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun d => if d = xwp_hiD then {ExL.hi} else {ExL.lo}
  replyGrantLabels := ∅

theorem xwp_distinct : wAagSX.DomainsDistinct := fun d => by
  by_cases h : d = xwp_hiD
  · exact ⟨ExL.hi, by simp [wAagSX, h]⟩
  · exact ⟨ExL.lo, by simp [wAagSX, h]⟩

theorem xwp_ne : xwp_loD ≠ xwp_hiD := fun h => by
  have := congrArg BitVec.toNat h
  simp [xwp_loD, xwp_hiD, domainLen, domainBits] at this
theorem xwp_domLo : wAagSX.domainAbs xwp_loD = {ExL.lo} := by simp [wAagSX, xwp_ne]
theorem xwp_domHi : wAagSX.domainAbs xwp_hiD = {ExL.hi} := by simp [wAagSX]

theorem xwp_wfNI : PolicyWfNI wAagSX := by
  refine ⟨fun l _ => ?_, xwp_distinct, fun a b hab hne => absurd (show a = b from hab) hne⟩
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals intros
  all_goals simp_all [wAagSX, xwp_gD]

/-- `PasRefined`'s `wf` field: the access-control policy is well formed for the subject. -/
theorem xwp_wf : wAagSX.PolicyWf :=
  xwp_wfNI.wfAll ExL.lo (Or.inr ⟨xwp_loD, by rw [xwp_domLo]; rfl⟩)

/-- `lo` reads only `lo` on the diagonal graph. -/
theorem xwp_reads_lo {d : ExL} (h : SubjectReads xwp_gD ExL.lo d) : d = ExL.lo := by
  induction h <;> simp_all [xwp_gD]

theorem xwp_hi {p : ObjRef} (h : p ∈ xwp_hiObjs) : wAagSX.objAbs p = ExL.hi := if_pos h
theorem xwp_lo {p : ObjRef} (h : p ∉ xwp_hiObjs) : wAagSX.objAbs p = ExL.lo := if_neg h

theorem xwp_read {p : ObjRef} (h : p ∉ xwp_hiObjs) : wAagSX.canRead p := by
  show SubjectReads xwp_gD ExL.lo (wAagSX.objAbs p)
  rw [xwp_lo h]; exact SubjectReads.lrefl

/-- A hidden object is neither readable nor affectable for `lo`. -/
theorem xwp_silent {p : ObjRef} (h : p ∈ xwp_hiObjs) : ¬ wAagSX.canRead p ∧ ¬ wAagSX.canAffect ExL.lo p := by
  have n : ¬ SubjectReads xwp_gD ExL.lo (wAagSX.objAbs p) := fun r => by
    have e := xwp_reads_lo r
    rw [xwp_hi h] at e; cases e
  exact ⟨n, fun a => n a.2⟩

theorem xwp_loRead : wAagSX.canReadDomain xwp_loD :=
  ⟨ExL.lo, by rw [xwp_domLo]; rfl, SubjectReads.lrefl⟩

theorem xwp_hiSilent : ¬ wAagSX.canReadDomain xwp_hiD ∧ ¬ wAagSX.canAffectDomain ExL.lo xwp_hiD := by
  have n : ∀ l ∈ wAagSX.domainAbs xwp_hiD, ¬ SubjectReads xwp_gD ExL.lo l := fun l hl r => by
    rw [xwp_domHi] at hl
    rw [show l = ExL.hi from hl] at r
    cases xwp_reads_lo r
  exact ⟨fun ⟨l, hl, r⟩ => n l hl r, fun ⟨_, l, hl, r⟩ => n l hl r⟩

/-- Every domain is readable or silent. -/
theorem xwp_cls (d : Domain) : wAagSX.canReadDomain d ∨ (¬ wAagSX.canReadDomain d ∧ ¬ wAagSX.canAffectDomain ExL.lo d) := by
  by_cases h : d = xwp_hiD
  · subst h; exact Or.inr xwp_hiSilent
  · have e : wAagSX.domainAbs d = {ExL.lo} := if_neg h
    exact Or.inl ⟨ExL.lo, by rw [e]; exact Set.mem_singleton _, SubjectReads.lrefl⟩

/-! ### Negative examples -/

/-- The hidden thread and the idle thread address are not readable. -/
theorem xwp_hidden_unreadable : ¬ wAagSX.canRead xwp_t2 ∧ ¬ wAagSX.canRead idleThreadPtr :=
  ⟨(xwp_silent (by simp [xwp_hiObjs])).1, (xwp_silent (by simp [xwp_hiObjs])).1⟩

/-- No authority at all crosses the two labels. -/
theorem xwp_no_cross {a b : ExL} (h : a ≠ b) (auth : Auth) : (a, auth, b) ∉ wAagSX.policy := h

/-- A leak: the same policy with `lo` controlling `hi`. -/
def xwp_leaky : PASX ExL := { wAagSX with policy := xwp_gD ∪ {(ExL.lo, Auth.control, ExL.hi)} }

theorem xwp_leaky_not_wfNI : ¬ PolicyWfNI xwp_leaky := fun h => by
  have t1 : xwp_leaky.objAbs xwp_t1 = ExL.lo :=
    show wAagSX.objAbs xwp_t1 = ExL.lo from xwp_lo (by decide)
  cases h.control_same (l := ExL.lo) (l' := ExL.hi) (Or.inl ⟨xwp_t1, t1⟩) (Or.inr rfl)

end

end Fl4Proofs.P4
