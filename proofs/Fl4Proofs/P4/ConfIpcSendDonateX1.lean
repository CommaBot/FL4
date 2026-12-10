/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `sched_context_donate` in two runs** (A64 `ConfDonate`, without its `[S]`
`NoSwitch`): the old owner `f` is a readable thread; `test_reschedule` may run `reschedule_required` with a pending `switchThread`
candidate, which respects the equivalence when the candidate and its context are readable (`SwOkX`, `rescheduleRequired_rrX`).
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcEvalScX1
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfSchedAwakenX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The context of a pending `switchThread` candidate is readable. -/
def XsdSwSc (aag : PASX L) (σ : State DetExt) : Prop :=
  ∀ p x sc, σ.schedulerAction = .switchThread p → σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc

/-- What `test_reschedule` keeps in one run: the heap and the current thread; the action is kept (and then `f` is not the
candidate) or becomes `chooseNewThread`. -/
theorem xsd_test_run {σ : State DetExt} {f : ObjRef} {x : Unit × State DetExt}
    (hx : x ∈ ((testReschedule f : SMonad DetExt Unit) σ).1) :
    x.2.kheap = σ.kheap ∧ x.2.curThread = σ.curThread ∧
      ((x.2.schedulerAction = σ.schedulerAction ∧ σ.schedulerAction ≠ .switchThread f) ∨
        x.2.schedulerAction = .chooseNewThread) := by
  unfold testReschedule at hx
  obtain ⟨a1, ha1, h1⟩ := bind_mem hx
  have e1 : a1 = (σ.curThread, σ) := ha1
  rw [e1] at h1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  have e2 : a2 = (σ.schedulerAction, σ) := ha2
  rw [e2] at h2
  obtain ⟨a3, ha3, h3⟩ := bind_mem h2
  rw [pure_mem ha3] at h3
  dsimp only at h3
  rcases when_memS h3 with ⟨-, h4⟩ | ⟨hc, e⟩
  · rcases resched_out h4 with e | ⟨p, y, -, -, -, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, Or.inr rfl⟩
  · rw [e]
    refine ⟨rfl, rfl, Or.inl ⟨rfl, fun h => hc (Or.inr ?_)⟩⟩
    simp only [h]

/-- **`test_reschedule` of a readable thread respects the equivalence.** -/
theorem xsd_test_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : SwOkX aag s) (hsc : XsdSwSc aag s) {f : ObjRef} {x y : Unit × State DetExt}
    (hx : x ∈ ((testReschedule f : SMonad DetExt Unit) s).1) (hy : y ∈ ((testReschedule f : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold testReschedule at hx hy
  obtain ⟨a1, ha1, h1⟩ := bind_mem hx
  obtain ⟨b1, hb1, k1⟩ := bind_mem hy
  have e1 : a1 = (s.curThread, s) := ha1
  have f1 : b1 = (t.curThread, t) := hb1
  rw [e1] at h1
  rw [f1] at k1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  obtain ⟨b2, hb2, k2⟩ := bind_mem k1
  have e2 : a2 = (s.schedulerAction, s) := ha2
  have f2 : b2 = (t.schedulerAction, t) := hb2
  rw [e2] at h2
  rw [f2] at k2
  obtain ⟨a3, ha3, h3⟩ := bind_mem h2
  obtain ⟨b3, hb3, k3⟩ := bind_mem k2
  rw [pure_mem ha3] at h3
  rw [pure_mem hb3] at k3
  dsimp only at h3 k3
  rw [← hI.curThread, ← hI.schedulerAction] at k3
  rcases when_memS h3 with ⟨c, h4⟩ | ⟨c, e⟩ <;> rcases when_memS k3 with ⟨d, k4⟩ | ⟨d, g⟩
  · have r := rescheduleRequired_rrX aag l hI hA hs hsc h4 k4
    exact ⟨r.1, r.2.1⟩
  · exact absurd c d
  · exact absurd d c
  · rw [e, g]; exact ⟨hI, hA⟩

/-- Dequeue, release-remove and unbinding of a readable thread keep the equivalence. -/
theorem xsd_unbind_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : ObjRef} (xf : Tcb) :
    ReadsEquivX aag (xsc_unbindFrom s f xf) (xsc_unbindFrom t f xf) ∧
      AffectsEquivX aag l (xsc_unbindFrom s f xf) (xsc_unbindFrom t f xf) := by
  unfold xsc_unbindFrom
  have r := rqMap_equiv hI.sched hA xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)
  have r1 : ReadsEquivX aag (rqMap s xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f))
      (rqMap t xf.tcbDomain xf.tcbPriority (tcbSchedDequeue f)) := SchedEqX.reads r.1 hI.curThread hI.schedulerAction
  refine xbl_write2 ?_ (r.2.relDeq f _ _) f (a := .tcb (tcbSchedContextUpdate (fun _ => none) xf))
    (b := .tcb (tcbSchedContextUpdate (fun _ => none) xf)) trivial trivial fun _ => rfl
  exact SchedEqX.reads (r1.sched.relDeq f _ _) hI.curThread hI.schedulerAction

/-- The final two links of `sched_context_donate`. -/
def xsdLink (σ : State DetExt) (sc d : ObjRef) (c : SchedContext) (n : Nat) (xd : Tcb) : State DetExt :=
  updK (updK σ sc (.schedContext (scTcbUpdate (fun _ => some d) c) n)) d (.tcb (tcbSchedContextUpdate (fun _ => some sc) xd))

/-- An outcome of the donation is an outcome of `test_reschedule f` on the unbound state, then the two links. -/
theorem xsd_donate_run {σ : State DetExt} {sc d f : ObjRef} {c : SchedContext} {n : Nat} {xf xd : Tcb}
    (hs : σ.kheap sc = some (.schedContext c n)) (hf : c.scTcb = some f) (hxf : σ.kheap f = some (.tcb xf))
    (hxd : σ.kheap d = some (.tcb xd)) (hfd : f ≠ d) {x : Unit × State DetExt}
    (hx : x ∈ ((schedContextDonate sc d : SMonad DetExt Unit) σ).1) :
    ∃ z, z ∈ ((testReschedule f : SMonad DetExt Unit) (xsc_unbindFrom σ f xf)).1 ∧ x.2 = xsdLink z.2 sc d c n xd := by
  have sf : sc ≠ f := fun h => by rw [h, hxf] at hs; simp at hs
  unfold schedContextDonate at hx
  rw [nd_bind_one (xsc_getScObjRef hs _)] at hx
  unfold NonDet.when at hx
  rw [if_pos (by simp [hf])] at hx
  obtain ⟨a, ha, h2⟩ := bind_mem hx
  simp only [hf, NonDet.assertOpt] at ha
  erw [nd_pure_bind'] at ha
  rw [nd_bind_one (tcbSchedAction_eqZ _ hxf), nd_bind_one (tcbReleaseRemove_eqZ _ _),
    nd_bind_one (threadSet_eq (x := xf) _ (by exact hxf))] at ha
  have hz : a ∈ ((testReschedule f : SMonad DetExt Unit) (xsc_unbindFrom σ f xf)).1 := ha
  refine ⟨a, hz, ?_⟩
  have hk := (xsd_test_run hz).1
  have hs4 : a.2.kheap sc = some (.schedContext c n) := by
    rw [hk, xsc_unbindFrom_kheap, Function.update_of_ne sf]; exact hs
  have hd4 : a.2.kheap d = some (.tcb xd) := by
    rw [hk, xsc_unbindFrom_kheap, Function.update_of_ne hfd.symm]; exact hxd
  rw [xsc_donateTail hs4 hd4] at h2
  have e := Set.mem_singleton_iff.mp h2
  rw [e]
  rfl

/-- **`sched_context_donate` from a readable owner respects the equivalence**; the context and the receiver are written with the
same object in both runs when observed. -/
theorem xsd_donate_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hsw : SwOkX aag s) (hsws : XsdSwSc aag s) {sc d f : ObjRef} {c c' : SchedContext} {n m : Nat} {xf xd xd' : Tcb}
    (hfr : aag.canRead f) (hs : s.kheap sc = some (.schedContext c n)) (ht : t.kheap sc = some (.schedContext c' m))
    (hf : c.scTcb = some f) (hf' : c'.scTcb = some f) (hxf : s.kheap f = some (.tcb xf)) (hxf' : t.kheap f = some (.tcb xf))
    (hxd : s.kheap d = some (.tcb xd)) (hxd' : t.kheap d = some (.tcb xd')) (hfd : f ≠ d)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedContextDonate sc d : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((schedContextDonate sc d : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨a, ha, ex⟩ := xsd_donate_run hs hf hxf hxd hfd hx
  obtain ⟨b, hb, ey⟩ := xsd_donate_run ht hf' hxf' hxd' hfd hy
  have u := xsd_unbind_equiv hI hA (f := f) xf
  have swsc : XsdSwSc aag (xsc_unbindFrom s f xf) := by
    intro p z sc' hp hk hz
    rw [xsc_unbindFrom_kheap] at hk
    by_cases e : p = f
    · rw [e, Function.update_self] at hk
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hk
      rw [← hk] at hz
      cases hz
    · rw [Function.update_of_ne e] at hk
      exact hsws p z sc' hp hk hz
  have r := xsd_test_rr aag l u.1 u.2 (show SwOkX aag (xsc_unbindFrom s f xf) from hsw) swsc ha hb
  have w1 := xbl_write2 r.1 r.2 sc (a := .schedContext (scTcbUpdate (fun _ => some d) c) n)
    (b := .schedContext (scTcbUpdate (fun _ => some d) c') m) trivial trivial fun h => by
      have e := xix_kheap_eq hI hA h
      rw [hs, ht] at e
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
  have w2 := xbl_write2 w1.1 w1.2 d (a := .tcb (tcbSchedContextUpdate (fun _ => some sc) xd))
    (b := .tcb (tcbSchedContextUpdate (fun _ => some sc) xd')) trivial trivial fun h => by
      have e := xix_kheap_eq hI hA h
      rw [hxd, hxd'] at e
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
      rw [e]
  rw [ex, ey]
  exact w2

end

end Fl4Proofs.P4
