/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `schedContextUnbindTcb` in two runs** (A64 `ConfInvTcbBind`, unbind half, without its
`NoSwitch`): reschedule when the bound thread is current, dequeue it, remove it from the release queue, clear both links.
Premises, single-state: [S] `ScuPreX` (the bound thread is a readable TCB; a pending switch target and its context are readable). The context
is readable. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScX1
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfIpcEvalScX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The state after the four writes of `schedContextUnbindTcb`. -/
def scuStepX (σ : State DetExt) (scp t : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  updK (xsc_unbindFrom σ t x) scp (.schedContext (scTcbUpdate (fun _ => none) c) n)

theorem scuTail_eqX {σ : State DetExt} {scp t : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb} (hne : scp ≠ t)
    (hsc : σ.kheap scp = some (.schedContext c n)) (hk : σ.kheap t = some (.tcb x)) :
    (do tcbSchedAction tcbSchedDequeue t
        tcbReleaseRemove t
        setTcbObjRef tcbSchedContextUpdate t none
        setScObjRef scTcbUpdate scp (none : Option ObjRef) : SMonad DetExt Unit) σ = ({((), scuStepX σ scp t c n x)}, False) := by
  rw [nd_bind_one (show (tcbSchedAction tcbSchedDequeue t : SMonad DetExt Unit) σ = _ from tcbSchedAction_eqZ tcbSchedDequeue hk)]
  rw [nd_bind_one (tcbReleaseRemove_eqZ _ t)]
  have kf : ∀ b, (relDeq (rqMap σ x.tcbDomain x.tcbPriority (tcbSchedDequeue t)) t b).kheap t = some (.tcb x) := fun _ => hk
  rw [nd_bind_one (threadSet_eq _ (kf _))]
  exact xsc_updSc _ (by rw [updK_kheap, Function.update_of_ne hne]; exact hsc)

theorem scuStep_equivX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (scp tp : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) :
    ReadsEquivX aag (scuStepX s scp tp c n x) (scuStepX t scp tp c n x) ∧
      AffectsEquivX aag l (scuStepX s scp tp c n x) (scuStepX t scp tp c n x) := by
  have u : ReadsEquivX aag (xsc_unbindFrom s tp x) (xsc_unbindFrom t tp x) ∧
      AffectsEquivX aag l (xsc_unbindFrom s tp x) (xsc_unbindFrom t tp x) := by
    unfold xsc_unbindFrom
    have r := rqMap_equiv hI.sched hA x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)
    have r1 : ReadsEquivX aag (rqMap s x.tcbDomain x.tcbPriority (tcbSchedDequeue tp))
        (rqMap t x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)) := r.1.reads hI.curThread hI.schedulerAction
    have d : ∀ b b', ReadsEquivX aag (relDeq (rqMap s x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)) tp b)
        (relDeq (rqMap t x.tcbDomain x.tcbPriority (tcbSchedDequeue tp)) tp b') := fun b b' =>
      (r1.sched.relDeq tp b b').reads hI.curThread hI.schedulerAction
    exact ⟨xcb_reads_write (d _ _) (p := tp) (ko := .tcb (tcbSchedContextUpdate (fun _ => none) x))
        (ko' := .tcb (tcbSchedContextUpdate (fun _ => none) x)) trivial trivial (fun _ => rfl),
      xcb_affects_write (r.2.relDeq tp _ _) (p := tp) (ko := .tcb (tcbSchedContextUpdate (fun _ => none) x))
        (ko' := .tcb (tcbSchedContextUpdate (fun _ => none) x)) trivial trivial (fun _ => rfl)⟩
  exact ⟨xcb_reads_write u.1 (p := scp) (ko := .schedContext (scTcbUpdate (fun _ => none) c) n)
      (ko' := .schedContext (scTcbUpdate (fun _ => none) c) n) trivial trivial (fun _ => rfl),
    xcb_affects_write u.2 (p := scp) (ko := .schedContext (scTcbUpdate (fun _ => none) c) n)
      (ko' := .schedContext (scTcbUpdate (fun _ => none) c) n) trivial trivial (fun _ => rfl)⟩

/-- [S] The precondition of the unbind of the context `scp`. -/
def ScuPreX (aag : PASX L) (scp : ObjRef) (σ : State DetExt) : Prop :=
  (∃ c n tp x, σ.kheap scp = some (.schedContext c n) ∧ c.scTcb = some tp ∧ σ.kheap tp = some (.tcb x) ∧ aag.canRead tp) ∧
    SwOkX aag σ ∧
    ∀ p y sc, σ.schedulerAction = .switchThread p → σ.kheap p = some (.tcb y) → y.tcbSchedContext = some sc → aag.canRead sc

/-- An outcome of the unbind is the four writes on the state after the optional reschedule. -/
theorem scu_runX {σ : State DetExt} {scp tp : ObjRef} {c : SchedContext} {n : Nat} {x : Tcb}
    (hsc : σ.kheap scp = some (.schedContext c n)) (hct : c.scTcb = some tp) (hk : σ.kheap tp = some (.tcb x))
    {r : Unit × State DetExt} (hr : r ∈ ((schedContextUnbindTcb scp : SMonad DetExt Unit) σ).1) :
    ∃ a ∈ ((NonDet.when (tp = σ.curThread) rescheduleRequired : SMonad DetExt Unit) σ).1,
      a.2.kheap = σ.kheap → r = ((), scuStepX a.2 scp tp c n x) := by
  have hne : scp ≠ tp := fun e => by rw [e, hk] at hsc; cases hsc
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_one (xsc_getSc hsc),
    nd_bind_one (show (NonDet.assertOpt c.scTcb : SMonad DetExt ObjRef) σ = ({(tp, σ)}, False) by rw [hct]; rfl), nd_gets_bind] at hr
  obtain ⟨a, ha, h⟩ := bind_mem hr
  refine ⟨a, ha, fun e => ?_⟩
  rw [scuTail_eqX hne (by rw [e]; exact hsc) (by rw [e]; exact hk)] at h
  exact h

theorem schedContextUnbindTcb_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {scp : ObjRef} (hsr : aag.canRead scp) (hps : ScuPreX aag scp s) (hpt : ScuPreX aag scp t) {x y : Unit × State DetExt}
    (hx : x ∈ ((schedContextUnbindTcb scp : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((schedContextUnbindTcb scp : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨⟨c, n, tp, xs, hsc, hct, hk, hr⟩, hsw, hswsc⟩ := hps
  obtain ⟨⟨c', m, tp', xt, hsc', hct', hk', -⟩, -, -⟩ := hpt
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead scp ∨ aag.canAffect l scp)
  rw [hsc, hsc'] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl : tp = tp' := Option.some.inj (hct.symm.trans hct')
  have et := kheap_obsX hI hA (Or.inl hr : aag.canRead tp ∨ aag.canAffect l tp)
  rw [hk, hk'] at et
  obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj et)
  obtain ⟨a, ha, fa⟩ := scu_runX hsc hct hk hx
  obtain ⟨b, hb, fb⟩ := scu_runX hsc' hct hk' hy
  rw [← hI.curThread] at hb
  have step : ReadsEquivX aag a.2 b.2 ∧ AffectsEquivX aag l a.2 b.2 ∧ a.2.kheap = s.kheap ∧ b.2.kheap = t.kheap := by
    rcases when_memS ha with ⟨hc, h1⟩ | ⟨hc, e1⟩ <;> rcases when_memS hb with ⟨hc', h2⟩ | ⟨hc', e2⟩
    · obtain ⟨r1, r2, r3, r4, -, -⟩ := rescheduleRequired_rrX aag l hI hA hsw hswsc h1 h2
      exact ⟨r1, r2, r3, r4⟩
    · exact absurd hc hc'
    · exact absurd hc' hc
    · rw [e1, e2]; exact ⟨hI, hA, rfl, rfl⟩
  obtain ⟨r1, r2, r3, r4⟩ := step
  rw [fa r3, fb r4]
  exact scuStep_equivX r1 r2 scp tp c n xs

end

end Fl4Proofs.P4
