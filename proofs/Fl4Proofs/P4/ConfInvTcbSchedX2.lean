/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, `threadControlSched`** (`invokeTcb`, l4v `invoke_tcb_reads_respects`): the
scheduling-context stage (bind / unbind, reusing `ConfInvScBindX1/X2`) and the stages in sequence: MCP, priority, context.

The premises of the later stages are asked of the entry state and carried through the earlier writes (`XtsFr`: one TCB changes, keeping
its context pointer, domain and state).

Scope, all [S]: **no new fault handler** (`installTcbCap` with a cap runs the recursive `capDelete`, not covered here); a new priority only for
a runnable target, with `RschPre`; when a new priority and a context change come together, no switch is pending; the context stage asks
`ScArmPreX` (`ScbPreX` / `ScuPreX`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbSchedX1
import Fl4Proofs.P4.ConfInvScBindX1
import Fl4Proofs.P4.ConfInvScBindX2
import Fl4Proofs.P4.ConfHoareX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The scheduling-context stage of `threadControlSched`. -/
def xtsScArm (tid : ObjRef) (sc : Option (Option ObjRef)) : SMonad DetExt Unit :=
  NonDet.maybeM (fun scopt =>
    match scopt with
    | none => do
        let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext tid
        let scPtr ← NonDet.assertOpt scPtrOpt
        schedContextUnbindTcb scPtr
    | some scPtr => schedContextBindTcb scPtr tid) sc

/-- What the context stage asks of a state. -/
def ScArmPreX (aag : PASX L) (tid : ObjRef) : Option (Option ObjRef) → State DetExt → Prop
  | none => fun _ => True
  | some none => fun σ => ∃ x scp, σ.kheap tid = some (.tcb x) ∧ x.tcbSchedContext = some scp ∧ aag.canRead scp ∧ ScuPreX aag scp σ
  | some (some scp) => fun σ => aag.canRead scp ∧ ScbPreX scp tid σ

/-- **The context stage.** -/
theorem xtsScArm_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tid : ObjRef} (ht : aag.canRead tid) (sc : Option (Option ObjRef)) (h : ScArmPreX aag tid sc s) (h' : ScArmPreX aag tid sc t) :
    ERun aag l (xtsScArm tid sc) s t := fun a ha b hb => by
  match sc, h, h' with
  | none, _, _ =>
    change a ∈ ({((), s)} : Set _) at ha
    change b ∈ ({((), t)} : Set _) at hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact ⟨rfl, hI, hA⟩
  | some none, ⟨x, scp, hk, hx, hr, hp⟩, ⟨x', scp', hk', hx', _, hp'⟩ =>
    have ex : x' = x := by
      have e := xcl_kheap hI hA (Or.inl ht)
      rw [hk, hk'] at e
      exact (KernelObject.tcb.inj (Option.some.inj e)).symm
    have es : scp' = scp := Option.some.inj (hx'.symm.trans (ex ▸ hx))
    rw [es] at hp'
    have run : ∀ (σ : State DetExt), σ.kheap tid = some (.tcb x) →
        xtsScArm tid (some none) σ = (schedContextUnbindTcb scp : SMonad DetExt Unit) σ := fun σ hσ => by
      unfold xtsScArm
      simp only [NonDet.maybeM]
      rw [nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext tid σ = ({(x.tcbSchedContext, σ)}, False) from
        threadGet_eq _ hσ), hx]
      rw [nd_bind_one (show (NonDet.assertOpt (some scp) : SMonad DetExt ObjRef) σ = ({(scp, σ)}, False) from rfl)]
    rw [run s hk] at ha
    rw [run t (ex ▸ hk')] at hb
    exact ⟨rfl, schedContextUnbindTcb_rrX aag l hI hA hr hp hp' ha hb⟩
  | some (some scp), ⟨hr, hp⟩, ⟨_, hp'⟩ =>
    exact ⟨rfl, schedContextBindTcb_rrX aag l hI hA ht hr hp hp' ha hb⟩

/-- `τ` is `σ` with the TCB `x` at `tid` replaced by `x'`, which keeps its context pointer, domain and state. -/
structure XtsFr (tid : ObjRef) (σ τ : State DetExt) (x x' : Tcb) : Prop where
  kheap : τ.kheap = Function.update σ.kheap tid (some (.tcb x'))
  ctx : x'.tcbSchedContext = x.tcbSchedContext
  dom : x'.tcbDomain = x.tcbDomain
  st : x'.tcbState = x.tcbState
  time : τ.curTime = σ.curTime
  act : τ.schedulerAction = σ.schedulerAction ∨ τ.schedulerAction = .chooseNewThread

theorem XtsFr.get {tid : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x') : τ.kheap tid = some (.tcb x') := by
  rw [f.kheap, Function.update_self]

theorem XtsFr.other {tid p : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x') (h : p ≠ tid) :
    τ.kheap p = σ.kheap p := by rw [f.kheap, Function.update_of_ne h]

theorem XtsFr.back {tid : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x') (hk : σ.kheap tid = some (.tcb x))
    {p : ObjRef} {y : Tcb} (h : τ.kheap p = some (.tcb y)) : ∃ y0, σ.kheap p = some (.tcb y0) ∧ y0.tcbSchedContext = y.tcbSchedContext := by
  by_cases e : p = tid
  · rw [e, f.get] at h
    exact ⟨x, e ▸ hk, f.ctx.symm.trans (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj h)))⟩
  · exact ⟨y, (f.other e).symm.trans h, rfl⟩

theorem XtsFr.switch {tid p : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x')
    (h : τ.schedulerAction = .switchThread p) : σ.schedulerAction = .switchThread p := by
  rcases f.act with a | a
  · exact a.symm.trans h
  · rw [a] at h; cases h

theorem XtsFr.rsch {aag : PASX L} {tid : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x')
    (hk : σ.kheap tid = some (.tcb x)) (h : RschPre aag σ) : RschPre aag τ := by
  refine ⟨fun p e => h.sw p (f.switch e), fun p y sc e hy hs => ?_⟩
  obtain ⟨y0, h0, e0⟩ := f.back hk hy
  exact h.sc p y0 sc (f.switch e) h0 (e0.trans hs)

theorem XtsFr.arm {aag : PASX L} {tid : ObjRef} {σ τ : State DetExt} {x x' : Tcb} (f : XtsFr tid σ τ x x')
    (hk : σ.kheap tid = some (.tcb x)) (sc : Option (Option ObjRef)) (h : ScArmPreX aag tid sc σ) : ScArmPreX aag tid sc τ := by
  have ne : ∀ {p c n}, σ.kheap p = some (.schedContext c n) → p ≠ tid := fun hp e => by rw [e, hk] at hp; cases hp
  match sc, h with
  | none, _ => trivial
  | some none, ⟨y, scp, hy, hs, hr, ⟨c, n, tp, z, hc, hct, hz, hzr⟩, hsw, hsc⟩ =>
    have ey : y = x := KernelObject.tcb.inj (Option.some.inj (hy.symm.trans hk))
    refine ⟨x', scp, f.get, f.ctx.trans (ey ▸ hs), hr, ?_, fun p e => hsw p (f.switch e), fun p y sc e hy hs => ?_⟩
    · have hc' := (f.other (ne hc)).trans hc
      by_cases et : tp = tid
      · exact ⟨c, n, tp, x', hc', hct, et ▸ f.get, hzr⟩
      · exact ⟨c, n, tp, z, hc', hct, (f.other et).trans hz, hzr⟩
    · obtain ⟨y0, h0, e0⟩ := f.back hk hy
      exact hsc p y0 sc (f.switch e) h0 (e0.trans hs)
  | some (some scp), ⟨hr, y, c, n, hy, hc, hs, hsp, hne, h1, h2, hq⟩ =>
    have ey : y = x := KernelObject.tcb.inj (Option.some.inj (hy.symm.trans hk))
    exact ⟨hr, x', c, n, f.get, (f.other (ne hc)).trans hc, f.ctx.trans (ey ▸ hs), hsp, hne, by rw [f.time]; exact h1, h2,
      fun p e => hq p (f.switch e)⟩

/-- The target's TCB after the MCP stage. -/
def xtsMcp (x : Tcb) : Option (Word8 × ObjRef) → Tcb
  | none => x
  | some m => { x with tcbMcpriority := m.1 }

theorem xts_mcp_run {tid : ObjRef} {σ : State DetExt} {x : Tcb} (hk : σ.kheap tid = some (.tcb x)) (mcp : Option (Word8 × ObjRef)) :
    ∃ τ, (NonDet.maybeM (fun (m, _) => setMcpriority tid m) mcp : SMonad DetExt Unit) σ = ({((), τ)}, False) ∧
      XtsFr tid σ τ x (xtsMcp x mcp) := by
  cases mcp with
  | none =>
    have e : σ.kheap = Function.update σ.kheap tid (some (.tcb x)) := (Function.update_eq_self_iff.mpr hk.symm).symm
    exact ⟨σ, rfl, { kheap := e, ctx := rfl, dom := rfl, st := rfl, time := rfl, act := Or.inl rfl }⟩
  | some m =>
    exact ⟨updK σ tid (.tcb { x with tcbMcpriority := m.1 }), threadSet_eq (fun tcb => { tcb with tcbMcpriority := m.1 }) hk,
      { kheap := rfl, ctx := rfl, dom := rfl, st := rfl, time := rfl, act := Or.inl rfl }⟩

/-- With no switch pending, the priority stage is a frame step. -/
theorem xts_prio_fr {tid : ObjRef} {σ : State DetExt} {x : Tcb} (hk : σ.kheap tid = some (.tcb x)) {prio : Priority}
    (hr : runnable x.tcbState) (hq : ∀ p, σ.schedulerAction ≠ .switchThread p) {y : Unit × State DetExt}
    (hy : y ∈ ((setPriority tid prio : SMonad DetExt Unit) σ).1) : XtsFr tid σ y.2 x { x with tcbPriority := prio } := by
  rw [xts_run hk hr] at hy
  split_ifs at hy
  · have e : (rescheduleRequired : SMonad DetExt Unit) (xts_w σ tid x prio) =
        ({((), schedUpd (xts_w σ tid x prio) .chooseNewThread)}, False) := by
      unfold rescheduleRequired
      rw [nd_gets_bind]
      cases ha : (xts_w σ tid x prio).schedulerAction with
      | switchThread p => exact absurd ha (hq p)
      | _ => rfl
    rw [e] at hy
    rw [Set.mem_singleton_iff.mp hy]
    exact { kheap := rfl, ctx := rfl, dom := rfl, st := rfl, time := rfl, act := Or.inr rfl }
  · rw [Set.mem_singleton_iff.mp hy]
    exact { kheap := rfl, ctx := rfl, dom := rfl, st := rfl, time := rfl, act := Or.inl rfl }

/-- **`threadControlSched`** with no new fault handler. -/
theorem invokeTcb_sched_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tid : ObjRef} (ht : aag.canRead tid) {x : Tcb} (hk : s.kheap tid = some (.tcb x)) (hm : aag.objAbs tid ∈ aag.domainAbs x.tcbDomain)
    (slot : CslotPtr) (mcp prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef))
    (hpr : prio ≠ none → runnable x.tcbState ∧ RschPre aag s) (hq : prio ≠ none → sc ≠ none → ∀ p, s.schedulerAction ≠ .switchThread p)
    (hsc : ScArmPreX aag tid sc s) (hsc' : ScArmPreX aag tid sc t) :
    ERun aag l (invokeTcb (.threadControlSched tid slot none mcp prio sc) : PMonad DetExt (List Data)) s t := by
  have hk' : t.kheap tid = some (.tcb x) := (xcl_kheap hI hA (Or.inl ht)).symm.trans hk
  unfold invokeTcb installTcbCap
  have ok0 : ∀ σ : State DetExt, ((NonDetE.returnOk () : PMonad DetExt Unit) σ).1 = {(Except.ok (), σ)} := fun _ => rfl
  refine err_bind (fun a ha b hb => ?_) (fun _ s0 t0 h0 g0 I0 A0 => ?_)
  · rw [ok0] at ha hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact ⟨rfl, hI, hA⟩
  rw [ok0] at h0 g0
  obtain rfl : s0 = s := congrArg Prod.snd (Set.mem_singleton_iff.mp h0)
  obtain rfl : t0 = t := congrArg Prod.snd (Set.mem_singleton_iff.mp g0)
  obtain ⟨s1, r1, f1⟩ := xts_mcp_run hk mcp
  obtain ⟨t1, r1', f1'⟩ := xts_mcp_run hk' mcp
  generalize xtsMcp x mcp = x1 at f1 f1'
  refine err_bind (liftE_rr fun a ha b hb => ?_) (fun _ s2 t2 h2 g2 I2 A2 => ?_)
  · have r : a.1 = b.1 ∧ ReadsEquivX aag a.2 b.2 ∧ AffectsEquivX aag l a.2 b.2 := by
      cases mcp with
      | none =>
        change a ∈ ({((), s0)} : Set _) at ha
        change b ∈ ({((), t0)} : Set _) at hb
        rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
        exact ⟨rfl, I0, A0⟩
      | some m => exact setMcpriority_rr I0 A0 tid m.1 a ha b hb
    exact r
  obtain ⟨_, _, m2, e2⟩ := liftE_mem h2
  obtain ⟨_, _, n2, e2'⟩ := liftE_mem g2
  cases e2; cases e2'
  rw [r1] at m2
  rw [r1'] at n2
  obtain rfl : s2 = s1 := congrArg Prod.snd (Set.mem_singleton_iff.mp m2)
  obtain rfl : t2 = t1 := congrArg Prod.snd (Set.mem_singleton_iff.mp n2)
  have hm1 : aag.objAbs tid ∈ aag.domainAbs x1.tcbDomain := f1.dom.symm ▸ hm
  refine err_bind (liftE_rr fun a ha b hb => ?_) (fun _ s3 t3 h3 g3 I3 A3 => ?_)
  · cases prio with
    | none =>
      change a ∈ ({((), s2)} : Set _) at ha
      change b ∈ ({((), t2)} : Set _) at hb
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      exact ⟨rfl, I2, A2⟩
    | some p =>
      obtain ⟨hr, rs⟩ := hpr (by simp)
      exact setPriority_rr I2 A2 ht f1.get hm1 (f1.st.symm ▸ hr) (f1.rsch hk rs) p.1 a ha b hb
  have arm : ScArmPreX aag tid sc s3 ∧ ScArmPreX aag tid sc t3 := by
    obtain ⟨_, _, m3, e3⟩ := liftE_mem h3
    obtain ⟨_, _, n3, e3'⟩ := liftE_mem g3
    cases e3; cases e3'
    have a1 := f1.arm hk sc hsc
    have b1 := f1'.arm hk' sc hsc'
    cases prio with
    | none =>
      change (_ : Unit × State DetExt) ∈ ({((), s2)} : Set _) at m3
      change (_ : Unit × State DetExt) ∈ ({((), t2)} : Set _) at n3
      obtain rfl : s3 = s2 := congrArg Prod.snd (Set.mem_singleton_iff.mp m3)
      obtain rfl : t3 = t2 := congrArg Prod.snd (Set.mem_singleton_iff.mp n3)
      exact ⟨a1, b1⟩
    | some p =>
      cases sc with
      | none => exact ⟨trivial, trivial⟩
      | some so =>
        have q := hq (by simp) (by simp)
        have q1 : ∀ z, s2.schedulerAction ≠ .switchThread z := fun z e => q z (f1.switch e)
        have q1' : ∀ z, t2.schedulerAction ≠ .switchThread z := fun z e => q1 z (I2.schedulerAction.trans e)
        have hr := (hpr (by simp)).1
        exact ⟨(xts_prio_fr f1.get (f1.st.symm ▸ hr) q1 m3).arm f1.get _ a1,
          (xts_prio_fr f1'.get (f1'.st.symm ▸ hr) q1' n3).arm f1'.get _ b1⟩
  refine err_bind (liftE_rr (xtsScArm_rr I3 A3 ht sc arm.1 arm.2)) (fun _ s4 t4 _ _ I4 A4 => fun a ha b hb => ?_)
  change a ∈ ({(Except.ok [], s4)} : Set _) at ha
  change b ∈ ({(Except.ok [], t4)} : Set _) at hb
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
  exact ⟨rfl, I4, A4⟩

end

end Fl4Proofs.P4
