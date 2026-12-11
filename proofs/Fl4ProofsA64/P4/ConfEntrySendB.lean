/-
P4 (DESIGN.md §9), confidentiality **W11-B2a-3, AArch64: the Send entry — the perform and the stage relation** (`ConfEntrySendB`, over `ConfEntrySendA`).

`CesF IsCn sl st s`: the invariant of the Send world with the root thread in state `st`: `CesI`, and the facts the finish needs (`FinPreI`'s fields, the root TCB
exactly `witTcbA` with state `st`). `CesQF st` relates two such states that differ at the idle SC only. `CesAg.ofOuts`: a computation with one explicit outcome
on both states is a frame step.

* `cesb_setThreadState`: the root thread's state change (the root stays schedulable, so no switch is requested) is a frame step `CesQF st → CesQF st'`.
* `cesb_capInsert` (`cesb_setCap`, `cesb_setUntypedCapAsFull`, `cesb_updateCdt`, `cesb_setOriginal`, `cesb_doExt`): `capInsert` of a `CesRC` cap into `IsCn` slots
  agrees in both runs and keeps `CesQF st` (the written CNode stays well formed and its caps `CesRC`).
* `cesb_epi`, `cesb_perform`, `cesb_fin`: the epilogue (`restart` → `running`), the CNode Copy perform and `finSpecA` at a non-calling invocation (`CesQF running` to itself;
  `CesAgE.bindOk`: the lifted steps never throw, so the intermediate `restart` relation does not leak into the error exit).
* `cesb_handle`: `fl4HandleInvocationR` folded (`fl4HandleInvocationR_piecesA`, `syscall_okA`) from the explicit message-info / front / decode outcomes of the two runs.

Named premises: none (the explicit outcomes of `cesb_handle` are the lemma's hypotheses). New module.
-/
import Fl4ProofsA64.P4.ConfEntrySendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

theorem CesAg.ofOuts {Q Q' : State Unit → State Unit → Prop} {α : Type} {R : α → Prop} {m : NonDet (State Unit) α} {a : α}
    {f : State Unit → State Unit} (hO : ∀ s t, Q s t → Outs m s {(a, f s)} ∧ Outs m t {(a, f t)})
    (hQ : ∀ s t, Q s t → Q' (f s) (f t)) (hR : R a) : CesAg Q Q' R m := fun s t h x hx y hy => by
  have ex := ((hO s t h).1 x).1 hx
  have ey := ((hO s t h).2 y).1 hy
  rw [Set.mem_singleton_iff] at ex ey
  subst ex; subst ey; exact ⟨rfl, hQ s t h, hR⟩

/-- `setObject` of an object of the same type: its one outcome. -/
theorem cesb_outs_setObject {Z : Type} [StateExt Z] {s : State Z} {p : ObjRef} {k o : KernelObject} (h : s.kheap p = some k)
    (ht : aType k = aType o) : Outs (setObject p o : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some o)})} := by
  unfold setObject
  refine Outs.bind1 (m := getObject p) (a := k) (s' := s) (Outs.getsThe' s h) ?_
  refine Outs.bind1 (Outs.assert_true ht s) ?_
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  intro x; exact Iff.rfl

section
variable (IsCn : ObjRef → Prop) (sl : U64)

/-- The Send world with the root thread in state `st`. -/
structure CesF (st : ThreadState) (s : State Unit) : Prop where
  base : CesI IsCn s
  cs : s.curSc = specPtr (bwv SCb)
  rq : s.releaseQueue = []
  act : s.schedulerAction = .resumeCurThread
  rt : s.reprogramTimer = true
  cons : s.consumedTime = 0
  tcb : s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := st})
  sc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

/-- The stage relation. -/
def CesQF (st : ThreadState) (s t : State Unit) : Prop := CesSm s t ∧ CesF IsCn sl st s

variable {IsCn sl}

end

/-! ### Frame facts and the root thread's state change -/

section
variable {IsCn : ObjRef → Prop} {sl : U64} {st st' : ThreadState}

theorem cesb_rt_ne {s : State Unit} (h : CesF IsCn sl st s) : specPtr (bwv RTb) ≠ idleScPtr := by
  intro e
  obtain ⟨sc, n, hi⟩ := h.base.idle
  have h2 := h.tcb
  rw [e, hi] at h2
  cases h2

theorem cesb_sc_ne_idle : specPtr (bwv SCb) ≠ idleScPtr := fun e => by
  have := specPtr_eq_idleSc.1 e
  rw [bwv_val (by norm_num)] at this
  norm_num at this

/-- The second run's state has the first's facts off the idle SC. -/
theorem cesb_tf {s t : State Unit} (h : CesQF IsCn sl st s t) :
    t.curThread = specPtr (bwv RTb) ∧ t.releaseQueue = [] ∧ t.schedulerAction = .resumeCurThread ∧
      t.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := st}) ∧
      t.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
  obtain ⟨hm, hF⟩ := h
  refine ⟨?_, ?_, ?_, (hm.kh (cesb_rt_ne hF)).trans hF.tcb, (hm.kh cesb_sc_ne_idle).trans hF.sc⟩
  · obtain ⟨o, rfl⟩ := hm; exact hF.base.ct
  · obtain ⟨o, rfl⟩ := hm; exact hF.rq
  · obtain ⟨o, rfl⟩ := hm; exact hF.act

theorem cesb_outs_threadSet {s : State Unit} {p : ObjRef} {tcb : Tcb} {f : Tcb → Tcb} (h : s.kheap p = some (.tcb tcb)) :
    Outs (threadSet f p : NonDet (State Unit) Unit) s {((), {s with kheap := Function.update s.kheap p (some (.tcb (f tcb)))})} := by
  unfold threadSet
  have hg : getTcb p s = some tcb := by simp [getTcb, readObject, h]
  exact Outs.bind1 (Outs.getsThe' s hg) (cesb_outs_setObject h rfl)

theorem cesb_schedulable {s : State Unit} (hst : runnable st' = true)
    (h : s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := st'}))
    (hsc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) (hrq : s.releaseQueue = []) :
    schedulable (specPtr (bwv RTb)) s = true := by
  have e1 : tcbsOf s (specPtr (bwv RTb)) = some {witTcbA WitMsg.copy with tcbState := st'} := by
    simp only [tcbsOf, tcbsOfKh, optMap, h]; rfl
  have e2 : scsOf s (specPtr (bwv SCb)) = some (rootScA wNow sl) := by
    simp only [scsOf, scsOfKh, optMap, hsc]; rfl
  unfold schedulable
  rw [decide_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [optPred, optMapSome, optMap, e1]; exact hst
  · have e3 : (witTcbA WitMsg.copy).tcbSchedContext = some (specPtr (bwv SCb)) := by
      first | rfl | simp [witTcbA, rootTcbA]
    simp only [optPred, optMap, e1, e3]
    rw [e2]
    simp [rootScA, scActive, activeSc]
  · simp [hrq]

theorem cesb_Sm_update {s t : State Unit} (h : CesSm s t) {p : ObjRef} (hp : p ≠ idleScPtr) (x : Option KernelObject) :
    CesSm {s with kheap := Function.update s.kheap p x} {t with kheap := Function.update t.kheap p x} := by
  obtain ⟨o, rfl⟩ := h
  refine ⟨o, ?_⟩
  have e : Function.update (Function.update s.kheap idleScPtr o) p x = Function.update (Function.update s.kheap p x) idleScPtr o :=
    Function.update_comm hp.symm o x s.kheap
  show ({s with kheap := Function.update (Function.update s.kheap idleScPtr o) p x} : State Unit) =
    {s with kheap := Function.update (Function.update s.kheap p x) idleScPtr o}
  rw [e]

theorem cesb_F_state {s : State Unit} (h : CesF IsCn sl st s) (hst : runnable st' = true) :
    CesF IsCn sl st' {s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {witTcbA WitMsg.copy with tcbState := st'}))} := by
  have hne := cesb_rt_ne h
  refine
    { base := ⟨?_, h.base.ct, ?_, ?_⟩
      cs := h.cs, rq := h.rq, act := h.act, rt := h.rt, cons := h.cons
      tcb := ?_, sc := ?_, nb := ?_ }
  · obtain ⟨sc, n, hi⟩ := h.base.idle
    exact ⟨sc, n, by show Function.update _ _ _ _ = _; rw [Function.update_of_ne hne.symm]; exact hi⟩
  · intro p hp
    obtain ⟨sz, cn, hc⟩ := h.base.isCn p hp
    have : p ≠ specPtr (bwv RTb) := fun e => by rw [e, h.tcb] at hc; cases hc
    exact ⟨sz, cn, by show Function.update _ _ _ _ = _; rw [Function.update_of_ne this]; exact hc⟩
  · intro p c x hx o b g e
    by_cases hp : p = specPtr (bwv RTb)
    · subst hp
      have hx' : capIn (some (.tcb {witTcbA WitMsg.copy with tcbState := st'})) c = some x := by
        have := hx
        simp only [Function.update_self] at this
        exact this
      exact h.base.valid _ c x (by rw [h.tcb]; exact hx') o b g e
    · refine h.base.valid p c x ?_ o b g e
      have := hx
      simp only [Function.update_of_ne hp] at this
      exact this
  · show Function.update _ _ _ _ = _; rw [Function.update_self]
  · show Function.update _ _ _ _ = _; rw [Function.update_of_ne sc_ne_rt]; exact h.sc
  · intro p tc hp
    by_cases e : p = specPtr (bwv RTb)
    · subst e
      have hp' : (some (.tcb tc) : Option KernelObject) = some (.tcb {witTcbA WitMsg.copy with tcbState := st'}) := by
        have := hp
        simp only [Function.update_self] at this
        exact this.symm
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hp')
      exact h.nb _ {witTcbA WitMsg.copy with tcbState := st} h.tcb
    · have := hp
      simp only [Function.update_of_ne e] at this
      exact h.nb p tc this

/-- **The root thread's state change** is a frame step (it leaves the root schedulable, so no switch is requested). -/
theorem cesb_setThreadState (hst : runnable st' = true) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st') (fun _ => True)
      (setThreadState (specPtr (bwv RTb)) st' : NonDet (State Unit) Unit) := by
  have key : ∀ {s : State Unit}, s.releaseQueue = [] → s.curThread = specPtr (bwv RTb) →
      s.schedulerAction = .resumeCurThread →
      s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := st}) →
      s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) →
      Outs (setThreadState (specPtr (bwv RTb)) st' : NonDet (State Unit) Unit) s
        {((), {s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {witTcbA WitMsg.copy with tcbState := st'}))})} := by
    intro s hrq hct hact htcb hsc
    unfold setThreadState
    refine Outs.bind1 (cesb_outs_threadSet (f := fun tcb => {tcb with tcbState := st'}) htcb) ?_
    unfold setThreadStateAct
    refine Outs.bind1 (Outs.gets' _ _) ?_
    refine Outs.bind1 (Outs.gets' _ _) ?_
    refine Outs.bind1 (Outs.gets' _ _) ?_
    refine Outs.when_false ?_ _
    have hs : schedulable (specPtr (bwv RTb))
        ({s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {witTcbA WitMsg.copy with tcbState := st'}))} : State Unit) = true := by
      refine cesb_schedulable (sl := sl) hst ?_ ?_ hrq
      · show Function.update _ _ _ _ = _; rw [Function.update_self]
      · show Function.update _ _ _ _ = _; rw [Function.update_of_ne sc_ne_rt]; exact hsc
    rintro ⟨-, -, hh⟩
    exact hh hs
  refine CesAg.ofOuts (a := ()) (f := fun s => {s with kheap := Function.update s.kheap (specPtr (bwv RTb)) (some (.tcb {witTcbA WitMsg.copy with tcbState := st'}))}) (fun s t h => ⟨?_, ?_⟩) (fun s t h => ⟨?_, ?_⟩) trivial
  · exact key h.2.rq h.2.base.ct h.2.act h.2.tcb h.2.sc
  · obtain ⟨c1, c2, c3, c4, c5⟩ := cesb_tf h
    exact key c2 c1 c3 c4 c5
  · exact cesb_Sm_update h.1 (cesb_rt_ne h.2) _
  · exact cesb_F_state h.2 hst


/-! ### `capInsert` in the calculus -/

theorem cesb_getCap_st {s : State Unit} {p : ObjRef} {c : CnodeIndex} {x : Cap × State Unit}
    (h : x ∈ ((getCap (p, c) : NonDet (State Unit) Cap) s).1) : x.2 = s := by
  unfold getCap at h
  obtain ⟨y, hy, h⟩ := h
  have hy' : y ∈ (NonDet.assertOpt (s.kheap p) s).1 := hy
  cases hk : s.kheap p with
  | none => rw [hk] at hy'; cases hy'
  | some ko =>
    rw [hk] at hy'
    have ey : y = (ko, s) := hy'
    subst ey
    cases ko with
    | cnode sz cn =>
      obtain ⟨z, hz, h2⟩ := h
      obtain ⟨hwf, ez⟩ := hz
      subst ez
      obtain ⟨z2, hz2, h3⟩ := h2
      have ez2 : z2 = (cn, s) := hz2
      subst ez2
      have h4 : x ∈ (NonDet.assertOpt (cn c) s).1 := h3
      cases hc : cn c with
      | none => rw [hc] at h4; cases h4
      | some a => rw [hc] at h4; have : x = (a, s) := h4; subst this; rfl
    | tcb t =>
      obtain ⟨z, hz, h2⟩ := h
      have ez : z = (tcbCnodeMap t, s) := hz
      subst ez
      have h3 : x ∈ (NonDet.assertOpt (tcbCnodeMap t c) s).1 := h2
      cases hc : tcbCnodeMap t c with
      | none => rw [hc] at h3; cases h3
      | some a => rw [hc] at h3; have : x = (a, s) := h3; subst this; rfl
    | _ => obtain ⟨z, hz, -⟩ := h; cases hz

theorem cesb_getCap {p : ObjRef} (hp : IsCn p) (c : CnodeIndex) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (CesRC IsCn) (getCap (p, c) : NonDet (State Unit) Cap) :=
  fun s t h x hx y hy => by
    obtain ⟨e, -, hR⟩ := ces_getCap (IsCn := IsCn) (fun s h => h.cn_ne hp) c s t ⟨h.1, h.2.base⟩ x hx y hy
    rw [cesb_getCap_st hx, cesb_getCap_st hy]
    exact ⟨e, h, hR⟩

theorem cesb_wf_update {sz : Nat} {cn : CnodeContents} {c : CnodeIndex} {cap : Cap} (hc : c ∈ dom cn)
    (hw : wellFormedCnodeN sz cn) : wellFormedCnodeN sz (Function.update cn c (some cap)) := by
  unfold wellFormedCnodeN at hw ⊢
  rw [← hw]
  ext x
  simp only [dom, Set.mem_setOf_eq, Function.update_apply]
  by_cases hx : x = c
  · subst hx
    have : cn x ≠ none := hc
    simp [this]
  · simp [hx]

theorem cesb_setCap_mem {s : State Unit} {p : ObjRef} {c : CnodeIndex} {cap : Cap} {sz : Nat} {cn : CnodeContents}
    (h : s.kheap p = some (.cnode sz cn)) {x : Unit × State Unit}
    (hx : x ∈ ((setCap cap (p, c) : NonDet (State Unit) Unit) s).1) :
    wellFormedCnodeN sz cn ∧ x = ((), {s with kheap := Function.update s.kheap p (some (.cnode sz (Function.update cn c (some cap))))}) := by
  unfold setCap at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ (NonDet.assertOpt (s.kheap p) s).1 := hy
  rw [h] at hy'
  have ey : y = (.cnode sz cn, s) := hy'
  subst ey
  dsimp only at hx
  by_cases hc : c ∈ dom cn ∧ wellFormedCnodeN sz cn
  · rw [if_pos hc] at hx
    obtain ⟨z, hz, hx⟩ := hx
    have ez : z = (.cnode sz (Function.update cn c (some cap)), s) := hz
    subst ez
    refine ⟨hc.2, ?_⟩
    exact Set.mem_singleton_iff.1 ((cesb_outs_setObject (o := .cnode sz (Function.update cn c (some cap))) h
      (by simp only [aType, if_pos hc.2, if_pos (cesb_wf_update hc.1 hc.2)]) x).1 hx)
  · exfalso
    rw [if_neg hc] at hx
    obtain ⟨z, hz, -⟩ := hx
    cases hz

theorem cesb_F_cn {s : State Unit} (h : CesF IsCn sl st s) {p : ObjRef} (hp : IsCn p) {c : CnodeIndex} {cap : Cap}
    (hcap : CesRC IsCn cap) {sz : Nat} {cn : CnodeContents} (hk : s.kheap p = some (.cnode sz cn)) (hw : wellFormedCnodeN sz cn) :
    CesF IsCn sl st {s with kheap := Function.update s.kheap p (some (.cnode sz (Function.update cn c (some cap))))} := by
  have hne := h.base.cn_ne hp
  have hRT : specPtr (bwv RTb) ≠ p := fun e => by have := h.tcb; rw [e, hk] at this; cases this
  have hSC : specPtr (bwv SCb) ≠ p := fun e => by have := h.sc; rw [e, hk] at this; cases this
  refine
    { base := ⟨?_, h.base.ct, ?_, ?_⟩
      cs := h.cs, rq := h.rq, act := h.act, rt := h.rt, cons := h.cons
      tcb := ?_, sc := ?_, nb := ?_ }
  · obtain ⟨sc, n, hi⟩ := h.base.idle
    exact ⟨sc, n, by show Function.update _ _ _ _ = _; rw [Function.update_of_ne hne.symm]; exact hi⟩
  · intro q hq
    by_cases e : q = p
    · subst e; exact ⟨sz, _, by show Function.update _ _ _ _ = _; rw [Function.update_self]⟩
    · obtain ⟨sz', cn', hc'⟩ := h.base.isCn q hq
      exact ⟨sz', cn', by show Function.update _ _ _ _ = _; rw [Function.update_of_ne e]; exact hc'⟩
  · intro q c' x hx o b g e
    by_cases hq : q = p
    · subst hq
      have hx' : capIn (some (.cnode sz (Function.update cn c (some cap)))) c' = some x := by
        have := hx
        simp only [Function.update_self] at this
        exact this
      have hx'' : (if wellFormedCnodeN sz (Function.update cn c (some cap)) then Function.update cn c (some cap) c' else none)
          = some x := hx'
      by_cases hw' : wellFormedCnodeN sz (Function.update cn c (some cap))
      · rw [if_pos hw'] at hx''
        rw [Function.update_apply] at hx''
        by_cases hcc : c' = c
        · rw [if_pos hcc] at hx''
          obtain rfl := Option.some.inj hx''
          exact hcap o b g e
        · rw [if_neg hcc] at hx''
          refine h.base.valid q c' x ?_ o b g e
          rw [show capIn (s.kheap q) c' = cn c' by simp only [capIn, hk, if_pos hw]]
          exact hx''
      · rw [if_neg hw'] at hx''; cases hx''
    · refine h.base.valid q c' x ?_ o b g e
      have := hx
      simp only [Function.update_of_ne hq] at this
      exact this
  · show Function.update _ _ _ _ = _; rw [Function.update_of_ne hRT]; exact h.tcb
  · show Function.update _ _ _ _ = _; rw [Function.update_of_ne hSC]; exact h.sc
  · intro q tc hq
    by_cases e : q = p
    · subst e
      have := hq
      simp only [Function.update_self] at this
      cases this
    · have := hq
      simp only [Function.update_of_ne e] at this
      exact h.nb q tc this

theorem cesb_setCap {slot : CslotPtr} {cap : Cap} (hc : CesRC IsCn cap) (hs : IsCn slot.1) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (setCap cap slot : NonDet (State Unit) Unit) := by
  obtain ⟨p, c⟩ := slot
  intro s t h x hx y hy
  obtain ⟨sz, cn, hcn⟩ := h.2.base.isCn p hs
  have hne : p ≠ idleScPtr := h.2.base.cn_ne hs
  have hcn' : t.kheap p = some (.cnode sz cn) := (h.1.kh hne).trans hcn
  obtain ⟨hw, ex⟩ := cesb_setCap_mem hcn hx
  obtain ⟨-, ey⟩ := cesb_setCap_mem hcn' hy
  subst ex; subst ey
  exact ⟨rfl, ⟨cesb_Sm_update h.1 hne _, cesb_F_cn h.2 hs hc hcn hw⟩, trivial⟩

theorem cesb_freeIndex {c : Cap} (hc : CesRC IsCn c) (g : Nat → Nat) : CesRC IsCn (freeIndexUpdate g c) := by
  intro o b g' e
  cases c <;> first | exact hc o b g' e | (simp only [freeIndexUpdate] at e; cases e)

theorem cesb_setUntypedCapAsFull {srcCap newCap : Cap} {src : CslotPtr} (hsrc : CesRC IsCn srcCap) (hs : IsCn src.1) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (setUntypedCapAsFull srcCap newCap src : NonDet (State Unit) Unit) := by
  unfold setUntypedCapAsFull
  split
  · exact cesb_setCap (cesb_freeIndex hsrc _) hs
  · exact CesAg.pureI _ trivial

theorem cesb_F_other {s s' : State Unit} (h : CesF IsCn sl st s) (hk : s'.kheap = s.kheap) (hct : s'.curThread = s.curThread)
    (hcs : s'.curSc = s.curSc) (hrq : s'.releaseQueue = s.releaseQueue) (hact : s'.schedulerAction = s.schedulerAction)
    (hrt : s'.reprogramTimer = s.reprogramTimer) (hcons : s'.consumedTime = s.consumedTime) : CesF IsCn sl st s' := by
  refine
    { base := ⟨?_, hct.trans h.base.ct, ?_, ?_⟩
      cs := hcs.trans h.cs, rq := hrq.trans h.rq, act := hact.trans h.act, rt := hrt.trans h.rt, cons := hcons.trans h.cons
      tcb := hk ▸ h.tcb, sc := hk ▸ h.sc, nb := fun p tc hp => h.nb p tc (hk ▸ hp) }
  · rw [hk]; exact h.base.idle
  · rw [hk]; exact h.base.isCn
  · rw [hk]; exact h.base.valid

theorem cesb_getPut {Q Q' : State Unit → State Unit → Prop} {f : State Unit → State Unit} (hf : ∀ s t, Q s t → Q' (f s) (f t)) :
    CesAg Q Q' (fun _ => True) (NonDet.bind NonDet.get (fun s => NonDet.put (f s)) : NonDet (State Unit) Unit) := by
  intro s t h x hx y hy
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  have ea : a = (s, s) := ha
  have eb : b = (t, t) := hb
  subst ea; subst eb
  have ex : x = ((), f s) := hx
  have ey : y = ((), f t) := hy
  subst ex; subst ey
  exact ⟨rfl, hf s t h, trivial⟩

theorem cesb_Q_cdt {s t : State Unit} (h : CesQF IsCn sl st s t) (V : Cdt) :
    CesQF IsCn sl st {s with cdt := V} {t with cdt := V} := by
  obtain ⟨o, rfl⟩ := h.1
  exact ⟨⟨o, rfl⟩, cesb_F_other h.2 rfl rfl rfl rfl rfl rfl rfl⟩

theorem cesb_Q_orig {s t : State Unit} (h : CesQF IsCn sl st s t) (V : CslotPtr → Bool) :
    CesQF IsCn sl st {s with isOriginalCap := V} {t with isOriginalCap := V} := by
  obtain ⟨o, rfl⟩ := h.1
  exact ⟨⟨o, rfl⟩, cesb_F_other h.2 rfl rfl rfl rfl rfl rfl rfl⟩

theorem cesb_gets {α : Type} (g : State Unit → α) (hg : ∀ s o, g {s with kheap := o} = g s) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (NonDet.gets g : NonDet (State Unit) α) :=
  CesAg.gets (fun s t h => by obtain ⟨o, rfl⟩ := h.1; exact (hg s _).symm) (fun _ _ h => h) (fun _ _ _ => trivial)

theorem cesb_updateCdt (f : Cdt → Cdt) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (updateCdt f : NonDet (State Unit) Unit) := by
  unfold updateCdt setCdt
  refine CesAg.bindI (R := fun _ => True) (cesb_gets (fun s : State Unit => s.cdt) (fun _ _ => rfl)) fun t _ => ?_
  exact cesb_getPut (fun s t' h => cesb_Q_cdt h _)

theorem cesb_setOriginal (slot : CslotPtr) (v : Bool) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (setOriginal slot v : NonDet (State Unit) Unit) := by
  unfold setOriginal
  refine CesAg.bindI (R := fun _ => True) (cesb_gets (fun s : State Unit => s.isOriginalCap) (fun _ _ => rfl)) fun r _ => ?_
  exact CesAg.modify (fun s t h => cesb_Q_orig h _) trivial

theorem cesb_doExt (eop : DetExtMonad Unit) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (doExtendedOp eop : NonDet (State Unit) Unit) :=
  CesAg.ofOuts (f := fun s => s) (fun s t _ => ⟨ces_doExt_unit eop s, ces_doExt_unit eop t⟩) (fun _ _ h => h) trivial

/-- **`capInsert` into `IsCn` slots with a `CesRC` cap** is a frame step: the two runs agree. -/
theorem cesb_capInsert {c : Cap} {src dst : CslotPtr} (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) :
    CesAg (CesQF IsCn sl st) (CesQF IsCn sl st) (fun _ => True) (capInsert c src dst : NonDet (State Unit) Unit) := by
  unfold capInsert
  refine CesAg.bindI (R := CesRC IsCn) (cesb_getCap hs _) fun srcCap hsc => ?_
  refine CesAg.bindI (R := fun _ => True) (CesAg.pureI _ trivial) fun destOriginal _ => ?_
  refine CesAg.bindI (R := fun _ => True) (CesAg.monoR (cesb_getCap hd _) (fun _ _ => trivial)) fun oldCap _ => ?_
  refine CesAg.bindI (R := fun _ => True) (CesAg.assertI _ trivial) fun _ _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_setUntypedCapAsFull hsc hs) fun _ _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_setCap hc hd) fun _ _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_gets (fun s : State Unit => s.isOriginalCap) (fun _ _ => rfl)) fun isOriginal _ => ?_
  refine CesAg.bindI (R := fun _ => True) (CesAg.pureI _ trivial) fun srcParent _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_gets (fun s : State Unit => s.cdt src) (fun _ _ => rfl)) fun srcP _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_gets (fun s : State Unit => s.cdt dst) (fun _ _ => rfl)) fun destP _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_updateCdt _) fun _ _ => ?_
  refine CesAg.bindI (R := fun _ => True) (cesb_doExt _) fun _ _ => ?_
  exact cesb_setOriginal _ _

/-! ### The epilogue, the perform and the whole `finSpecA` -/

theorem CesAgE.bindOk {σ ε α β : Type} {Q Q' Q'' : σ → σ → Prop} {R : α → Prop} {R' : β → Prop} {m : NonDetE σ ε α}
    {f : α → NonDetE σ ε β} (hm : CesAgE Q Q' R m) (hok : ∀ s, ∀ x ∈ (ExceptT.run m s).1, ∃ a, x.1 = .ok a)
    (hf : ∀ a, R a → CesAgE Q' Q'' R' (f a)) : CesAgE Q Q'' R' (m >>= f) := by
  unfold CesAgE at hm ⊢
  rw [ExceptT.run_bind]
  intro s t h x hx y hy
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  obtain ⟨e, h2, hRa⟩ := hm s t h a ha b hb
  obtain ⟨c, hc⟩ := hok s a ha
  rw [← e] at hy
  rw [hc] at hx hy
  exact hf c (hRa c hc) a.2 b.2 h2 x hx y hy

theorem cesb_epi (reply : List Data) :
    CesAg (CesQF IsCn sl .restart) (CesQF IsCn sl .running) (fun _ => True)
      (epiSpecA false (specPtr (bwv RTb)) reply : NonDet (State Unit) Unit) := by
  unfold epiSpecA
  have hg : ∀ {s : State Unit}, s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := .restart}) →
      Outs (getThreadState (specPtr (bwv RTb)) : NonDet (State Unit) ThreadState) s {(.restart, s)} := by
    intro s h
    unfold getThreadState threadGet
    have hg : getTcb (specPtr (bwv RTb)) s = some {witTcbA WitMsg.copy with tcbState := .restart} := by
      simp [getTcb, readObject, h]
    exact Outs.bind1 (Outs.getsThe' s hg) (Outs.pure' _ _)
  refine CesAg.bind (R := fun st => st = .restart) (Q' := CesQF IsCn sl .restart)
    (CesAg.ofOuts (f := fun s => s) (fun s t h => ⟨hg h.2.tcb, hg (cesb_tf h).2.2.2.1⟩) (fun _ _ h => h) rfl) fun st hst => ?_
  subst hst
  show CesAg _ _ _ (NonDet.bind (NonDet.when (false = true) (Fl4SpecA64.replyFromKernel (specPtr (bwv RTb)) (0, reply)))
    fun _ => setThreadState (specPtr (bwv RTb)) .running)
  refine CesAg.bind (R := fun _ => True) (Q' := CesQF IsCn sl .restart) ?_ fun _ _ => cesb_setThreadState (by decide)
  unfold NonDet.when
  rw [if_neg (by decide)]
  exact CesAg.pureI _ trivial

theorem cesb_liftE_ok {ε α : Type} (m : NonDet (State Unit) α) :
    ∀ s, ∀ x ∈ (ExceptT.run (NonDetE.liftE m : NonDetE (State Unit) ε α) s).1, ∃ a, x.1 = .ok a := by
  intro s x hx
  obtain ⟨y, -, ex⟩ := ces_liftE_mem hx
  exact ⟨y.1, by rw [ex]⟩

theorem cesb_perform_eq (blocking donate : Bool) (c : Cap) (src dst : CslotPtr) :
    (fl4PerformInvocation blocking false donate (.invokeCNode (.insertCall c src dst)) : PMonad Unit (List Data)) =
      (NonDetE.liftE (capInsert c src dst) >>= fun _ => NonDetE.returnOk []) := rfl

theorem cesb_perform_ok (blocking donate : Bool) (c : Cap) (src dst : CslotPtr) :
    ∀ s, ∀ x ∈ (ExceptT.run (fl4PerformInvocation blocking false donate (.invokeCNode (.insertCall c src dst)) :
      PMonad Unit (List Data)) s).1, ∃ a, x.1 = .ok a := by
  intro s x hx
  rw [cesb_perform_eq, ExceptT.run_bind] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨z, -, ez⟩ := ces_liftE_mem hy
  rw [ez] at hx
  have hx' : x ∈ ((ExceptT.run (NonDetE.returnOk [] : NonDetE (State Unit) Unit (List Data))) z.2).1 := hx
  have : x = (.ok [], z.2) := hx'
  exact ⟨[], by rw [this]⟩

theorem cesb_perform (blocking donate : Bool) {c : Cap} {src dst : CslotPtr} (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) :
    CesAgE (CesQF IsCn sl .restart) (CesQF IsCn sl .restart) (fun _ => True)
      (fl4PerformInvocation blocking false donate (.invokeCNode (.insertCall c src dst)) : PMonad Unit (List Data)) := by
  rw [cesb_perform_eq]
  exact CesAgE.bind (R := fun _ => True) (CesAgE.lift (cesb_capInsert hc hs hd)) (fun _ _ h => h)
    fun _ _ => CesAgE.pure _ (fun _ _ h => h) trivial

/-- **The perform and epilogue of a CNode Copy** (`finSpecA` at a non-calling invocation): the two runs agree and end `CesQF running`. -/
theorem cesb_fin (blocking donate : Bool) {c : Cap} {src dst : CslotPtr} (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) :
    CesAgE (CesQF IsCn sl .running) (CesQF IsCn sl .running) (fun _ => True)
      (finSpecA blocking false donate (specPtr (bwv RTb)) (.invokeCNode (.insertCall c src dst))) := by
  unfold finSpecA
  refine CesAgE.bindOk (R := fun _ => True) (Q' := CesQF IsCn sl .restart)
    (CesAgE.lift (cesb_setThreadState (by decide))) (cesb_liftE_ok _) fun _ _ => ?_
  refine CesAgE.bindOk (R := fun _ => True) (Q' := CesQF IsCn sl .restart)
    (cesb_perform blocking donate hc hs hd) (cesb_perform_ok blocking donate c src dst) fun reply _ => ?_
  exact CesAgE.lift (cesb_epi reply)


/-- **`fl4HandleInvocationR` of a non-calling CNode Copy**, folded (`fl4HandleInvocationR_piecesA`, `syscall_okA`): from `CesQF running`
states whose message info, front end and decode have the explicit outcomes `hm`, `hf`, `hd` (the same in both runs: values the P3 witness fixes,
equal by `CesAg` of the pieces), the two runs agree and end `CesQF running`. -/
theorem cesb_handle (rep blocking donate : Bool) (cptr : CapRef) {mi : MessageInfo}
    {tup : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef} {c : Cap} {src dst : CslotPtr}
    (hc : CesRC IsCn c) (hs : IsCn src.1) (hd : IsCn dst.1) {τ₁ τ₂ : State Unit} (h : CesQF IsCn sl .running τ₁ τ₂)
    (hm₁ : getMessageInfo (Z := Unit) (specPtr (bwv RTb)) τ₁ = ({(mi, τ₁)}, False))
    (hm₂ : getMessageInfo (Z := Unit) (specPtr (bwv RTb)) τ₂ = ({(mi, τ₂)}, False))
    (hf₁ : (frontSpecA (specPtr (bwv RTb)) cptr mi).run τ₁ = ({(.ok tup, τ₁)}, False))
    (hf₂ : (frontSpecA (specPtr (bwv RTb)) cptr mi).run τ₂ = ({(.ok tup, τ₂)}, False))
    (hd₁ : (decSpecA false (specPtr (bwv RTb)) cptr mi tup).run τ₁ = ({(.ok (.invokeCNode (.insertCall c src dst)), τ₁)}, False))
    (hd₂ : (decSpecA false (specPtr (bwv RTb)) cptr mi tup).run τ₂ = ({(.ok (.invokeCNode (.insertCall c src dst)), τ₂)}, False)) :
    ∀ x ∈ ((fl4HandleInvocationR (Z := Unit) rep false blocking donate false cptr).run τ₁).1,
      ∀ y ∈ ((fl4HandleInvocationR (Z := Unit) rep false blocking donate false cptr).run τ₂).1,
      x.1 = y.1 ∧ CesQF IsCn sl .running x.2 y.2 := by
  intro x hx y hy
  have gc : ∀ τ : State Unit, τ.curThread = specPtr (bwv RTb) →
      (NonDet.gets fun s : State Unit => s.curThread) τ = ({(specPtr (bwv RTb), τ)}, False) := fun τ e => by
    show ({(τ.curThread, τ)}, False) = _
    rw [e]
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA (gc τ₁ h.2.base.ct))] at hx
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA (gc τ₂ (cesb_tf h).1))] at hy
  unfold withoutPreemption at hx hy
  rw [run_bind_okA (run_liftEA hm₁), syscall_okA hf₁ hd₁] at hx
  rw [run_bind_okA (run_liftEA hm₂), syscall_okA hf₂ hd₂] at hy
  obtain ⟨e, hq, -⟩ := cesb_fin (sl := sl) blocking donate hc hs hd τ₁ τ₂ h x hx y hy
  exact ⟨e, hq⟩

end

end

end Fl4ProofsA64.P4
