/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S3-wit, `ConfWitInvSc`**: concrete witnesses of `invokeSchedContext` (`consumed`, `yieldTo`).

Two threads of the subject: `1` (current, context `7`) and `2` (context `9`, the one yielded to); the two runs differ only in the hidden notification `3`. `b` = a yield-from is pending on
`9`. `PolicyWfNI wAagS` and `PasRefined` hold. `yieldTo_witness` runs both `b`: `YtAll`'s left disjunct (no pending yield-from) and its right one (`YfPre`, and `YtPre` of `cyS`). No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitSched
import Fl4ProofsA64.P4.ConfInvScYield2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
def y1 (b : Bool) : Tcb := { tLo with tcbYieldTo := if b then some 9 else none }
def y2 : Tcb := { tLo with tcbSchedContext := some 9 }
def y9 (b : Bool) : SchedContext := { scT with scTcb := some 2, scYieldFrom := if b then some 1 else none }
def yB (b : Bool) : State DetExt :=
  { s0 with releaseQueue := [], reprogramTimer := false, kheap := fun p => if p = 1 then some (.tcb (y1 b)) else if p = 2 then some (.tcb y2)
                else if p = 7 then some (.schedContext scT 0) else if p = 9 then some (.schedContext (y9 b) 0) else none }
def yS (b : Bool) (o : Notification) : State DetExt := updK (yB b) 3 (.notification o)
theorem yS_k1 (b : Bool) (o : Notification) : (yS b o).kheap 1 = some (.tcb (y1 b)) := by simp [yS, yB, updK_kheap]
theorem yS_k2 (b : Bool) (o : Notification) : (yS b o).kheap 2 = some (.tcb y2) := by simp [yS, yB, updK_kheap]
theorem yS_k7 (b : Bool) (o : Notification) : (yS b o).kheap 7 = some (.schedContext scT 0) := by simp [yS, yB, updK_kheap]
theorem yS_k9 (b : Bool) (o : Notification) : (yS b o).kheap 9 = some (.schedContext (y9 b) 0) := by simp [yS, yB, updK_kheap]
theorem y_lo {p : ObjRef} (h : p = 1 ∨ p = 2 ∨ p = 7 ∨ p = 9) : wAagS.objAbs p = ExL.lo := by
  show (if p = 3 ∨ p = 8 ∨ p = idleThreadPtr ∨ p = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
  exact if_neg (by rcases h with rfl | rfl | rfl | rfl <;> decide)
theorem y_read {p : ObjRef} (h : p = 1 ∨ p = 2 ∨ p = 7 ∨ p = 9) : wAagS.canRead p := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs p)
  rw [y_lo h]
  exact SubjectReads.lrefl
theorem y_pair (b : Bool) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (yS b o) (yS b o') ∧ AffectsEquiv wAagS ExL.lo (yS b o) (yS b o') ∧ yS b o ≠ yS b o' :=
  ⟨(ReadsEquiv.refl wAagS (yB b)).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3,
    (AffectsEquiv.refl wAagS ExL.lo (yB b)).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this)),
    fun h => hne (by
      have := congrArg (fun σ : State DetExt => σ.kheap 3) h
      simp [yS, updK_kheap] at this
      exact this)⟩

/-! ### `PasRefined` -/
theorem y_obj {b : Bool} {o : Notification} {p : ObjRef} {ko : KernelObject} (hk : (yS b o).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb (y1 b)) ∨ (p = 2 ∧ ko = .tcb y2) ∨ (p = 3 ∧ ko = .notification o) ∨ (p = 7 ∧ ko = .schedContext scT 0) ∨
      (p = 9 ∧ ko = .schedContext (y9 b) 0) := by
  simp only [yS, yB, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all
theorem y_tcb {b : Bool} {o : Notification} {p : ObjRef} {x : Tcb} (hk : (yS b o).kheap p = some (.tcb x)) : (p = 1 ∧ x = y1 b) ∨ (p = 2 ∧ x = y2) := by
  rcases y_obj hk with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl⟩]
theorem y_caps {b : Bool} {o : Notification} {sl : CslotPtr} {c : Cap} (h : capsOfState (yS b o) sl = some c) : c = .nullCap := by
  unfold capsOfState at h
  rcases hk : (yS b o).kheap sl.1 with _ | ko
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases y_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    iterate 2
      · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
        split_ifs at h <;> simp_all [y1, y2, tLo, tcbF, defaultTcb, ExtTcb.default]
    all_goals simp [capOf] at h
theorem y_objs {b : Bool} {o : Notification} (ho : o.ntfnSc = none) {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (yS b o) x a y) :
    (x = 1 ∨ x = 2 ∨ x = 7 ∨ x = 9) ∧ (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) := by
  have tc : ∀ t (z : Tcb), tcbOf (yS b o) t = some z → (t = 1 ∧ z = y1 b) ∨ (t = 2 ∧ z = y2) := fun t z hz => y_tcb (kheap_of_tcbOf hz)
  have na : ∀ {p : ObjRef} {ko : KernelObject}, (yS b o).kheap p = some ko → (∀ z, ko ≠ .archObj z) ∧ (∀ z, ko ≠ .reply z) := fun hk => by
    rcases y_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have cdn : ∀ sl sl', (yS b o).cdt sl' ≠ some sl := fun sl sl' hc => by
    have e : (yS b o).cdt sl' = none := rfl
    rw [e] at hc; cases hc
  rcases h with ⟨ptr, cap, oref, a, h1, h2, -⟩ | ⟨ptr, cap, oref, h1, h2⟩ | ⟨oref, oref', st, a, h1, h2⟩ | ⟨oref, oref', a, ⟨z, hz, hb⟩, -⟩ | ⟨sl, sl', hc⟩ |
    ⟨sl, sl', hc⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨t, v, ⟨z, hz, hv⟩⟩ | ⟨v, t, ⟨vc, hk, -⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩ | ⟨t, sc, ⟨z, hz, hs⟩⟩ |
    ⟨n, sc, ⟨z, hk, hs⟩⟩ | ⟨ptr, r, t, a, ⟨r', hc, -⟩⟩ | ⟨sc, r, ⟨z, n, hk, hr⟩⟩ | ⟨r, t, ⟨z, hk, -⟩⟩ | ⟨p, p', a, ⟨sh, ko, -, hk, he⟩⟩ | ⟨sc, t, ⟨z, n, hk, hs⟩⟩
  · rw [y_caps h1] at h2; simp [objRefsAc, objRefs] at h2
  · rw [y_caps h1] at h2; simp [untypedRange] at h2
  · unfold tcbStates at h1
    rcases hq : tcbOf (yS b o) x with _ | z
    · simp [hq] at h1
    · obtain rfl : z.tcbState = st := by simpa [hq] using h1
      rcases tc _ _ hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [tcbStToAuth, y1, y2, tLo, tcbF, defaultTcb] at h2
  · rcases tc _ _ hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [y1, y2, tLo, tcbF, defaultTcb] at hb
  · exact absurd hc (cdn _ _)
  · exact absurd hc (cdn _ _)
  · rcases tc _ _ hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [y1, y2, tLo, tcbF, defaultTcb, defaultArchTcb] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases tc _ _ hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [y1, y2, tLo, tcbF, defaultTcb, ExtTcb.default] at hv
  · exact absurd rfl ((na hk).1 _)
  · rcases y_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> cases e <;> simp [scT, y9] at hs <;> subst hs <;> simp [h]
  · rcases tc _ _ hz with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [y1, y2, tLo, tcbF, defaultTcb] at hs <;> subst hs <;> simp [h]
  · rcases y_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    rw [ho] at hs; cases hs
  · have := y_caps hc; cases this
  · rcases y_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e <;> simp [scT, y9] at hr
  · exact absurd rfl ((na hk).2 _)
  · rcases y_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [VsEdge, PoolEnt, PteIn] at he
  · rcases y_obj hk with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> cases e <;> cases b <;> simp [scT, y9] at hs <;> subst hs <;> simp [h]

theorem y_refined (b : Bool) (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (yS b o) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, y_lo (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = wAagS.irqAbs i; simp [wAagS, wAag]; decide
  domMap p t hk := by
    have : wAagS.objAbs p = ExL.lo ∧ t.tcbDomain = loD := by
      rcases y_tcb (b := b) (o := o) hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨y_lo (Or.inl rfl), rfl⟩, ⟨y_lo (Or.inr (Or.inl rfl)), rfl⟩]
    rw [this.1, this.2]
    show ExL.lo ∈ wAagS.domainAbs loD
    simp [wAagS, lo_ne_hi]
  objs x a y h := by
    obtain ⟨hx, hy⟩ := y_objs ho h
    rw [y_lo hx, y_lo hy]
    show (ExL.lo, a, ExL.lo) ∈ gD
    rfl
  asids l a l' h := by
    rcases h with ⟨ptr, a, asid, h1, -⟩ | ⟨asid, pp, h1, -⟩ | ⟨asid, pp, root, h1, -⟩
    · have := y_caps h1; cases this
    all_goals cases h1
  irqs l a l' h := by
    rcases h with ⟨ptr, cap, irq, h1, h2⟩
    rw [y_caps h1] at h2; simp [capIrqsControlled] at h2
  replyCapLabel sl r rr h := by have := y_caps h; cases this
  recvReplyLabel t x ep r pl hk hs := by
    rcases y_tcb (b := b) (o := o) hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hs
  replyGrantLabel sl r rr h _ := by have := y_caps h; cases this

/-! ### The calls -/
theorem consumed_witness (o o' : Notification) (hne : o ≠ o') : ∃ x y : List Data × State DetExt,
    x ∈ ((invokeSchedContext (.invokeSchedContextConsumed 7) : SMonad DetExt (List Data)) (yS false o)).1 ∧
    y ∈ ((invokeSchedContext (.invokeSchedContextConsumed 7) : SMonad DetExt (List Data)) (yS false o')).1 ∧
    x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have ex : ∀ o, ∃ x : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextConsumed 7) : SMonad DetExt (List Data)) (yS false o)).1 ∧
      x.2.kheap 3 = some (.notification o) := fun o => by
    refine ⟨(wordsFromTime (consV scT).1, updK (yS false o) 7 (.schedContext (scConsumedUpdate (fun _ => (consV scT).2) scT) 0)), ?_, by simp [yS, updK_kheap, Function.update_apply]⟩
    show _ ∈ ((returnConsumed 7 : SMonad DetExt (List Data)) (yS false o)).1
    rw [returnConsumed_eq (yS_k7 false o)]; rfl
  obtain ⟨x, hx, kx⟩ := ex o
  obtain ⟨y, hy, ky⟩ := ex o'
  have h7 : wAagS.canRead 7 := y_read (Or.inr (Or.inr (Or.inl rfl)))
  have r := invokeSchedContext_rr3 wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (.invokeSchedContextConsumed 7)
    ⟨h7, scT, 0, yS_k7 false o⟩ ⟨h7, scT, 0, yS_k7 false o'⟩ hx hy
  exact ⟨x, y, hx, hy, r.1, r.2.1, r.2.2, fun h => hne (by rw [h, ky] at kx; cases kx; rfl)⟩

/-- A state with thread `1` current, the context `9` bound to the ready thread `2`. -/
structure YSt (σ : State DetExt) (c : SchedContext) (x : Tcb) : Prop where
  k9 : σ.kheap 9 = some (.schedContext c 0)
  k2 : σ.kheap 2 = some (.tcb y2)
  k1 : σ.kheap 1 = some (.tcb x)
  tcb : c.scTcb = some 2
  rf : c.scRefills = scT.scRefills
  mx : c.scRefillMax = scT.scRefillMax
  cur : σ.curThread = 1
  time : σ.curTime = 10
  rq : σ.releaseQueue = []
  act : σ.schedulerAction = .resumeCurThread
  prio : x.tcbPriority = y2.tcbPriority

theorem y_suff {c : SchedContext} (h : c.scRefills = scT.scRefills) : refillSufficient 0 (refillHd c) = true := by
  unfold refillHd; rw [h]; exact (refill_scW 1 0).2
theorem y_ytPre {σ : State DetExt} {c : SchedContext} {x : Tcb} (h : YSt σ c x) : YtPre wAagS 9 σ :=
  ⟨c, 0, 2, y2, x, h.k9, h.tcb, h.k2, h.cur ▸ h.k1, y_read (Or.inr (Or.inl rfl)),
    fun p e => (Option.some.inj e : (9 : ObjRef) = p) ▸ y_read (Or.inr (Or.inr (Or.inr rfl))), h.cur ▸ y_read (Or.inl rfl), by rw [h.cur]; decide,
    (fun p e => by rw [h.act] at e; cases e), by rw [h.rf]; simp [scT], by unfold refillHd; rw [h.rf, h.time]; decide, y_suff h.rf⟩

theorem y_rest {σ : State DetExt} {c : SchedContext} {x : Tcb} (h : YSt σ c x) :
    ytRest 9 σ = ({([], ytStep σ 9 2 1 c 0 y2 x)}, False) ∧ (ytStep σ 9 2 1 c 0 y2 x).kheap 3 = σ.kheap 3 := by
  have hS : schedulable 2 σ = true := by
    unfold schedulable; refine decide_eq_true ?_
    simp only [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf]
    rw [h.k2]; dsimp only; rw [show y2.tcbSchedContext = some 9 from rfl]; dsimp only; rw [h.k9]; dsimp only
    exact ⟨rfl, by unfold scActive; rw [h.mx]; decide, by rw [h.rq]; exact List.not_mem_nil⟩
  have hr : c.scRefills ≠ [] := by rw [h.rf]; simp [scT]
  refine ⟨?_, ?_⟩
  · unfold ytRest
    rw [nd_bind_one (ytResume_nop h.k9 h.tcb h.k2 hr (by unfold refillHd; rw [h.rf, h.time]; decide) (y_suff h.rf)),
      nd_bind_one (ytIn_eq h.k9 h.tcb h.k2 (h.cur ▸ h.k1) h.cur (by decide) (fun p e => by rw [h.act] at e; cases e))]
    unfold ytInOut
    rw [if_pos hS, if_neg (show ¬ y2.tcbPriority < x.tcbPriority by rw [h.prio]; exact BitVec.lt_irrefl _)]
    rfl
  · show (updK (updK σ 1 (.tcb (tcbYieldToUpdate (fun _ => some 9) x))) 9 (.schedContext (scYieldFromUpdate (fun _ => some 1) c) 0)).kheap 3 = _
    rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_of_ne (by decide)]

theorem y_st (o : Notification) : YSt (yS false o) (y9 false) (y1 false) :=
  ⟨yS_k9 _ o, yS_k2 _ o, yS_k1 _ o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state after `completeYieldTo 1` in the pending run. -/
def yC (o : Notification) : State DetExt := cyS (yS true o) 9 1 (y9 true) 0 (y1 true)

theorem y_stC (o : Notification) : YSt (yC o) (scYieldFromUpdate (fun _ => none) (cyC (y9 true)))
    (tcbYieldToUpdate (fun _ => none) (cyX (y1 true) (wordsFromTime (consV (y9 true)).1))) ∧ (yC o).kheap 3 = some (.notification o) := by
  have k : ∀ p : ObjRef, p ≠ 1 → p ≠ 9 → (yC o).kheap p = (yS true o).kheap p := fun p h1 h9 => by
    simp only [yC, cyS, cyR, rfkS, mrStateD, setUmD, updK, Function.update_apply]
    split_ifs <;> first | rfl | exact absurd (by assumption) h1 | exact absurd (by assumption) h9
  refine ⟨⟨?_, (k 2 (by decide) (by decide)).trans (yS_k2 _ o), ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, (k 3 (by decide) (by decide)).trans (by simp [yS, updK_kheap])⟩
  · unfold yC cyS; rw [updK_kheap, Function.update_of_ne (by decide), updK_kheap, Function.update_self]
  · unfold yC cyS; rw [updK_kheap, Function.update_self]

/-- **`yieldTo`, both branches**: `YtAll` holds in both runs, both have the outcome, the results are related and the states differ. -/
theorem yieldTo_witness (b : Bool) (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (yS b o) ∧ PasRefined wAagS (yS b o') ∧ YtAll wAagS 9 (yS b o) ∧ YtAll wAagS 9 (yS b o') ∧
    ∃ x y : List Data × State DetExt, x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo 9) : SMonad DetExt (List Data)) (yS b o)).1 ∧
      y ∈ ((invokeSchedContext (.invokeSchedContextYieldTo 9) : SMonad DetExt (List Data)) (yS b o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have hal : ∀ p, ipcBufOfA true (y1 true) = some p → ∀ q ∈ mrPairs (wordsFromTime (consV (y9 true)).1),
      (bufAddr p q.1).toNat % 8 = 0 ∧ ∀ o, inUserFrame (bufAddr p q.1) (yS true o) := fun p e => by
    simp [ipcBufOfA, y1, tLo, tcbF, defaultTcb] at e
  have run : ∀ o, YtAll wAagS 9 (yS b o) ∧ ∃ x : List Data × State DetExt,
      x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo 9) : SMonad DetExt (List Data)) (yS b o)).1 ∧ x.2.kheap 3 = some (.notification o) := fun o => by
    have k3 : (yS b o).kheap 3 = some (.notification o) := by simp [yS, updK_kheap]
    cases b
    · have hn : YtNone 9 (yS false o) := fun c m h => by rw [yS_k9] at h; cases h; rfl
      have r := y_rest (y_st o)
      refine ⟨Or.inl ⟨hn, y_ytPre (y_st o)⟩, ([], _), ?_, r.2.trans k3⟩
      rw [yieldTo_none_eq ⟨_, _, yS_k9 _ o⟩ hn, r.1]; rfl
    · have r := y_rest (y_stC o).1
      refine ⟨Or.inr ⟨1, y_lo (Or.inl rfl), ⟨_, _, _, yS_k9 _ o, rfl, yS_k1 _ o, rfl, fun p e q hq => ⟨(hal p e q hq).1, (hal p e q hq).2 o⟩⟩,
        fun c m x h9 h1 => ?_⟩, ([], _), ?_, r.2.trans (y_stC o).2⟩
      · rw [yS_k9] at h9; rw [yS_k1] at h1; cases h9; cases h1; exact y_ytPre (y_stC o).1
      · rw [yieldTo_some_eq (yS_k9 _ o) rfl (yS_k1 _ o) rfl (fun p e q hq => ⟨(hal p e q hq).1, (hal p e q hq).2 o⟩)]
        show _ ∈ (ytRest 9 (yC o)).1
        rw [r.1]; rfl
  obtain ⟨a, x, hx, kx⟩ := run o
  obtain ⟨a', y, hy, ky⟩ := run o'
  have r := invokeSchedContextYieldTo_full_rr wAagS ExL.lo (y_pair b o o' hne).1 (y_pair b o o' hne).2.1 (y_read (Or.inr (Or.inr (Or.inr rfl)))) a a' hx hy
  exact ⟨wAagS_wfNI, y_refined b o ho, y_refined b o' ho', a, a', x, y, hx, hy, r.1, r.2.1, r.2.2, fun h => hne (by rw [h, ky] at kx; cases kx; rfl)⟩
end
end Fl4ProofsA64.P4
