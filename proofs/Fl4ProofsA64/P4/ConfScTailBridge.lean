/-
P4 (DESIGN.md §9), confidentiality **C9-SC, `ConfScTailBridge`**: `TailPre` of the state after the prefix and refill stages of `invokeSchedControlConfigureFlags` follows from the entry state.

`cfgMid`: those stages change only the context's object (keeping its bound thread), and at most remove the bound thread from the release queue. So `tailPre_of_entry` derives `TailPre`, and
`invokeSchedControl_rr_entry` has single-state premises on the two entry states only (`TailEntry`, which also gives `CfgPre`). `OnlyBoundSc` ([P], the inverse of `scTcb`: no other thread points at the context)
is what keeps `RelSorted`. `tail_bridge_witness` instantiates it on `yS false` (`ConfWitScCtl2`). No [J]/[W], no `∀ σ` hook.
-/
import Fl4ProofsA64.P4.ConfInvScCtl2
import Fl4ProofsA64.P4.AcSched3
import Fl4ProofsA64.P4.ConfWitScCtl2
import Fl4ProofsA64.P4.ConfWitScMore

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
variable {L : Type}

/-- Only the thread `o` (if any) has the context `p`. -/
def OnlyBoundSc (p : ObjRef) (o : Option ObjRef) (σ : State DetExt) : Prop :=
  ∀ y x, σ.kheap y = some (.tcb x) → x.tcbSchedContext = some p → o = some y

/-- What `invokeSchedControlConfigureFlags` needs of its entry state. -/
def TailEntry (aag : PASA L) (l : L) (p : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c n, σ.kheap p = some (.schedContext c n) ∧
    (∀ tp, c.scTcb = some tp → aag.canRead tp ∧ ∃ x, σ.kheap tp = some (.tcb x) ∧ ∀ q, x.tcbSchedContext = some q → aag.canRead q) ∧
    OnlyBoundSc p c.scTcb σ ∧ RelSorted σ ∧ SchedRead aag l σ ∧ SwOk aag σ ∧
    ∀ q x r, σ.schedulerAction = .switchThread q → σ.kheap q = some (.tcb x) → x.tcbSchedContext = some r → aag.canRead r

theorem cfgSc_scTcb (c sc : SchedContext) (ct : Time) (run : Bool) (b per : Ticks) (mr : Nat) : (cfgSc c ct sc run b per mr).scTcb = c.scTcb := by
  unfold cfgSc newF updRF tailF
  split_ifs <;> rfl

/-- The prefix alone. -/
theorem cfgPre_shape {s : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hs : s.kheap p = some (.schedContext c n))
    (htp : ∀ tp, c.scTcb = some tp → ∃ x, s.kheap tp = some (.tcb x)) {x : Unit × State DetExt} (hx : x ∈ (cfgPre p c s).1) :
    ∃ c', c'.scTcb = c.scTcb ∧ x.2.kheap = Function.update s.kheap p (some (.schedContext c' n)) ∧ x.2.releaseQueue.Sublist s.releaseQueue ∧
      (∀ tp, c.scTcb = some tp → tp ∉ x.2.releaseQueue) ∧ x.2.schedulerAction = s.schedulerAction := by
  have self : s.kheap = Function.update s.kheap p (some (.schedContext c n)) := by rw [← hs, Function.update_eq_self]
  unfold cfgPre NonDet.when at hx
  cases hc : c.scTcb with
  | none =>
    rw [hc, if_neg (fun h => h rfl)] at hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨c, hc, self, List.Sublist.refl _, fun _ e => (by cases e), rfl⟩
  | some tp =>
    obtain ⟨xt, hk⟩ := htp tp hc
    rw [hc, if_pos (Option.some_ne_none tp), nd_bind_one (show NonDet.assertOpt (some tp) s = ({(tp, s)}, False) from rfl), nd_bind_one (tcbReleaseRemove_eq _ tp)] at hx
    rw [nd_bind_one (tcbSchedAction_eq _ (show (relDeq s tp _).kheap tp = some (.tcb xt) from hk)), nd_gets_bind] at hx
    generalize (if s.releaseQueue ≠ [] ∧ the s.releaseQueue.head? = tp then true else s.reprogramTimer) = bs at hx
    have sub : (tcbSchedDequeue tp s.releaseQueue).Sublist s.releaseQueue := by unfold tcbSchedDequeue; exact List.filter_sublist
    have out : tp ∉ tcbSchedDequeue tp s.releaseQueue := by simp [tcbSchedDequeue]
    have out' : ∀ tp', some tp = some tp' → tp' ∉ tcbSchedDequeue tp s.releaseQueue := fun _ e => by cases e; exact out
    by_cases h : s.curSc = p
    · rw [if_pos (show (rqMap (relDeq s tp bs) _ _ _).curSc = p from h)] at hx
      have hf : FrameC (rqMap (relDeq s tp bs) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)) x.2 := IsFC.fc (m := (commitTime : SMonad DetExt Unit)) _ x hx
      obtain ⟨y, hy, ex⟩ := commit_decomp hx
      have e1 : y ∈ ((commitAt p s.consumedTime : SMonad DetExt Unit) (rqMap (relDeq s tp bs) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp))).1 := h ▸ hy
      obtain ⟨R, hR⟩ := scEx_commitAt p s.consumedTime
      obtain ⟨c1, -, k1⟩ := hR.step _ c n (show (rqMap (relDeq s tp bs) _ _ _).kheap p = _ from hs) y e1
      have kx : x.2.kheap = Function.update s.kheap p (some (.schedContext c1 n)) := by rw [ex]; show y.2.kheap = _; rw [k1]; rfl
      have tc : c1.scTcb = c.scTcb := by
        have a : x.2.kheap p = some (.schedContext c1 n) := by rw [kx, Function.update_self]
        have b : (rqMap (relDeq s tp bs) xt.tcbDomain xt.tcbPriority (tcbSchedDequeue tp)).kheap p = some (.schedContext c n) := hs
        rcases hf.kheap p with e | ⟨d, m, d', h1, h2, ce⟩
        · rw [a, b] at e; cases e; rfl
        · rw [b] at h1; rw [a] at h2; cases h1; cases h2; exact ce.2.2.1
      refine ⟨c1, tc.trans hc, kx, ?_, ?_, ?_⟩
      · rw [ex]; show y.2.releaseQueue.Sublist _; rw [k1]; exact sub
      · rw [ex]; show ∀ tp', _ → tp' ∉ y.2.releaseQueue; rw [k1]; exact out'
      · rw [ex]; show y.2.schedulerAction = _; rw [k1]; rfl
    · rw [if_neg (show ¬ (rqMap (relDeq s tp bs) _ _ _).curSc = p from h)] at hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨c, hc, self, sub, out', rfl⟩

/-- **The prefix and the refill stage**, as far as `TailPre` sees them. -/
theorem cfgMid {s : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (hs : s.kheap p = some (.schedContext c n))
    (htp : ∀ tp, c.scTcb = some tp → ∃ x, s.kheap tp = some (.tcb x)) (b per : Ticks) (mr : Nat) {z : Unit × State DetExt}
    (hz : z ∈ ((do cfgPre p c; cfgRefill p c b per mr : SMonad DetExt Unit) s).1) :
    ∃ c', c'.scTcb = c.scTcb ∧ z.2.kheap = Function.update s.kheap p (some (.schedContext c' n)) ∧ z.2.releaseQueue.Sublist s.releaseQueue ∧
      (∀ tp, c.scTcb = some tp → tp ∉ z.2.releaseQueue) ∧ z.2.schedulerAction = s.schedulerAction := by
  obtain ⟨a, ha, hz⟩ := bind_mem_inv hz
  obtain ⟨c1, t1, k1, q1, o1, s1⟩ := cfgPre_shape hs htp ha
  have ka : a.2.kheap p = some (.schedContext c1 n) := by rw [k1, Function.update_self]
  obtain ⟨run, hr⟩ : ∃ run : Bool, ∀ tp, c.scTcb = some tp → ∃ x, a.2.kheap tp = some (.tcb x) ∧ runnable x.tcbState = run := by
    cases h : c.scTcb with
    | none => exact ⟨false, fun _ e => (by cases e)⟩
    | some tp =>
      obtain ⟨x, hk⟩ := htp tp h
      have ne : tp ≠ p := fun e => by rw [e, hs] at hk; cases hk
      exact ⟨runnable x.tcbState, fun _ e => by cases e; exact ⟨x, by rw [k1, Function.update_of_ne ne]; exact hk, rfl⟩⟩
  rw [cfgRefill_eq ka hr] at hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  refine ⟨cfgSc c1 a.2.curTime c run b per mr, (cfgSc_scTcb _ _ _ _ _ _ _).trans t1, ?_, q1, o1, s1⟩
  show Function.update a.2.kheap p _ = _
  rw [k1, Function.update_idem]

/-- **`TailPre` from the entry state.** -/
theorem tailPre_of_entry {aag : PASA L} {l : L} {s : State DetExt} {p : ObjRef} {c : SchedContext} {n : Nat} (h : TailEntry aag l p s)
    (hs : s.kheap p = some (.schedContext c n)) (b per : Ticks) (mr : Nat) {z : Unit × State DetExt}
    (hz : z ∈ ((do cfgPre p c; cfgRefill p c b per mr : SMonad DetExt Unit) s).1) : TailPre aag l p c z.2 := by
  obtain ⟨c0, n0, h0, hth, hob, hrs, hsr, hsw, hsc⟩ := h
  obtain ⟨rfl, rfl⟩ : c0 = c ∧ n0 = n := by rw [hs] at h0; cases h0; exact ⟨rfl, rfl⟩
  obtain ⟨c', tc, kz, sub, out, act⟩ := cfgMid hs (fun tp e => ((hth tp e).2.imp fun _ h => h.1)) b per mr hz
  have kp : z.2.kheap p = some (.schedContext c' n0) := by rw [kz, Function.update_self]
  have kne : ∀ y, y ≠ p → z.2.kheap y = s.kheap y := fun y ne => by rw [kz, Function.update_of_ne ne]
  have tcbz : ∀ y x, z.2.kheap y = some (.tcb x) → s.kheap y = some (.tcb x) := fun y x hk => by
    have ne : y ≠ p := fun e => by rw [e, kp] at hk; cases hk
    rwa [kne y ne] at hk
  have trd : ∀ y, threadRead (Z := DetExt) Tcb.tcbSchedContext y z.2 = threadRead Tcb.tcbSchedContext y s := fun y => by
    have g : getTcb (Z := DetExt) y z.2 = getTcb y s := Option.ext fun x => by
      rw [getTcb_eq, getTcb_eq]
      by_cases e : y = p
      · rw [e, kp, hs]; simp
      · rw [kne y e]
    show (getTcb y z.2).bind (fun a => some a.tcbSchedContext) = (getTcb y s).bind (fun a => some a.tcbSchedContext)
    rw [g]
  have rt : ∀ y ∈ z.2.releaseQueue, readTcbReadyTime (Z := DetExt) y z.2 = readTcbReadyTime y s := fun y hy => by
    unfold readTcbReadyTime
    simp only [Bind.bind, ReaderT.bind]
    rw [trd]
    cases hr : threadRead (Z := DetExt) Tcb.tcbSchedContext y s with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some q =>
        have nq : q ≠ p := fun e => by
          have hr' : (getTcb y s).bind (fun a => some a.tcbSchedContext) = some (some q) := hr
          obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 hr'
          exact out y (hob y x (getTcb_kheapZ hx) (e ▸ Option.some.inj ex)) hy
        exact readReadyTime_kheap q z.2 s (kne q nq)
  refine ⟨fun tp e => ?_, ?_, fun y q hr => hsr y q ((trd y).symm.trans hr), fun q hq => hsw q (act.symm.trans hq),
    fun q x r hq hk hx => hsc q x r (act.symm.trans hq) (tcbz q x hk) hx⟩
  · obtain ⟨hr, x, hk, hx⟩ := hth tp e
    have ne : tp ≠ p := fun e => by rw [e, hs] at hk; cases hk
    exact ⟨fun d m hd => by rw [kp] at hd; cases hd; exact tc.trans e, hr, x, (kne tp ne).trans hk, hx⟩
  · refine (hrs.sublist sub).imp_of_mem fun {a d} ha hd hle => ?_
    rw [rt a ha, rt d hd]; exact hle

theorem TailEntry.cfgPre {aag : PASA L} {l : L} {p : ObjRef} {σ : State DetExt} (h : TailEntry aag l p σ) : CfgPre aag p σ := by
  obtain ⟨c, n, hs, hth, -⟩ := h
  exact ⟨c, n, hs, fun tp e => ⟨(hth tp e).1, (hth tp e).2.imp fun _ h => h.1⟩⟩

/-- **`invokeSchedControlConfigureFlags` respects the equivalence**, premises on the entry states only. -/
theorem invokeSchedControl_rr_entry (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} (hpr : aag.canRead p)
    (hs : TailEntry aag l p s) (ht : TailEntry aag l p t) (b per : Ticks) (mr : Nat) (badge : Badge) (flag : Data) {x y : Unit × State DetExt}
    (hx : x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags p b per mr badge flag) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags p b per mr badge flag) : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  invokeSchedControl_rr aag l hI hA hpr hs.cfgPre b per mr badge flag (fun _ _ h _ hz => tailPre_of_entry hs h b per mr hz)
    (fun _ _ h _ hz => tailPre_of_entry ht h b per mr hz) hx hy

theorem tail_entry_yS (o : Notification) : TailEntry wAagS ExL.lo 7 (yS false o) := by
  have lo1 : (1 : ObjRef) = 1 ∨ (1 : ObjRef) = 2 ∨ (1 : ObjRef) = 7 ∨ (1 : ObjRef) = 9 := Or.inl rfl
  have lo7 : (7 : ObjRef) = 1 ∨ (7 : ObjRef) = 2 ∨ (7 : ObjRef) = 7 ∨ (7 : ObjRef) = 9 := Or.inr (Or.inr (Or.inl rfl))
  have nsw : NoSwitch (yS false o) := wm_ns o
  refine ⟨scT, 0, yS_k7 false o, fun tp e => ?_, fun y x hk hx => ?_, ?_, fun y q h => ?_, fun q h => absurd h (nsw q), fun q _ _ h => absurd h (nsw q)⟩
  · obtain rfl : (1 : ObjRef) = tp := Option.some.inj e
    exact ⟨y_read lo1, y1 false, yS_k1 false o, fun q e => (Option.some.inj e : (7 : ObjRef) = q) ▸ y_read lo7⟩
  · rcases y_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (Option.some.inj hx : (9 : ObjRef) = 7) (by decide)
  · have e : (yS false o).releaseQueue = [] := rfl
    unfold RelSorted; rw [e]; exact List.Pairwise.nil
  · unfold threadRead Lookup.oliftM at h
    have h' : (getTcb y (yS false o)).bind (fun a => some a.tcbSchedContext) = some (some q) := h
    obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 h'
    have pair : (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) ∧ (q = 1 ∨ q = 2 ∨ q = 7 ∨ q = 9) := by
      rcases y_tcb (getTcb_kheapZ hx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : (7 : ObjRef) = q := Option.some.inj (Option.some.inj ex)
        exact ⟨lo1, lo7⟩
      · obtain rfl : (9 : ObjRef) = q := Option.some.inj (Option.some.inj ex)
        exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
    refine ⟨fun _ => y_read pair.2, fun ha => ?_⟩
    unfold PAS.canAffect at ha ⊢
    rwa [show wAagS.objAbs q = wAagS.objAbs y by rw [y_lo pair.2, y_lo pair.1]]

/-- The entry premises hold in two related, different states with outcomes (`ConfWitScCtl2`). -/
theorem tail_bridge_witness (o o' : Notification) (hne : o ≠ o') :
    TailEntry wAagS ExL.lo 7 (yS false o) ∧ TailEntry wAagS ExL.lo 7 (yS false o') ∧ ∃ x y : Unit × State DetExt,
      x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 7 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (yS false o)).1 ∧
      y ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 7 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (yS false o')).1 ∧
      ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨x, hx, kx⟩ := cc_run o
  obtain ⟨y, hy, ky⟩ := cc_run o'
  have r := invokeSchedControl_rr_entry wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (y_read (Or.inr (Or.inr (Or.inl rfl))))
    (tail_entry_yS o) (tail_entry_yS o') MIN_BUDGET maxTime 2 5 0 hx hy
  exact ⟨tail_entry_yS o, tail_entry_yS o', x, y, hx, hy, r.1, r.2, fun h => hne (by rw [h, ky] at kx; cases kx; rfl)⟩


end
end Fl4ProofsA64.P4
