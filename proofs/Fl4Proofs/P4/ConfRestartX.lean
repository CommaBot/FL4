/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `restartThreadIfNoFault` and the notification-queue step** (the per-thread steps of
`cancelAllIpc` / `cancelAllSignals`; port of the A64 `ConfInvRestart`).

A readable thread whose TCB is the same in the two runs: with a pending fault it becomes `inactive`; otherwise `restart`, the refill test
(`xru_ifCond_rr`, so no `¬ scSporadic` premise) and `possibleSwitchTo`. Premises on the first state: `[S] SwOkX` (the switch candidate is
readable) and `ScRdX` (a readable thread's scheduling context is readable; a consequence of `PasRefined`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRefillUnblockX
import Fl4Proofs.P4.ConfSchedActX
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfIpcCancelX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A readable thread's scheduling context is readable. -/
def ScRdX (aag : PASX L) (σ : State DetExt) : Prop :=
  ∀ p x sc, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead p → aag.canRead sc

/-- A step that keeps the TCBs' scheduling contexts keeps `ScRdX`. -/
theorem ScRdX.of_tcbs {aag : PASX L} {σ σ' : State DetExt} (h : ScRdX aag σ)
    (e : ∀ p x, σ'.kheap p = some (.tcb x) → ∃ y, σ.kheap p = some (.tcb y) ∧ y.tcbSchedContext = x.tcbSchedContext) :
    ScRdX aag σ' := fun p x sc hk hs hp => by
  obtain ⟨y, hy, es⟩ := e p x hk
  exact h p y sc hy (es.trans hs) hp

theorem ScRdX.setTcb {aag : PASX L} {σ : State DetExt} (h : ScRdX aag σ) {t : ObjRef} {x x' : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hs : x'.tcbSchedContext = x.tcbSchedContext) {σ' : State DetExt}
    (e : σ'.kheap = Function.update σ.kheap t (some (.tcb x'))) : ScRdX aag σ' := h.of_tcbs fun p y hy => by
  by_cases hp : p = t
  · rw [e, hp, Function.update_self] at hy
    have : x' = y := KernelObject.tcb.inj (Option.some.inj hy)
    exact ⟨x, by rw [hp]; exact hk, by rw [← this]; exact hs.symm⟩
  · rw [e, Function.update_of_ne hp] at hy
    exact ⟨y, hy, rfl⟩

/-- The refill test keeps the scheduler action and every TCB. -/
theorem xrs_ifCond_frame {ρ : State DetExt} {scOpt : Option ObjRef} {active asst : Option Bool} {z : Unit × State DetExt}
    (hz : z ∈ ((ifCondRefillUnblockCheck scOpt active asst : SMonad DetExt Unit) ρ).1) :
    z.2.schedulerAction = ρ.schedulerAction ∧ ∀ p x, z.2.kheap p = some (.tcb x) ↔ ρ.kheap p = some (.tcb x) := by
  have same : z.2 = ρ → z.2.schedulerAction = ρ.schedulerAction ∧
      ∀ p x, z.2.kheap p = some (.tcb x) ↔ ρ.kheap p = some (.tcb x) := fun e => by rw [e]; exact ⟨rfl, fun _ _ => Iff.rfl⟩
  cases scOpt with
  | none => exact same (by rw [show z = ((), ρ) from hz])
  | some q =>
    unfold ifCondRefillUnblockCheck NonDet.maybeM at hz
    obtain ⟨a1, ha1, h1⟩ := bind_mem hz
    obtain ⟨n, hs⟩ := getSC_mem ha1
    have e1 : a1.2 = ρ := by rw [xsc_getSc hs] at ha1; rw [Set.mem_singleton_iff.mp ha1]
    obtain ⟨a2, ha2, h2⟩ := bind_mem h1
    have e2 : a2.2 = ρ := by rw [show a2 = _ from ha2]; exact e1
    obtain ⟨a3, ha3, h3⟩ := bind_mem h2
    have e3 : a3.2 = ρ := by rw [pure_mem ha3]; exact e2
    rcases when_memS h3 with ⟨-, h4⟩ | ⟨-, ez⟩
    swap
    · exact same (by rw [ez]; exact e3)
    rcases when_memS h4 with ⟨-, h5⟩ | ⟨-, ez⟩
    swap
    · exact same (by rw [ez]; exact e3)
    rw [e3] at h5
    obtain ⟨sc, m, hk⟩ := xru_sc_of_mem h5
    obtain ⟨R, -, run⟩ := xru_run q ρ.curTime
    obtain ⟨sc', f, -, ex⟩ := run ρ sc m hk rfl z h5
    rw [ex]
    refine ⟨rfl, fun p x => ?_⟩
    show Function.update ρ.kheap q (some (.schedContext sc' m)) p = some (.tcb x) ↔ _
    by_cases hp : p = q
    · rw [hp, Function.update_self, hk]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rw [Function.update_of_ne hp]

/-- The fault-free arm of `restartThreadIfNoFault`, also the tail of `removeAndRestartNtfnQueuedThread`. -/
def xrsCore (t : ObjRef) : SMonad DetExt Unit := do
  setThreadState t .restart
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScAssertRefillUnblockCheck scOpt
  possibleSwitchTo t

theorem xrs_stsAct_swOk {aag : PASX L} {σ : State DetExt} (h : SwOkX aag σ) (t : ObjRef) : SwOkX aag (stsAct σ t) := by
  unfold stsAct
  split_ifs
  · intro q hq; cases hq
  · exact h

/-- **The restart of a readable thread**: equivalent outcomes, `SwOkX` kept. -/
theorem xrsCore_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : SwOkX aag s) (hP : ScRdX aag s) {h : ObjRef} (hp : aag.canRead h) {xs : Tcb} (hks : s.kheap h = some (.tcb xs))
    (hkt : t.kheap h = some (.tcb xs)) {x y : Unit × State DetExt} (hx : x ∈ ((xrsCore h : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((xrsCore h : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  have ht : SwOkX aag t := fun q hq => hs q (hI.schedulerAction.trans hq)
  have hsc : ∀ sc, xs.tcbSchedContext = some sc → aag.canRead sc := fun sc e => hP h xs sc hks e hp
  unfold xrsCore at hx hy
  obtain ⟨a1, ha1, h2⟩ := bind_mem hx
  obtain ⟨b1, hb1, g2⟩ := bind_mem hy
  rw [setThreadState_eq (Z := DetExt) .restart hks] at ha1
  rw [setThreadState_eq (Z := DetExt) .restart hkt] at hb1
  rw [Set.mem_singleton_iff.mp ha1] at h2
  rw [Set.mem_singleton_iff.mp hb1] at g2
  set x' : Tcb := { xs with tcbState := ThreadState.restart } with hx'
  have w := xbl_write2 hI hA h (a := .tcb x') (b := .tcb x') trivial trivial (fun _ => rfl)
  have kS : (updK s h (.tcb x')).kheap h = some (.tcb x') := by simp [updK]
  have kT : (updK t h (.tcb x')).kheap h = some (.tcb x') := by simp [updK]
  have hsch := schedulable_agreeX w.1 hp (fun y sc hk e => by
    rw [kS] at hk
    have : x' = y := KernelObject.tcb.inj (Option.some.inj hk)
    rw [← this] at e
    exact hsc sc e)
  have st := stsAct_relX aag l h w.1 w.2 hsch
  have kS1 : (stsAct (updK s h (.tcb x')) h).kheap h = some (.tcb x') := by rw [stsAct_kheap]; exact kS
  have kT1 : (stsAct (updK t h (.tcb x')) h).kheap h = some (.tcb x') := by rw [stsAct_kheap]; exact kT
  have sw1 : SwOkX aag (stsAct (updK s h (.tcb x')) h) := xrs_stsAct_swOk (σ := updK s h (.tcb x')) (fun q hq => hs q hq) h
  have sw1' : SwOkX aag (stsAct (updK t h (.tcb x')) h) := xrs_stsAct_swOk (σ := updK t h (.tcb x')) (fun q hq => ht q hq) h
  have rd1 : ScRdX aag (stsAct (updK s h (.tcb x')) h) :=
    hP.setTcb (x' := x') hks rfl (by rw [stsAct_kheap]; rfl)
  obtain ⟨c2, hc2, h3⟩ := bind_mem h2
  obtain ⟨d2, hd2, g3⟩ := bind_mem g2
  rw [getTcbObjRef_eq _ kS1] at hc2
  rw [getTcbObjRef_eq _ kT1] at hd2
  rw [Set.mem_singleton_iff.mp hc2] at h3
  rw [Set.mem_singleton_iff.mp hd2] at g3
  obtain ⟨c3, hc3, h4⟩ := bind_mem h3
  obtain ⟨d3, hd3, g4⟩ := bind_mem g3
  have e3 := xru_ifCond_rr aag l st.1 st.2 x'.tcbSchedContext (fun p e => hsc p e) _ _ hc3 hd3
  have f3 := xrs_ifCond_frame hc3
  have f3' := xrs_ifCond_frame hd3
  have sw3 : SwOkX aag c3.2 := fun q hq => sw1 q (f3.1.symm.trans hq)
  have rd3 : ScRdX aag c3.2 := rd1.of_tcbs fun p y hy => ⟨y, (f3.2 p y).mp hy, rfl⟩
  have r := possibleSwitchTo_rrX aag l e3.1 e3.2 sw3 (fun p y sc ha hk e => rd3 p y sc hk e (sw3 p ha)) hp
    ((f3.2 h x').mpr kS1) ((f3'.2 h x').mpr kT1) h4 g4
  exact r

/-- **`restartThreadIfNoFault` of a readable thread**. -/
theorem restartThreadIfNoFault_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : SwOkX aag s) (hP : ScRdX aag s) {h : ObjRef} (hp : aag.canRead h) {xs : Tcb}
    (hks : s.kheap h = some (.tcb xs)) (hkt : t.kheap h = some (.tcb xs)) {x y : Unit × State DetExt}
    (hx : x ∈ ((restartThreadIfNoFault h : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((restartThreadIfNoFault h : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  have ht : SwOkX aag t := fun q hq => hs q (hI.schedulerAction.trans hq)
  unfold restartThreadIfNoFault at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  obtain ⟨xt1, hk1', f1⟩ := threadGet_memZ hz1
  have c1 : xs1 = xs := by rw [hks] at hk1; exact (KernelObject.tcb.inj (Option.some.inj hk1)).symm
  have c1' : xt1 = xs := by rw [hkt] at hk1'; exact (KernelObject.tcb.inj (Option.some.inj hk1')).symm
  rw [c1] at e1
  rw [c1'] at f1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  by_cases hf : xs.tcbFault = none
  · rw [if_pos hf] at h1 g1
    exact xrsCore_rr hI hA hs hP hp hks hkt h1 g1
  · rw [if_neg hf, xbl_setThreadState_block_eq hks rfl] at h1
    rw [if_neg hf, xbl_setThreadState_block_eq hkt rfl] at g1
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp g1]
    have b := xbl_blockStep_equiv hI hA ThreadState.inactive hks hkt
    have sw : ∀ σ : State DetExt, SwOkX aag σ → SwOkX aag (xbl_blockStep σ h xs .inactive) := fun σ hσ => by
      unfold xbl_blockStep
      split_ifs
      · intro q hq; cases hq
      · exact hσ
    exact ⟨b.1, b.2, sw s hs, sw t ht⟩

/-- **`removeAndRestartNtfnQueuedThread` of a readable thread queued on `n`**. -/
theorem removeAndRestartNtfn_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : SwOkX aag s) (hP : ScRdX aag s) {h n : ObjRef} (hp : aag.canRead h) {xs : Tcb}
    (hks : s.kheap h = some (.tcb xs)) (hkt : t.kheap h = some (.tcb xs)) {q q' : Notification}
    (hn : s.kheap n = some (.notification q)) (hn' : t.kheap n = some (.notification q'))
    (hm : h ∈ ntfnQueueOf q) (hm' : h ∈ ntfnQueueOf q') {x y : Unit × State DetExt}
    (hx : x ∈ ((removeAndRestartNtfnQueuedThread h n : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((removeAndRestartNtfnQueuedThread h n : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ SwOkX aag x.2 ∧ SwOkX aag y.2 := by
  have e : (removeAndRestartNtfnQueuedThread h n : SMonad DetExt Unit) = (tcbNtfnDequeue h n >>= fun _ => xrsCore h) := rfl
  rw [e] at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [cx_ntDeq_run hn hm] at ha
  rw [cx_ntDeq_run hn' hm'] at hb
  rw [Set.mem_singleton_iff.mp ha] at hx1
  rw [Set.mem_singleton_iff.mp hb] at hy1
  have hne : h ≠ n := fun c => by rw [c, hn] at hks; cases hks
  have w := xbl_write2 hI hA n (a := .notification (cx_ntDeq q h)) (b := .notification (cx_ntDeq q' h)) trivial trivial
    (fun ho => by
      have e := xix_kheap_eq hI hA ho
      rw [hn, hn'] at e
      obtain rfl : q = q' := KernelObject.notification.inj (Option.some.inj e)
      rfl)
  have k : ∀ (σ : State DetExt) (o : KernelObject), σ.kheap h = some (.tcb xs) → (updK σ n o).kheap h = some (.tcb xs) :=
    fun σ o hk => by
      show Function.update σ.kheap n (some o) h = _
      rw [Function.update_of_ne hne]; exact hk
  have rd : ScRdX aag (updK s n (.notification (cx_ntDeq q h))) := hP.of_tcbs fun p y hk => by
    have hk' : Function.update s.kheap n (some (.notification (cx_ntDeq q h))) p = some (.tcb y) := hk
    by_cases hpn : p = n
    · rw [hpn, Function.update_self] at hk'; cases hk'
    · rw [Function.update_of_ne hpn] at hk'; exact ⟨y, hk', rfl⟩
  exact xrsCore_rr w.1 w.2 (fun z hz => hs z hz) rd hp (k s _ hks) (k t _ hkt) hx1 hy1

end

end Fl4Proofs.P4
