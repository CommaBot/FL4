/-
P4 (DESIGN.md §9), confidentiality **C4, `restartThreadIfNoFault` without `NoSwitch`** (the per-thread step of the `cancelAllIpc` / `cancelAllSignals` loops of `FcArms`).

`restartThreadIfNoFault t` of a readable thread `t` whose TCB is equal in the two runs: with a pending fault the thread becomes `inactive` (`blockStep`); otherwise it becomes `restart`, the refill test
`ifSporadicCurScAssertRefillUnblockCheck` runs on its scheduling context and `possibleSwitchTo t` follows (`possibleSwitchTo_rr`, which needs only `SwOk`).
`setThreadState` of a readable thread acts on the scheduler action by `schedulable t`, which agrees in the two runs (`schedulable_agree`).

**Scope premises**: [S] `SwOk` (`ConfInvSwOk`); [S] the thread's scheduling context is not sporadic (`ConfRefill`, deferred, removes it, as in `ConfInvTcbRestart`), so the refill test is a no-op; [P] `TcbOk` (a readable thread's scheduling context is readable, `PasRefined.canRead_scZ`; a thread's context exists and is not sporadic, the [S] above). `TcbOk` is unary and
stable under writes that leave TCBs' contexts alone (`TcbOk.upd_other`, `TcbOk.upd_tcb`). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfInvSwOk
import Fl4ProofsA64.P4.ConfIpcWait
import Fl4ProofsA64.P4.ConfDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **[P]/[S] `TcbOk`**: a thread's scheduling context exists and is not sporadic ([S], `ConfRefill` removes it), and is readable when the thread is ([P], derivable from `PasRefined`, `PasRefined.canRead_scZ`). -/
def TcbOk (aag : PASA L) {Z : Type} (σ : State Z) : Prop :=
  ∀ p x sc, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc →
    (aag.canRead p → aag.canRead sc) ∧ ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scSporadic = false

theorem TcbOk.of_kheap {aag : PASA L} {Z : Type} {σ σ' : State Z} (h : TcbOk aag σ) (e : σ'.kheap = σ.kheap) : TcbOk aag σ' := by
  intro p x sc hk hx
  rw [e] at hk
  have := h p x sc hk hx
  rw [e]
  exact this

theorem TcbOk.upd_other {aag : PASA L} {σ : State DetExt} (h : TcbOk aag σ) {q : ObjRef} {o : KernelObject}
    (hold2 : ∀ c n, σ.kheap q ≠ some (.schedContext c n))
    (hnew : ∀ x, o ≠ .tcb x) : TcbOk aag (updK σ q o) := by
  intro p x sc hk hx
  by_cases hpq : p = q
  · subst hpq
    rw [updK_kheap, Function.update_self] at hk
    exact absurd (Option.some.inj hk) (hnew x)
  · rw [updK_kheap, Function.update_of_ne hpq] at hk
    obtain ⟨hr, c, n, hsc, hs⟩ := h p x sc hk hx
    have hsq : sc ≠ q := fun e => hold2 c n (e ▸ hsc)
    exact ⟨hr, c, n, by rw [updK_kheap, Function.update_of_ne hsq]; exact hsc, hs⟩

theorem TcbOk.upd_tcb {aag : PASA L} {σ : State DetExt} (h : TcbOk aag σ) {q : ObjRef} {x x' : Tcb}
    (hk : σ.kheap q = some (.tcb x)) (hsc : x'.tcbSchedContext = x.tcbSchedContext) : TcbOk aag (updK σ q (.tcb x')) := by
  intro p y sc hky hy
  by_cases hpq : p = q
  · subst hpq
    rw [updK_kheap, Function.update_self] at hky
    have e : x' = y := KernelObject.tcb.inj (Option.some.inj hky)
    subst e
    obtain ⟨hr, c, n, hs1, hs2⟩ := h p x sc hk (hsc ▸ hy)
    have hsq : sc ≠ p := fun e => by rw [e, hk] at hs1; exact KernelObject.noConfusion (Option.some.inj hs1)
    exact ⟨hr, c, n, by rw [updK_kheap, Function.update_of_ne hsq]; exact hs1, hs2⟩
  · rw [updK_kheap, Function.update_of_ne hpq] at hky
    obtain ⟨hr, c, n, hs1, hs2⟩ := h p y sc hky hy
    have hsq : sc ≠ q := fun e => by rw [e, hk] at hs1; exact KernelObject.noConfusion (Option.some.inj hs1)
    exact ⟨hr, c, n, by rw [updK_kheap, Function.update_of_ne hsq]; exact hs1, hs2⟩

theorem stsAct_kheapD {σ : State DetExt} (t : ObjRef) : (stsAct σ t).kheap = σ.kheap := by
  unfold stsAct; split_ifs <;> rfl

theorem stsAct_swOk {aag : PASA L} {σ : State DetExt} (h : SwOk aag σ) (t : ObjRef) : SwOk aag (stsAct σ t) := by
  unfold stsAct
  split_ifs
  · intro q hq; exact SchedulerAction.noConfusion hq
  · exact h

theorem stsAct_actD {σ : State DetExt} {t p : ObjRef} (h : (stsAct σ t).schedulerAction = .switchThread p) : σ.schedulerAction = .switchThread p := by
  unfold stsAct at h
  split_ifs at h <;> first | exact h | exact SchedulerAction.noConfusion h

theorem stsAct_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef}
    (hsch : schedulable p s = schedulable p t) :
    ReadsEquiv aag (stsAct s p) (stsAct t p) ∧ AffectsEquiv aag l (stsAct s p) (stsAct t p) := by
  unfold stsAct
  have hc : (p = s.curThread ∧ s.schedulerAction = .resumeCurThread ∧ ¬ schedulable p s = true) ↔
      (p = t.curThread ∧ t.schedulerAction = .resumeCurThread ∧ ¬ schedulable p t = true) := by
    rw [← hI.curThread, ← hI.schedulerAction, hsch]
  by_cases h : p = s.curThread ∧ s.schedulerAction = .resumeCurThread ∧ ¬ schedulable p s = true
  · rw [if_pos h, if_pos (hc.1 h)]
    exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
    exact ⟨hI, hA⟩

theorem blockStep_swOk {aag : PASA L} {σ : State DetExt} (h : SwOk aag σ) (t : ObjRef) (x : Tcb) (ts : ThreadState) : SwOk aag (blockStep σ t x ts) := by
  unfold blockStep
  split_ifs
  · intro q hq; simp [schedUpd] at hq
  · exact h

/-- **[S] the refill test is a no-op** on a non-sporadic context (`ConfSendDonate.ifCond_nop` at `DetExt`). -/
theorem ifSporadicAssert_nopD {σ : State DetExt} {scOpt : Option ObjRef}
    (h : ∀ scp, scOpt = some scp → ∃ c n, σ.kheap scp = some (.schedContext c n) ∧ c.scSporadic = false) :
    ifSporadicCurScAssertRefillUnblockCheck (Z := DetExt) scOpt σ = ({((), σ)}, False) := by
  cases scOpt with
  | none =>
    unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
    simp only [NonDet.maybeM]
    rfl
  | some scp =>
    obtain ⟨c, n, hk, hs⟩ := h scp rfl
    unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck
    simp only [NonDet.maybeM]
    rw [nd_bind_one (getSchedContext_eq' hk), nd_gets_bind, nd_pure_bind']
    unfold NonDet.when
    rw [if_neg (fun h => by simp [hs] at h)]
    exact np σ

/-- The fault-free arm of `restartThreadIfNoFault` (also the tail of `removeAndRestartNtfnQueuedThread`): `restart`, the refill test, `possibleSwitchTo`. -/
def restartCore (t : ObjRef) : SMonad DetExt Unit := do
  setThreadState t .restart
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScAssertRefillUnblockCheck scOpt
  possibleSwitchTo t

/-- **`restartCore` of a readable thread, without `NoSwitch`**: equivalent outcomes, `SwOk` kept. -/
theorem restartCore_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : SwOk aag s) (hP : TcbOk aag s) {target : ObjRef} (hp : aag.canRead target) {xs : Tcb}
    (hks : s.kheap target = some (.tcb xs)) (hkt : t.kheap target = some (.tcb xs))
    {x y : Unit × State DetExt} (hx : x ∈ ((restartCore target : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((restartCore target : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  have ht : SwOk aag t := fun q hq => hs q (hI.schedulerAction.trans hq)
  unfold restartCore at hx hy
  obtain ⟨a1, ha1, h2⟩ := bind_mem hx
  obtain ⟨b1, hb1, g2⟩ := bind_mem hy
  rw [setThreadState_eq .restart hks] at ha1
  rw [setThreadState_eq .restart hkt] at hb1
  have ea1 := Set.mem_singleton_iff.mp ha1
  have eb1 := Set.mem_singleton_iff.mp hb1
  rw [ea1] at h2
  rw [eb1] at g2
  have hscn : ∀ sc, ({ xs with tcbState := ThreadState.restart } : Tcb).tcbSchedContext = some sc → aag.canRead sc :=
    fun sc h => (hP target xs sc hks h).1 hp
  have hw := write2_equiv hI hA target (NonArch.tcb { xs with tcbState := ThreadState.restart })
    (NonArch.tcb { xs with tcbState := ThreadState.restart }) (fun _ => rfl)
  have kS : (updK s target (.tcb { xs with tcbState := ThreadState.restart })).kheap target = some (.tcb { xs with tcbState := ThreadState.restart }) := by simp
  have kT : (updK t target (.tcb { xs with tcbState := ThreadState.restart })).kheap target = some (.tcb { xs with tcbState := ThreadState.restart }) := by simp
  have hsch := schedulable_agree hw.1 hw.2 hp kS kT hscn
  have hst := stsAct_equiv hw.1 hw.2 hsch
  have kS1 : (stsAct (updK s target (.tcb { xs with tcbState := ThreadState.restart })) target).kheap target =
      some (.tcb { xs with tcbState := ThreadState.restart }) := by rw [stsAct_kheapD]; exact kS
  have kT1 : (stsAct (updK t target (.tcb { xs with tcbState := ThreadState.restart })) target).kheap target =
      some (.tcb { xs with tcbState := ThreadState.restart }) := by rw [stsAct_kheapD]; exact kT
  obtain ⟨c2, hc2, h3⟩ := bind_mem h2
  obtain ⟨d2, hd2, g3⟩ := bind_mem g2
  rw [getTcbObjRef_eq kS1] at hc2
  rw [getTcbObjRef_eq kT1] at hd2
  have ec2 := Set.mem_singleton_iff.mp hc2
  have fd2 := Set.mem_singleton_iff.mp hd2
  rw [ec2] at h3
  rw [fd2] at g3
  obtain ⟨c3, hc3, h4⟩ := bind_mem h3
  obtain ⟨d3, hd3, g4⟩ := bind_mem g3
  have hspS : ∀ scp, ({ xs with tcbState := ThreadState.restart } : Tcb).tcbSchedContext = some scp →
      ∃ c n, (stsAct (updK s target (.tcb { xs with tcbState := ThreadState.restart })) target).kheap scp = some (.schedContext c n) ∧ c.scSporadic = false := by
    intro scp hsp
    obtain ⟨c, n, hk, hsc⟩ := (hP target xs scp hks hsp).2
    have hne : scp ≠ target := fun e => by
      rw [e, hks] at hk
      exact KernelObject.noConfusion (Option.some.inj hk)
    refine ⟨c, n, ?_, hsc⟩
    rw [stsAct_kheapD]
    simp [updK, Function.update_of_ne hne, hk]
  have hspT : ∀ scp, ({ xs with tcbState := ThreadState.restart } : Tcb).tcbSchedContext = some scp →
      ∃ c n, (stsAct (updK t target (.tcb { xs with tcbState := ThreadState.restart })) target).kheap scp = some (.schedContext c n) ∧ c.scSporadic = false := by
    intro scp hsp
    obtain ⟨c, n, hk, hsc⟩ := (hP target xs scp hks hsp).2
    have hne : scp ≠ target := fun e => by
      rw [e, hks] at hk
      exact KernelObject.noConfusion (Option.some.inj hk)
    have hrd : aag.canRead scp := hscn scp hsp
    have e0 : s.kheap scp = t.kheap scp := kheap_eq_of_obs hI hA (Or.inl hrd)
    refine ⟨c, n, ?_, hsc⟩
    rw [stsAct_kheapD]
    simp [updK, Function.update_of_ne hne, ← e0, hk]
  rw [ifSporadicAssert_nopD hspS] at hc3
  rw [ifSporadicAssert_nopD hspT] at hd3
  have ec3 := Set.mem_singleton_iff.mp hc3
  have fd3 := Set.mem_singleton_iff.mp hd3
  rw [ec3] at h4
  rw [fd3] at g4
  have hs1 : SwOk aag (stsAct (updK s target (.tcb { xs with tcbState := ThreadState.restart })) target) := stsAct_swOk (σ := updK s target (.tcb { xs with tcbState := ThreadState.restart })) (fun q hq => hs q hq) target
  have hs1' : SwOk aag (stsAct (updK t target (.tcb { xs with tcbState := ThreadState.restart })) target) := stsAct_swOk (σ := updK t target (.tcb { xs with tcbState := ThreadState.restart })) (fun q hq => ht q hq) target
  have hsc1 : ∀ p x' sc, (stsAct (updK s target (.tcb { xs with tcbState := ThreadState.restart })) target).schedulerAction = .switchThread p →
      (stsAct (updK s target (.tcb { xs with tcbState := ThreadState.restart })) target).kheap p = some (.tcb x') → x'.tcbSchedContext = some sc →
      aag.canRead sc := by
    intro p x' sc hsa hkp hxs
    have hsa'' := stsAct_actD hsa
    have hsa' : s.schedulerAction = .switchThread p := hsa''
    have hpr : aag.canRead p := hs p hsa'
    by_cases hpt : p = target
    · subst hpt
      rw [kS1] at hkp
      have e := KernelObject.tcb.inj (Option.some.inj hkp)
      subst e
      exact hscn sc hxs
    · rw [stsAct_kheapD] at hkp
      have hkp' : s.kheap p = some (.tcb x') := by simpa [updK, Function.update_of_ne hpt] using hkp
      exact (hP p x' sc hkp' hxs).1 hpr
  exact possibleSwitchTo_rr aag l hst.1 hst.2 hs1 hsc1 hp kS1 kT1 h4 g4

/-- **`restartThreadIfNoFault` of a readable thread, without `NoSwitch`**: equivalent outcomes, `SwOk` kept. -/
theorem restartThreadIfNoFault_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : SwOk aag s) (hP : TcbOk aag s) {target : ObjRef} (hp : aag.canRead target) {xs : Tcb}
    (hks : s.kheap target = some (.tcb xs)) (hkt : t.kheap target = some (.tcb xs))
    {x y : Unit × State DetExt} (hx : x ∈ ((restartThreadIfNoFault target : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((restartThreadIfNoFault target : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ SwOk aag x.2 ∧ SwOk aag y.2 := by
  have ht : SwOk aag t := fun q hq => hs q (hI.schedulerAction.trans hq)
  unfold restartThreadIfNoFault at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨xs1, hk1, e1⟩ := threadGet_memZ hy1
  obtain ⟨xt1, hk1', f1⟩ := threadGet_memZ hz1
  have c1 : xs1 = xs := by rw [hks] at hk1; exact KernelObject.tcb.inj (Option.some.inj hk1.symm)
  have c1' : xt1 = xs := by rw [hkt] at hk1'; exact KernelObject.tcb.inj (Option.some.inj hk1'.symm)
  subst xs1 xt1
  rw [e1] at h1
  rw [f1] at g1
  try dsimp only at h1 g1
  by_cases hf : xs.tcbFault = none
  · rw [if_pos hf] at h1 g1
    exact restartCore_rr aag l hI hA hs hP hp hks hkt h1 g1
  · rw [if_neg hf] at h1 g1
    rw [setThreadState_block_eq hks rfl] at h1
    rw [setThreadState_block_eq hkt rfl] at g1
    have ex := Set.mem_singleton_iff.mp h1
    have ey := Set.mem_singleton_iff.mp g1
    rw [ex, ey]
    have b := blockStep_equiv hI hA ThreadState.inactive hks hkt
    exact ⟨b.1, b.2, blockStep_swOk hs _ _ _, blockStep_swOk ht _ _ _⟩

end

end Fl4ProofsA64.P4
