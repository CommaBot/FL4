/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, `scAndTimer`** (l4v `sc_and_timer`: `switchSchedContext`, `commitTime`, `setNextInterrupt`).

* `setNextInterrupt` reads the current thread's context, the domain time and the release queue's head (possibly a silent thread) but writes only
  `machineStateRest` (`setDeadline` = `machineOpLift`): not compared by `ReadsEquiv` (`MR`, `setNextInterrupt_mr`): **no premise**.
* **A real MCS accounting channel** (Architect ruling 2026-12-08): `switchSchedContext` runs `commitTime` only `when reprogramTimer`, and `reprogramTimer` is set by popping a release-queue
  head (a silent head in one run only). `commitTime` zeroes `consumedTime` and charges the current context: so the two runs must agree on whether it runs unless `consumedTime = 0`.
  **[S] `ScFlag`**: `s.consumedTime = 0`, or the flag `reprogramTimer ∨ (the thread's context ≠ curSc)` is the same in both runs.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedAwaken
import Fl4ProofsA64.P4.ConfSchedCtx

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The monad leaves the state alone. -/
def Pres {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ

/-- The monad changes only `machineStateRest`. -/
def MR {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ∃ r, x.2 = { σ with machineState := { σ.machineState with machineStateRest := r } }

theorem Pres.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, Pres (f a)) : Pres (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    exact (hf _ _ x h).trans (hm σ y hy)

theorem MR.bindP {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, MR (f a)) : MR (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    obtain ⟨r, hr⟩ := hf _ _ x h
    rw [hm σ y hy] at hr
    exact ⟨r, hr⟩

theorem Pres.pure {α : Type} (a : α) : Pres (NonDet.pure a : SMonad DetExt α) := fun σ x hx => by
  have e : x = (a, σ) := hx
  rw [e]

theorem Pres.gets {α : Type} (f : State DetExt → α) : Pres (NonDet.gets f : SMonad DetExt α) := fun σ x hx => by
  have e : x = (f σ, σ) := hx
  rw [e]

theorem Pres.threadGet {α : Type} (f : Tcb → α) (t : ObjRef) : Pres (threadGet f t : SMonad DetExt α) := fun σ x hx => by
  obtain ⟨y, -, e⟩ := threadGet_memZ hx
  rw [e]

theorem Pres.assertOpt {α : Type} (o : Option α) : Pres (NonDet.assertOpt o : SMonad DetExt α) := fun σ x hx => (assertOpt_memZ hx).2

theorem Pres.getsThe {α : Type} (f : State DetExt → Option α) : Pres (NonDet.getsThe f : SMonad DetExt α) := fun σ x hx => (getsThe_mem' hx).2

theorem Pres.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : Pres m) (h' : Pres m') : Pres (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

theorem MR.ite {α : Type} {c : Prop} [Decidable c] {m m' : SMonad DetExt α} (h : MR m) (h' : MR m') : MR (if c then m else m') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption

theorem bindN_mem {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : β × σ} (h : x ∈ ((m >>= f) s).1) :
    ∃ y ∈ (m s).1, x ∈ (f y.1 y.2).1 := h

/-- `machineRestLift` changes only `machineStateRest`. -/
theorem mrl_out {f : MachineRestMonad Unit} {ms : MachineState} {x : Unit × MachineState} (h : x ∈ ((machineRestLift f : MachineMonad Unit) ms).1) :
    ∃ mr', x.2 = { ms with machineStateRest := mr' } := by
  unfold machineRestLift at h
  obtain ⟨a1, ha1, h1⟩ := bindN_mem h
  have e1 : a1 = (ms.machineStateRest, ms) := ha1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨a2, ha2, h2⟩ := bindN_mem h1
  obtain ⟨ha2a, ha2b⟩ := ha2
  obtain ⟨a3, ha3, h3⟩ := bindN_mem h2
  have e3 : a3 = ((), { a2.2 with machineStateRest := a2.1.2 }) := ha3
  have e4 : x = (a3.1, a3.2) := h3
  rw [e4, e3, ha2b]
  exact ⟨_, rfl⟩

/-- `doMachineOp (setDeadline d)` changes only `machineStateRest`. -/
theorem mr_setDeadline (d : Word64) : MR (doMachineOp (setDeadline d) : SMonad DetExt Unit) := fun σ x hx => by
  unfold doMachineOp at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.machineState, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨hy2a, hy2b⟩ := hy2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), { y2.2 with machineState := y2.1.2 }) := hy3
  have e4 : x = (y3.1, y3.2) := h3
  obtain ⟨mr', hm⟩ := mrl_out (f := _) (ms := σ.machineState) (x := y2.1) hy2a
  refine ⟨mr', ?_⟩
  rw [e4, e3, hy2b]
  show { σ with machineState := y2.1.2 } = _
  rw [hm]

theorem setNextInterrupt_mr : MR (setNextInterrupt : SMonad DetExt Unit) := by
  unfold setNextInterrupt
  dsimp only
  repeat' (first | apply mr_setDeadline | (refine MR.bindP ?_ fun _ => ?_) | apply MR.ite | exact Pres.gets _ | exact Pres.pure _ |
    exact Pres.threadGet _ _ | exact Pres.assertOpt _ | exact Pres.getsThe _)

/-! ### The unobserved fields: `reprogramTimer`, `machineStateRest`, and the equal-by-hypothesis `consumedTime`, `curSc` -/

/-- A state with these four fields replaced. -/
abbrev updF (s : State DetExt) (b : Bool) (c : Time) (cs : ObjRef) (r : MachineStateRest) : State DetExt :=
  { s with reprogramTimer := b, consumedTime := c, curSc := cs, machineState := { s.machineState with machineStateRest := r } }

theorem StatesEquivFor.updF {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (b b' : Bool) (c c' : Time) (cs cs' : ObjRef) (r r' : MachineStateRest) :
    StatesEquivFor P Q R S (updF s b c cs r) (updF t b' c' cs' r') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

/-- Replace the four fields in both runs: `consumedTime` must agree, `curSc` agree when readable. -/
theorem SchedEq.updF {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (b b' : Bool) {c c' : Time} (hc : c = c') {cs cs' : ObjRef}
    (hcs : (SubjectReads aag.policy aag.subject (aag.objAbs cs) ∨ SubjectReads aag.policy aag.subject (aag.objAbs cs')) → cs = cs')
    (r r' : MachineStateRest) : SchedEq aag (updF s b c cs r) (updF t b' c' cs' r') := fun c0 a0 =>
  { h c0 a0 with
    states := fun d hd => StatesEquivFor.updF ((h c0 a0).states d hd) b b' c c' cs cs' r r'
    consumedTime := hc
    curSc := hcs }

theorem AffectsEquiv.updF {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (b b' : Bool) (c c' : Time) (cs cs' : ObjRef)
    (r r' : MachineStateRest) : AffectsEquiv aag l (updF s b c cs r) (updF t b' c' cs' r') :=
  fun hc => StatesEquivFor.updF (h hc) b b' c c' cs cs' r r'

/-- A run that changes only `machineStateRest` and `reprogramTimer` is `SchedEq` and `AffectsEquiv` to its own start. -/
theorem self_updF (aag : PASA L) (l : L) (σ : State DetExt) (b : Bool) (r : MachineStateRest) :
    SchedEq aag σ (updF σ b σ.consumedTime σ.curSc r) ∧ AffectsEquiv aag l σ (updF σ b σ.consumedTime σ.curSc r) :=
  ⟨(SchedEq.refl aag σ).updF σ.reprogramTimer b rfl (fun _ => rfl) σ.machineState.machineStateRest r,
    (AffectsEquiv.refl aag l σ).updF σ.reprogramTimer b _ _ σ.curSc σ.curSc σ.machineState.machineStateRest r⟩

/-! ### `commitTime` -/

theorem scEx_getScActive (p : ObjRef) : ScEx p (getScActive p : SMonad DetExt Bool) :=
  ScEx.getsThe (fun sc => some (scActive sc)) (fun σ sc n hk => by
    unfold readScActive readSchedContext readObject
    simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn])

/-- The round-robin charge (`refillBudgetCheckRoundRobin` with the context pointer given). -/
def rrAt (p : ObjRef) (u : Time) : SMonad DetExt Unit := do
  updateRefillHd p fun refill => { refill with rAmount := refill.rAmount - u }
  updateRefillTl p fun refill => { refill with rAmount := refill.rAmount + u }

/-- `commitTime` without its final `consumedTime := 0`, the context pointer and the consumed time given. -/
def commitAt (csc : ObjRef) (u : Time) : SMonad DetExt Unit := do
  let active ← getScActive csc
  NonDet.when (active ∧ csc ≠ idleScPtr) (do
    NonDet.when (0 < u) (do
      let robin ← isRoundRobin csc
      if robin then rrAt csc u else refillBudgetCheckAt csc u)
    updateSchedContext csc fun sc => { sc with scConsumed := sc.scConsumed + u })

theorem scEx_commitAt (p : ObjRef) (u : Time) : ScEx p (commitAt p u) := by
  unfold commitAt rrAt isRoundRobin
  refine ScEx.bind (scEx_getScActive p) fun _ => ScEx.when ?_ _
  scx

theorem pres_getSC (p : ObjRef) : Pres (getSchedContext p : SMonad DetExt SchedContext) := by
  unfold getSchedContext
  refine Pres.bind (Pres.getsThe _) fun kobj => ?_
  cases kobj <;> first | exact Pres.pure _ | exact fun σ x hx => absurd (show x ∈ (∅ : Set (SchedContext × State DetExt)) from hx) (Set.notMem_empty _)

theorem pres_isRoundRobin (p : ObjRef) : Pres (isRoundRobin p : SMonad DetExt Bool) := by
  unfold isRoundRobin
  exact Pres.bind (pres_getSC p) fun _ => Pres.pure _

/-- **`commitTime` is `commitAt` and `consumedTime := 0`** (the reads of `curSc` and `consumedTime` happen before any write). -/
theorem commit_decomp {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((commitTime : SMonad DetExt Unit) σ).1) :
    ∃ y ∈ ((commitAt σ.curSc σ.consumedTime : SMonad DetExt Unit) σ).1, x.2 = { y.2 with consumedTime := 0 } := by
  unfold commitTime at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hs2 : y2.2 = σ := (getsThe_mem' (show y2 ∈ ((NonDet.getsThe (readScActive σ.curSc) : SMonad DetExt Bool) σ).1 from hy2)).2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : x = ((), { y3.2 with consumedTime := 0 }) := h3
  refine ⟨y3, ?_, by rw [e3]⟩
  unfold commitAt
  rw [hs2] at hy3
  refine ⟨y2, hy2, ?_⟩
  rw [hs2]
  dsimp only
  rcases when_memS hy3 with ⟨hc, hb⟩ | ⟨hc, e⟩
  · unfold NonDet.when
    rw [if_pos hc]
    obtain ⟨c1, hc1, h5⟩ := bind_mem hb
    have ec1 : c1 = (σ.consumedTime, σ) := hc1
    rw [ec1] at h5
    dsimp only at h5
    obtain ⟨d, hd, h6⟩ := bind_mem h5
    refine ⟨d, ?_, h6⟩
    rcases when_memS hd with ⟨hc0, hi⟩ | ⟨hc0, e0⟩
    · rw [if_pos hc0]
      obtain ⟨r1, hr1, hi2⟩ := bind_mem hi
      have hr1s : r1.2 = σ := pres_isRoundRobin _ σ r1 hr1
      refine ⟨r1, hr1, ?_⟩
      rw [hr1s] at hi2 ⊢
      try dsimp only at hi2 ⊢
      by_cases hrr : r1.1 = true
      · rw [if_pos hrr] at hi2 ⊢
        obtain ⟨g, hg, hrr2⟩ := bind_mem hi2
        have eg : g = (σ.curSc, σ) := hg
        rw [eg] at hrr2
        exact hrr2
      · rw [if_neg hrr] at hi2 ⊢
        obtain ⟨g, hg, hrr2⟩ := bind_mem hi2
        have eg : g = (σ.curSc, σ) := hg
        rw [eg] at hrr2
        exact hrr2
    · rw [if_neg hc0, e0]
      rfl
  · unfold NonDet.when
    rw [if_neg hc]
    exact e

/-- A scheduling-context-local monad on a readable context, in two `SchedEq` runs (`ScEx.rr` lifted from `ReadsEquiv`). -/
theorem ScEx.sched {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    ∃ o, x.1 = y.1 ∧ x.2 = updK s p o ∧ y.2 = updK t p o ∧ SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  have ht : t.kheap p = some (.schedContext sc n) := by rw [← kheap_eq_sched hS hp]; exact hk
  obtain ⟨a, ha, ex⟩ := hR.step s sc n hk x hx
  obtain ⟨b, hb, ey⟩ := hR.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := hR.det _ _ _ _ _ ha hb
  refine ⟨_, e1, ex, by rw [ey, e2], ?_, ?_⟩
  · rw [ex, ey, ← e2]
    exact fun c a' => (hS c a').write_same p (fun _ h => KernelObject.noConfusion h)
  · rw [ex, ey, ← e2]
    exact hA.write_same p (fun _ h => KernelObject.noConfusion h)

/-- A scheduling-context-local monad on a **silent** context is invisible to both equivalences. -/
theorem ScEx.silent {α : Type} (aag : PASA L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {σ : State DetExt}
    (hsil : Silent aag l p) (hs : ∃ sc n, σ.kheap p = some (.schedContext sc n)) {x : α × State DetExt} (hx : x ∈ (m σ).1) :
    ∃ o, x.2 = updK σ p o ∧ SchedEq aag σ x.2 ∧ AffectsEquiv aag l σ x.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  obtain ⟨a, -, ex⟩ := hR.step σ sc n hk x hx
  refine ⟨_, ex, fun c a' => ?_, ?_⟩
  · have hk' : (setCA σ c a').kheap p = some (.schedContext sc n) := hk
    have h1 := (ReadsEquiv.refl aag (setCA σ c a')).write_unobs (ko := .schedContext sc n) (ko' := .schedContext a n)
      (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h) hsil.1
    rw [updK_same hk'] at h1
    rw [ex]
    exact h1
  · have h2 := (AffectsEquiv.refl aag l σ).write_unobs (ko := .schedContext sc n) (ko' := .schedContext a n)
      (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h) hsil.2
    rw [updK_same hk] at h2
    rw [ex]
    exact h2

/-- **`commitTime`** in two runs whose current context is the same readable one, or silent in both. -/
theorem commit_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t)
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (Silent aag l s.curSc ∧ Silent aag l t.curSc))
    (hsx : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) (hst : ∃ sc n, t.kheap t.curSc = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((commitTime : SMonad DetExt Unit) s).1) (hy : y ∈ ((commitTime : SMonad DetExt Unit) t).1) :
    ∃ o o', x.2 = { updK s s.curSc o with consumedTime := 0 } ∧ y.2 = { updK t t.curSc o' with consumedTime := 0 } ∧
      SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨ys, hys, ex⟩ := commit_decomp hx
  obtain ⟨yt, hyt, ey⟩ := commit_decomp hy
  have hc : s.consumedTime = t.consumedTime := (hS 0 .resumeCurThread).consumedTime
  have fin : ∀ {o o' : KernelObject}, ys.2 = updK s s.curSc o → yt.2 = updK t t.curSc o' → SchedEq aag ys.2 yt.2 →
      AffectsEquiv aag l ys.2 yt.2 → ∃ o o', x.2 = { updK s s.curSc o with consumedTime := 0 } ∧
        y.2 = { updK t t.curSc o' with consumedTime := 0 } ∧ SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
    intro o o' h1 h2 h3 h4
    refine ⟨o, o', by rw [ex, h1], by rw [ey, h2], ?_, ?_⟩
    · rw [ex, ey]
      exact h3.updF ys.2.reprogramTimer yt.2.reprogramTimer rfl (fun hsr => by rw [h1, h2] at hsr ⊢; exact (hS 0 .resumeCurThread).curSc hsr)
        ys.2.machineState.machineStateRest yt.2.machineState.machineStateRest
    · rw [ex, ey]
      exact h4.updF ys.2.reprogramTimer yt.2.reprogramTimer 0 0 ys.2.curSc yt.2.curSc ys.2.machineState.machineStateRest yt.2.machineState.machineStateRest
  rcases hcl with ⟨hr, he⟩ | ⟨hs1, ht1⟩
  · have hyt' : yt ∈ ((commitAt s.curSc s.consumedTime : SMonad DetExt Unit) t).1 := by rw [he, hc]; exact hyt
    obtain ⟨o, -, e1, e2, h3, h4⟩ := (scEx_commitAt s.curSc s.consumedTime).sched aag l hS hA hr hsx hys hyt'
    exact fin (o := o) (o' := o) e1 (by rw [e2, he]) h3 h4
  · obtain ⟨o, e1, a1, b1⟩ := (scEx_commitAt s.curSc s.consumedTime).silent aag l hs1 hsx hys
    obtain ⟨o', e2, a2, b2⟩ := (scEx_commitAt t.curSc t.consumedTime).silent aag l ht1 hst hyt
    exact fin e1 e2 ((a1.symm.trans hS).trans a2) ((b1.symm.trans hA).trans b2)

end

end Fl4ProofsA64.P4
