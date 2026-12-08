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
import Fl4ProofsA64.P4.ConfRefill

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

/-! ### `switchSchedContext` -/

/-- The state after the first conditional of `switchSchedContext` (the flag is set when the context changes). -/
def sw5 (σ : State DetExt) (scp : ObjRef) : State DetExt := if scp ≠ σ.curSc then { σ with reprogramTimer := true } else σ

theorem sw5_eq (σ : State DetExt) (scp : ObjRef) :
    sw5 σ scp = updF σ (sw5 σ scp).reprogramTimer σ.consumedTime σ.curSc σ.machineState.machineStateRest := by
  unfold sw5; split_ifs <;> rfl

theorem sw5_frame (σ : State DetExt) (scp : ObjRef) : (sw5 σ scp).curThread = σ.curThread ∧ (sw5 σ scp).schedulerAction = σ.schedulerAction ∧
    (sw5 σ scp).curSc = σ.curSc ∧ (sw5 σ scp).kheap = σ.kheap := by
  unfold sw5; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sw5_flag (σ : State DetExt) (scp : ObjRef) : (sw5 σ scp).reprogramTimer = true ↔ (σ.reprogramTimer = true ∨ scp ≠ σ.curSc) := by
  unfold sw5; split_ifs with h <;> simp [h]

/-- The state after the first conditional of `switchSchedContext`: `scp ≠ curSc` sets the flag and runs the constant-bandwidth unblock check (`ConfRefill`). -/
def Sw1 (σ : State DetExt) (scp : ObjRef) (ρ : State DetExt) : Prop :=
  (scp = σ.curSc ∧ ρ = σ) ∨ (scp ≠ σ.curSc ∧ ∃ w ∈ ((ifConstantBandwidthRefillUnblockCheck (some scp) : SMonad DetExt Unit) { σ with reprogramTimer := true }).1, ρ = w.2)

theorem sw1_ex {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hsx : ∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) :
    ∃ sc n, σ.kheap scp = some (.schedContext sc n) := by
  rcases h with ⟨he, -⟩ | ⟨-, w, hw, -⟩
  · rw [he]; exact hsx
  · obtain ⟨sc, n, h⟩ := ifCB_ex hw
    exact ⟨sc, n, h⟩

theorem sw1_form {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hk : ∃ sc n, σ.kheap scp = some (.schedContext sc n)) :
    ∃ sc n sc', σ.kheap scp = some (.schedContext sc n) ∧ ρ = updK (sw5 σ scp) scp (.schedContext sc' n) ∧
      (scp ≠ σ.curSc → ubR scp σ.curTime sc sc') ∧ (scp = σ.curSc → sc' = sc) := by
  obtain ⟨sc, n, hk⟩ := hk
  rcases h with ⟨he, rfl⟩ | ⟨hne, w, hw, rfl⟩
  · refine ⟨sc, n, sc, hk, ?_, fun h => absurd he h, fun _ => rfl⟩
    unfold sw5; rw [if_neg (not_not.2 he), updK_same hk]
  · obtain ⟨sc', hR, ez⟩ := ubR_run scp σ.curTime { σ with reprogramTimer := true } sc n hk rfl rfl w hw
    refine ⟨sc, n, sc', hk, ?_, fun _ => hR, fun h => absurd h hne⟩
    unfold sw5; rw [if_pos hne]; exact ez

theorem sw1_frame {σ ρ : State DetExt} {scp : ObjRef} (h : Sw1 σ scp ρ) (hk : ∃ sc n, σ.kheap scp = some (.schedContext sc n))
    (hsx : ∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) :
    ρ.curThread = σ.curThread ∧ ρ.schedulerAction = σ.schedulerAction ∧ ρ.curSc = σ.curSc ∧
      (ρ.reprogramTimer = true ↔ σ.reprogramTimer = true ∨ scp ≠ σ.curSc) ∧ ∃ sc n, ρ.kheap ρ.curSc = some (.schedContext sc n) := by
  obtain ⟨sc, n, sc', hk, e, -, -⟩ := sw1_form h hk
  obtain ⟨c1, c2, c3, c4⟩ := sw5_frame σ scp
  subst e
  refine ⟨c1, c2, c3, sw5_flag σ scp, ?_⟩
  obtain ⟨sc0, n0, hq⟩ := hsx
  by_cases hq' : σ.curSc = scp
  · exact ⟨sc', n, by simp [updK, c3, c4, hq']⟩
  · exact ⟨sc0, n0, by simp [updK, c3, c4, Ne.symm hq', hq, hq']⟩

/-- **`switchSchedContext`, one run** (any context `scp`; the unblock check is `ConfRefill`): the context change sets the flag, `commitTime` runs `when` the flag, then `curSc := scp`. -/
theorem sw_out {σ : State DetExt} {xt : Tcb} {scp : ObjRef} (hk : σ.kheap σ.curThread = some (.tcb xt)) (hsp : xt.tcbSchedContext = some scp)
    {x : Unit × State DetExt} (hx : x ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1) :
    (∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) ∧ ∃ ρ, Sw1 σ scp ρ ∧
      ∃ z ∈ ((if ρ.reprogramTimer = true then commitTime else NonDet.pure ()) ρ : Set (Unit × State DetExt) × Prop).1,
        x.2 = { z.2 with curSc := scp } := by
  unfold switchSchedContext at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.curThread, σ) := hy2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨x3, hk3, e3⟩ := threadGet_memZ hy3
  have hx3 : x3 = xt := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans hk))
  subst hx3
  rw [e3, hsp] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hv4, hs4⟩ := assertOpt_memZ hy4
  have e4 : y4 = (scp, σ) := Prod.ext (Option.some.inj hv4).symm hs4
  rw [e4] at h4
  dsimp only at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨n5, hkc⟩ := getSC_mem hy5
  have hs5 : y5.2 = σ := pres_getSC _ σ y5 hy5
  rw [hs5] at h5
  refine ⟨⟨_, n5, hkc⟩, ?_⟩
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 : Sw1 σ scp y6.2 := by
    rcases when_memS hy6 with ⟨hc, hb⟩ | ⟨hc, e⟩
    · obtain ⟨m1, hm1, hm2⟩ := bind_mem hb
      have em1 : m1 = ((), { σ with reprogramTimer := true }) := hm1
      rw [em1] at hm2
      exact Or.inr ⟨hc, y6, hm2, rfl⟩
    · exact Or.inl ⟨not_not.1 hc, by rw [e]⟩
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 : y7 = (y6.2.reprogramTimer, y6.2) := hy7
  rw [e7] at h7
  dsimp only at h7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have ex : x = ((), { y8.2 with curSc := scp }) := h8
  exact ⟨y6.2, e6, y8, hy8, by rw [ex]⟩

/-- **The first conditional in two runs**: a readable context gets the same deterministic update (`ubR`), a silent one is invisible. -/
theorem sw1_eq (aag : PASA L) (l : L) {s t ρ1 ρ2 : State DetExt} {scp scp' : ObjRef} (hct : s.curTime = t.curTime)
    (h5 : SchedEq aag (sw5 s scp) (sw5 t scp') ∧ AffectsEquiv aag l (sw5 s scp) (sw5 t scp'))
    (hrd : (aag.canRead scp ∧ scp = scp' ∧ (scp ≠ s.curSc ↔ scp' ≠ t.curSc)) ∨ (Silent aag l scp ∧ Silent aag l scp'))
    (k1 : ∃ sc n, s.kheap scp = some (.schedContext sc n)) (k2 : ∃ sc n, t.kheap scp' = some (.schedContext sc n))
    (h1 : Sw1 s scp ρ1) (h2 : Sw1 t scp' ρ2) : SchedEq aag ρ1 ρ2 ∧ AffectsEquiv aag l ρ1 ρ2 := by
  obtain ⟨sc1, n1, sc1', hk1, e1, hR1, hE1⟩ := sw1_form h1 k1
  obtain ⟨sc2, n2, sc2', hk2, e2, hR2, hE2⟩ := sw1_form h2 k2
  have hb1 : (sw5 s scp).kheap scp = some (.schedContext sc1 n1) := by rw [(sw5_frame s scp).2.2.2]; exact hk1
  have hb2 : (sw5 t scp').kheap scp' = some (.schedContext sc2 n2) := by rw [(sw5_frame t scp').2.2.2]; exact hk2
  have hx : ((), updK (sw5 s scp) scp (.schedContext sc1' n1)) ∈ ((updateSchedContext scp (fun _ => sc1') : SMonad DetExt Unit) (sw5 s scp)).1 := by
    rw [updateSchedContext_eq _ hb1]; exact Set.mem_singleton _
  have hy : ((), updK (sw5 t scp') scp' (.schedContext sc2' n2)) ∈ ((updateSchedContext scp' (fun _ => sc2') : SMonad DetExt Unit) (sw5 t scp')).1 := by
    rw [updateSchedContext_eq _ hb2]; exact Set.mem_singleton _
  rw [e1, e2]
  rcases hrd with ⟨hr, rfl, hiff⟩ | ⟨hs1, hs2⟩
  · have hkk := kheap_eq_sched h5.1 hr
    rw [hb1, hb2] at hkk
    obtain ⟨rfl, rfl⟩ : sc1 = sc2 ∧ n1 = n2 := by cases hkk; exact ⟨rfl, rfl⟩
    have : sc1' = sc2' := by
      by_cases hne : scp ≠ s.curSc
      · exact ubR_det scp s.curTime _ _ _ (hR1 hne) (by rw [hct]; exact hR2 (hiff.1 hne))
      · have hne2 : ¬ scp ≠ t.curSc := fun h => hne (hiff.2 h)
        rw [hE1 (not_not.1 hne), hE2 (not_not.1 hne2)]
    subst this
    obtain ⟨o, -, ex, ey, hS', hA'⟩ := (ScEx.update scp (fun _ => sc1')).sched aag l h5.1 h5.2 hr ⟨_, _, hb1⟩ hx hy
    exact ⟨hS', hA'⟩
  · obtain ⟨o1, ex1, a1, b1⟩ := (ScEx.update scp (fun _ => sc1')).silent aag l hs1 ⟨_, _, hb1⟩ hx
    obtain ⟨o2, ex2, a2, b2⟩ := (ScEx.update scp' (fun _ => sc2')).silent aag l hs2 ⟨_, _, hb2⟩ hy
    exact ⟨(a1.symm.trans h5.1).trans a2, (b1.symm.trans h5.2).trans b2⟩

/-- **`switchSchedContext` in two runs.** Premises ([S] and named): the flag
`reprogramTimer ∨ scp ≠ curSc` is the same in both runs (the accounting channel above); `hct`: the current thread and its context are the same readable ones, or all silent;
`hcl`: the current context is the same readable one, or silent in both. -/
theorem sw_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) {xs xt : Tcb} {scp scp' : ObjRef}
    (hks : s.kheap s.curThread = some (.tcb xs)) (hkt : t.kheap t.curThread = some (.tcb xt))
    (hps : xs.tcbSchedContext = some scp) (hpt : xt.tcbSchedContext = some scp')
    (hct : (s.curThread = t.curThread ∧ aag.canRead s.curThread ∧ aag.canRead scp) ∨
      (Silent aag l s.curThread ∧ Silent aag l t.curThread ∧ Silent aag l scp ∧ Silent aag l scp'))
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (Silent aag l s.curSc ∧ Silent aag l t.curSc))
    (hflag : (s.reprogramTimer = true ∨ scp ≠ s.curSc) ↔ (t.reprogramTimer = true ∨ scp' ≠ t.curSc))
    {x y : Unit × State DetExt} (hx : x ∈ ((switchSchedContext : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((switchSchedContext : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.curThread = s.curThread ∧ y.2.curThread = t.curThread ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction := by
  obtain ⟨hsx, ρ1, hρ1, z1, hz1, ex⟩ := sw_out hks hps hx
  obtain ⟨hst, ρ2, hρ2, z2, hz2, ey⟩ := sw_out hkt hpt hy
  have hc : s.consumedTime = t.consumedTime := (hS 0 .resumeCurThread).consumedTime
  have hcs : (SubjectReads aag.policy aag.subject (aag.objAbs scp) ∨ SubjectReads aag.policy aag.subject (aag.objAbs scp')) → scp = scp' := by
    rcases hct with ⟨hc0, hrd, -⟩ | ⟨-, -, hs1, hs2⟩
    · have e := kheap_eq_sched hS hrd
      rw [← hc0] at hkt
      rw [hks, hkt] at e
      have hxx : xs = xt := KernelObject.tcb.inj (Option.some.inj e)
      subst hxx
      rw [hps] at hpt
      exact fun _ => Option.some.inj hpt
    · exact fun h => h.elim (fun h => absurd h hs1.1) (fun h => absurd h hs2.1)
  have h5 : SchedEq aag (sw5 s scp) (sw5 t scp') ∧ AffectsEquiv aag l (sw5 s scp) (sw5 t scp') := by
    rw [sw5_eq s scp, sw5_eq t scp']
    exact ⟨hS.updF _ _ hc (hS 0 .resumeCurThread).curSc _ _, hA.updF _ _ _ _ _ _ _ _⟩
  have fin : ∀ z1 z2 : Unit × State DetExt, SchedEq aag z1.2 z2.2 → AffectsEquiv aag l z1.2 z2.2 →
      SchedEq aag { z1.2 with curSc := scp } { z2.2 with curSc := scp' } ∧ AffectsEquiv aag l { z1.2 with curSc := scp } { z2.2 with curSc := scp' } :=
    fun z1 z2 h3 h4 => ⟨h3.updF z1.2.reprogramTimer z2.2.reprogramTimer (c := z1.2.consumedTime) (c' := z2.2.consumedTime)
        (h3 0 .resumeCurThread).consumedTime hcs z1.2.machineState.machineStateRest z2.2.machineState.machineStateRest,
      h4.updF z1.2.reprogramTimer z2.2.reprogramTimer _ _ scp scp' z1.2.machineState.machineStateRest z2.2.machineState.machineStateRest⟩
  have hk1 := sw1_ex hρ1 hsx
  have hk2 := sw1_ex hρ2 hst
  have hrd : (aag.canRead scp ∧ scp = scp' ∧ (scp ≠ s.curSc ↔ scp' ≠ t.curSc)) ∨ (Silent aag l scp ∧ Silent aag l scp') := by
    rcases hct with ⟨-, -, hr2⟩ | ⟨-, -, hs1, hs2⟩
    · have hsc := hcs (Or.inl hr2)
      refine Or.inl ⟨hr2, hsc, ?_⟩
      subst hsc
      rcases hcl with ⟨-, he⟩ | ⟨hs1, ht1⟩
      · rw [he]
      · exact ⟨fun _ h => ht1.1 (h ▸ hr2), fun _ h => hs1.1 (h ▸ hr2)⟩
    · exact Or.inr ⟨hs1, hs2⟩
  have hct' : s.curTime = t.curTime := (hS 0 .resumeCurThread).curTime
  obtain ⟨hS1, hA1⟩ := sw1_eq aag l hct' h5 hrd hk1 hk2 hρ1 hρ2
  obtain ⟨fc1, fa1, fcs1, frp1, fk1⟩ := sw1_frame hρ1 hk1 hsx
  obtain ⟨fc2, fa2, fcs2, frp2, fk2⟩ := sw1_frame hρ2 hk2 hst
  by_cases hf : ρ1.reprogramTimer = true
  · have hf' : ρ2.reprogramTimer = true := frp2.2 (hflag.1 (frp1.1 hf))
    rw [if_pos hf] at hz1
    rw [if_pos hf'] at hz2
    have hcl' : (aag.canRead ρ1.curSc ∧ ρ1.curSc = ρ2.curSc) ∨ (Silent aag l ρ1.curSc ∧ Silent aag l ρ2.curSc) := by
      rw [fcs1, fcs2]; exact hcl
    obtain ⟨o, o', e1, e2, h3, h4⟩ := commit_rr aag l hS1 hA1 hcl' fk1 fk2 hz1 hz2
    obtain ⟨g1, g2⟩ := fin z1 z2 h3 h4
    rw [ex, ey]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact fc1
    · rw [e2]; exact fc2
    · rw [e1]; exact fa1
    · rw [e2]; exact fa2
  · have hf' : ¬ ρ2.reprogramTimer = true := fun h => hf (frp1.2 (hflag.2 (frp2.1 h)))
    rw [if_neg hf] at hz1
    rw [if_neg hf'] at hz2
    have e1 : z1 = ((), ρ1) := pure_mem hz1
    have e2 : z2 = ((), ρ2) := pure_mem hz2
    obtain ⟨g1, g2⟩ := fin z1 z2 (by rw [e1, e2]; exact hS1) (by rw [e1, e2]; exact hA1)
    rw [ex, ey]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact fc1
    · rw [e2]; exact fc2
    · rw [e1]; exact fa1
    · rw [e2]; exact fa2

/-- The end of `scAndTimer`: `setNextInterrupt` and the flag reset change only unobserved fields. -/
theorem tail_self (aag : PASA L) (l : L) (ρ : State DetExt) {z : Unit × State DetExt}
    (hz : z ∈ (((NonDet.gets fun s : State DetExt => s.reprogramTimer) >>= fun reprogram =>
      NonDet.when reprogram (setNextInterrupt >>= fun _ => NonDet.modify fun s : State DetExt => { s with reprogramTimer := false }) :
      SMonad DetExt Unit) ρ).1) :
    SchedEq aag ρ z.2 ∧ AffectsEquiv aag l ρ z.2 ∧ z.2.curThread = ρ.curThread ∧ z.2.schedulerAction = ρ.schedulerAction := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hz
  have e1 : y1 = (ρ.reprogramTimer, ρ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rcases when_memS h1 with ⟨hc, hb⟩ | ⟨hc, e⟩
  · obtain ⟨y2, hy2, h2⟩ := bind_mem hb
    obtain ⟨r, hr⟩ := setNextInterrupt_mr ρ y2 hy2
    have ez : z = ((), { y2.2 with reprogramTimer := false }) := h2
    rw [ez, hr]
    obtain ⟨a, b⟩ := self_updF aag l ρ false r
    exact ⟨a, b, rfl, rfl⟩
  · rw [e]
    exact ⟨SchedEq.refl _ _, AffectsEquiv.refl _ _ _, rfl, rfl⟩

/-- **`scAndTimer` in two runs** (premises as `sw_rr`). -/
theorem scAndTimer_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) {xs xt : Tcb} {scp scp' : ObjRef}
    (hks : s.kheap s.curThread = some (.tcb xs)) (hkt : t.kheap t.curThread = some (.tcb xt))
    (hps : xs.tcbSchedContext = some scp) (hpt : xt.tcbSchedContext = some scp')
    (hct : (s.curThread = t.curThread ∧ aag.canRead s.curThread ∧ aag.canRead scp) ∨
      (Silent aag l s.curThread ∧ Silent aag l t.curThread ∧ Silent aag l scp ∧ Silent aag l scp'))
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (Silent aag l s.curSc ∧ Silent aag l t.curSc))
    (hflag : (s.reprogramTimer = true ∨ scp ≠ s.curSc) ↔ (t.reprogramTimer = true ∨ scp' ≠ t.curSc))
    {x y : Unit × State DetExt} (hx : x ∈ ((scAndTimer : SMonad DetExt Unit) s).1) (hy : y ∈ ((scAndTimer : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.curThread = s.curThread ∧ y.2.curThread = t.curThread ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction := by
  unfold scAndTimer at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨b, hb, g1⟩ := bind_mem hy
  obtain ⟨h5, h6, hc1, hc2, ha1, ha2⟩ := sw_rr aag l hS hA hks hkt hps hpt hct hcl hflag ha hb
  obtain ⟨e1, f1, c1, s1⟩ := tail_self aag l a.2 h1
  obtain ⟨e2, f2, c2, s2⟩ := tail_self aag l b.2 g1
  exact ⟨(e1.symm.trans h5).trans e2, (f1.symm.trans h6).trans f2, by rw [c1, hc1], by rw [c2, hc2], by rw [s1, ha1], by rw [s2, ha2]⟩

end

end Fl4ProofsA64.P4
