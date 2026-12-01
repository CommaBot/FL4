/-
P3 (aarch64, A64-P3-MCS gen 3): **`SchedSRA`'s frames**: the `stable` / `notQueued` laws of the IPC line's
`SchedHypsA` / `SchedOpsEA` for `SR := SchedSRA` (x86 `P3/SchedRel`'s `SchedRel.stable` / `stableW`, `P3/IpcSchedInst`'s
`SchedRel.stableE`, with `ScInv.Inv.stable`'s side condition).

* **`NoBlockESc`** — the IPC line's gen-5 `NoBlockE` (ruling 22:14Z, the agreed 3-branch body, verbatim), with its
  ingredients `releasedSc` / `inClassRSc` / `RelIfBoundSc` (the IPC line's `released` / `inClassR` / `RelIfBound`,
  `P3/SchedOpsA`, identical bodies). IPC gen 5 has not committed `NoBlockE` yet; these local copies (an `Sc*A` file, not
  an IPC-named one) are to be unified with the IPC definitions at the join (`rfl`: same bodies).
* **`SStepA σ σ'`** — what a step of the IPC code may change of what `SchedSRA` reads of the spec: nothing of the
  scheduler scalars, action, queues and SC objects; TCBs keep their SC, domain and priority (the IPC line's
  `NtfnStep` / `EpStep` both imply it: they change TCBs only by `{ x with tcbState, tcbArch }` and keep SC objects).
* **`SReadA Z m s σ a`** — the FL4 words `SchedSRA` reads, but the thread-state words: every word of every node of
  `Z.Cs`, the domain words, the TCBs' affinity / priority / domain / SC / `IN_QUEUES` / `Sched`-link words, the SC
  objects. The IPC code's write sets (`NWrite`, `EWrite`) are outside it (they write state / block / badge /
  registers / `Ep` links / notification and endpoint words).
* **`SchedSRA.stable`** — FL4 writes outside `SReadA`, an `SStepA` spec step that blocks no thread
  (`NoBlockESc`), FL4's state words related to the spec's states after (the IPC relations' `TcbRel1.st` /
  `TcbRelE.st` at the end state) ⇒ `SchedSRA` after. `NoBlockESc` keeps the spec queues runnable (`RunQA`): branch 3
  (`Inactive` from a non-runnable state) never hits a queued thread.
* (gen 8) **`SchedSRA.stableR`** (the body of `stable`, taking `RunQA` / `RdA` after) and **`SchedSRA.block`** (the
  `block` law, x86 `SchedHyps.block`): the blocked thread is in no queue and has `RelIfBound`; every other TCB keeps
  its state with `inClassR` reflected back (stronger than IPC's `block` frame, which lets faults change: handoff).
* **`SchedSRA.notQueued`** — the `notQueued` law: a TCB that is not runnable is in no spec queue.
* **`RdA`** / **`RdA.step`** / `RelIfBoundSc.step` (Architect 22:35Z, for the IPC line's gen-6 `SchedOpsEA.rd`; x86
  `ScInv.Inv.rd`, l4v `released_ipc_queues`): a TCB in `inClassR` has `RelIfBound`; it survives every `SStepA` step
  that blocks no thread (this is what `NoBlockESc`'s branch conditions are for). `RdA` becomes a `SchedSRA` field in
  gen 4 (`rd` is then its projection).

No named premise.
-/
import Fl4ProofsA64.P3.ScSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side: `NoBlockE` (local copy) and the step -/

section SpecDefs
open Fl4SpecA64 Fl4Spec

/- `releasedSc` / `inClassRSc` / `RelIfBoundSc` / `RdA` are in `ScSchedA` since gen 4 (`RdA` is a `SchedSRA` field). -/

/-- **The IPC line's gen-5 `NoBlockE`** (ruling 22:14Z, the agreed 3-branch body). -/
def NoBlockESc (σ σ' : State Unit) : Prop :=
  ∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) →
    (y.tcbState = x.tcbState ∧ (inClassRSc y.tcbState y.tcbFault → inClassRSc x.tcbState x.tcbFault)) ∨
    (runnable y.tcbState = true ∧ x.tcbState ≠ .idleThreadState ∧
      (inClassRSc x.tcbState x.tcbFault ∨ RelIfBoundSc σ p)) ∨
    (y.tcbState = .inactive ∧ runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)

/-- A runnable TCB stays runnable across a step that blocks no thread. -/
theorem NoBlockESc.run_keep {σ σ' : State Unit} (hb : NoBlockESc σ σ') {p : ObjRef} {x y : Tcb}
    (h1 : σ.kheap p = some (.tcb x)) (h2 : σ'.kheap p = some (.tcb y)) (hr : runnable x.tcbState = true) :
    runnable y.tcbState = true := by
  rcases hb p x y h1 h2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e]; exact hr
  · exact e
  · rw [hr] at e; cases e

/-- **What an IPC step may change of what `SchedSRA` reads of the spec** (module docstring). -/
structure SStepA (σ σ' : State Unit) : Prop where
  fix : Fl4ProofsA64.P3.Sched.SFixA σ σ'
  act : σ'.schedulerAction = σ.schedulerAction
  rq : σ'.readyQueues = σ.readyQueues
  rel : σ'.releaseQueue = σ.releaseQueue
  sc : ∀ p x n, σ.kheap p = some (.schedContext x n) → σ'.kheap p = σ.kheap p
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
    y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority
  /-- No SC object appears (gen 3, for `rd`). -/
  scBack : ∀ p x n, σ'.kheap p = some (.schedContext x n) → σ.kheap p = σ'.kheap p
  /-- No TCB appears (gen 3, for `rd`). -/
  tcbBack : ∀ p y, σ'.kheap p = some (.tcb y) → ∃ x, σ.kheap p = some (.tcb x)
  /-- (gen 5, for `ScInvA`) No notification appears, and a notification keeps its SC (IPC's `NtfnStep` / `EpStep`). -/
  ntfnBack : ∀ p y, σ'.kheap p = some (.notification y) → ∃ x, σ.kheap p = some (.notification x) ∧
    y.ntfnSc = x.ntfnSc

/-- The spec queues stay runnable across an `SStepA` step that blocks no thread. -/
theorem RunQA.step {σ σ' : State Unit} (h : Fl4ProofsA64.P3.Sched.RunQA σ) (hS : SStepA σ σ')
    (hb : NoBlockESc σ σ') : Fl4ProofsA64.P3.Sched.RunQA σ' := by
  have k : ∀ t, (∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true) →
      ∃ y, σ'.kheap t = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro t ⟨x, hx, hr⟩
    obtain ⟨y, hy, -⟩ := hS.tcb t x hx
    exact ⟨y, hy, hb.run_keep hx hy hr⟩
  refine ⟨fun d p t ht => k t (h.1 d p t ?_), fun t ht => k t (h.2 t ?_)⟩
  · rw [← hS.rq]; exact ht
  · rw [← hS.rel]; exact ht

/-- `RelIfBound` of a TCB survives an `SStepA` step. -/
theorem RelIfBoundSc.step {σ σ' : State Unit} {p : ObjRef} {x0 : Tcb} (h : RelIfBoundSc σ p) (hS : SStepA σ σ')
    (hk : σ.kheap p = some (.tcb x0)) : RelIfBoundSc σ' p := by
  intro x scp y n h1 h2 h3 h4 h5
  obtain ⟨y0, hy0, e1, -⟩ := hS.tcb p x0 hk
  rw [hy0] at h1
  injection h1 with h1; injection h1 with h1
  subst h1
  have h3' : σ.kheap scp = some (.schedContext y n) := by rw [hS.scBack scp y n h3]; exact h3
  have := h x0 scp y n hk (by rw [← e1]; exact h2) h3' h4 (by rw [← hS.rel]; exact h5)
  unfold releasedSc at this ⊢
  rw [hS.fix.curTime]; exact this

/-- **`RdA` survives an `SStepA` step that blocks no thread** (`NoBlockESc`'s three branches: the state kept with
`inClassR` reflected back, a wake from `inClassR` or with a released SC, a fall to `Inactive`, outside `inClassR`). -/
theorem RdA.step {σ σ' : State Unit} (h : RdA σ) (hS : SStepA σ σ') (hb : NoBlockESc σ σ') : RdA σ' := by
  intro u y hy hcls
  obtain ⟨x, hx⟩ := hS.tcbBack u y hy
  rcases hb u x y hx hy with ⟨-, hc⟩ | ⟨-, -, hc | hc⟩ | ⟨e, -, -⟩
  · exact (h u x hx (hc hcls)).step hS hx
  · exact (h u x hx hc).step hS hx
  · exact hc.step hS hx
  · exfalso
    rcases hcls with hc | ⟨_, hc⟩ | ⟨_, _, hc, -⟩ | ⟨_, _, _, hc⟩ <;> rw [e] at hc <;> simp [runnable] at hc

/-- (gen 5) `ScInvA` survives an `SStepA` step (SC objects kept and none appear; notifications keep their SC). -/
theorem ScInvA.step {m : Fl4SpecA64.McState} {σ σ' : State Unit} (h : Fl4ProofsA64.P3.Sched.ScInvA m σ)
    (hS : SStepA σ σ') :
    Fl4ProofsA64.P3.Sched.ScInvA m σ' := by
  have hR := h.relKeep hS.rel (fun u _ x hx => let ⟨y, h1, h2, _⟩ := hS.tcb u x hx; ⟨y, h1, h2⟩)
    (fun _ _ x p hx hp => by
      obtain ⟨y, n, hy, -⟩ := h.back _ x p hx hp
      exact hS.sc p y n hy)
  refine ⟨fun p y n hy => ?_, fun p y n hy => ?_, fun q x hx => ?_, fun q x hx => ?_, hR.1, hR.2,
    fun u y p hy hp => ?_, fun u y p hy hp => ?_⟩
  rotate_right 2
  · obtain ⟨x, hx⟩ := hS.tcbBack u y hy
    obtain ⟨y', h1, h2, -⟩ := hS.tcb u x hx
    rw [hy] at h1; cases h1
    obtain ⟨w, n, hw, hb⟩ := h.back u x p hx (by rw [← h2]; exact hp)
    exact ⟨w, n, by rw [hS.sc p w n hw]; exact hw, hb⟩
  · obtain ⟨x, hx⟩ := hS.tcbBack u y hy
    obtain ⟨y', h1, h2, -⟩ := hS.tcb u x hx
    rw [hy] at h1; cases h1
    exact h.tcbScNotIdle u x p hx (by rw [← h2]; exact hp)
  · exact h.refills p y n ((hS.scBack p y n hy).trans hy)
  · exact h.rr p y n ((hS.scBack p y n hy).trans hy)
  · obtain ⟨x0, h0, e⟩ := hS.ntfnBack q x hx; rw [e]; exact h.ntfnIdle q x0 h0
  · obtain ⟨x0, h0, e⟩ := hS.ntfnBack q x hx; rw [e]; exact h.ntfnIdleOf q x0 h0

end SpecDefs

/-! ## The FL4 side -/

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The FL4 words `SchedSRA` reads, but the thread-state words** (module docstring). -/
def SReadA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) (a : U64) : Prop :=
  (∃ c ∈ Z.Cs, ∃ o : U64, o.val < 4288 ∧ a = L.nodeAt s c o) ∨ a = wa (L.ksb s) 8#u64 ∨
    a = wa (L.ksb s) 16#u64 ∨
    (∃ t ∈ Z.T, ∃ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) ∧ a = wa t K) ∨
    ScFootA Z.C m σ a

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (gen 8) **`SchedSRA` across an `SStepA` step given the spec queues' runnability and `RdA` after** (the body of
`SchedSRA.stable`, shared with `SchedSRA.block`). -/
theorem SchedSRA.stableR {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') (hrun : RunQA σ') (hrd : RdA σ') : SchedSRA st Z m κ s' σ' := by
  have keep : ∀ a, Aligned a → SReadA st Z m s σ a → L.mem s' a = L.mem s a :=
    fun a ha hr => hw.mem_eq ha (fun h => hW a h hr)
  have hT := H.core.tcbs
  have tK : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    refine keep _ ?_ (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, K, hK, rfl⟩))))
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact field_aligned (hT t ht) (by simp) (by simp)
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) :=
    fun c hc o ho h8 => keep _ (nodeAt_aligned (H.core.nodes c hc) ho h8) (Or.inl ⟨c, hc, o, ho, rfl⟩)
  have hkb := H.ksb_al
  have hf := H.ksFit
  have gK : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK
    have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rcases hK with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun y hy => ⟨tK y hy 3480#u64 (by simp), tK y hy 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun y hy => tK y hy 3592#u64 (by simp))
      (fun y hy => tK y hy 3520#u64 (by simp)) (fun y hy => tK y hy 3448#u64 (by simp))
  have hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := fun c hc => by
    obtain ⟨x, n, hk, -⟩ := H.scr.sc c hc
    exact hS.sc _ x n hk
  exact H.rebuild (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 _ => nK c hc o (by omega) h2) gK
    (fun t ht K hK => tK t ht K (by rcases hK with h | h | h | h <;> simp [h]))
    (fun a ha hf => keep a ha (Or.inr (Or.inr (Or.inr (Or.inr hf)))))
    hkc
    (fun _ _ x hx => hS.tcb _ x hx) hS.fix
    (by
      rw [hS.act, nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    (fun u hu => H.actOn u (by rw [← hS.act]; exact hu)) hrd (H.inv.step hS)
    hcore (fun p hp => by rw [hS.rq]; exact H.rest.rq p hp) (fun d p hd => by rw [hS.rq]; exact H.rest.rqDom d p hd)
    hS.rel hrun

/-- **`SchedHypsA.stable` / `SchedOpsEA.stable` for `SchedSRA`** (x86 `SchedRel.stable` / `stableE`; module
docstring): FL4 writes outside `SReadA`, the spec takes an `SStepA` step blocking no thread, FL4's state words are
the spec's states after. -/
theorem SchedSRA.stable {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') (hb : NoBlockESc σ σ') : SchedSRA st Z m κ s' σ' :=
  H.stableR hw hW hS (H.run.step hS hb) (H.rd.step hS hb)

/-- (gen 8) **`SchedHypsA.block` for `SchedSRA`** (x86 `SchedHyps.block` via `SchedRel.stable`): blocking a thread
`p` that is in no spec queue and has `RelIfBound`, while every other TCB keeps its state with `inClassR` reflected
back (NoBlockE's first branch). The IPC contract's frame (`y.tcbState = x.tcbState` only, `NtfnStep` letting faults
change) does not suffice: a thread blocked on send with a timeout fault and no released SC whose fault is cleared
enters `inClassR` without `RelIfBound` (handoff, stop-first). -/
theorem SchedSRA.block {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') {p : Fl4SpecA64.ObjRef} (hnq : (∀ d q, p ∉ σ.readyQueues d q) ∧ p ∉ σ.releaseQueue)
    (hrib : RelIfBoundSc σ p)
    (hk : ∀ u x y, σ.kheap u = some (.tcb x) → σ'.kheap u = some (.tcb y) → u ≠ p →
      y.tcbState = x.tcbState ∧ (inClassRSc y.tcbState y.tcbFault → inClassRSc x.tcbState x.tcbFault)) :
    SchedSRA st Z m κ s' σ' := by
  have k : ∀ u, u ≠ p → (∃ x, σ.kheap u = some (.tcb x) ∧ Fl4SpecA64.runnable x.tcbState = true) →
      ∃ y, σ'.kheap u = some (.tcb y) ∧ Fl4SpecA64.runnable y.tcbState = true := by
    rintro u hu ⟨x, hx, hr⟩
    obtain ⟨y, hy, -⟩ := hS.tcb u x hx
    exact ⟨y, hy, by rw [(hk u x y hx hy hu).1]; exact hr⟩
  refine H.stableR hw hW hS ⟨fun d q u hu => ?_, fun u hu => ?_⟩ ?_
  · rw [hS.rq] at hu
    exact k u (fun e => hnq.1 d q (e ▸ hu)) (H.run.1 d q u hu)
  · rw [hS.rel] at hu
    exact k u (fun e => hnq.2 (e ▸ hu)) (H.run.2 u hu)
  · intro u y hy hcls
    obtain ⟨x, hx⟩ := hS.tcbBack u y hy
    by_cases e : u = p
    · subst e; exact hrib.step hS hx
    · exact (H.rd u x hx ((hk u x y hx hy e).2 hcls)).step hS hx

/-- **`SchedHypsA.notQueued` for `SchedSRA`**: a TCB that is not runnable is in no spec queue. -/
theorem SchedSRA.notQueued {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (hk : σ.kheap p = some (.tcb x))
    (hr : Fl4SpecA64.runnable x.tcbState = false) : (∀ d q, p ∉ σ.readyQueues d q) ∧ p ∉ σ.releaseQueue := by
  have k : ∀ y, σ.kheap p = some (.tcb y) → Fl4SpecA64.runnable y.tcbState = true → False := by
    intro y hy hr'
    rw [hk] at hy
    injection hy with hy; injection hy with hy
    subst hy; rw [hr] at hr'; cases hr'
  refine ⟨fun d q hm => ?_, fun hm => ?_⟩
  · obtain ⟨y, hy, hr'⟩ := H.run.1 d q p hm; exact k y hy hr'
  · obtain ⟨y, hy, hr'⟩ := H.run.2 p hm; exact k y hy hr'

end

end

end Fl4ProofsA64.P3.Sched
