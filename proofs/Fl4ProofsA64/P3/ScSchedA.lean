/-
P3 (aarch64, A64-P3-MCS gen 2, gen 3): **`schedule_tcb` refines `set_thread_state_act`** over the scheduler relation
with the SC relation (x86 `P3/SchedTcb`'s `schedulable_eq` / `SchedRel.set_action` / `schedule_tcb_refines`,
ported), the `scheduleTcb` contract of the IPC line's `SchedOpsA` / `SchedOpsEA`.

* **`SchedSRA st Z m κ s σ`** — the `SR` the scheduler contracts are proved for (ruling 21:31Z item 2): `JAtZA`'s
  scheduler part (`SchedRelA`, `SchedRestA`, and the placement facts of `JAtZA` they need: `thT`, `place`, `csN`,
  `ksFit`, `curT`) ∧ `ScStateRelA` ∧ `ScPlacedA`, plus (gen 3, ruling 22:14Z) the multi-core queue relation
  **`core : SchedCoreA`** (`P3/ScCoreA`, every core's ready / release lists and bits; x86 `SchedRel.lists`), `curOn`
  (the current thread is on the current core: x86 `SchedCore.aff` at the current thread) and the spec's `runQ` /
  `runR` (l4v `valid_ready_qs` / `valid_release_q`'s runnable part, x86 P1 `runQ` / `runR` read through `SchedRelA.tcb`).
  Gen 2's `relCur` field is now **`SchedSRA.relCur`**, a projection (`SchedCoreA.relBit` at the current thread,
  `curOn`, `SchedRestA.rel`). `JAtZA.toSchedSRA` builds it from `JAtZA` and A64 P1's `SchedQueuesInvX`.
* **`SchedSRA.rebuild`** (gen 3): `SchedSRA` after a step that keeps what the relation reads outside the queues
  (node words below the IPI word of every core, the domain words, the TCBs' affinity / priority / domain / SC words,
  the SC objects, the spec's scheduler scalars), with new queue lists `Q'`.
* **`stsActA`** — the outcome of l4v's `set_thread_state_act` (the IPC line's `NtfnSpecA.stsAct`, the same text:
  `rfl` at the join).
* **`is_schedulable_eqA`** (FL4's `is_schedulable` as a decision of its words) and **`schedulable_eqA`** (x86
  `schedulable_eq`): it is the spec's `schedulable` of a thread of `Z.T` whose release bit is related.
* **`SchedSRA.set_action`** (x86 `SchedRel.set_action`): writing the current core's `SCHED_ACTION` word keeps
  `SchedSRA` with the spec's action replaced by the word's (`actOfA`).
* **`schedule_tcb_refinesA`** (x86 `schedule_tcb_refines`, `SchedHyps.scheduleTcb`): `sched::schedule_tcb t` writes at
  most the action word (`WritesIn … (· = action word)`, from which the IPC footprints' `FootEq` follows) and
  `SchedSRA` holds of `stsActA σ (specPtr t)` after.

Gen 4 (ruling 22:45Z): `sch` is the state-free **`SchedRelNoStA`** (`SchedRelA` without its state-code conjunct;
`SchedRelA.noSt` / `SchedRelNoStA.withSt` with **`StEqA`**), and `SchedSRA` gains **`rd : RdA σ`** and **`actOn`** (a
switch target is a TCB of the current core); `schedulable_eqA` / `schedule_tcb_refinesA` take `StEqA`.

Gen 6 (ruling 23:44Z): `SchedSRA` is **`SchedSRN`** (every field but `rd`) extended with `rd`; **`SchedSRN.rebuildG`**
(gen 5's `rebuildS` without `rd`, new release lists `R'`, the TCBs' SC words given); `ScInvA` gains `relSc` /
`sorted` / `back` (x86 `Inv.rel` / `sorted` / `back`, **`specRtA`** = x86 `specRt`); `scPart` / `relOn` /
`ksb_al` / `tcb_ks` are stated on `SchedSRN`.

No named premise. `curOn` is the one field that is not a projection of `JAtZA` / P1's queue invariant: FL4's
`migrate_tcb` may move the current thread's affinity mid-entry (open question for the join).
-/
import Fl4ProofsA64.P3.ScCoreA
import Fl4ProofsA64.P3.FrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec side -/

section Spec
open Fl4SpecA64

/-- The outcome of `set_thread_state_act t` (= the IPC line's `stsAct`). -/
def stsActA (σ : State Unit) (t : ObjRef) : State Unit :=
  if t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true
  then { σ with schedulerAction := .chooseNewThread } else σ

theorem stsActA_eq_self {σ : State Unit} {t : ObjRef}
    (h : ¬ (t = σ.curThread ∧ σ.schedulerAction = .resumeCurThread ∧ ¬ schedulable t σ = true)) :
    stsActA σ t = σ := by
  unfold stsActA; simp only [h, ↓reduceIte]

/-- (gen 3) The scheduler scalars of the spec a step keeps. -/
structure SFixA (σ σ' : State Unit) : Prop where
  curThread : σ'.curThread = σ.curThread
  curSc : σ'.curSc = σ.curSc
  idleThread : σ'.idleThread = σ.idleThread
  curTime : σ'.curTime = σ.curTime
  consumedTime : σ'.consumedTime = σ.consumedTime
  reprogramTimer : σ'.reprogramTimer = σ.reprogramTimer
  curDomain : σ'.curDomain = σ.curDomain
  domainTime : σ'.domainTime = σ.domainTime

theorem SFixA.refl (σ : State Unit) : SFixA σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The spec's queues hold runnable TCBs only (l4v `valid_ready_qs` / `valid_release_q`, runnable part). -/
def RunQA (σ : State Unit) : Prop :=
  (∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true) ∧
  (∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true)

end Spec

section SpecRd
open Fl4SpecA64 Fl4Spec

/-- The IPC line's `released` (l4v `released_sc`), identical body (gen 4: moved here from `ScStableA`). -/
def releasedSc (σ : State Unit) (y : SchedContext) : Prop :=
  refillReady σ.curTime (refillHd y) = true ∧ refillSufficient 0 (refillHd y) = true

/-- The IPC line's `inClassR`, identical body. -/
def inClassRSc (ts : ThreadState) (f : Option Fault) : Prop :=
  runnable ts = true ∨ (∃ n, ts = .blockedOnNotification n) ∨
    (∃ e d, ts = .blockedOnSend e d ∧ ∀ b, f ≠ some (.timeout b)) ∨ (∃ e r d, ts = .blockedOnReceive e r d)

/-- The IPC line's `RelIfBound`, identical body. -/
def RelIfBoundSc (σ : State Unit) (p : ObjRef) : Prop :=
  ∀ x scp y n, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some scp →
    σ.kheap scp = some (.schedContext y n) → scActive y = true → p ∉ σ.releaseQueue → releasedSc σ y

/-- (gen 3, a `SchedSRA` field since gen 4; the IPC line's gen-6 `SchedOpsEA.rd`, x86 `ScInv.Inv.rd`, l4v
`released_ipc_queues`) A TCB in `inClassR` has a released SC if bound to an active one and not released. -/
def RdA (σ : State Unit) : Prop :=
  ∀ u x, σ.kheap u = some (.tcb x) → inClassRSc x.tcbState x.tcbFault → RelIfBoundSc σ u

/-- (gen 4) `RdA` reads the heap, the release queue and the clock only. -/
theorem RdA.of_eq {σ σ' : State Unit} (h : RdA σ) (hk : σ'.kheap = σ.kheap) (ht : σ'.curTime = σ.curTime)
    (hr : σ'.releaseQueue = σ.releaseQueue) : RdA σ' := by
  intro u x hx hc x' scp y n h1 h2 h3 h4 h5
  rw [hk] at hx h1 h3
  rw [hr] at h5
  have := h u x hx hc x' scp y n h1 h2 h3 h4 h5
  unfold releasedSc at this ⊢
  rw [ht]; exact this

/-- (gen 5, ruling 23:14Z item 3) An active non-round-robin SC's refills (x86 `ScInv.RefOK`, l4v `valid_refills`):
non-empty, positive amounts summing below `2 ^ 64`, the head holding at least `MIN_BUDGET`. -/
def RefOKA (y : SchedContext) : Prop :=
  y.scRefills ≠ [] ∧ (∀ r ∈ y.scRefills, 0 < r.rAmount.toNat) ∧
    (y.scRefills.map fun r => r.rAmount.toNat).sum < 2 ^ 64 ∧
    Fl4SpecA64.MIN_BUDGET ≤ (Fl4SpecA64.refillHd y).rAmount

/-- (gen 5) An active round-robin SC's refills (x86 `ScInv.RRok`, l4v `valid_refills`). -/
def RRokA (y : SchedContext) : Prop :=
  2 ≤ y.scRefills.length ∧ (y.scRefills.map fun r => r.rAmount.toNat).sum < 2 ^ 64 ∧
    Fl4SpecA64.MIN_BUDGET ≤ (Fl4SpecA64.refillHd y).rAmount

/-- (gen 6) **The spec's ready time of a TCB** (x86 `ScRelease.specRt`): its SC's head refill's time. -/
def specRtA (σ : State Unit) (u : ObjRef) : Time := the (readTcbReadyTime (Z := Unit) u σ)

/-- (gen 6) x86 `readTcbReadyTime_eq`, ported. -/
theorem readTcbReadyTime_eqA {σ : State Unit} {u p : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap u = some (.tcb x)) (hsc : x.tcbSchedContext = some p)
    (hky : σ.kheap p = some (.schedContext y n)) (hne : y.scRefills ≠ []) :
    readTcbReadyTime (Z := Unit) u σ = some (refillHd y).rTime := by
  have h0 : getTcb (Z := Unit) u σ = some x := by simp [getTcb, readObject, hk]
  have h1 : threadRead (Z := Unit) Tcb.tcbSchedContext u σ = some (some p) := by
    change Option.bind (getTcb (Z := Unit) u σ) (fun a => Lookup.oreturn a.tcbSchedContext σ) = _
    rw [h0, ← hsc]; rfl
  have h2 : readReadyTime (Z := Unit) p σ = some (refillHd y).rTime := by
    show Option.bind (readRefillHead p σ) (fun h => Lookup.oreturn h.rTime σ) = _
    rw [readRefillHead_eqA hky hne]; rfl
  show Option.bind (threadRead Tcb.tcbSchedContext u σ) (fun o => Option.bind (Lookup.oassert (o ≠ none) σ)
    (fun _ => readReadyTime (the o) σ)) = _
  rw [h1]
  simp only [Option.bind_some, Lookup.oassert, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, Lookup.oreturn]
  exact h2

theorem specRtA_of {σ : State Unit} {u p : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap u = some (.tcb x)) (hsc : x.tcbSchedContext = some p)
    (hky : σ.kheap p = some (.schedContext y n)) (hne : y.scRefills ≠ []) :
    specRtA σ u = (refillHd y).rTime := by
  unfold specRtA; rw [readTcbReadyTime_eqA hk hsc hky hne]; rfl

/-- (gen 8, ruling 00:50Z) **`p` names no idle SC**: neither `idle_sc_ptr` nor any core's idle-SC address. -/
def NotIdleScA (m : Fl4SpecA64.McState) (p : ObjRef) : Prop :=
  p ≠ Fl4SpecA64.idleScPtr ∧ ∀ c < Fl4SpecA64.fl4A64Platform.numNodes, p ≠ m.idleScOf c

/-- **(gen 5, ruling 23:14Z items 2–3; gen 6 + `relSc` / `sorted` / `back`) The spec-side SC invariant `SchedSRA`
carries**: x86 `ScInv.Inv.refills` / `rr` (`valid_refills`), no notification's SC is the view's idle SC, by either of
its names (`idle_sc_ptr`, and the current core's idle-SC address `m.idleScOf m.curCore`: the FL4 side of
`NtfnRelA.sc`'s word, read through `optRefA`); (gen 6, for `postpone`) x86 `Inv.rel` / `RelOK.sc` / `RelOK.act`
(l4v `valid_release_q`: the release queue's members are TCBs bound to an active SC), `Inv.sorted` (l4v
`sorted_release_q`) and `Inv.back` (l4v `sym_refs` of the TCB / SC binding). -/
structure ScInvA (m : Fl4SpecA64.McState) (σ : State Unit) : Prop where
  refills : ∀ p y n, σ.kheap p = some (.schedContext y n) → scActive y = true → y.scPeriod ≠ 0 → RefOKA y
  /-- (gen 8, ruling 00:50Z) Idle SCs are excluded from `RRokA` (`NotIdleScA`: l4v's boot idle SC has a single
  `⟨0, 0⟩` refill and is never charged, unblocked, donated or postponed); every active round-robin SC, idle or not,
  has refills (x86 `Inv.ne`). -/
  rr : ∀ p y n, σ.kheap p = some (.schedContext y n) → scActive y = true → y.scPeriod = 0 →
    y.scRefills ≠ [] ∧ (NotIdleScA m p → RRokA y)
  ntfnIdle : ∀ q x, σ.kheap q = some (.notification x) → x.ntfnSc ≠ some Fl4SpecA64.idleScPtr
  /-- (gen 8) Every core's idle SC (was: the view's), so a donated SC is `NotIdleScA`. -/
  ntfnIdleOf : ∀ q x, σ.kheap q = some (.notification x) → ∀ c < Fl4SpecA64.fl4A64Platform.numNodes,
    x.ntfnSc ≠ some (m.idleScOf c)
  /-- (gen 6) x86 `Inv.rel` without `runnable` (that is `RunQA`'s). -/
  relSc : ∀ u ∈ σ.releaseQueue, ∃ x p y n, σ.kheap u = some (.tcb x) ∧ x.tcbSchedContext = some p ∧
    σ.kheap p = some (.schedContext y n) ∧ scActive y = true
  /-- (gen 6) x86 `Inv.sorted`. -/
  sorted : σ.releaseQueue.Pairwise (fun a b => specRtA σ a ≤ specRtA σ b)
  /-- (gen 6) x86 `Inv.back`. -/
  back : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p →
    ∃ y n, σ.kheap p = some (.schedContext y n) ∧ y.scTcb = some u
  /-- (gen 11, ruling 02:05Z) **A TCB that is no core's idle thread is bound to no idle SC** (the restricted
  `tcbScNotIdle`: at boot every idle thread is bound to its idle SC, `P3/ScIdleA.boot_tcbSc_idleA`; l4v
  `init_A_st`). Pointer-based, so steps that keep every TCB's SC pointer keep it. -/
  tcbScNotIdle : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p →
    (∀ c < Fl4SpecA64.fl4A64Platform.numNodes, u ≠ m.idleThreadOf c) → NotIdleScA m p

/-- An active SC has refills (x86 `Inv.ne`, from `refills` / `rr`). -/
theorem ScInvA.ne {m : Fl4SpecA64.McState} {σ : State Unit} (h : ScInvA m σ) {p : ObjRef} {y : SchedContext}
    {n : Nat} (hk : σ.kheap p = some (.schedContext y n)) (ha : scActive y = true) : y.scRefills ≠ [] := by
  by_cases hp : y.scPeriod = 0
  · exact (h.rr p y n hk ha hp).1
  · exact (h.refills p y n hk ha hp).1

/-- (gen 6) **The release-queue part of `ScInvA` across a step** that keeps the queue, each member's TCB's SC and
that SC's object (x86 `RelOK.transfer'`). -/
theorem ScInvA.relKeep {m : Fl4SpecA64.McState} {σ σ' : State Unit} (h : ScInvA m σ)
    (hr : σ'.releaseQueue = σ.releaseQueue)
    (ht : ∀ u ∈ σ.releaseQueue, ∀ x, σ.kheap u = some (.tcb x) →
      ∃ x', σ'.kheap u = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext)
    (hs : ∀ u ∈ σ.releaseQueue, ∀ x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p →
      σ'.kheap p = σ.kheap p) :
    (∀ u ∈ σ'.releaseQueue, ∃ x p y n, σ'.kheap u = some (.tcb x) ∧ x.tcbSchedContext = some p ∧
      σ'.kheap p = some (.schedContext y n) ∧ scActive y = true) ∧
    σ'.releaseQueue.Pairwise (fun a b => specRtA σ' a ≤ specRtA σ' b) := by
  have key : ∀ u ∈ σ.releaseQueue, ∃ x p y n, σ'.kheap u = some (.tcb x) ∧ x.tcbSchedContext = some p ∧
      σ'.kheap p = some (.schedContext y n) ∧ scActive y = true ∧ specRtA σ' u = specRtA σ u := by
    intro u hu
    obtain ⟨x, p, y, n, hk, hsc, hky, ha⟩ := h.relSc u hu
    obtain ⟨x', hk', e⟩ := ht u hu x hk
    have hky' : σ'.kheap p = some (.schedContext y n) := by rw [hs u hu x p hk hsc]; exact hky
    have hne := h.ne hky ha
    refine ⟨x', p, y, n, hk', by rw [e]; exact hsc, hky', ha, ?_⟩
    rw [specRtA_of hk' (by rw [e]; exact hsc) hky' hne, specRtA_of hk hsc hky hne]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [hr] at hu
    obtain ⟨x, p, y, n, h1, h2, h3, h4, -⟩ := key u hu
    exact ⟨x, p, y, n, h1, h2, h3, h4⟩
  · rw [hr]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h.sorted
    obtain ⟨-, -, -, -, -, -, -, -, ea⟩ := key a ha
    obtain ⟨-, -, -, -, -, -, -, -, eb⟩ := key b hb
    rw [ea, eb]; exact hab

/-- `ScInvA` reads the heap and the release queue only (gen 6: + `hr`). -/
theorem ScInvA.of_kheap {m : Fl4SpecA64.McState} {σ σ' : State Unit} (h : ScInvA m σ) (hk : σ'.kheap = σ.kheap)
    (hr : σ'.releaseQueue = σ.releaseQueue) : ScInvA m σ' :=
  have hR := h.relKeep hr (fun u _ x hx => ⟨x, by rw [hk]; exact hx, rfl⟩) (fun _ _ _ p _ _ => by rw [hk])
  ⟨fun p y n hy => h.refills p y n (by rw [← hk]; exact hy), fun p y n hy => h.rr p y n (by rw [← hk]; exact hy),
    fun q x hx => h.ntfnIdle q x (by rw [← hk]; exact hx), fun q x hx => h.ntfnIdleOf q x (by rw [← hk]; exact hx),
    hR.1, hR.2, fun u x p hx hp => by rw [hk] at hx ⊢; exact h.back u x p hx hp,
    fun u x p hx hp => h.tcbScNotIdle u x p (by rw [← hk]; exact hx) hp⟩

end SpecRd

theorem mem_map_specPtrSc {xs : List U64} {t : U64} : specPtr t ∈ xs.map specPtr ↔ t ∈ xs := by
  rw [List.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => (specPtr_inj e) ▸ hy, fun h => ⟨t, h, rfl⟩⟩

/-! ## The state-free scheduler relation (gen 4, ruling 22:45Z item 3) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`SchedRelA` without the thread-state code** (gen 4, ruling 22:45Z item 3; the A64 twin of x86
`SchedSpec.tcb`, `SchedRel.lean:98`, which relates domain, SC and priority but not the state): `JointA`'s
`SchedRelA` with its `tcb` field's `stA ↔ tsCodeA` conjunct left out (that conjunct is the IPC relations'
`EpStateRel` / `NtfnStateRel` content; `StEqA`). `SchedRelA.noSt` projects to it, `SchedRelNoStA.withSt` rebuilds
`SchedRelA` from it and `StEqA`. -/
structure SchedRelNoStA (T C Cs : Set U64) (curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef) (s : S)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  core : m.curCore = (L.cpu s).val
  cpuCs : L.cpu s ∈ Cs
  curOfW : ∀ c ∈ Cs, curOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD))
  curScOfW : ∀ c ∈ Cs, curScOf c.val = scRenA m (L.mem s (L.nodeAt s c layout.node.CUR_SC))
  cur : curOf m.curCore = σ.curThread
  csc : curScOf m.curCore = σ.curSc
  idle : σ.idleThread = specPtr (L.idleW s)
  idleOf : ∀ c ∈ Cs, m.idleThreadOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD))
  idleScOf : ∀ c ∈ Cs, m.idleScOf c.val = specPtr (L.mem s (L.nodeAt s c layout.node.IDLE_SC))
  act : σ.schedulerAction = actOfA (L.actionW s)
  time : σ.curTime = (L.curTime s).bv
  aff : ∀ t ∈ T, m.tcbAffinity (specPtr t) = some (L.mem s (affA t)).val
  affT : ∀ p c, m.tcbAffinity p = some c → ∃ t ∈ T, specPtr t = p
  /-- Every TCB of `T` is a spec TCB with FL4's SC (renamed); its state is `StEqA`'s. -/
  tcb : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbSchedContext = optScA m (L.mem s (scA t))
  sc : ∀ c ∈ C, ∃ y n, σ.kheap (scRenA m c) = some (.schedContext y n) ∧ y.scTcb = optRefA (L.mem s (wa c 24#u64))
  scOff : ∀ c ∈ C, specPtr c ≠ m.idleScOf m.curCore → specPtr c ≠ Fl4SpecA64.idleScPtr

/-- **FL4's state words are the spec's thread states** (gen 4, ruling 22:45Z item 3): the conjunct `SchedRelNoStA`
leaves out, a projection of `EpStateRel` / `NtfnStateRel` / `SchedRelA`. -/
def StEqA (T : Set U64) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → (mem (stA t)).val = tsCodeA x.tcbState

variable {T C Cs : Set U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef} {s : S}
  {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- `SchedRelA` projects to `SchedRelNoStA`. -/
theorem SchedRelA.noSt (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m) :
    SchedRelNoStA (L := L) T C Cs curOf curScOf s σ m :=
  ⟨h.core, h.cpuCs, h.curOfW, h.curScOfW, h.cur, h.csc, h.idle, h.idleOf, h.idleScOf, h.act, h.time, h.aff, h.affT,
    fun t ht => let ⟨x, a, _, c⟩ := h.tcb t ht; ⟨x, a, c⟩, h.sc, h.scOff⟩

/-- `SchedRelA` is `SchedRelNoStA` with `StEqA`. -/
theorem SchedRelNoStA.withSt (h : SchedRelNoStA (L := L) T C Cs curOf curScOf s σ m) (hst : StEqA T (L.mem s) σ) :
    SchedRelA (L := L) T C Cs curOf curScOf s σ m :=
  ⟨h.core, h.cpuCs, h.curOfW, h.curScOfW, h.cur, h.csc, h.idle, h.idleOf, h.idleScOf, h.act, h.time, h.aff, h.affT,
    fun t ht => let ⟨x, a, c⟩ := h.tcb t ht; ⟨x, a, hst t ht x a, c⟩, h.sc, h.scOff⟩

/-- `StEqA` is a projection of `SchedRelA`. -/
theorem SchedRelA.stEq (h : SchedRelA (L := L) T C Cs curOf curScOf s σ m) : StEqA T (L.mem s) σ :=
  fun t ht x hx => by
    obtain ⟨x', h1, h2, -⟩ := h.tcb t ht
    rw [hx] at h1
    injection h1 with h1; injection h1 with h1
    subst h1; exact h2

/-- The view's current thread is the current core's `CUR_THREAD` (`SchedRelA.curThread`). -/
theorem SchedRelNoStA.curThread (h : SchedRelNoStA (L := L) T C Cs curOf curScOf s σ m) :
    σ.curThread = specPtr (L.curW s) := by
  rw [← h.cur, h.core]; exact h.curOfW _ h.cpuCs

end

/-! ## The relation -/

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **(gen 6) `SchedSRA` without `rd`** (ruling 23:44Z item 1: the part of the relation that holds between
`sched_context_donate` and `sched_context_resume`; `SchedSRA` extends it with `rd`). -/
structure SchedSRN (Z : XSetsA) (m : Fl4SpecA64.McState) (κ : U64 → U64) (s : S) (σ : Fl4SpecA64.State Unit) :
    Prop where
  /-- (gen 4: the state-free `SchedRelNoStA`, ruling 22:45Z item 3) -/
  sch : SchedRelNoStA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ m
  rest : SchedRestA (L := L) Z s σ m
  scr : ScStateRelA st Z.C m s σ
  scp : ScPlacedA Z.th (L.ksb s) Z.C m σ
  /-- `JAtZA.thT`. -/
  thT : ∀ t, Z.th t = some .tcb ↔ t ∈ Z.T
  /-- `JAtZA.place`. -/
  place : PlaceA Z.th (L.ksb s)
  /-- `JAtZA.csN`. -/
  csN : ∃ n, 0 < n ∧ n ≤ 128 ∧ ∀ c : U64, c ∈ Z.Cs ↔ c.val < n
  /-- `JAtZA.ksFit`. -/
  ksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64
  /-- `JAtZA.curT` at the current core. -/
  curT : L.curW s ∈ Z.T
  /-- (gen 3) The scheduler queues of every core (`SchedCoreA`; A64 P1's `SchedQueuesInvX` projected). -/
  core : SchedCoreA st Z.T Z.Cs s Z.Q Z.R
  /-- (gen 3) The current thread is on the current core (x86 `SchedCore.aff` at the current thread). -/
  curOn : L.mem s (affA (L.curW s)) = L.cpu s
  /-- (gen 3) The spec's queues hold runnable TCBs (A64 P1 `runQ` / `runR` through `SchedRelA.tcb`). -/
  run : RunQA σ
  /-- (gen 4, ruling 22:45Z item 2) A switch target is a TCB of the current core (FL4's `possible_switch_to` writes
  the action only for a target with `affinity = cur_cpu`). -/
  actOn : ∀ u, σ.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s
  /-- (gen 5) `JAtZA.cscC` at the current core: the current SC is a related SC. -/
  cscC : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) ∈ Z.C
  /-- (gen 5, ruling 23:14Z items 2–3) The spec-side SC invariant (`valid_refills`, notifications off the idle SC). -/
  inv : ScInvA m σ
  /-- (gen 7, ruling 00:22Z item 4) **Every related SC's `CORE` word is the fixed map `κ`'s** (`scCoreOf`, the twin of
  `m.tcbAffinity`: the SC's core has no spec counterpart, so the relation fixes it across the steps it relates;
  `SchedSRA.donLocalKeepA`). -/
  scCore : ∀ c ∈ Z.C, L.mem s (scCoreA c) = κ c
  /-- (Stage-3) `JAtZA.cscC` at **every** core: each node's current SC is a related SC (what `JAtZAX.of_sched` needs
  for the other cores). -/
  cscAll : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.CUR_SC) ∈ Z.C

/-- **The scheduler relation with the SC relation** (module docstring; the `SR` of `SchedOpsA`; gen 6: `SchedSRN`
with `rd`). -/
structure SchedSRA (Z : XSetsA) (m : Fl4SpecA64.McState) (κ : U64 → U64) (s : S) (σ : Fl4SpecA64.State Unit) :
    Prop
    extends SchedSRN st Z m κ s σ where
  /-- (gen 4, ruling 22:35Z / 22:45Z) l4v `released_ipc_queues` (x86 `ScInv.Inv.rd`; the IPC line's `rd`). -/
  rd : RdA σ

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`SchedSRA` from `JAtZA`**, the SC relation and placement, A64 P1's queue invariant (with `Z`'s lists), the
current thread on its core and the spec queues' runnable part. -/
theorem JAtZA.toSchedSRA {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZA (L := L) AR Z s a σ m) (h : ScStateRelA st Z.C m s σ)
    (P : ScPlacedA Z.th (L.ksb s) Z.C m σ) {Ω X : Set U64} {H : Heap}
    (hq : SchedQueuesInvX st Z.T Z.Cs Ω H X s Z.Q Z.R) (hon : L.mem s (affA (L.curW s)) = L.cpu s)
    (hrun : RunQA σ) (hrd : RdA σ)
    (hact : ∀ u, σ.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ) (hκ : ∀ c ∈ Z.C, L.mem s (scCoreA c) = κ c) :
    SchedSRA st Z m κ s σ :=
  ⟨⟨SchedRelA.noSt J.sch, J.rest, h, P, J.thT, J.place, J.csN, J.ksFit, J.curT _ J.sch.cpuCs, hq.toCoreA, hon, hrun,
    hact, J.cscC _ J.sch.cpuCs, hinv, hκ, J.cscC⟩, hrd⟩

/-- (gen 4) The action word, when it names a thread, names a TCB of the current core (`actOn`, read at the word). -/
theorem SchedSRA.hsw {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) :
    L.actionW s ≠ 0#u64 → L.actionW s ≠ 1#u64 → L.actionW s ∈ Z.T ∧ L.mem s (affA (L.actionW s)) = L.cpu s :=
  fun e0 e1 => H.actOn _ (by rw [H.sch.act]; simp [actOfA, e0, e1])

/-- **A thread on the current core has its release bit iff it is in the spec's release queue.** -/
theorem SchedSRN.relOn {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) :
    (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr t ∉ σ.releaseQueue := by
  rw [H.core.relBit ht hon, H.rest.rel, mem_map_specPtrSc]

/-- **Gen 2's `relCur`, a projection**: the current thread's release bit is its membership of the release queue. -/
theorem SchedSRA.relCur {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) :
    (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr (L.curW s) ∉ σ.releaseQueue :=
  H.relOn H.curT H.curOn

/-- Rebuild the scheduler while supplying the new domain-global words.
The thread cursors and the idle thread stay fixed. -/
theorem SchedSRN.rebuildNodeDomainTimeA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ κ' : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 40 → o.val ≠ 48 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hdom : σ'.curDomain = 0 ∧ L.mem s' (wa (L.ksb s) 8#u64) = 0#u64)
    (hdomTime : σ'.domainTime = (L.mem s' (wa (L.ksb s) 16#u64)).bv)
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA t)))
    (hscMem : ∀ t ∈ Z.T, L.mem s' (scA t) ≠ 0#u64 → L.mem s' (scA t) ∈ Z.C)
    (fCur : σ'.curThread = σ.curThread) (fCsc : σ'.curSc = σ.curSc) (fIdle : σ'.idleThread = σ.idleThread)
    (htime : σ'.curTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)).bv)
    (hcons : σ'.consumedTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv)
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' R')
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = (R' (L.cpu s)).map specPtr) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = κ' c) :
    SchedSRN st { Z with Q := Q', R := R' } m κ' s' σ' := by
  have nK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 40 → o.val ≠ 48 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := fun c hc o h1 h2 h3 h4 h5 h6 => by
    rw [nodeAt_of_ksb hks]; exact hnode c hc o h1 h2 h3 h4 h5 h6
  have hct : L.curW s' = L.curW s := by
    show L.mem _ (L.nodeAt _ (L.cpu _) _) = _
    rw [hcpu]; exact nK _ H.sch.cpuCs layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  refine
    { sch := ?_, rest := ?_, scr := hscS, scp := ?_, thT := H.thT, place := by rw [hks]; exact H.place,
      csN := H.csN, ksFit := by rw [hks]; exact H.ksFit, curT := by rw [hct]; exact H.curT, core := hcore,
      curOn := ?_, run := hrun, actOn := fun u hu => ?_, cscC := ?_, inv := hinv,
      scCore := hscCore,
      cscAll := fun c hc => by
        rw [nK c hc layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC])]
        exact H.cscAll c hc }
  · exact
      { core := by rw [hcpu]; exact H.sch.core
        cpuCs := by rw [hcpu]; exact H.sch.cpuCs
        curOfW := fun c hc => by
          rw [nK c hc layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
            (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
          exact H.sch.curOfW c hc
        curScOfW := fun c hc => by
          rw [nK c hc layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
            (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
          exact H.sch.curScOfW c hc
        cur := by rw [fCur]; exact H.sch.cur
        csc := by rw [fCsc]; exact H.sch.csc
        idle := by
          show σ'.idleThread = specPtr (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.IDLE_THREAD))
          rw [hcpu, fIdle, nK _ H.sch.cpuCs layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD])
            (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idle
        idleOf := fun c hc => by
          rw [nK c hc layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
            (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])]
          exact H.sch.idleOf c hc
        idleScOf := fun c hc => by
          rw [nK c hc layout.node.IDLE_SC (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])
            (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]
          exact H.sch.idleScOf c hc
        act := by
          show σ'.schedulerAction = actOfA (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.SCHED_ACTION))
          rw [hcpu, nodeAt_of_ksb hks]; exact hact
        time := by
          show σ'.curTime = (L.mem _ (L.nodeAt _ (L.cpu _) layout.node.CUR_TIME)).bv
          rw [hcpu, nodeAt_of_ksb hks]
          exact htime
        aff := fun t ht => by
          rw [show affA t = wa t 3520#u64 from rfl, htf t ht 3520#u64 (by simp)]; exact H.sch.aff t ht
        affT := H.sch.affT
        tcb := htcbSc
        sc := ScStateRelA.schedSc hscS
        scOff := H.sch.scOff }
  · exact
      { rq := fun p hp => by rw [hcpu]; exact hrq p hp
        rqDom := hrqd
        rel := by rw [hcpu]; exact hrel
        consumed := by rw [hcpu, nodeAt_of_ksb hks]; exact hcons
        repr := by rw [hcpu, nodeAt_of_ksb hks]; exact hrepr
        curDom := by rw [hks]; exact hdom
        domTime := by rw [hks]; exact hdomTime
        prio := fun t ht => by
          obtain ⟨x, h1, h2, h3, h4⟩ := H.rest.prio t ht
          obtain ⟨y, hy, e2, e3⟩ := htcb t ht x h1
          refine ⟨y, hy, by rw [e2]; exact h2, ?_, ?_⟩
          · rw [show domA t = wa t 3432#u64 from rfl, htf t ht 3432#u64 (by simp)]; exact h3
          · rw [show prioA t = wa t 3448#u64 from rfl, htf t ht 3448#u64 (by simp), e3]; exact h4
        scMem := hscMem
        refillMax := ScStateRelA.refillMax hscS }
  · rw [hks]; exact hscP
  · rw [hct, hcpu, show affA (L.curW s) = wa (L.curW s) 3520#u64 from rfl, htf _ H.curT 3520#u64 (by simp)]
    exact H.curOn
  · obtain ⟨hu1, hu2⟩ := hactOn u hu
    exact ⟨hu1, by rw [hcpu, show affA u = wa u 3520#u64 from rfl, htf _ hu1 3520#u64 (by simp)]; exact hu2⟩
  · show L.mem _ (L.nodeAt _ (L.cpu _) _) ∈ Z.C
    rw [hcpu, nK _ H.sch.cpuCs layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
    exact H.cscC

/-- **(gen 6) The general rebuild of `SchedSRN`** (gen 5's `rebuildS` without `rd`, generalised for the donation
block): new ready and release lists `Q'` / `R'` with the spec's release queue `R' cpu`, and the TCBs' SC words given
(`htcbSc` / `hscMem`) instead of kept. -/
theorem SchedSRN.rebuildNodeTimeA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ κ' : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 40 → o.val ≠ 48 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA t)))
    (hscMem : ∀ t ∈ Z.T, L.mem s' (scA t) ≠ 0#u64 → L.mem s' (scA t) ∈ Z.C)
    (hfix : SFixA σ { σ' with consumedTime := σ.consumedTime, curTime := σ.curTime, reprogramTimer := σ.reprogramTimer })
    (htime : σ'.curTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME)).bv)
    (hcons : σ'.consumedTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv)
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' R')
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = (R' (L.cpu s)).map specPtr) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = κ' c) :
    SchedSRN st { Z with Q := Q', R := R' } m κ' s' σ' := by
  have hdom : σ'.curDomain = 0 ∧ L.mem s' (wa (L.ksb s) 8#u64) = 0#u64 := by
    rw [hfix.curDomain, hglob 8#u64 (Or.inl rfl)]
    exact H.rest.curDom
  have hdomTime : σ'.domainTime = (L.mem s' (wa (L.ksb s) 16#u64)).bv := by
    rw [hfix.domainTime, hglob 16#u64 (Or.inr rfl)]
    exact H.rest.domTime
  exact H.rebuildNodeDomainTimeA hks hcpu hnode hdom hdomTime htf hscS hscP htcb htcbSc hscMem
    hfix.curThread hfix.curSc hfix.idleThread htime hcons hrepr hact hactOn hinv hcore hrq hrqd hrel hrun hscCore

theorem SchedSRN.rebuildNodeG {Z : XSetsA} {m : Fl4SpecA64.McState} {κ κ' : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 40 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA t)))
    (hscMem : ∀ t ∈ Z.T, L.mem s' (scA t) ≠ 0#u64 → L.mem s' (scA t) ∈ Z.C)
    (hfix : SFixA σ { σ' with consumedTime := σ.consumedTime, reprogramTimer := σ.reprogramTimer })
    (hcons : σ'.consumedTime = (L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv)
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' R')
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = (R' (L.cpu s)).map specPtr) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = κ' c) :
    SchedSRN st { Z with Q := Q', R := R' } m κ' s' σ' := by
  refine H.rebuildNodeTimeA hks hcpu (fun c hc o h1 h2 h3 h4 _ h5 => hnode c hc o h1 h2 h3 h4 h5)
    hglob htf hscS hscP htcb htcbSc hscMem
    ⟨hfix.curThread, hfix.curSc, hfix.idleThread, rfl, rfl, rfl, hfix.curDomain, hfix.domainTime⟩
    ?_ hcons hrepr hact hactOn hinv hcore hrq hrqd hrel hrun hscCore
  rw [hfix.curTime, hnode _ H.sch.cpuCs layout.node.CUR_TIME (by simp [layout.node.CUR_TIME])
    (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    (by simp [layout.node.CUR_TIME])]
  exact H.sch.time

theorem SchedSRN.rebuildG {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ t ∈ Z.T, ∃ x, σ'.kheap (specPtr t) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA t)))
    (hscMem : ∀ t ∈ Z.T, L.mem s' (scA t) ≠ 0#u64 → L.mem s' (scA t) ∈ Z.C)
    (hfix : SFixA σ { σ' with reprogramTimer := σ.reprogramTimer })
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' R')
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = (R' (L.cpu s)).map specPtr) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = L.mem s (scCoreA c)) :
    SchedSRN st { Z with Q := Q', R := R' } m κ s' σ' := by
  refine H.rebuildNodeG hks hcpu (fun c hc o ho h8 e16 _ e56 => hnode c hc o ho h8 e16 e56)
    hglob htf hscS hscP htcb htcbSc hscMem
    ⟨hfix.curThread, hfix.curSc, hfix.idleThread, hfix.curTime, rfl, rfl, hfix.curDomain, hfix.domainTime⟩
    ?_ hrepr hact hactOn hinv hcore hrq hrqd hrel hrun (fun c hc => (hscCore c hc).trans (H.scCore c hc))
  rw [hfix.consumedTime, hnode _ H.sch.cpuCs layout.node.CONSUMED (by simp [layout.node.CONSUMED])
    (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]
  exact H.rest.consumed

/-- (gen 7) **A related SC's `CORE` word is an aligned word of the SC footprint.** -/
theorem SchedSRN.scCoreFoot {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {c : U64} (hc : c ∈ Z.C) :
    Aligned (scCoreA c) ∧ ScFootA Z.C m σ (scCoreA c) := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc c hc
  have := hx.hdr (K := 16#u64) (by simp) (by simp)
  rw [show scCoreA c = scWA c 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
  exact ⟨this.1, c, hc, x, n, hk, hx.in_obj this.2⟩

/-- **(gen 5) `rebuild` with the SC relation, its placement and `reprogram_timer` given** (the frame of a step that
changes SC objects and the `REPROGRAM` word, `refill_unblock_check`): the node words below `IPI_PENDING` of every
core but the action and `REPROGRAM` words, the domain words, the TCBs' affinity / priority / domain / SC words, the
TCBs' SC / domain / priority (spec), the scheduler scalars but `reprogram_timer`; the rest is given. -/
theorem SchedSRN.rebuildSC {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (hfix : SFixA σ { σ' with reprogramTimer := σ.reprogramTimer })
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = L.mem s (scCoreA c)) :
    SchedSRN st { Z with Q := Q' } m κ s' σ' :=
  H.rebuildG (Q' := Q') (R' := Z.R) hks hcpu (fun c hc o h1 h2 h3 h4 => hnode c hc o (by omega) h2 h3 h4)
    hglob
    (fun t ht K hK => htf t ht K (by rcases hK with h | h | h <;> simp [h])) hscS hscP
    (fun t ht x hx => let ⟨y, h1, _, h2, h3⟩ := htcb t ht x hx; ⟨y, h1, h2, h3⟩)
    (fun t ht => by
      obtain ⟨x, h1, h3⟩ := H.sch.tcb t ht
      obtain ⟨y, hy, e1, -, -⟩ := htcb t ht x h1
      have e : L.mem s' (scA t) = L.mem s (scA t) := htf t ht 3464#u64 (by simp)
      exact ⟨y, hy, by rw [e, e1]; exact h3⟩)
    (fun t ht h => by
      have e : L.mem s' (scA t) = L.mem s (scA t) := htf t ht 3464#u64 (by simp)
      rw [e] at h ⊢; exact H.rest.scMem t ht h)
    hfix hrepr hact hactOn hinv hcore hrq hrqd (by rw [hrel]; exact H.rest.rel) hrun hscCore

theorem SchedSRA.rebuildS {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {Q' : U64 → U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 → o.val ≠ 16 → o.val ≠ 56 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hscS : ScStateRelA st Z.C m s' σ') (hscP : ScPlacedA Z.th (L.ksb s) Z.C m σ')
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (hfix : SFixA σ { σ' with reprogramTimer := σ.reprogramTimer })
    (hrepr : σ'.reprogramTimer = decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64))
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hrd : RdA σ') (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ')
    (hscCore : ∀ c ∈ Z.C, L.mem s' (scCoreA c) = L.mem s (scCoreA c)) :
    SchedSRA st { Z with Q := Q' } m κ s' σ' :=
  ⟨H.toSchedSRN.rebuildSC hks hcpu hnode hglob htf hscS hscP htcb hfix hrepr hact hactOn
    hinv hcore hrq hrqd hrel hrun hscCore, hrd⟩

/-- **`SchedSRA` after a step that keeps what it reads outside the queues** (module docstring): the node words
below `IPI_PENDING` (120) of every core but the action word, the domain words, the TCBs' affinity / priority /
domain / SC words, the SC objects (FL4) and their spec objects, the TCBs' SC / domain / priority with FL4's state
code (spec), the scheduler scalars; the action, the queues and their runnable part are given (gen 5: + `hinv`; a
wrapper of `rebuildS`). -/
theorem SchedSRN.rebuildQueues {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {Q' : U64 → U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hsc : ∀ a, Aligned a → ScFootA Z.C m σ a → L.mem s' a = L.mem s a)
    (hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c))
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (hfix : SFixA σ σ')
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ') :
    SchedSRN st { Z with Q := Q' } m κ s' σ' :=
  H.rebuildSC hks hcpu (fun c hc o h1 h2 h3 _ => hnode c hc o h1 h2 h3) hglob htf (H.scr.frame hsc hkc)
    (ScPlacedA.of_kheap H.scp hkc) htcb
    ⟨hfix.curThread, hfix.curSc, hfix.idleThread, hfix.curTime, hfix.consumedTime, rfl, hfix.curDomain,
      hfix.domainTime⟩
    (by
      rw [hfix.reprogramTimer, hnode _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])]
      exact H.rest.repr)
    hact hactOn hinv hcore hrq hrqd hrel hrun
    (fun c hc => hsc _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2)

theorem SchedSRA.rebuild {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {Q' : U64 → U64 → List U64}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hglob : ∀ K : U64, (K = 8#u64 ∨ K = 16#u64) → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K))
    (htf : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa t K) = L.mem s (wa t K))
    (hsc : ∀ a, Aligned a → ScFootA Z.C m σ a → L.mem s' a = L.mem s a)
    (hkc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c))
    (htcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority)
    (hfix : SFixA σ σ')
    (hact : σ'.schedulerAction = actOfA (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)))
    (hactOn : ∀ u, σ'.schedulerAction = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s)
    (hrd : RdA σ') (hinv : ScInvA m σ')
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ') :
    SchedSRA st { Z with Q := Q' } m κ s' σ' :=
  ⟨H.toSchedSRN.rebuildQueues hks hcpu hnode hglob htf hsc hkc htcb hfix hact hactOn
    hinv hcore hrq hrqd hrel hrun, hrd⟩

/-! ## `is_schedulable` is `schedulable` -/

theorem runnable_iffA {w : U64} {ts : Fl4SpecA64.ThreadState} (h : w.val = tsCodeA ts) :
    (w = sched.TS_RUNNING ∨ w = sched.TS_RESTART ∨ w = sched.TS_RUNNING_VM) ↔ Fl4SpecA64.runnable ts = true := by
  obtain ⟨e1, e2, -⟩ := ts_vals
  have e8 : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
  rw [e1, e2, e8]
  have v : ∀ k : U64, w = k ↔ w.val = k.val := fun k => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  rw [v, v, v, h]
  cases ts <;> first
    | (simp [tsCodeA, Fl4SpecA64.runnable]; done)
    | (rename_i e; cases e; simp [tsCodeA, Fl4SpecA64.runnable, Fl4SpecA64.ExtThreadState.runnable])

theorem maxA_eqSc (c : U64) : maxA c = wa c 72#u64 := by unfold maxA layout.sc.REFILL_MAX; rfl

/-- The release bit (x86 `rel_bit_iff`). -/
theorem rel_bit_iffSc (x : U64) : (x &&& sched.Q_RELEASE = 0#u64) ↔ x.val &&& 2 = 0 := by
  have e : sched.Q_RELEASE = 2#u64 := by unfold sched.Q_RELEASE; rfl
  rw [e]; constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- FL4's `is_schedulable` as a decision of its words. -/
theorem is_schedulable_eqA (s : S) (t : U64) :
    sched.is_schedulable st s t = ok (decide ((L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
      L.mem s (stA t) = sched.TS_RUNNING_VM) ∧ L.mem s (scA t) ≠ 0#u64 ∧
      L.rmax s (L.mem s (scA t)) > 0#u64 ∧ (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)) := by
  unfold sched.is_schedulable
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s t)]
  simp only [bind_ok]
  by_cases h1 : Runnable (L.mem s (stA t))
  · have h1' : L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
        L.mem s (stA t) = sched.TS_RUNNING_VM := h1
    rw [decide_eq_true h1']
    simp only [↓reduceIte]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)]
    simp only [bind_ok]
    rw [eq_of_spec_fd (obj.Sc.is_null.spec _)]
    simp only [bind_ok]
    by_cases h2 : L.mem s (scA t) = 0#u64
    · simp [h1', h2]
    · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      unfold sporadic.sc_active
      rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s _)]
      simp only [bind_ok]
      by_cases h3 : L.rmax s (L.mem s (scA t)) > 0#u64
      · simp only [h3, decide_true, ↓reduceIte]
        rw [eq_of_spec_fd (sched.in_release_queue.spec (L := L) s t)]
        simp [h1', h2, h3]
        exact (rel_bit_iffSc _).symm
      · simp [h1', h2, h3]
  · have h1' : ¬ (L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
        L.mem s (stA t) = sched.TS_RUNNING_VM) := h1
    rw [decide_eq_false h1']
    simp [h1']

open Fl4Spec Fl4SpecA64 in
/-- (gen 4) `schedulable`'s SC part of a thread of `Z.T` is FL4's (no state word read). -/
theorem SchedSRN.scPart {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {t : U64}
    (ht : t ∈ Z.T) : optPred (fun sc => scActive sc = true)
      (optMap (optMap (tcbsOf σ) Tcb.tcbSchedContext) (scsOf σ)) (specPtr t) ↔
      (L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) > 0#u64) := by
  obtain ⟨x, hk, h3⟩ := H.sch.tcb t ht
  by_cases h0 : L.mem s (scA t) = 0#u64
  · have h3' : x.tcbSchedContext = none := by rw [h3, h0]; simp [optScA]
    simp [optPred, optMap, tcbsOfKh, tcbOf, hk, h3', h0]
  · have h3' : x.tcbSchedContext = some (scRenA m (L.mem s (scA t))) := by rw [h3]; simp [optScA, h0]
    obtain ⟨y, n, hky, e⟩ := H.rest.refillMax _ (H.rest.scMem t ht h0)
    have hr : L.rmax s (L.mem s (scA t)) > 0#u64 ↔ 0 < y.scRefillMax := by
      rw [e, GT.gt, UScalar.lt_equiv, LawfulStore.rmax, maxA_eqSc]; simp
    rw [hr]
    simp [optPred, optMap, tcbsOfKh, tcbOf, hk, h3', scsOfKh, hky, scOf, scActive, activeSc, h0]

open Fl4Spec Fl4SpecA64 in
/-- **`is_schedulable` computes `schedulable`** (x86 `schedulable_eq`), for a thread of `Z.T` whose release bit is
its membership of the release queue (gen 4: the state words from `StEqA`). -/
theorem schedulable_eqA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {t : U64}
    (ht : t ∈ Z.T) (hrel : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ↔ specPtr t ∉ σ.releaseQueue)
    (hst : StEqA Z.T (L.mem s) σ) :
    decide ((L.mem s (stA t) = sched.TS_RUNNING ∨ L.mem s (stA t) = sched.TS_RESTART ∨
      L.mem s (stA t) = sched.TS_RUNNING_VM) ∧ L.mem s (scA t) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA t)) > 0#u64 ∧
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) = schedulable (specPtr t) σ := by
  obtain ⟨x, hk, -⟩ := H.sch.tcb t ht
  have h1 := hst t ht x hk
  unfold schedulable
  apply decide_eq_decide.2
  have p1 : optPred (fun ts => runnable ts = true) (optMapSome (tcbsOf σ) Tcb.tcbState) (specPtr t) ↔
      runnable x.tcbState = true := by
    simp [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hk]
  rw [p1, H.scPart ht, ← hrel, ← runnable_iffA h1]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, ⟨b, c⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

/-! ## Writing the action word -/

theorem nodeAt_valSc {s : S} {c o : U64} (hf : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (hc : c.val < 128)
    (ho : o.val < 4288) : (L.nodeAt s c o).val = (L.ksb s).val + 223488 + c.val * 4288 + o.val := by
  unfold ksSizeA at hf
  have hk := (L.ksb s).hBounds
  simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    U64.size_def, U64.numBits, UScalar.size] at hk ⊢
  omega

/-- The kernel-state block is word aligned (its first IRQ slot is a placed CNode). -/
theorem SchedSRN.ksb_al {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) : (L.ksb s).val % 8 = 0 := by
  have h0 : (0#u64 : U64).val < 5376 := by simp
  have h1 := H.place.align _ _ (H.place.irq 0#u64 h0)
  rw [irqSlotA_val H.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
    show (0#u64 : U64).val = 0 from rfl] at h1
  omega

/-- A word inside a TCB of `Z.T` is off the kernel-state block. -/
theorem SchedSRN.tcb_ks {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) :
    t.val + 4096 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ t.val := by
  have hth := (H.thT t).2 ht
  have hout := H.place.ks _ _ hth (by
    rintro ⟨i, hi, e⟩
    have h2 := H.place.irq i hi
    rw [← e, hth] at h2
    injection h2 with h2
    cases h2)
  simpa [ObjKindA.size] using hout

/-- The TCB facts `rebuild` needs, when the spec heap is kept (gen 4: no state word). -/
theorem SchedSRA.tcb_keep {Z : XSetsA} {σ σ' : Fl4SpecA64.State Unit} (hk : σ'.kheap = σ.kheap) :
    ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbSchedContext = x.tcbSchedContext ∧ y.tcbDomain = x.tcbDomain ∧ y.tcbPriority = x.tcbPriority :=
  fun _ _ x hx => ⟨x, by rw [hk]; exact hx, rfl, rfl, rfl⟩

/-- **Writing the current core's action word keeps `SchedSRA`** (x86 `SchedRel.set_action`), the spec's action
being the word's. -/
theorem SchedSRA.set_action {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (w : U64) {a : Fl4SpecA64.SchedulerAction} (ha : a = actOfA w)
    (hon : ∀ u, a = .switchThread (specPtr u) → u ∈ Z.T ∧ L.mem s (affA u) = L.cpu s) :
    SchedSRA st Z m κ (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w)
      { σ with schedulerAction := a } := by
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have hcpu0 := hcl _ H.sch.cpuCs
  have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
  have hAv : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val =
      (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 16 := by
    rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) hf hcpu0 (by rw [hsa]; simp), hsa]; simp
  have hA : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by unfold Aligned; rw [hAv]; omega
  have keep : ∀ b, Aligned b → b.val ≠ (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b :=
    fun b hb hne => L.mem_wr_ne hA hb (fun e => hne e.symm)
  have nodeK : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 h16
    have hv := nodeAt_valSc (s := s) hf (hcl c hc) ho
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have inT : ∀ t ∈ Z.T, ∀ b : U64, Aligned b → t.val ≤ b.val → b.val < t.val + 4096 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b := by
    intro t ht b hb h1 h2
    have := H.tcb_ks ht
    refine keep _ hb ?_
    rw [hAv]; unfold ksSizeA at this; omega
  have hT := H.core.tcbs
  have tcbK : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have hfit := (hT t ht).fits
    have hal := (hT t ht).align
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; omega
    exact inT t ht _ (by unfold Aligned; rw [hv]; omega) (by omega) (by omega)
  have ksbK : ∀ K : U64, K.val < 223488 → K.val % 8 = 0 →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K) := by
    intro K hK h8
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine keep _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv, hAv]; omega
  have hcore : SchedCoreA st Z.T Z.Cs (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) Z.Q Z.R :=
    H.core.agree (L.ksb_wr _ _ _)
      (fun y hy => ⟨inT y hy _ (nextA_aligned (hT y hy) _) (nextA_inside (hT y hy) _).1
          (by have := (nextA_inside (hT y hy) .Sched).2; omega),
        inT y hy _ (prevA_aligned (hT y hy) _) (prevA_inside (hT y hy) _).1
          (by have := (prevA_inside (hT y hy) .Sched).2; omega)⟩)
      (fun c hc o h1 h2 h3 => nodeK c hc o h1 h2 (by omega))
      (fun y hy => tcbK y hy 3592#u64 (by simp) (by simp))
      (fun y hy => tcbK y hy 3520#u64 (by simp) (by simp))
      (fun y hy => tcbK y hy 3448#u64 (by simp) (by simp))
  have hsc : ∀ b, Aligned b → ScFootA Z.C m σ b →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) w) b = L.mem s b := by
    intro b hb hfb
    refine keep b hb ?_
    have h1 := H.scp.ks_out hfb
    unfold ksSizeA at h1; rw [hAv]; omega
  exact H.rebuild (L.ksb_wr _ _ _) (L.cpu_wr _ _ _)
    (fun c hc o h1 h2 h3 => nodeK c hc o (by omega) h2 h3)
    (fun K hK => by rcases hK with rfl | rfl <;> exact ksbK _ (by simp) (by simp))
    (fun t ht K hK => by rcases hK with rfl | rfl | rfl | rfl <;> exact tcbK t ht _ (by simp) (by simp))
    hsc (fun _ _ => rfl)
    (SchedSRA.tcb_keep rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show a = _; rw [L.mem_wr_same hA]; exact ha) hon (RdA.of_eq H.rd rfl rfl rfl) (ScInvA.of_kheap H.inv rfl rfl) hcore
    (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl ⟨H.run.1, H.run.2⟩

/-! ## `schedule_tcb` -/

/-- **`schedule_tcb` refines `set_thread_state_act`** (x86 `schedule_tcb_refines`; `SchedOpsA.scheduleTcb` /
`SchedOpsEA.scheduleTcb` with `SR := SchedSRA`): FL4 writes at most the current core's action word. -/
theorem schedule_tcb_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (hst : StEqA Z.T (L.mem s) σ) :
    sched.schedule_tcb st s t ⦃ s' => WritesIn st s s' (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      SchedSRA st Z m κ s' (stsActA σ (specPtr t)) ⦄ := by
  have hcur : σ.curThread = specPtr (L.curW s) := H.sch.curThread
  have hres0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by unfold sched.ACTION_RESUME_CURRENT; rfl
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro t1 rfl
  refine WP.spec_bind (obj.Tcb.eq.spec _ _) ?_
  rintro b rfl
  by_cases e1 : t = L.curW s
  · subst e1
    simp only [show decide (L.curW s = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = true from
      decide_eq_true rfl, ↓reduceIte]
    refine WP.spec_bind (sched.action.spec s) ?_
    rintro i rfl
    by_cases e2 : L.actionW s = sched.ACTION_RESUME_CURRENT
    · have hres : σ.schedulerAction = .resumeCurThread := by
        rw [H.sch.act, e2, hres0]; simp [actOfA]
      simp only [e2, ↓reduceIte]
      rw [is_schedulable_eqA, bind_ok, schedulable_eqA H.toSchedSRN H.curT H.relCur hst]
      by_cases e3 : Fl4SpecA64.schedulable (specPtr (L.curW s)) σ = true
      · simp only [e3, ↓reduceIte, WP.spec_ok]
        refine ⟨WritesIn.refl _ _, ?_⟩
        rw [stsActA_eq_self (by intro h; exact h.2.2 e3)]; exact H
      · simp only [e3, Bool.false_eq_true, ↓reduceIte]
        refine WP.spec_mono (sched.set_action.spec s _) ?_
        rintro s' rfl
        have e4 : stsActA σ (specPtr (L.curW s)) = { σ with schedulerAction := .chooseNewThread } := by
          unfold stsActA
          rw [if_pos ⟨hcur.symm, hres, e3⟩]
        rw [e4]
        refine ⟨writesIn_wr (s := s) (v := sched.ACTION_CHOOSE_NEW) ?_, H.set_action _ ?_ fun u h => by cases h⟩
        · obtain ⟨n, -, hn, hcs⟩ := H.csN
          have hc := (hcs _).1 H.sch.cpuCs
          unfold Aligned
          have hsa : layout.node.SCHED_ACTION = 16#u64 := by unfold layout.node.SCHED_ACTION; rfl
          rw [nodeAt_valSc (o := layout.node.SCHED_ACTION) H.ksFit (by omega) (by rw [hsa]; simp)]
          have hkb : (L.ksb s).val % 8 = 0 := by
            have h0 : (0#u64 : U64).val < 5376 := by simp
            have h1 := H.place.align _ _ (H.place.irq 0#u64 h0)
            rw [irqSlotA_val H.ksFit h0, show ObjKindA.size (.cnode 0) = 32 from rfl,
              show (0#u64 : U64).val = 0 from rfl] at h1
            omega
          simp [layout.node.SCHED_ACTION]; omega
        · rw [show sched.ACTION_CHOOSE_NEW = 1#u64 by unfold sched.ACTION_CHOOSE_NEW; rfl]; simp [actOfA]
    · simp only [e2, ↓reduceIte, WP.spec_ok]
      refine ⟨WritesIn.refl _ _, ?_⟩
      have hnr : σ.schedulerAction ≠ .resumeCurThread := by
        intro h; rw [H.sch.act] at h
        apply e2; rw [hres0]
        unfold actOfA at h
        by_cases w0 : L.actionW s = 0#u64
        · exact w0
        · rw [if_neg w0] at h; split_ifs at h
      rw [stsActA_eq_self (by intro h; exact hnr h.2.1)]; exact H
  · rw [show decide (t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) = false from decide_eq_false e1]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨WritesIn.refl _ _, ?_⟩
    rw [stsActA_eq_self (by intro h; exact e1 (specPtr_inj (h.1.trans hcur)))]; exact H

end

end

end Fl4ProofsA64.P3.Sched
