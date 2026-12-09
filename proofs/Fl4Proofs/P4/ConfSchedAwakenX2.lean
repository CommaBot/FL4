/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1, `awaken` part 2**: the single-state invariant `AwInvX` of the loop, the
ready time of a queued thread, one round's exit and the preservation of `AwInvX`. Port of the A64 `ConfSchedAwaken`.
`AwInvX` (one state): `rqOk` (every queued thread has a TCB with a context whose refill list is not empty), `sorted` by head
refill time, `dom` (`PasRefined.domMap`), `swDom` (a `switchThread` candidate is in the current domain), **[S] `cls`** (every
queued thread is readable or silent), `scRead`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfSchedFrameX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

structure AwInvX (aag : PASX L) (l : L) (σ : State DetExt) : Prop where
  rqOk : ∀ t ∈ σ.releaseQueue, ∃ x sc c n, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧
    σ.kheap sc = some (.schedContext c n) ∧ c.scRefills ≠ []
  sorted : σ.releaseQueue.Pairwise (fun a b => the (readTcbReadyTime a σ) ≤ the (readTcbReadyTime b σ))
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  swDom : ∀ p, σ.schedulerAction = .switchThread p → ∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbDomain = σ.curDomain
  cls : ∀ t ∈ σ.releaseQueue, aag.canRead t ∨ SilentX aag l t
  scRead : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead t → aag.canRead sc

theorem AwInvX.rqTcb {aag : PASX L} {l : L} {σ : State DetExt} (h : AwInvX aag l σ) : RqTcb σ := fun t ht => by
  obtain ⟨x, sc, _, _, hk, hs, -, -⟩ := h.rqOk t ht
  exact ⟨x, hk, by simp [hs]⟩

theorem the_someX {α : Type} [Nonempty α] (a : α) : the (some a) = a := rfl

theorem getTcb_someX {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    getTcb (Z := DetExt) t σ = some x := by
  unfold getTcb readObject
  rw [hk]

theorem rt_eqX {σ : State DetExt} {t sc : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbSchedContext = some sc) (hsc : σ.kheap sc = some (.schedContext c n)) (hne : c.scRefills ≠ []) :
    readTcbReadyTime t σ = some (refillHd c).rTime := by
  have hg := getTcb_someX hk
  simp [readTcbReadyTime, readReadyTime, readRefillHead, readSchedContext, readObject, threadRead, Lookup.oliftM,
    Lookup.oassert, Lookup.oassertOpt, Lookup.oreturn, Lookup.ofail, ReaderT.bind, ReaderT.pure, Option.bind, hg, hs, hsc, hne,
    the_someX, bind, pure]

theorem rdy_eqX {σ : State DetExt} {h : ObjRef} {q : List ObjRef} (hq : σ.releaseQueue = h :: q) {x : Tcb} {sc : ObjRef}
    {c : SchedContext} {n : Nat} (hk : σ.kheap h = some (.tcb x)) (hs : x.tcbSchedContext = some sc)
    (hsc : σ.kheap sc = some (.schedContext c n)) (hne : c.scRefills ≠ []) :
    readReleaseQNonEmptyAndReady σ = some (decide ((refillHd c).rTime ≤ σ.curTime)) := by
  have hg := getTcb_someX hk
  simp [readReleaseQNonEmptyAndReady, readTcbRefillReady, readScRefillReady, readRefillHead, readSchedContext, readObject,
    readTcbObjRef, threadRead, Lookup.oliftM, Lookup.oassert, Lookup.oassertOpt, Lookup.oreturn, Lookup.ofail, Lookup.asks,
    ReaderT.bind, ReaderT.pure, Option.bind, hq, hg, hs, hsc, hne, refillReady, refillReady', the_someX, bind, pure]

/-- **One round, one run**: the four-field frame, the head leaves the queue, and what the action can become. -/
theorem round_outX {aag : PASX L} {l : L} {σ : State DetExt} (hI : AwInvX aag l σ) {h : ObjRef} {q : List ObjRef}
    (hq : σ.releaseQueue = h :: q) {r : Unit × State DetExt} (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) :
    ∃ x, σ.kheap h = some (.tcb x) ∧ x.tcbSchedContext ≠ none ∧ sfx_Fr σ r.2 ∧
      r.2.releaseQueue = tcbSchedDequeue h σ.releaseQueue ∧
      (r.2.schedulerAction = σ.schedulerAction ∨ (r.2.schedulerAction = .switchThread h ∧ x.tcbDomain = σ.curDomain) ∨
        r.2.schedulerAction = .chooseNewThread) := by
  obtain ⟨x, hk, hs⟩ := hI.rqTcb h (by simp [hq])
  obtain ⟨f, hrq⟩ := sfx_round hI.rqTcb hq hr
  refine ⟨x, hk, hs, f, hrq, ?_⟩
  obtain ⟨b, hb⟩ := round_cases hq hr
  have hk' : (relDeq σ h b).kheap h = some (.tcb x) := hk
  have hnq : h ∉ (relDeq σ h b).releaseQueue := by simp [relDeq, tcbSchedDequeue]
  rcases psw_cases hk' hs hnq hb with ⟨-, e⟩ | ⟨hd, -, e⟩ | ⟨-, -, y, hy, e⟩
  · rw [e]
    exact Or.inl rfl
  · rw [e]
    exact Or.inr (Or.inl ⟨rfl, hd⟩)
  · rw [e]
    exact Or.inr (Or.inr (sfx_resched hy).2.1)

theorem rt_kheapX {aag : PASX L} {l : L} {σ σ' : State DetExt} (hI : AwInvX aag l σ) (h : σ'.kheap = σ.kheap) {t : ObjRef}
    (ht : t ∈ σ.releaseQueue) : readTcbReadyTime t σ' = readTcbReadyTime t σ := by
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hI.rqOk t ht
  rw [rt_eqX (σ := σ) hk hs hsc hne, rt_eqX (σ := σ') ((congrFun h t).trans hk) hs ((congrFun h sc).trans hsc) hne]

theorem dequeue_memX {h t : ObjRef} {m : List ObjRef} (ht : t ∈ tcbSchedDequeue h m) : t ∈ m := (List.mem_filter.mp ht).1

/-- **A round keeps `AwInvX`.** -/
theorem awInvX_round {aag : PASX L} {l : L} {σ : State DetExt} (hI : AwInvX aag l σ) {h : ObjRef} {q : List ObjRef}
    (hq : σ.releaseQueue = h :: q) {r : Unit × State DetExt} (hr : r ∈ ((tcbReleaseDequeue : SMonad DetExt Unit) σ).1) :
    AwInvX aag l r.2 := by
  obtain ⟨x, hk, -, f, hrq, hact⟩ := round_outX hI hq hr
  have f1 : r.2.kheap = σ.kheap := (congrArg (fun s : State DetExt => s.kheap) f.eq).trans rfl
  have f2 : r.2.curDomain = σ.curDomain := (congrArg (fun s : State DetExt => s.curDomain) f.eq).trans rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hrq] at ht
    obtain ⟨x', sc, c, n, h1, h2, h3, h4⟩ := hI.rqOk t (dequeue_memX ht)
    exact ⟨x', sc, c, n, (congrFun f1 t).trans h1, h2, (congrFun f1 sc).trans h3, h4⟩
  · rw [hrq]
    have := hI.sorted.sublist (List.filter_sublist (p := fun x => decide (h ≠ x)))
    refine this.imp_of_mem (fun {a b} ha hb hab => ?_)
    rw [rt_kheapX hI f1 (dequeue_memX (h := h) (m := σ.releaseQueue) ha),
      rt_kheapX hI f1 (dequeue_memX (h := h) (m := σ.releaseQueue) hb)]
    exact hab
  · intro p x' h'
    rw [f1] at h'
    exact hI.dom p x' h'
  · intro p hp
    rcases hact with e | ⟨e, hd⟩ | e
    · obtain ⟨x', hk', hd'⟩ := hI.swDom p (e ▸ hp)
      exact ⟨x', (congrFun f1 p).trans hk', hd'.trans f2.symm⟩
    · rw [e] at hp
      cases hp
      exact ⟨x, (congrFun f1 _).trans hk, hd.trans f2.symm⟩
    · rw [e] at hp
      cases hp
  · intro t ht
    rw [hrq] at ht
    exact hI.cls t (dequeue_memX ht)
  · intro t x' sc h1 h2 h3
    rw [f1] at h1
    exact hI.scRead t x' sc h1 h2 h3

/-- With a non-empty queue the loop condition is "the head is ready". -/
theorem cond_iffX {aag : PASX L} {l : L} {σ : State DetExt} (hI : AwInvX aag l σ) {h : ObjRef} {q : List ObjRef}
    (hq : σ.releaseQueue = h :: q) :
    (the (readReleaseQNonEmptyAndReady σ) = true) ↔ the (readTcbReadyTime h σ) ≤ σ.curTime := by
  obtain ⟨x, sc, c, n, hk, hs, hsc, hne⟩ := hI.rqOk h (by simp [hq])
  rw [rdy_eqX hq hk hs hsc hne, rt_eqX hk hs hsc hne, the_someX, the_someX]
  exact decide_eq_true_iff

end

end Fl4Proofs.P4
