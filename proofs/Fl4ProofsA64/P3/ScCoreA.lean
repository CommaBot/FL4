/-
P3 (aarch64, A64-P3-MCS gen 3): **the multi-core scheduler-queue relation** `SchedCoreA` (ruling 22:14Z: gen 2's
`relCur` generalised; x86 `P3/SchedRel`'s `SchedCore` for every core, A64 P1's `SchedQueuesInvX` without its
thread-state, action and endpoint parts).

* **`SchedCoreA st T Cs s Q R`** — the scheduler's own words on every core `c ∈ Cs` (`Cs` = the cores `< numNodes`,
  `JAtZA.csN`), with ghost lists `Q c p` (ready queue of priority `p` on core `c`) and `R c` (release queue of `c`):
  queue relations, bitmaps, `IN_QUEUES` bits (`Q_QUEUED` / `Q_RELEASE`), affinities, priorities, node and TCB
  placement (x86 `SchedCore`'s `tcbs` / `node` / `aff` / `prio` / `ready` / `release` / `inQ` / `queued` /
  `released` / `excl`, every core). It leaves out what P1 also states about thread states (`runQ` / `runR` /
  `actOK`), the action word and the endpoint queues (`eps`), as x86 does: the IPC code changes those.
  **`SchedQueuesInvX.toCoreA`**: it is a projection of A64 P1's invariant (the join).
* `SchedCoreA.memT` / `memTR` / `notQ` / `notR` / `QR` (P1's, over `SchedCoreA`); **`SchedCoreA.relBit`**: a thread of
  core `c` has its release bit iff it is in `R c` (gen 2's `relCur` at any thread on its core).
* **`SchedCoreA.agree`** (P1 `inv_of_agree'`): a change that keeps the `Sched` links, the queue words of every node,
  and the `IN_QUEUES` / affinity / priority fields keeps `SchedCoreA`.
* **`core_ready_step`** (P1 `inv_ready_step`) and **`sched.enqueue.coreA`** (P1 `sched.enqueue.inv` + `.foot`):
  `enqueue` keeps `SchedCoreA` with the ghost list `enqQA` (the thread prepended to its core's queue of its
  priority unless queued), writing inside `QFoot`.

No named premise.
-/
import Fl4ProofsA64.P3.ScCheckA
import Fl4ProofsA64.P1.QueueSchedInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The scheduler queues of every core** (module docstring; x86 `SchedCore`, all cores). -/
structure SchedCoreA (T Cs : Set U64) (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64) : Prop where
  tcbs : TcbPlaced T
  nodes : ∀ c ∈ Cs, NodePlaced st T s c
  aff : ∀ t ∈ T, L.mem s (affA t) ∈ Cs
  prio : ∀ t ∈ T, (L.mem s (prioA t)).val < 256
  ready : ∀ c ∈ Cs, ReadyQueues st T s c (Q c)
  release : ∀ c ∈ Cs, QueueRel (L.mem s) T .Sched (L.relQ s c) (R c)
  inQ : ∀ c ∈ Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Q c p, L.mem s (affA t) = c ∧ L.mem s (prioA t) = p
  inR : ∀ c ∈ Cs, ∀ t ∈ R c, L.mem s (affA t) = c
  queued : ∀ t ∈ T, ((L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ↔
    t ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)))
  released : ∀ t ∈ T, ((L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64 ↔ t ∈ R (L.mem s (affA t)))
  excl : ∀ t ∈ T, t ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)) → t ∉ R (L.mem s (affA t))

/-- The ghost lists after `enqueue t` (P1 `sched.enqueue.inv`'s): `t` prepended to its core's queue of its
priority, unless it is queued already. -/
def enqQA (s : S) (t : U64) (Q : U64 → U64 → List U64) : U64 → U64 → List U64 :=
  if (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 then Q
  else Function.update Q (L.mem s (affA t)) (Function.update (Q (L.mem s (affA t))) (L.mem s (prioA t))
    (t :: Q (L.mem s (affA t)) (L.mem s (prioA t))))

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64} {s : S}
  {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **`SchedCoreA` is a projection of A64 P1's queue invariant** (the join). -/
theorem _root_.Fl4ProofsA64.P1.SchedQueuesInvX.toCoreA {Ω X : Set U64} {H : Heap} (h : SchedQueuesInvX st T Cs Ω H X s Q R) :
    SchedCoreA st T Cs s Q R :=
  ⟨h.tcbs, h.nodes, h.aff, h.prio, h.ready, h.release, h.inQ, h.inR, h.queued, h.released, h.excl⟩

namespace SchedCoreA

theorem memT (h : SchedCoreA st T Cs s Q R) {c p : U64} (hc : c ∈ Cs) (hp : p.val < 256) {y : U64}
    (hy : y ∈ Q c p) : y ∈ T := ((h.ready c hc).1.rel p hp).mem y hy

theorem memTR (h : SchedCoreA st T Cs s Q R) {c : U64} (hc : c ∈ Cs) {y : U64} (hy : y ∈ R c) : y ∈ T :=
  (h.release c hc).mem y hy

theorem notQ (h : SchedCoreA st T Cs s Q R) {t : U64} (ht : t ∈ T)
    (h0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) {c p : U64} (hc : c ∈ Cs) (hp : p.val < 256) :
    t ∉ Q c p := by
  intro hm
  obtain ⟨e1, e2⟩ := h.inQ c hc p hp t hm
  exact ((h.queued t ht).2 (by rw [e1, e2]; exact hm)) h0

theorem notR (h : SchedCoreA st T Cs s Q R) {t : U64} (ht : t ∈ T)
    (h0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) {c : U64} (hc : c ∈ Cs) : t ∉ R c := by
  intro hm
  have e1 := h.inR c hc t hm
  exact ((h.released t ht).2 (by rw [e1]; exact hm)) h0

theorem QR (h : SchedCoreA st T Cs s Q R) {c p : U64} (hc : c ∈ Cs) (hp : p.val < 256) {y : U64}
    (hy : y ∈ Q c p) {c' : U64} (hc' : c' ∈ Cs) : y ∉ R c' := by
  intro hr
  obtain ⟨e1, e2⟩ := h.inQ c hc p hp y hy
  have e3 := h.inR c' hc' y hr
  apply h.excl y (h.memT hc hp hy)
  · rw [e1, e2]; exact hy
  · rw [e3]; exact hr

/-- **The release bit of a thread on core `c` is its membership of `R c`** (gen 2's `relCur`, at any thread). -/
theorem relBit (h : SchedCoreA st T Cs s Q R) {t : U64} (ht : t ∈ T) {c : U64} (hc : L.mem s (affA t) = c) :
    (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 ↔ t ∉ R c := by
  rw [← hc]
  constructor
  · intro h0 hm; exact ((h.released t ht).2 hm) h0
  · intro hn; by_contra h1; exact hn ((h.released t ht).1 h1)

/-- **`SchedCoreA` only reads the queues' words** (P1 `inv_of_agree'`, priorities kept). -/
theorem agree {s' : S} (h : SchedCoreA st T Cs s Q R) (hk : L.ksb s' = L.ksb s)
    (hlink : ∀ y ∈ T, L.mem s' (nextA .Sched y) = L.mem s (nextA .Sched y) ∧
      L.mem s' (prevA .Sched y) = L.mem s (prevA .Sched y))
    (hnode : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 64 ∨ o.val = 72 ∨ 136 ≤ o.val) →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o))
    (hinq : ∀ y ∈ T, L.mem s' (inqA y) = L.mem s (inqA y))
    (haff : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y))
    (hprio : ∀ y ∈ T, L.mem s' (prioA y) = L.mem s (prioA y)) : SchedCoreA st T Cs s' Q R := by
  have hT := h.tcbs
  have hn : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 64 ∨ o.val = 72 ∨ 136 ≤ o.val) →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o h1 h2 h3; rw [nodeAt_of_ksb hk]; exact hnode c hc o h1 h2 h3
  have hrel : ∀ {q xs}, QueueRel (L.mem s) T .Sched q xs → QueueRel (L.mem s') T .Sched q xs := fun hq =>
    ⟨hq.nodup, hq.mem, hq.head, hq.last, hq.seg.congr fun y hy =>
      ⟨(hlink y (hq.mem y hy)).2, (hlink y (hq.mem y hy)).1⟩⟩
  refine ⟨hT, fun c hc => (h.nodes c hc).ksb hk, fun y hy => (haff y hy) ▸ h.aff y hy,
    fun y hy => (hprio y hy) ▸ h.prio y hy, fun c hc => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv : ViewsEq st s s' c := by
      refine ⟨fun p hp => ?_, ?_, fun g hg => ?_⟩
      · simp only [LawfulStore.rqQ]
        rw [hn c hc _ (by rw [rqOff_val hp]; omega) (by rw [rqOff_val hp]; omega) (by rw [rqOff_val hp]; omega),
          hn c hc _ (by rw [rqTailOff_val hp]; omega) (by rw [rqTailOff_val hp]; omega)
            (by rw [rqTailOff_val hp]; omega)]
      · exact hn c hc _ (by rw [l1Off_val]; omega) (by rw [l1Off_val]) (by rw [l1Off_val]; omega)
      · exact hn c hc _ (by rw [l2Off_val hg]; omega) (by rw [l2Off_val hg]; omega) (by rw [l2Off_val hg]; omega)
    refine ⟨(h.ready c hc).1.agree hv.1 fun p hp y hy => ?_, (h.ready c hc).2.views hv⟩
    exact hlink y (((h.ready c hc).1.rel p hp).mem y hy)
  · have e : L.relQ s' c = L.relQ s c := by
      simp only [LawfulStore.relQ]
      rw [hn c hc _ (by rw [relh_val]; omega) (by rw [relh_val]) (by rw [relh_val]; simp),
        hn c hc _ (by rw [relt_val]; omega) (by rw [relt_val]) (by rw [relt_val]; omega)]
    rw [e]; exact hrel (h.release c hc)
  · intro c hc p hp y hy
    have := h.inQ c hc p hp y hy
    have hyT := h.memT hc hp hy
    exact ⟨(haff y hyT).trans this.1, (hprio y hyT).trans this.2⟩
  · intro c hc y hy
    exact (haff y (h.memTR hc hy)).trans (h.inR c hc y hy)
  · intro y hy
    rw [hinq y hy, haff y hy, hprio y hy]; exact h.queued y hy
  · intro y hy
    rw [hinq y hy, haff y hy]; exact h.released y hy
  · intro y hy hq
    rw [haff y hy, hprio y hy] at hq
    rw [haff y hy]
    exact h.excl y hy hq

end SchedCoreA

/-! ## A step on one ready queue (P1 `inv_ready_step`) -/

/-- **`SchedCoreA` after an operation that replaces the ready queue `(c, p)` of thread `t` by `xs'`**, touching only
the footprint `QFoot` of `W` (P1 `inv_ready_step`, the queue part). -/
theorem core_ready_step {s' : S} {t c p : U64} {W xs' : List U64} {tIn : Prop}
    (h : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs) (ht : t ∈ T) (hca : L.mem s (affA t) = c)
    (hpa : L.mem s (prioA t) = p) (hW1 : ∀ w ∈ W, w = t ∨ w ∈ Q c p) (hWt : t ∈ W → ∀ c' ∈ Cs, t ∉ R c')
    (hw : WritesIn st s s' (L.QFoot s W c (136 ≤ ·) t))
    (hRc : ReadyQueues st T s' c (Function.update (Q c) p xs'))
    (hmem : ∀ y, y ∈ xs' ↔ (y = t ∧ tIn) ∨ (y ≠ t ∧ y ∈ Q c p))
    (hqq : (L.mem s' (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ↔ tIn)
    (hqr : L.mem s' (inqA t) &&& sched.Q_RELEASE = L.mem s (inqA t) &&& sched.Q_RELEASE)
    (hnr : tIn → t ∉ R c) :
    SchedCoreA st T Cs s' (Function.update Q c (Function.update (Q c) p xs')) R := by
  have hT := h.tcbs
  have hc : c ∈ Cs := hca ▸ h.aff t ht
  have hp : p.val < 256 := hpa ▸ h.prio t ht
  have hN := h.nodes c hc
  have hN' := h.nodes _ hcur
  have hW : ∀ w ∈ W, w ∈ T := fun w hw' => by
    rcases hW1 w hw' with rfl | hq
    · exact ht
    · exact h.memT hc hp hq
  have haff : ∀ y ∈ T, L.mem s' (affA y) = L.mem s (affA y) := fun y hy => aff_qfoot hT hW hN hN' ht hw hy
  have hprio : ∀ y ∈ T, L.mem s' (prioA y) = L.mem s (prioA y) := fun y hy => prio_qfoot hT hW hN hN' ht hw hy
  have hinq : ∀ y ∈ T, y ≠ t → L.mem s' (inqA y) = L.mem s (inqA y) :=
    fun y hy hyt => inq_qfoot hT hW hN hN' ht hw hy hyt
  have hWQ : ∀ c' ∈ Cs, c' ≠ c → ∀ p' : U64, p'.val < 256 → ∀ y ∈ Q c' p', y ∉ W := by
    intro c' hc' hne p' hp' y hy hyW
    have e := (h.inQ c' hc' p' hp' y hy).1
    rcases hW1 y hyW with rfl | hq
    · exact hne (e.symm.trans hca)
    · exact hne (e.symm.trans (h.inQ c hc p hp y hq).1)
  have hWR : ∀ c' ∈ Cs, ∀ y ∈ R c', y ∉ W := by
    intro c' hc' y hy hyW
    rcases hW1 y hyW with rfl | hq
    · exact hWt hyW c' hc' hy
    · exact h.QR hc hp hq hc' hy
  refine ⟨hT, fun c' hc' => (h.nodes c' hc').ksb hw.1, fun y hy => (haff y hy) ▸ h.aff y hy,
    fun y hy => (hprio y hy) ▸ h.prio y hy, fun c' hc' => ?_, fun c' hc' => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases e : c' = c
    · subst e; rw [Function.update_self]; exact hRc
    · rw [Function.update_of_ne e]
      exact (h.ready c' hc').qfoot hT hW hN hN' ht hw (h.nodes c' hc') (fun e' => absurd e' e)
        (hWQ c' hc' e)
  · rw [relQ_qfoot hT hW hN hN' ht hw (h.nodes c' hc') (fun _ => by omega)]
    exact (h.release c' hc').qfoot hT hW hN hN' ht hw (fun _ => hWR c' hc')
  · intro c' hc' p' hp' y hy
    rcases mem_upd2.1 hy with ⟨rfl, rfl, hy'⟩ | ⟨-, hy'⟩
    · rcases (hmem y).1 hy' with ⟨rfl, -⟩ | ⟨-, hq⟩
      · exact ⟨(haff y ht).trans hca, (hprio y ht).trans hpa⟩
      · have := h.inQ c' hc p' hp y hq
        exact ⟨(haff y (h.memT hc hp hq)).trans this.1, (hprio y (h.memT hc hp hq)).trans this.2⟩
    · have := h.inQ c' hc' p' hp' y hy'
      exact ⟨(haff y (h.memT hc' hp' hy')).trans this.1, (hprio y (h.memT hc' hp' hy')).trans this.2⟩
  · intro c' hc' y hy
    exact (haff y (h.memTR hc' hy)).trans (h.inR c' hc' y hy)
  · intro y hy
    rw [haff y hy, hprio y hy]
    by_cases e : y = t
    · subst e
      rw [hqq, hca, hpa, Function.update_self, Function.update_self, hmem]
      simp
    · rw [hinq y hy e, h.queued y hy, mem_upd2]
      constructor
      · intro hq
        by_cases e2 : L.mem s (affA y) = c ∧ L.mem s (prioA y) = p
        · obtain ⟨e3, e4⟩ := e2
          left; refine ⟨e3, e4, (hmem y).2 (Or.inr ⟨e, ?_⟩)⟩
          rw [← e3, ← e4]; exact hq
        · exact Or.inr ⟨e2, hq⟩
      · rintro (⟨e3, e4, hq⟩ | ⟨-, hq⟩)
        · rcases (hmem y).1 hq with ⟨e5, -⟩ | ⟨-, hq'⟩
          · exact absurd e5 e
          · rw [e3, e4]; exact hq'
        · exact hq
  · intro y hy
    rw [haff y hy]
    by_cases e : y = t
    · subst e; rw [hqr]; exact h.released y hy
    · rw [hinq y hy e]; exact h.released y hy
  · intro y hy hq
    rw [haff y hy] at hq ⊢
    rw [hprio y hy] at hq
    rcases mem_upd2.1 hq with ⟨e3, e4, hq'⟩ | ⟨e3, hq'⟩
    · rcases (hmem y).1 hq' with ⟨rfl, hin⟩ | ⟨-, hq''⟩
      · rw [e3]; exact hnr hin
      · exact h.excl y hy (by rw [e3, e4]; exact hq'')
    · exact h.excl y hy hq'

/-! ## `enqueue` (P1 `sched.enqueue.inv`) -/

/-- **`enqueue` keeps `SchedCoreA`** with the ghost lists `enqQA`, writing inside `QFoot` of its queue (P1
`sched.enqueue.inv` + `sched.enqueue.foot`), for a thread that is queued already or not released. -/
theorem sched.enqueue.coreA (s : S) (t : obj.Tcb) (h : SchedCoreA st T Cs s Q R) (hcur : L.cpu s ∈ Cs)
    (ht : t ∈ T)
    (hr : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.enqueue st s t ⦃ s' => SchedCoreA st T Cs s' (enqQA st s t Q) R ∧
      WritesIn st s s' (L.QFootS s (t :: Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t) ∧
      L.mem s' (inqA t) = (if (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 then L.mem s (inqA t)
        else L.mem s (inqA t) ||| sched.Q_QUEUED) ⦄ := by
  have hT := h.tcbs
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hN := h.nodes _ hc
  have hN' := h.nodes _ hcur
  have hR1 := h.ready _ hc
  have h1 := sched.enqueue.ready s t _ hT ht hp hN hN' hR1 (fun h0 p hp => h.notQ ht h0 hc hp)
  have h2 := sched.enqueue.footS s t _ hT ht hp hN hN' (hR1.1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)
  refine WP.spec_mono (WP.spec_and h1 h2) ?_
  rintro s' ⟨hRc, hwS, hinq⟩
  have hw := hwS.mono fun _ h => h.toQFoot
  refine ⟨?_, hwS, hinq⟩
  unfold enqQA
  by_cases hqd : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
  · rw [if_pos hqd] at hRc hinq ⊢
    have htq := (h.queued t ht).1 hqd
    have := core_ready_step (W := t :: Q _ _) (xs' := Q (L.mem s (affA t)) (L.mem s (prioA t))) (tIn := True)
      h hcur ht rfl rfl (fun w hw => List.mem_cons.1 hw)
      (fun _ c' hc' hm => h.QR hc hp htq hc' hm) hw (by rw [Function.update_eq_self]; exact hRc)
      (fun y => by by_cases e : y = t <;> simp [e, htq]) (by rw [hinq]; simpa using hqd) (by rw [hinq])
      (fun _ => h.QR hc hp htq hc)
    simpa [Function.update_eq_self] using this
  · have hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := not_not.1 hqd
    rw [if_neg hqd] at hRc hinq ⊢
    exact core_ready_step (W := t :: Q _ _) (tIn := True) h hcur ht rfl rfl (fun w hw => List.mem_cons.1 hw)
      (fun _ c' hc' => h.notR ht (hr hq0) hc') hw hRc
      (fun y => by by_cases e : y = t <;> simp [e])
      (by rw [hinq, or_qq_qq]; simpa using qq_ne) (by rw [hinq, or_qq_qr])
      (fun _ => h.notR ht (hr hq0) hc)

end

end

end Fl4ProofsA64.P3.Sched
