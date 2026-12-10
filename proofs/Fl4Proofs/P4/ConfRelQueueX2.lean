/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `tcbReleaseEnqueue` in two runs** (A64 `ConfRelQueue`, second half).
Every outcome of `tcbReleaseEnqueue x` is the pure insertion `insR` (up to the unobserved timer flag), and inserting the same thread respects
`ReadsEquivX` / `AffectsEquivX`. Premises, single-state: [S] `RelSorted` (the queue's ready times do not decrease), [S] `SchedRead` (an observed
thread's scheduling context is observed). No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfRelQueueX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-! ### The run of `tcbReleaseEnqueue` -/

variable {L : Type} [HasIoAbs L]

/-- The ready time of a thread in a state (`read_tcb_ready_time`). -/
def rtOf (s : State DetExt) (y : ObjRef) : Option Time := readTcbReadyTime y s

/-- Its value, `0` when undefined (the run fails then). -/
def rv (s : State DetExt) (y : ObjRef) : Time := (rtOf s y).getD 0

theorem mapM_run (f : ObjRef → State DetExt → Option Time) : ∀ (q : List ObjRef) (s : State DetExt) (r : List Time) (s2 : State DetExt),
    (r, s2) ∈ (NonDet.mapM (fun t => NonDet.getsThe (f t)) q s).1 →
    s2 = s ∧ (∀ y ∈ q, (f y s).isSome) ∧ r = q.map (fun y => (f y s).getD 0)
  | [], s, r, s2, h => by
    have h' : (r, s2) = ([], s) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨rfl, by simp, rfl⟩
  | a :: ys, s, r, s2, h => by
    obtain ⟨x, hx, y, hy, h3⟩ : ∃ x ∈ (NonDet.getsThe (f a) s).1, ∃ y ∈ (NonDet.mapM (fun t => NonDet.getsThe (f t)) ys x.2).1,
        (r, s2) ∈ (NonDet.pure (x.1 :: y.1) y.2).1 := h
    have hx' : x ∈ (NonDet.assertOpt (f a s) s).1 := hx
    cases hfa : f a s with
    | none => rw [hfa] at hx'; exact absurd hx' (Set.notMem_empty _)
    | some b =>
      rw [hfa] at hx'
      have hx2 : x = (b, s) := hx'
      subst hx2
      obtain ⟨e1, e2, e3⟩ := mapM_run f ys s y.1 y.2 hy
      have h4 : (r, s2) = (b :: y.1, y.2) := h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      refine ⟨e1, fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · simp [hfa]
        · exact e2 z hz
      · simp [e3, hfa]

theorem zip_map_self {α β : Type} (g : α → β) : ∀ q : List α, q.zip (q.map g) = q.map fun y => (y, g y)
  | [] => rfl
  | a :: q => by simp [zip_map_self g q]

/-- Every outcome of `orderedInsert` into the release queue is the pure insertion `insR`, from the unchanged state. -/
theorem orderedInsert_run (R : Time → Time → Prop) (x : ObjRef) (q : List ObjRef) (s : State DetExt) (r : List ObjRef) (s2 : State DetExt)
    (h : (r, s2) ∈ (Fl4Spec.orderedInsert x q (readTcbReadyTime (Z := DetExt)) R s).1) :
    s2 = s ∧ (∀ y ∈ x :: q, (rtOf s y).isSome) ∧ r = insR R (rv s x) x (zsOf (rv s) q) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, he⟩ : ∃ a ∈ (NonDet.getsThe (readTcbReadyTime (Z := DetExt) x) s).1,
      ∃ b ∈ (NonDet.mapM (fun t' => NonDet.getsThe (readTcbReadyTime (Z := DetExt) t')) q a.2).1,
      ∃ c ∈ (NonDet.pure (q.zip b.1) b.2).1,
      ∃ d ∈ (NonDet.pure (c.1.takeWhile (fun z => decide (R z.2 a.1)) ++ [(x, a.1)] ++ c.1.dropWhile (fun z => decide (R z.2 a.1))) c.2).1,
        (r, s2) ∈ (NonDet.pure (d.1.map Prod.fst) d.2).1 := h
  have ha' : a ∈ (NonDet.assertOpt (rtOf s x) s).1 := ha
  cases hx : rtOf s x with
  | none => rw [hx] at ha'; exact absurd ha' (Set.notMem_empty _)
  | some v =>
    rw [hx] at ha'
    have ha2 : a = (v, s) := ha'
    subst ha2
    obtain ⟨e1, e2, e3⟩ := mapM_run (fun y s => rtOf s y) q s b.1 b.2 hb
    have hc2 : c = (q.zip b.1, b.2) := hc
    subst hc2
    have hd2 : d = _ := hd
    have he2 : (r, s2) = _ := he
    subst hd2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he2
    refine ⟨e1, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [hx]
      · exact e2 y hy
    · simp only [e3, zip_map_self, insR, rv, hx, Option.getD_some]
      rfl

theorem tcbReleaseEnqueue_runX (x : ObjRef) (s : State DetExt) (r : Unit) (s2 : State DetExt) (h : (r, s2) ∈ (tcbReleaseEnqueue x s).1) :
    (∀ y ∈ x :: s.releaseQueue, (rtOf s y).isSome) ∧
      ∃ b, s2 = { s with releaseQueue := insR (· ≤ ·) (rv s x) x (zsOf (rv s) s.releaseQueue), reprogramTimer := b } := by
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ : ∃ a ∈ (NonDet.gets (fun s : State DetExt => s.releaseQueue) s).1,
      ∃ b ∈ (readyTimesAppend x a.1 a.2).1, ∃ c ∈ (setReleaseQueue (Z := DetExt) b.1 b.2).1,
        (r, s2) ∈ (NonDet.when (a.1 = [] ∨ the b.1.head? ≠ the a.1.head?) (NonDet.modify fun s : State DetExt => { s with reprogramTimer := true }) c.2).1 := h
  have ha2 : a = (s.releaseQueue, s) := ha
  subst ha2
  obtain ⟨e1, e2, e3⟩ := orderedInsert_run _ x s.releaseQueue s b.1 b.2 hb
  have hc2 : c = ((), { b.2 with releaseQueue := b.1 }) := hc
  subst hc2
  refine ⟨e2, ?_⟩
  unfold NonDet.when at hd
  split at hd
  · have h5 : (r, s2) = ((), { ({ b.2 with releaseQueue := b.1 } : State DetExt) with reprogramTimer := true }) := hd
    refine ⟨true, ?_⟩
    obtain ⟨-, h6⟩ := Prod.mk.inj h5
    rw [h6, e1, e3]
  · have h5 : (r, s2) = ((), ({ b.2 with releaseQueue := b.1 } : State DetExt)) := hd
    refine ⟨s.reprogramTimer, ?_⟩
    obtain ⟨-, h6⟩ := Prod.mk.inj h5
    rw [h6, e1, e3]

/-! ### Reads respects -/

/-- [S] The release queue is sorted by ready time (non-decreasing): `AwInvX.sorted`. -/
def RelSorted (s : State DetExt) : Prop :=
  s.releaseQueue.Pairwise (fun a b => the (readTcbReadyTime a s) ≤ the (readTcbReadyTime b s))

/-- With every member's ready time defined, `RelSorted` is the sortedness of the values `rv`. -/
theorem relSorted_rv {s : State DetExt} (h : RelSorted s) (hd : ∀ y ∈ s.releaseQueue, (rtOf s y).isSome) :
    (s.releaseQueue.map (rv s)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine h.imp_of_mem (fun {a b} ha hb hab => ?_)
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (hd a ha)
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp (hd b hb)
  have e1 : rtOf s a = some va := hva
  have e2 : rtOf s b = some vb := hvb
  have ea : the (readTcbReadyTime a s) = va := by rw [show readTcbReadyTime a s = some va from hva]; rfl
  have eb : the (readTcbReadyTime b s) = vb := by rw [show readTcbReadyTime b s = some vb from hvb]; rfl
  rw [ea, eb] at hab
  show (rtOf s a).getD 0 ≤ (rtOf s b).getD 0
  rw [e1, e2]
  exact hab

/-- [S] What a readable thread reads of its bound scheduling context is readable (the `schedBind` authority of `PasRefined`):
the ready time of an observed thread is then the same in two related states. For the observer `l` likewise. -/
def SchedRead (aag : PASX L) (l : L) (s : State DetExt) : Prop :=
  ∀ y sc, threadRead Tcb.tcbSchedContext y s = some (some sc) →
    (aag.canRead y → aag.canRead sc) ∧ (aag.canAffect l y → aag.canAffect l sc)

theorem readReadyTime_kheap (sc : ObjRef) (u v : State DetExt) (h : u.kheap sc = v.kheap sc) :
    readReadyTime sc u = readReadyTime sc v := by
  unfold readReadyTime readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, Lookup.oreturn, Lookup.ofail, Lookup.oassert, h]
  cases hk : v.kheap sc with
  | none => simp [hk]
  | some o =>
    cases o <;> simp [hk, Lookup.oreturn, Lookup.ofail]
    all_goals (split <;> simp [Lookup.oreturn, Lookup.ofail])

theorem rtOf_congr {s t : State DetExt} {y : ObjRef} (hy : s.kheap y = t.kheap y)
    (hsc : ∀ sc, threadRead Tcb.tcbSchedContext y s = some (some sc) → s.kheap sc = t.kheap sc) : rtOf s y = rtOf t y := by
  have hg : getTcb (Z := DetExt) y s = getTcb y t := by simp [getTcb, readObject, hy]
  have hT : threadRead Tcb.tcbSchedContext y s = threadRead Tcb.tcbSchedContext y t := by
    unfold threadRead Lookup.oliftM
    show (getTcb y s).bind (fun a => some a.tcbSchedContext) = (getTcb y t).bind (fun a => some a.tcbSchedContext)
    rw [hg]
  unfold rtOf readTcbReadyTime
  simp only [bind, ReaderT.bind, hT]
  cases hc : threadRead Tcb.tcbSchedContext y t with
  | none => rfl
  | some o =>
    cases o with
    | none => simp [Lookup.oassert, Lookup.ofail, Lookup.oreturn]
    | some sc =>
      have := hsc sc (hT.trans hc)
      simp [Lookup.oassert, Lookup.oreturn, Lookup.ofail, the, readReadyTime_kheap sc s t this]

theorem kheap_obsX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    (h : aag.canRead p ∨ aag.canAffect l p) : s.kheap p = t.kheap p := by
  rcases h with h | h
  · exact (hI.states _ h).kheap p rfl
  · exact (hA h.1).kheap p h.2

theorem rv_agree {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : SchedRead aag l s) {y : ObjRef} (hy : aag.canRead y ∨ aag.canAffect l y) : rv s y = rv t y := by
  have := rtOf_congr (s := s) (t := t) (kheap_obsX hI hA hy) (fun sc h => by
    rcases hy with hy | hy
    · exact kheap_obsX hI hA (Or.inl ((hs y sc h).1 hy))
    · exact kheap_obsX hI hA (Or.inr ((hs y sc h).2 hy)))
  simp [rv, this]

/-- The filtered insertions agree (`insR_filter` at the release-queue ready times). -/
theorem insR_rq_obs {aag : PASX L} {l : L} {s t : State DetExt} (x : ObjRef) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : (s.releaseQueue.map (rv s)).Pairwise (· ≤ ·) ∧ SchedRead aag l s)
    (ht : (t.releaseQueue.map (rv t)).Pairwise (· ≤ ·)) {P : ObjRef → Prop}
    (hQ : ∀ y, P y → aag.canRead y ∨ aag.canAffect l y)
    (hq : s.releaseQueue.filter (fun y => decide (P y)) = t.releaseQueue.filter (fun y => decide (P y))) :
    (insR (· ≤ ·) (rv s x) x (zsOf (rv s) s.releaseQueue)).filter (fun y => decide (P y)) =
      (insR (· ≤ ·) (rv t x) x (zsOf (rv t) t.releaseQueue)).filter (fun y => decide (P y)) :=
  insR_filter (R := fun a b => a ≤ b) (gs := rv s) (gt := rv t) (qs := s.releaseQueue) (qt := t.releaseQueue)
    (fun _ _ _ => BitVec.le_trans) x _ _ hs.1 ht hq (fun y hy => rv_agree hI hA hs.2 (hQ y hy))
    (fun hx => rv_agree hI hA hs.2 (hQ x hx))

theorem filter_sub {P Q : ObjRef → Prop} (h : ∀ y, P y → Q y) (l : List ObjRef) :
    l.filter (fun y => decide (P y)) = (l.filter (fun y => decide (Q y))).filter (fun y => decide (P y)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  by_cases hp : P y <;> simp [hp, h y]

/-- **`tcbReleaseEnqueue_rr`**: inserting the same thread into the release queue respects `ReadsEquiv`/`AffectsEquiv`. -/
theorem tcbReleaseEnqueue_rrX (aag : PASX L) (l : L) (x : ObjRef) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : RelSorted s ∧ SchedRead aag l s) (ht : RelSorted t ∧ SchedRead aag l t)
    {p q : Unit × State DetExt} (hp : p ∈ ((tcbReleaseEnqueue x : SMonad DetExt Unit) s).1)
    (hq : q ∈ ((tcbReleaseEnqueue x : SMonad DetExt Unit) t).1) : ReadsEquivX aag p.2 q.2 ∧ AffectsEquivX aag l p.2 q.2 := by
  obtain ⟨hd1, b, hp2⟩ := tcbReleaseEnqueue_runX x s p.1 p.2 hp
  obtain ⟨hd2, b', hq2⟩ := tcbReleaseEnqueue_runX x t q.1 q.2 hq
  have hs' : (s.releaseQueue.map (rv s)).Pairwise (· ≤ ·) ∧ SchedRead aag l s :=
    ⟨relSorted_rv hs.1 fun y hy => hd1 y (List.mem_cons_of_mem _ hy), hs.2⟩
  have ht' := relSorted_rv ht.1 fun y hy => hd2 y (List.mem_cons_of_mem _ hy)
  have hR : ∀ P : ObjRef → Prop, (∀ y, P y → aag.canRead y) →
      (insR (· ≤ ·) (rv s x) x (zsOf (rv s) s.releaseQueue)).filter (fun y => decide (P y)) =
        (insR (· ≤ ·) (rv t x) x (zsOf (rv t) t.releaseQueue)).filter (fun y => decide (P y)) := fun P hP =>
    insR_rq_obs x hI hA hs' ht' (fun y hy => Or.inl (hP y hy))
      (by rw [filter_sub hP s.releaseQueue, filter_sub hP t.releaseQueue]
          exact congrArg (fun l => l.filter (fun y => decide (P y))) hI.releaseQueue)
  refine ⟨?_, ?_⟩
  · rw [hp2, hq2]
    exact { hI with
      states := fun d hd => { hI.states d hd with
        releaseQueue := hR (fun y => aag.objAbs y = d) (fun y e => by
          show SubjectReads aag.policy aag.subject (aag.objAbs y)
          rw [e]; exact hd) }
      releaseQueue := hR (fun y => aag.canRead y) (fun _ h => h) }
  · rw [hp2, hq2]
    intro hc
    exact { hA hc with
      releaseQueue := insR_rq_obs x hI hA hs' ht' (P := fun y => SubjectReads aag.policy l (aag.objAbs y)) (fun y hy => Or.inr ⟨hc, hy⟩)
        (hA hc).releaseQueue }

end

end Fl4Proofs.P4
