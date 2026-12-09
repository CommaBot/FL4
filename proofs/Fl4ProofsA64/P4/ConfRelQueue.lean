/-
P4 (DESIGN.md §9), confidentiality **C5 shared module: insertion into the release queue** (`tcb_release_enqueue`; the MCS
`postpone` of Slice B's `endTimeslice`/`chargeBudget` and Slice C's `awaken`/`commitTime` reuses it).

`tcbReleaseEnqueue x` inserts `x` into `releaseQueue` ordered by the ready time of the head refill of the bound scheduling
context (`orderedInsert`, `(· ≤ ·)`). `ReadsEquiv` compares the queue only through the filter by readable labels.

* `insR`: the pure result of `orderedInsert`; `tcbReleaseEnqueue_run`: every outcome is `{ s with releaseQueue := insR …,
  reprogramTimer := b }` (so the run is deterministic up to the unobserved flag `b`).
* `insR_filter`: when both queues are sorted by ready time, the filtered insertions agree: an observed `x` has equal ready times in
  both runs, an unobserved `x` is filtered out and `takeWhile ++ dropWhile` rebuilds the filtered queue whatever its ready time.
* `tcbReleaseEnqueue_rr`: `ReadsRespects` for `tcbReleaseEnqueue x`, any `x`.

Premises (`RelPre`, named, held by the release queue's invariants): **[J]** `RelSorted s`: the queue's ready times are non-decreasing;
**[P]** `SchedRead aag l s`: an observed thread's bound scheduling context is observed (the `schedBind` read authority of `PasRefined`).
No other premise; no ∀-state hook.
-/
import Fl4ProofsA64.P4.ConfRelease

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-! ### Pure list lemmas -/

section Lists
variable {α : Type}

theorem takeWhile_nil_of_all {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = false) → l.takeWhile p = []
  | [], _ => rfl
  | a :: l, h => by simp [List.takeWhile_cons, h a (by simp)]

theorem dropWhile_self_of_all {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = false) → l.dropWhile p = l
  | [], _ => rfl
  | a :: l, h => by simp [List.dropWhile_cons, h a (by simp)]

/-- On a list where `p` is downward closed (`p b → p a` for `a` before `b`), filtering commutes with `takeWhile`. -/
theorem filter_takeWhile {p P : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) →
    (l.takeWhile p).filter P = (l.filter P).takeWhile p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · by_cases hP : P a = true
      · simp [List.takeWhile_cons, List.filter_cons, ha, hP, filter_takeWhile h.2]
      · simp [List.takeWhile_cons, List.filter_cons, ha, hP, filter_takeWhile h.2]
    · have hl : ∀ b ∈ l, p b = false := fun b hb => by
        by_contra hb'
        exact ha (h.1 b hb (by simpa using hb'))
      have hf : ∀ b ∈ l.filter P, p b = false := fun b hb => hl b (List.mem_of_mem_filter hb)
      by_cases hP : P a = true
      · simp [List.takeWhile_cons, List.filter_cons, ha, hP]
      · simp [List.takeWhile_cons, List.filter_cons, ha, hP, takeWhile_nil_of_all hf]

theorem filter_dropWhile {p P : α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => p b = true → p a = true) →
    (l.dropWhile p).filter P = (l.filter P).dropWhile p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · by_cases hP : P a = true
      · simp [List.dropWhile_cons, List.filter_cons, ha, hP, filter_dropWhile h.2]
      · simp [List.dropWhile_cons, List.filter_cons, ha, hP, filter_dropWhile h.2]
    · have hl : ∀ b ∈ l, p b = false := fun b hb => by
        by_contra hb'
        exact ha (h.1 b hb (by simpa using hb'))
      have hf : ∀ b ∈ l.filter P, p b = false := fun b hb => hl b (List.mem_of_mem_filter hb)
      by_cases hP : P a = true
      · simp [List.dropWhile_cons, List.filter_cons, ha, hP]
      · simp [List.dropWhile_cons, List.filter_cons, ha, hP, dropWhile_self_of_all hf]

end Lists

/-- The result of `orderedInsert` on the pairs (thread, ready time): `x` goes after the prefix whose times are `R`-below `v`. -/
def insR (R : Time → Time → Prop) (v : Time) (x : ObjRef) (zs : List (ObjRef × Time)) : List ObjRef :=
  (zs.takeWhile (fun z => decide (R z.2 v)) ++ [(x, v)] ++ zs.dropWhile (fun z => decide (R z.2 v))).map Prod.fst

/-- The thread/ready-time pairs of a queue. -/
abbrev zsOf (g : ObjRef → Time) (q : List ObjRef) : List (ObjRef × Time) := q.map fun y => (y, g y)

/-- **The list core.** Two queues sorted by ready time, equal on the filtered threads (same threads, same times), and an inserted
thread with equal times when it is kept by the filter: the filtered insertions agree. -/
theorem insR_filter {R : Time → Time → Prop} (htr : ∀ a b c, R a b → R b c → R a c) {P : ObjRef → Prop} {gs gt : ObjRef → Time}
    {qs qt : List ObjRef} (x : ObjRef) (vs vt : Time) (hss : (qs.map gs).Pairwise R) (hst : (qt.map gt).Pairwise R)
    (hq : qs.filter (fun y => decide (P y)) = qt.filter (fun y => decide (P y)))
    (hg : ∀ y, P y → gs y = gt y) (hx : P x → vs = vt) :
    (insR R vs x (zsOf gs qs)).filter (fun y => decide (P y)) = (insR R vt x (zsOf gt qt)).filter (fun y => decide (P y)) := by
  have hmono : ∀ {g : ObjRef → Time} {q : List ObjRef} (v : Time), (q.map g).Pairwise R →
      (zsOf g q).Pairwise (fun a b => decide (R b.2 v) = true → decide (R a.2 v) = true) := by
    intro g q v hp
    have : (q.map fun y => (y, g y)).Pairwise (fun a b => decide (R b.2 v) = true → decide (R a.2 v) = true) := by
      rw [List.pairwise_map] at hp ⊢
      exact hp.imp (fun {a b} hab hb => by simpa using htr _ _ _ hab (by simpa using hb))
    exact this
  have hF : ∀ (g : ObjRef → Time) (q : List ObjRef), (zsOf g q).filter (fun z => decide (P z.1)) = (q.filter (fun y => decide (P y))).map fun y => (y, g y) := by
    intro g q
    induction q with
    | nil => rfl
    | cons a q ih => by_cases ha : P a <;> simp [zsOf, List.filter_cons, ha] at ih ⊢ <;> exact ih
  have hFeq : (zsOf gs qs).filter (fun z => decide (P z.1)) = (zsOf gt qt).filter (fun z => decide (P z.1)) := by
    rw [hF, hF, hq]
    apply List.map_congr_left
    intro y hy
    have := hg y (by simpa using (List.mem_filter.mp hy).2)
    simp [this]
  have hfs : ∀ (g : ObjRef → Time) (q : List ObjRef) (v : Time), (q.map g).Pairwise R →
      (insR R v x (zsOf g q)).filter (fun y => decide (P y)) =
        (((zsOf g q).filter (fun z => decide (P z.1))).takeWhile (fun z => decide (R z.2 v)) ++
          (if P x then [(x, v)] else []) ++
          ((zsOf g q).filter (fun z => decide (P z.1))).dropWhile (fun z => decide (R z.2 v))).map Prod.fst := by
    intro g q v hp
    unfold insR
    rw [List.filter_map, List.filter_append, List.filter_append, filter_takeWhile (hmono v hp), filter_dropWhile (hmono v hp)]
    by_cases hx' : P x <;> simp [hx', Function.comp_def]
  rw [hfs gs qs vs hss, hfs gt qt vt hst, hFeq]
  by_cases hx' : P x
  · rw [hx hx']
  · simp only [hx', if_false, List.append_nil, List.map_append]
    rw [← List.map_append, ← List.map_append, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]

/-! ### The run of `tcbReleaseEnqueue` -/

section Run
variable {Z : Type} [StateExt Z] [ExtView Z] {L : Type}

/-- The ready time of a thread in a state (`read_tcb_ready_time`). -/
def rtOf (s : State Z) (y : ObjRef) : Option Time := readTcbReadyTime y s

/-- Its value, `0` when undefined (the run fails then). -/
def rv (s : State Z) (y : ObjRef) : Time := (rtOf s y).getD 0

theorem mapM_run (f : ObjRef → State Z → Option Time) : ∀ (q : List ObjRef) (s : State Z) (r : List Time) (s2 : State Z),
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
theorem orderedInsert_run (R : Time → Time → Prop) (x : ObjRef) (q : List ObjRef) (s : State Z) (r : List ObjRef) (s2 : State Z)
    (h : (r, s2) ∈ (Fl4SpecA64.orderedInsert x q (readTcbReadyTime (Z := Z)) R s).1) :
    s2 = s ∧ (∀ y ∈ x :: q, (rtOf s y).isSome) ∧ r = insR R (rv s x) x (zsOf (rv s) q) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, he⟩ : ∃ a ∈ (NonDet.getsThe (readTcbReadyTime (Z := Z) x) s).1,
      ∃ b ∈ (NonDet.mapM (fun t' => NonDet.getsThe (readTcbReadyTime (Z := Z) t')) q a.2).1,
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

theorem tcbReleaseEnqueue_run (x : ObjRef) (s : State Z) (r : Unit) (s2 : State Z) (h : (r, s2) ∈ (tcbReleaseEnqueue x s).1) :
    (∀ y ∈ x :: s.releaseQueue, (rtOf s y).isSome) ∧
      ∃ b, s2 = { s with releaseQueue := insR (· ≤ ·) (rv s x) x (zsOf (rv s) s.releaseQueue), reprogramTimer := b } := by
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ : ∃ a ∈ (NonDet.gets (fun s : State Z => s.releaseQueue) s).1,
      ∃ b ∈ (readyTimesAppend x a.1 a.2).1, ∃ c ∈ (setReleaseQueue (Z := Z) b.1 b.2).1,
        (r, s2) ∈ (NonDet.when (a.1 = [] ∨ the b.1.head? ≠ the a.1.head?) (NonDet.modify fun s : State Z => { s with reprogramTimer := true }) c.2).1 := h
  have ha2 : a = (s.releaseQueue, s) := ha
  subst ha2
  obtain ⟨e1, e2, e3⟩ := orderedInsert_run _ x s.releaseQueue s b.1 b.2 hb
  have hc2 : c = ((), { b.2 with releaseQueue := b.1 }) := hc
  subst hc2
  refine ⟨e2, ?_⟩
  unfold NonDet.when at hd
  split at hd
  · have h5 : (r, s2) = ((), { ({ b.2 with releaseQueue := b.1 } : State Z) with reprogramTimer := true }) := hd
    refine ⟨true, ?_⟩
    obtain ⟨-, h6⟩ := Prod.mk.inj h5
    rw [h6, e1, e3]
  · have h5 : (r, s2) = ((), ({ b.2 with releaseQueue := b.1 } : State Z)) := hd
    refine ⟨s.reprogramTimer, ?_⟩
    obtain ⟨-, h6⟩ := Prod.mk.inj h5
    rw [h6, e1, e3]

/-! ### Reads respects -/

/-- **[J]** The release queue is sorted by ready time (non-decreasing): the `sorted` field of `ScSchedA`'s invariant (`specRtA`),
at any extension `Z`. -/
def RelSorted (s : State Z) : Prop :=
  s.releaseQueue.Pairwise (fun a b => the (readTcbReadyTime a s) ≤ the (readTcbReadyTime b s))

/-- With every member's ready time defined, `RelSorted` is the sortedness of the values `rv`. -/
theorem relSorted_rv {s : State Z} (h : RelSorted s) (hd : ∀ y ∈ s.releaseQueue, (rtOf s y).isSome) :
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

/-- **[P]** What a readable thread reads of its bound scheduling context is readable (the `schedBind` authority of `PasRefined`):
the ready time of an observed thread is then the same in two related states. For the observer `l` likewise. -/
def SchedRead (aag : PASA L) (l : L) (s : State Z) : Prop :=
  ∀ y sc, threadRead Tcb.tcbSchedContext y s = some (some sc) →
    (aag.canRead y → aag.canRead sc) ∧ (aag.canAffect l y → aag.canAffect l sc)

theorem readReadyTime_kheap (sc : ObjRef) (u v : State Z) (h : u.kheap sc = v.kheap sc) :
    readReadyTime sc u = readReadyTime sc v := by
  unfold readReadyTime readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, Lookup.oreturn, Lookup.ofail, Lookup.oassert, h]
  cases hk : v.kheap sc with
  | none => simp [hk]
  | some o =>
    cases o <;> simp [hk, Lookup.oreturn, Lookup.ofail]
    all_goals (split <;> simp [Lookup.oreturn, Lookup.ofail])

theorem rtOf_congr {s t : State Z} {y : ObjRef} (hy : s.kheap y = t.kheap y)
    (hsc : ∀ sc, threadRead Tcb.tcbSchedContext y s = some (some sc) → s.kheap sc = t.kheap sc) : rtOf s y = rtOf t y := by
  have hg : getTcb (Z := Z) y s = getTcb y t := by simp [getTcb, readObject, hy]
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

theorem rv_agree {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hs : SchedRead aag l s) {y : ObjRef} (hy : aag.canRead y ∨ aag.canAffect l y) : rv s y = rv t y := by
  have := rtOf_congr (s := s) (t := t) (kheap_eq_of_obs hI hA hy) (fun sc h => by
    rcases hy with hy | hy
    · exact kheap_eq_of_obs hI hA (Or.inl ((hs y sc h).1 hy))
    · exact kheap_eq_of_obs hI hA (Or.inr ((hs y sc h).2 hy)))
  simp [rv, this]

/-- The filtered insertions agree (`insR_filter` at the release-queue ready times). -/
theorem rq_obs {aag : PASA L} {l : L} {s t : State Z} (x : ObjRef) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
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

theorem StatesEquivFor.relEnq {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}
    (h : StatesEquivFor P Q R S s t) (q1 q2 : List ObjRef) (b b' : Bool)
    (hq : q1.filter (fun y => decide (P y)) = q2.filter (fun y => decide (P y))) :
    StatesEquivFor P Q R S { s with releaseQueue := q1, reprogramTimer := b } { t with releaseQueue := q2, reprogramTimer := b' } where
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
  releaseQueue := hq

/-- **`tcbReleaseEnqueue_rr`**: inserting the same thread into the release queue respects `ReadsEquiv`/`AffectsEquiv`. -/
theorem tcbReleaseEnqueue_rr (aag : PASA L) (l : L) (x : ObjRef) :
    ReadsRespects aag l (fun s : State Z => RelSorted s ∧ SchedRead aag l s) (tcbReleaseEnqueue x) := by
  intro s t hI hA hs ht p hp q hq
  obtain ⟨hd1, b, hp2⟩ := tcbReleaseEnqueue_run x s p.1 p.2 hp
  obtain ⟨hd2, b', hq2⟩ := tcbReleaseEnqueue_run x t q.1 q.2 hq
  have hs' : (s.releaseQueue.map (rv s)).Pairwise (· ≤ ·) ∧ SchedRead aag l s :=
    ⟨relSorted_rv hs.1 fun y hy => hd1 y (List.mem_cons_of_mem _ hy), hs.2⟩
  have ht' := relSorted_rv ht.1 fun y hy => hd2 y (List.mem_cons_of_mem _ hy)
  have hR : ∀ P : ObjRef → Prop, (∀ y, P y → aag.canRead y) →
      (insR (· ≤ ·) (rv s x) x (zsOf (rv s) s.releaseQueue)).filter (fun y => decide (P y)) =
        (insR (· ≤ ·) (rv t x) x (zsOf (rv t) t.releaseQueue)).filter (fun y => decide (P y)) := fun P hP =>
    rq_obs x hI hA hs' ht' (fun y hy => Or.inl (hP y hy))
      (by rw [filter_sub hP s.releaseQueue, filter_sub hP t.releaseQueue]
          exact congrArg (fun l => l.filter (fun y => decide (P y))) hI.releaseQueue)
  refine ⟨Subsingleton.elim _ _, ?_, ?_⟩
  · rw [hp2, hq2]
    exact { hI with
      states := fun d hd => StatesEquivFor.relEnq (hI.states d hd) _ _ b b'
        (hR (fun y => aag.objAbs y = d) (fun y e => by
          show SubjectReads aag.policy aag.subject (aag.objAbs y)
          rw [e]; exact hd))
      releaseQueue := hR (fun y => aag.canRead y) (fun _ h => h) }
  · rw [hp2, hq2]
    intro hc
    exact StatesEquivFor.relEnq (hA hc) _ _ b b'
      (rq_obs x hI hA hs' ht' (P := fun y => SubjectReads aag.policy l (aag.objAbs y)) (fun y hy => Or.inr ⟨hc, hy⟩)
        (hA hc).releaseQueue)

end Run

end

end Fl4ProofsA64.P4
