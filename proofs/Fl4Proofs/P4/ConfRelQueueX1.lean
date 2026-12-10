/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: insertion into the release queue, the list core** (A64 `ConfRelQueue`, first half).
`insR` is the pure result of `orderedInsert`; `insR_filter`: two queues sorted by ready time and equal on the kept threads stay equal on them
after inserting the same thread. Pure list facts: no premises.
-/
import Fl4Proofs.P4.ConfSchedRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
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

end

end Fl4Proofs.P4
