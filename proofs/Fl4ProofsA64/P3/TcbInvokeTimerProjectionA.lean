/-
P3 (AArch64): project timer-tree keys and Store words into the existing
FL4 timer queue. This module contains no concrete timer execution.
-/
import Fl4ProofsA64.P3.TcbInvokeTimerA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

private theorem ne_iff_of_eq_iff {α β : Sort _} {a b : α} {x y : β}
    (h : a = b ↔ x = y) : a ≠ b ↔ x ≠ y := not_congr h

private theorem timerKeyBne {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (y t : α) :
    (f y != f t) = (y != t) := by
  apply Bool.eq_iff_iff.2
  simp only [bne_iff_ne]
  exact ne_iff_of_eq_iff ⟨fun e => hinj e, congrArg f⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private def timerEntryA (s : S) (t : U64) : ObjRef × Fl4TcbTimer :=
  (specPtr t, ⟨(L.mem s (tdA t)).bv, (L.mem s (tbA t)).bv⟩)

private theorem timerEntry_eqA (s : S) (t : U64) :
    timerEntryA (st := st) s t =
      (specPtr t, ⟨(L.mem s (tdA t)).bv, (L.mem s (tbA t)).bv⟩) := rfl

/-- The in-order projection of the existing concrete tree. -/
@[irreducible] def tcbTimerQueueOfA (st : machine.Store S) [L : LawfulStore st] (s : S) (W : TRB.RBT) :
    List (ObjRef × Fl4TcbTimer) := W.keys.map (timerEntryA (st := st) s)

private theorem tcbTimerQueueOf_eqA (s : S) (W : TRB.RBT) :
    tcbTimerQueueOfA st s W = W.keys.map (timerEntryA (st := st) s) := by
  unfold tcbTimerQueueOfA
  rfl

attribute [local irreducible] timerEntryA tdA tbA

set_option trace.profiler true in
private theorem timerQueue_filterA (s : S) (t : U64) (xs : List U64) :
    (xs.map (timerEntryA (st := st) s)).filter (fun e => e.1 != specPtr t) =
      (xs.filter (· != t)).map (timerEntryA (st := st) s) := by
  rw [List.filter_map]
  have he : ((fun e => e.1 != specPtr t) ∘ timerEntryA (st := st) s) = (fun y => y != t) := by
    funext y
    rw [Function.comp_apply, timerEntry_eqA]
    exact timerKeyBne specPtr (fun {_ _} e => specPtr_inj e) y t
  rw [he]

set_option trace.profiler true in
/-- Removing a key projects to the FL4 filter. Retained timer words
come from the named Store state after removal. -/
theorem tcbTimerQueue_removeA {s sRemoved : S} {t : U64} {W WRemoved : TRB.RBT}
    (hkeys : WRemoved.keys = W.keys.filter (· != t))
    (hkeep : ∀ y ∈ WRemoved.keys,
      L.mem sRemoved (tdA y) = L.mem s (tdA y) ∧ L.mem sRemoved (tbA y) = L.mem s (tbA y)) :
    tcbTimerQueueOfA st sRemoved WRemoved =
      (tcbTimerQueueOfA st s W).filter (fun e => e.1 != specPtr t) := by
  rw [tcbTimerQueueOf_eqA, tcbTimerQueueOf_eqA, timerQueue_filterA, ← hkeys]
  clear hkeys
  apply List.map_congr_left
  intro y hy
  obtain ⟨hd, hb⟩ := hkeep y hy
  rw [timerEntry_eqA, timerEntry_eqA, hd, hb]

set_option trace.profiler true in
private theorem timerEntry_afterInsertA {sRemoved sFinal : S} {t d bd y : U64}
    (hd : L.mem sFinal (tdA y) = if y = t then d else L.mem sRemoved (tdA y))
    (hb : L.mem sFinal (tbA y) = if y = t then bd else L.mem sRemoved (tbA y))
    (hne : y ≠ t) :
    timerEntryA (st := st) sFinal y = timerEntryA (st := st) sRemoved y := by
  rw [if_neg hne] at hd hb
  rw [timerEntry_eqA, timerEntry_eqA, hd, hb]

set_option trace.profiler true in
/-- The insertion frame keeps both words of every retained entry and
projects the inserted entry from the final Store words. -/
theorem tcbTimerQueue_insertA {sRemoved sFinal : S} {t d bd : U64} {WFinal : TRB.RBT}
    {pre post : List U64}
    (hkeys : WFinal.keys = pre ++ t :: post) (hnew : t ∉ pre ++ post)
    (hdeadline : ∀ y ∈ WFinal.keys, L.mem sFinal (tdA y) = if y = t then d else L.mem sRemoved (tdA y))
    (hbadge : ∀ y ∈ WFinal.keys, L.mem sFinal (tbA y) = if y = t then bd else L.mem sRemoved (tbA y)) :
    tcbTimerQueueOfA st sFinal WFinal =
      pre.map (timerEntryA (st := st) sRemoved) ++ (specPtr t, ⟨d.bv, bd.bv⟩) ::
        post.map (timerEntryA (st := st) sRemoved) := by
  have hold (y : U64) (hy : y ∈ pre ++ post) :
      timerEntryA (st := st) sFinal y = timerEntryA (st := st) sRemoved y := by
    have hy' : y ∈ WFinal.keys := by
      rw [hkeys, List.mem_append, List.mem_cons]
      exact (List.mem_append.1 hy).imp_right Or.inr
    exact timerEntry_afterInsertA (hdeadline y hy') (hbadge y hy') (fun e => hnew (e ▸ hy))
  have hpre : pre.map (timerEntryA (st := st) sFinal) = pre.map (timerEntryA (st := st) sRemoved) :=
    List.map_congr_left (fun y hy => hold y (List.mem_append_left _ hy))
  have hpost : post.map (timerEntryA (st := st) sFinal) = post.map (timerEntryA (st := st) sRemoved) :=
    List.map_congr_left (fun y hy => hold y (List.mem_append_right _ hy))
  have ht : t ∈ WFinal.keys := by
    rw [hkeys]
    exact List.mem_append_right _ List.mem_cons_self
  have hd := (hdeadline t ht).trans (if_pos rfl)
  have hb := (hbadge t ht).trans (if_pos rfl)
  clear hold hnew hdeadline hbadge ht
  rw [tcbTimerQueueOf_eqA, hkeys, List.map_append, List.map_cons, hpre, hpost, timerEntry_eqA, hd, hb]

private theorem fl4SetTcbTimer_filter_eqA {queue queue' : List (ObjRef × Fl4TcbTimer)}
    {target : ObjRef} {d : Time} {bd : Data}
    (he : queue.filter (fun e => e.1 != target) = queue'.filter (fun e => e.1 != target)) :
    fl4SetTcbTimer queue target d bd = fl4SetTcbTimer queue' target d bd := by
  unfold fl4SetTcbTimer
  rw [he]

/-- Cancellation at zero ticks removes the target and leaves REPROGRAM unchanged. -/
theorem fl4SetTcbTimer_zeroA (queue : List (ObjRef × Fl4TcbTimer)) (target : ObjRef) (bd : Data) :
    fl4SetTcbTimer queue target 0 bd = (queue.filter (fun e => e.1 != target), false) := by
  unfold fl4SetTcbTimer
  rw [if_pos rfl]

attribute [local irreducible] fl4SetTcbTimer

set_option trace.profiler true in
/-- The concrete descent's ordered split determines the FL4 queue and its
earliest-deadline flag after removal. -/
theorem tcbTimerPlacement_queueA {sRemoved : S} {t d bd : U64} {WRemoved : TRB.RBT}
    {ctx : TRB.Ctx} {queue : List (ObjRef × Fl4TcbTimer)}
    (hqueue : tcbTimerQueueOfA st sRemoved WRemoved = queue.filter (fun e => e.1 != specPtr t))
    (hkeys : WRemoved.keys = ctx.pre ++ ctx.post) (hd : d ≠ 0#u64)
    (hpre : ∀ y ∈ ctx.pre, (L.mem sRemoved (tdA y)).val ≤ d.val)
    (hpost : ∀ y ∈ ctx.post, d.val < (L.mem sRemoved (tdA y)).val) :
    fl4SetTcbTimer queue (specPtr t) d.bv bd.bv =
      (ctx.pre.map (timerEntryA (st := st) sRemoved) ++ (specPtr t, ⟨d.bv, bd.bv⟩) ::
         ctx.post.map (timerEntryA (st := st) sRemoved), ctx.pre.isEmpty) := by
  let left := ctx.pre.map (timerEntryA (st := st) sRemoved)
  let right := ctx.post.map (timerEntryA (st := st) sRemoved)
  have hf : queue.filter (fun e => e.1 != specPtr t) = left ++ right := by
    rw [← hqueue, tcbTimerQueueOf_eqA, hkeys, List.map_append]
  have hn (e : ObjRef × Fl4TcbTimer) (he : e ∈ left ++ right) : e.1 ≠ specPtr t := by
    rw [← hf, List.mem_filter] at he
    exact bne_iff_ne.1 he.2
  have hl (e : ObjRef × Fl4TcbTimer) (he : e ∈ left) : e.2.deadline ≤ d.bv := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    rw [timerEntry_eqA]
    exact hpre y hy
  have hr (e : ObjRef × Fl4TcbTimer) (he : e ∈ right) : d.bv < e.2.deadline := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    rw [timerEntry_eqA]
    exact hpost y hy
  have hd' : d.bv ≠ 0 := fun e => hd (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))
  have hkeep : (left ++ right).filter (fun e => e.1 != specPtr t) = left ++ right :=
    List.filter_eq_self.mpr (fun e he => bne_iff_ne.mpr (hn e he))
  rw [fl4SetTcbTimer_filter_eqA (hf.trans hkeep.symm)]
  clear hqueue hkeys hpre hpost hd hf hkeep
  exact (fl4SetTcbTimer_placementA (badge := bd.bv) left right hd' hn hl hr).trans
    (congrArg (fun b => (left ++ (specPtr t, ⟨d.bv, bd.bv⟩) :: right, b))
      (List.isEmpty_map (f := timerEntryA (st := st) sRemoved)))

end
end Fl4ProofsA64.P3
