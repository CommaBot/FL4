/-
P3 (AArch64): independent Store frame lemmas for local SetTimer.
[S] An armed timer being removed belongs to the selected CPU.
-/
import Fl4ProofsA64.P3.TcbInvokeTimerProjectionA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64}

attribute [local irreducible] tdA tbA thA fl4SetTcbTimer

/-- The state between removal and insertion. The old timer is disarmed,
and the retained tree keeps both payload words and the REPROGRAM word. -/
structure TcbTimerRemovedA (st : machine.Store S) [L : LawfulStore st] (T : Set U64)
    (s sRemoved : S) (t : U64) (W : TRB.RBT) : Prop where
  cpu : L.cpu sRemoved = L.cpu s
  disarmed : L.mem sRemoved (tdA t) = 0#u64
  node : NodePlaced st T sRemoved (L.cpu s)
  tree : ∃ WRemoved, CoreTree st T sRemoved (L.cpu s) WRemoved ∧
    WRemoved.keys = W.keys.filter (· != t) ∧
    ∀ y ∈ WRemoved.keys, L.mem sRemoved (tdA y) = L.mem s (tdA y) ∧ L.mem sRemoved (tbA y) = L.mem s (tbA y)
  reprogram : L.mem sRemoved (L.nodeAt sRemoved (L.cpu s) layout.node.REPROGRAM) =
    L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM)

/-- The selected core has the final tree and cached minimum, the Ext
queue, and the exact Store flag governing the next timer programming. -/
structure TcbTimerStorePostA (st : machine.Store S) [L : LawfulStore st] (T : Set U64)
    (s sFinal : S) (queuePost : List (ObjRef × Fl4TcbTimer) × Bool) : Prop where
  tree : ∃ WFinal, CoreTree st T sFinal (L.cpu s) WFinal ∧
    tcbTimerQueueOfA st sFinal WFinal = queuePost.1
  reprogram : L.mem sFinal (L.nodeAt sFinal (L.cpu s) layout.node.REPROGRAM) =
    if queuePost.2 then 1#u64 else L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM)

set_option trace.profiler true in
theorem tcbTimerRemove_postA (s : S) (t : U64) {W : TRB.RBT}
    (hT : TcbPlaced T) (ht : t ∈ T) (hR : TimerRB st T Cs s)
    (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hcpu : L.cpu s ∈ Cs)
    (hW : CoreTree st T s (L.cpu s) W)
    (hlocal : L.mem s (tdA t) ≠ 0#u64 → (L.mem s (thA t)).val >>> 8 = (L.cpu s).val) :
    timer.remove st s t ⦃ sRemoved => TcbTimerRemovedA st T s sRemoved t W ⦄ := by
  refine WP.spec_mono (tcbTimerRemove_orderA s t hT ht hR hN hcpu hW hlocal) ?_
  rintro sRemoved ⟨hc, hd, hn, WRemoved, htree, hkeys, hkeep, hprog⟩
  exact ⟨hc, hd, hn, ⟨WRemoved, htree, hkeys, hkeep⟩, hprog⟩

set_option trace.profiler true in
theorem TcbTimerRemovedA.localTree {s sRemoved : S} {t : U64} {W : TRB.RBT}
    (h : TcbTimerRemovedA st T s sRemoved t W) :
    NodePlaced st T sRemoved (L.cpu sRemoved) ∧
      ∃ WRemoved, CoreTree st T sRemoved (L.cpu sRemoved) WRemoved ∧ t ∉ WRemoved.keys := by
  obtain ⟨WRemoved, ht, _, _⟩ := h.tree
  rw [h.cpu]
  exact ⟨h.node, WRemoved, ht, fun hk => ht.armed t hk h.disarmed⟩

set_option trace.profiler true in
theorem tcbTimerCancel_postA {s sRemoved : S} {t bd : U64} {W : TRB.RBT}
    (h : TcbTimerRemovedA st T s sRemoved t W) :
    TcbTimerStorePostA st T s sRemoved (fl4SetTcbTimer (tcbTimerQueueOfA st s W) (specPtr t) 0 bd.bv) := by
  obtain ⟨WRemoved, ht, hkeys, hkeep⟩ := h.tree
  rw [fl4SetTcbTimer_zeroA]
  exact ⟨⟨WRemoved, ht, tcbTimerQueue_removeA hkeys hkeep⟩, h.reprogram⟩

set_option trace.profiler true in
private theorem tcbTimerInsert_reprogramA {s sRemoved sFinal : S} {c : U64}
    {pre : List U64} {queuePost : List (ObjRef × Fl4TcbTimer) × Bool}
    (hbefore : L.mem sRemoved (L.nodeAt sRemoved c layout.node.REPROGRAM) =
      L.mem s (L.nodeAt s c layout.node.REPROGRAM))
    (hafter : L.mem sFinal (L.nodeAt sFinal c layout.node.REPROGRAM) =
      if pre = [] then 1#u64 else L.mem sRemoved (L.nodeAt sRemoved c layout.node.REPROGRAM))
    (hflag : queuePost.2 = pre.isEmpty) :
    L.mem sFinal (L.nodeAt sFinal c layout.node.REPROGRAM) =
      if queuePost.2 then 1#u64 else L.mem s (L.nodeAt s c layout.node.REPROGRAM) := by
  rw [hafter, hbefore, hflag]
  cases pre with
  | nil => simp only [List.isEmpty_nil, ite_true]
  | cons _ _ => simp only [List.isEmpty_cons, List.cons_ne_nil, Bool.false_eq_true, ite_false]

set_option trace.profiler true in
/-- Compose both projection equalities at the exact Store after removal
and the resulting Store after insertion. -/
theorem tcbTimerInsert_postA {s sRemoved sFinal : S} {t d bd : U64} {W WFinal : TRB.RBT} {ctx : TRB.Ctx}
    (hRemoved : TcbTimerRemovedA st T s sRemoved t W)
    (hOld : CoreTree st T sRemoved (L.cpu sRemoved) (ctx.plug .leaf))
    (hFinal : CoreTree st T sFinal (L.cpu sRemoved) WFinal)
    (hd : d ≠ 0#u64) (hkeys : WFinal.keys = ctx.pre ++ t :: ctx.post)
    (hpre : ∀ y ∈ ctx.pre, (L.mem sRemoved (tdA y)).val ≤ d.val)
    (hpost : ∀ y ∈ ctx.post, d.val < (L.mem sRemoved (tdA y)).val)
    (hdeadline : ∀ y ∈ WFinal.keys, L.mem sFinal (tdA y) = if y = t then d else L.mem sRemoved (tdA y))
    (hbadge : ∀ y ∈ WFinal.keys, L.mem sFinal (tbA y) = if y = t then bd else L.mem sRemoved (tbA y))
    (hprog : L.mem sFinal (L.nodeAt sFinal (L.cpu sRemoved) layout.node.REPROGRAM) =
      if ctx.pre = [] then 1#u64 else L.mem sRemoved (L.nodeAt sRemoved (L.cpu sRemoved) layout.node.REPROGRAM)) :
    TcbTimerStorePostA st T s sFinal
      (fl4SetTcbTimer (tcbTimerQueueOfA st s W) (specPtr t) d.bv bd.bv) := by
  obtain ⟨WRemoved, hTree, hRemoveKeys, hKeep⟩ := hRemoved.tree
  have he : WRemoved = ctx.plug .leaf := hTree.uniq (hRemoved.cpu ▸ hOld)
  have hqueue := (congrArg (tcbTimerQueueOfA st sRemoved) he).symm.trans
    (tcbTimerQueue_removeA hRemoveKeys hKeep)
  have hsplit : (ctx.plug .leaf).keys = ctx.pre ++ ctx.post := by
    rw [TRB.Ctx.plug_keys, TRB.RBT.keys, List.append_nil]
  have hn : t ∉ ctx.pre ++ ctx.post := by
    rw [← hsplit]
    exact fun ht => hOld.armed t ht hRemoved.disarmed
  have hplacement := tcbTimerPlacement_queueA (bd := bd) hqueue hsplit hd hpre hpost
  have hresult := tcbTimerQueue_insertA hkeys hn hdeadline hbadge
  have hflag := congrArg Prod.snd hplacement
  have hreg := tcbTimerInsert_reprogramA hRemoved.reprogram (hRemoved.cpu ▸ hprog) hflag
  exact ⟨⟨WFinal, hRemoved.cpu ▸ hFinal, hresult.trans (congrArg Prod.fst hplacement).symm⟩, hreg⟩

end
end Fl4ProofsA64.P3
