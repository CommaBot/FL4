/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **the endpoint queues stay priority sorted across a blocking send**, and the
facts the record glue takes when a queue grows.

* `pairwise_specInsA` / **`prioSorted_specInsA`**: ordered insertion (`tcb_append`, P3/NtfnBlockA's `specIns`) into a
  sorted queue of TCBs gives a sorted queue.
* **`IpcSortedA.of_reorder`**: a queue reorder (remove, then ordered insert at the new priority) keeps `IpcSortedA`.
* **`prioSorted_of_specA`**: the FL4 queue of a related endpoint whose spec queue is sorted is `PrioSorted` over memory
  (`send_ipc_blockA`'s `hsort`).
* `QBlkA`: what the IPC glue needs for `ipcSorted`, `activeReplyScs` and `DeadExtA.replyTcb`, with `IpcSortedA σ'`
  given directly (`QSendA` asks for sublist queues, so it does not cover a queue that grows).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SortA
import Fl4ProofsA64.P3.NtfnBlockA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4SpecA64

noncomputable section

theorem mem_specInsA {qs : List ObjRef} {g : ObjRef → Priority} {v : Priority} {t y : ObjRef} :
    y ∈ specIns qs g v t ↔ y = t ∨ y ∈ qs := by
  unfold specIns
  conv_rhs => rw [← List.takeWhile_append_dropWhile
    (p := fun y => @decide (g y ≥ v) (Classical.propDecidable _)) (l := qs)]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Ordered insertion keeps a list sorted by descending `g` sorted. -/
theorem pairwise_specInsA {g : ObjRef → Priority} {v : Priority} {t : ObjRef} (hv : (g t).toNat = v.toNat) :
    ∀ {qs : List ObjRef}, qs.Pairwise (fun a b => (g b).toNat ≤ (g a).toNat) →
      (specIns qs g v t).Pairwise (fun a b => (g b).toNat ≤ (g a).toNat)
  | [], _ => by simp [specIns]
  | a :: qs, h => by
    obtain ⟨ha, hq⟩ := List.pairwise_cons.1 h
    by_cases c : g a ≥ v
    · have e : specIns (a :: qs) g v t = a :: specIns qs g v t := by
        unfold specIns
        rw [List.takeWhile_cons_of_pos (by simpa using c), List.dropWhile_cons_of_pos (by simpa using c)]
        rfl
      rw [e]
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, pairwise_specInsA hv hq⟩
      rcases mem_specInsA.1 hy with rfl | hy
      · rw [hv]; exact BitVec.le_def.1 c
      · exact ha y hy
    · have e : specIns (a :: qs) g v t = t :: a :: qs := by
        unfold specIns
        rw [List.takeWhile_cons_of_neg (by simpa using c), List.dropWhile_cons_of_neg (by simpa using c)]
        rfl
      rw [e]
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      have hav : (g a).toNat < v.toNat := by
        have : ¬ v.toNat ≤ (g a).toNat := fun h => c (BitVec.le_def.2 h)
        omega
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := ha y hy
        omega

/-- A queue of TCBs is `PrioSortedA` iff sorted by `prioOf`. -/
theorem prioSortedA_iff {σ : State Unit} {q : List ObjRef} (h : ∀ a ∈ q, ∃ x, σ.kheap a = some (.tcb x)) :
    PrioSortedA σ q ↔ q.Pairwise (fun a b => (prioOf σ b).toNat ≤ (prioOf σ a).toNat) := by
  have e : ∀ a x, σ.kheap a = some (.tcb x) → prioOf σ a = x.tcbPriority := fun a x hx => by simp [prioOf, hx]
  unfold PrioSortedA
  constructor
  · intro hs
    refine hs.imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨x, hx⟩ := h a ha
    obtain ⟨y, hy⟩ := h b hb
    rw [e a x hx, e b y hy]
    exact hab x y hx hy
  · intro hs
    refine hs.imp fun {a b} hab x y hx hy => ?_
    rw [e a x hx, e b y hy] at hab
    exact hab

/-- **Ordered insertion keeps an endpoint queue priority sorted** (module docstring): in any state `σ'` keeping every
TCB's priority. -/
theorem prioSorted_specInsA {σ σ' : State Unit} {q : List ObjRef} {t : ObjRef} {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) (hq : ∀ a ∈ q, ∃ x, σ.kheap a = some (.tcb x)) (hs : PrioSortedA σ q)
    (hp : ∀ a x, σ.kheap a = some (.tcb x) → ∃ y, σ'.kheap a = some (.tcb y) ∧ y.tcbPriority = x.tcbPriority) :
    PrioSortedA σ' (specIns q (prioOf σ) xt.tcbPriority t) := by
  have hm : ∀ a ∈ specIns q (prioOf σ) xt.tcbPriority t, ∃ x, σ.kheap a = some (.tcb x) := fun a ha => by
    rcases mem_specInsA.1 ha with rfl | ha
    · exact ⟨xt, hkt⟩
    · exact hq a ha
  have hv : (prioOf σ t).toNat = xt.tcbPriority.toNat := by simp [prioOf, hkt]
  have h := pairwise_specInsA hv ((prioSortedA_iff hq).1 hs)
  have same : ∀ a x, σ.kheap a = some (.tcb x) → prioOf σ' a = prioOf σ a := fun a x hx => by
    obtain ⟨y, hy, e⟩ := hp a x hx
    simp [prioOf, hx, hy, e]
  refine (prioSortedA_iff fun a ha => ?_).2 (h.imp_of_mem fun {a b} ha hb hab => ?_)
  · obtain ⟨x, hx⟩ := hm a ha
    obtain ⟨y, hy, -⟩ := hp a x hx
    exact ⟨y, hy⟩
  · obtain ⟨x, hx⟩ := hm a ha
    obtain ⟨y, hy⟩ := hm b hb
    rw [same a x hx, same b y hy]
    exact hab

/-- **An ordered insert keeps `IpcSortedA`**, for endpoint queues and notification wait queues: a step keeping every
TCB's priority, whose queues are each a sublist of the old one or the old one (of TCBs) with `t` inserted by priority
(`tcb_append`: blocking send, blocking Recv, Wait). -/
theorem IpcSortedA.of_ins {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ) {t : ObjRef} {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt))
    (hp : ∀ a x, σ.kheap a = some (.tcb x) → ∃ y, σ'.kheap a = some (.tcb y) ∧ y.tcbPriority = x.tcbPriority)
    (hb : ∀ a y, σ'.kheap a = some (.tcb y) → ∃ x, σ.kheap a = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority)
    (he : ∀ p ∈ E, ∀ x', σ'.kheap p = some (.endpoint x') → ∃ x, σ.kheap p = some (.endpoint x) ∧
      (x'.epQueue.Sublist x.epQueue ∨ (x'.epQueue = specIns x.epQueue (prioOf σ) xt.tcbPriority t ∧
        ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y))))
    (hn : ∀ p ∈ N, ∀ x', σ'.kheap p = some (.notification x') → ∃ x, σ.kheap p = some (.notification x) ∧
      (x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue ∨
        (x'.ntfnObj.ntfnQueue = specIns x.ntfnObj.ntfnQueue (prioOf σ) xt.tcbPriority t ∧
          ∀ a ∈ x.ntfnObj.ntfnQueue, ∃ y, σ.kheap a = some (.tcb y)))) :
    IpcSortedA E N σ' := by
  have mono : ∀ q : List ObjRef, PrioSortedA σ q → PrioSortedA σ' q := fun q hs =>
    hs.imp fun {a b} hab ya yb ha hb' => by
      obtain ⟨xa, hxa, ea⟩ := hb a ya ha
      obtain ⟨xb, hxb, eb⟩ := hb b yb hb'
      rw [ea, eb]
      exact hab xa xb hxa hxb
  have key : ∀ q q' : List ObjRef, PrioSortedA σ q →
      (q'.Sublist q ∨ (q' = specIns q (prioOf σ) xt.tcbPriority t ∧ ∀ a ∈ q, ∃ y, σ.kheap a = some (.tcb y))) →
      PrioSortedA σ' q' := fun q q' hs c => by
    rcases c with c | ⟨rfl, hq⟩
    · exact mono _ (List.Pairwise.sublist c hs)
    · exact prioSorted_specInsA hkt hq hs hp
  refine ⟨fun p hE x' hx' => ?_, fun p hN x' hx' => ?_⟩
  · obtain ⟨x, hx, c⟩ := he p hE x' hx'
    exact key _ _ (h.1 p hE x hx) c
  · obtain ⟨x, hx, c⟩ := hn p hN x' hx'
    exact key _ _ (h.2 p hN x hx) c

/-- **A reorder keeps `IpcSortedA`** (`set_priority` of a blocked thread: `reorder_ep` / `reorder_ntfn`, a remove and
an insert at the new priority): a step keeping every other TCB's priority, whose queues either shrink to sublists
without `t`, or are the old queue (of TCBs) with `t` removed and inserted again at its new priority. -/
theorem IpcSortedA.of_reorder {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ) {t : ObjRef} {yt : Tcb}
    (hkt : σ'.kheap t = some (.tcb yt))
    (hp : ∀ a x, a ≠ t → σ.kheap a = some (.tcb x) → ∃ y, σ'.kheap a = some (.tcb y) ∧ y.tcbPriority = x.tcbPriority)
    (hb : ∀ a y, a ≠ t → σ'.kheap a = some (.tcb y) → ∃ x, σ.kheap a = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority)
    (he : ∀ p ∈ E, ∀ x', σ'.kheap p = some (.endpoint x') → ∃ x, σ.kheap p = some (.endpoint x) ∧
      ((x'.epQueue.Sublist x.epQueue ∧ t ∉ x'.epQueue) ∨
        (x'.epQueue = specIns (removeAll t x.epQueue) (prioOf σ') yt.tcbPriority t ∧
          ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y))))
    (hn : ∀ p ∈ N, ∀ x', σ'.kheap p = some (.notification x') → ∃ x, σ.kheap p = some (.notification x) ∧
      ((x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue ∧ t ∉ x'.ntfnObj.ntfnQueue) ∨
        (x'.ntfnObj.ntfnQueue = specIns (removeAll t x.ntfnObj.ntfnQueue) (prioOf σ') yt.tcbPriority t ∧
          ∀ a ∈ x.ntfnObj.ntfnQueue, ∃ y, σ.kheap a = some (.tcb y)))) :
    IpcSortedA E N σ' := by
  have mono : ∀ q q' : List ObjRef, PrioSortedA σ q → q'.Sublist q → t ∉ q' → PrioSortedA σ' q' :=
    fun q q' hs c nt => (List.Pairwise.sublist c hs).imp_of_mem fun {a b} ha hb' hab ya yb ea eb => by
      obtain ⟨xa, hxa, ka⟩ := hb a ya (fun e => nt (e ▸ ha)) ea
      obtain ⟨xb, hxb, kb⟩ := hb b yb (fun e => nt (e ▸ hb')) eb
      rw [ka, kb]
      exact hab xa xb hxa hxb
  have key : ∀ q q' : List ObjRef, PrioSortedA σ q →
      ((q'.Sublist q ∧ t ∉ q') ∨ (q' = specIns (removeAll t q) (prioOf σ') yt.tcbPriority t ∧
        ∀ a ∈ q, ∃ y, σ.kheap a = some (.tcb y))) → PrioSortedA σ' q' := fun q q' hs c => by
    rcases c with ⟨c, nt⟩ | ⟨rfl, hq⟩
    · exact mono q q' hs c nt
    · have nt : t ∉ removeAll t q := fun m => by
        have := (List.mem_filter.1 m).2
        simp at this
      have base := mono q _ hs List.filter_sublist nt
      refine prioSorted_specInsA hkt (fun a ha => ?_) base (fun a x hx => ⟨x, hx, rfl⟩)
      obtain ⟨x, hx⟩ := hq a (List.mem_filter.1 ha).1
      obtain ⟨y, hy, -⟩ := hp a x (fun e => nt (e ▸ ha)) hx
      exact ⟨y, hy⟩
  refine ⟨fun p hE x' hx' => ?_, fun p hN x' hx' => ?_⟩
  · obtain ⟨x, hx, c⟩ := he p hE x' hx'
    exact key _ _ (h.1 p hE x hx) c
  · obtain ⟨x, hx, c⟩ := hn p hN x' hx'
    exact key _ _ (h.2 p hN x hx) c

/-- **What the IPC glue needs of a step** for `ipcSorted`, `activeReplyScs` and `DeadExtA.replyTcb`, the queue
invariant given at the new state. -/
structure QBlkA (E N : Set ObjRef) (σ σ' : State Unit) : Prop where
  sorted : IpcSortedA E N σ'
  act : ActRepA σ → ActRepA σ'
  rt : ∀ p y, σ'.kheap p = some (.reply y) → ∃ x, σ.kheap p = some (.reply x) ∧ (x.replyTcb = none → y.replyTcb = none)
  dom : DomKeepA σ σ'

theorem QSendA.toBlk {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ) (Q : QSendA σ σ') :
    QBlkA E N σ σ' :=
  ⟨h.of_qs Q, Q.act, Q.rt, Q.dom⟩

/-- **`QBlkA` without `rt`** (Lift 2c): the step may link a reply object that no thread was blocked on (a `Recv`
pushing the caller onto the receiver's unlinked reply); the glue then takes the dead replies' `replyTcb` as a separate
hypothesis (`hrt`). -/
structure QBlkRA (E N : Set ObjRef) (σ σ' : State Unit) : Prop where
  sorted : IpcSortedA E N σ'
  act : ActRepA σ → ActRepA σ'
  dom : DomKeepA σ σ'

theorem QBlkA.toR {E N : Set ObjRef} {σ σ' : State Unit} (Q : QBlkA E N σ σ') : QBlkRA E N σ σ' :=
  ⟨Q.sorted, Q.act, Q.dom⟩

section
variable {T : Set U64}

/-- **The FL4 queue of a related endpoint with a sorted spec queue is sorted over memory** (`send_ipc_blockA`'s
`hsort`). -/
theorem prioSorted_of_specA {E R : Set U64} {Bf : Set (U64 × Word)} {m : U64 → U64} {σ : State Unit} (hT : TcbPlaced T)
    (hR : EpStateRel T E R Bf m σ) {e : U64} {x : Endpoint} (hx : EpObjRel m T e x) (hs : PrioSortedA σ x.epQueue) :
    ∀ xs, QueueRel m T .Ep (qOf m e) xs → P1.PrioSorted (fun y => m (prioA y)) xs := by
  intro xs hq
  obtain ⟨ys, h1, h2, -⟩ := hx.queue
  have e1 : xs = ys := hq.unique hT h1
  subst e1
  rw [h2] at hs
  unfold PrioSortedA at hs
  rw [List.pairwise_map] at hs
  refine hs.imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨xa, hka, ra⟩ := hR.tcb a (hq.mem a ha)
  obtain ⟨xb, hkb, rb⟩ := hR.tcb b (hq.mem b hb)
  have h := hab xa xb hka hkb
  rw [← ra.prio, ← rb.prio] at h
  exact h

end

end

end Fl4ProofsA64.P3
