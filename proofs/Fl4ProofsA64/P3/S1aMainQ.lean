import Fl4ProofsA64.P3.S1aMainPin

/-!
P3 (aarch64, W36 slot 4): **an empty ready queue from its head word** (`QueueRel.nil_of_head`, `ReadyQueues.nil_of_head`) and **`RunCtx.grow`** (`RunCtx` over a larger TCB set `T ⊆ T'`, for the Retype of the new TCB).

`MainInv` carries no queue invariant: each step's exit has the chain's `SchedQueuesInv … Q R` (`BlkOK`'s `∃ Q R`). What a step that needs `Q cpu 255 = []` (the root `Yield`, `WriteRegisters(resume)`) needs of memory is one pinned word, the head of the priority-255 ready queue (`Pin`); `ReadyQueues.nil_of_head` turns it into `Q 255 = []`
(a `QueueRel` list has its first element at the head word and no element is `0`).
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A `QueueRel` list is empty when its head word is `0`.** -/
theorem QueueRel.nil_of_head {m : U64 → U64} {T : Set U64} {l : tcbqueue.Link} {q : tcbqueue.Queue} {xs : List U64}
    (hT : TcbPlaced T) (h : QueueRel m T l q xs) (h0 : q.head = 0#u64) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons t ts =>
    exfalso
    have e := h.head
    simp only [List.headD_cons] at e
    exact h.ne0 hT t List.mem_cons_self (e.symm.trans h0)

/-- **The ready queue of priority `p` is empty when its head word is `0`.** -/
theorem ReadyQueues.nil_of_head {T : Set U64} {s : S} {cpu : U64} {Q : U64 → List U64} (hT : TcbPlaced T)
    (R : ReadyQueues st T s cpu Q) {p : U64} (hp : p.val < 256) (h0 : (L.rqQ s cpu p).head = 0#u64) : Q p = [] :=
  QueueRel.nil_of_head hT (R.1.rel p hp) h0

/-- **The `(cpu, 255)` ready queue is `[t]`, as words** (no `Q`): the head and end words are `t`, `t`'s `prev`/`next` words
are `0`, and the bitmap bit of priority 255 is set (L2 group 3 bit 63, L1 bit 3). -/
structure Q255Words (s : S) (cpu t : U64) : Prop where
  head : (L.rqQ s cpu 255#u64).head = t
  tail : (L.rqQ s cpu 255#u64).end = t
  prev : L.mem s (prevA .Sched t) = 0#u64
  next : L.mem s (nextA .Sched t) = 0#u64
  l2 : (L.l2W s cpu 3).bv.getLsbD 63 = true
  l1 : (L.l1W s cpu).bv.getLsbD 3 = true

/-- Words ⇒ list: the queue of priority 255 is `[t]` (head word `t`, `t`'s links empty). -/
theorem ReadyQueues.eq_single_of_words {T : Set U64} {s : S} {cpu : U64} {Q : U64 → List U64} (hT : TcbPlaced T)
    (R : ReadyQueues st T s cpu Q) {t : U64} (ht : t ∈ T) (W : Q255Words (st := st) s cpu t) : Q 255#u64 = [t] := by
  have h := R.1.rel 255#u64 (by simp)
  have t0 : t ≠ 0#u64 := fun h0 => (hT t ht).ne0 (by simp [h0])
  refine Seg.unique h.seg (ys := [t]) (p' := 0#u64) ?_ (h.ne0 hT) (fun y hy => by rw [List.mem_singleton.mp hy]; exact t0) ?_
  · simp [W.prev, W.next]
  · simpa using h.head.symm.trans W.head

/-- List ⇒ words: if the queue of priority 255 is `[t]`, the words say so. -/
theorem ReadyQueues.q255_words {T : Set U64} {s : S} {cpu : U64} {Q : U64 → List U64}
    (R : ReadyQueues st T s cpu Q) {t : U64} (hQ : Q 255#u64 = [t]) : Q255Words (st := st) s cpu t := by
  have h := R.1.rel 255#u64 (by simp)
  rw [hQ] at h
  have sg := h.seg
  simp at sg
  have b2 : (L.l2W s cpu 3).bv.getLsbD 63 = true := by
    have := (R.2.l2 255#u64 (by simp)).2 (by simp [hQ])
    simpa using this
  exact
    { head := by simpa using h.head
      tail := by simpa using h.last
      prev := sg.1
      next := sg.2
      l2 := b2
      l1 := by
        refine ((R.2.l1 3 (by omega)).2 ⟨by omega, fun h0 => ?_⟩)
        rw [h0] at b2; simp at b2 }

/-- **`RunCtx0` over a larger TCB set** (a Retype of a TCB grows `H.tcbs`): only `inT` and the node's placement mention `T`. -/
theorem RunCtx0.grow {T T' : Set U64} {c sc cn : U64} {s : S} (R : RunCtx0 st T c sc cn s) (hsub : T ⊆ T')
    (hn : NodePlaced st T' s (L.cpu s)) : RunCtx0 st T' c sc cn s :=
  { R with inT := hsub R.inT, placed := hn }

/-- **`RunCtx` over a larger TCB set.** -/
theorem RunCtx.grow {T T' : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) (hsub : T ⊆ T')
    (hn : NodePlaced st T' s (L.cpu s)) : RunCtx st T' c sc cn ib s :=
  { R with inT := hsub R.inT, placed := hn }

end

end Fl4ProofsA64.P3
