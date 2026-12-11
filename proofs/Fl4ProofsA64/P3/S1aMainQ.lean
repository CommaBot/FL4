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
