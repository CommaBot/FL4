/-
P4 (DESIGN.md §9), confidentiality **C4 witness W1: a CNode `move` between two slots of the subject's CNode** (decode side `ConfDecodeCNode`, execution side
`ConfInvCNodeMove`).

The states are `jS (fMv o)`: the subject's thread `1` has the CNode `4` as CSpace root, the CNode `4` holds the endpoint cap `capU` in slot `[false]` and `nullCap` in `[true]`
(`csF`), the runs differ in the hidden notification `0`. The invocation is `moveCall capU (4,[false]) (4,[true])`:
* **decode**: `decodeCnodeInvocation_sim` applies to the pair (its premises hold: the invoked cap and the extra cap are the CNode root of the subject's thread,
  held in the thread's own slot): the decoder behaves identically in the two runs. The decoded *value* is not computed here (declared: it would need the concrete
  `resolveAddressBits` of the 64-bit cptr; `moveCall` is given as the invocation, as `performInvocation` receives it).
* **execute**: `capMove` has an outcome in both runs (`capMove_mem_of`: the two `setCap`s of E2's `capMove_decomp`, run forwards), both outcomes are `PasRefined`
  (`WitSt` of the post-state), `ReadsEquiv`, `AffectsEquiv` (`capMove_rr`) and different (the hidden notification still differs).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCNodeMove
import Fl4ProofsA64.P4.ConfDecodeCNode
import Fl4ProofsA64.P4.ConfWitUnwrap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- **`capMove` run forwards**: from the two `setCap`s to its outcome (E2's `capMove_decomp` is the converse). -/
theorem capMove_mem_of {σ s1 s2 : State Unit} {newCap : Cap} {src dest : CslotPtr}
    (h1 : ((), s1) ∈ ((setCap newCap dest : SMonad Unit Unit) σ).1) (h2 : ((), s2) ∈ ((setCap .nullCap src : SMonad Unit Unit) s1).1) :
    ((), mvS s2 src dest) ∈ ((capMove newCap src dest : SMonad Unit Unit) σ).1 := by
  unfold capMove
  refine mem_bindA.2 ⟨((), s1), h1, mem_bindA.2 ⟨((), s2), h2, ?_⟩⟩
  refine mem_bindA.2 ⟨(s2.cdt src, s2), rfl, mem_bindA.2 ⟨(s2.cdt dest, s2), rfl, mem_bindA.2 ⟨(s2.cdt, s2), rfl,
    mem_bindA.2 ⟨(s2.cdt src, s2), rfl, mem_bindA.2 ⟨(_, s2), rfl, ?_⟩⟩⟩⟩⟩
  refine mem_bindA.2 ⟨_, mem_bindA.2 ⟨(s2, s2), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨_, doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨(_, _), rfl, ?_⟩
  refine mem_bindA.2 ⟨_, mem_bindA.2 ⟨(_, _), rfl, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨(_, _), rfl, rfl⟩

end

end Fl4ProofsA64.P4
