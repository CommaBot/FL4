/-
P3 (aarch64, delete hooks W3, contract §45 step 2, executor 18): **the finaliser keeps of the SC unlink**. The
successor of `sched_context_(maybe_)unbind_ntfn` (`scNtfnLinkStA`, `P3/ScNtfnLinkA`) changes the notification's SC
link and the SC's notification link only, so it satisfies both `NtfnSpecKeepA` (`P3/DelNtfnFrameA`) and
`NtfnTcbKeepA` (`P3/SigTcbKeepA`). No named premise; new module.
-/
import Fl4ProofsA64.P3.DelNtfnFrameA
import Fl4ProofsA64.P3.SigTcbKeepA
import Fl4ProofsA64.P3.ScNtfnLinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4ProofsA64.P3.Sched

variable {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat} {xn : Notification}

/-- The SC unlink keeps what `mcp`, `yieldRel` and the reply stacks read. -/
theorem NtfnSpecKeepA.scNtfnLink (hs : σ.kheap p = some (.schedContext xs ns))
    (hn : σ.kheap q = some (.notification xn)) (b : Bool) :
    NtfnSpecKeepA σ (scNtfnLinkStA σ p q xs ns xn b) := by
  have hpq : p ≠ q := by intro e; rw [e, hn] at hs; cases hs
  unfold scNtfnLinkStA
  refine NtfnSpecKeepA.trans
    (σ2 := updKSc σ q (.notification { xn with ntfnSc := if b then some p else none }))
    (NtfnSpecKeepA.of_upd hn rfl ⟨_, rfl⟩)
    (NtfnSpecKeepA.of_upd (q := p) (o := .schedContext xs ns) ?_ rfl ⟨_, rfl, rfl, rfl⟩)
  rw [updKSc_kheap, Function.update_of_ne hpq]
  exact hs

/-- The SC unlink keeps what `EpStateRel` reads. -/
theorem NtfnTcbKeepA.scNtfnLink (hs : σ.kheap p = some (.schedContext xs ns))
    (hn : σ.kheap q = some (.notification xn)) (b : Bool) :
    NtfnTcbKeepA σ (scNtfnLinkStA σ p q xs ns xn b) := by
  have hpq : p ≠ q := by intro e; rw [e, hn] at hs; cases hs
  have h2 : (updKSc σ q (.notification { xn with ntfnSc := if b then some p else none })).kheap p =
      some (.schedContext xs ns) := by
    rw [updKSc_kheap, Function.update_of_ne hpq]
    exact hs
  unfold scNtfnLinkStA
  refine NtfnTcbKeepA.trans
    (σ2 := updKSc σ q (.notification { xn with ntfnSc := if b then some p else none }))
    (NtfnTcbKeepA.of_ntfn hn rfl rfl) (NtfnTcbKeepA.of_scOnly ⟨fun r o hr ho => ?_, rfl⟩)
  have hrp : r ≠ p := fun e => by
    rw [e, h2] at hr
    injection hr with hr
    exact ho xs ns hr.symm
  rw [updKSc_kheap, Function.update_of_ne hrp]
  exact hr

end Fl4ProofsA64.P3
