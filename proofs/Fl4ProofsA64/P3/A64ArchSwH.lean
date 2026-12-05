/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 8): **a conditional inhabitant of `ArchSwFA` for the model arch.**

`witArchSwOf` is `ArchSwFA st AR1` assuming exactly what the record does not yet give:

* `hc0` [S] single core: every `JAtZAX` state has `(L.cpu s).val = 0` (the U7 fix puts this in `ArchSwFA`'s two fields, from
  `numNodes = 1` and `cpu ∈ Z.Cs`; until then it is a parameter);
* `hk` [J] (F4): the kernel-root word names the spec's global VSpace;
* `hY0` [J]: a high root is not at address 0; `hRL` [J]: `RunLinkA` (a running thread's run VCPU and guest TCB are record
  members).
Everything else is proved (`P3/A64ArchSwA`..`G`). When F4 and the two record edits land, the parameters become projections of
the record and `witArchSw` of `P3/A64ArchSwC` is superseded.

Named premises: the four above. New module.
-/
import Fl4ProofsA64.P3.A64ArchSwG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`ArchSwFA` for the model arch**, conditional on the single-core fact and the three record facts (module docstring). -/
def witArchSwOf
    (hc0 : ∀ (s : S) (a : WA) (σ : State Unit) (Z : XSetsA) (m : McState) (AR : WA → HwRootA → Prop),
      JAtZAX (L := L) AR Z s a σ m → (L.cpu s).val = 0)
    (hk : ∀ (s : S) (a : WA) (σ : State Unit) (Z : XSetsA) (m : McState) (AR : WA → HwRootA → Prop),
      JAtZAX (L := L) AR Z s a σ m → specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace)
    (hY0 : ∀ (s : S) (a : WA) (σ : State Unit) (Z : XSetsA) (m : McState) (AR : WA → HwRootA → Prop),
      JAtZAX (L := L) AR Z s a σ m → ∀ y ∈ Z.Y, y ≠ 0#u64)
    (hRL : ∀ (s : S) (a : WA) (σ : State Unit) (Z : XSetsA) (m : McState) (AR : WA → HwRootA → Prop) (t : U64),
      JAtZAX (L := L) AR Z s a σ m → t ∈ Z.T → RunLinkA (L := L) Z s t) :
    ArchSwFA st AR1 :=
  witArchSw
    (fun s a c σ Z m AR J hc _ => by
      have h0 : c = 0 := hc.symm.trans (hc0 s a σ Z m AR J)
      subst h0
      exact witExecIdle (hk s a σ Z m AR J))
    (fun s a c σ t Z m AR J hc ht hVS => by
      have h0 : c = 0 := hc.symm.trans (hc0 s a σ Z m AR J)
      subst h0
      exact execThread_full J ht hVS (hY0 s a σ Z m AR J) (hk s a σ Z m AR J) (hRL s a σ Z m AR t J ht))

end

end

end Fl4ProofsA64.P3.Wit2
