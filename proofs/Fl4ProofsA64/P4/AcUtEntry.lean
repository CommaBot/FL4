/-
P4 (DESIGN.md §9), S2b, AArch64: **the S2b theorem at a kernel-entry state**: `pas_cur_domain` derived, `UtValid` derived.

* `pasCurDomain_of_entry`: l4v `pas_cur_domain` (`aag.subject ∈ aag.domainAbs curDomain`) from the entry record and the
  subject being the running thread's label: FL4 has one domain, so `SchedRestA.curDom` (`curDomain = 0`) and
  `SchedRestA.prio` (every TCB's domain is 0) give `curThread.tcbDomain = curDomain`, and `PasRefined.domMap` places
  the thread's label in that domain. The one policy premise is `aag.objAbs σ.curThread = aag.subject` (l4v `is_subject
  aag (cur_thread s)` of the kernel-entry theorems), carried by the syscall layer (S3b).
* `fl4UntypedRetype_step_entry`: `fl4UntypedRetype_step` with `UtValid` from `AcInvUtA.utValid_of_entry` and
  `pas_cur_domain` from `pasCurDomain_of_entry`. Remaining premises: `HolderOkA` of the invoked slot, the root-cap
  premise, `objAbs srcSlot = subject`, and the platform constant [P] `ResetChunkBitsP`.
-/
import Fl4ProofsA64.P4.AcInvUtA
import Fl4ProofsA64.P4.AcUtFinal
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

section
variable {L : Type} {aag : PASA L} {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem pasCurDomain_of_entry (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hp : PasRefined aag σ) (hcur : aag.objAbs σ.curThread = aag.subject) :
    aag.subject ∈ aag.domainAbs σ.curDomain := by
  have hct : σ.curThread = specPtr (LS.curW s) := X.j.1.sch.curThread
  obtain ⟨x, hx, hd, -⟩ := X.sr.rest.prio _ X.sr.curT
  have hdm := hp.domMap _ x (hct ▸ hx)
  rw [hcur, hd] at hdm
  rw [X.sr.rest.curDom.1]
  exact hdm

theorem fl4UntypedRetype_step_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {label : Data} {args : List Data} {pp : ObjRef} {cref : CnodeIndex} {dev : Bool} {p : ObjRef} {nn f : Nat}
    {excaps : List Cap} {ui : UntypedInvocation} {s' : State Unit} {y : Except Unit Unit × State Unit}
    (hp : PasRefined aag σ) (hs : aag.objAbs pp = aag.subject) (hh : HolderOkA σ pp)
    (hcap : capsOfState σ (pp, cref) = some (.untypedCap dev p nn f))
    (hroot : ∀ o r g, (the (excaps[0]?)) = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hcur : aag.objAbs σ.curThread = aag.subject) (hP : ResetChunkBitsP)
    (hgs : aag.subject ∈ aag.replyGrantLabels)
    (hdec : (Except.ok ui, s') ∈ ((fl4DecodeUntypedInvocationVirt label args (pp, cref) (.untypedCap dev p nn f) excaps :
      SEMonad Unit UntypedInvocation) σ).1)
    (hinv : y ∈ ((fl4InvokeUntypedA64 ui : PMonad Unit Unit) s').1) : Integrity aag s' y.2 ∧ PasRefined aag y.2 :=
  fl4UntypedRetype_step hp hs hcap (utValid_of_entry X.toJStage3A (sl := (pp, cref)) hh hcap) hroot
    (pasCurDomain_of_entry X hp hcur) hP hgs hdec hinv

end

end

end Fl4ProofsA64.P4
