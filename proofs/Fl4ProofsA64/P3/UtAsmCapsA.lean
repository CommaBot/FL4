/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the fields that follow from the cap split**: `utBlk`,
`zombieBnd`, `zombieTcb`, `zombieNoVcpu`, `capTy`, `devUtOff`, `idleAnchor`, `objAlloc`, from the record before the
creation (on the reset path: the record on the dropped sets).

**`utRt_hothA`** discharges the field lemmas' `hoth` from the record and the childlessness of the source (P1
`pool_utOther`). What is left in `UtAsmCapsInA` is about the creation itself; the assembly supplies it.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullAllocA
import Fl4ProofsA64.P3.UtFullCapTyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z Z' : XSetsA} {H H' : Heap} {OS OS' U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState}
  {x p sb fi nfi nt us aligned : U64} {win : Nat}

/-- The creation's side of these fields. -/
structure UtAsmCapsInA (st : machine.Store S) [L : LawfulStore st] (Z Z' : XSetsA) (H H' : Heap) (OS OS' : Set U64)
    (s s' : S) (x p sb fi nfi nt us aligned : U64) (win : Nat) : Prop where
  slots : UtSlotsA st OS OS' s s' x p sb nt us aligned win
  W : UtWinA nt aligned (zA nt.val us) win
  src : x ∈ OS
  cap : capA st s x = .Untyped p sb fi false
  cap' : capA st s' x = .Untyped p sb nfi false
  lo : p.val + fi.val ≤ aligned.val
  hi : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + nfi.val
  top : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val
  /-- the decode's size check on a new untyped. -/
  us39 : nt.val = 0 → us.val ≤ 39
  heap : ∀ q k, H q = some k → H' q = some k
  tcbs : ∀ t ∈ H.tcbs, t ∈ H'.tcbs
  vcpuW : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  obj : ∀ q bytes, JointObjectA Z' H' q bytes → JointObjectA Z H q bytes ∨
    (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win * 2 ^ (zA nt.val us).val)
  nodes : ∀ lo hi, RegionOffNodes st Z.Cs s lo hi → RegionOffNodes st Z'.Cs s' lo hi
  newKind : ∀ j < win, CapKindA H' (newCapA nt.val (bjA aligned (zA nt.val us) j) us false)

/-- **No other untyped cuts the childless source's region below its watermark.** -/
theorem utRt_hothA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x) :
    ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (p.val + 2 ^ sb.val ≤ q.val ∨ q.val + 2 ^ b.val ≤ p.val) ∨
        (q.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ q.val + f.val) :=
  fun _ hu ne _ _ _ _ e => pool_utOther J.sys.sysl.sys hx hc hnd hu ne e

/-- The cap-split fields of the grown record. -/
structure UtAsmCapsOutA (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (H' : Heap) (OS' : Set U64)
    (ia ie : Nat) (s' : S) : Prop where
  utBlk : UtBlk39A st OS' s'
  zombieBnd : UtZombieA st OS' s'
  zombieTcb : ZombieTcbTA st H' OS' s'
  zombieNoVcpu : ZombieTcbNoVcpuA st OS' s'
  capTy : CapTyA st H' OS' s'
  devUtOff : DevUtOffA st Z' H' OS' ia ie s'
  idleAnchor : IdleAnchorOffA (st := st) OS' s'
  objAlloc : ObjAllocA (st := st) Z' H' OS' s'

theorem utRt_asmCapsA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win)
    (hnd : ∀ G par, TreeA st OS G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x) :
    UtAsmCapsOutA st Z' H' OS' ia ie s' := by
  have lop : p.val ≤ aligned.val := by have := I.lo; omega
  exact
    { utBlk := utRt_utBlkA J.utBlk I.slots I.src I.cap I.us39
      zombieBnd := utRt_zombieBndA J.zombieBnd I.slots
      zombieTcb := utRt_zombieTcbA J.zombieTcb I.slots I.tcbs
      zombieNoVcpu := utRt_zombieNoVcpuA J.zombieNoVcpu J.zombieTcb I.slots I.vcpuW
      capTy := utRt_capTyA J.capTy I.slots I.heap I.newKind
      devUtOff := utRt_devUtOffA J.devUtOff I.slots I.W I.src I.cap lop I.top
        (fun q bytes h => (I.obj q bytes h).imp id fun g => g.2) I.nodes
      idleAnchor := utRt_idleAnchorA J.idleAnchor I.slots I.W I.src I.cap lop I.top
      objAlloc := utRt_objAllocA J.objAlloc I.slots I.W I.src I.cap I.cap' I.lo I.hi I.top I.obj
        (utRt_hothA J I.src I.cap hnd) }

end

end Fl4ProofsA64.P3
