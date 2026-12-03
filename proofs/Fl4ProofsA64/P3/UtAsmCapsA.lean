/-
P3 (aarch64, A64-P3 Untyped, full-record post, assembly): **the fields that follow from the cap split**: `utBlk`,
`zombieBnd`, `zombieTcb`, `zombieNoVcpu`, `capTy`, `devUtOff`, `idleAnchor`, `objAlloc`, from the record before the
creation (on the reset path: the record on the dropped sets).

**`utRt_hothA`** discharges the field lemmas' `hoth` from the record (P1 `UtInvA.noov` / `excl`). What is left in `UtAsmCapsInA` is about the creation itself; the assembly supplies it.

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
  W : UtWinZA nt aligned (zA nt.val us) win
  src : x ∈ OS
  cap : capA st s x = .Untyped p sb fi false
  cap' : capA st s' x = .Untyped p sb nfi false
  lo : p.val + fi.val ≤ aligned.val
  hi : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + nfi.val
  top : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val
  /-- the decode creates at least one object. -/
  ne : 0 < win * 2 ^ (zA nt.val us).val
  /-- the decode's size check on a new untyped. -/
  us39 : nt.val = 0 → us.val ≤ 39
  heap : ∀ q k, H q = some k → H' q = some k
  tcbs : ∀ t ∈ H.tcbs, t ∈ H'.tcbs
  vcpuW : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  obj : ∀ q bytes, JointObjectA Z' H' q bytes → JointObjectA Z H q bytes ∨
    (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win * 2 ^ (zA nt.val us).val)
  nodes : ∀ lo hi, RegionOffNodes st Z.Cs s lo hi → RegionOffNodes st Z'.Cs s' lo hi
  newKind : ∀ j < win, CapKindA H' (newCapA nt.val (bjA aligned (zA nt.val us) j) us false)

/-- **Every other untyped is off the window, or holds the source's region below its watermark** (`UtInvA.noov` /
`excl`), with or without children of the source. `hne`: the window is not empty. -/
theorem utRt_hothA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {lo W : Nat} (h1 : p.val + fi.val ≤ lo)
    (h3 : lo + W ≤ p.val + 2 ^ sb.val) (hne : 0 < W) :
    ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (q.val + 2 ^ b.val ≤ lo ∨ lo + W ≤ q.val) ∨ (q.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ q.val + f.val) := by
  intro u hu ne q b f d e
  obtain ⟨G, par, hT⟩ := J.sys.sysl.sys.stz.1.1.tu
  have hU := hT.ut
  have R : ∀ z ∈ OS, ∀ p b i d, capA st s z = .Untyped p b i d →
      baseA (capA st s z) = p.val ∧ topA (capA st s z) = p.val + 2 ^ b.val - 1 ∧ p.val + 2 ^ b.val ≤ 2 ^ 64 :=
    fun z hz p b i d h => by
      rw [h]
      exact ut_rangeA (capA_ut_b h) (by
        have := hU.reg z hz (by rw [h]; exact physA_ut _ _ _ _); rwa [h] at this)
  obtain ⟨xb, xt, -⟩ := R x hx p sb fi false hc
  obtain ⟨ub, ut, -⟩ := R u hu q b f d e
  have hb1 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  have hs1 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  rcases hU.noov x hx p sb fi false hc u hu (by rw [e]; exact physA_ut _ _ _ _) with g | ⟨-, w⟩
  · unfold DisjRA at g
    rw [ub, ut] at g
    left; omega
  · unfold WithinA at w
    rw [xb, xt, ub, ut] at w
    rcases hU.noov u hu q b f d e x hx (by rw [hc]; exact physA_ut _ _ _ _) with g | ⟨-, w'⟩
    · unfold DisjRA at g
      rw [xb, xt] at g
      right; omega
    · unfold WithinA at w'
      rw [xb, xt, ub, ut] at w'
      have eq : q = p := UScalar.eq_of_val_eq (by omega)
      have eb : b = sb := UScalar.eq_of_val_eq (Nat.pow_right_injective (le_refl 2) (by
        show 2 ^ b.val = 2 ^ sb.val
        omega))
      subst eq eb
      rcases hU.excl x hx u hu (fun c => ne c.symm) _ _ fi f false d hc e with g | g
      · omega
      · right; omega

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
    (I : UtAsmCapsInA st Z Z' H H' OS OS' s s' x p sb fi nfi nt us aligned win) :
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
        (utRt_hothA J I.src I.cap I.lo I.top I.ne) }

end

end Fl4ProofsA64.P3
