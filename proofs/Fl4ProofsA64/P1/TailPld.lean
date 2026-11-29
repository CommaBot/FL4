/-
# The placement facts of the fast paths' tail (AArch64)

`TailPld T Cs Ω X d`: what the tail `fastpath.switch_to X a d` argument needs of a state besides the
current thread. It is the bundle x86_64 defines in `Fl4Proofs/P1/FastTailNvm.lean` (same fields, same
order), over AArch64's existing P1 predicates: `TcbPlaced T`, `d ∈ T`, `NodePlaced st T X (cpu X)`,
`cpu X ∈ Cs`, `∀ b ∈ Ω, OutsideObjs st T Cs X b`. No new invariant: each field is an existing P1 fact.

Accessors (x86_64 names): `TailPld.ksb` (the bundle moves along a write keeping `ksb` and `cpu`),
`TailPld.curAl`, `TailPld.tcbAl`; and `ne_of_valne`. Used by the generated `P2/AccessSwitchTo.lean`.

No premises.
-/
import Fl4ProofsA64.P1.QueueCallers
import Fl4ProofsA64.P1.QueueSwitch
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω : Set U64}

theorem ne_of_valne {a b : U64} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg UScalar.val e)

/-- What the tail argument needs of a state, besides the current thread (x86_64 `P1/FastTailNvm.lean`). -/
structure TailPld (T Cs Ω : Set U64) (X : S) (d : U64) : Prop where
  hT : TcbPlaced T
  hd : d ∈ T
  hN : NodePlaced st T X (L.cpu X)
  hcC : L.cpu X ∈ Cs
  hΩ : ∀ b ∈ Ω, OutsideObjs st T Cs X b

theorem TailPld.ksb {X X' : S} {d : U64} (P : TailPld (L := L) T Cs Ω X d) (hk : L.ksb X' = L.ksb X)
    (hc : L.cpu X' = L.cpu X) : TailPld (L := L) T Cs Ω X' d :=
  ⟨P.hT, P.hd, by rw [hc]; exact P.hN.ksb hk, by rw [hc]; exact P.hcC, fun b hb => (P.hΩ b hb).ksb hk⟩

theorem TailPld.curAl {X : S} {d : U64} (P : TailPld (L := L) T Cs Ω X d) :
    Aligned (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD) :=
  nodeAt_aligned P.hN (by rw [curth_val]; omega) (by rw [curth_val])

theorem TailPld.tcbAl {X : S} {d K : U64} (P : TailPld (L := L) T Cs Ω X d) (hK : K.val < 4096)
    (h8 : K.val % 8 = 0) : Aligned (core.num.U64.wrapping_add d K) := field_aligned (P.hT d P.hd) hK h8

end

end Fl4ProofsA64.P1
