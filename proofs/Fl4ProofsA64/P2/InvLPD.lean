/-
# P2 (line P2-A64I, generation 3): the frame-cap invocation local path with `dec_alt` / `read_aligned` discharged

AArch64 only (hand-written). `inv_localPathG2` (`P2/InvLPG.lean`, gen 2) keeps x86_64's four [W] premises. Here two
of them are discharged by the generated dischargers of `P2/InvDec.lean`, as x86_64's `inv_pathsKD` does at chain
states:

* `hdec : InvDecW` from `invDecW_of` (premises `hA`, `RegionOK`, [J] `IoLayA`, `hPE`, [J] `hSeen`);
* `hra : InvRaW` from `invRaW_of` (premises `hA`, `hPE`, [J] `hSeen`);
* **`inv_localPathGD`**: `inv_localPathG2` with those two. Premises: `hA`, `hK` [J], `hU` [J], `hLA` [J] (`IoLayA`, as
  x86_64's `inv_dec_alt`), `hm` [P], `hPE`, `hacc` [W], `hmv` [W], `huf` [J], `hSC` [J], `hSeen` [J].

No existing statement changes.
-/
import Fl4ProofsA64.P2.InvLPG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type}

/-- **The frame-cap invocation local path, `dec_alt` / `read_aligned` discharged** (module docstring):
`inv_localPathG2` with `hdec := invDecW_of`, `hra := invRaW_of`. Premises: `hA`, `hK` [J], `hU` [J], **`hLA` [J]**
(`IoLayA K`), `hm` [P], `hPE`, `hacc` [W], `hmv` [W], `huf` [J], `hSC` [J], `hSeen` [J]. -/
noncomputable def inv_localPathGD (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOK K)
    (hU : E2E.UserOK K) (hLA : IoLayA K) (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    {P : S → Prop} (hPE : ∀ s, P s → IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hacc : InvAccW st ar number p K Locks P) (hmv : InvMoveW st ar number p K Locks m0 P)
    (huf : ∀ s b v, P s → b ∈ K.user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s)
    (hSC : InvSlotCN st K p P)
    (hSeen : ∀ s, P s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  inv_localPathG2 ar hA hK hU number p hm hPE hacc
    (invDecW_of hA (fun _ _ => hK) (fun _ _ => hLA) hPE hSeen) hmv (invRaW_of hA hPE hSeen) huf hSC hSeen

end

end Fl4ProofsA64.P2.PathObl
