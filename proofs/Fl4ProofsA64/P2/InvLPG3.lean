/-
# P2 (line P2-A64I, generation 3): the CNodeDelete-no-PTE local path with no [W] premise

AArch64 only (hand-written). `inv_localPathGD` (`P2/InvLPD.lean`) keeps `hacc` [W] and `hmv` [W]; here both are
discharged for the CNodeDelete-no-PTE arm with `length ≥ 2`, at `Pre := InvQL … K m0` (x86_64 stpost gens 13-14's arm;
x86_64's [W]-free member of it is the chain-state `inv_pathsKF2`, `P2/InvMove.lean`):

* `hacc := invAccW_of2 … (invBlkW2_of …)` (`P2/InvBlk.lean`), `hmv := invMoveW_of2 … (invBlkGdW2_of …)`
  (`P2/InvMove.lean`, the checked store with slot `CAP0` writes `PWs`, `P2/MoveSlS.lean`; its program premise is
  `inv_isProgOn`'s tree);
* `hSeen` / `hps` from `invSeen_of` / `invPs_of` (`P2/InvSeen.lean`), `hSC` from `invQ_slotCN` (`P2/InvSCA.lean`);
* the dischargers are stated at x86_64's `SlJAt K ∧ InvQL`, here `InvJA K ∧ InvQL` (`P2/InvJA.lean`); `InvJA K` holds
  at every state from the constant premises `hK`, `hU`, `hLA`, `hz`, so they are used at `InvQL` alone.

**`inv_localPathG3`** premises: `hA`, [J] `hK` (`RegionOK`), [J] `hU` (`UserOK`), [J] `hLA` (`IoLayA`), [J] `hz`
(`0 ∉ K.slots`), [P] `hm` (`MasksWr`), [J] `hvs` (`InvVsJ`: a mapped small frame cap's walk reads only `VsW`
words and finds no PTE address 0; AArch64 form, `P2/InvVsW.lean`), [J] `hcdt` (`InvCdtJ`: a capability slot's CDT
neighbours are capability slots), [J] `huf` (a user-word write keeps `InvQL` and the sets). All are x86_64
`inv_pathsKF2`'s (`hz` / `hvs` / `hcdt` / `huf` there; `hK` / `hU` / `hLA` there come from `SlJAt`). No [W].

No existing statement changes.
-/
import Fl4ProofsA64.P2.InvLPD
import Fl4ProofsA64.P2.InvMove
import Fl4ProofsA64.P2.InvSCA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type}

/-- **The CNodeDelete-no-PTE local path, no [W] premise** (module docstring): `inv_localPathGD` at
`Pre := InvQL … K m0` with `hacc`, `hmv`, `hSC`, `hSeen` discharged. Premises: `hA`, [J] `hK`, [J] `hU`, [J] `hLA`,
[J] `hz`, [P] `hm`, [J] `hvs`, [J] `hcdt`, [J] `huf`. -/
noncomputable def inv_localPathG3 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOK K)
    (hU : E2E.UserOK K) (hLA : IoLayA K) (hz : (0#u64) ∉ K.slots) (number : I64) (p : localinv.Plan)
    (hm : E2E.MasksWr st)
    (hvs : InvVsJ st K (InvQL st Cs Ω Sg Ac Locks p K m0))
    (hcdt : InvCdtJ st K (InvQL st Cs Ω Sg Ac Locks p K m0))
    (huf : ∀ s b v, InvQL st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      InvQL st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        IoRS (st := st) K Locks (L.wr s b v) = IoRS (st := st) K Locks s ∧
        IoWS (st := st) K Locks (L.wr s b v) = IoWS (st := st) K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) :=
  have hJ : ∀ s : S, InvJA (L := L) K s := fun _ => ⟨hK, hU, hLA, hz⟩
  have hPE : ∀ s, InvQL st Cs Ω Sg Ac Locks p K m0 s →
      IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s :=
    fun _ h => h.1.1.1.1
  have hSeen : ∀ s, InvQL st Cs Ω Sg Ac Locks p K m0 s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x :=
    fun s h => invSeen_of (fun _ _ _ hJ' _ => hJ'.slots0) K m0 s (hJ s) h.1
  have hps : ∀ s, InvQL st Cs Ω Sg Ac Locks p K m0 s → IoRS (st := st) K Locks s p.slot ∧
      IoRS (st := st) K Locks s (core.num.U64.wrapping_add p.slot 8#u64) :=
    fun s h => invPs_of K m0 s (hJ s) h.1
  have hSC : InvSlotCN st K p (InvQL st Cs Ω Sg Ac Locks p K m0) := fun _ h => invQ_slotCN h.1.1 h.1.2
  have hvs' : InvVsJ st K (fun s => InvJA (L := L) K s ∧ InvQL st Cs Ω Sg Ac Locks p K m0 s) :=
    fun s sl fp rt asid va h => hvs s sl fp rt asid va h.2
  have hcdt' : InvCdtJ st K (fun s => InvJA (L := L) K s ∧ InvQL st Cs Ω Sg Ac Locks p K m0 s) :=
    fun s sl h => hcdt s sl h.2
  have hacc : InvAccW st ar number p K Locks (InvQL st Cs Ω Sg Ac Locks p K m0) := fun s a s1 a1 hE h =>
    invAccW_of2 hA (P := fun s => InvJA (L := L) K s ∧ InvQL st Cs Ω Sg Ac Locks p K m0 s)
      (fun s h => hPE s h.2) (fun s h => hSeen s h.2) (fun s h => hps s h.2)
      (invBlkW2_of hA hvs' hcdt' (fun _ _ => hz)) s a s1 a1 ⟨hJ s, hE⟩ h
  have hmv : InvMoveW st ar number p K Locks m0 (InvQL st Cs Ω Sg Ac Locks p K m0) := fun s a s1 a1 hE h =>
    invMoveW_of2 hA (P := fun s => InvJA (L := L) K s ∧ InvQL st Cs Ω Sg Ac Locks p K m0 s)
      (fun _ h => h.1.regionOK) (fun _ h => h.1.userOK) (fun _ h => h.1.ioLayA) (fun s h => hPE s h.2)
      (fun s h => hSeen s h.2) (fun s h => hps s h.2) (fun _ h => h.2.1.1.1.2)
      (inv_isProgOn hA (fun s h => hPE s h.2) (fun s h => hSC s h.2) (inv_isProg S number p))
      (invBlkGdW2_of hA hvs' hcdt' (fun _ _ => hz)) s a s1 a1 ⟨hJ s, hE⟩ h
  inv_localPathGD ar hA hK hU hLA number p hm hPE hacc hmv huf hSC hSeen

end

end Fl4ProofsA64.P2.PathObl
