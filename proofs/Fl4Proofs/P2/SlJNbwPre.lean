/-
# P2 (line P2-NBW, generation 3): `NbwPre` from line slj's bundle `SlJAt`

The NBWait path's entry facts (`AccessNbwOwn.NbwPre`) at a bundle state, as the top-level paths member reads them:
`IoPre` (the I/O port path's entry facts, which the paths members already take at `SlJAt K ∧ Q K m`, e.g.
SlJStLocTop's `io_pathsK`), plus the notification `n`'s facts.

* `region_ntfn_out`: a word whose region is a notification is no node word and no TCB word (the `region` if-chain
  tests nodes and TCBs first).
* **`nbwPre_of_slJAt`**: `SlJAt K s`, `IoPre` at the layout's canonical heap sets, the cores of `Cs` below the
  layout's core count, and fl4-sync's `local_nbwait` contract give `NbwPre`:
  - `nreg` (gen 1's [J]) from the bundle's `LayP` (`LayP.region_ntfn`);
  - `h0` (gen 1's [J]) from P1's TCB placement (`TcbAddr.ne0`, via `IoPre.tp`);
  - `nout` (gen 1's [J]) from `nreg` and `region_ntfn_out`, the nodes placed by the kernel-state base (`IoPre.kb`);
  - `nt` from `hnt` and `nlk` / `slk`: fl4-sync's contract.

Premises (inputs, all fl4-sync's `local_nbwait` contract, [P]): `hnt` (the notification it names is a notification
of the layout's heap: it took `n` from the cap the caller's `CAP` register names), `nlk` (it holds `n`'s lock),
`slk` (it holds the lock of the slot its lookup found). `nreg`, `h0`, `nout` are no longer premises. New module; no
existing statement changed.
-/
import Fl4Proofs.P2.AccessNbwOwn
import Fl4Proofs.P2.SlJUB4
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap (KLayout InNode InW region)

/-- (P2-NBW gen 3) **A notification word is no node word and no TCB word** (module docstring). -/
theorem region_ntfn_out {K : KLayout} {b p : U64} (h : region K b = .ntfn p) :
    (∀ c, ¬ InNode K c b) ∧ ∀ t, K.heap t = some .tcb → ¬ InW t (2 ^ 12) b := by
  unfold region at h
  split_ifs at h with h1 h2 h3
  exact ⟨fun c hc => h1 ⟨c, hc⟩, fun t ht hw => h3 ⟨t, ht, hw⟩⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {n : U64} {s : S}

/-- (P2-NBW gen 3) **`NbwPre` at a bundle state** (module docstring). -/
theorem nbwPre_of_slJAt (B : SlJAt (L := L) K s) (hCs : ∀ c ∈ Cs, c.val < K.ncores)
    (P : IoPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac s)
    (hnt : K.heap n = some .ntfn) (nlk : Locks s n)
    (slk : ∀ y, cspace.lookup_slot st s (L.curW s) (L.mem s (regA (L.curW s) layout.reg.CAP)) = ok (.Ok y) →
      Locks s y.slot) :
    NbwPre st K K.heap.tcbs Cs Ω K.heap Sg K.heap.replies K.heap.scs K.heap.ntfns K.heap.scBits Ac Locks n s := by
  have nreg : ∀ b, InW n 64 b → region K b = .ntfn n := fun b hb => B.layP.region_ntfn hnt hb
  refine ⟨P, hnt, nreg, fun h => (P.tp _ (show (0#u64) ∈ K.heap.tcbs from h)).ne0 (by simp), fun b hb hba => ?_, nlk, slk⟩
  obtain ⟨hN, hT⟩ := region_ntfn_out (nreg b hb)
  refine ⟨hba, fun t ht => ?_, fun c hc => ?_⟩
  · rcases Nat.lt_or_ge b.val t.val with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra h'
      exact hT t ht ⟨h, by simp only [show (2:ℕ) ^ 12 = 4096 from rfl] at h' ⊢; omega⟩
  · rcases Nat.lt_or_ge b.val (L.nodeBase s c) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra h'
      refine hN c ⟨hCs c hc, ?_, ?_⟩ <;> rw [P.kb] <;> unfold LawfulStore.nodeBase at h h' <;> omega

end

end Fl4Proofs.P2.PathObl
