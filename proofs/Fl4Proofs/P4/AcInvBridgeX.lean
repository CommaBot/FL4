/-
P4 (DESIGN.md §9), S2-0, x86: **`AcInvBridgeX` — the stub compile** of the bridge from x86 P3's entry facts to `AcInvA`
(Step-0 `handoff/x86-acinv-bridge-step0.md`).  Not the final bridge: `BridgeX` collects the P3 facts the fields are derived
from (`CdtRel`, `MdbInv`, `NullOrig`, `SlotsValid`) and, as named hypotheses labelled **`[J-x86-bridge?]`**, the relations
between the P3 typed heap / Rust memory and the spec heap that I did not find as x86 P3 facts.  Each `[J-x86-bridge?]`
field is one item of the Step-0's "possibly missing" list; the stub compile settles which are real.

Derived here with no premise beyond `BridgeX`: `cdtSlot`, `cdtOrig`, `nullOrig` (`AcInvA`) and `FrameNoWrapA` (from frame
alignment, `SlotsValid`, plus the arithmetic of `align_nowrap`).
-/
import Fl4Proofs.P4.AcInvA
import Fl4Proofs.P4.AcInvFrA
import Fl4Proofs.P3.CapAlign
import Fl4Proofs.P3.MdbInv
import Fl4Proofs.P3.LiveDefs

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Fl4Spec

noncomputable section

/-- A naturally aligned block below `2^64` does not wrap. -/
theorem align_nowrap {a b : Nat} (h : a % 2 ^ b = 0) (ha : a < 2 ^ 64) (hb : b ≤ 64) : a + 2 ^ b ≤ 2 ^ 64 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  have h64 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h64] at ha ⊢
  subst hk
  have hk' : k < 2 ^ (64 - b) := Nat.lt_of_mul_lt_mul_left ha
  calc 2 ^ b * k + 2 ^ b = 2 ^ b * (k + 1) := by ring
    _ ≤ 2 ^ b * 2 ^ (64 - b) := Nat.mul_le_mul_left _ hk'

/-- The P3 facts the `AcInvA` fields come from, and the `[J-x86-bridge?]` relations still to be located. -/
structure BridgeX (th : Fl4Proofs.P3.TypedHeap) (mem : U64 → U64) (σ : State Unit) (G : Fl4Proofs.P3.MdbGhost) : Prop where
  /-- x86 P3: `CdtRel` (`P3/Mdb.lean`). -/
  cdtRel : Fl4Proofs.P3.CdtRel th mem σ G
  /-- x86 P3: `MdbInv` (`P3/MdbInv.lean`): parents are original. -/
  mdb : Fl4Proofs.P3.MdbInv mem G
  /-- x86 P3: `LiveDN`'s `NullOrig` (`P3/LiveDefs.lean`). -/
  nullOrig : Fl4Proofs.P3.NullOrig th mem σ
  /-- x86 P3: `CapValid` of every cap in a slot (`P3/StateRel.lean`). -/
  valid : Fl4Proofs.P3.SlotsValid th mem
  /-- **[J-x86-bridge?]** (a) the typed heap's slots are the spec heap's slots (CNode of that radix, or TCB slot index `< tcbSlots`). -/
  thSlot : ∀ sl, Fl4Proofs.P3.AbsSlot th sl → SpecSlotA σ sl
  /-- **[J-x86-bridge?]** (1) an original cap's slot is a slot of the heap. -/
  origSlot : ∀ sl, σ.isOriginalCap sl = true → SpecSlotA σ sl
  /-- **[J-x86-bridge?]** the spec's null cap in a holder slot is the Rust null cap of a typed-heap slot. -/
  nullRel : ∀ sl, HolderOkA σ sl.1 → capsOfState σ sl = some .nullCap →
    Fl4Proofs.P3.AbsSlot th sl ∧ Fl4Proofs.P3.capV mem (Fl4Proofs.P3.cslotAddr sl) = .Null
  /-- **[J-x86-bridge?]** (2) a CNode cap in a spec slot: radix `0<r<64`, guard `<64`, and the CNode exists with that radix. -/
  cnodeOk : ∀ sl p r g, HolderOkA σ sl.1 → capsOfState σ sl = some (.cnodeCap p r g) →
    CnodeCapShape r g ∧ ∃ cs, σ.kheap p = some (.cnode r cs)
  /-- **[J-x86-bridge?]** a Thread cap in a spec slot names a TCB. -/
  threadOk : ∀ sl p, HolderOkA σ sl.1 → capsOfState σ sl = some (.threadCap p) → ∃ t, σ.kheap p = some (.tcb t)
  /-- **[J-x86-bridge?]** an Untyped cap in a spec slot does not wrap (`UtInv`/`utc` give it for RAM untypeds, not located as such). -/
  utOk : ∀ sl d p bits fi, HolderOkA σ sl.1 → capsOfState σ sl = some (.untypedCap d p bits fi) →
    p ≤ p + ((1 : BitVec 64) <<< bits) - 1
  /-- **[J-x86-bridge?]** a spec page cap in a holder slot is a Rust `Frame` cap of a typed-heap slot with the same base and size. -/
  frameRel : ∀ sl dev p R mt sz md, HolderOkA σ sl.1 →
    capsOfState σ sl = some (.archObjectCap (.pageCap dev p R mt sz md)) →
    Fl4Proofs.P3.AbsSlot th sl ∧ ∃ q fsz r d m e a v, Fl4Proofs.P3.capV mem (Fl4Proofs.P3.cslotAddr sl) =
      .Frame q fsz r d m e a v ∧ q.val = p.toNat ∧ Fl4Proofs.P3.frameBitsN fsz = pageBitsForSize sz

variable {th : Fl4Proofs.P3.TypedHeap} {mem : U64 → U64} {σ : State Unit} {G : Fl4Proofs.P3.MdbGhost}

/-- **`AcInvA` from the P3 facts** (stub: see the module docstring). -/
theorem AcInvA.ofBridgeX (m : McState) (n : Nat) (hS : Fl4Proofs.P3.SInvR.G4.SInvXV σ) (X : BridgeX th mem σ G) :
    AcInvA σ m n where
  sinv := hS
  cdtSlot sl q h := ⟨X.thSlot _ (X.cdtRel.cdt_slot sl q h).1, X.thSlot _ (X.cdtRel.cdt_slot sl q h).2⟩
  cdtOrig sl q h := by
    have hs := X.cdtRel.cdt_slot sl q h
    have e := X.cdtRel.cdt sl hs.1
    rw [h] at e
    have e' : G.par (Fl4Proofs.P3.cslotAddr sl) = some (Fl4Proofs.P3.cslotAddr q) := by simpa using e.symm
    rw [X.cdtRel.orig q hs.2]
    exact X.mdb.orig _ _ e'
  origSlot := X.origSlot
  nullOrig sl hh hc := X.nullOrig sl (X.nullRel sl hh hc).1 (X.nullRel sl hh hc).2
  capOk sl cap hh hc := by
    cases cap with
    | cnodeCap p r g => exact X.cnodeOk sl p r g hh hc
    | threadCap p => exact X.threadOk sl p hh hc
    | untypedCap d p bits fi => exact X.utOk sl d p bits fi hh hc
    | _ => trivial

/-- **`FrameNoWrapA` from frame alignment** (`hnw`): a frame cap's base is aligned to its size (`CapValid`), so
`base + 2^bits ≤ 2^64`; no new `[J]`. -/
theorem FrameNoWrapA.ofBridgeX (X : BridgeX th mem σ G) : FrameNoWrapA σ := by
  intro sl dev p R mt sz md hh hc
  obtain ⟨hA, q, fsz, r, d, m, e, a, v, hcap, hq, hb⟩ := X.frameRel sl dev p R mt sz md hh hc
  have hc' : Fl4Proofs.P3.capAt mem (Fl4Proofs.P3.cslotAddr sl) = ok (.Frame q fsz r d m e a v) := by
    rw [← hcap]; exact Fl4Proofs.P3.capAt_capV mem _
  have hal : q.val % 2 ^ Fl4Proofs.P3.frameBitsN fsz = 0 := X.valid.abs hA hc'
  have hq64 : q.val < 2 ^ 64 := by
    have := q.hBounds
    simpa [UScalarTy.numBits] using this
  have hb64 : Fl4Proofs.P3.frameBitsN fsz ≤ 64 := by cases fsz <;> simp [Fl4Proofs.P3.frameBitsN]
  rw [← hq, ← hb]
  exact align_nowrap hal hq64 hb64

end

end Fl4Proofs.P4
