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
import Fl4Proofs.P3.CnodeRevoke
import Fl4Proofs.P4.AcCsBase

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

/-- The P3 facts the `AcInvA` fields come from (`JAtZ.dstate.1 : CRel`, `LiveDN`'s `NullOrig`) and the `[J-x86-bridge?]` facts still open. -/
structure BridgeX (th : Fl4Proofs.P3.TypedHeap) (mem : U64 → U64) (σ : State Unit) (G : Fl4Proofs.P3.MdbGhost) : Prop where
  /-- x86 P3: `CRel` = `StateRel ∧ SlotsValid ∧ MdbLinks ∧ CdtRel ∧ MdbInv` (`JAtZ.dstate`). -/
  crel : Fl4Proofs.P3.CRel th mem σ G
  /-- x86 P3: `LiveDN`'s `NullOrig` (`P3/LiveDefs.lean`). -/
  nullOrig : Fl4Proofs.P3.NullOrig th mem σ
  /-- x86 P3: `FinInv.kt` (`JAtZ.dstate.2.2.1`): every well-formed CNode and every TCB of the spec heap is a typed-heap object. -/
  kt : Fl4Proofs.P3.KTyped th σ
  /-- x86 P3: the `horig` premise of the P3 decode theorems (`decode_invocation_untyped`, `P3/DecodeTop.lean:314`): an original cap's slot is a
  typed-heap slot.  Not a field of `JAtZ`; carried by P3 as a premise, established at boot (`JBoot*Cs.w*_orig`). **[J-x86-bridge?]** -/
  horig : ∀ sl, σ.isOriginalCap sl = true → Fl4Proofs.P3.AbsSlot th sl

variable {th : Fl4Proofs.P3.TypedHeap} {mem : U64 → U64} {σ : State Unit} {G : Fl4Proofs.P3.MdbGhost}

/-- A spec cap in a holder slot is related to a Rust cap of a typed-heap slot (`StateRel`, `SlotRel`). -/
theorem BridgeX.holder_rel (X : BridgeX th mem σ G) {sl : CslotPtr} {cap : Cap} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some cap) :
    Fl4Proofs.P3.AbsSlot th sl ∧ ∃ c, Fl4Proofs.P3.capAt mem (Fl4Proofs.P3.cslotAddr sl) = ok c ∧
      Fl4Proofs.P3.CapRel c cap := by
  obtain ⟨p, hp, hk⟩ : ∃ p : U64, p.bv = sl.1 ∧ ((∃ r, th p = some (.cnode r)) ∨ th p = some .tcb) := by
    rcases hh with ⟨t, ht⟩ | ⟨r, cs, hkc, hwf⟩
    · exact ⟨⟨sl.1⟩, rfl, Or.inr ((X.kt sl.1).2 t ht)⟩
    · exact ⟨⟨sl.1⟩, rfl, Or.inl ⟨r, (X.kt sl.1).1 r cs hkc hwf⟩⟩
  obtain ⟨o, idx⟩ := sl
  simp only at hp hh hc ⊢
  subst hp
  rcases hk with ⟨r, hr⟩ | ht
  · obtain ⟨cs, hkh, hwf, hs⟩ := X.crel.1.cnode p r hr
    have hcs : cs idx = some cap := by
      unfold capsOfState at hc; rw [hkh] at hc; exact hc
    have hlen : idx.length = r := by
      have h1 : idx ∈ Fl4Spec.dom cs := by simp [Fl4Spec.dom, hcs]
      rw [hwf] at h1
      exact h1
    refine ⟨⟨p, rfl, Or.inl (by rw [hlen]; exact hr)⟩, ?_⟩
    obtain ⟨c, a, hca, ha, hrel⟩ := hs idx hlen
    rw [hcs] at ha
    cases ha
    exact ⟨c, hca, hrel⟩
  · obtain ⟨tcb, hkh, hs⟩ := X.crel.1.tcb p ht
    have hcs : Fl4Spec.tcbCnodeMap tcb idx = some cap := by
      unfold capsOfState at hc; rw [hkh] at hc; exact hc
    obtain ⟨i, hi, hidx, -⟩ := tcbCnodeMap_some' hcs
    have hi' : i < Fl4Proofs.P3.tcbSlots := by unfold Fl4Proofs.P3.tcbSlots; exact hi
    subst hidx
    refine ⟨⟨p, rfl, Or.inr ⟨ht, i, hi', rfl⟩⟩, ?_⟩
    obtain ⟨c, a, hca, ha, hrel⟩ := hs i hi'
    have he : Fl4Proofs.P3.cslotAddr (p.bv, Fl4Spec.tcbCnodeIndex i) = Fl4Proofs.P3.slotOf p i := by
      show Fl4Proofs.P3.slotAddr p.bv (Fl4Spec.ofBl _) = _
      rw [Fl4Proofs.P3.slotAddr_ofBl, Fl4Proofs.P3.tcbCnodeIndex_blVal i hi']
    rw [hcs] at ha
    cases ha
    exact ⟨c, by rw [he]; exact hca, hrel⟩

theorem absSlot_spec (hR : Fl4Proofs.P3.StateRel th mem σ) {sl : CslotPtr} (h : Fl4Proofs.P3.AbsSlot th sl) :
    SpecSlotA σ sl := by
  obtain ⟨p, h1, h2 | ⟨ht, i, hi, hidx⟩⟩ := h
  · obtain ⟨cs, hk, -, -⟩ := hR.cnode p _ h2
    exact Or.inl ⟨_, cs, by rw [h1]; exact hk, rfl⟩
  · obtain ⟨tcb, hk, -⟩ := hR.tcb p ht
    exact Or.inr ⟨tcb, by rw [h1]; exact hk, i, hi, hidx⟩

/-- The spec's untyped invariant from `SInvXV` (`SInvA.ut`). -/
theorem utInv_of_xv (h : Fl4Proofs.P3.SInvR.G4.SInvXV σ) : Fl4Proofs.P3.SInvU.UtInv'' σ :=
  h.1.1.1.1.1.1.1.1.ut.1

/-- **An Untyped cap in a holder slot does not wrap**: `UtWf` (`SpecInvUt`) gives the base aligned to `2^bits`, `bits ≤ 47`. -/
theorem utOk_of (hU : Fl4Proofs.P3.SInvU.UtInv'' σ) :
    ∀ sl d p bits fi, HolderOkA σ sl.1 → capsOfState σ sl = some (.untypedCap d p bits fi) →
      p ≤ p + ((1 : BitVec 64) <<< bits) - 1 := by
  intro sl d p bits fi hh hc
  have hc' : Fl4Proofs.P3.SInvU.capAt σ sl = some (.untypedCap d p bits fi) := by
    unfold Fl4Proofs.P3.SInvU.capAt capsOfState at *
    cases hk : σ.kheap sl.1 with
    | none => rw [hk] at hc; exact hc
    | some o =>
      rw [hk] at hc
      rcases hh with ⟨t, ht⟩ | ⟨r, cs, hkc, hwf⟩
      · rw [hk] at ht; cases ht; simpa [Fl4Spec.capOf, Fl4Proofs.P3.SInvU.capView] using hc
      · rw [hk] at hkc; cases hkc; simpa [Fl4Spec.capOf, Fl4Proofs.P3.SInvU.capView, hwf] using hc
  obtain ⟨hb, hal, -⟩ := hU.1.1.2.1 sl d p bits fi hc'
  have hb47 : bits ≤ 47 := hb
  have hnw := align_nowrap hal p.isLt (by omega)
  have hlt : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : ((1 : BitVec 64) <<< bits).toNat = 2 ^ bits := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h0 : (1 : BitVec 64).toNat = 1 := rfl
    rw [h0, Nat.one_mul]
    exact Nat.mod_eq_of_lt hlt
  have hpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_add, h1]
  have h4 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h4]
  omega

/-- **`AcInvA` from the P3 facts** (`CRel`, `NullOrig`; the open `[J-x86-bridge?]` facts are in `BridgeX`). -/
theorem AcInvA.ofBridgeX (m : McState) (n : Nat) (hS : Fl4Proofs.P3.SInvR.G4.SInvXV σ) (X : BridgeX th mem σ G) :
    AcInvA σ m n where
  sinv := hS
  cdtSlot sl q h := ⟨absSlot_spec X.crel.1 (X.crel.2.2.2.1.cdt_slot sl q h).1,
    absSlot_spec X.crel.1 (X.crel.2.2.2.1.cdt_slot sl q h).2⟩
  cdtOrig sl q h := by
    have hs := X.crel.2.2.2.1.cdt_slot sl q h
    have e := X.crel.2.2.2.1.cdt sl hs.1
    rw [h] at e
    have e' : G.par (Fl4Proofs.P3.cslotAddr sl) = some (Fl4Proofs.P3.cslotAddr q) := by simpa using e.symm
    rw [X.crel.2.2.2.1.orig q hs.2]
    exact X.crel.2.2.2.2.orig _ _ e'
  origSlot sl h := absSlot_spec X.crel.1 (X.horig sl h)
  nullOrig sl hh hc := by
    obtain ⟨hA, c, hca, hrel⟩ := X.holder_rel hh hc
    have hnull : c = .Null := (hrel.null_iff.1 rfl)
    subst hnull
    refine X.nullOrig sl hA ?_
    have h2 := Fl4Proofs.P3.capAt_capV mem (Fl4Proofs.P3.cslotAddr sl)
    rw [hca] at h2
    simpa using h2.symm
  capOk sl cap hh hc := by
    cases cap with
    | cnodeCap p r g =>
      obtain ⟨hA, c, hca, hrel⟩ := X.holder_rel hh hc
      obtain ⟨p0, r0, gs, g0, rfl, hp, hr, hg, h64, hgs, -⟩ := hrel.cnode_inv
      have hv := X.crel.2.1.abs hA hca
      obtain ⟨hth, hne⟩ := hv
      obtain ⟨cs, hk, -, -⟩ := X.crel.1.cnode p0 r0.val hth
      refine ⟨⟨by omega, by omega, by rw [hg]; simpa using hgs⟩, cs, by rw [hp, hr]; exact hk⟩
    | threadCap p =>
      obtain ⟨hA, c, hca, hrel⟩ := X.holder_rel hh hc
      have ha := hrel.2
      cases c <;> simp [Fl4Proofs.P3.absCap] at ha
      case Thread p0 =>
        have hv := X.crel.2.1.abs hA hca
        obtain ⟨tcb, hk, -⟩ := X.crel.1.tcb p0 hv
        exact ⟨tcb, by rw [← ha]; exact hk⟩
    | untypedCap d p bits fi => exact utOk_of (utInv_of_xv hS) sl d p bits fi hh hc
    | _ => trivial

/-- **`FrameNoWrapA` from frame alignment** (`hnw`): a frame cap's base is aligned to its size (`CapValid`), so
`base + 2^bits ≤ 2^64`; no new `[J]`. -/
theorem FrameNoWrapA.ofBridgeX (X : BridgeX th mem σ G) : FrameNoWrapA σ := by
  intro sl dev p R mt sz md hh hc
  obtain ⟨hA, c, hca, hrel⟩ := X.holder_rel hh hc
  have ha := hrel.2
  cases c <;> simp [Fl4Proofs.P3.absCap] at ha
  case Frame q fsz r' d m e a v =>
    obtain ⟨-, hq, -, -, hsz, -⟩ := ha
    have hal : q.val % 2 ^ Fl4Proofs.P3.frameBitsN fsz = 0 := X.crel.2.1.abs hA hca
    have hq64 : q.val < 2 ^ 64 := by
      have := q.hBounds
      simpa [UScalarTy.numBits] using this
    have hb64 : Fl4Proofs.P3.frameBitsN fsz ≤ 64 := by cases fsz <;> simp [Fl4Proofs.P3.frameBitsN]
    have hbits : pageBitsForSize sz = Fl4Proofs.P3.frameBitsN fsz := by
      rw [← hsz]; cases fsz <;> rfl
    have hqp : q.val = p.toNat := by rw [← hq]; rfl
    rw [← hqp, hbits]
    exact align_nowrap hal hq64 hb64

end

end Fl4Proofs.P4
