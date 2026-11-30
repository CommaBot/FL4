/-
P1 (aarch64, gen 135; restated gen 136): **the restated `HeapKsOff` is jointly satisfiable with the `H.omega` records**
(Architect ruling of gen 136, item 1: non-vacuity note).

Gen 135 proved `bxi_heapKsOff_false` / `DecPre.heapKsOff_false` here (and gen 134 `vrOK_heapKsOff_false` in S1aUser):
`BXI`'s `SgOK.ksΩ` puts every aligned global word `kb + o` (`o < 223488`) and `VrOK.om` every ASID-table word
(`AsW kb`, offsets 772352..773376) into `Ω = H.omega`, i.e. inside a heap object, which gen 132's `HeapKsOff` (no heap
object meets `[kb, kb + 788736)`) forbade. Gen 136 restated `HeapKsOff` to the x86 `JKern.hks` / `JKern.hksIn` shape
(S1aPlace: `other` objects may lie inside the globals or the ASID table, ruling of 02:37Z, tightened 02:53Z: the
nodes stay object-free), so those three lemmas became false and were removed.

* **`ksWitH kb`**: the heap of 256-byte `other 8` objects tiling the static globals `[kb, kb + 223488)`
  (`223488 = 873·256`) and the ASID table `[kb + 772352, kb + 773376)` (`772352 = 3017·256`, `1024 = 4·256`).
* **`heapKsOff_witness`** (for a 256-aligned, non-wrapping `kb`): `HeapOK (ksWitH kb)`, `HeapKsOff (ksWitH kb) kb`,
  every aligned global word is in `(ksWitH kb).omega` (`SgOK.ksΩ` / `SCsOK.ksΩ` at `H.omega`) and every `AsW kb` word
  is (`VrOK.om` on the table words). These are the clauses of `HeapOK H ∧ BXI … H.omega … ∧ VrOK H.omega … ∧
  HeapKsOff H kb` that read both the heap's `Ω` and the block; the other clauses of `BXI` / `VrOK` do not mention
  `HeapKsOff`'s objects (dynamic `other` sets are placed off the block by explicit facts, the ruling's guardrail).

* (gen 136, ruling of 02:53Z, item 2) **`SlotKs`** (case fact, S1b's `PlaceA.slotKs`), **`KsU`** (case fact, S1b's
  `ksU`), **`TabOm`** (S1b's `hT`, derived: `tabOm_of_vrOK`); `SlotKs.mono`, `SlotKs.irqSt` (it widens
  `IrqStApart`), **`untyped.decode.slotKs`**.

Named premises: none. Case facts: S1aPlace's `HeapKsOff`; new (ruled 02:53Z): `SlotKs`, `KsU`.
-/
import Fl4ProofsA64.P1.S1aUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- **The witness heap** (module docstring): 256-byte `other 8` objects tiling the globals and the ASID table. -/
def ksWitH (kb : U64) : Heap := fun q =>
  if q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) then some (.other 8)
  else none

theorem ksWitH_eq {kb q : U64} {k : HKind} (h : ksWitH kb q = some k) :
    k = .other 8 ∧ q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) := by
  unfold ksWitH at h
  by_cases hc : q.val % 256 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376))
  · rw [if_pos hc] at h
    cases h
    exact ⟨rfl, hc⟩
  · rw [if_neg hc] at h
    cases h

theorem ksWitH_omega {kb b : U64} (hb8 : b.val % 8 = 0) (h1 : kb.val ≤ b.val)
    (h2 : b.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376)) (h256 : kb.val % 256 = 0) :
    b ∈ (ksWitH kb).omega := by
  have hbb : b.val < 2 ^ 64 := by have := b.hBounds; simpa [U64.size_def, U64.numBits] using this
  let p : U64 := ⟨BitVec.ofNat 64 (b.val / 256 * 256)⟩
  have hp : p.val = b.val / 256 * 256 := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have e8 : (2 : Nat) ^ 8 = 256 := by norm_num
  refine ⟨hb8, p, .other 8, ?_, Or.inr (Or.inr (Or.inl ⟨8, rfl⟩)), ?_⟩
  · unfold ksWitH
    rw [if_pos (by rw [hp]; omega)]
  · unfold InObj
    simp only [HKind.bits, e8]
    rw [hp]; omega

/-- **Non-vacuity of the restated `HeapKsOff`** (module docstring). -/
theorem heapKsOff_witness (kb : U64) (h256 : kb.val % 256 = 0) (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    HeapOK (ksWitH kb) ∧ HeapKsOff (ksWitH kb) kb ∧
      (∀ o : U64, o.val < 223488 → o.val % 8 = 0 → wa kb o ∈ (ksWitH kb).omega) ∧
      (∀ b, AsW kb b → b ∈ (ksWitH kb).omega) := by
  have e8 : (2 : Nat) ^ 8 = 256 := by norm_num
  refine ⟨⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_, fun q k q' k' hq hq' hne => ?_⟩,
    ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩, fun o ho h8 => ?_, fun b hb => ?_⟩
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, -⟩ := ksWitH_eq hq
    simp only [HKind.bits]; omega
  · cases (ksWitH_eq hq).1
  · obtain ⟨rfl, h⟩ := ksWitH_eq hq
    obtain ⟨rfl, h'⟩ := ksWitH_eq hq'
    have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    simp only [HKind.bits, e8]; omega
  · obtain ⟨rfl, -⟩ := ksWitH_eq hq
    exact absurd rfl (hk 8)
  · obtain ⟨e, h⟩ := ksWitH_eq hq
    cases e
    rw [e8]
    rcases h.2.2 with g | g
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g.1, by omega⟩))
  · have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ksWitH_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h256
  · obtain ⟨o, h1, h2, h8, rfl⟩ := hb
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ksWitH_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h256


/-! ## (gen 136, ruling of 02:53Z, item 2) The block placement facts S1b's `PlaceA` reads besides `HeapKsOff` -/

/-- **[case fact, ruled 02:53Z] `SlotKs`** (S1b's `PlaceA.slotKs` [J], exact shape): no `OS` slot meets the globals
below the IRQ node `[kb, kb + 43232)` (`ks::IRQ_NODE` = 43232) or the ASID table `[kb + 772352, kb + 773376)`; a
widening of QueueSlotTyIrq's `IrqStApart` (`SlotKs.irqSt`). Kept by every arm whose slot set after is a subset of
the one before (`SlotKs.mono`): deletion and IPC (same `OS`), MakePool (`OffR`), `untyped::decode`
(`untyped.decode.slotKs`, MdbLiveU's `UtEnd.os`). Boot: owed. -/
def SlotKs (OS : Set U64) (kb : U64) : Prop :=
  ∀ x ∈ OS, (x.val + 32 ≤ kb.val ∨ kb.val + 43232 ≤ x.val) ∧ (x.val + 32 ≤ kb.val + 772352 ∨ kb.val + 773376 ≤ x.val)

/-- **[case fact, ruled 02:53Z] `KsU`** (S1b's `ksU`): the ghost user-frame words `Ub` are off the kernel-state
block. Not derivable: `UbFr` / `FrameOK` put a `Ub` word in a frame cap's object, and `SysL.fo` (`FrOff`) keeps
frame objects off the globals and the nodes of `Cs` only. It reads only `Ub` and the block base, fixed by every
P1 arm (`Ub` is a ghost parameter of the records): kept everywhere. Boot: owed. -/
def KsU (Ub : Set U64) (kb : U64) : Prop := ∀ b ∈ Ub, b.val < kb.val ∨ kb.val + 788736 ≤ b.val

/-- **`TabOm`** (S1b's `hT`): every ASID-table word is a word of the heap's `Ω` (a static `other` object, as
`BXI`'s `SgOK.ksΩ` for the globals). Derived, not a case fact: `VrOK.om` at `Ω = H.omega` (`tabOm_of_vrOK`), which
the decode's / `DelIn`'s records carry. -/
def TabOm (H : Heap) (kb : U64) : Prop := ∀ b, AsW kb b → b ∈ H.omega

theorem tabOm_of_vrOK {Sg Scs OS Vc Ub Pt : Set U64} {Z : U64 → Nat} {kb : U64}
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub kb Pt) : TabOm H kb :=
  fun b h => hvr.om b (Or.inr h)

theorem SlotKs.mono {OS OS' : Set U64} {kb : U64} (h : SlotKs OS kb) (hs : ∀ x ∈ OS', x ∈ OS) : SlotKs OS' kb :=
  fun x hx => h x (hs x hx)

/-- `SlotKs` gives `IrqStApart` (offsets 224 … 43232). -/
theorem SlotKs.irqSt {OS : Set U64} {kb : U64} (h : SlotKs OS kb) (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    IrqStApart OS kb := by
  intro o h1 h2 y hy
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  rw [hv]
  rcases (h y hy).1 with g | g <;> omega

section top
variable {A : Type _} {ar : machine.Arch A} {Cs Rp Nt OS : Set U64}

/-- **`untyped::decode` keeps `SlotKs`**: the slot set after is a subset of the one before (`UtEnd.os`). -/
theorem untyped.decode.slotKs (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        (SlotKs OS (L.ksb s0) → SlotKs OS' (L.ksb s0)) ⦄ :=
  untyped.decode.sysLI hA D P B hcap hfm a lbl len buf (fun _ OS' _ => SlotKs OS (L.ksb s0) → SlotKs OS' (L.ksb s0))
    id fun _ _ _ _ _ _ _ _ _ _ _ _ _ U h => h.mono U.os

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
