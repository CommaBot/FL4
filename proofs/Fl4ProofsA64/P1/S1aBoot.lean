/-
P1 (aarch64, A64-S1A gen 3): **the S1a boot column** (Architect ruling 03:36Z, item 2). This module proves what
follows from A64 P1's existing boot style: the `*.empty` lemmas at null `OS` slots, MdbCapI's `CapInv.empty`,
S1aVcH's `VcH.empty`. The state facts a boot construction still has to supply are hypotheses here and are listed
in the handoff. No lemma here assumes a new invariant.

The boot hypotheses used are all of the same shape: **`hZ`**, a zeroed ASID table
(`∀ b, AsW (L.ksb s) b → L.mem s b = 0`; boot.rs zeroes the state block), and null `OS` slots, as in every
`*.empty`.

* Zeroed table: **`PoolOff.boot`**, **`PoolObj.boot`**, **`PoolNamed.boot`**, **`PoolSet.boot`** (the pool set is
  empty), and **`VsTy.boot`** (`VsTy` at `Pp = Tb = ∅`).
* Null `OS` slots: **`PoolIdx.boot`** (no `AsidPool` cap).
* At `Ub = ∅` (S1b gen 6's user convention): **`KsU.empty`**, **`UserKsOff.empty`**, **`NtOffU.empty`**.
* **`VcOK.boot`** (`Vc = Ub = ∅`) needs one more fact, `bcov`: each TCB's `sbWordA` slot is in `OS`.
* **`VcTy.boot`** needs each TCB's bound-VCPU word (3664) and `RUN_VCPU` word to be zero.
* **`KsBridge.boot`** (`Ub = ∅`) needs the boot `HeapKsOff`, `SlotKs` and `VrOK`.
* **`S1aCase.boot`** and **`placeNU_boot`** need `SlotPlaced` and `TcbSlotsOS` at the boot `OS`, which are boot
  facts, plus the zeroed table.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aPoolOff
import Fl4ProofsA64.P1.S1aTcbRt
import Fl4ProofsA64.P1.S1aKsBr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section zero
variable {s : S} (hZ : ∀ b, AsW (L.ksb s) b → L.mem s b = 0#u64)
include hZ

/-- A zeroed table's entries are `0`. -/
theorem asid_entry_zero (i : U64) : vspace.asid_table st s i = ok 0#u64 := by
  rw [vspace.asid_table.eq, hZ _ (asW_at _ i)]

/-- **Boot: `PoolOff`** at a zeroed table. -/
theorem PoolOff.boot : PoolOff st H Cs OS s := fun i => by
  rw [asid_entry_zero hZ]; exact (WP.spec_ok _).2 fun h => absurd rfl h

/-- **Boot: `PoolObj`** at a zeroed table. -/
theorem PoolObj.boot : PoolObj st H s := fun i => by
  rw [asid_entry_zero hZ]; exact (WP.spec_ok _).2 fun h => absurd rfl h

/-- **Boot: `PoolNamed`** at a zeroed table. -/
theorem PoolNamed.boot : PoolNamed st OS s := fun i => by
  rw [asid_entry_zero hZ]; exact (WP.spec_ok _).2 fun h => absurd rfl h

/-- **Boot: the pool set is empty** at a zeroed table. -/
theorem PoolSet.boot (Pp : Set U64) : ∀ p, p ∉ PoolSet st Pp s := by
  rintro p ⟨-, o, h1, h2, h8, rfl, hne⟩
  exact hne (hZ _ ⟨o, h1, h2, h8, rfl⟩)

/-- **Boot: `VsTy`** at a zeroed table, with no pools and no tables. -/
theorem VsTy.boot (Lv : U64 → Nat) : VsTy st (L.ksb s) ∅ ∅ Lv s :=
  ⟨fun o h1 h2 h8 hne => absurd (hZ _ ⟨o, h1, h2, h8, rfl⟩) hne, fun _ h => h.elim, fun _ h => h.elim⟩

/-- **Boot: `S1aCase`**: the boot slot placement (`SlotPlaced`, `TcbSlotsOS`) and a zeroed table. -/
theorem S1aCase.boot (hS : SlotPlaced H OS) (hTS : TcbSlotsOS H.tcbs OS) : S1aCase st H Cs OS s :=
  ⟨hS, hTS, PoolOff.boot hZ, PoolObj.boot hZ⟩

/-- **Boot: `PlaceNU`** over the (empty) pool set of a zeroed table. -/
theorem placeNU_boot (hS : SlotPlaced H OS) (hTS : TcbSlotsOS H.tcbs OS) (Pp : Set U64) :
    PlaceNU H OS (PoolSet st Pp s) s :=
  placeNU_of (S1aCase.boot (Cs := ∅) hZ hS hTS) Pp

end zero

/-- **Boot: `PoolIdx`** at null `OS` slots. -/
theorem PoolIdx.boot {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : PoolIdx st OS s :=
  fun y hy p b hc => by rw [h y hy] at hc; cases hc

/-- **Boot (`Ub = ∅`): `KsU`.** -/
theorem KsU.empty (kb : U64) : KsU ∅ kb := fun _ h => h.elim

/-- **Boot (`U = ∅`): `UserKsOff`.** -/
theorem UserKsOff.empty (kb : U64) : UserKsOff ∅ kb := fun _ h => h.elim

/-- **Boot (`U = ∅`): `NtOffU`.** -/
theorem NtOffU.empty (H : Heap) : NtOffU H ∅ := fun _ h => h.elim

/-- **Boot: `VcOK`** with no VCPUs and no user words; `bcov` (each TCB's `sbWordA` slot in `OS`) is the boot fact. -/
theorem VcOK.boot {T Scs : Set U64} {Z : U64 → Nat} (hb : ∀ t ∈ T, sbWordA t ∈ OS) : VcOK T Scs Z OS ∅ ∅ :=
  ⟨fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim, fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim, fun _ h => h.elim, fun _ h => h.elim, hb,
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- **Boot: `VcTy`** with no VCPUs and no user words; the boot fact is that every TCB's bound-VCPU word (3664) and
`RUN_VCPU` word are zero. -/
theorem VcTy.boot {T Ω Sg Scs : Set U64} {Z : U64 → Nat} {s : S}
    (hbnd : ∀ t ∈ T, L.mem s (wa t 3664#u64) = 0#u64) (hrun : ∀ t ∈ T, L.mem s (runVcpuA t) = 0#u64) :
    VcTy st T Cs Ω H Sg Scs Z ∅ ∅ s :=
  ⟨fun _ h => h.elim, fun t ht => Or.inl (hbnd t ht), fun t ht => Or.inl (hrun t ht), fun _ h => h.elim,
    fun t ht hne => absurd (hrun t ht) hne, fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim⟩

/-- **Boot: `KsBridge`** at `Ub = ∅` from the boot `HeapKsOff`, `SlotKs` and `VrOK` (S1aKsBr's `KsBridge.of_vrOK`). -/
theorem KsBridge.boot {Sg Scs OS' Vc Pt : Set U64} {Z : U64 → Nat} {s : S} (hks : HeapKsOff H (L.ksb s))
    (hS : SlotKs OS (L.ksb s)) (hvr : VrOK H.omega Sg Scs Z OS' Vc ∅ (L.ksb s) Pt) : KsBridge st H OS ∅ s :=
  KsBridge.of_vrOK hks hS (KsU.empty _) hvr

end ST
end R
end W7

end

end Fl4ProofsA64.P1
