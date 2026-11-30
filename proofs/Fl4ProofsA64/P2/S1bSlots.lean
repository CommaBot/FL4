/-
# P2 (AArch64, A64-P3 gen 3, stage S1b): the slots' layout records from `EntryInvA ∧ PlaceA`

`layoutA` (`P2/S1bLay.lean`) plugged into the A64 E2E top on this base (`E2E.serializable_e2e`, whose `Fl4Step.ser`
and boot premises ask `RegionOK` / `UserOK` of the layout) and into each local path's layout record:

* **`serLay_of_P1`**: `RegionOK` ∧ `UserOK` of `layoutA` (the layout half of `Fl4Step.ser` [J] at a serial exit, and
  `serializable_e2e`'s `hK0` / `hU0` at boot), from `EntryInvA ∧ PlaceA` at that state;
* **`irqEnt_of_P1`**: the timer interrupt's whole entry record `IrqEnt` at `layoutA` and `Ω = OmegaA`
  (`P2/S1bOmega.lean`), given its two non-layout facts `rv` (J2) and `aff` (J5);
* **`stEnt_of_P1`**: `TCB_SetTimer`'s `StEnt` at `layoutA`, given its entry facts `pre`, `aff` (J5) and the target;
* **`vmLay_of_P1`**: the layout fields of the VM-fault path's `VmPre` (`lay`, `kb`, `nc`, `hT`, `hSc`, `hEp`, `hRp`);
* **`slLay_of_P1`**: `sl_localPathG`'s layout premises (`hK`, `hX`, `hU`, `hSe`, `hUu`) at `layoutA6`, and
  **`sl_localPathA`**: `sl_localPathG` with them supplied (its path-specific premises unchanged).

The serial step's ghost maps (`E2E.Maps K' s'`: `own` / `cls` / `ko` of the configuration) are set by the serial
glue, not FL4 memory, and the remaining entry facts (`rv`, `aff`, `pre`, the paths' `Pre`s) are S1a (J2 / J5).
The syscall slot sits at `layoutA6`, the others at `layoutA` (`P2/S1bIrq.lean`'s `regionOKX_not_irqLay`: one
layout for both needs `RegionOKX` at the 224 bound).
-/
import Fl4ProofsA64.P2.S1bIrq
import Fl4ProofsA64.P2.S1bOmega
import Fl4ProofsA64.P2.FootTimerIrqObl
import Fl4ProofsA64.P2.ProgGenSyLP
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout RegionOK)
open Fl4ProofsA64.P2.PathObl (RegionOKX VmLayA SlSets)
open Fl4ProofsA64.P2 (StEnt StPre IrqEnt)

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-- **The layout half of `Fl4Step.ser` / the boot premises** [J] (J4) discharged at `layoutA`. -/
theorem serLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    RegionOK (layoutA H (L.ksb s) n OS U) ∧ Fl4ProofsA64.P2.E2E.UserOK (layoutA H (L.ksb s) n OS U) :=
  ⟨regionOK_of_P1 E P hcs hn fun _ h => h, userOK_of_P1 E P hcs hn fun _ h => h⟩

/-- **The timer interrupt's entry record** at `layoutA`, `Ω = OmegaA`: `inv`, `lay`, `ly`, `asid`, `nth` discharged;
`rv` (J2) and `aff` (J5) are the hypotheses. -/
theorem irqEnt_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {irq : U64}
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64)
    (haff : ∀ t ∈ H.tcbs, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t)) :
    IrqEnt (layoutA H (L.ksb s) n OS U) st H.tcbs Cs (OmegaA H (L.ksb s)) H H.frame H.replies H.scs H.ntfns
      H.scBits Ac irq s :=
  ⟨bxiA_of_P1 E P hcs hn, stLay_of_P1 E P hcs hn fun _ h => h, irqLay_of_P1 E P hcs hn hrv, asidOff_of_P1 E P,
    haff, fun _ h => h⟩

/-- **`TCB_SetTimer`'s entry record** at `layoutA` (P1's `Ω = H.omega`): `inv`, `lay` discharged; `pre`, `aff` (J5)
and the target's typing are the hypotheses. -/
theorem stEnt_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) {target : U64} (hpre : StPre st H.scs s)
    (haff : ∀ t ∈ H.tcbs, L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t))
    (htg : target ∈ H.tcbs) :
    StEnt (layoutA H (L.ksb s) n OS U) st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac
      target s :=
  ⟨E.bxi, stLay_of_P1 E P hcs hn fun _ h => h, hpre, haff, htg⟩

/-- **The layout fields of the VM-fault path's `VmPre`** at `layoutA` (P1's sets): `lay`, `kb`, `nc`, `hT`, `hSc`,
`hEp`, `hRp`. -/
theorem vmLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    VmLayA (layoutA H (L.ksb s) n OS U) ∧ (layoutA H (L.ksb s) n OS U).ksb = L.ksb s ∧
      (L.cpu s).val < (layoutA H (L.ksb s) n OS U).ncores ∧
      (∀ t ∈ H.tcbs, (layoutA H (L.ksb s) n OS U).heap t = some .tcb) ∧
      (∀ c ∈ H.scs, (layoutA H (L.ksb s) n OS U).heap c = some (.sc (H.scBits c))) ∧
      (∀ p, H p = some .ep → (layoutA H (L.ksb s) n OS U).heap p = some .ep) ∧
      (∀ r ∈ H.replies, (layoutA H (L.ksb s) n OS U).heap r = some .reply) :=
  ⟨vmLayA_of_P1 E P hcs hn, rfl, (hcs _).1 E.sq.choose_spec.choose_spec.cur, fun _ h => h,
    fun c ⟨z, hz⟩ => by show H c = _; rw [Heap.scBits_eq hz]; exact hz, fun _ h => h, fun _ h => h⟩

/-- **`sl_localPathG`'s layout premises** at `layoutA6` (`hK`, `hX`, `hU`, `hSe`, `hUu`). -/
theorem slLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) :
    RegionOK (layoutA6 H (L.ksb s) n OS U) ∧ RegionOKX (layoutA6 H (L.ksb s) n OS U) ∧
      Fl4ProofsA64.P2.E2E.UserOK (layoutA6 H (L.ksb s) n OS U) ∧
      SlSets (layoutA6 H (L.ksb s) n OS U) H.tcbs H.replies H.scs H.ntfns H H.scBits ∧
      (∀ b ∈ U, b ∈ (layoutA6 H (L.ksb s) n OS U).user) :=
  ⟨regionOK_of_P1 E P hcs hn slots6_sub, regionOKX_of_P1 E P hcs hn, userOK_of_P1 E P hcs hn slots6_sub,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {s0 : S} {n : Nat}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {k : I64} {found : U64 × U64} {Ω Sg : Set U64}

open Fl4ProofsA64.P2.PathObl in
/-- **The syscall local path at the bridge layout** (`sl_localPathG` with its layout premises from
`EntryInvA ∧ PlaceA` at `s0`, `slLay_of_P1`); the path premises (`hPE`, `hEj`, `hHj`, `hAk`, `huf`, `hro`) as in
`sl_localPathG`. -/
noncomputable def sl_localPathA (ar : machine.Arch A) (hSt : P0.StoreTotal st) (hA : P0.ArchTotal ar)
    (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s0) (Pl : PlaceA st H OS U Pp s0)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (hm : Fl4ProofsA64.P2.E2E.MasksWr st) (a0 : A)
    {P : S → Prop}
    (hPE : ∀ s, P s → SlPreB (st := st) ar (layoutA6 H (L.ksb s0) n OS U) Locks m0 k found H.tcbs Cs Ω U Sg
      H.replies H.scs H.ntfns Ac H H.scBits s)
    (hEj : ∀ s, P s → SlEntJ (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks found s)
    (hHj : ∀ s, P s → SlHereJ (st := st) (layoutA6 H (L.ksb s0) n OS U) H.scBits H.scs found s)
    (hAk : ∀ s, P s → SlAccK (st := st) ar (layoutA6 H (L.ksb s0) n OS U) Locks found s)
    (huf : ∀ s b v, P s → b ∈ (layoutA6 H (L.ksb s0) n OS U).user → Aligned b →
      P (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        SlRS (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks (L.wr s b v) =
          SlRS (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks s ∧
        SlWS (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks (L.wr s b v) =
          SlWS (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks s ∧
        SlDS (L := L) (L.wr s b v) = SlDS (L := L) s)
    (hro : Fl4ProofsA64.P2.E2E.ReadOnce st ar (R.syscall.handle_syscall_local k found)
      (OwnMap.cls (layoutA6 H (L.ksb s0) n OS U)) (OwnMap.ko (layoutA6 H (L.ksb s0) n OS U) m0)
      (· ∈ (layoutA6 H (L.ksb s0) n OS U).user) P (SlRS (st := st) (layoutA6 H (L.ksb s0) n OS U) Locks)) :
    Fl4ProofsA64.P2.E2E.LocalPath (OwnMap.own (layoutA6 H (L.ksb s0) n OS U))
      (OwnMap.cls (layoutA6 H (L.ksb s0) n OS U)) (OwnMap.ko (layoutA6 H (L.ksb s0) n OS U) m0)
      (· ∈ (layoutA6 H (L.ksb s0) n OS U).user) :=
  sl_localPathG ar hSt hA (slLay_of_P1 E Pl hcs hn).1 (slLay_of_P1 E Pl hcs hn).2.1 (slLay_of_P1 E Pl hcs hn).2.2.1
    hm (slLay_of_P1 E Pl hcs hn).2.2.2.1 (slLay_of_P1 E Pl hcs hn).2.2.2.2 a0 hPE hEj hHj hAk huf hro

end

end

end Fl4ProofsA64.P2.S1b
