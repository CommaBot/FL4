/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect G4 and ruling of 2026-12-03 00:33Z): **the concrete J5 slot**, the
P1-MDB part of `P3/Stage3A`'s unified record.

* **`J5A`**: the record's CDT ghost `Z.G` (`chains`, `par`) with A64 P1's `MdbInvA`, `IrqRunA` and `HandlersActiveA`
  (`P1/MdbInvA`, `P1/MdbIrqInvA`), and the finality facts of `P3/CnodeFinalA`'s `FinStA` that the record lacked (ledger
  "Untyped closure A"): every slot of the typed heap is an `OS` slot (`FinStA.sub`), and an `OS` word that is no
  typed slot is a null cap (`FinStA.nul`).
* **Boot**: `w0_J5A` (empty chains) and `w1_J5A` (A64 P1's `w0_*` / `w1_*` witnesses of `P1/MdbBootInvA`, and the slot
  sets of `P3/JBootW0A` / `JBootW1A`).

R1 (Architect 01:46Z): `w1ZA.G.par := w1Par` (A64 P1's true post-boot parent map; `MdbInvA` / `ParentAdjA` hold at `w1` only for it)
and the spec boot state `w1SA` has the matching CDT (`w1CdtA`: the root TCB's CNode, VSpace and buffer caps are children
of root CNode slots 2, 3, 10), as l4v's `init_cdt`.

New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P3.Stage3KtA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P1.MdbBootInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **J5, concrete** (module docstring). -/
def J5A : JSlotA S := fun Z H OS s σ m =>
  (Fl4ProofsA64.P1.W7.R.ST.MdbInvA st Z.G.chains Z.G.par s ∧
    Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s ∧ Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA st Z.G.chains s) ∧
  (∀ y, IsSlotA Z.th y → y ∈ OS) ∧ (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)

end

section boot
open Fl4ProofsA64.P1.W7.R.ST.BootWit
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **J5 at `w0`**. -/
theorem w0_J5A (P : BootLay kb ib nc) (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J5A bst (bootZA kb ib nc) (bootH kb ib nc) (bootOS kb ib nc) (bootS kb ib nc r now mt) σ m := by
  have eq := Set.ext_iff.1 (bootOS_eq hL hK)
  exact ⟨⟨w0_mdbInvA P, w0_irqRunA P, w0_handlersActiveA P⟩, fun y hy => (eq y).1 hy,
    fun y hy hn => absurd ((eq y).2 hy) hn⟩

/-- **J5 at `w1`**. -/
theorem w1_J5A (P : BootLay1 kb ib nc) (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J5A bst (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) σ m := by
  have eq := Set.ext_iff.1 (w1OS_eqA hL hK P)
  exact ⟨⟨w1_mdbInvA P, w1_irqRunA P, w1_handlersActiveA P⟩, fun y hy => (eq y).1 hy,
    fun y hy hn => absurd ((eq y).2 hy) hn⟩

end boot

section conc
open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Endp
local notation "KB" => (18446603337294938112#u64 : U64)
local notation "IB" => (18446603338368679936#u64 : U64)

private theorem bootConstsA : BootLayA IB 128 ∧ BootKsA KB IB 128 := by
  have hi : (IB : U64).val = 18446603338368679936 := by simp
  have hk : (KB : U64).val = 18446603337294938112 := by simp
  have hsc : 18446603336221208576 < (IB : U64).val ∨ (IB : U64).val + 128 * 8192 ≤ 18446603336221208576 :=
    Or.inl (by rw [hi]; omega)
  have hsk : 18446603336221208576 < (KB : U64).val ∨ (KB : U64).val + 788736 ≤ 18446603336221208576 :=
    Or.inl (by rw [hk]; omega)
  exact ⟨bootLayA_of bootLayC_ex hsc, bootKsA_of bootLayC_ex hsk⟩

/-- **The `w0` entry record with J5 and J7 concrete.** -/
theorem boot_stage3_conc {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) (hKT : NoKtDescA ar) {a : A}
    (r now mt : U64) (Lv : U64 → Nat) (n : U64)
    (hAR : AR a bootHwA) (hnc : 128 ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ 128) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    JStage3EntryA bst AR (bootZA KB IB 128) (bootH KB IB 128) (bootOS KB IB 128) ∅ (bootH KB IB 128).scs ∅ ∅ Lv
      (IB : U64).val ((IB : U64).val + 128 * 8192) ∅ ∅ ∅ ∅ (fun _ => [])
      (bootSchedScCoreA IB) 128 (J5A bst) (J7A bst (J7R2A bst ar n)) (bootS KB IB 128 r now mt) a
      (bootSA KB IB 128 now mt) (bootMA IB 128) :=
  boot_stage3_ex AR r now mt Lv hAR hnc hnn hr (J5A bst) (J7A bst (J7R2A bst ar n))
    (w0_J5A bootLayC_ex bootConstsA.1 bootConstsA.2 _ _) (w0_J7A ar hKT bootLayC_ex n _ _)

/-- **The `w1` entry record with J5 and J7 concrete**, at the heap `KtH (w1H …) {kt}` and the arch `w1Ar ar` (one
kernel TTBR1 table). -/
theorem w1_stage3_conc {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64)
    (hAR : AR a bootHwA) (hnc : 128 ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ 128) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    JStage3EntryA bst AR (w1ZA KB IB 128) (KtH (w1H KB IB 128) {bwv KTb}) (w1OS KB IB 128) w1U (w1H KB IB 128).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 128 r now mt sl uw) w1Tb w1Lv
      (IB : U64).val ((IB : U64).val + 128 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA IB) 128 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (w1S KB IB 128 r now mt sl uw) a
      (w1SUA KB IB 128 now mt sl uw) (w1MA IB 128) := by
  have hi : (IB : U64).val = 18446603338368679936 := by simp
  have hk : (KB : U64).val = 18446603337294938112 := by simp
  have P : BootLay1 KB IB 128 := ⟨bootLayC_ex, by rw [hk]; norm_num, by rw [hi]; norm_num⟩
  have J := w1_stage3_ex AR (a := a) r now mt sl uw hAR hnc hnn hsl hr (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True) trivial trivial
  refine J.addKt (KtOut.noUb (w1K_out P)) (fun _ h => absurd h (Set.notMem_empty _)) (fun q hq b hb => ?_)
    (fun q hq => by
      have hq' := ktv hq
      have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      omega)
    (fun y hy p size rights mapped ept asid va h => ?_)
    (w1_J5A (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P bootConstsA.1 bootConstsA.2
      (w1SUA KB IB 128 now mt sl uw) (w1MA IB 128))
    (w1_J7A_full (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar P n (w1SUA KB IB 128 now mt sl uw)
      (w1MA IB 128))
  · have hq' := ktv hq
    obtain ⟨-, h1, h2⟩ := hb
    omega
  · exact (w1_noDevFrA P hy h).elim

end conc

end

end Fl4ProofsA64.P3
