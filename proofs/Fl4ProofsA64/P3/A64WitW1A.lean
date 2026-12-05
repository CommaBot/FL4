/-
P3 (aarch64, A64-P3 non-vacuity witness, part 0): **`w1` on a one-node platform.**

A64-Boot's `w1` at `nc = 1` (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`): the layout facts (`lay1`, `layA`,
`layK`, `canon1`) and **`w1_stage3_one`**, the `nc = 1` instance of `w1_stage3` (`P3/Stage3BootA`) with J5 / J7
concrete, at the heap `KtH (w1H …) {kt}` and the arch `w1Ar ar` (as `w1_stage3_conc` at 128 nodes).

Named premise: [S] `numNodes = 1` (`fl4A64Platform` is opaque). Other hypotheses: `AR a bootHwA`, `sl ≥ MIN_BUDGET`.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3BootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section

/-- The kernel-state block. -/
scoped notation "KBn" => (18446603337294938112 : Nat)
/-- The idle area. -/
scoped notation "IBn" => (18446603338368679936 : Nat)
scoped notation "KB" => (18446603337294938112#u64 : U64)
scoped notation "IB" => (18446603338368679936#u64 : U64)

theorem kbv : (KB : U64).val = KBn := by simp
theorem ibv : (IB : U64).val = IBn := by simp

theorem lay0 : BootLay KB IB 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [kbv, ibv]) <;> omega

theorem lay1 : BootLay1 KB IB 1 := ⟨lay0, by rw [kbv]; norm_num, by rw [ibv]; norm_num⟩

theorem hsc1 : 18446603336221208576 < (IB : U64).val ∨ (IB : U64).val + 1 * 8192 ≤ 18446603336221208576 :=
  Or.inl (by rw [ibv]; omega)

theorem hsk1 : 18446603336221208576 < (KB : U64).val ∨ (KB : U64).val + 788736 ≤ 18446603336221208576 :=
  Or.inl (by rw [kbv]; omega)

theorem layA : BootLayA IB 1 := bootLayA_of lay0 hsc1

theorem layK : BootKsA KB IB 1 := bootKsA_of lay0 hsk1

theorem canon1 : BootCanon KB IB 1 ∧ (KB : U64).val + 788736 ≤ layout.PPTR_BASE.val + 2 ^ 44 ∧
    (IB : U64).val + 1 * 8192 ≤ layout.PPTR_BASE.val + 2 ^ 44 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals (try simp only [kbv, ibv, layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq])
  all_goals (try norm_num)
  all_goals (try omega)

/-- **The `w1` entry record on a one-node platform, with J5 and J7 concrete** (module docstring). -/
theorem w1_stage3_one {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    JStage3EntryA bst AR (w1ZA KB IB 1) (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw) w1Tb w1Lv
      (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (w1S KB IB 1 r now mt sl uw) a
      (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1) := by
  have J := w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1 canon1.2.2 hsc1 hsk1 AR (a := a)
    r now mt sl uw hAR (le_of_eq h1.symm) (le_of_eq h1) hsl hr (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True) trivial trivial
  refine J.addKt (KtOut.noUb (w1K_out lay1)) (fun _ h => absurd h (Set.notMem_empty _)) (fun q hq b hb => ?_)
    (fun q hq => by
      have hq' := ktv hq
      have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      omega)
    (fun y hy p size rights mapped ept asid va h => ?_)
    (w1_J5A (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 layA layK
      (w1SUA KB IB 1 now mt sl uw) (w1MA IB 1))
    (w1_J7A_full (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar lay1 n (w1SUA KB IB 1 now mt sl uw)
      (w1MA IB 1))
  · have hq' := ktv hq
    obtain ⟨-, h1, h2⟩ := hb
    omega
  · exact (w1_noDevFrA lay1 hy h).elim

end

end Fl4ProofsA64.P3.Wit
