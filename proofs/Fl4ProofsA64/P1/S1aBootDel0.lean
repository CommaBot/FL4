/-
P1 (aarch64, A64-P1 completion, stage 2, D5; Architect rulings 04:32Z / 04:36Z): **the deletion inputs `DelIn` at the
boot witness `w0`**.

* **[P] `BootCanon kb ib nc`** (new layout premise, beside the unchanged `BootLay` / `BootLay1`): the state block and
  the idle TCBs lie in the kernel window `[PPTR_BASE, PPTR_TOP)`. **`bootCanon_ex`**: it holds with `BootLay1` at
  concrete addresses (the combined boot premises are not vacuous).
* **`boot_dcan`** (every `OS` slot is canonical: `canon_of_ge`), **`boot_wuApart`** (the `WORK_UNITS` word is off every
  slot, as BootIrq's `boot_irqStApart`), **`boot_delS`** (`DelS` at `D := OSN OS kb`).
* **`w0_delIn`**: `DelIn` at `w0` with `K := S2Q` and `Ty := VsTyR ∧ S2TyR` (S1aHiDelR's `finKT_s2R`, `tyk_s2R`, the
  typing from S1aStepR2Boot's `w0_s1aStepEntry` witness).

Named premises: [P] `P0.ArchTotal`, `ArchPlat`, `BootCanon`.
-/
import Fl4ProofsA64.P1.S1aStepR2KBoot
import Fl4ProofsA64.P1.S1aHiDelR
import Fl4ProofsA64.P1.BootScAp
import Fl4ProofsA64.P1.S1aCReplyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

/-- **[P] The boot objects lie in the kernel window** (module docstring). -/
structure BootCanon (kb ib : U64) (nc : Nat) : Prop where
  kbB : layout.PPTR_BASE.val ≤ kb.val
  ibB : layout.PPTR_BASE.val ≤ ib.val
  kbT : kb.val + 788736 ≤ layout.PPTR_TOP.val
  ibT : ib.val + nc * 8192 ≤ layout.PPTR_TOP.val

namespace BootWit

noncomputable section

/-- **`BootCanon` holds together with `BootLay1`** at concrete kernel-window addresses (`kb = PPTR_BASE`,
`ib = PPTR_BASE + 2^20`, one core). -/
theorem bootCanon_ex :
    BootLay1 18446603336221196288#u64 18446603336222244864#u64 1 ∧
      BootCanon 18446603336221196288#u64 18446603336222244864#u64 1 := by
  have e1 : (18446603336221196288#u64 : U64).val = 18446603336221196288 := by simp
  have e2 : (18446603336222244864#u64 : U64).val = 18446603336222244864 := by simp
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try simp only [e1, e2, layout.PPTR_BASE.val_eq, layout.PPTR_TOP.val_eq])
  all_goals omega

variable {kb ib r now mt : U64} {nc : Nat}

/-- **Every `OS` slot of `w0` is canonical.** -/
theorem boot_dcan (P : BootLay kb ib nc) (Q : BootCanon kb ib nc) : DCan (bootOS kb ib nc) := fun y hy =>
  canon_of_ge y (by
    have := Q.kbB; have := Q.ibB
    rcases bootOS_val P hy with ⟨t, c, i, -, -, et, -, -, ey⟩ | ⟨j, -, -, ey⟩ <;> omega)

theorem wu_val {kb : U64} (hk : kb.val + 788736 ≤ 2 ^ 64) : (wa kb layout.ks.WORK_UNITS).val = kb.val + 40 := by
  have e : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
  rw [wadd_val (by rw [e]; omega), e]

/-- **The `WORK_UNITS` word is off every slot of `w0`.** -/
theorem boot_wuApart (P : BootLay kb ib nc) : WuApart (bootOS kb ib nc) kb := by
  intro y hy ⟨g1, g2⟩
  have hk := P.kbw
  have hA := P.apart
  have hv := wu_val hk
  rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega

/-- **`DelS` at `w0`.** -/
theorem boot_delS {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (P : BootLay kb ib nc)
    (Q : BootCanon kb ib nc) :
    DelS ar (bootH kb ib nc) (bootOS kb ib nc) (OSN (bootOS kb ib nc) kb) ∅ ∅ ∅ kb :=
  ⟨hA, bootH_ok P, boot_osOK P, boot_scApart P, VcOK.boot boot_sbW, fun _ hy => hy.1,
    fun y hy => boot_dcan P Q y hy.1, fun _ h => h.elim, boot_vrOK P, boot_wuApart P,
    boot_irqOK fun _ hy => hy.2, boot_irqStApart P⟩

theorem s2q_noVcpu {c : capability.Cap} (hc : S2Q c) : VcCapP ∅ c := fun v e => by
  subst e; simp [S2Q, PtQ, VsQ, VsCap] at hc

set_option maxHeartbeats 4000000 in
/-- **`DelIn` at `w0`** (module docstring). -/
theorem w0_delIn {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (P : BootLay kb ib nc) (Q : BootCanon kb ib nc) (Lv Re bits : U64 → Nat) :
    ∃ Pp : Set U64, DelIn bst ar (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ ∅ ∅ S2Q
      (fun q => VsTyR bst kb Pp ∅ ∅ Lv q ∧ S2TyR bst hPl.ipa Pp ∅ ∅ Re bits q) (bootS kb ib nc r now mt) := by
  obtain ⟨Pp, W0, -, -⟩ := w0_s1aStepEntry P Lv Re bits hPl.ipa (r := r) (now := now) (mt := mt)
  have W := W0.toR
  have B := bootItems P (r := r) (now := now) (mt := mt)
  exact ⟨Pp, {
    del := boot_delS hA P Q
    fin := finKT_s2R hA hPl (boot_vrOK P) W.pools W.tables W.granules W.high W.stage2
    tyk := tyk_s2R W.pools W.tables W.granules W.high W.stage2
    kl := fun _ hc => s2q_noLive hc
    kv := fun _ hc => s2q_noVcpu hc
    s2 := fun _ h => h
    ts := boot_tcbSlots
    vty := VcTy.boot (fun t ht => (B.vw t ht).1) (fun t ht => (B.vw t ht).2)
    ty := W.ty
    irq := boot_irqN P
    vcc := fun y hy v e => by rw [B.nl y hy] at e; cases e
    fu := CapInv.empty (FrUbP.null ∅) B.nl }⟩

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
