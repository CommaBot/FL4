/-
P1 (aarch64, A64-P1 completion, stage 2, D5; Architect rulings 04:32Z / 04:36Z): **the deletion inputs `DelIn` at the
boot witness `w1`, and the kernel-table bundle at its extension without conditions**.

* **`w1_dcan`**, **`w1_wuApart`**, **`w1_ub`** (the user words are `other`-object words), **`w1_frUb`** (every root frame
  cap's page is user words: `FrPg` pages lie in `w1Ub`), **`w1_delS`**.
* **`w1_hiDelR`**: the guarded VSpace witness at `w1`'s own heap and `w1Pt` (the pool set: the root pool, S1aVsUnmB's
  `w1_tab`; the stage-1 typing from BootW1Items's `w1_column`, the stage-2 typing from `w1K_s1aR2`).
* **`w1_delIn`**: `DelIn` at `w1` with `K := S2Q`, `Ty := VsTyR ∧ S2TyR` (S1aHiDelR's `finKT_s2R`, `tyk_s2R`).
* **`w1K_bundleU`**: S1aBootK's `w1K_bundleOf` at `w1_symL` and `w1_delIn`: the bundle at the kernel-table extension
  from [P] premises only.

Named premises: [P] `P0.ArchTotal`, `ArchPlat`, `BootCanon`.
-/
import Fl4ProofsA64.P1.S1aBootDel0
import Fl4ProofsA64.P1.S1aCBootSym
import Fl4ProofsA64.P1.S1aBootV
import Fl4ProofsA64.P1.S1aBootK
import Fl4ProofsA64.P1.S1aVsUnmB

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **Every `OS` slot of `w1` is canonical.** -/
theorem w1_dcan (Q : BootCanon kb ib nc) : DCan (w1OS kb ib nc) := fun y hy =>
  canon_of_ge y (by
    have := Q.kbB; have := Q.ibB; have := P.kbR; have := P.ibR
    have := layout.PPTR_BASE.val_eq
    rcases w1OS_val P hy with ⟨t, c, i, -, -, et, -, -, ey⟩ | ⟨i, -, -, ey⟩ | ⟨i, -, ey⟩ | ⟨j, -, -, ey⟩ <;> omega)

/-- **The `WORK_UNITS` word is off every slot of `w1`.** -/
theorem w1_wuApart : WuApart (w1OS kb ib nc) kb := by
  intro y hy ⟨g1, g2⟩
  have hk := P.w0.kbw
  have hA := P.w0.apart
  have := P.kbR
  have := P.ibR
  have hv := wu_val hk
  rcases w1OS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ey⟩ | ⟨i, hi, -, ey⟩ | ⟨i, hi, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega

/-- **The user words of `w1` are `other`-object words.** -/
theorem w1_ub : ∀ b ∈ w1Ub, b ∈ (w1H kb ib nc).omega := fun b hb => by
  obtain ⟨q, z, hq, h1, h2⟩ := UbFr.inOther (w1_frameOK P (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64))
    (w1_ubFr P) b hb
  exact ⟨hb.1, q, .other z, hq, Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)), h1, by simpa [HKind.bits] using h2⟩

/-- **Every root frame cap's page is user words.** -/
theorem w1_frUb : FrUb bst w1Ub (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) := by
  intro y hy ptr size rights x1 x2 x3 x4 hc bits hb b hal h1 h2
  obtain ⟨rfl, hF⟩ := (w1_rootCap P hy).fr _ _ _ _ _ _ _ _ hc
  rw [small_bits hb, bw_two12] at h2
  refine ⟨hal, ?_⟩
  unfold FrPg at hF
  rcases hF with ⟨f1, f2, f3⟩ | e | e | e <;> omega

/-- **`DelS` at `w1`.** -/
theorem w1_delS {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (Q : BootCanon kb ib nc) :
    DelS ar (w1H kb ib nc) (w1OS kb ib nc) (OSN (w1OS kb ib nc) kb) ∅ w1Ub w1Pt kb :=
  ⟨hA, w1H_ok P, w1_osOK P, w1_scApart P,
    ((w1_items P (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64)).columnV (w1H_ok P) (w1_frameOK P)
      (w1_sysL P).fo (fun b hb => hb.1) P.w0.kbw).1,
    fun _ hy => hy.1, fun y hy => w1_dcan P Q y hy.1, w1_ub P,
    w1_vrOK P, w1_wuApart P, w1_irqOK fun _ hy => hy.2, w1_irqStApart P⟩

/-- The root pool is the one active pool of `w1`. -/
theorem w1_poolW {p : U64} (hp : p ∈ PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) : p ∈ w1Pt := by
  obtain ⟨_, o, h1, h2, h8, hm, hn⟩ := hp
  have e : p = bwv PLb := hm.symm.trans (w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ (fun hz => hn (hm.symm.trans hz)))
  subst e
  exact Or.inr (Or.inl vPL)

/-- **The guarded VSpace witness at `w1`'s own heap** (module docstring). -/
theorem w1_hiDelR (Re bits : U64 → Nat) (n : U64) :
    HiDelTyR bst w1Pt (w1OS kb ib nc) (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) w1Tb ∅ ∅ w1Lv Re bits n
      (w1S kb ib nc r now mt sl uw) := by
  have R := (w1K_s1aR2 P Re bits n (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)).1.activePools
  have h2 := R.core.stage2
  rw [PoolSet.idem] at h2
  refine ⟨fun p hp => w1_poolW P hp, fun p hp => ?_, ?_, ?_, ?_, fun x hx => ?_,
    (w1_column P ∅ (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)).1.2.2.2.2.1.toR, h2⟩
  · rcases hp with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  · rintro q ⟨p, hp, -⟩
    exact hp.elim
  · exact ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim,
      fun _ h => h.elim⟩
  · exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ h => h.elim⟩
  · rw [← R.highRoots] at hx
    exact hx

set_option maxHeartbeats 4000000 in
/-- **`DelIn` at `w1`** (module docstring). -/
theorem w1_delIn {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits : U64 → Nat) :
    DelIn bst ar (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub w1Pt S2Q
      (fun q => VsTyR bst kb (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ w1Tb w1Lv q ∧
        S2TyR bst hPl.ipa (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ ∅ Re bits q)
      (w1S kb ib nc r now mt sl uw) :=
  have W := w1_hiDelR P Re bits hPl.ipa (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
  { del := w1_delS P hA Q
    fin := finKT_s2R hA hPl (w1_vrOK P) W.pools W.tables W.granules W.high W.stage2
    tyk := tyk_s2R W.pools W.tables W.granules W.high W.stage2
    kl := fun _ hc => s2q_noLive hc
    kv := fun _ hc => s2q_noVcpu hc
    s2 := fun _ h => h
    ts := w1_tcbSlots P
    vty := ((w1_items P).columnV (w1H_ok P) (w1_frameOK P) (w1_sysL P).fo (fun b hb => hb.1) P.w0.kbw).2
    ty := W.ty
    irq := w1_irqN P
    vcc := VcCap.bootG (w1_caps P)
    fu := w1_frUb P }

/-- **The kernel-table bundle at `w1`'s extension, unconditional** (module docstring). -/
theorem w1K_bundleU {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Q : BootCanon kb ib nc) (Re bits : U64 → Nat) :
    KtBundle bst ar (KtH (w1H kb ib nc) {bwv KTb}) (bootCs nc) (w1OS kb ib nc) ∅ w1Ub (w1Pt ∪ {bwv KTb}) S2Q
      (fun q => VsTyR bst kb (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ w1Tb w1Lv q ∧
        S2TyR bst hPl.ipa (PoolSet bst Set.univ (w1S kb ib nc r now mt sl uw)) ∅ ∅ Re bits q)
      ib.val (ib.val + nc * 8192) (w1S kb ib nc r now mt sl uw) :=
  w1K_bundleOf P (w1_symL P) (w1_delIn P hA hPl Q Re bits)

end

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
