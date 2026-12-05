/-
P3 (aarch64, A64-P3 S3 gen 6, ruling 11:49Z step 3): **the entry-level relation `JEntA` at A64-Boot's idle-only
boot witness `w0`** — A64 P1's invariants (`SysInvA`) from A64-Boot gen 6's lemmas (consumed, not re-proved) beside
the joint relation of `JBootW0A` (x86 `JBoot`'s `w0` with `JAtZB.zH` / `P1Inv`).

* **`boot_sysInvA`**: `SysInvA` at `w0` for the boot heap `bootH`, the slots `bootOS kb ib nc` (A64-Boot gen 6: idle
  TCB slots and the 5376 IRQ-node slots), the cores `bootCs nc`, `U = Pp = Tb = ∅`, `Ac = H.scs`, any `Lv`, the
  idle area `[ib, ib + 8192·nc)`: `EntryInvA` from `bootH_ok`, `boot_bxi`, `boot_osOK`, `bootEpochP1` (`UserOK`,
  `ksw`) and `BootItems.column` (`VsTy`); `SysL` is A64-Boot's `boot_sysL`.
* **`boot_jEntA`**: `JEntA` at `w0` (the relation `jbootA_w0`, the TCB / SC sets `bootTA_eq` / `bootCA_eq`, the queue
  ghosts A64-Boot's `boot_sqi`); **`boot_jEntA_ex`** at the concrete layout.
* (gen 7) **`boot_slotApA`**: `SlotApA` at `w0` from A64-Boot gen 8's `P1/BootScAp` (`boot_scApart`,
  `boot_irqStApartK`, `boot_vcApart`), now `JEntA.ap` inside `boot_jEntA` (ruling 12:26Z item 1), so
  `boot_jEntA_ex` keeps only `hAR` [P]. (Gen 6's `boot_irqStApartA` is removed: Boot's `boot_irqStApartK`.)

Premises: those of `jbootA_w0` (`hAR` [P]); `hsc` / `hsk` case hypotheses closed at the concrete layout.
-/
import Fl4ProofsA64.P3.VsBootA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P1.BootSysL0
import Fl4ProofsA64.P1.BootIrq
import Fl4ProofsA64.P1.BootScAp
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

variable {kb ib r now mt : U64} {nc : Nat}

/-- **A64 P1's invariants at `w0`** (module docstring). -/
theorem boot_sysInvA (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    SysInvA bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ (bootH kb ib nc).scs ∅ ∅ Lv ib.val
      (ib.val + nc * 8192) (bootS kb ib nc r now mt) :=
  ⟨EntryInvA3.of_full ⟨bootH_ok P, boot_bxi P, boot_osOK P, (bootEpochP1 P (bootCs nc)).2.2.1,
    ((bootItems P).column (bootCs nc) ∅ Lv).2.2.2.2.1, (bootEpochP1 (r := r) (now := now) (mt := mt) P
      (bootCs nc)).2.2.2.1⟩, boot_sysL P (bootCs nc)⟩

/-- (gen 12) **The VSpace words at `w0`** (`SlotApA.vs`): with no pool, table or window, only the ASID table's words,
which lie in the kernel-state block, off the idle TCBs and their slots (`BootLay.apart`) and above the IRQ node. -/
theorem boot_vsApA (P : BootLay kb ib nc) :
    ∀ b, VsFootA (bootZA kb ib nc).Pp (bootZA kb ib nc).S1 (bootZA kb ib nc).Y
      (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) b →
      ¬ InOS (bootOS kb ib nc) b ∧ ∀ t ∈ (bootH kb ib nc).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  intro b hb
  have hk := P.kbw
  have hA := P.apart
  cases hb with
  | asid hi hh =>
    have hv : (atAF (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) hi).val =
        kb.val + 772352 + 8 * hi.val := atAF_valA (kb := kb) hk hh
    refine ⟨?_, fun t ht => ?_⟩
    · rintro ⟨y, hy, g1, g2⟩
      rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi', -, ey⟩ | ⟨j, hj, -, ey⟩ <;> omega
    · obtain ⟨c, hc, e⟩ := bootH_tcbs ht
      omega
  | pool p lo hp hl => exact absurd hp (Set.notMem_empty _)
  | pt p i hp hi => exact absurd hp (Set.notMem_empty _)
  | high y i hy hi => exact absurd hy (Set.notMem_empty _)

/-- (gen 7) **`SlotApA` at `w0`** (ruling 12:26Z item 1): A64-Boot gen 8's `P1/BootScAp` facts (`boot_scApart`,
`boot_irqStApartK`, `boot_vcApart` at `Z.V = ∅`), not re-proved. -/
theorem boot_slotApA (P : BootLay kb ib nc) :
    SlotApA (bootZA kb ib nc) (bootH kb ib nc) (bootOS kb ib nc)
      (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) :=
  ⟨boot_scApart P, boot_irqStApartK P, (boot_vcApart (kb := kb) (ib := ib) (nc := nc)).1, boot_vcApart.2,
    boot_vsApA P, fun _ hb => (extFoot_emptyE hb).elim⟩

/-- **`JEntA` at `w0`** (module docstring). -/
theorem boot_jEntA {A : Type} (AR : A → HwRootA → Prop) {a : A} (P : BootLay kb ib nc) (Lv : U64 → Nat)
    (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576) (hAR : AR a bootHwA) :
    JEntA (L := bL) AR (bootZA kb ib nc) (bootH kb ib nc) (bootOS kb ib nc) ∅ (bootH kb ib nc).scs ∅ ∅ Lv ib.val
      (ib.val + nc * 8192) (bootS kb ib nc r now mt) a (bootSA kb ib nc now mt) (bootMA ib nc) where
  sys := boot_sysInvA P Lv
  j := (jbootA_w0 AR P hsc hsk hAR).1
  tcbs := (bootTA_eq (bootLayA_of P hsc)).symm
  scs := (bootCA_eq (bootLayA_of P hsc)).symm
  sq := boot_sqi P
  ap := boot_slotApA P
  pp := rfl
  s1 := fun _ h => h
  ko := bootH_ksOff P
  ptH := fun _ h => by rcases h with h | h <;> exact absurd h (Set.notMem_empty _)
  tabInj := (boot_specVsA (kb := kb) (now := now) (mt := mt) (bootLayA_of P hsc)).tabInj
  poolOff := PoolOff.boot (boot_asZero P)
  objAlloc := by
    intro p bytes _ u hu q b i d hc
    rw [Fl4ProofsA64.P1.W7.R.ST.BootWit.boot_null P u hu] at hc
    cases hc
  idleAnchor := by
    intro u hu q b i d hc
    rw [Fl4ProofsA64.P1.W7.R.ST.BootWit.boot_null P u hu] at hc
    cases hc
  vsVc := fun _ _ ⟨v, hv, _⟩ => Set.notMem_empty v hv

/-- **`JEntA` at A64-Boot's concrete witness** (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores), with `SInvXA`. -/
theorem boot_jEntA_ex {A : Type} (AR : A → HwRootA → Prop) {a : A} (Lv : U64 → Nat) (hAR : AR a bootHwA) :
    JEntA (L := bL) AR (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bootH 18446603337294938112#u64 18446603338368679936#u64 128)
      (bootOS 18446603337294938112#u64 18446603338368679936#u64 128) ∅ (bootH 18446603337294938112#u64 18446603338368679936#u64 128).scs ∅ ∅ Lv
      (18446603338368679936#u64 : U64).val ((18446603338368679936#u64 : U64).val + 128 * 8192)
      (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt) a (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt)
      (bootMA 18446603338368679936#u64 128) ∧
    SInvXA (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128) 128 := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  exact ⟨boot_jEntA AR bootLayC_ex Lv (Or.inl (by rw [hi]; omega)) (Or.inl (by rw [hk]; omega)) hAR,
    (jbootA_w0_ex (r := r) (mt := mt) AR hAR).2⟩

end

end Fl4ProofsA64.P3
