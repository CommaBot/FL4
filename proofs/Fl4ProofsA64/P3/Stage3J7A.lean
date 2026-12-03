/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect G4 and ruling of 2026-12-03 00:33Z): **the concrete J7 slot**, the
S1a inputs of `P3/Stage3A`'s unified record.

* **`J7A R`**: at some page-table pages `Pt` and user words `Ub`: A64 P1's `VrOK` (VCPUs `Z.V`), `PoolNamed`,
  `S1aArmCol`, `S1aCapCol`, `VcCap`, `DevFrAl`, `HiCap511`; and, for the scheduler frames:
  * [J] the VSpace link: every page `SchedPageA` names (`Z`'s pools, tables, windows, Stage-2 pages, and the tables of
    the `PageTable` / `Pml4` caps; merge of Design 1A, executor 16: the two pages of an unassigned Stage-2 root's
    `Ept` cap and the private L1 page of an unassigned `HighVSpace` cap, for `UnmPtSpecA.s2` / `.hv`) is in `Pt`, so `VrOK.ks` / `.sc` / `.os` apply to its words;
  * [J] `schedApart`: the VCPU words are off the kernel-state globals `[0, 223488)`. `VrOK` and `VcH` do not give it;
    its producer is A64 P1's `VcTy.ks`.
  `R Pt` is the remaining part: **`J7R2A`**, `S1aR2` with `S1aKtUt`.
* **Boot**: `w0_J7A` proves the whole of `J7A (J7R2A n)`. `w1_J7A` proves it from `R w1Pt`, and
  `w1_J7A_full` supplies that part with A64 P1's `w1_s1aR2Plain` (`S1aR2` at the record's heap, no kernel table).

New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3BootA
import Fl4ProofsA64.P1.S1aStepR2Boot
import Fl4ProofsA64.P1.S1aBootW1
import Fl4ProofsA64.P1.BootW1Items
import Fl4ProofsA64.P1.BootMdb1
import Fl4ProofsA64.P1.S1aVsUnmB
import Fl4ProofsA64.P1.S1aKTab
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The `S1aR2` / `S1aKtUt` / `KTab` part of J7** at the page-table pages `Pt`, the platform's address width `n` and
the machine arch `ar` (Architect 14:07Z): `KTab ar Kt Lv` is A64 P1's [P] fact that the kernel TTBR1 level-0 table
descriptors name tables of `Kt`. -/
def J7R2A {A : Type} (ar : machine.Arch A) (n : U64) (Pt : Set U64) : JSlotA S := fun _ H OS s _ _ =>
  ∃ (Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat),
    S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s ∧ S1aKtUt st OS Kt s ∧ KTab ar Kt Lv

/-- **The boot-arch condition of the boot witnesses** (`KTab.empty`'s hypothesis): no kernel TTBR1 level-0 entry is a
table descriptor. A hypothesis of the `w0` / `w1` witnesses, to be discharged unconditionally by the `S1aBootK`
`w1H + kt` move (pre-PR gate). It speaks of the machine arch `ar` only, independently of `hAR : AR a bootHwA`
(`AR` relates the abstract arch state `a`). -/
def NoKtDescA {A : Type} (ar : machine.Arch A) : Prop :=
  ∀ (a : A) (i e : U64), i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok e → (e &&& 3#u64) ≠ 3#u64

/-- An arch whose kernel TTBR1 entries are all zero. -/
def noKtAr {A : Type} (ar : machine.Arch A) : machine.Arch A :=
  { ar with kernel_ttbr1_entry := fun _ _ _ => ok 0#u64 }

/-- **Satisfiability of the boot-arch condition**: `noKtAr ar` has `NoKtDescA` and `KTab` at `Kt = ∅` (at every level
function), so the hypothesis is not `False`, and it is independent of any `AR` / `hAR`. -/
theorem noKtDescA_noKtAr {A : Type} (ar : machine.Arch A) : NoKtDescA (noKtAr ar) := fun a i e _ he h3 => by
  have h0 : (0#u64 : U64) = e := okinj he
  rw [← h0] at h3
  exact absurd h3 and3z

theorem ktab_noKtAr {A : Type} (ar : machine.Arch A) (KLv : U64 → Nat) : KTab (noKtAr ar) ∅ KLv :=
  KTab.empty KLv (noKtDescA_noKtAr ar)

/-- A word of a Stage-2 root's upper page (merge of Design 1A: `UnmS2RootA` across the scheduler frames). -/
theorem peAF_hiA (p i : U64) (h1 : 512 ≤ i.val) (h2 : i.val < 1024) :
    ∃ j : U64, j.val < 512 ∧ peAF p i = peAF (wa p 4096#u64) j := by
  have hj : (⟨BitVec.ofNat 64 (i.val - 512)⟩ : U64).val = i.val - 512 := by
    show (BitVec.ofNat 64 (i.val - 512)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨BitVec.ofNat 64 (i.val - 512)⟩, by rw [hj]; omega, ?_⟩
  apply UScalar.eq_of_val_eq
  unfold peAF
  have e8 : (8#u64 : U64).val = 8 := rfl
  have e4 : (4096#u64 : U64).val = 4096 := rfl
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hj,
    e8, e4]
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    first | rfl | decide | (simp [U64.size_def, U64.numBits]; done) |
      (simp [UScalar.size, UScalarTy.numBits, U64.numBits]; done) | (simp [U64.size, U64.numBits]; done)
  simp only [hs]
  omega

/-- **J7, concrete** (module docstring). -/
def J7A (R : Set U64 → JSlotA S) : JSlotA S := fun Z H OS s σ m =>
  ∃ Pt Ub : Set U64,
    VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt ∧ PoolNamed st OS s ∧
    S1aArmCol st H Z.Cs OS Z.V Ub s ∧ S1aCapCol st H OS Ub s ∧ VcCap st Z.V OS s ∧ DevFrAl st OS s ∧
    HiCap511 st OS s ∧ (∀ p, SchedPageA st Z OS s p → p ∈ Pt) ∧
    (∀ b, VcW Z.V b → ∀ o : U64, o.val < 223488 → wa (L.ksb s) o ≠ b) ∧ R Pt Z H OS s σ m

end

private theorem w1Pt_vsA : bwv VSb ∈ w1Pt := Or.inl (bwv_val (by norm_num))

set_option maxHeartbeats 4000000 in
/-- Every `Pml4` cap of a `w1` root CNode slot names the root table. -/
private theorem capOf_pml4A (nc i : Nat) : ∀ p m a, capOf nc i = .Pml4 p m a → p ∈ w1Pt := by
  capsplit (refine fun p m a h => ?_ <;> first
    | (cases h; done)
    | (cases h; exact w1Pt_vsA))

set_option maxHeartbeats 4000000 in
/-- No `w1` root CNode slot holds a Stage-2 root cap. -/
private theorem capOf_eptA (nc i : Nat) : ∀ p l m a v, capOf nc i ≠ .Ept p l m a v := by
  capsplit (intro p l m a v h; cases h)

set_option maxHeartbeats 4000000 in
private theorem capOf_hvA (nc i : Nat) : ∀ y m a, capOf nc i ≠ .HighVSpace y m a := by
  capsplit (intro y m a h; cases h)

section boot
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **J7 at `w0`**. -/
theorem w0_J7A {A : Type} (ar : machine.Arch A) (hKT : NoKtDescA ar) (P : BootLay kb ib nc) (n : U64) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J7A bst (J7R2A bst ar n) (bootZA kb ib nc) (bootH kb ib nc) (bootOS kb ib nc) (bootS kb ib nc r now mt) σ m := by
  have nul : ∀ x ∈ bootOS kb ib nc, capA bst (bootS kb ib nc r now mt) x = .Null := Fl4ProofsA64.P1.W7.R.ST.BootWit.boot_null P
  have hk : bL.ksb (bootS kb ib nc r now mt) = kb := rfl
  have hZ : ∀ b, AsW (bL.ksb (bootS kb ib nc r now mt)) b → bL.mem (bootS kb ib nc r now mt) b = 0#u64 :=
    fun b hb => boot_asZero P b hb
  have vr : VrOK (bootH kb ib nc).omega (bootH kb ib nc).frame (bootH kb ib nc).scs (bootH kb ib nc).scBits
      (bootOS kb ib nc) ∅ ∅ kb ∅ := boot_vrOK P
  have uo : UserOffFr bst (bootOS kb ib nc) (bootS kb ib nc r now mt) := by
    unfold UserOffFr UserOffUt
    constructor <;> intro u hu p b i hc <;> (rw [nul u hu] at hc; cases hc)
  obtain ⟨Pp, -, R2, sep⟩ := w0_s1aStepEntry (r := r) (now := now) (mt := mt) P (fun _ => 0) (fun _ => 0)
    (fun _ => 0) n
  refine ⟨∅, ∅, vr, PoolNamed.boot hZ, ?_, ⟨fun b h => h.elim, uo, FrameOK.empty nul⟩,
    CapInv.empty (fun v h => by cases h) nul, CapInv.empty (fun _ _ _ _ _ _ _ h => by cases h) nul,
    HiCap511.ofNoHv (fun y hy p mp a h => by rw [nul y hy] at h; cases h), ?_,
    fun b hb => ?_, Pp, ∅, ∅, ∅, ∅, _, _, _, R2, sep, KTab.empty _ hKT⟩
  · exact ⟨S1aCase.boot hZ (boot_slotPlaced P) boot_tcbSlots,
      KsBridge.boot (bootH_ksOff P) (boot_slotKs P) vr, NtOffU.empty _, fun _ _ _ h => h.elim, VcH.empty _⟩
  · rintro p (h | h | h | h | ⟨_, h, -⟩ | h | ⟨_, h, -⟩ |
      ⟨u, hu, ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩⟩)
    all_goals first
      | exact absurd h (Set.notMem_empty _)
      | (rw [nul u hu] at h; cases h)
  · obtain ⟨v, hv, -⟩ := hb
    exact absurd hv (Set.notMem_empty v)

/-- **J7 at `w1`**, given the `S1aR2` part at the record's heap (module docstring). -/
theorem w1_J7A (P : BootLay1 kb ib nc) (R : Set U64 → JSlotA BS) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hR : R w1Pt (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) σ m) :
    J7A bst R (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) σ m := by
  have col := w1_column (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P Set.univ
  obtain ⟨⟨hcase, -, hpn, -, -, -, -, -, hvc, -, huo, -⟩, hkb, hup, -, hnt⟩ := col
  refine ⟨w1Pt, w1Ub, w1_vrOK P, hpn, ⟨hcase, hkb, hnt, hup, VcH.empty _⟩,
    ⟨w1_ubFr P, huo, w1_frameOK P⟩, hvc, w1_devFrAl P, (w1_s1aPtCol P).hi, ?_, fun b hb => ?_, hR⟩
  · have tb : ∀ p, p ∈ w1Tb → p ∈ w1Pt := by
      rintro p (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    rintro p (h | h | h | h | ⟨_, h, -⟩ | h | ⟨_, h, -⟩ | ⟨u, hu, ⟨mp, a, v, h⟩ | ⟨mp, a, h⟩ | hx⟩)
    · exact Or.inr (Or.inl h)
    · exact tb p h
    · exact absurd h (Set.notMem_empty _)
    · exact absurd h (Set.notMem_empty _)
    · exact absurd h (Set.notMem_empty _)
    · exact absurd h (Set.notMem_empty _)
    · exact absurd h (Set.notMem_empty _)
    · exact (w1_ptCapK (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu).1 p mp a v h
    · rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
        e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e] at h
      · cases h
      · exact capOf_pml4A _ _ _ _ _ h
      · exact capOf_pml4A _ _ _ _ _ h
      · exact capOf_pml4A _ _ _ _ _ h
      · cases h
      · cases h
    · exfalso
      obtain ⟨ce, ch⟩ : (∀ p l m a v, capA bst (w1S kb ib nc r now mt sl uw) u ≠ .Ept p l m a v) ∧
          ∀ y m a, capA bst (w1S kb ib nc r now mt sl uw) u ≠ .HighVSpace y m a := by
        rcases w1_capS (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hu with
          e | ⟨i, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, -, e⟩ <;> rw [e]
        all_goals first
          | exact And.intro (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
          | exact And.intro (capOf_eptA _ _) (capOf_hvA _ _)
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩
      · exact ce _ _ _ _ _ h
      · exact ce _ _ _ _ _ h
      · exact ch _ _ _ h
  · obtain ⟨v, hv, -⟩ := hb
    exact absurd hv (Set.notMem_empty v)

/-- **J7 at `w1`**, complete (`w1_s1aR2Plain`). -/
theorem w1_J7A_full {A : Type} (ar : machine.Arch A) (hKT : NoKtDescA ar) (P : BootLay1 kb ib nc) (n : U64) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J7A bst (J7R2A bst ar n) (w1ZA kb ib nc) (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) σ m := by
  obtain ⟨R2, sep⟩ := w1_s1aR2Plain (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (fun _ => 0)
    (fun _ => 0) n
  exact w1_J7A P _ σ m ⟨_, _, _, _, _, _, _, _, R2, sep, KTab.empty _ hKT⟩

end boot

end

end Fl4ProofsA64.P3
