/-
P3 (aarch64, A64-P3 S3 gen 18): **the definitions of the Stage-2 / `ArmHighVSpace` relation `ExtVsRelA`**, split out
of `P3/ExtVsRelA` (ExtVsA gens 1–3, unchanged) so that `P3/JointA` can carry it as **`JAtZA.ext`** (ruling 18:13Z
item 4): the descriptor vocabulary (`DescRelE`, `S2AttrE`, `G1E` / `G2E`, `GoodTabE`), the relation `ExtVsRelA`
(`s2root`, `s2pt`, `tsh`, `wl0`, `wlo`, `xal`, `tal`, `pgd`, `t2x`, `ypg`, `ypp`), its footprint `ExtFootE` and the
frame lemmas `ExtVsRelA.of_mem` / `of_spec` / `foot_alignedE` that `P3/FrameA` uses. `P3/ExtVsRelA` keeps the
Stage-1 bridge (`descE_of_pteRel`, `VsRelA.goodE`), `of_writesIn` and the cross frames, and imports this module.

New here (gen 18): `ExtVsRelA.empty` (no root, window or Stage-2 table: the boot witnesses `w0` / `w1`),
`ExtVsRelA.not_tcb` / `not_cnode` (a root or Stage-2 table is no TCB / CNode of the spec, so slot-only and TCB-state
spec steps keep it).

No named premise.
-/
import Fl4ProofsA64.P3.VsRelA
import Fl4SpecA64
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Descriptors at a shift -/

/-- The output address of a leaf at shift `sh` (`page_base` / `leaf_base`). -/
def baseShE (w : U64) (sh : Nat) : Fl4SpecA64.Paddr := (dAddrA w).bv &&& ~~~(BitVec.ofNat 64 (2 ^ sh - 1))

/-- **A descriptor at a slot of shift `sh`** (module docstring). -/
abbrev DescRelE (G : U64 → Nat → Prop) (sh : Nat) (w : U64) : Fl4SpecA64.PTE → Prop
  | .invalidPTE => dBitA w 0 = false
  | .pageTablePTE ppn => 12 < sh ∧ dBitA w 0 = true ∧ dBitA w 1 = true ∧ (dAddrA w).val < 2 ^ 44 ∧ ppn = ppnA w ∧
      G (dTabA w) (sh - 9)
  | .pagePTE a _ _ _ => dBitA w 0 = true ∧ (dBitA w 1 = true ↔ sh = 12) ∧ a = baseShE w sh ∧ (dAddrA w).val < 2 ^ 44

theorem descRelE_zero (G : U64 → Nat → Prop) (sh : Nat) : DescRelE G sh 0#u64 .invalidPTE := by
  show dBitA 0#u64 0 = false; decide

/-- A Stage-2 leaf's rights (`s2_rights_of`: `S2AP` 3 read-write, 1 read-only, else none). -/
def s2RightsE (w : U64) : Fl4SpecA64.VMRights :=
  if apA w = 3 then Fl4SpecA64.vmReadWrite else if apA w = 1 then Fl4SpecA64.vmReadOnly else Fl4SpecA64.vmKernelOnly

/-- **A Stage-2 leaf's attributes** (`make_s2_leaf`): small iff the page level, the rights `s2RightsE`, `Execute`
iff `XN` (bit 54) clear, `Device` iff `MemAttr` (bits 2–5) is not normal write-back, never `Global`. -/
abbrev S2AttrE (sh : Nat) (w : U64) : Fl4SpecA64.PTE → Prop
  | .pagePTE _ small attrs rights => small = decide (sh = 12) ∧ rights = s2RightsE w ∧
      (Fl4SpecA64.VMAttribute.execute ∈ attrs ↔ dBitA w 54 = false) ∧
      (Fl4SpecA64.VMAttribute.device ∈ attrs ↔ (w.val / 4) % 16 ≠ 15) ∧ Fl4SpecA64.VMAttribute.global ∉ attrs
  | _ => True

/-- The Stage-1 tables below a window: a table of `Tb` below the root level, at its depth's shift. -/
abbrev G1E (Tb : Set U64) (Lv : U64 → Nat) (t : U64) (sh : Nat) : Prop := t ∈ Tb ∧ 1 ≤ Lv t ∧ sh = 39 - 9 * Lv t

/-- The Stage-2 tables at their shift. -/
abbrev G2E (T2 : Set U64) (Sh2 : U64 → Nat) (t : U64) (sh : Nat) : Prop := t ∈ T2 ∧ Sh2 t = sh

theorem DescRelE.mono {G G' : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (h : DescRelE G sh w pte) (hG : dBitA w 0 = true → dBitA w 1 = true → 12 < sh → G (dTabA w) (sh - 9) →
      G' (dTabA w) (sh - 9)) :
    DescRelE G' sh w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨h12, hb0, hb1, h44, hppn, hg⟩ := h
    exact ⟨h12, hb0, hb1, h44, hppn, hG hb0 hb1 h12 hg⟩
  | pagePTE _ _ _ _ => exact h

/-- **The tables below a root are walkable** (module docstring). -/
abbrev GoodTabE (G : U64 → Nat → Prop) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t sh, G t sh → 12 ≤ sh ∧ sh ≤ 39 ∧ t.val % 4096 = 0 ∧ ∃ pt, σ.kheap (specPtr t) = some (.archObj (.pageTable pt)) ∧
    Fl4SpecA64.ptType pt = .normalPtT ∧ ∀ i : U64, i.val < 512 →
      DescRelE G sh (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv)

/-! ## Stage-2 reachability from `armAsidTable` (Design 1A) -/

/-- A Stage-2 root `r ∈ X` installed at a nonzero ASID in a pool `p ∈ Pp` of `σ.archState.armAsidTable`. -/
def ActiveS2RootA (Pp X : Set U64) (σ : Fl4SpecA64.State Unit) (r : U64) : Prop :=
  r ∈ X ∧ ∃ (asid : Fl4SpecA64.Asid) (p : U64) (f : Fl4SpecA64.AsidPool),
    0 < asid ∧ p ∈ Pp ∧
    σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf asid) = some (specPtr p) ∧
    σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
    f (Fl4SpecA64.asidLowBitsOf asid) = some (.asidPoolVSpace (specPtr r))

/-- Stage-2 reachability (tag-1 root `r ∈ X` or child table `t ∈ T2` reachable from an active Stage-2 root). -/
inductive S2ReachA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64)
    (σ : Fl4SpecA64.State Unit) : U64 → Prop
  | root {r : U64} :
      ActiveS2RootA Pp X σ r → S2ReachA Pp X T2 Sh2 mem σ r
  | stepRoot {r i : U64} :
      ActiveS2RootA Pp X σ r → i.val < Fl4SpecA64.s2Geom.topMask + 1 →
      (mem (peAF r i) &&& 3#u64) = 3#u64 →
      dTabA (mem (peAF r i)) ∈ T2 →
      S2ReachA Pp X T2 Sh2 mem σ (dTabA (mem (peAF r i)))
  | stepPt {t i : U64} :
      S2ReachA Pp X T2 Sh2 mem σ t → t ∈ T2 → 12 < Sh2 t → i.val < 512 →
      (mem (peAF t i) &&& 3#u64) = 3#u64 →
      dTabA (mem (peAF t i)) ∈ T2 →
      S2ReachA Pp X T2 Sh2 mem σ (dTabA (mem (peAF t i)))

/-- Reachable Stage-2 child tables at their shift. -/
abbrev G2ReachE (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit)
    (t : U64) (sh : Nat) : Prop :=
  G2E T2 Sh2 t sh ∧ S2ReachA Pp X T2 Sh2 mem σ t

private theorem and3_of_bits_ext {e : U64} (hb0 : dBitA e 0 = true) (hb1 : dBitA e 1 = true) :
    (e &&& 3#u64) = 3#u64 := by
  have d0 : e.val % 2 = 1 := by
    have : decide (e.val % 2 = 1) = true := by
      unfold dBitA at hb0; rw [BitVec.getLsbD, Nat.testBit_zero] at hb0; exact hb0
    exact of_decide_eq_true this
  have d1 : e.val / 2 % 2 = 1 := by
    have : decide (e.val / 2 % 2 = 1) = true := by
      unfold dBitA at hb1
      rw [BitVec.getLsbD, ← Nat.zero_add 1, ← Nat.testBit_div_two_pow, Nat.testBit_zero] at hb1
      exact hb1
    exact of_decide_eq_true this
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  show e.val % 4 = 3
  omega

/-! ## The relation -/

/-- The pages of the Stage-2 objects: every table of `T2`, both pages of every root of `X`. -/
def S2PgE (X T2 : Set U64) : Set U64 := {q | q ∈ T2 ∨ ∃ r ∈ X, q = r ∨ q = wa r 4096#u64}

/-- **The Stage-2 / high-window relation** (module docstring; Design 1A reachability guards). -/
structure ExtVsRelA (Pp Tb X Y T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) :
    Prop where
  s2root : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) ∧
    (ActiveS2RootA Pp X σ r →
      ∀ i : U64, (h : i.val < 1024) → i.val < Fl4SpecA64.s2Geom.topMask + 1 →
        DescRelE (G2E T2 Sh2) Fl4SpecA64.s2Geom.topShift (mem (peAF r i)) (es ⟨i.val, h⟩) ∧
        S2AttrE Fl4SpecA64.s2Geom.topShift (mem (peAF r i)) (es ⟨i.val, h⟩))
  s2pt : ∀ t ∈ T2, ∃ pt, σ.kheap (specPtr t) = some (.archObj (.pageTable pt)) ∧
    Fl4SpecA64.ptType pt = .normalPtT ∧
    (S2ReachA Pp X T2 Sh2 mem σ t → ∀ i : U64, i.val < 512 →
      DescRelE (G2E T2 Sh2) (Sh2 t) (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv) ∧
      S2AttrE (Sh2 t) (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv))
  tsh : ∀ t ∈ T2, 12 ≤ Sh2 t ∧ Sh2 t ≤ 39
  wl0 : ∀ y ∈ Y, dBitA (mem (peAF y 511#u64)) 0 = true ∧ dBitA (mem (peAF y 511#u64)) 1 = true ∧
    dTabA (mem (peAF y 511#u64)) = wa y 4096#u64
  /-- (ExtVsA gen 3) the window's level-0 entries `0..255` are zero (`init_high_vspace` copies the kernel's TTBR1
  level-0 entries, which map nothing below index 256). -/
  wlo : ∀ y ∈ Y, ∀ i : U64, i.val < 256 → mem (peAF y i) = 0#u64
  xal : ∀ r ∈ X, 8192 ∣ r.val
  tal : ∀ t ∈ T2, 4096 ∣ t.val
  pgd : ∀ q ∈ S2PgE X T2, q ∉ VsPtA Pp Tb Y ∧ q ∉ Y
  t2x : ∀ t ∈ T2, ∀ r ∈ X, t ≠ r ∧ t ≠ wa r 4096#u64
  ypg : ∀ y ∈ Y, y ∉ VsPtA Pp Tb Y
  ypp : ∀ y ∈ Y, wa y 4096#u64 ∉ Pp

section rel
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **The reachable Stage-2 tables are walkable** (module docstring). -/
theorem ExtVsRelA.goodE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) :
    GoodTabE (G2ReachE Pp X T2 Sh2 mem σ) mem σ := by
  rintro t sh ⟨⟨ht, rfl⟩, hreach⟩
  obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
  refine ⟨(E.tsh t ht).1, (E.tsh t ht).2, Nat.mod_eq_zero_of_dvd (E.tal t ht), pt, hk, hty, fun i hi => ?_⟩
  exact (he hreach i hi).1.mono fun hb0 hb1 h12 hg =>
    ⟨hg, .stepPt hreach ht h12 hi (and3_of_bits_ext hb0 hb1) hg.1⟩

end rel

/-! ## Words and pages -/

theorem peAF_val1kE {p i : U64} (hp : p.val + 8192 ≤ 2 ^ 64) (hi : i.val < 1024) :
    (peAF p i).val = p.val + 8 * i.val := by
  unfold peAF
  rw [wa_valP]
  have e : (core.num.U64.wrapping_mul i 8#u64).val = 8 * i.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  rw [e]
  simp only [Nat.reducePow] at hp ⊢
  omega

theorem al8kE {r : U64} (hr : 8192 ∣ r.val) : r.val + 8192 ≤ 2 ^ 64 := by
  have hb : r.val < 2 ^ 64 := r.bv.isLt
  simp only [Nat.reducePow] at hb ⊢
  omega

/-- **A root's word lies in one of its two pages** (`bits::STAGE2_VSPACE = 13`: 1024 entries). -/
theorem rootWordE {r i : U64} (hr : 8192 ∣ r.val) (hi : i.val < 1024) :
    ∃ q j : U64, (q = r ∨ q = wa r 4096#u64) ∧ j.val < 512 ∧ peAF r i = peAF q j := by
  by_cases h : i.val < 512
  · exact ⟨r, i, Or.inl rfl, h, rfl⟩
  · have hj : (⟨BitVec.ofNat 64 (i.val - 512)⟩ : U64).val = i.val - 512 := by
      show (BitVec.ofNat 64 (i.val - 512)).toNat = _
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      simp only [Nat.reducePow]
      omega
    refine ⟨wa r 4096#u64, ⟨BitVec.ofNat 64 (i.val - 512)⟩, Or.inr rfl, by rw [hj]; omega, ?_⟩
    apply UScalar.eq_of_val_eq
    have h8 := al8kE hr
    rw [peAF_val1kE h8 hi, peAF_valA (by rw [waWin_valA hr]; omega) (by rw [hj]; omega), waWin_valA hr, hj]
    omega

theorem al4kE {r : U64} (hr : 8192 ∣ r.val) : 4096 ∣ r.val := Nat.dvd_trans (by decide) hr

theorem al4kHiE {r : U64} (hr : 8192 ∣ r.val) : 4096 ∣ (wa r 4096#u64).val :=
  Nat.dvd_of_mod_eq_zero (waWin_modA hr)

/-- Two windows (or roots) never share a page: `y + 4096 ≠ y'` for 8 KiB-aligned objects. -/
theorem hiNeE {y y' : U64} (hy : 8192 ∣ y.val) (hy' : 8192 ∣ y'.val) : wa y 4096#u64 ≠ y' := fun e => by
  have := congrArg UScalar.val e
  rw [waWin_valA hy] at this
  omega

/-! ## The footprint -/

/-- **The words `ExtVsRelA` reads** (module docstring). -/
inductive ExtFootE (X Y T2 : Set U64) : U64 → Prop
  | s2lo (r i : U64) : r ∈ X → i.val < 512 → ExtFootE X Y T2 (peAF r i)
  | s2hi (r i : U64) : r ∈ X → i.val < 512 → ExtFootE X Y T2 (peAF (wa r 4096#u64) i)
  | s2pt (t i : U64) : t ∈ T2 → i.val < 512 → ExtFootE X Y T2 (peAF t i)
  | wl0 (y : U64) : y ∈ Y → ExtFootE X Y T2 (peAF y 511#u64)
  | wlo (y i : U64) : y ∈ Y → i.val < 256 → ExtFootE X Y T2 (peAF y i)

theorem rootFootE {X Y T2 : Set U64} {r i : U64} (hX : r ∈ X) (hr : 8192 ∣ r.val) (hi : i.val < 1024) :
    ExtFootE X Y T2 (peAF r i) := by
  obtain ⟨q, j, hq | hq, hj, e⟩ := rootWordE hr hi <;> rw [e, hq]
  · exact .s2lo r j hX hj
  · exact .s2hi r j hX hj

section foot
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **Every footprint word is a word of a page-aligned Stage-2 page or of a window's level-0 page.** -/
theorem ExtFootE.pgE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (hY : ∀ y ∈ Y, 8192 ∣ y.val)
    {b : U64} (h : ExtFootE X Y T2 b) :
    ∃ q j : U64, j.val < 512 ∧ b = peAF q j ∧ 4096 ∣ q.val ∧ (q ∈ S2PgE X T2 ∨ q ∈ Y) := by
  cases h with
  | s2lo r i hr hi => exact ⟨r, i, hi, rfl, al4kE (E.xal r hr), Or.inl (Or.inr ⟨r, hr, Or.inl rfl⟩)⟩
  | s2hi r i hr hi => exact ⟨_, i, hi, rfl, al4kHiE (E.xal r hr), Or.inl (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩
  | s2pt t i ht hi => exact ⟨t, i, hi, rfl, E.tal t ht, Or.inl (Or.inl ht)⟩
  | wl0 y hy => exact ⟨y, 511#u64, by decide, rfl, al4kE (hY y hy), Or.inr hy⟩
  | wlo y i hy hi => exact ⟨y, i, by omega, rfl, al4kE (hY y hy), Or.inr hy⟩

/-- **The footprint is aligned** (roots, tables and windows page-aligned). -/
theorem ExtVsRelA.foot_alignedE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) : ∀ b, ExtFootE X Y T2 b → Aligned b := by
  intro b h
  obtain ⟨q, j, hj, rfl, hq, -⟩ := ExtFootE.pgE E hY h
  exact peAF_alignedA (Nat.mod_eq_zero_of_dvd hq) hj

theorem S2ReachA.of_mem {mem mem' : U64 → U64} {q : U64}
    (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (h : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hr : S2ReachA Pp X T2 Sh2 mem' σ q) : S2ReachA Pp X T2 Sh2 mem σ q := by
  induction hr with
  | root ha => exact .root ha
  | @stepRoot r i ha hi h3 ht2 =>
    have hi1k : i.val < 1024 := by
      unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf at hi
      split_ifs at hi <;> dsimp only at hi <;> omega
    rw [h _ (rootFootE ha.1 (hxal r ha.1) hi1k)] at h3 ht2 ⊢
    exact .stepRoot ha hi h3 ht2
  | @stepPt t i _ ht h12 hi h3 ht2 ih =>
    rw [h _ (.s2pt t i ht hi)] at h3 ht2 ⊢
    exact .stepPt ih ht h12 hi h3 ht2

theorem ActiveS2RootA.of_spec {σ' : Fl4SpecA64.State Unit} {r : U64}
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (ha : ActiveS2RootA Pp X σ' r) : ActiveS2RootA Pp X σ r := by
  obtain ⟨hr, asid, p, f, ha0, hp, htab, hkh, hf⟩ := ha
  rw [ht] at htab
  rw [hkP p hp] at hkh
  exact ⟨hr, asid, p, f, ha0, hp, htab, hkh, hf⟩

theorem S2ReachA.of_spec {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} {q : U64}
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (hr : S2ReachA Pp X T2 Sh2 mem σ' q) : S2ReachA Pp X T2 Sh2 mem σ q := by
  induction hr with
  | root ha => exact .root (ha.of_spec ht hkP)
  | stepRoot ha hi h3 ht2 => exact .stepRoot (ha.of_spec ht hkP) hi h3 ht2
  | stepPt _ hT h12 hi h3 ht2 ih => exact .stepPt ih hT h12 hi h3 ht2

/-- **`ExtVsRelA` reads only its footprint.** -/
theorem ExtVsRelA.of_mem {mem mem' : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (h : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) : ExtVsRelA Pp Tb X Y T2 Sh2 mem' σ where
  s2root r hr := by
    obtain ⟨es, hk, he⟩ := E.s2root r hr
    exact ⟨es, hk, fun ha i hi hm => by rw [h _ (rootFootE hr (E.xal r hr) hi)]; exact he ha i hi hm⟩
  s2pt t ht := by
    obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    exact ⟨pt, hk, hty, fun hr i hi => by rw [h _ (.s2pt t i ht hi)]; exact he (hr.of_mem E.xal h) i hi⟩
  tsh := E.tsh
  wl0 y hy := by rw [h _ (.wl0 y hy)]; exact E.wl0 y hy
  wlo y hy i hi := by rw [h _ (.wlo y i hy hi)]; exact E.wlo y hy i hi
  xal := E.xal
  tal := E.tal
  pgd := E.pgd
  t2x := E.t2x
  ypg := E.ypg
  ypp := E.ypp

/-- **The spec-side frame**: the ASID table, pools, roots and Stage-2 tables kept. -/
theorem ExtVsRelA.of_spec {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hk : ∀ q, q ∈ Pp ∨ q ∈ X ∨ q ∈ T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q)) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem σ' where
  s2root r hr := by
    rw [hk r (Or.inr (Or.inl hr))]
    obtain ⟨es, hkh, he⟩ := E.s2root r hr
    exact ⟨es, hkh, fun ha => he (ha.of_spec ht (fun p hp => hk p (Or.inl hp)))⟩
  s2pt t ht_in := by
    rw [hk t (Or.inr (Or.inr ht_in))]
    obtain ⟨pt, hkh, hty, he⟩ := E.s2pt t ht_in
    exact ⟨pt, hkh, hty, fun hr => he (hr.of_spec ht (fun p hp => hk p (Or.inl hp)))⟩
  tsh := E.tsh
  wl0 := E.wl0
  wlo := E.wlo
  xal := E.xal
  tal := E.tal
  pgd := E.pgd
  t2x := E.t2x
  ypg := E.ypg
  ypp := E.ypp

end foot

section rel2
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit} {mem : U64 → U64}

/-- (S3 gen 18) **`ExtVsRelA` with no root, window or Stage-2 table** (the boot witnesses). -/
theorem ExtVsRelA.empty (Pp Tb : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) :
    ExtVsRelA Pp Tb ∅ ∅ ∅ Sh2 mem σ where
  s2root _ h := by simp at h
  s2pt _ h := by simp at h
  tsh _ h := by simp at h
  wl0 _ h := by simp at h
  wlo _ h := by simp at h
  xal _ h := by simp at h
  tal _ h := by simp at h
  pgd q h := by simp [S2PgE] at h
  t2x _ h := by simp at h
  ypg _ h := by simp at h
  ypp _ h := by simp at h

/-- (S3 gen 18) With no root, window or Stage-2 table there is no footprint word. -/
theorem extFoot_emptyE {b : U64} (h : ExtFootE ∅ ∅ ∅ b) : False := by
  cases h <;> simp_all

/-- (S3 gen 18) **A root or a Stage-2 table is no TCB and no CNode of the spec.** -/
theorem ExtVsRelA.not_tcb (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {q : U64} (hq : q ∈ X ∨ q ∈ T2)
    (x : Fl4SpecA64.Tcb) : σ.kheap (specPtr q) ≠ some (.tcb x) := by
  rcases hq with hq | hq
  · obtain ⟨es, hk, -⟩ := E.s2root q hq; rw [hk]; exact fun h => by cases h
  · obtain ⟨pt, hk, -⟩ := E.s2pt q hq; rw [hk]; exact fun h => by cases h

theorem ExtVsRelA.not_cnode (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {q : U64} (hq : q ∈ X ∨ q ∈ T2)
    (r : Nat) (cs : Fl4SpecA64.CnodeContents) : σ.kheap (specPtr q) ≠ some (.cnode r cs) := by
  rcases hq with hq | hq
  · obtain ⟨es, hk, -⟩ := E.s2root q hq; rw [hk]; exact fun h => by cases h
  · obtain ⟨pt, hk, -⟩ := E.s2pt q hq; rw [hk]; exact fun h => by cases h

end rel2

end

end Fl4ProofsA64.P3
