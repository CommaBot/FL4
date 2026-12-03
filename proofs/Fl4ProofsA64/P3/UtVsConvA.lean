/-
P3 (aarch64, A64-P3 Untyped; Architect 04:38Z, ruling 2): **the converse bridge `VsPathA` / `S2ReachA` → `S1aPath`
at R2 states**, the converse of `P3/Stage3A`'s `of_s1aPath`, and from it **`UtVsClosA`**.

`S1aPath` walks only the user range; `VsPathA` walks all 512 slots. At an R2 state the slots `S1aPath` leaves out are
zero (`S1aRootSlots`): a native root's slots 256..511 (`native`, so slot 511 too), a high window's L1 slots outside
384..495 (`highPrivate`); below the top level every slot is in range.

* **`utS1aPath_of_vsPathA`**: Stage-1 and high-window walks.
* **`utS1aPath_of_s2ReachA`**: Stage-2 walks (`n` the platform's IPA width).
* **`utVsClos_of_r2A`**: `UtVsClosA` from `S1aR2`, `VsRelA`, `ExtVsRelA` and `named`: no table or root a cap of `OS`
  names is removed (a childless untyped).

No named premise. No existing statement of 1A changes.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.UtDropVsA
import Fl4ProofsA64.P1.S1aR2KtLevel
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {OS Pt Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits : U64 → Nat} {n : U64} {s : S}
variable {Pp Tb X Y T2 : Set U64} {Lv Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

theorem utAddrTabA (w : U64) : wa (w &&& vspace.ADDR_MASK) layout.PPTR_BASE = dTabA w := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE dTabA dAddrA; rfl

theorem utAnd3A (e : U64) (h0 : dBitA e 0 = true) (h1 : dBitA e 1 = true) : (e &&& 3#u64) = 3#u64 := by
  have d0 : e.val % 2 = 1 := by
    have h : e.bv.getLsbD 0 = true := h0
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at h
    simpa using h
  have d1 : e.val / 2 % 2 = 1 := by
    have h : e.bv.getLsbD 1 = true := h1
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at h
    simpa using h
  apply UScalar.eq_of_val_eq
  rw [and3_valA]
  show e.val % 4 = 3
  omega

/-- A zero descriptor is no table descriptor. -/
theorem utZeroNotTabA {e : U64} (h3 : (e &&& 3#u64) = 3#u64) : e ≠ 0#u64 := by
  rintro rfl
  have := congrArg UScalar.val h3
  rw [and3_valA] at this
  simp at this

/-- A live ASID-table entry of `VsRelA` is one of R2's. -/
theorem utActiveAsid_p1A (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s) {asid raw : U64}
    (h : ActiveAsidRootA (L.mem s) (L.ksb s) Pp asid raw) : ActiveAsidRoot st Pp' s asid raw := by
  obtain ⟨hi, lo, hhi, hlo, ha, pool, -, hpne, htab, hw, hrne⟩ := h
  have hat : wa (L.ksb s) (AtOff hi) = atAF (L.ksb s) hi := by
    unfold AtOff atAF
    have h127 : (hi &&& 127#u64) = hi := UScalar.eq_of_val_eq (by
      rw [and_maskA hi 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
    rw [h127]
  have htab' : L.mem s (wa (L.ksb s) (AtOff hi)) = pool := by rw [hat]; exact htab
  have hP := (R.poolCaps.present hi hhi pool htab' hpne).1
  have ev := wm8_valA hlo
  refine ⟨hi, core.num.U64.wrapping_mul lo 8#u64, hhi, by omega, by omega, by omega, pool, ?_, htab', hw, hrne⟩
  exact ⟨hP, AtOff hi, (AtOff.v hi).1, (AtOff.v hi).2.1, (AtOff.v hi).2.2, htab', hpne⟩

/-- The invariant of a Stage-1 / high-window walk. -/
def UtS1InvA (st : machine.Store S) [L : LawfulStore st] (OS Pp' : Set U64) (n : U64) (s : S) (tag : U64) (sh : Nat)
    (q : U64) : Prop :=
  ∃ asid va, S1aPath st Pp' n s tag asid sh va q ∧
    ((tag = 0#u64 ∧ sh = 39 ∧ va = 0 ∧ ∃ x ∈ OS, ∃ a, capA st s x = .Pml4 q true a) ∨
     (tag = 2#u64 ∧ sh = 30 ∧ va = 2 ^ 64 - 2 ^ 39 ∧
        ∃ x ∈ OS, ∃ r a, capA st s x = .HighVSpace r true a ∧ q = wa r 4096#u64) ∨
     (sh < s1aTopShift tag n ∧ s1aUserRange tag n va (2 ^ (sh + 9))))

/-- **Stage-1 and high-window walks** (module docstring). -/
theorem utS1aPath_of_vsPathA (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag sh q) : UtS1InvA st OS Pp' n s tag sh q := by
  have hU : fl4_abi.consts.USER_TOP.val = 140737488355327 := by simp [fl4_abi.consts.USER_TOP]
  have hB : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
    simp [fl4_abi.consts.HIGH_VSPACE_BASE]
  have hT : fl4_abi.consts.HIGH_VSPACE_TOP.val = 18446744056529682432 := by
    simp [fl4_abi.consts.HIGH_VSPACE_TOP]
  have t0 : s1aTopShift 0#u64 n = 39 := by simp [s1aTopShift]
  have h20 : (2#u64 : U64) ≠ 0#u64 := by decide
  have h01 : (0#u64 : U64) ≠ 1#u64 := by decide
  have h21 : (2#u64 : U64) ≠ 1#u64 := by decide
  have t2 : s1aTopShift 2#u64 n = 30 := by simp [s1aTopShift, h20]
  induction h with
  | @native asid raw hact htag _ =>
    have hr0 : raw &&& 3#u64 = 0#u64 := (tag_iffA raw).2 htag
    have ha := utActiveAsid_p1A R hact
    obtain ⟨x, hx, hc⟩ := R.nativeOf ha hr0
    exact ⟨asid, 0, .native ha hr0, Or.inl ⟨rfl, rfl, rfl, x, hx, asid, hc⟩⟩
  | @high asid raw hact htag hy =>
    have hr2 : raw &&& 3#u64 = 2#u64 := UScalar.eq_of_val_eq (by rw [and3_valA]; exact htag)
    have ha := utActiveAsid_p1A R hact
    obtain ⟨x, hx, hc⟩ := R.highOf ha hr2
    have hun : (raw &&& ~~~3#u64) = untagA raw := rfl
    have h511 : wa (untagA raw) 4088#u64 = peAF (untagA raw) 511#u64 := rfl
    obtain ⟨b0, b1, btab⟩ := E.wl0 _ hy
    have hd : (L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) &&& 3#u64) = 3#u64 := by
      rw [hun, h511]; exact utAnd3A _ b0 b1
    have p := S1aPath.high (st := st) (n := n) ha hr2 hd
    rw [utAddrTabA, hun, h511, btab] at p
    exact ⟨asid, _, p, Or.inr (Or.inl ⟨rfl, rfl, rfl, x, hx, _, asid, hc, by rw [hun]⟩)⟩
  | @child tag t i sh _ _ h12 hi h3 ih =>
    obtain ⟨asid, va, path, inv⟩ := ih
    have ev := wm8_valA hi
    have eo : (core.num.U64.wrapping_mul i 8#u64).val / 8 = i.val := by omega
    have e8 : (core.num.U64.wrapping_mul i 8#u64).val % 8 = 0 := by omega
    have epe : wa t (core.num.U64.wrapping_mul i 8#u64) = peAF t i := rfl
    have step : s1aTableWidth tag n sh > (core.num.U64.wrapping_mul i 8#u64).val ∧
        s1aUserRange tag n (va + i.val * 2 ^ sh) (2 ^ sh) ∧ sh - 9 < s1aTopShift tag n ∧ 9 ≤ sh := by
      rcases inv with ⟨rfl, rfl, rfl, x, hx, a, hc⟩ | ⟨rfl, rfl, rfl, x, hx, r, a, hc, rfl⟩ | ⟨hlt, hr⟩
      · -- a native root: slots 256..511 are zero
        have hi256 : i.val < 256 := by
          by_contra hge
          have z := R.rootSlots.native x hx _ _ _ hc (core.num.U64.wrapping_mul i 8#u64) (by omega) e8
          rw [epe] at z
          exact utZeroNotTabA h3 z
        refine ⟨?_, ?_, by rw [t0]; omega, by omega⟩
        · simp only [s1aTableWidth, t0, h01, ↓reduceIte]; omega
        · simp only [s1aUserRange, ↓reduceIte, hU]; omega
      · -- a high window's L1: slots outside 384..495 are zero
        have hwin : 384 ≤ i.val ∧ i.val < 496 := by
          by_contra hge
          have z := R.rootSlots.highPrivate x hx _ _ _ hc (core.num.U64.wrapping_mul i 8#u64)
            ⟨by omega, by omega⟩ e8
          rw [epe] at z
          exact utZeroNotTabA h3 z
        refine ⟨?_, ?_, by rw [t2]; omega, by omega⟩
        · simp only [s1aTableWidth, t2, h21, h20, ↓reduceIte]; omega
        · simp only [s1aUserRange, h20, ↓reduceIte, hB, hT]; omega
      · -- below the top: every slot, inside the parent's range
        have hne : sh ≠ s1aTopShift tag n := by omega
        refine ⟨?_, ?_, by omega, by omega⟩
        · simp only [s1aTableWidth, hne, ↓reduceIte]; omega
        · have hsz : (i.val + 1) * 2 ^ sh ≤ 2 ^ (sh + 9) := by
            rw [Nat.pow_add, Nat.mul_comm (2 ^ sh)]
            exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hsz
          unfold s1aUserRange at hr ⊢
          split_ifs at hr ⊢ <;> omega
    obtain ⟨hw, hu, hlt, h9⟩ := step
    have p := S1aPath.child path h12 hw e8 (by rw [eo]; exact hu) (by rw [epe]; exact h3)
    rw [utAddrTabA, epe, eo] at p
    exact ⟨asid, _, p, Or.inr (Or.inr ⟨hlt, by rw [show sh - 9 + 9 = sh by omega]; exact hu⟩)⟩

/-- The invariant of a Stage-2 walk. -/
def UtS2InvA (st : machine.Store S) [L : LawfulStore st] (Pp' X T2 : Set U64) (Sh2 : U64 → Nat) (n : U64) (s : S)
    (q : U64) : Prop :=
  ∃ asid sh va, S1aPath st Pp' n s 1#u64 asid sh va q ∧
    ((q ∈ X ∧ sh = s1aTopShift 1#u64 n ∧ va = 0) ∨
     (q ∈ T2 ∧ sh = Sh2 q ∧ sh < s1aTopShift 1#u64 n ∧ s1aUserRange 1#u64 n va (2 ^ (sh + 9))))

/-- An active Stage-2 root of the spec is a Stage-2 entry of R2. -/
theorem utS2Root_pathA (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s)
    (V : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {r : U64}
    (h : ActiveS2RootA Pp X σ r) :
    ∃ asid, S1aPath st Pp' n s 1#u64 asid (s1aTopShift 1#u64 n) 0 r := by
  obtain ⟨hrX, asid, p, f, -, hp, htab, hk, hf⟩ := h
  have hv : asid.toNat < 65536 := by
    have := asid.isLt
    simpa [Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen] using this
  have ea : asid = BitVec.ofNat 16 asid.toNat := by simp
  have hhiv : (⟨BitVec.ofNat 64 (asid.toNat / 512)⟩ : U64).val = asid.toNat / 512 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlov : (⟨BitVec.ofNat 64 (asid.toNat % 512)⟩ : U64).val = asid.toNat % 512 := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hi, hhi⟩ : ∃ hi : U64, hi.val = asid.toNat / 512 := ⟨_, hhiv⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : U64, lo.val = asid.toNat % 512 := ⟨_, hlov⟩
  have hi128 : hi.val < 128 := by omega
  have lo512 : lo.val < 512 := by omega
  have tabS := V.table hi hi128
  rw [ea, asidHi_eqA hv, ← hhi] at htab
  rw [htab] at tabS
  have hmne : L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 := fun e => by
    rw [e, optPtrA_zero] at tabS; cases tabS
  rw [optPtrA_ne hmne] at tabS
  have hpm : L.mem s (atAF (L.ksb s) hi) = p := (specPtr_inj (Option.some.inj tabS)).symm
  obtain ⟨f', hk', hfe⟩ := V.pool p hp
  rw [hk] at hk'
  cases hk'
  have hpne : p ≠ 0#u64 := hpm ▸ hmne
  have hent := hfe ⟨hpne, hi, hi128, hpm⟩ lo lo512
  rw [ea, asidLo_eqA hv, ← hlo] at hf
  rw [hf] at hent
  obtain ⟨raw, hraw⟩ : ∃ raw, raw = L.mem s (peAF p lo) := ⟨_, rfl⟩
  rw [← hraw] at hent
  have hrne : raw ≠ 0#u64 := fun e => by rw [e, poolEntA_zero] at hent; cases hent
  have hun : untagA raw = r := by
    unfold poolEntA at hent
    rw [ite_eq_right hrne] at hent
    injection hent with h1
    injection h1 with h2
    exact (specPtr_inj h2).symm
  have kind := V.kind p hp ⟨hpne, hi, hi128, hpm⟩ lo lo512
  rw [← hraw] at kind
  obtain ⟨es, hes, -⟩ := E.s2root r hrX
  have htag : tagA raw = 1 := by
    rcases kind with h0 | ⟨-, htb, -⟩ | ⟨h1, -⟩ | ⟨-, hy⟩
    · exact absurd h0 hrne
    · rw [hun] at htb
      obtain ⟨t, ht, -⟩ := V.pt r htb
      rw [hes] at ht; cases ht
    · exact h1
    · rw [hun] at hy
      obtain ⟨l1, hl, -⟩ := V.high r hy
      rw [hes] at hl; cases hl
  have hr1 : raw &&& 3#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [and3_valA]; exact htag)
  have hA : ActiveAsidRootA (L.mem s) (L.ksb s) Pp (⟨BitVec.ofNat 64 asid.toNat⟩ : U64) raw := by
    have hav : (⟨BitVec.ofNat 64 asid.toNat⟩ : U64).val = asid.toNat := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hi, lo, hi128, lo512, by rw [hav, hhi, hlo]; omega, p, hp, hpne, hpm, hraw.symm, hrne⟩
  have path := S1aPath.stage2 (st := st) (n := n) (utActiveAsid_p1A R hA) hr1
  rw [show (raw &&& ~~~3#u64) = untagA raw from rfl, hun] at path
  exact ⟨_, path⟩

/-- A table descriptor's relation names its target at the next shift. -/
theorem utDescTabA {G : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (h : DescRelE G sh w pte)
    (b0 : dBitA w 0 = true) (b1 : dBitA w 1 = true) (h12 : 12 < sh) : G (dTabA w) (sh - 9) := by
  cases pte with
  | invalidPTE =>
    have : dBitA w 0 = false := h
    rw [b0] at this; cases this
  | pageTablePTE _ => exact h.2.2.2.2.2
  | pagePTE _ _ _ _ =>
    have := h.2.1.1 b1
    omega

/-- **Stage-2 walks** (module docstring). -/
theorem utS1aPath_of_s2ReachA (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s)
    (V : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hn : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) {q : U64}
    (h : S2ReachA Pp X T2 Sh2 (L.mem s) σ q) : UtS2InvA st Pp' X T2 Sh2 n s q := by
  have h10 : (1#u64 : U64) ≠ 0#u64 := by decide
  have h12' : (1#u64 : U64) ≠ 2#u64 := by decide
  have top : s1aTopShift 1#u64 n = Fl4SpecA64.s2Geom.topShift ∧
      (∀ i : Nat, i < Fl4SpecA64.s2Geom.topMask + 1 →
        i * 8 < s1aTableWidth 1#u64 n (s1aTopShift 1#u64 n) ∧
          (i + 1) * 2 ^ s1aTopShift 1#u64 n ≤ 2 ^ s1aIpaWidth n) ∧ 12 < s1aTopShift 1#u64 n := by
    unfold Fl4SpecA64.s2Geom
    rw [← hn]
    unfold Fl4SpecA64.s2GeomOf
    refine ⟨?_, fun i hi => ?_, ?_⟩
    · simp only [s1aTopShift, h10, h12', ↓reduceIte]
      split_ifs <;> rfl
    · simp only [s1aTableWidth, s1aTopShift, s1aIpaWidth, h10, h12', ↓reduceIte] at hi ⊢
      split_ifs at hi ⊢ <;> dsimp only at hi ⊢ <;>
        (try simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hi ⊢) <;> omega
    · simp only [s1aTopShift, h10, h12', ↓reduceIte]
      split_ifs <;> omega
  obtain ⟨etop, hslot, h12top⟩ := top
  have child : ∀ {t i : U64} {asid : U64} {sh va : Nat}, S1aPath st Pp' n s 1#u64 asid sh va t → 12 < sh →
      i.val < 1024 → i.val * 8 < s1aTableWidth 1#u64 n sh →
      s1aUserRange 1#u64 n (va + i.val * 2 ^ sh) (2 ^ sh) → (L.mem s (peAF t i) &&& 3#u64) = 3#u64 →
      S1aPath st Pp' n s 1#u64 asid (sh - 9) (va + i.val * 2 ^ sh) (dTabA (L.mem s (peAF t i))) := by
    intro t i asid sh va path h12 hi hw hu h3
    have ev : (core.num.U64.wrapping_mul i 8#u64).val = 8 * i.val := by
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    have eo : (core.num.U64.wrapping_mul i 8#u64).val / 8 = i.val := by omega
    have epe : wa t (core.num.U64.wrapping_mul i 8#u64) = peAF t i := rfl
    have p := S1aPath.child path h12 (show (core.num.U64.wrapping_mul i 8#u64).val < s1aTableWidth 1#u64 n sh by rw [ev]; omega) (by omega)
      (by rw [eo]; exact hu) (by rw [epe]; exact h3)
    rwa [utAddrTabA, epe, eo] at p
  have rootStep : ∀ {r i : U64}, ActiveS2RootA Pp X σ r → i.val < Fl4SpecA64.s2Geom.topMask + 1 →
      (L.mem s (peAF r i) &&& 3#u64) = 3#u64 → dTabA (L.mem s (peAF r i)) ∈ T2 →
      UtS2InvA st Pp' X T2 Sh2 n s (dTabA (L.mem s (peAF r i))) := by
    intro r i ha hi h3 hm
    obtain ⟨asid, path⟩ := utS2Root_pathA R V E ha
    obtain ⟨hw, hrange⟩ := hslot i.val hi
    have hi1024 : i.val < 1024 := by
      have : Fl4SpecA64.s2Geom.topMask + 1 ≤ 1024 := by
        unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf; split_ifs <;> decide
      omega
    have hu : s1aUserRange 1#u64 n (0 + i.val * 2 ^ s1aTopShift 1#u64 n) (2 ^ s1aTopShift 1#u64 n) := by
      unfold s1aUserRange
      rw [ite_eq_right h10, ite_eq_right h12', Nat.zero_add]
      rw [Nat.add_mul, Nat.one_mul] at hrange
      exact hrange
    have p := child path h12top hi1024 hw hu h3
    obtain ⟨es, -, he⟩ := E.s2root r ha.1
    obtain ⟨b0, b1⟩ : dBitA (L.mem s (peAF r i)) 0 = true ∧ dBitA (L.mem s (peAF r i)) 1 = true := by
      have := congrArg UScalar.val h3
      rw [and3_valA] at this
      have v3 : (3#u64 : U64).val = 3 := rfl
      constructor <;> (show (L.mem s (peAF r i)).bv.getLsbD _ = true) <;>
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] <;> simp <;>
        (have e : (L.mem s (peAF r i)).bv.toNat = (L.mem s (peAF r i)).val := rfl) <;> omega
    obtain ⟨d, -⟩ := he ha i hi1024 hi
    have g := utDescTabA d b0 b1 (by omega)
    refine ⟨asid, _, _, p, Or.inr ⟨hm, by rw [etop]; exact g.2.symm, by omega, ?_⟩⟩
    rw [show s1aTopShift 1#u64 n - 9 + 9 = s1aTopShift 1#u64 n by omega]
    exact hu
  induction h with
  | @root r ha =>
    obtain ⟨asid, path⟩ := utS2Root_pathA R V E ha
    exact ⟨asid, _, 0, path, Or.inl ⟨ha.1, rfl, rfl⟩⟩
  | @stepRoot r i ha hi h3 hm => exact rootStep ha hi h3 hm
  | @stepPt t i hreach ht h12 hi h3 hm ih =>
    obtain ⟨asid, sh, va, path, inv⟩ := ih
    -- `t` is a table of `T2`; a node that is a root is no table
    have tab : sh = Sh2 t ∧ sh < s1aTopShift 1#u64 n ∧ s1aUserRange 1#u64 n va (2 ^ (sh + 9)) := by
      rcases inv with ⟨hX, -, -⟩ | ⟨-, a, b, c⟩
      · exact absurd rfl (E.t2x t ht t hX).1
      · exact ⟨a, b, c⟩
    obtain ⟨esh, hlt, hr⟩ := tab
    have hne : sh ≠ s1aTopShift 1#u64 n := by omega
    have h12s : 12 < sh := by omega
    have hw : i.val * 8 < s1aTableWidth 1#u64 n sh := by
      simp only [s1aTableWidth, hne, ↓reduceIte]; omega
    have hu : s1aUserRange 1#u64 n (va + i.val * 2 ^ sh) (2 ^ sh) := by
      have hsz : (i.val + 1) * 2 ^ sh ≤ 2 ^ (sh + 9) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ sh)]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hsz
      unfold s1aUserRange at hr ⊢
      rw [ite_eq_right h10, ite_eq_right h12'] at hr ⊢
      omega
    have p := child path h12s (by omega) hw hu h3
    obtain ⟨pt, -, -, he⟩ := E.s2pt t ht
    obtain ⟨b0, b1⟩ : dBitA (L.mem s (peAF t i)) 0 = true ∧ dBitA (L.mem s (peAF t i)) 1 = true := by
      have := congrArg UScalar.val h3
      rw [and3_valA] at this
      have v3 : (3#u64 : U64).val = 3 := rfl
      constructor <;> (show (L.mem s (peAF t i)).bv.getLsbD _ = true) <;>
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] <;> simp <;>
        (have e : (L.mem s (peAF t i)).bv.toNat = (L.mem s (peAF t i)).val := rfl) <;> omega
    obtain ⟨d, -⟩ := he hreach i hi
    have g := utDescTabA d b0 b1 (by omega)
    refine ⟨asid, _, _, p, Or.inr ⟨hm, by rw [esh]; exact g.2.symm, by omega, ?_⟩⟩
    rw [show sh - 9 + 9 = sh by omega]
    exact hu

/-- **`UtVsClosA` at an R2 state** (module docstring). `named`: no table or root that a cap of `OS` names is
removed. -/
theorem utVsClos_of_r2A (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s)
    (V : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hn : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) {D : Set Fl4SpecA64.ObjRef}
    (named : ∀ x ∈ OS, ∀ t,
      (∃ b, capA st s x = .AsidPool t b) ∨ (∃ m a v, capA st s x = .PageTable t m a v) ∨
        (∃ m a, capA st s x = .Pml4 t m a) ∨ (∃ l m a v, capA st s x = .Ept t l m a v) ∨
        (∃ m a, capA st s x = .HighVSpace t m a) → specPtr t ∉ D) :
    UtVsClosA D Pp Tb Y X T2 Sh2 (L.mem s) (L.ksb s) σ := by
  have rootNamed : ∀ asid raw, ActiveAsidRoot st Pp' s asid raw → specPtr (untagA raw) ∉ D := by
    intro asid raw h
    obtain ⟨x, hx, c⟩ := R.core.root.backed asid raw h
    have hun : (raw &&& ~~~3#u64) = untagA raw := rfl
    rw [hun] at c
    refine named x hx _ ?_
    rcases c with ⟨-, c⟩ | ⟨-, va, c⟩ | ⟨-, c⟩
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, c⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, c⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, c⟩)))
  have tabNamed : ∀ tag asid sh va t, S1aPath st Pp' n s tag asid sh va t → sh < s1aTopShift tag n →
      specPtr t ∉ D := by
    intro tag asid sh va t p hlt
    obtain ⟨x, hx, va', c, -⟩ := R.paths.children tag asid sh va t p hlt
    exact named x hx t (Or.inr (Or.inl ⟨_, _, _, c⟩))
  refine
    { tpool := fun hi hhi hne => ?_
      ent := fun p _ _ ha lo hlo hne => ?_
      tab := fun tag sh q _ path h12 hnode i hi b0 b1 hm => ?_
      s2root := fun r ha _ i hi hitop b0 b1 hm => ?_
      s2pt := fun t hreach ht h12 i hi b0 b1 hm => ?_ }
  · have hat : wa (L.ksb s) (AtOff hi) = atAF (L.ksb s) hi := by
      unfold AtOff atAF
      have h127 : (hi &&& 127#u64) = hi := UScalar.eq_of_val_eq (by
        rw [and_maskA hi 7 _ rfl]; exact Nat.mod_eq_of_lt (by omega))
      rw [h127]
    obtain ⟨-, -, -, x, hx, base, c, -⟩ :=
      R.poolCaps.present hi hhi _ (show L.mem s (wa (L.ksb s) (AtOff hi)) = L.mem s (atAF (L.ksb s) hi) by
        rw [hat]) hne
    exact named x hx _ (Or.inl ⟨_, c⟩)
  · obtain ⟨hpne, hi, hhi, htab⟩ := ha
    have hlov := hlo
    have hA : ActiveAsidRootA (L.mem s) (L.ksb s) {p}
        (⟨BitVec.ofNat 64 (hi.val * 512 + lo.val)⟩ : U64) (L.mem s (peAF p lo)) := by
      have hav : (⟨BitVec.ofNat 64 (hi.val * 512 + lo.val)⟩ : U64).val = hi.val * 512 + lo.val := by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨hi, lo, hhi, hlo, hav, p, rfl, hpne, htab, rfl, hne⟩
    exact rootNamed _ _ (utActiveAsid_p1A R hA)
  · obtain ⟨asid, va, p, inv⟩ := utS1aPath_of_vsPathA R E path
    have hch : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag (sh - 9) (dTabA (L.mem s (peAF q i))) := by
      have h3 := utAnd3A _ b0 b1
      exact .child path hnode h12 hi h3
    obtain ⟨asid', va', p', inv'⟩ := utS1aPath_of_vsPathA R E hch
    rcases inv' with ⟨-, h39, -⟩ | ⟨ht2, h30, -⟩ | ⟨hlt, -⟩
    · rcases inv with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨hlt, -⟩
      · omega
      · omega
      · have : s1aTopShift tag n ≤ 39 := by unfold s1aTopShift; split_ifs <;> omega
        omega
    · rcases inv with ⟨ht0, h, -⟩ | ⟨-, h, -⟩ | ⟨hlt, -⟩
      · rw [ht0] at ht2; exact absurd ht2 (by decide)
      · omega
      · have : s1aTopShift tag n = 30 := by
          rw [ht2]; unfold s1aTopShift
          rw [ite_eq_right (by decide), ite_eq_left rfl]
        omega
    · exact tabNamed _ _ _ _ _ p' hlt
  · have h3 := utAnd3A _ b0 b1
    have hch : S2ReachA Pp X T2 Sh2 (L.mem s) σ (dTabA (L.mem s (peAF r i))) := .stepRoot ha hitop h3 hm
    obtain ⟨asid, sh, va, p, inv⟩ := utS1aPath_of_s2ReachA R V E hn hch
    rcases inv with ⟨hX, -, -⟩ | ⟨-, -, hlt, -⟩
    · exact absurd rfl (E.t2x _ hm _ hX).1
    · exact tabNamed _ _ _ _ _ p hlt
  · have h3 := utAnd3A _ b0 b1
    have hch : S2ReachA Pp X T2 Sh2 (L.mem s) σ (dTabA (L.mem s (peAF t i))) := .stepPt hreach ht h12 hi h3 hm
    obtain ⟨asid, sh, va, p, inv⟩ := utS1aPath_of_s2ReachA R V E hn hch
    rcases inv with ⟨hX, -, -⟩ | ⟨-, -, hlt, -⟩
    · exact absurd rfl (E.t2x _ hm _ hX).1
    · exact tabNamed _ _ _ _ _ p hlt

end

end Fl4ProofsA64.P3
