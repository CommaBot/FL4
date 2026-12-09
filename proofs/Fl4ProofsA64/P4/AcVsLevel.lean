/-
P4 (DESIGN.md §9), S4b, AArch64: **`JStage3EntryA ⇒` the shift of a reached VSpace table is unique** (`lvUniq_of_entry`).

`VsReach σ q sh` (`AcVsDefs`) closes the walk over the spec state: an ASID pool (shift `0`), the root a pool entry names (shift
`rootShift`), the table a `pageTablePTE` of a reached table names (shift `sh - 9`). The consumer (S4b's map assembly,
`MapPre.edges`) needs `VsReach σ q sh → VsReach σ q sh' → sh = sh'`.

**Proof.** `VsNode`: the five kinds of a reached object, each with the concrete side that fixes its shift:
(1) an active ASID pool of `Z.Pp` (shift 0); (2) a Stage-1 table `t ∈ Z.S1` on a `VsPathA` (shift `39 - 9 * Lv t`, by
`VsRelA.path_props`); (3) an active high window `y ∈ Z.Y` (shift `highGeom.topShift`); (4) an active Stage-2 root (shift
`s2Geom.topShift`); (5) a reachable Stage-2 table `t ∈ Z.T2` (shift `Z.Sh2 t`). `vsReach_node` is the induction on `VsReach`
(`VsRelA` for Stage-1 entries and the pool entries, `ExtVsRelA` for the Stage-2 / window entries); `vsNode_unique` compares
two nodes at the same `q` (the spec object kinds tell (1), (2)/(5), (3), (4) apart, `ExtVsRelA.pgd` tells (2) from (5),
`specPtr_inj` identifies the table).

Named premise: `hI : fl4A64Platform.s2IpaBits = 40` **[P]** (makes `s2Geom.topMask = 1023`, so every entry of a Stage-2 root is
walked by `ExtVsRelA.s2root`). No other premise.
-/
import Fl4ProofsA64.P4.AcVsBridge3

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Small facts -/

/-- A `Fin n` index is the value of a `U64` (`n ≤ 2^64`). -/
theorem u64_of_fin {n : Nat} (hn : n ≤ 2 ^ 64) (i : Fin n) :
    ∃ (u : U64) (h : u.val < n), (⟨u.val, h⟩ : Fin n) = i := by
  have hv : (⟨BitVec.ofNat 64 i.val⟩ : U64).val = i.val := by
    show (BitVec.ofNat 64 i.val).toNat = i.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hn)
  exact ⟨⟨BitVec.ofNat 64 i.val⟩, by rw [hv]; exact i.isLt, Fin.ext hv⟩

/-- An entry of a page table object is `ptApply` at a `U64` index below 512. -/
theorem pteIn_pt {t : PT} {e : PTE} (h : PteIn (.archObj (.pageTable t)) e) :
    ∃ i : U64, i.val < 512 ∧ ptApply t i.bv = e := by
  cases t with
  | vsRootPT f =>
    obtain ⟨i, rfl⟩ := h
    have hi : i.toNat < 512 := by
      have h9 : 2 ^ vsIndexLen = 512 := by rw [vsIndexLen_eq]; norm_num
      have := i.isLt
      rw [h9] at this
      exact this
    have hv : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 512 := by
      show (BitVec.ofNat 64 i.toNat).toNat < 512
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    refine ⟨⟨BitVec.ofNat 64 i.toNat⟩, hv, ?_⟩
    simp only [ptApply]
    change f (ucast vsIndexLen (BitVec.ofNat 64 i.toNat)) = _
    rw [show ucast vsIndexLen (BitVec.ofNat 64 i.toNat) = i from
      setWidth_ofNat_fin (by rw [vsIndexLen_eq]; norm_num) i]
  | normalPT f =>
    obtain ⟨i, rfl⟩ := h
    have hi : i.toNat < 512 := by
      have := i.isLt
      simpa [ptIndexLen] using this
    have hv : (⟨BitVec.ofNat 64 i.toNat⟩ : U64).val < 512 := by
      show (BitVec.ofNat 64 i.toNat).toNat < 512
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    refine ⟨⟨BitVec.ofNat 64 i.toNat⟩, hv, ?_⟩
    simp only [ptApply]
    change f (ucast ptIndexLen (BitVec.ofNat 64 i.toNat)) = _
    rw [show ucast ptIndexLen (BitVec.ofNat 64 i.toNat) = i from
      setWidth_ofNat_fin (by simp [ptIndexLen]) i]

theorem pow_asidRep : (2 : Nat) ^ asidRepLen = 65536 := rfl
theorem pow_asidLow : (2 : Nat) ^ asidLowLen = 512 := rfl
theorem pow_asidHigh : (2 : Nat) ^ asidHighLen = 128 := rfl

/-- The ASID `hi * 512 + lo` splits into its high and low bits. -/
theorem asid_split {hi lo : Nat} (h1 : hi < 128) (h2 : lo < 512) :
    asidHighBitsOf (BitVec.ofNat 16 (hi * 512 + lo)) = BitVec.ofNat 7 hi ∧
    asidLowBitsOf (BitVec.ofNat 16 (hi * 512 + lo)) = BitVec.ofNat 9 lo := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    unfold asidHighBitsOf asidLowBits ucast
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    simp only [pow_asidRep, pow_asidLow, pow_asidHigh, Nat.reducePow]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold asidLowBitsOf ucast
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [pow_asidRep, pow_asidLow, Nat.reducePow]
    omega

theorem highGeom_topShift : highGeom.topShift = 30 := rfl

theorem rootShift_pt (pt : PT) : rootShift (some (.archObj (.pageTable pt))) = 39 := by
  show ptBitsLeft maxPtLevel = 39
  have := ptBitsLeft_lvA (l := 3) (by omega)
  exact this

/-! ## The nodes -/

section
variable {Z : XSetsA}

/-- **A reached object, with the data that fixes its shift** (module docstring). -/
def VsNode (Z : XSetsA) (mem : U64 → U64) (ksb : U64) (σ : State Unit) (q : ObjRef) (sh : Nat) : Prop :=
  (∃ p ∈ Z.Pp, q = specPtr p ∧ ActivePoolA mem ksb p ∧ sh = 0) ∨
  (∃ t ∈ Z.S1, q = specPtr t ∧ ∃ tag, (tag = 0#u64 ∨ tag = 2#u64) ∧ VsPathA Z.Pp Z.S1 Z.Y mem ksb tag sh t) ∨
  (∃ y ∈ Z.Y, q = specPtr y ∧ sh = highGeom.topShift ∧ ActiveHighRootA mem ksb Z.Pp y) ∨
  (∃ r, ActiveS2RootA Z.Pp Z.X σ r ∧ q = specPtr r ∧ sh = s2Geom.topShift) ∨
  (∃ t ∈ Z.T2, q = specPtr t ∧ S2ReachA Z.Pp Z.X Z.T2 Z.Sh2 mem σ t ∧ sh = Z.Sh2 t)

/-- A pool word is an `ActiveAsidRootA` at some ASID. -/
theorem activeAsidRoot_of {mem : U64 → U64} {ksb : U64} {Pp : Set U64} {p lo : U64} (hp : p ∈ Pp)
    (hact : ActivePoolA mem ksb p) (hlo : lo.val < 512) (hne : mem (peAF p lo) ≠ 0#u64) :
    ∃ asid, ActiveAsidRootA mem ksb Pp asid (mem (peAF p lo)) := by
  obtain ⟨hp0, i, hi, hmi⟩ := hact
  refine ⟨⟨BitVec.ofNat 64 (i.val * 512 + lo.val)⟩, i, lo, hi, hlo, ?_, p, hp, hp0, hmi, rfl, hne⟩
  show (BitVec.ofNat 64 (i.val * 512 + lo.val)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The `VsNode` of a reached object. -/
theorem vsReach_node {mem : U64 → U64} {ksb : U64} {σ : State Unit}
    (R : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y mem ksb σ) (E : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 mem σ)
    (hI : s2Geom.topMask = 1023) {q : ObjRef} {sh : Nat} (h : VsReach σ q sh) : VsNode Z mem ksb σ q sh := by
  induction h with
  | pool hi p f hp hf =>
    left
    let i : U64 := ⟨BitVec.ofNat 64 hi.toNat⟩
    have hival : i.val = hi.toNat := by
      show (BitVec.ofNat 64 hi.toNat).toNat = hi.toNat
      rw [BitVec.toNat_ofNat]
      have h128 : hi.toNat < 128 := hi.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : i.val < 128 := by rw [hival]; exact hi.isLt
    have e7 : BitVec.ofNat 7 i.val = hi := by rw [hival]; simp
    have ht := R.table i hlt
    rw [e7, hp] at ht
    unfold optPtrA at ht
    split at ht
    · cases ht
    · rename_i hne
      exact ⟨_, R.tmem i hlt hne, (Option.some.inj ht), ⟨hne, i, hlt, rfl⟩, rfl⟩
  | root pl sh r ko hr hk hpe ih =>
    rcases ih with ⟨p0, hp0, rfl, hact, -⟩ | ⟨t, ht, rfl, tag, -, hpath⟩ | ⟨y, hy, rfl, -, -⟩ |
      ⟨r0, hAS, rfl, -⟩ | ⟨t, ht, rfl, -, -⟩
    · obtain ⟨f, hkf, hfp⟩ := R.pool p0 hp0
      rw [hkf] at hk
      have hko : ko = .archObj (.asidPool f) := (Option.some.inj hk).symm
      subst hko
      obtain ⟨lo', hlo'⟩ := hpe
      let lo : U64 := ⟨BitVec.ofNat 64 lo'.toNat⟩
      have hlov : lo.val = lo'.toNat := by
        show (BitVec.ofNat 64 lo'.toNat).toNat = lo'.toNat
        rw [BitVec.toNat_ofNat]
        have h512 : lo'.toNat < 512 := lo'.isLt
        exact Nat.mod_eq_of_lt (by omega)
      have hlo512 : lo.val < 512 := by rw [hlov]; exact lo'.isLt
      have elo : BitVec.ofNat 9 lo.val = lo' := by rw [hlov]; simp
      have hf := hfp hact lo hlo512
      rw [elo, hlo'] at hf
      have hkind := R.kind p0 hp0 hact lo hlo512
      generalize hw : mem (peAF p0 lo) = w' at hf hkind
      unfold poolEntA at hf
      split at hf
      · cases hf
      · rename_i hne
        have hr : r = specPtr (untagA w') := by
          have := Option.some.inj hf
          cases this
          rfl
        subst hr
        rcases hkind with h0 | ⟨ht0, hT, -⟩ | ⟨ht1, hx⟩ | ⟨ht2, hy⟩
        · exact absurd h0 hne
        · right; left
          refine ⟨untagA w', hT, rfl, 0#u64, Or.inl rfl, ?_⟩
          obtain ⟨pt, hkpt, -, -⟩ := R.pt _ hT
          rw [hkpt, rootShift_pt]
          have hu := untagA_of ht0
          obtain ⟨asid, hAA⟩ := activeAsidRoot_of hp0 hact hlo512 (by rw [hw]; exact hne)
          rw [hw] at hAA
          rw [hu]
          exact VsPathA.native hAA ht0 (by rw [← hu]; exact hT)
        · right; right; right; left
          obtain ⟨es, hkes, -⟩ := E.s2root _ hx
          obtain ⟨hp0ne, i, hi, hmi⟩ := hact
          have hnz : i.val * 512 + lo.val ≠ 0 := by
            intro h0
            have hi0 : i.val = 0 := by omega
            have hlo0 : lo.val = 0 := by omega
            have i0 : i = 0#u64 := by apply UScalar.eq_of_val_eq; rw [hi0]; rfl
            have lo0 : lo = 0#u64 := by apply UScalar.eq_of_val_eq; rw [hlo0]; rfl
            subst i0
            have h1 := R.asid0 (by rw [hmi]; exact hp0ne)
            rw [hmi] at h1
            rw [lo0] at hw
            exact hne (by rw [← hw]; exact h1)
          obtain ⟨hsplit1, hsplit2⟩ := asid_split (hi := i.val) (lo := lo.val) hi hlo512
          refine ⟨_, ⟨hx, BitVec.ofNat 16 (i.val * 512 + lo.val), p0, f, ?_, hp0, ?_, hkf, ?_⟩, rfl, ?_⟩
          · rw [BitVec.lt_def, BitVec.toNat_ofNat]
            try rw [pow_asidRep]
            rw [Nat.mod_eq_of_lt (by omega)]
            simpa using Nat.pos_of_ne_zero hnz
          · rw [hsplit1]
            have ht := R.table i hi
            rw [hmi] at ht
            rw [ht]
            unfold optPtrA
            rw [if_neg hp0ne]
          · rw [hsplit2, elo, hlo']
          · rw [hkes]; rfl
        · right; right; left
          obtain ⟨l1, hkl, -⟩ := R.high _ hy
          obtain ⟨asid, hAA⟩ := activeAsidRoot_of hp0 hact hlo512 (by rw [hw]; exact hne)
          rw [hw] at hAA
          exact ⟨untagA w', hy, rfl, by rw [hkl]; rfl, ⟨asid, w', hAA, ht2, rfl⟩⟩
    · obtain ⟨pt, hkpt, -⟩ := R.pt t ht
      rw [hkpt] at hk
      obtain rfl := Option.some.inj hk
      exact False.elim hpe
    · obtain ⟨l1, hkl, -⟩ := R.high y hy
      rw [hkl] at hk
      obtain rfl := Option.some.inj hk
      exact False.elim hpe
    · obtain ⟨es, hkes, -⟩ := E.s2root r0 hAS.1
      rw [hkes] at hk
      obtain rfl := Option.some.inj hk
      exact False.elim hpe
    · obtain ⟨pt, hkpt, -⟩ := E.s2pt t ht
      rw [hkpt] at hk
      obtain rfl := Option.some.inj hk
      exact False.elim hpe
  | child q sh ko e p hr hk hpe ht2 hsh hp ih =>
    have hsh' : 12 < sh := by have := hsh; simp only [Fl4SpecA64.pageBits] at this; omega
    rcases ih with ⟨p0, hp0, rfl, -⟩ | ⟨t, ht, rfl, tag, htag, hpath⟩ | ⟨y, hy, rfl, hshy, hAct⟩ |
      ⟨r0, hAS, rfl, hshr⟩ | ⟨t, ht, rfl, hreach, hsht⟩
    · obtain ⟨f, hkf, -⟩ := R.pool p0 hp0
      rw [hkf] at hk
      obtain rfl := Option.some.inj hk
      exact False.elim hpe
    · obtain ⟨pt, hkpt, -, hrel⟩ := R.pt t ht
      rw [hkpt] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨i', hi', rfl⟩ := pteIn_pt hpe
      have hrel' := hrel ⟨tag, sh, htag, hpath⟩ i' hi'
      generalize ptApply pt i'.bv = pte at hrel' ht2 hp
      cases pte with
      | invalidPTE => simp [PTE.isPageTablePTE] at ht2
      | pagePTE _ _ _ _ => simp [PTE.isPageTablePTE] at ht2
      | pageTablePTE ppn =>
        obtain ⟨hk3, hb0, hb1, ha44, hppn, hdTb, hdLv⟩ := hrel'
        rw [hppn, pptrFromPte_tabA _ ha44] at hp
        subst hp
        right; left
        exact ⟨dTabA (mem (peAF t i')), hdTb, rfl, tag, htag,
          VsPathA.child hpath (Or.inl ht) hsh' hi' ((and3_bitsA _).2 ⟨hb0, hb1⟩)⟩
    · obtain ⟨l1, hkl, hrel⟩ := R.high y hy
      rw [hkl] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨i0, hf⟩ := hpe
      obtain ⟨u, hu, hue⟩ := u64_of_fin (by norm_num) i0
      have hrel' := hrel hAct u hu
      rw [hue] at hrel'
      subst hf
      generalize l1 i0 = pte at hrel' ht2 hp
      cases pte with
      | invalidPTE => simp [PTE.isPageTablePTE] at ht2
      | pagePTE _ _ _ _ => simp [PTE.isPageTablePTE] at ht2
      | pageTablePTE ppn =>
        obtain ⟨hk3, hb0, hb1, ha44, hppn, hdTb, hdLv⟩ := hrel'
        rw [hppn, pptrFromPte_tabA _ ha44] at hp
        subst hp
        right; left
        obtain ⟨asid, raw, hAA, htg, hu'⟩ := hAct
        have P0 : VsPathA Z.Pp Z.S1 Z.Y mem ksb 2#u64 30 (wa (untagA raw) 4096#u64) :=
          VsPathA.high hAA htg (by rw [hu']; exact hy)
        rw [hu'] at P0
        rw [hshy, highGeom_topShift]
        exact ⟨dTabA (mem (peAF (wa y 4096#u64) u)), hdTb, rfl, 2#u64, Or.inr rfl,
          VsPathA.child P0 (Or.inr ⟨y, hy, rfl⟩) (by norm_num) hu ((and3_bitsA _).2 ⟨hb0, hb1⟩)⟩
    · obtain ⟨es, hkes, hdesc⟩ := E.s2root r0 hAS.1
      rw [hkes] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨i0, hf⟩ := hpe
      obtain ⟨u, hu, hue⟩ := u64_of_fin (by norm_num) i0
      have hlt : u.val < s2Geom.topMask + 1 := by rw [hI]; omega
      obtain ⟨hdr, -⟩ := hdesc hAS u hu hlt
      rw [hue] at hdr
      subst hf
      generalize es i0 = pte at hdr ht2 hp
      cases pte with
      | invalidPTE => simp [PTE.isPageTablePTE] at ht2
      | pagePTE _ _ _ _ => simp [PTE.isPageTablePTE] at ht2
      | pageTablePTE ppn =>
        obtain ⟨h12, hb0, hb1, ha44, hppn, hG⟩ := hdr
        rw [hppn, pptrFromPte_tabA _ ha44] at hp
        subst hp
        right; right; right; right
        rw [hshr]
        exact ⟨_, hG.1, rfl, S2ReachA.stepRoot hAS hlt ((and3_bitsA _).2 ⟨hb0, hb1⟩) hG.1, hG.2.symm⟩
    · obtain ⟨pt, hkpt, hty, he⟩ := E.s2pt t ht
      rw [hkpt] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨i', hi', rfl⟩ := pteIn_pt hpe
      obtain ⟨hdr, -⟩ := he hreach i' hi'
      generalize ptApply pt i'.bv = pte at hdr ht2 hp
      cases pte with
      | invalidPTE => simp [PTE.isPageTablePTE] at ht2
      | pagePTE _ _ _ _ => simp [PTE.isPageTablePTE] at ht2
      | pageTablePTE ppn =>
        obtain ⟨h12, hb0, hb1, ha44, hppn, hG⟩ := hdr
        rw [hppn, pptrFromPte_tabA _ ha44] at hp
        subst hp
        right; right; right; right
        rw [hsht]
        exact ⟨_, hG.1, rfl, S2ReachA.stepPt hreach ht h12 hi' ((and3_bitsA _).2 ⟨hb0, hb1⟩) hG.1, hG.2.symm⟩

/-! ## Uniqueness -/

/-- The object class: pool, page table, high window, Stage-2 root, other. -/
def objCls : KernelObject → Nat
  | .archObj (.asidPool _) => 0
  | .archObj (.pageTable _) => 1
  | .archObj (.ext (.highVSpace _)) => 2
  | .archObj (.ext (.stage2Root _)) => 3
  | _ => 4

/-- A node's object class, and what fixes its shift. -/
theorem vsNode_cls {mem : U64 → U64} {ksb : U64} {σ : State Unit}
    (R : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y mem ksb σ) (E : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 mem σ)
    {q : ObjRef} {sh : Nat} (h : VsNode Z mem ksb σ q sh) :
    ∃ ko, σ.kheap q = some ko ∧
      ((objCls ko = 0 ∧ sh = 0) ∨
       (objCls ko = 1 ∧ ((∃ t ∈ Z.S1, q = specPtr t ∧ sh = 39 - 9 * Z.Lv t) ∨
          (∃ t ∈ Z.T2, q = specPtr t ∧ sh = Z.Sh2 t))) ∨
       (objCls ko = 2 ∧ sh = highGeom.topShift) ∨ (objCls ko = 3 ∧ sh = s2Geom.topShift)) := by
  rcases h with ⟨p, hp, rfl, -, rfl⟩ | ⟨t, ht, rfl, tag, htag, hpath⟩ | ⟨y, hy, rfl, rfl, -⟩ |
    ⟨r, hAS, rfl, rfl⟩ | ⟨t, ht, rfl, -, rfl⟩
  · obtain ⟨f, hk, -⟩ := R.pool p hp
    exact ⟨_, hk, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨pt, hk, -⟩ := R.pt t ht
    refine ⟨_, hk, Or.inr (Or.inl ⟨rfl, Or.inl ⟨t, ht, rfl, ?_⟩⟩)⟩
    obtain ⟨-, hc⟩ := R.path_props hpath
    rcases hc with ⟨-, -, hsh⟩ | ⟨-, -, y, hy, -, hteq⟩
    · exact hsh
    · exact absurd (hteq ▸ ht) (R.ytb y hy)
  · obtain ⟨l1, hk, -⟩ := R.high y hy
    exact ⟨_, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · obtain ⟨es, hk, -⟩ := E.s2root r hAS.1
    exact ⟨_, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · obtain ⟨pt, hk, -⟩ := E.s2pt t ht
    exact ⟨_, hk, Or.inr (Or.inl ⟨rfl, Or.inr ⟨t, ht, rfl, rfl⟩⟩)⟩

/-- Two nodes at one object have one shift. -/
theorem vsNode_unique {mem : U64 → U64} {ksb : U64} {σ : State Unit}
    (R : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y mem ksb σ) (E : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 mem σ)
    {q : ObjRef} {sh sh' : Nat} (h : VsNode Z mem ksb σ q sh) (h' : VsNode Z mem ksb σ q sh') : sh = sh' := by
  obtain ⟨ko, hk, c⟩ := vsNode_cls R E h
  obtain ⟨ko', hk', c'⟩ := vsNode_cls R E h'
  have hko : ko = ko' := Option.some.inj (hk.symm.trans hk')
  subst hko
  rcases c with ⟨e, rfl⟩ | ⟨e, d⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
  rcases c' with ⟨e', rfl⟩ | ⟨e', d'⟩ | ⟨e', rfl⟩ | ⟨e', rfl⟩ <;>
  first | rfl | (exfalso; omega) | skip
  rcases d with ⟨t, ht, hq, hs⟩ | ⟨t, ht, hq, hs⟩ <;> rcases d' with ⟨t', ht', hq', hs'⟩ | ⟨t', ht', hq', hs'⟩
  · have := specPtr_inj (hq.symm.trans hq')
    subst this; rw [hs, hs']
  · have := specPtr_inj (hq.symm.trans hq')
    subst this
    exact absurd (Or.inr (Or.inl ht) : t ∈ VsPtA Z.Pp Z.S1 Z.Y) (E.pgd t (Or.inl ht')).1
  · have := specPtr_inj (hq.symm.trans hq')
    subst this
    exact absurd (Or.inr (Or.inl ht') : t ∈ VsPtA Z.Pp Z.S1 Z.Y) (E.pgd t (Or.inl ht)).1
  · have := specPtr_inj (hq.symm.trans hq')
    subst this; rw [hs, hs']

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The shift of a reached VSpace table is unique** (module docstring; premise `hI` [P]). -/
theorem lvUniq_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    ∀ {q : ObjRef} {sh sh' : Nat}, VsReach σ q sh → VsReach σ q sh' → sh = sh' := by
  intro q sh sh' h h'
  have gm : Fl4SpecA64.s2Geom.topMask = 1023 := by unfold Fl4SpecA64.s2Geom; rw [hI]; rfl
  exact vsNode_unique X.j.1.vs X.j.1.ext (vsReach_node X.j.1.vs X.j.1.ext gm h) (vsReach_node X.j.1.vs X.j.1.ext gm h')

end

end

end Fl4ProofsA64.P4
