/-
P3 (aarch64, A64-P3 ExtVsA gen 1): **the Ext unmap tops and the combined Stage-1 / Stage-2 / high tops** (module
docstring of `P3/ExtVsUnmapA` for the parts; this module puts them together).

* `ept_unmapE` / `ept_unmap_tableE` (`ept::unmap` / `ept::unmap_table`, any ASID, against `extUnmapPage .stage2` /
  `extUnmapTable .stage2`); `unmap_page_hiE` / `unmap_page_table_hiE` (the `ROOT_HIGH` branches of
  `vspace::unmap_page` / `unmap_page_table`); `unmap_page_table_s2E` (its `ROOT_S2` branch is `ept::unmap_table`).
* **`unmap_page_tableXE`**: FL4's `unmap_page_table` against `fl4FinaliseCap` of a final mapped page table cap, all
  three root kinds, no `hS1` (`fl4FinaliseCap_pt_splitX`; Stage-1 / none by VS gen 4's `unmap_page_tableA`).
* (gen 3) **`unmap_frameXE`**: the `Cap::Frame` arm's unmap (`is_ept ? ept::unmap : unmap_page`) against
  `fl4FinaliseCap` of the frame's abstract cap (`absFrameE`: the spec's `stage2FrameCap` for `is_ept`, l4v's
  `frameCap` otherwise), **with no premise**: `unmap_frame_eptXE` (`ept::unmap` ↔ `extUnmapPage .stage2`, any ASID)
  and `unmap_frame_s1XE` (`unmap_page` ↔ the plain frame's three-way split `fl4FinaliseCap_frame_splitX`: Stage-1 /
  none by VS gen 4's `unmap_pageA`; a high window by `unmap_page_hiE` at `HIGH_L0_INDEX`, and below index 256 by
  `unmap_page_hiLoE` — FL4's walk stops at the zero level-0 entry, `ExtVsRelA.wlo`, the spec's `extVaOk` guard finds
  nothing; a Stage-2 root by `unmap_page_s2E` — FL4's `unmap_root` takes no `ROOT_S2`, the spec does nothing).
  The plain frame's address is a Stage-1 or a window address (`VaOkE`, a lemma hypothesis from the map checks, as
  `hX` / `hT`), so its level-0 index is `< 256` or `511` (`vaIdxE`). (S3 gen 18: `VaOkE` and `absFrameE` moved to
  `P3/StateRelA` / `P3/CapRelA`; at `JAtZA` the hypothesis is `JAtZA.vaOkE`, and `absCapA` of a frame is `absFrameE`.)

(S3 gen 26, ruling Q4) The `…XGE` tops expose FL4's continuation as one flush of the entry's arch state (`FlushE`,
`ArchFlE`; was `ArchContE`, its corollary `ArchFlE.cont`), so the whole-step tops can relate the returned arch state.

Named premises: **`S2IpaE ar a` [P]** (`Arch::s2_ipa_bits` returns the platform's IPA size). No [J], no [W]
(gen 1's [J] `FrameKindE` was eliminated in gen 3 by the Architect's ruling (b′): the spec's `stage2FrameCap`).
-/
import Fl4ProofsA64.P3.ExtVsUnmapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **[P] The arch's Stage-2 IPA size is the platform's** (`Arch::s2_ipa_bits`, read by `ept::unmap` /
`unmap_table` from the arch state, is `fl4A64Platform.s2IpaBits`; A64 P1's `ArchPlat.s2_ipa_bits_const` [P] is its
constancy). -/
abbrev S2IpaE {A : Type} (ar : machine.Arch A) (a : A) : Prop :=
  ∃ n : U64, ar.s2_ipa_bits a = ok n ∧ n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits

/-- Such an address has level-0 index `< 256` (Stage-1) or `HIGH_L0_INDEX = 511` (the window). -/
theorem vaIdxE {va : U64} (h : VaOkE va) : (idxA va 39#u64).val < 256 ∨ idxA va 39#u64 = 511#u64 := by
  have e39 : (39#u64 : U64).val = 39 := rfl
  rcases h with h | ⟨h1, h2⟩
  · left
    rw [idxA_val, e39]
    simp only [Nat.reducePow]
    omega
  · right
    apply UScalar.eq_of_val_eq
    rw [idxA_val, e39, show (511#u64 : U64).val = 511 from rfl]
    simp only [Nat.reducePow]
    omega

/-- At `HIGH_L0_INDEX` the spec's high-window guard holds. -/
theorem extVaOk_hiE {va : U64} (hva : idxA va 39#u64 = 511#u64) : Fl4SpecA64.extVaOk .high va.bv := by
  unfold Fl4SpecA64.extVaOk
  refine Or.inr ?_
  have h := congrArg UScalar.val hva
  rw [idxA_val, show (39#u64 : U64).val = 39 from rfl, show (511#u64 : U64).val = 511 from rfl] at h
  show (va.bv.toNat >>> 39) % 512 = 511
  rw [Nat.shiftRight_eq_div_pow]
  exact h

/-- Below level-0 index 256 it fails. -/
theorem extVaOk_loE {va : U64} (hlo : (idxA va 39#u64).val < 256) : ¬ Fl4SpecA64.extVaOk .high va.bv := by
  unfold Fl4SpecA64.extVaOk
  rintro (h | h)
  · exact h rfl
  · rw [idxA_val, show (39#u64 : U64).val = 39 from rfl] at hlo
    change (va.bv.toNat >>> 39) % 512 = 511 at h
    rw [Nat.shiftRight_eq_div_pow] at h
    change va.val / 2 ^ 39 % 512 = 511 at h
    omega

theorem asidRootKind_ofE {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid} {r : Fl4SpecA64.ObjRef}
    (hv : Fl4SpecA64.vspaceForAsid a σ = some r) : Fl4SpecA64.asidRootKind σ a = some (Fl4SpecA64.rootKindAt σ r) := by
  unfold Fl4SpecA64.asidRootKind; rw [hv]; rfl

theorem hs1_ofE {σ : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Asid}
    (hn : Fl4SpecA64.asidRootKind σ a = none ∨ Fl4SpecA64.asidRootKind σ a = some .stage1) :
    ∀ r, Fl4SpecA64.vspaceForAsid a σ = some r → Fl4SpecA64.rootKindAt σ r = .stage1 := fun r hr => by
  rw [asidRootKind_ofE hr] at hn
  rcases hn with h | h
  · cases h
  · exact Option.some.inj h

theorem wsub1E {x : U64} (h : 1 ≤ x.val) : (core.num.U64.wrapping_sub x 1#u64).val = x.val - 1 := by
  have hx : x.val ≤ 18446744073709551615 := by scalar_tac
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega

theorem frameBitsE (sz : capability.FrameSize) : capability.FrameSize.bits sz = ok (psA sz) := by cases sz <;> rfl

/-- (gen 23) **FL4's continuation after an Ext unmap's zero write is an arch step**: it keeps the store state (its
flush, or nothing). Exposed by the `…XGE` tops for `P3/FinVsA`. -/
def ArchContE {S A : Type} (fk : S → Result (S × A)) : Prop :=
  ∀ s1, ∃ fa : Result A, fk s1 = (do let a1 ← fa; ok (s1, a1))

theorem archContE_bind {S A : Type} (fa : Result A) : ArchContE (fun s1 : S => do let a1 ← fa; ok (s1, a1)) :=
  fun _ => ⟨fa, rfl⟩

theorem archContE_ok {S A : Type} (a : A) : ArchContE (fun s1 : S => ok (s1, a)) :=
  fun _ => ⟨ok a, by rw [bind_ok]⟩

/-- (gen 26, ruling Q4) **The Ext unmaps' arch step is one flush** (or none): `invalidate_stage2_page` /
`invalidate_stage2_vmid` (`ept::unmap` / `unmap_table`), `invalidate_high_page` / `invalidate_high_vspace` (the
`ROOT_HIGH` branches). `P3/VsMapJA`'s `ArchKeepsA` [P] keeps the arch relation across each (`P3/UnmapTopJA`). -/
def FlushE {A : Type} (ar : machine.Arch A) (a : A) (fa : Result A) : Prop :=
  fa = ok a ∨ (∃ asid va : U64, fa = ar.invalidate_stage2_page a asid va) ∨
    (∃ asid : U64, fa = ar.invalidate_stage2_vmid a asid) ∨ (∃ va : U64, fa = ar.invalidate_high_page a va) ∨
    ∃ y : U64, fa = ar.invalidate_high_vspace a y

/-- (gen 26, ruling Q4) **`ArchContE` with the arch step a flush of `a`** (`FlushE`): exposed by the `…XGE` tops so
the whole-step tops conclude `JAtZAX` at FL4's returned arch state. -/
def ArchFlE {S A : Type} (ar : machine.Arch A) (a : A) (fk : S → Result (S × A)) : Prop :=
  ∀ s1, ∃ fa : Result A, FlushE ar a fa ∧ fk s1 = (do let a1 ← fa; ok (s1, a1))

theorem ArchFlE.cont {S A : Type} {ar : machine.Arch A} {a : A} {fk : S → Result (S × A)} (h : ArchFlE ar a fk) :
    ArchContE fk := fun s1 => (h s1).imp fun _ h => h.2

theorem archFlE_bind {S A : Type} {ar : machine.Arch A} {a : A} {fa : Result A} (h : FlushE ar a fa) :
    ArchFlE ar a (fun s1 : S => do let a1 ← fa; ok (s1, a1)) := fun _ => ⟨fa, h, rfl⟩

theorem archFlE_ok {S A : Type} {ar : machine.Arch A} (a : A) : ArchFlE ar a (fun s1 : S => ok (s1, a)) :=
  fun _ => ⟨ok a, Or.inl rfl, by rw [bind_ok]⟩

theorem flE_s2pageA {A : Type} {ar : machine.Arch A} {a : A} {x y : U64} :
    FlushE ar a (ar.invalidate_stage2_page a x y) := Or.inr (Or.inl ⟨x, y, rfl⟩)
theorem flE_s2vmidA {A : Type} {ar : machine.Arch A} {a : A} {x : U64} :
    FlushE ar a (ar.invalidate_stage2_vmid a x) := Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
theorem flE_hiPageA {A : Type} {ar : machine.Arch A} {a : A} {x : U64} :
    FlushE ar a (ar.invalidate_high_page a x) := Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
theorem flE_hiVsA {A : Type} {ar : machine.Arch A} {a : A} {x : U64} :
    FlushE ar a (ar.invalidate_high_vspace a x) := Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem unmap_root_hiE {s : S} {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 2) :
    vspace.unmap_root st s asid = ok (some (untagA w, true)) := by
  unfold vspace.unmap_root
  rw [h, bind_ok]
  simp only [lift, bind_ok, rtag, rs1, rhigh]
  rw [if_neg (fun e => by rw [(tagNE w 0 0#u64 rfl).1 e] at ht; cases ht), if_pos ((tagNE w 2 2#u64 rfl).2 ht),
    untagE]

/-- `vspace::unmap_page` at a `ROOT_HIGH` raw entry: the walk from the window's level-0 table. -/
theorem unmap_page_hiProgE {A : Type} {ar : machine.Arch A} {a : A} {s : S} {asid w : U64}
    (hr : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht2 : tagA w = 2) (sz : capability.FrameSize) (va ptr : U64) :
    vspace.unmap_page st ar s a sz asid va ptr = (do
    let lu ← vspace.lookup_pt_slot st s (untagA w) va
    let i ← vspace.page_shift sz
    if lu.shift != i then ok (s, a) else do
      let e ← st.read s lu.slot
      let b ← vspace.is_page e lu.shift
      if b then do
        let i1 ← vspace.page_base e lu.shift
        let i2 ← layout.paddr ptr
        if i1 != i2 then ok (s, a) else do
          let s1 ← st.write s lu.slot 0#u64
          let a1 ← ar.invalidate_high_page a va
          ok (s1, a1)
      else ok (s, a)) := by
  unfold vspace.unmap_page
  rw [unmap_root_hiE hr ht2, bind_ok]
  rfl

variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- The Stage-2 walk's start from FL4's `ept::geom` (shared by both Stage-2 tops). -/
theorem s2StartE {n : U64} (hnv : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    ∃ g kk, ept.geom n = ok g ∧ kk ≤ 10 ∧ g.top_mask.val = 2 ^ kk - 1 ∧ g.top_shift.val < 64 ∧
      g.top_shift.val = Fl4SpecA64.s2Geom.topShift ∧
      (core.num.U64.wrapping_sub g.levels 1#u64).val = Fl4SpecA64.s2Geom.levels - 1 ∧
      ∀ (va : U64) (w : U64), (idxME va g.top_shift kk).val < Fl4SpecA64.s2Geom.topMask + 1 ∧
        (Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) va.bv).slot =
          .root (specPtr w) (idxME va g.top_shift kk).val := by
  obtain ⟨g, hg, hts, htm, hlv⟩ := ept_geomE n
  have hg2 : Fl4SpecA64.s2GeomOf n.val = Fl4SpecA64.s2Geom := by rw [hnv]; rfl
  rw [hg2] at hts htm hlv
  obtain ⟨hts', ⟨kk, hkk, hmk⟩, -, hlv', -⟩ := s2GeomNumE
  have hidx : ∀ va : U64, (idxME va g.top_shift kk).val =
      (va.bv.toNat >>> Fl4SpecA64.s2Geom.topShift) % (Fl4SpecA64.s2Geom.topMask + 1) := fun va => by
    rw [idxME_val va _ hkk, hts, hmk, Nat.shiftRight_eq_div_pow, Nat.sub_add_cancel Nat.one_le_two_pow]; rfl
  refine ⟨g, kk, hg, hkk, by rw [htm, hmk], by rw [hts]; rcases hts' with h | h <;> omega, hts, ?_, fun va w => ⟨?_, ?_⟩⟩
  · rw [wsub1E (by rw [hlv]; rcases hlv' with h | h <;> omega), hlv]
  · rw [hidx]; exact Nat.mod_lt _ (by omega)
  · rw [hidx]; rfl

set_option maxHeartbeats 4000000 in
/-- **`ept::unmap` against `extUnmapPage .stage2`** (module docstring). -/
theorem ept_unmapE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va ptr : U64) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_stage2_page a asid va; ok (s1, a1))
      (ept.unmap st ar s a asid va ptr (psA sz) false)
      (Fl4SpecA64.extUnmapPage (Z := Unit) .stage2 (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr ptr) σ) := by
  obtain ⟨r, hr, hok, herr⟩ := spec_ex_fd (ept_findE (st := st) R hX h16)
  unfold ept.unmap
  rw [hr, bind_ok]
  rcases r with w | e
  · dsimp only
    obtain ⟨hwX, hres⟩ := hok w rfl
    obtain ⟨hv, hkd⟩ := extRootResX_okE hres
    obtain ⟨n, hn, hnv⟩ := hIpa
    obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, htop⟩ := s2StartE hnv
    rw [hn, bind_ok]
    obtain ⟨hj, hsl⟩ := htop va w
    have hactW := activeS2RootA_of_vspaceForAsid R hwX hv
    obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) E.goodE (topOkS2E E) va
      (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.s2Geom (specPtr w) va.bv) False 0#u64 (fun h => h.elim) g.top_shift
      (peAF w (idxME va g.top_shift kk)) (core.num.U64.wrapping_sub g.levels 1#u64)
      (Or.inl ⟨Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) va.bv, by rw [hrem]; rfl, hts.symm,
        Or.inr ⟨w, _, hwX, hactW, hj, rfl, hsl, rfl⟩⟩))
    have hlk : ept.lookup_slot st s w va n = ok { slot := lsl, shift := lsh } := by
      unfold ept.lookup_slot
      rw [hg, bind_ok, ept_entry_addrE _ _ _ _ h64 hmk, bind_ok]
      simp only [lift, bind_ok]
      rw [ept_lookup_loopE, hlu, bind_ok]
      all_goals rfl
    rw [hlk, bind_ok]
    simp only [ept_is_leafE, ept_leaf_baseE]
    exact pageTailE (sz := sz) (pptr := ptr) (a := a)
      (fun s1 => do let a1 ← ar.invalidate_stage2_page a asid va; ok (s1, a1)) E.goodE (topOkS2E E)
      (fun x sl sh h => writeS2E R E hK hT (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)))
      (fun x sl sh h => wrS2E E (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)))
      (Or.inl (fun h => by cases h)) hv hkd rfl hpost
  · exact Or.inl ⟨rfl, extUnmapPage_errE (herr e rfl)⟩

set_option maxHeartbeats 4000000 in
/-- **`ept::unmap_table` against `extUnmapTable .stage2`** (module docstring). -/
theorem ept_unmap_tableE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_stage2_vmid a asid; ok (s1, a1))
      (ept.unmap_table st ar s a asid va pt)
      (Fl4SpecA64.extUnmapTable (Z := Unit) .stage2 (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ) := by
  obtain ⟨r, hr, hok, herr⟩ := spec_ex_fd (ept_findE (st := st) R hX h16)
  unfold ept.unmap_table
  rw [hr, bind_ok]
  rcases r with w | e
  · dsimp only
    obtain ⟨hwX, hres⟩ := hok w rfl
    obtain ⟨hv, hkd⟩ := extRootResX_okE hres
    obtain ⟨n, hn, hnv⟩ := hIpa
    obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, htop⟩ := s2StartE hnv
    rw [hn, bind_ok, hg, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨hj, hsl⟩ := htop va w
    have hactW := activeS2RootA_of_vspaceForAsid R hwX hv
    obtain ⟨res, hres', hpost⟩ := spec_ex_fd (ept_unmap_table_loopE (st := st) E.goodE (topOkS2E E) va pt
      (Fl4SpecA64.extFindTableSlot σ Fl4SpecA64.s2Geom (specPtr w) va.bv (specPtr pt)) w g.top_shift g.top_mask
      (core.num.U64.wrapping_sub g.levels 1#u64)
      ⟨kk, hkk, hmk, Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) va.bv, by rw [hrem]; rfl, hts.symm,
        Or.inr ⟨w, _, hwX, hactW, hj, rfl, hsl, rfl⟩⟩)
    rw [hres', bind_ok]
    exact tableTailE (a := a) (fun s1 => do let a1 ← ar.invalidate_stage2_vmid a asid; ok (s1, a1))
      (fun x sl sh h => writeS2E R E hK hT (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)))
      (fun x sl sh h => wrS2E E (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E))) hv hkd rfl hpost
  · exact Or.inl ⟨rfl, extUnmapTable_errE (herr e rfl)⟩

set_option maxHeartbeats 4000000 in
/-- **`vspace::unmap_page` at a `ROOT_HIGH` ASID against `extUnmapPage .high`** (module docstring). -/
theorem unmap_page_hiE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .high) (sz : capability.FrameSize)
    {va : U64} (hva : idxA va 39#u64 = 511#u64) (ptr : U64) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_high_page a va; ok (s1, a1))
      (vspace.unmap_page st ar s a sz asid va ptr)
      (Fl4SpecA64.extUnmapPage (Z := Unit) .high (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr ptr) σ) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hy, -⟩
  · rw [h] at hk0; cases hk0
  · rw [h] at hk0; cases hk0
  have hprog := unmap_page_hiProgE (ar := ar) (a := a) hr ht2 sz va ptr
  rw [hprog]
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy
  have hactY := activeHighRootA_of_vspaceForAsid R hX hy hv
  have hP0 : True → (L.mem s (peAF (untagA w) (idxA va 39#u64)) &&& 3#u64) = 3#u64 ∧
      ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 →
        WkE (G1ReachE Pp Tb Y Lv (L.mem s) (L.ksb s)) (TopHiReachE Pp Y (L.mem s) (L.ksb s)) σ va
          (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv)
          (s1, peAF (dTabA (L.mem s (peAF (untagA w) (idxA va 39#u64)))) (idxA va s1), l1) := fun _ => by
    rw [hva]
    refine ⟨(and3_bitsA _).2 ⟨hb0, hb1⟩, fun s1 l1 hs1 hl1 => ⟨Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom
      (specPtr (untagA w)) va.bv, by rw [hl1]; rfl, hs1.symm, Or.inr ⟨untagA w, idxA va s1, hy, hactY, idxA_lt _ _,
        by rw [htab], ?_, rfl⟩⟩⟩
    show Fl4SpecA64.ExtSlot.root _ ((va.bv.toNat >>> 30) % (511 + 1)) = _
    rw [idxA_val, hs1, Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) R.goodE (topOkHiE R) va _ True _ hP0
    39#u64 _ 3#u64 (Or.inr ⟨trivial, rfl⟩))
  have hlk : vspace.lookup_pt_slot st s (untagA w) va = ok { slot := lsl, shift := lsh } := by
    unfold vspace.lookup_pt_slot
    rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl, entry_addr_eqA _ _ _ (by simp),
      bind_ok, hlu, bind_ok]
    all_goals rfl
  rw [hlk, bind_ok, page_shift_eqA, bind_ok]
  have hk2 : Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .high := hk0
  exact pageTailE (sz := sz) (pptr := ptr) (a := a)
    (fun s1 => do let a1 ← ar.invalidate_high_page a va; ok (s1, a1)) R.goodE (topOkHiE R)
    (fun x sl sh h => writeHiE R E hK hT (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)))
    (fun x sl sh h => wrHiE R (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)))
    (extVaOk_hiE hva) hv hk2 rfl hpost

set_option maxHeartbeats 4000000 in
/-- **`vspace::unmap_page_table` at a `ROOT_HIGH` ASID against `extUnmapTable .high`** (module docstring). -/
theorem unmap_page_table_hiE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .high) (va pt : U64) :
    ∃ y, ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_high_vspace a y; ok (s1, a1))
      (vspace.unmap_page_table st ar s a asid va pt)
      (Fl4SpecA64.extUnmapTable (Z := Unit) .high (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hy, -⟩
  · rw [h] at hk0; cases hk0
  · rw [h] at hk0; cases hk0
  refine ⟨untagA w, ?_⟩
  have h2 : (w &&& 3#u64) = 2#u64 := (tagNE w 2 2#u64 rfl).2 ht2
  have hn21 : ¬ (2#u64 : U64) = 1#u64 := by decide
  have h511 : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  obtain ⟨i8, hie, hiv⟩ := spec_ex_fd (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64) (by
    rw [h511]; scalar_tac))
  have e8 : i8 = 4088#u64 := UScalar.eq_of_val_eq (by have := hiv; simp only [h511] at this; simpa using this)
  subst e8
  have hw8 : wa (untagA w) 4088#u64 = peAF (untagA w) 511#u64 := by
    unfold peAF; rw [show core.num.U64.wrapping_mul 511#u64 8#u64 = 4088#u64 by decide]
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy
  have hprog : vspace.unmap_page_table st ar s a asid va pt =
      Std.bind (vspace.unmap_page_table_loop st s va pt (wa (untagA w) 4096#u64) 30#u64 1#u64) (fun found =>
        match found with
        | none => ok (s, a)
        | some slot => do
          let s1 ← st.write s slot 0#u64
          let a1 ← ar.invalidate_high_vspace a (untagA w)
          ok (s1, a1)) := by
    unfold vspace.unmap_page_table
    rw [hr, bind_ok]
    simp only [lift, bind_ok, rtag, rs2, rhigh, h2, hn21, untagE, ↓reduceIte]
    rw [hie, bind_ok]
    simp only [bind_ok, hw8, L.read_eq, table_of_eqA, htab]
    rfl
  rw [hprog]
  have hsl : (Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv).slot =
      .root (specPtr (untagA w)) (idxA va 30#u64).val := by
    show Fl4SpecA64.ExtSlot.root _ ((va.bv.toNat >>> 30) % (511 + 1)) = _
    rw [idxA_val, Nat.shiftRight_eq_div_pow]
    rfl
  have hactY := activeHighRootA_of_vspaceForAsid R hX hy hv
  obtain ⟨res, hres', hpost⟩ := spec_ex_fd (unmap_pt_loopE (st := st) R.goodE (topOkHiE R) va pt
    (Fl4SpecA64.extFindTableSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv (specPtr pt))
    (wa (untagA w) 4096#u64) 30#u64 1#u64
    ⟨by show (1#u64 : U64).val ≤ 3; decide, Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv, rfl, rfl,
      Or.inr ⟨untagA w, idxA va 30#u64, hy, hactY, idxA_lt _ _, rfl, hsl, rfl⟩⟩)
  rw [hres', bind_ok]
  have hk2 : Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .high := hk0
  exact tableTailE (a := a) (fun s1 => do let a1 ← ar.invalidate_high_vspace a (untagA w); ok (s1, a1))
    (fun x sl sh h => writeHiE R E hK hT (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)))
    (fun x sl sh h => wrHiE R (h.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE))) hv hk2 rfl hpost

set_option maxHeartbeats 2000000 in
/-- **`vspace::unmap_page_table` at a `ROOT_S2` ASID is `ept::unmap_table`.** -/
theorem unmap_page_table_s2E {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage2) (va pt : U64) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_stage2_vmid a asid; ok (s1, a1))
      (vspace.unmap_page_table st ar s a asid va pt)
      (Fl4SpecA64.extUnmapTable (Z := Unit) .stage2 (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨ht1, -, -⟩ | ⟨-, -, h⟩
  · rw [h] at hk0; cases hk0
  swap
  · rw [h] at hk0; cases hk0
  have h1 : (w &&& 3#u64) = 1#u64 := (tagNE w 1 1#u64 rfl).2 ht1
  have hu : vspace.unmap_page_table st ar s a asid va pt = ept.unmap_table st ar s a asid va pt := by
    unfold vspace.unmap_page_table
    rw [hr, bind_ok]
    simp only [lift, bind_ok, rtag, rs2, h1, eq_self_iff_true, if_true, ↓reduceIte]
  rw [hu]
  exact ept_unmap_tableE R E hK hT hX hIpa h16 va pt

/-! ## The combined tops -/

set_option maxHeartbeats 2000000 in
/-- (gen 23) **`unmap_page_tableXE` with FL4's continuation an arch step** (`ArchContE`; gen 26: a flush, `ArchFlE`). -/
theorem unmap_page_tableXGE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    ((Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ =
        (do Fl4SpecA64.unmapPageTable (BitVec.ofNat 16 asid.val) va.bv (specPtr pt)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_asid a asid) (vspace.unmap_page_table st ar s a asid va pt)
        (Fl4SpecA64.unmapPageTable (Z := Unit) (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ)) ∨
    ∃ k fk, k ≠ .stage1 ∧ ArchFlE ar a fk ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap),
          extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt))}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page_table st ar s a asid va pt)
        (Fl4SpecA64.extUnmapTable (Z := Unit) k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ) := by
  rcases fl4FinaliseCap_pt_splitX (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv) (p := specPtr pt) with
    ⟨k, r, hv, hk, hk1, hF⟩ | ⟨hn, hF⟩
  · right
    have hak := asidRootKind_ofE hv
    rw [hk] at hak
    cases k with
    | stage1 => exact absurd rfl hk1
    | stage2 => exact ⟨.stage2, _, hk1, archFlE_bind flE_s2vmidA, hF, unmap_page_table_s2E R E hK hT hX hIpa h16 hak va pt⟩
    | high =>
      obtain ⟨y, hy⟩ := unmap_page_table_hiE (ar := ar) (a := a) R E hK hT hX h16 hak va pt
      exact ⟨.high, _, hk1, archFlE_bind flE_hiVsA, hF, hy⟩
  · left
    exact ⟨hn, hF, unmap_page_tableA R hK (fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))) hX h16
      (hs1_ofE hn) va pt⟩

/-- **The final mapped page table cap's unmap, all root kinds, no `hS1`** (module docstring; gen 23: the corollary
of `unmap_page_tableXGE`, statement unchanged). -/
theorem unmap_page_tableXE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    ((Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ =
        (do Fl4SpecA64.unmapPageTable (BitVec.ofNat 16 asid.val) va.bv (specPtr pt)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_asid a asid) (vspace.unmap_page_table st ar s a asid va pt)
        (Fl4SpecA64.unmapPageTable (Z := Unit) (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ)) ∨
    ∃ k fk, k ≠ .stage1 ∧ Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap),
          extUnmapTableStX σ k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt))}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page_table st ar s a asid va pt)
        (Fl4SpecA64.extUnmapTable (Z := Unit) k (BitVec.ofNat 16 asid.val) va.bv (specPtr pt) σ) :=
  (unmap_page_tableXGE R E hK hT hX hIpa h16 va pt).imp_right fun ⟨k, fk, h1, _, h2, h3⟩ => ⟨k, fk, h1, h2, h3⟩

/-! ## FL4 `unmap_page` finding nothing (ExtVsA gen 3) -/

theorem unmap_root_s2E {s : S} {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 1) :
    vspace.unmap_root st s asid = ok none := by
  unfold vspace.unmap_root
  rw [h, bind_ok]
  simp only [lift, bind_ok, rtag, rs1, rhigh]
  rw [if_neg (fun e => by rw [(tagNE w 0 0#u64 rfl).1 e] at ht; cases ht),
    if_neg (fun e => by rw [(tagNE w 2 2#u64 rfl).1 e] at ht; cases ht)]

/-- **FL4's lookup stops at a zero level-0 entry** (`lookup_pt_slot`'s first step: no table descriptor). -/
theorem lookup_l0_zeroE {s : S} {root va : U64} (hz : L.mem s (peAF root (idxA va 39#u64)) = 0#u64) :
    vspace.lookup_pt_slot st s root va = ok { slot := peAF root (idxA va 39#u64), shift := 39#u64 } := by
  have hl : vspace.lookup_pt_slot_loop st s va 39#u64 (peAF root (idxA va 39#u64)) 3#u64
      ⦃ r => r = (39#u64, peAF root (idxA va 39#u64)) ⦄ := by
    unfold vspace.lookup_pt_slot_loop
    apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
      (inv := fun x => x = (39#u64, peAF root (idxA va 39#u64), 3#u64))
    · rintro ⟨sh, sl, lv⟩ hx
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      dsimp only
      unfold vspace.lookup_pt_slot_loop.body
      rw [if_pos (show (3#u64 : U64) > 0#u64 by scalar_tac), L.read_eq, bind_ok, vs_is_tableE, bind_ok, hz,
        if_neg (fun h => by have h' := (of_decide_eq_true h).2; revert h'; decide)]
      exact (WP.spec_ok _).2 rfl
    all_goals rfl
  obtain ⟨r, hr, rfl⟩ := spec_ex_fd hl
  unfold vspace.lookup_pt_slot
  rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl, entry_addr_eqA _ _ _ (by simp),
    bind_ok, hr, bind_ok]
  all_goals rfl

/-- **`vspace::unmap_page` at a `ROOT_S2` ASID does nothing** (`unmap_root` takes only Stage-1 and high roots). -/
theorem unmap_page_s2E {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage2) (sz : capability.FrameSize)
    (va ptr : U64) : vspace.unmap_page st ar s a sz asid va ptr = ok (s, a) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨ht1, -, -⟩ | ⟨-, -, h⟩
  · rw [h] at hk0; cases hk0
  · unfold vspace.unmap_page
    rw [unmap_root_s2E hr ht1, bind_ok]
  · rw [h] at hk0; cases hk0

/-- **`vspace::unmap_page` at a `ROOT_HIGH` ASID below level-0 index 256 does nothing** (the window's level-0
entry is zero, `ExtVsRelA.wlo`: the walk stops at level 0, shift 39, no frame size). -/
theorem unmap_page_hiLoE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .high) (sz : capability.FrameSize)
    {va : U64} (hlo : (idxA va 39#u64).val < 256) (ptr : U64) :
    vspace.unmap_page st ar s a sz asid va ptr = ok (s, a) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hy, -⟩
  · rw [h] at hk0; cases hk0
  · rw [h] at hk0; cases hk0
  have hprog := unmap_page_hiProgE (ar := ar) (a := a) hr ht2 sz va ptr
  rw [hprog, lookup_l0_zeroE (E.wlo _ hy _ hlo), bind_ok, page_shift_eqA, bind_ok,
    if_pos (by cases sz <;> rfl)]

/-! ## The frame tops (ExtVsA gen 3: no `FrameKindE`) -/

/-- **A Stage-2 frame cap's unmap** (`Cap::Frame { is_ept: true }`: `ept::unmap`, against `fl4FinaliseCap` of a
`stage2FrameCap`, final or not, whatever its ASID names). -/
theorem unmap_frame_eptXE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.ext (.stage2FrameCap (specPtr pptr) Rt
        (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))))) final σ =
      ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap),
        extUnmapPageStX σ .stage2 (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr))}, False) ∧
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a
      (fun s1 => do let a1 ← ar.invalidate_stage2_page a asid va; ok (s1, a1))
      (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
      ({((), extUnmapPageStX σ .stage2 (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr))}, False) := by
  refine ⟨fl4FinaliseCap_s2frame_runX, ?_⟩
  rw [frameBitsE, bind_ok, ← extUnmapPage_runX]
  exact ept_unmapE R E hK hT hX hIpa h16 sz va pptr

set_option maxHeartbeats 4000000 in
/-- **A plain frame cap's unmap** (`Cap::Frame { is_ept: false }`: `vspace::unmap_page`, against `fl4FinaliseCap`
of a mapped `frameCap`, final or not), all root kinds, no `hS1`, no premise: an l4v root or none → VS gen 4's
`unmap_pageA`; a high window → `unmap_page_hiE` at `HIGH_L0_INDEX`, else nothing on both sides (`wlo`, the spec's
guard); a Stage-2 root → nothing on both sides. (Gen 23: FL4's continuation an arch step, `ArchContE`; gen 26: a
flush, `ArchFlE`;
`unmap_frame_s1XE` is its corollary.) -/
theorem unmap_frame_s1XGE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64) (hVa : VaOkE va)
    (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    ((Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        (do Fl4SpecA64.unmapPage (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid va) (vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ)) ∨
    ∃ σ' fk, ArchFlE ar a fk ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ')}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page st ar s a sz asid va pptr) ({((), σ')}, False) := by
  rcases fl4FinaliseCap_frame_splitX (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv)
      (p := specPtr pptr) (R := Rt) (sz := frameSizeOfA sz) (dev := dev) (final := final) with
    ⟨r, hv, hk, hF⟩ | ⟨r, hv, hk, hF⟩ | ⟨hn, hF⟩
  · right
    have hak := asidRootKind_ofE hv
    rw [hk] at hak
    refine ⟨_, fun s1 => do let a1 ← ar.invalidate_high_page a va; ok (s1, a1), archFlE_bind flE_hiPageA, hF, ?_⟩
    rcases vaIdxE hVa with hlo | h511
    · rw [extUnmapPageStX_missX (fun hg => absurd hg (extVaOk_loE hlo))]
      exact Or.inl ⟨unmap_page_hiLoE R E hX h16 hak sz hlo pptr, rfl⟩
    · rw [← extUnmapPage_runX]
      exact unmap_page_hiE R E hK hT hX h16 hak sz h511 pptr
  · right
    have hak := asidRootKind_ofE hv
    rw [hk] at hak
    exact ⟨σ, fun s1 => ok (s1, a), archFlE_ok a, hF, Or.inl ⟨unmap_page_s2E R hX h16 hak sz va pptr, rfl⟩⟩
  · left
    have hT1 : ∀ p ∈ Tb, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i) :=
      fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))
    exact ⟨hn, hF, unmap_pageA R hK hT1 hX sz h16 (hs1_ofE hn) va pptr⟩

/-- **A plain frame cap's unmap** (gen 23: the corollary of `unmap_frame_s1XGE`, statement unchanged). -/
theorem unmap_frame_s1XE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64) (hVa : VaOkE va)
    (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    ((Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        (do Fl4SpecA64.unmapPage (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid va) (vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ)) ∨
    ∃ σ' fk, Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz)
        dev (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ')}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk (vspace.unmap_page st ar s a sz asid va pptr) ({((), σ')}, False) :=
  (unmap_frame_s1XGE (ar := ar) (a := a) R E hK hT hX h16 sz va pptr hVa Rt dev final).imp_right
    fun ⟨σ', fk, _, h1, h2⟩ => ⟨σ', fk, h1, h2⟩

/-- **The `Cap::Frame` arm's unmap** (`objects.rs` `finalise_cap_object`: `is_ept ? ept::unmap : unmap_page`)
against `fl4FinaliseCap` of the frame's abstract cap (`absFrameE`), final or not, all root kinds, **no premise**
(ExtVsA gen 1's [J] `FrameKindE` is gone: the cap's kind is FL4's `is_ept`). `hVa` only for a plain frame. (Gen 23:
FL4's continuation an arch step, `ArchContE`, gen 26 `ArchFlE`; `unmap_frameXE` is its corollary.) -/
theorem unmap_frameXGE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    (isEpt = false ∧ (Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        (do Fl4SpecA64.unmapPage (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid va) (vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ)) ∨
    ∃ σ' fk, ArchFlE ar a fk ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ')}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr) ({((), σ')}, False) := by
  cases isEpt with
  | true =>
    obtain ⟨hF, hU⟩ := unmap_frame_eptXE (ar := ar) (a := a) R E hK hT hX hIpa h16 sz va pptr Rt dev final
    exact Or.inr ⟨_, _, archFlE_bind flE_s2pageA, hF, hU⟩
  | false =>
    rcases unmap_frame_s1XGE (ar := ar) (a := a) R E hK hT hX h16 sz va pptr (hVa rfl) Rt dev final with
      ⟨hn, hF, hU⟩ | ⟨σ', fk, hk, hF, hU⟩
    · exact Or.inl ⟨rfl, hn, hF, hU⟩
    · exact Or.inr ⟨σ', fk, hk, hF, hU⟩

/-- **The `Cap::Frame` arm's unmap** (gen 23: the corollary of `unmap_frameXGE`, statement unchanged). -/
theorem unmap_frameXE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    (isEpt = false ∧ (Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        (do Fl4SpecA64.unmapPage (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid va) (vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ)) ∨
    ∃ σ' fk, Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt
        (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ')}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr) ({((), σ')}, False) :=
  (unmap_frameXGE R E hK hT hX hIpa h16 sz va pptr isEpt hVa Rt dev final).imp_right
    fun ⟨σ', fk, _, h1, h2⟩ => ⟨σ', fk, h1, h2⟩

end

end

end Fl4ProofsA64.P3
