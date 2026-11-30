/-
P3 (aarch64, A64-P3 ExtVsA gen 1): **the Ext unmap tops and the combined Stage-1 / Stage-2 / high tops** (module
docstring of `P3/ExtVsUnmapA` for the parts; this module puts them together).

* `ept_unmapE` / `ept_unmap_tableE` (`ept::unmap` / `ept::unmap_table`, any ASID, against `extUnmapPage .stage2` /
  `extUnmapTable .stage2`); `unmap_page_hiE` / `unmap_page_table_hiE` (the `ROOT_HIGH` branches of
  `vspace::unmap_page` / `unmap_page_table`); `unmap_page_table_s2E` (its `ROOT_S2` branch is `ept::unmap_table`).
* **`unmap_page_tableXE`**: FL4's `unmap_page_table` against `fl4FinaliseCap` of a final mapped page table cap, all
  three root kinds, no `hS1` (`fl4FinaliseCap_pt_splitX`; Stage-1 / none by VS gen 4's `unmap_page_tableA`).
* **`unmap_frameXE`**: the `Cap::Frame` arm's unmap (`is_ept ? ept::unmap : unmap_page`) against `fl4FinaliseCap`
  of a mapped frame cap (`fl4FinaliseCap_frame_splitX`; Stage-1 / none by VS gen 4's `unmap_pageA`), under the
  **[J]** premise `FrameKindE`.

Named premises: **`S2IpaE ar a` [P]** (`Arch::s2_ipa_bits` returns the platform's IPA size), **`FrameKindE` [J]**
(PORTING.md "Known differences" 1; false for a stale frame cap whose ASID was reassigned to a root of another kind —
open question 1 of the handoff). No [W]. No `Fl4SpecA64` edit.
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

/-- **[J] A mapped frame cap's `is_ept` agrees with its ASID's root** (PORTING.md "Known differences" 1): an
`is_ept` frame's ASID names a Stage-2 root or none, a frame whose ASID names a Stage-2 root is `is_ept`, and a
frame whose ASID names a high window has a window address (level-0 index `HIGH_L0_INDEX = 511`). -/
abbrev FrameKindE (isEpt : Bool) (σ : Fl4SpecA64.State Unit) (a : Fl4SpecA64.Asid) (va : U64) : Prop :=
  (isEpt = true → Fl4SpecA64.asidRootKind σ a = none ∨ Fl4SpecA64.asidRootKind σ a = some .stage2) ∧
  (Fl4SpecA64.asidRootKind σ a = some .stage2 → isEpt = true) ∧
  (Fl4SpecA64.asidRootKind σ a = some .high → idxA va 39#u64 = 511#u64)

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

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem unmap_root_hiE {s : S} {asid w : U64} (h : vspace.find_asid_raw st s asid = ok (.Ok w)) (ht : tagA w = 2) :
    vspace.unmap_root st s asid = ok (some (untagA w, true)) := by
  unfold vspace.unmap_root
  rw [h, bind_ok]
  simp only [lift, bind_ok, rtag, rs1, rhigh]
  rw [if_neg (fun e => by rw [(tagNE w 0 0#u64 rfl).1 e] at ht; cases ht), if_pos ((tagNE w 2 2#u64 rfl).2 ht),
    untagE]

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
    obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) E.goodE (topOkS2E E) va
      (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.s2Geom (specPtr w) va.bv) False 0#u64 (fun h => h.elim) g.top_shift
      (peAF w (idxME va g.top_shift kk)) (core.num.U64.wrapping_sub g.levels 1#u64)
      (Or.inl ⟨Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) va.bv, by rw [hrem]; rfl, hts.symm,
        Or.inr ⟨w, _, hwX, hj, rfl, hsl, rfl⟩⟩))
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
      (fun x sl sh h => writeS2E R E hK hT h) hv hkd rfl hpost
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
    obtain ⟨res, hres', hpost⟩ := spec_ex_fd (ept_unmap_table_loopE (st := st) E.goodE (topOkS2E E) va pt
      (Fl4SpecA64.extFindTableSlot σ Fl4SpecA64.s2Geom (specPtr w) va.bv (specPtr pt)) w g.top_shift g.top_mask
      (core.num.U64.wrapping_sub g.levels 1#u64)
      ⟨kk, hkk, hmk, Fl4SpecA64.extTopPos Fl4SpecA64.s2Geom (specPtr w) va.bv, by rw [hrem]; rfl, hts.symm,
        Or.inr ⟨w, _, hwX, hj, rfl, hsl, rfl⟩⟩)
    rw [hres', bind_ok]
    exact tableTailE (a := a) (fun s1 => do let a1 ← ar.invalidate_stage2_vmid a asid; ok (s1, a1))
      (fun x sl sh h => writeS2E R E hK hT h) hv hkd rfl hpost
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
  have hprog : vspace.unmap_page st ar s a sz asid va ptr = (do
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
  rw [hprog]
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy
  have hP0 : True → (L.mem s (peAF (untagA w) (idxA va 39#u64)) &&& 3#u64) = 3#u64 ∧
      ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 → WkE (G1E Tb Lv) (TopHiE Y) σ va
        (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv)
        (s1, peAF (dTabA (L.mem s (peAF (untagA w) (idxA va 39#u64)))) (idxA va s1), l1) := fun _ => by
    rw [hva]
    refine ⟨(and3_bitsA _).2 ⟨hb0, hb1⟩, fun s1 l1 hs1 hl1 => ⟨Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom
      (specPtr (untagA w)) va.bv, by rw [hl1]; rfl, hs1.symm, Or.inr ⟨untagA w, idxA va s1, hy, idxA_lt _ _,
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
    (fun x sl sh h => writeHiE R E hK hT h) hv hk2 rfl hpost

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
  obtain ⟨res, hres', hpost⟩ := spec_ex_fd (unmap_pt_loopE (st := st) R.goodE (topOkHiE R) va pt
    (Fl4SpecA64.extFindTableSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv (specPtr pt))
    (wa (untagA w) 4096#u64) 30#u64 1#u64
    ⟨by show (1#u64 : U64).val ≤ 3; decide, Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom (specPtr (untagA w)) va.bv, rfl, rfl,
      Or.inr ⟨untagA w, idxA va 30#u64, hy, idxA_lt _ _, rfl, hsl, rfl⟩⟩)
  rw [hres', bind_ok]
  have hk2 : Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .high := hk0
  exact tableTailE (a := a) (fun s1 => do let a1 ← ar.invalidate_high_vspace a (untagA w); ok (s1, a1))
    (fun x sl sh h => writeHiE R E hK hT h) hv hk2 rfl hpost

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
/-- **The final mapped page table cap's unmap, all root kinds, no `hS1`** (module docstring). -/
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
    ∃ k fk, k ≠ .stage1 ∧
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
    | stage2 => exact ⟨.stage2, _, hk1, hF, unmap_page_table_s2E R E hK hT hX hIpa h16 hak va pt⟩
    | high =>
      obtain ⟨y, hy⟩ := unmap_page_table_hiE (ar := ar) (a := a) R E hK hT hX h16 hak va pt
      exact ⟨.high, _, hk1, hF, hy⟩
  · left
    exact ⟨hn, hF, unmap_page_tableA R hK (fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))) hX h16
      (hs1_ofE hn) va pt⟩

set_option maxHeartbeats 4000000 in
/-- **A mapped frame cap's unmap, all root kinds, no `hS1`** (module docstring), under the [J] premise
`FrameKindE`. -/
theorem unmap_frameXE {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hJ : FrameKindE isEpt σ (BitVec.ofNat 16 asid.val) va) (Rt : Fl4SpecA64.CapRights)
    (dev final : Bool) :
    ((Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
        Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        (do Fl4SpecA64.unmapPage (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr)
            return (Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap) : Fl4SpecA64.SMonad Unit (Fl4SpecA64.Cap × Fl4SpecA64.Cap)) σ ∧
      UnmapRelA Pp Tb Lv X Y σ st s a (ar.invalidate_page a asid va)
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ)) ∨
    ∃ k fk, k ≠ .stage1 ∧
      Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (.frameCap (specPtr pptr) Rt (frameSizeOfA sz) dev
        (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ =
        ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap),
          extUnmapPageStX σ k (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr))}, False) ∧
      ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
        (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
          else vspace.unmap_page st ar s a sz asid va pptr)
        (Fl4SpecA64.extUnmapPage (Z := Unit) k (frameSizeOfA sz) (BitVec.ofNat 16 asid.val) va.bv (specPtr pptr) σ) := by
  obtain ⟨hJ1, hJ2, hJ3⟩ := hJ
  have hT1 : ∀ p ∈ Tb, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i) :=
    fun p hp i hi => hT p i hi (Or.inr (Or.inr (Or.inl hp)))
  rcases fl4FinaliseCap_frame_splitX (σ := σ) (asid := BitVec.ofNat 16 asid.val) (va := va.bv)
      (p := specPtr pptr) (R := Rt) (sz := frameSizeOfA sz) (dev := dev) (final := final) with
    ⟨k, r, hv, hk, hk1, hF⟩ | ⟨hn, hF⟩
  · right
    have hak := asidRootKind_ofE hv
    rw [hk] at hak
    cases k with
    | stage1 => exact absurd rfl hk1
    | stage2 =>
      rw [hJ2 hak, if_pos rfl, frameBitsE, bind_ok]
      exact ⟨.stage2, _, hk1, hF, ept_unmapE R E hK hT hX hIpa h16 sz va pptr⟩
    | high =>
      have hne : isEpt = false := by
        cases h : isEpt
        · rfl
        · rcases hJ1 h with h' | h' <;> rw [hak] at h' <;> cases h'
      rw [hne, if_neg (by decide)]
      exact ⟨.high, _, hk1, hF, unmap_page_hiE R E hK hT hX h16 hak sz (hJ3 hak) pptr⟩
  · left
    refine ⟨hn, hF, ?_⟩
    cases h : isEpt
    · rw [if_neg (by decide)]
      exact unmap_pageA R hK hT1 hX sz h16 (hs1_ofE hn) va pptr
    · have hnone : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := by
        cases hv : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ with
        | none => rfl
        | some r =>
          have hak := asidRootKind_ofE hv
          have hj := hJ1 h
          rw [hak] at hj hn
          rcases hj with h' | h'
          · cases h'
          · rcases hn with h'' | h''
            · cases h''
            · rw [h'] at h''; cases h''
      obtain ⟨r, hr, hok, herr⟩ := spec_ex_fd (ept_findE (st := st) R hX h16)
      rw [if_pos rfl, frameBitsE, bind_ok]
      refine Or.inl ⟨?_, ?_⟩
      · unfold ept.unmap
        rw [hr, bind_ok]
        rcases r with w | e
        · obtain ⟨-, hres⟩ := hok w rfl
          obtain ⟨hv, -⟩ := extRootResX_okE hres
          rw [hnone] at hv; cases hv
        · rfl
      · unfold Fl4SpecA64.unmapPage
        rw [catch_bind_errA (findVs_noneA hnone)]
        rfl

end

end

end Fl4ProofsA64.P3
