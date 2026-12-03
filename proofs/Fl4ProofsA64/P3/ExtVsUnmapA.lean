/-
P3 (aarch64, A64-P3 ExtVsA gen 1): **the Stage-2 / high-window unmaps and the combined frame / page-table unmap
tops** — FL4's `ept::unmap` / `ept::unmap_table` and the `ROOT_HIGH` branches of `vspace::unmap_page` /
`unmap_page_table` against `Ext/Stage2`'s `extUnmapPage` / `extUnmapTable`, under `VsRelA` and `ExtVsRelA`; then the
three-way tops (Stage-1 / Stage-2 / high) against `fl4FinaliseCap`, without VS gen 4's `hS1`.

* **The zero write** (`writeS2E`, `writeHiE`): FL4's `write s a 0` at a word `a` that is the spec's slot `sl`
  (`SlotRelE`) against `extSlotWriteX σ sl .invalidPTE`, keeping **both** `VsRelA` and `ExtVsRelA`: a Stage-2
  table's entry (`ExtVsRelA.of_ptClearE` + `VsRelA.of_s2WriteE`), a Stage-2 root's entry (`ExtVsRelA.of_rootClearE` +
  `VsRelA.of_s2WriteE`), a window's level-1 entry (`VsRelA.of_hiClearE` + `ExtVsRelA.of_vsWriteE`), a Stage-1 table's
  entry under a window (`extPtSetE`, VS gen 3's `VsRelA.of_storePteA` + `ExtVsRelA.of_vsWriteE`). x86: `EptUnmapCore`'s
  `storeGuestEntry_eq` / the `EptRel` frame; Stage-1 twin `write_clearPteA`.
* **`ExtUnmapRelE`** (the Ext `UnmapRelA`): FL4 returns its inputs and the spec's run is `{((), σ)}`, or FL4 writes 0
  at one word, then runs its flush `fl`, and the spec's run is the single `{((), σ')}` with `VsRelA` and `ExtVsRelA`
  at the written memory and `σ'` (`Ext/Stage2` models no TLB operation, so there is no machine-state outcome).
  (S3 gen 25, ruling 22:14Z item 1, forced strengthening) and **`ExtWrE`**: where the word lies and which spec object
  changes (`wrS2E` / `wrHiE`, a hypothesis `hwe` of `pageTailE` / `tableTailE`), for `P3/FinVsXA`'s `JAtZAX` lift.
* **Ext tops**: **`ept_unmapE`** (`ept::unmap` ↔ `extUnmapPage .stage2`, any ASID), **`ept_unmap_tableE`**
  (`ept::unmap_table` ↔ `extUnmapTable .stage2`), **`unmap_page_hiE`** (`vspace::unmap_page` at a `ROOT_HIGH` ASID ↔
  `extUnmapPage .high`), **`unmap_page_table_hiE`** / **`unmap_page_table_s2E`** (`vspace::unmap_page_table` at a
  `ROOT_HIGH` / `ROOT_S2` ASID). x86: `EptUnmapRel.ept_unmap_rel` / `ept_unmap_table_rel`.
* **Combined tops** (no `hS1`): **`unmap_page_tableXE`** — FL4's `unmap_page_table` (the `Cap::PageTable` arm of
  `finalise_cap_object`) against `fl4FinaliseCap` of the final mapped table cap, split by
  `fl4FinaliseCap_pt_splitX`: Stage-1 / no root → VS gen 4's `unmap_page_tableA` (its `hS1` discharged from the root's
  kind), Stage-2 / high → the Ext tops. **`unmap_frameXE`** — the `Cap::Frame` arm's unmap (`is_ept ? ept::unmap :
  unmap_page`) against `fl4FinaliseCap` of the frame's abstract cap (`P3/ExtVsTopA`, gen 3).

**Named premises**: `S2IpaE ar a` **[P]** (`Arch::s2_ipa_bits` is the platform's IPA size, `fl4A64Platform.s2IpaBits`:
FL4 reads it from the arch state, the spec from the platform; A64 P1's `ArchPlat.s2_ipa_bits_const` [P] is its
constancy). (Gen 1's [J] `FrameKindE` was eliminated in gen 3: the spec's `stage2FrameCap`, `P3/ExtVsTopA`; the
page tails take the spec's high-window guard `extVaOk`.)
Lemma hypotheses (not premises): `hK` (aligned kernel-state base), `hT` (the VSpace pages' words are off the ASID-table
block, VS gen 4's `hT` widened to the Stage-2 pages), `hX` (`Stage2CoreA.obj`). No [W]. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.ExtVsWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Spec states of one slot write -/

/-- The store at a related Stage-1 / Stage-2 table's slot is `set_pt`. -/
theorem extPtSetE {σ : Fl4SpecA64.State Unit} {t i : U64} {pt : Fl4SpecA64.PT}
    (hk : σ.kheap (specPtr t) = some (.archObj (.pageTable pt))) (ha : t.val % 4096 = 0) (hi : i.val < 512)
    (pte : Fl4SpecA64.PTE) :
    extSlotWriteX σ (.pt (specPtr (peAF t i))) pte = ptSetA σ (specPtr t) (Fl4SpecA64.ptUpd pt i.bv pte) := by
  obtain ⟨-, hb, hx⟩ := slot_geomA .normalPtT ha hi
  simp only [extSlotWriteX, extSlotKhX, hb, hk, hx, ptSetA]

theorem slotObjPtE {t i : U64} (ha : t.val % 4096 = 0) (hi : i.val < 512) :
    extSlotObjX (.pt (specPtr (peAF t i))) = specPtr t := (slot_geomA .normalPtT ha hi).2.1

/-- The store at an FL4 root's entry replaces that entry. -/
theorem extRootSetE {σ : Fl4SpecA64.State Unit} {r : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.ExtArchObj Fl4SpecA64.PTE}
    (hk : σ.kheap r = some (.archObj (.ext o))) (j : Nat) (pte : Fl4SpecA64.PTE) :
    (extSlotWriteX σ (.root r j) pte).kheap r = some (.archObj (.ext (o.setEntry j pte))) := by
  show extSlotKhX σ (.root r j) pte r = _
  simp [extSlotKhX, extObjAt_someX.2 hk]

/-! ## The zero write, Stage-2 side -/

section s2
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- A word of a Stage-2 root's entry `j < 1024` is no word of another page. -/
theorem rootNeE {r j q i : U64} (hr : 8192 ∣ r.val) (hj : j.val < 1024) (hq : 4096 ∣ q.val) (hi : i.val < 512)
    (h1 : q ≠ r) (h2 : q ≠ wa r 4096#u64) : peAF q i ≠ peAF r j := by
  obtain ⟨q', j', hq' | hq', hj', e⟩ := rootWordE hr hj <;> rw [e] <;> subst hq'
  · exact pgNeE hq (al4kE hr) hi hj' h1
  · exact pgNeE hq (al4kHiE hr) hi hj' h2

/-- **A Stage-2 table's entry cleared keeps `ExtVsRelA`** (module docstring). -/
theorem ExtVsRelA.of_ptClearE {mem mem' : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) {t0 i0 : U64} (ht0 : t0 ∈ T2) (hi0 : i0.val < 512)
    (hm : ∀ b, Aligned b → mem' b = if peAF t0 i0 = b then 0#u64 else mem b) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ (.pt (specPtr (peAF t0 i0))) .invalidPTE) := by
  have ha0 := E.tal t0 ht0
  have ha0' : t0.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd ha0
  obtain ⟨pt0, hk0, hty0, he0⟩ := E.s2pt t0 ht0
  rw [extPtSetE hk0 ha0' hi0]
  have hko : ∀ q, q ≠ t0 → (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv .invalidPTE)).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => by rw [ptSetA_kheap, if_neg (fun e => hq (specPtr_inj e))]
  have hw : ∀ b, ExtFootE X Y T2 b → b ≠ peAF t0 i0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (E.foot_alignedE hY b hb), if_neg (Ne.symm hne)]
  have hActS2 : ∀ {r}, ActiveS2RootA Pp X (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv .invalidPTE)) r →
      ActiveS2RootA Pp X σ r := fun ha =>
    ha.of_spec (σ' := ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv .invalidPTE)) rfl
      fun p hp => hko p (fun e => (E.pgd t0 (Or.inl ht0)).1 (e ▸ Or.inl hp))
  have hReachS2 : ∀ {q},
      S2ReachA Pp X T2 Sh2 mem' (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv .invalidPTE)) q →
      S2ReachA Pp X T2 Sh2 mem σ q := by
    intro q hq
    induction hq with
    | root ha => exact .root (hActS2 ha)
    | @stepRoot r i ha hi h3 ht2 =>
      have ha' := hActS2 ha
      have hi1k : i.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      obtain ⟨n1, n2⟩ := E.t2x t0 ht0 r ha'.1
      rw [hw _ (rootFootE ha'.1 (E.xal r ha'.1) hi1k) (Ne.symm (rootNeE (E.xal r ha'.1) hi1k ha0 hi0 n1 n2))] at h3 ht2 ⊢
      exact .stepRoot ha' hi h3 ht2
    | @stepPt t i _ ht h12 hi h3 ht2 ih =>
      by_cases heq : peAF t i = peAF t0 i0
      · rw [heq, hm _ (peAF_alignedA ha0' hi0), if_pos rfl] at h3
        exact absurd h3 (by decide)
      · rw [hw _ (.s2pt t i ht hi) heq] at h3 ht2 ⊢
        exact .stepPt ih ht h12 hi h3 ht2
  refine ⟨?_, ?_, E.tsh, ?_, ?_, E.xal, E.tal, E.pgd, E.t2x, E.ypg, E.ypp⟩
  · intro r hr
    obtain ⟨es, hk, he⟩ := E.s2root r hr
    obtain ⟨n1, n2⟩ := E.t2x t0 ht0 r hr
    refine ⟨es, by rw [hko r (Ne.symm n1)]; exact hk, fun ha i hi hmi => ?_⟩
    rw [hw _ (rootFootE hr (E.xal r hr) hi) (Ne.symm (rootNeE (E.xal r hr) hi ha0 hi0 n1 n2))]
    exact he (hActS2 ha) i hi hmi
  · intro t ht
    by_cases htt : t = t0
    · subst htt
      refine ⟨Fl4SpecA64.ptUpd pt0 i0.bv .invalidPTE, by rw [ptSetA_kheap, if_pos rfl], by rw [ptUpd_typeA]; exact hty0,
        fun hr j hj => ?_⟩
      rw [ptApply_updA pt0 hi0 hj]
      by_cases hji : j = i0
      · subst hji
        rw [if_pos rfl, hm _ (peAF_alignedA ha0' hj), if_pos rfl]
        exact ⟨descRelE_zero _ _, trivial⟩
      · rw [if_neg hji, hw _ (.s2pt t j ht hj) (fun e => hji (peAF_injA ha0' ha0' hj hi0 e).2)]
        exact he0 (hReachS2 hr) j hj
    · obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
      refine ⟨pt, by rw [hko t htt]; exact hk, hty, fun hr j hj => ?_⟩
      rw [hw _ (.s2pt t j ht hj) (pgNeE (E.tal t ht) ha0 hj hi0 htt)]
      exact he (hReachS2 hr) j hj
  · intro y hy
    have hne : y ≠ t0 := fun e => (E.pgd t0 (Or.inl ht0)).2 (e ▸ hy)
    rw [hw _ (.wl0 y hy) (pgNeE (al4kE (hY y hy)) ha0 (by decide) hi0 hne)]
    exact E.wl0 y hy
  · intro y hy i hi
    have hne : y ≠ t0 := fun e => (E.pgd t0 (Or.inl ht0)).2 (e ▸ hy)
    rw [hw _ (.wlo y i hy hi) (pgNeE (al4kE (hY y hy)) ha0 (by omega) hi0 hne)]
    exact E.wlo y hy i hi

theorem peAF_1kInjE {r i j : U64} (hr : 8192 ∣ r.val) (hi : i.val < 1024) (hj : j.val < 1024)
    (h : peAF r i = peAF r j) : i = j := by
  have e := congrArg UScalar.val h
  rw [peAF_val1kE (al8kE hr) hi, peAF_val1kE (al8kE hr) hj] at e
  exact UScalar.eq_of_val_eq (by omega)

theorem peAF_rootNeE {r r' i j : U64} (hr : 8192 ∣ r.val) (hr' : 8192 ∣ r'.val) (hi : i.val < 1024)
    (hj : j.val < 1024) (hne : r ≠ r') : peAF r i ≠ peAF r' j := fun h => by
  have e := congrArg UScalar.val h
  rw [peAF_val1kE (al8kE hr) hi, peAF_val1kE (al8kE hr') hj] at e
  exact hne (UScalar.eq_of_val_eq (by omega))

/-- **A Stage-2 root's entry cleared keeps `ExtVsRelA`** (module docstring). -/
theorem ExtVsRelA.of_rootClearE {mem mem' : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) {r0 j0 : U64} (hr0 : r0 ∈ X) (hj0 : j0.val < 1024)
    (hm : ∀ b, Aligned b → mem' b = if peAF r0 j0 = b then 0#u64 else mem b) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ (.root (specPtr r0) j0.val) .invalidPTE) := by
  have ha0 := E.xal r0 hr0
  obtain ⟨es0, hk0, he0⟩ := E.s2root r0 hr0
  have hk1 := extRootSetE hk0 j0.val .invalidPTE
  have hko : ∀ q, q ≠ r0 → (extSlotWriteX σ (.root (specPtr r0) j0.val) .invalidPTE).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => kheap_writeX (fun e => hq (specPtr_inj e))
  have hw : ∀ b, ExtFootE X Y T2 b → b ≠ peAF r0 j0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (E.foot_alignedE hY b hb), if_neg (Ne.symm hne)]
  have hActS2 : ∀ {r}, ActiveS2RootA Pp X (extSlotWriteX σ (.root (specPtr r0) j0.val) .invalidPTE) r →
      ActiveS2RootA Pp X σ r := fun ha =>
    ha.of_spec (σ' := extSlotWriteX σ (.root (specPtr r0) j0.val) .invalidPTE) rfl
      fun p hp => hko p (fun e => (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).1 (e ▸ Or.inl hp))
  have hReachS2 : ∀ {q},
      S2ReachA Pp X T2 Sh2 mem' (extSlotWriteX σ (.root (specPtr r0) j0.val) .invalidPTE) q →
      S2ReachA Pp X T2 Sh2 mem σ q := by
    intro q hq
    induction hq with
    | root ha => exact .root (hActS2 ha)
    | @stepRoot r i ha hi h3 ht2 =>
      have ha' := hActS2 ha
      have hi1k : i.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      by_cases heq : peAF r i = peAF r0 j0
      · rw [heq, hm _ (E.foot_alignedE hY _ (rootFootE hr0 ha0 hj0)), if_pos rfl] at h3
        exact absurd h3 (by decide)
      · rw [hw _ (rootFootE ha'.1 (E.xal r ha'.1) hi1k) heq] at h3 ht2 ⊢
        exact .stepRoot ha' hi h3 ht2
    | @stepPt t i _ ht h12 hi h3 ht2 ih =>
      obtain ⟨n1, n2⟩ := E.t2x t ht r0 hr0
      rw [hw _ (.s2pt t i ht hi) (rootNeE ha0 hj0 (E.tal t ht) hi n1 n2)] at h3 ht2 ⊢
      exact .stepPt ih ht h12 hi h3 ht2
  refine ⟨?_, ?_, E.tsh, ?_, ?_, E.xal, E.tal, E.pgd, E.t2x, E.ypg, E.ypp⟩
  · intro r hr
    by_cases hrr : r = r0
    · subst hrr
      refine ⟨_, hk1, fun ha i hi hmi => ?_⟩
      show DescRelE _ _ _ (if i.val = j0.val then .invalidPTE else es0 ⟨i.val, hi⟩) ∧
        S2AttrE _ _ (if i.val = j0.val then .invalidPTE else es0 ⟨i.val, hi⟩)
      by_cases hij : i.val = j0.val
      · rw [if_pos hij, hm _ (E.foot_alignedE hY _ (rootFootE hr ha0 hi)),
          if_pos (by rw [UScalar.eq_of_val_eq hij])]
        exact ⟨descRelE_zero _ _, trivial⟩
      · rw [if_neg hij, hw _ (rootFootE hr ha0 hi) (fun e => hij (by rw [peAF_1kInjE ha0 hi hj0 e]))]
        exact he0 (hActS2 ha) i hi hmi
    · obtain ⟨es, hk, he⟩ := E.s2root r hr
      refine ⟨es, by rw [hko r hrr]; exact hk, fun ha i hi hmi => ?_⟩
      rw [hw _ (rootFootE hr (E.xal r hr) hi) (peAF_rootNeE (E.xal r hr) ha0 hi hj0 hrr)]
      exact he (hActS2 ha) i hi hmi
  · intro t ht
    obtain ⟨n1, n2⟩ := E.t2x t ht r0 hr0
    obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    refine ⟨pt, by rw [hko t n1]; exact hk, hty, fun hr j hj => ?_⟩
    rw [hw _ (.s2pt t j ht hj) (rootNeE ha0 hj0 (E.tal t ht) hj n1 n2)]
    exact he (hReachS2 hr) j hj
  · intro y hy
    have h1 := (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).2
    have h2 := (E.pgd _ (Or.inr ⟨r0, hr0, Or.inr rfl⟩)).2
    rw [hw _ (.wl0 y hy) (rootNeE ha0 hj0 (al4kE (hY y hy)) (by decide) (fun e => h1 (e ▸ hy))
      (fun e => h2 (e ▸ hy)))]
    exact E.wl0 y hy
  · intro y hy i hi
    have h1 := (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).2
    have h2 := (E.pgd _ (Or.inr ⟨r0, hr0, Or.inr rfl⟩)).2
    rw [hw _ (.wlo y i hy hi) (rootNeE ha0 hj0 (al4kE (hY y hy)) (by omega) (fun e => h1 (e ▸ hy))
      (fun e => h2 (e ▸ hy)))]
    exact E.wlo y hy i hi

end s2

/-! ## The zero write, high-window side -/

section hi
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **A window's level-1 entry cleared keeps `VsRelA`** (module docstring). -/
theorem VsRelA.of_hiClearE {mem mem' : U64 → U64} {ksb : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    {mem0 : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem0 σ) (hK : Aligned ksb) {y0 j0 : U64} (hy0 : y0 ∈ Y)
    (hj0 : j0.val < 512) (hA : ¬ AsW ksb (peAF (wa y0 4096#u64) j0))
    (hm : ∀ b, Aligned b → mem' b = if peAF (wa y0 4096#u64) j0 = b then 0#u64 else mem b) :
    VsRelA Pp Tb Lv X Y mem' ksb (extSlotWriteX σ (.root (specPtr y0) j0.val) .invalidPTE) := by
  have hal := R.yal y0 hy0
  have hP : 4096 ∣ (wa y0 4096#u64).val := al4kHiE hal
  obtain ⟨l0, hk0, he0⟩ := R.high y0 hy0
  have hk1 := extRootSetE hk0 j0.val .invalidPTE
  have hko : ∀ q, q ≠ y0 → (extSlotWriteX σ (.root (specPtr y0) j0.val) .invalidPTE).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => kheap_writeX (fun e => hq (specPtr_inj e))
  have hw : ∀ b, VsFootA Pp Tb Y ksb b → b ≠ peAF (wa y0 4096#u64) j0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (R.foot_alignedA hK b hb), if_neg (Ne.symm hne)]
  have hy0p : y0 ∉ VsPtA Pp Tb Y := E.ypg y0 hy0
  have asNe : ∀ hi : U64, hi.val < 128 → atAF ksb hi ≠ peAF (wa y0 4096#u64) j0 :=
    fun hi hh e => hA (e ▸ atAF_asWA hh)
  have poolNe : ∀ p ∈ Pp, ∀ lo : U64, lo.val < 512 → peAF p lo ≠ peAF (wa y0 4096#u64) j0 :=
    fun p hp lo hl => pgNeE (R.pal p hp) hP hl hj0 (fun e' => E.ypp y0 hy0 (e' ▸ hp))
  have pNe : ∀ p, p ∈ Pp ∨ p ∈ Tb → p ≠ y0 := fun p hp e => hy0p (by
    rcases hp with h | h
    · exact e ▸ Or.inl h
    · exact e ▸ Or.inr (Or.inl h))
  have hActP : ∀ {p}, ActivePoolA mem' ksb p → ActivePoolA mem ksb p := by
    rintro p ⟨hpne, hi, hh, htab⟩
    rw [hw _ (.asid hi hh) (asNe hi hh)] at htab
    exact ⟨hpne, hi, hh, htab⟩
  have hActR : ∀ {asid raw}, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw := by
    rintro asid raw ⟨hi, lo, hh, hl, ha', pool, hp, hpne, htab, hword, hrne⟩
    rw [hw _ (.asid hi hh) (asNe hi hh)] at htab
    rw [hw _ (.pool pool lo hp hl) (poolNe pool hp lo hl)] at hword
    exact ⟨hi, lo, hh, hl, ha', pool, hp, hpne, htab, hword, hrne⟩
  have hActH : ∀ {y}, ActiveHighRootA mem' ksb Pp y → ActiveHighRootA mem ksb Pp y := by
    rintro y ⟨asid, raw, ha, htag, hy⟩
    exact ⟨asid, raw, hActR ha, htag, hy⟩
  have hPath : ∀ {tag sh q}, VsPathA Pp Tb Y mem' ksb tag sh q → VsPathA Pp Tb Y mem ksb tag sh q := by
    intro tag sh q hpth
    induction hpth with
    | native ha htag htb => exact .native (hActR ha) htag htb
    | high ha htag hy => exact .high (hActR ha) htag hy
    | @child tag t i sh _ htY h12 hi h3' ih =>
      by_cases heq : peAF t i = peAF (wa y0 4096#u64) j0
      · rw [heq, hm _ (peAF_alignedA (waWin_modA hal) hj0), if_pos rfl] at h3'
        exact absurd h3' (by decide)
      · have hmemEq : mem' (peAF t i) = mem (peAF t i) := by
          rcases htY with ht | ⟨y, hy, rfl⟩
          · exact hw _ (.pt t i ht hi) heq
          · exact hw _ (.high y i hy hi) heq
        rw [hmemEq] at h3' ⊢
        exact .child ih htY h12 hi h3'
  have hReach : ∀ {q}, VsReachA Pp Tb Y mem' ksb q → VsReachA Pp Tb Y mem ksb q := by
    rintro q ⟨tag, sh, htag, hpth⟩
    exact ⟨tag, sh, htag, hPath hpth⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, R.lv, R.al, R.pal, R.yal, R.ytb⟩
  · intro hi hh
    rw [hw _ (.asid hi hh) (asNe hi hh)]
    exact R.table hi hh
  · intro hi hh h0
    rw [hw _ (.asid hi hh) (asNe hi hh)] at h0 ⊢
    exact R.tmem hi hh h0
  · intro p hp
    obtain ⟨f, hk, hf⟩ := R.pool p hp
    refine ⟨f, by rw [hko p (pNe p (Or.inl hp))]; exact hk, fun ha lo hl => ?_⟩
    rw [hw _ (.pool p lo hp hl) (poolNe p hp lo hl)]
    exact hf (hActP ha) lo hl
  · intro p hp ha lo hl
    rw [hw _ (.pool p lo hp hl) (poolNe p hp lo hl)]
    exact R.kind p hp (hActP ha) lo hl
  · intro h0
    have h0' := h0
    rw [hw _ (.asid 0#u64 (by decide)) (asNe _ (by decide))] at h0' ⊢
    have hq := R.tmem 0#u64 (by decide) h0'
    rw [hw _ (.pool _ 0#u64 hq (by decide)) (poolNe _ hq _ (by decide))]
    exact R.asid0 h0'
  · intro p hp
    obtain ⟨t, hk, ht, he⟩ := R.pt p hp
    refine ⟨t, by rw [hko p (pNe p (Or.inr hp))]; exact hk, ht, fun hr i hi => ?_⟩
    rw [hw _ (.pt p i hp hi) (pgNeE (R.al p hp) hP hi hj0 (fun e' => R.ytb y0 hy0 (e' ▸ hp)))]
    exact he (hReach hr) i hi
  · intro y hy
    by_cases hyy : y = y0
    · subst hyy
      refine ⟨_, hk1, fun ha i hi => ?_⟩
      show PteRelA Tb Lv 1 _ (if i.val = j0.val then .invalidPTE else l0 ⟨i.val, hi⟩)
      by_cases hij : i.val = j0.val
      · rw [if_pos hij, hm _ (peAF_alignedA (waWin_modA hal) hi), if_pos (by rw [UScalar.eq_of_val_eq hij])]
        exact pteRelA_zero_inv Tb Lv 1
      · rw [if_neg hij, hw _ (.high y i hy hi) (fun e => hij (by
          rw [(peAF_injA (waWin_modA hal) (waWin_modA hal) hi hj0 e).2]))]
        exact he0 (hActH ha) i hi
    · obtain ⟨l1, hk, he⟩ := R.high y hy
      refine ⟨l1, by rw [hko y hyy]; exact hk, fun ha i hi => ?_⟩
      have hne : wa y 4096#u64 ≠ wa y0 4096#u64 := fun e => hyy (by
        have e1 := congrArg UScalar.val e
        rw [waWin_valA (R.yal y hy), waWin_valA hal] at e1
        exact UScalar.eq_of_val_eq (by omega))
      rw [hw _ (.high y i hy hi) (pgNeE (al4kHiE (R.yal y hy)) hP hi hj0 hne)]
      exact he (hActH ha) i hi

end hi

/-! ## The zero write against `extSlotWriteX` -/

/-- **The VSpace pages' words are off the ASID-table block** (a lemma hypothesis, VS gen 4's `hT` widened to the
Stage-2 pages: A64 P1's `HeapOK` / `HeapKsOff` at integration). -/
abbrev OffAsE (Pp Tb X Y T2 : Set U64) (ksb : U64) : Prop :=
  ∀ q j : U64, j.val < 512 → (q ∈ S2PgE X T2 ∨ q ∈ VsPtA Pp Tb Y) → ¬ AsW ksb (peAF q j)

section wr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **FL4's zero write at a Stage-2 slot** (module docstring). -/
theorem writeS2E {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    {a : U64} {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE (G2E T2 Sh2) (TopS2E X) a sl sh) :
    VsRelA Pp Tb Lv X Y (L.mem (L.wr s a 0#u64)) (L.ksb (L.wr s a 0#u64)) (extSlotWriteX σ sl .invalidPTE) ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s a 0#u64)) (extSlotWriteX σ sl .invalidPTE) := by
  rw [L.ksb_wr]
  rcases h with ⟨t, i, ⟨ht, -⟩, hi, rfl, rfl⟩ | ⟨r, j, hr, hj, rfl, rfl, -⟩
  · have ha : t.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E.tal t ht)
    have hm : ∀ b, Aligned b → L.mem (L.wr s (peAF t i) 0#u64) b = if peAF t i = b then 0#u64 else L.mem s b :=
      fun b hb => L.mem_wr _ _ _ _ (peAF_alignedA ha hi) hb
    exact ⟨R.of_s2WriteE E (Or.inl ht) (E.tal t ht) hi (hT t i hi (Or.inl (Or.inl ht))) hK
      (fun b hb hne => by rw [hm b hb, if_neg (Ne.symm hne)]) (Or.inl ht) (slotObjPtE ha hi) _,
      E.of_ptClearE R.yal ht hi hm⟩
  · have hj1 : j.val < 1024 := by have := s2GeomNumE.2.2.1; omega
    obtain ⟨q, j', hq, hj', e⟩ := rootWordE (E.xal r hr) hj1
    have hqa : 4096 ∣ q.val := by
      rcases hq with h | h <;> rw [h]
      · exact al4kE (E.xal r hr)
      · exact al4kHiE (E.xal r hr)
    have hqS : q ∈ S2PgE X T2 := Or.inr ⟨r, hr, hq⟩
    have hsa : Aligned (peAF r j) := by rw [e]; exact peAF_alignedA (Nat.mod_eq_zero_of_dvd hqa) hj'
    have hm : ∀ b, Aligned b → L.mem (L.wr s (peAF r j) 0#u64) b = if peAF r j = b then 0#u64 else L.mem s b :=
      fun b hb => L.mem_wr _ _ _ _ hsa hb
    refine ⟨R.of_s2WriteE E hqS hqa hj' (hT q j' hj' (Or.inl hqS)) hK
      (fun b hb hne => by rw [hm b hb, if_neg (by rw [e]; exact Ne.symm hne)]) (q := r)
      (Or.inr ⟨r, hr, Or.inl rfl⟩) (sl := .root (specPtr r) j.val) rfl _, E.of_rootClearE R.yal hr hj1 hm⟩

/-- **FL4's zero write at a high-window slot** (module docstring). -/
theorem writeHiE {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    {a : U64} {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE (G1E Tb Lv) (TopHiE Y) a sl sh) :
    VsRelA Pp Tb Lv X Y (L.mem (L.wr s a 0#u64)) (L.ksb (L.wr s a 0#u64)) (extSlotWriteX σ sl .invalidPTE) ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s a 0#u64)) (extSlotWriteX σ sl .invalidPTE) := by
  rw [L.ksb_wr]
  rcases h with ⟨t, i, ⟨ht, -, -⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, -, -⟩ := R.pt t ht
    have ha := R.al_mod ht
    have hsa := peAF_alignedA ha hi
    have hm : ∀ b, Aligned b → L.mem (L.wr s (peAF t i) 0#u64) b = if peAF t i = b then 0#u64 else L.mem s b :=
      fun b hb => L.mem_wr _ _ _ _ hsa hb
    have E1 := E.of_vsWriteE (mem' := L.mem (L.wr s (peAF t i) 0#u64)) R.yal (Or.inr (Or.inl ht)) (R.al t ht) hi
      (fun b hb hne => by rw [hm b hb, if_neg (Ne.symm hne)]) (Or.inl ht)
      (fun hp => by obtain ⟨_, h1, -⟩ := R.pool t hp; rw [hk] at h1; cases h1) (slotObjPtE ha hi) .invalidPTE
    rw [extPtSetE hk ha hi] at E1 ⊢
    exact ⟨R.of_storePteA ht hi hk (pteRelA_zero_inv Tb Lv (Lv t)) (hT t i hi (Or.inr (Or.inr (Or.inl ht))))
      (fun b hb hne => by rw [hm b (R.foot_alignedA hK b hb), if_neg (Ne.symm hne)]) (by rw [hm _ hsa, if_pos rfl])
      (fun _ h => by cases h),
      E1⟩
  · have hal := R.yal y hy
    have hsa := peAF_alignedA (waWin_modA hal) hj
    have hm : ∀ b, Aligned b → L.mem (L.wr s (peAF (wa y 4096#u64) j) 0#u64) b =
        if peAF (wa y 4096#u64) j = b then 0#u64 else L.mem s b := fun b hb => L.mem_wr _ _ _ _ hsa hb
    exact ⟨R.of_hiClearE E hK hy hj (hT _ j hj (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩)))) hm,
      E.of_vsWriteE R.yal (Or.inr (Or.inr ⟨y, hy, rfl⟩)) (al4kHiE hal) hj
        (fun b hb hne => by rw [hm b hb, if_neg (Ne.symm hne)]) (Or.inr hy)
        (fun hp => E.ypg y hy (Or.inl hp)) rfl _⟩

end wr

/-! ## Where the write lands (S3 gen 25) -/

/-- (S3 gen 25, ruling 22:14Z item 1) **Where an Ext unmap's zero write lands**: word `j < 512` of a page-aligned
page `q` that is a Stage-2 page (`S2PgE`), a window's level-1 page or a Stage-1 table of `Tb`; and the spec's outcome
changes only the heap, and there only the object `specPtr p0` of a Stage-2 root, a window, a Stage-2 table or a
Stage-1 table. -/
def ExtWrE (Tb X Y T2 : Set U64) (σ : Fl4SpecA64.State Unit) (slot : U64) (σ' : Fl4SpecA64.State Unit) : Prop :=
  (∃ q j : U64, j.val < 512 ∧ slot = peAF q j ∧ 4096 ∣ q.val ∧
    (q ∈ S2PgE X T2 ∨ (∃ y ∈ Y, q = wa y 4096#u64) ∨ q ∈ Tb)) ∧
  ∃ p0 : U64, (p0 ∈ X ∨ p0 ∈ Y ∨ p0 ∈ T2 ∨ p0 ∈ Tb) ∧
    ∃ kh, σ' = { σ with kheap := kh } ∧ ∀ p, p ≠ specPtr p0 → kh p = σ.kheap p

section wrl
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- (S3 gen 25) **A Stage-2 slot's write lands in a Stage-2 page and changes its table or root.** -/
theorem wrS2E {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {a : U64} {sl : Fl4SpecA64.ExtSlot}
    {sh : Nat} (h : SlotRelE (G2E T2 Sh2) (TopS2E X) a sl sh) :
    ExtWrE Tb X Y T2 σ a (extSlotWriteX σ sl .invalidPTE) := by
  rcases h with ⟨t, i, ⟨ht, -⟩, hi, rfl, rfl⟩ | ⟨r, j, hr, hj, rfl, rfl, -⟩
  · refine ⟨⟨t, i, hi, rfl, E.tal t ht, Or.inl (Or.inl ht)⟩, t, Or.inr (Or.inr (Or.inl ht)),
      extSlotKhX σ _ .invalidPTE, rfl, fun p hp => kheap_writeX (σ := σ) (sl := .pt (specPtr (peAF t i))) (pte := .invalidPTE) (x := p) ?_⟩
    rw [slotObjPtE (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi]
    exact hp
  · have hj1 : j.val < 1024 := by have := s2GeomNumE.2.2.1; omega
    obtain ⟨q, j', hq, hj', e⟩ := rootWordE (E.xal r hr) hj1
    refine ⟨⟨q, j', hj', e, ?_, Or.inl (Or.inr ⟨r, hr, hq⟩)⟩, r, Or.inl hr, extSlotKhX σ _ .invalidPTE, rfl,
      fun p hp => kheap_writeX (σ := σ) (sl := .root (specPtr r) j.val) (pte := .invalidPTE) (x := p) hp⟩
    rcases hq with h | h <;> rw [h]
    · exact al4kE (E.xal r hr)
    · exact al4kHiE (E.xal r hr)

/-- (S3 gen 25) **A window slot's write lands in a window's level-1 page or a Stage-1 table below it.** -/
theorem wrHiE {mem : U64 → U64} {ksb : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {a : U64}
    {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE (G1E Tb Lv) (TopHiE Y) a sl sh) :
    ExtWrE Tb X Y T2 σ a (extSlotWriteX σ sl .invalidPTE) := by
  rcases h with ⟨t, i, ⟨ht, -, -⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hj, rfl, rfl, -⟩
  · refine ⟨⟨t, i, hi, rfl, R.al t ht, Or.inr (Or.inr ht)⟩, t, Or.inr (Or.inr (Or.inr ht)),
      extSlotKhX σ _ .invalidPTE, rfl, fun p hp => kheap_writeX (σ := σ) (sl := .pt (specPtr (peAF t i))) (pte := .invalidPTE) (x := p) ?_⟩
    rw [slotObjPtE (R.al_mod ht) hi]
    exact hp
  · exact ⟨⟨_, j, hj, rfl, al4kHiE (R.yal y hy), Or.inr (Or.inl ⟨y, hy, rfl⟩)⟩, y, Or.inr (Or.inl hy),
      extSlotKhX σ _ .invalidPTE, rfl,
      fun p hp => kheap_writeX (σ := σ) (sl := .root (specPtr y) j.val) (pte := .invalidPTE) (x := p) hp⟩

end wrl

/-! ## The post -/

/-- **The post of the Ext unmaps** (module docstring); `fk` is FL4's continuation after the write (its flush). -/
abbrev ExtUnmapRelE (Pp Tb : Set U64) (Lv : U64 → Nat) (X Y T2 : Set U64) (Sh2 : U64 → Nat)
    (σ : Fl4SpecA64.State Unit) {S A : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (a : A)
    (fk : S → Result (S × A)) (r : Result (S × A)) (W : Set (Unit × Fl4SpecA64.State Unit) × Prop) : Prop :=
  (r = ok (s, a) ∧ W = ({((), σ)}, False)) ∨
    ∃ slot σ', r = fk (L.wr s slot 0#u64) ∧ W = ({((), σ')}, False) ∧
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s slot 0#u64)) (L.ksb (L.wr s slot 0#u64)) σ' ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s slot 0#u64)) σ' ∧ ExtWrE Tb X Y T2 σ slot σ'

section spec
variable {σ : Fl4SpecA64.State Unit} {k : Fl4SpecA64.ExtRootKind} {r : Fl4SpecA64.ObjRef}
  {asid : Fl4SpecA64.Asid} {va : Fl4SpecA64.Word}

/-- The spec's page unmap from the lookup's position `W`: no-op unless the frame is there, else `W`'s slot
cleared. -/
theorem extPageStE {pptr : Fl4SpecA64.ObjRef} {sz : Fl4SpecA64.VMPageSize} {W : Fl4SpecA64.ExtPos}
    (hg : Fl4SpecA64.extVaOk k va) (hv : Fl4SpecA64.vspaceForAsid asid σ = some r) (hk : Fl4SpecA64.rootKindAt σ r = k)
    (hW : Fl4SpecA64.extLookupSlot σ k.geom r va = W) :
    (¬ (W.shift = Fl4SpecA64.pageBitsForSize sz ∧ (Fl4SpecA64.ExtSlot.read σ W.slot).isPagePTE = true ∧
        Fl4SpecA64.pptrFromPte (Fl4SpecA64.ExtSlot.read σ W.slot) = pptr) →
      Fl4SpecA64.extUnmapPage (Z := Unit) k sz asid va pptr σ = ({((), σ)}, False)) ∧
    ((W.shift = Fl4SpecA64.pageBitsForSize sz ∧ (Fl4SpecA64.ExtSlot.read σ W.slot).isPagePTE = true ∧
        Fl4SpecA64.pptrFromPte (Fl4SpecA64.ExtSlot.read σ W.slot) = pptr) →
      Fl4SpecA64.extUnmapPage (Z := Unit) k sz asid va pptr σ = ({((), extSlotWriteX σ W.slot .invalidPTE)}, False)) := by
  subst hW
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [extUnmapPage_runX, extUnmapPageStX_missX (fun _ r' hv' hk' => by
      rw [hv] at hv'; cases hv'; exact extMappedEntry_noneX h)]
  · rw [extUnmapPage_runX, extUnmapPageStX_hitX hg hv hk (extMappedEntry_of_condX h)]

/-- The spec's table unmap from the search's result. -/
theorem extTableStE {pt : Fl4SpecA64.ObjRef} {Wt : Option Fl4SpecA64.ExtSlot}
    (hv : Fl4SpecA64.vspaceForAsid asid σ = some r) (hk : Fl4SpecA64.rootKindAt σ r = k)
    (hW : Fl4SpecA64.extFindTableSlot σ k.geom r va pt = Wt) :
    (Wt = none → Fl4SpecA64.extUnmapTable (Z := Unit) k asid va pt σ = ({((), σ)}, False)) ∧
    (∀ sl, Wt = some sl →
      Fl4SpecA64.extUnmapTable (Z := Unit) k asid va pt σ = ({((), extSlotWriteX σ sl .invalidPTE)}, False)) := by
  subst hW
  refine ⟨fun h => ?_, fun sl h => ?_⟩
  · rw [extUnmapTable_runX, extUnmapTableStX_missX (fun r' hv' hk' => by rw [hv] at hv'; cases hv'; exact h)]
  · rw [extUnmapTable_runX, extUnmapTableStX_hitX hv hk h]

theorem extUnmapPage_errE {pptr : Fl4SpecA64.ObjRef} {sz : Fl4SpecA64.VMPageSize} {e : Fl4SpecA64.LookupFailure}
    (h : extRootResX σ k asid = .error e) :
    Fl4SpecA64.extUnmapPage (Z := Unit) k sz asid va pptr σ = ({((), σ)}, False) := by
  rw [extUnmapPage_runX, extUnmapPageStX_noneX (by simp only [extPageSlotX, h, ite_self])]

theorem extUnmapTable_errE {pt : Fl4SpecA64.ObjRef} {e : Fl4SpecA64.LookupFailure}
    (h : extRootResX σ k asid = .error e) :
    Fl4SpecA64.extUnmapTable (Z := Unit) k asid va pt σ = ({((), σ)}, False) := by
  rw [extUnmapTable_runX, extUnmapTableStX_noneX (by simp only [extTableSlotX, h])]

end spec

/-! ## The tails -/

section tails
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}
variable {G : U64 → Nat → Prop} {Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop}

/-- **The frame check and write after the lookup** (`ept::unmap` / `unmap_page` after `lookup_slot`): against the
spec's `mapped_entry` check and `storeExtSlot`. -/
theorem pageTailE {A : Type} {s : S} {a : A} (fk : S → Result (S × A)) (hG : GoodTabE G (L.mem s) σ)
    (hTo : TopOkE G Top (L.mem s) σ)
    (hwr : ∀ x sl sh, SlotRelE G Top x sl sh →
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s x 0#u64)) (L.ksb (L.wr s x 0#u64)) (extSlotWriteX σ sl .invalidPTE) ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s x 0#u64)) (extSlotWriteX σ sl .invalidPTE))
    (hwe : ∀ x sl sh, SlotRelE G Top x sl sh → ExtWrE Tb X Y T2 σ x (extSlotWriteX σ sl .invalidPTE))
    {k : Fl4SpecA64.ExtRootKind} {r : Fl4SpecA64.ObjRef} {asid : Fl4SpecA64.Asid} {va pptr : U64}
    {sz : capability.FrameSize} (hg : Fl4SpecA64.extVaOk k va.bv) (hv : Fl4SpecA64.vspaceForAsid asid σ = some r)
    (hk : Fl4SpecA64.rootKindAt σ r = k)
    {W : Fl4SpecA64.ExtPos} (hW : Fl4SpecA64.extLookupSlot σ k.geom r va.bv = W) {lsh lsl : U64}
    (hp : WkPostE G Top W (lsh, lsl)) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
      (if lsh != psA sz then ok (s, a) else do
        let e ← st.read s lsl
        let b ← vspace.is_page e lsh
        if b then do
          let i1 ← vspace.page_base e lsh
          let i2 ← layout.paddr pptr
          if i1 != i2 then ok (s, a) else do
            let s1 ← st.write s lsl 0#u64
            fk s1
        else ok (s, a))
      (Fl4SpecA64.extUnmapPage (Z := Unit) k (frameSizeOfA sz) asid va.bv (specPtr pptr) σ) := by
  obtain ⟨hWs, hsr⟩ := hp
  simp only at hWs hsr
  obtain ⟨h12, h39, hd⟩ := descAtE hG hTo hsr
  rw [hWs] at h12 h39 hd
  have hm := pageMatchE hd pptr
  have hspec := extPageStE (sz := frameSizeOfA sz) (pptr := specPtr pptr) hg hv hk hW
  rw [hWs] at hspec
  by_cases hs : lsh = psA sz
  swap
  · rw [if_pos (bne_iff_ne.2 hs)]
    exact Or.inl ⟨rfl, hspec.1 fun h => hs (UScalar.eq_of_val_eq (h.1.trans (pbfs_eqA sz)))⟩
  rw [if_neg (by rw [hs, bne_self_eq_false]; exact Bool.false_ne_true), L.read_eq, bind_ok, is_pageE, bind_ok]
  by_cases hb : isPgE (L.mem s lsl) lsh.val = true
  swap
  · rw [if_neg hb]
    exact Or.inl ⟨rfl, hspec.1 fun h => hb (hm.1 h.2).1⟩
  rw [if_pos hb, page_baseE _ _ (by omega), bind_ok,
    show layout.paddr pptr = ok (core.num.U64.wrapping_sub pptr layout.PPTR_BASE) from rfl, bind_ok]
  by_cases hq : (⟨baseShE (L.mem s lsl) lsh.val⟩ : U64) = core.num.U64.wrapping_sub pptr layout.PPTR_BASE
  swap
  · rw [if_pos (bne_iff_ne.2 hq)]
    exact Or.inl ⟨rfl, hspec.1 fun h => hq (hm.1 h.2).2⟩
  rw [if_neg (by rw [hq, bne_self_eq_false]; exact Bool.false_ne_true), L.write_eq, bind_ok]
  obtain ⟨R1, E1⟩ := hwr _ _ _ hsr
  exact Or.inr ⟨lsl, _, rfl, hspec.2 ⟨by rw [hs, pbfs_eqA], hm.2 ⟨hb, hq⟩⟩, R1, E1, hwe _ _ _ hsr⟩

/-- **The write after the table search** (`ept::unmap_table` / `unmap_page_table` after their loops). -/
theorem tableTailE {A : Type} {s : S} {a : A} (fk : S → Result (S × A))
    (hwr : ∀ x sl sh, SlotRelE G Top x sl sh →
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s x 0#u64)) (L.ksb (L.wr s x 0#u64)) (extSlotWriteX σ sl .invalidPTE) ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s x 0#u64)) (extSlotWriteX σ sl .invalidPTE))
    (hwe : ∀ x sl sh, SlotRelE G Top x sl sh → ExtWrE Tb X Y T2 σ x (extSlotWriteX σ sl .invalidPTE))
    {k : Fl4SpecA64.ExtRootKind} {r : Fl4SpecA64.ObjRef} {asid : Fl4SpecA64.Asid} {va pt : U64}
    (hv : Fl4SpecA64.vspaceForAsid asid σ = some r) (hk : Fl4SpecA64.rootKindAt σ r = k)
    {Wt : Option Fl4SpecA64.ExtSlot} (hW : Fl4SpecA64.extFindTableSlot σ k.geom r va.bv (specPtr pt) = Wt)
    {res : Option U64} (hp : FdPostE G Top Wt res) :
    ExtUnmapRelE Pp Tb Lv X Y T2 Sh2 σ st s a fk
      (match (generalizing := false) res with
        | none => ok (s, a)
        | some slot => do
          let s1 ← st.write s slot 0#u64
          fk s1)
      (Fl4SpecA64.extUnmapTable (Z := Unit) k asid va.bv (specPtr pt) σ) := by
  have hspec := extTableStE hv hk hW
  cases res with
  | none => exact Or.inl ⟨rfl, hspec.1 hp⟩
  | some x =>
    obtain ⟨sl, sh, hWt, hsr⟩ := hp
    obtain ⟨R1, E1⟩ := hwr _ _ _ hsr
    refine Or.inr ⟨x, _, ?_, hspec.2 sl hWt, R1, E1, hwe _ _ _ hsr⟩
    simp only [L.write_eq, bind_ok] <;> rfl

end tails

end

end Fl4ProofsA64.P3
