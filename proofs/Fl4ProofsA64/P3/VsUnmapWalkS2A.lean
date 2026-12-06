/-
P3 (aarch64, A64 P7, line `t2z`): **the Stage-2 table unmap zeroes the one reachable descriptor that names the table**
(`ept_unmap_table_zeroA`; the walk bridge of `ept::unmap_table`, the converse of `VsWalkS2A.lookup_walk_s2A`).

* `WalkSlotA.inv`, `walkIdx_idxME`, `peAF_inj4k`: the shapes the loop proof needs.
* `UmLvA` (`.tab`, `.root`): the facts of one level of the search (its entries are `S2EntryA`, a valid entry names a
  reachable tracked child one level down, no entry of a shift-12 table is the target word `w`).
* `ept_unmap_table_loop_hitA`: if the target word `w` (a reachable valid descriptor naming `pt`) lies on the walk
  `WalkSlotA` of `va` from the current table, the search returns `w` (the first descriptor naming `pt` on the walk is
  `w`, by the forest property `inj2`).
* `ept_unmap_table_zeroA`: the whole `ept::unmap_table` at an installed Stage-2 root writes `0` at `w`.

This replaces the arm premise [J] `hUniq` (`PtUniqT2A`) of `JStage3A.ptUnmapT2A` (`VsUniqA.t2` gives the walk, `inj2`
the identification). No named premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkS2A
import Fl4ProofsA64.P3.VsUniqStaleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- A walk from `t` is its own slot, or goes down through the valid table descriptor of its slot. -/
theorem WalkSlotA.inv {P : U64 → Prop} {mem : U64 → U64} {va t w : U64} {sh n : Nat}
    (h : WalkSlotA P mem va t sh n w) :
    w = peAF t (walkIdx va sh n) ∨
      ((mem (peAF t (walkIdx va sh n)) &&& 3#u64) = 3#u64 ∧ 12 < sh ∧ P (dTabA (mem (peAF t (walkIdx va sh n)))) ∧
        WalkSlotA P mem va (dTabA (mem (peAF t (walkIdx va sh n)))) (sh - 9) 512 w) := by
  cases h with
  | here t sh n => exact Or.inl rfl
  | down t sh n w h3 h12 hP hw => exact Or.inr ⟨h3, h12, hP, hw⟩

theorem walkIdx_idxME (va sh : U64) {k : Nat} (hk : k ≤ 10) : walkIdx va sh.val (2 ^ k) = idxME va sh k := by
  apply UScalar.eq_of_val_eq
  rw [walkIdx_val _ _ _ (Nat.two_pow_pos k)
    (Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (show k ≤ 64 by omega)) le_rfl), idxME_val va sh hk]

/-- Two entry addresses of 4 KiB-aligned tables are one address only in one table. -/
theorem peAF_inj4k {p q i j : U64} (hp : p.val % 4096 = 0) (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (hj : j.val < 512) (h : peAF p i = peAF q j) : p = q := by
  have bp : p.val < 2 ^ 64 := p.bv.isLt
  have bq : q.val < 2 ^ 64 := q.bv.isLt
  have e := congrArg UScalar.val h
  rw [peAF_valA (by omega) hi, peAF_valA (by omega) hj] at e
  apply UScalar.eq_of_val_eq
  omega

/-- **One level of the search.** -/
def UmLvA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (w tb sh : U64)
    (k : Nat) : Prop :=
  (∀ i : U64, i.val < 2 ^ k → 12 < sh.val → S2EntryA Pp X T2 Sh2 mem σ (peAF tb i)) ∧
  (∀ i : U64, i.val < 2 ^ k → 12 < sh.val → (mem (peAF tb i) &&& 3#u64) = 3#u64 →
    dTabA (mem (peAF tb i)) ∈ T2 ∧ Sh2 (dTabA (mem (peAF tb i))) = sh.val - 9 ∧
      S2ReachA Pp X T2 Sh2 mem σ (dTabA (mem (peAF tb i)))) ∧
  (sh.val = 12 → ∀ i : U64, i.val < 2 ^ k → peAF tb i ≠ w)

theorem UmLvA.tab {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {w t sh : U64} (ht : t ∈ T2)
    (hre : S2ReachA Pp X T2 Sh2 mem σ t) (hS : Sh2 t = sh.val) (hw : S2EntryA Pp X T2 Sh2 mem σ w) :
    UmLvA Pp X T2 Sh2 mem σ w t sh 9 := by
  refine ⟨fun i hi h12 => Or.inr ⟨t, i, hre, ht, by omega, by simpa using hi, rfl⟩, fun i hi h12 h3 => ?_, ?_⟩
  · have hi' : i.val < 512 := by simpa using hi
    obtain ⟨hch, hs⟩ := s2_child_validA E hre ht (by omega) hi' h3
    exact ⟨hch, by omega, S2ReachA.stepPt hre ht (by omega) hi' h3 hch⟩
  · intro hsh i hi hwe
    have hi' : i.val < 512 := by simpa using hi
    have htal : t.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E.tal t ht)
    rcases hw with ⟨r, i', hact, hi'', hwr⟩ | ⟨t', i', -, ht', h12', hi3, hwt⟩
    · have hi1k : i'.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      obtain ⟨q, j, hq, hj, e⟩ := rootWordE (E.xal r hact.1) hi1k
      have hqal : q.val % 4096 = 0 := by
        rcases hq with hq' | hq'
        · rw [hq']; exact Nat.mod_eq_zero_of_dvd (al4kE (E.xal r hact.1))
        · rw [hq']; exact Nat.mod_eq_zero_of_dvd (al4kHiE (E.xal r hact.1))
      have hqt : q = t := peAF_inj4k hqal htal hj hi' (e.symm.trans (hwr.symm.trans hwe.symm))
      obtain ⟨h1, h2⟩ := E.t2x t ht r hact.1
      rcases hq with hq' | hq'
      · exact h1 (by rw [← hqt, hq'])
      · exact h2 (by rw [← hqt, hq'])
    · have htt : t' = t := peAF_inj4k (Nat.mod_eq_zero_of_dvd (E.tal t' ht')) htal hi3 hi' (hwt.symm.trans hwe.symm)
      subst htt
      omega

theorem UmLvA.root {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {w r sh : U64} {k : Nat}
    (hact : ActiveS2RootA Pp X σ r) (hk : Fl4SpecA64.s2Geom.topMask + 1 = 2 ^ k)
    (hS : sh.val = Fl4SpecA64.s2Geom.topShift) : UmLvA Pp X T2 Sh2 mem σ w r sh k := by
  refine ⟨fun i hi _ => Or.inl ⟨r, i, hact, by omega, rfl⟩, fun i hi h12 h3 => ?_, fun h => ?_⟩
  · obtain ⟨hch, hs⟩ := s2_root_childA E hact.1 hact (by omega) h3
    exact ⟨hch, by omega, S2ReachA.stepRoot hact (by omega) h3 hch⟩
  · exfalso
    rcases s2GeomNumE.1 with h' | h' <;> omega

set_option maxHeartbeats 4000000 in
/-- **`ept::unmap_table_loop` finds the target word** (module docstring). -/
theorem ept_unmap_table_loop_hitA {s : S} (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hinj : ∀ w1 w2, S2EntryA Pp X T2 Sh2 (L.mem s) σ w1 → S2EntryA Pp X T2 Sh2 (L.mem s) σ w2 →
      (L.mem s w1 &&& 3#u64) = 3#u64 → (L.mem s w2 &&& 3#u64) = 3#u64 → dTabA (L.mem s w1) = dTabA (L.mem s w2) →
      dTabA (L.mem s w1) ∈ T2 → w1 = w2)
    {va pt w : U64} (hw : S2EntryA Pp X T2 Sh2 (L.mem s) σ w) (h3 : (L.mem s w &&& 3#u64) = 3#u64)
    (hd : dTabA (L.mem s w) = pt) (hpt : pt ∈ T2)
    (table shift mask rem : U64) (k : Nat) (hk : k ≤ 10) (hmk : mask.val = 2 ^ k - 1)
    (hsh : shift.val = 12 + 9 * rem.val) (hrem : rem.val ≤ 3)
    (hLv : UmLvA Pp X T2 Sh2 (L.mem s) σ w table shift k)
    (hW : WalkSlotA (· ∈ T2) (L.mem s) va table shift.val (2 ^ k) w) :
    ept.unmap_table_loop st s va pt table shift mask rem ⦃ r => r = some w ⦄ := by
  unfold ept.unmap_table_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.val)
    (inv := fun x => ∃ k, k ≤ 10 ∧ x.2.2.1.val = 2 ^ k - 1 ∧ x.2.1.val = 12 + 9 * x.2.2.2.val ∧
      x.2.2.2.val ≤ 3 ∧ UmLvA Pp X T2 Sh2 (L.mem s) σ w x.1 x.2.1 k ∧
      WalkSlotA (· ∈ T2) (L.mem s) va x.1 x.2.1.val (2 ^ k) w)
  · rintro ⟨tb, sh, mk, rm⟩ ⟨k, hk, hmk, hsh, hrem, ⟨hEnt, hCh, h12⟩, hW⟩
    simp only at hmk hsh hrem hEnt hCh h12 hW
    dsimp only
    have hi : (idxME va sh k).val < 2 ^ k := by
      rw [idxME_val va sh hk]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
    have hinv := WalkSlotA.inv hW
    rw [walkIdx_idxME va sh hk] at hinv
    unfold ept.unmap_table_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < rm.val := by scalar_tac
      have hsh12 : 12 < sh.val := by omega
      have hs64 : sh.val < 64 := by omega
      rw [ept_entry_addrE _ _ _ _ hs64 hmk, bind_ok, L.read_eq, bind_ok, ept_is_tableE, vs_is_tableE, bind_ok]
      by_cases hc : 12 < sh.val ∧ (L.mem s (peAF tb (idxME va sh k)) &&& 3#u64) = 3#u64
      · rw [if_pos (decide_eq_true hc)]
        rw [ept_table_ofE, table_of_eqA, bind_ok]
        by_cases hq : dTabA (L.mem s (peAF tb (idxME va sh k))) = pt
        · rw [if_pos hq]
          have hsl := hinj _ w (hEnt _ hi hsh12) hw hc.2 h3 (hq.trans hd.symm) (by rw [hq]; exact hpt)
          exact (WP.spec_ok _).2 (by rw [hsl])
        · rw [if_neg hq]
          simp only [lift, bind_ok]
          obtain ⟨rm1, hle, hrm1⟩ := spec_ex_fd (U64.sub_spec (x := rm) (y := 1#u64) (by scalar_tac))
          rw [hle, bind_ok]
          have hr1 : rm1.val = rm.val - 1 := by scalar_tac
          have e9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := wsub9E (by omega)
          obtain ⟨hchT, hchS, hchR⟩ := hCh _ hi hsh12 hc.2
          have hinv' := hinv
          rcases hinv with hwe | ⟨-, -, -, hW'⟩
          · exact absurd (by rw [← hwe]; exact hd) hq
          · refine (WP.spec_ok _).2 ⟨⟨9, by norm_num, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · show (511#u64 : U64).val = 2 ^ 9 - 1
              decide
            · show (core.num.U64.wrapping_sub sh 9#u64).val = 12 + 9 * rm1.val
              omega
            · show rm1.val ≤ 3
              omega
            · exact UmLvA.tab E hchT hchR (by show Sh2 _ = (core.num.U64.wrapping_sub sh 9#u64).val; omega) hw
            · show WalkSlotA _ _ _ _ _ (2 ^ 9) _
              rw [e9]; exact hW'
            · show rm1.val < rm.val
              omega
      · exfalso
        apply hc
        refine ⟨hsh12, ?_⟩
        rcases hinv with hwe | ⟨hv3, -⟩
        · rw [← hwe]; exact h3
        · exact hv3
    · exfalso
      have h0 : rm.val = 0 := by scalar_tac
      rcases hinv with hwe | ⟨-, h12', -⟩
      · exact h12 (by omega) _ hi hwe.symm
      · omega
  · exact ⟨k, hk, hmk, hsh, hrem, hLv, hW⟩

/-- The spec's installed root is a root: `vspaceForAsid` of the ASID names it. -/
theorem S2RootOfAsidA.vspace {asid r : U64} (h : S2RootOfAsidA Pp X σ asid r) :
    Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr r) := by
  obtain ⟨-, p, f, h0, hp, htab, hk, hf⟩ := h
  rw [vspaceForAsid_posA h0, specVsA_eqA htab hk, hf]
  rfl

set_option maxHeartbeats 4000000 in
/-- **`ept::unmap_table` at the installed Stage-2 root zeroes the target word** (module docstring). -/
theorem ept_unmap_table_zeroA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536)
    (hinj : ∀ w1 w2, S2EntryA Pp X T2 Sh2 (L.mem s) σ w1 → S2EntryA Pp X T2 Sh2 (L.mem s) σ w2 →
      (L.mem s w1 &&& 3#u64) = 3#u64 → (L.mem s w2 &&& 3#u64) = 3#u64 → dTabA (L.mem s w1) = dTabA (L.mem s w2) →
      dTabA (L.mem s w1) ∈ T2 → w1 = w2)
    {va pt w r : U64} (hr : S2RootOfAsidA Pp X σ asid r) (hpt : pt ∈ T2)
    (hw : S2EntryA Pp X T2 Sh2 (L.mem s) σ w) (h3 : (L.mem s w &&& 3#u64) = 3#u64) (hd : dTabA (L.mem s w) = pt)
    (hW : WalkSlotA (· ∈ T2) (L.mem s) va r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w)
    {s2 : S} {a2 : A} (h : ept.unmap_table st ar s a asid va pt = ok (s2, a2)) : L.mem s2 w = 0#u64 := by
  obtain ⟨r0, hr0, hok, herr⟩ := spec_ex_fd (ept_findE (st := st) R hX h16)
  have hv := hr.vspace
  unfold ept.unmap_table at h
  rw [hr0, bind_ok] at h
  rcases r0 with w0 | e
  · obtain ⟨hwX, hres⟩ := hok w0 rfl
    obtain ⟨hv0, -⟩ := extRootResX_okE hres
    have hw0 : w0 = r := specPtr_inj (Option.some.inj (hv0.symm.trans hv))
    subst hw0
    obtain ⟨n, hn, hnv⟩ := hIpa
    obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, hmk1⟩ := s2StartE' hnv
    dsimp only at h
    rw [hn, bind_ok, hg, bind_ok] at h
    simp only [lift, bind_ok] at h
    have hact := activeS2RootA_of_vspaceForAsid R hwX hv0
    have hgeo := s2GeomNumE
    have hlvl : g.top_shift.val = 12 + 9 * (core.num.U64.wrapping_sub g.levels 1#u64).val := by
      rw [hts, hrem]; rcases hgeo.1 with h' | h' <;> rcases hgeo.2.2.2.1 with h'' | h'' <;> omega
    have hlvl3 : (core.num.U64.wrapping_sub g.levels 1#u64).val ≤ 3 := by
      rw [hrem]; rcases hgeo.2.2.2.1 with h'' | h'' <;> omega
    have hloop := ept_unmap_table_loop_hitA (st := st) E hinj hw h3 hd hpt w0 g.top_shift g.top_mask
      (core.num.U64.wrapping_sub g.levels 1#u64) kk hkk hmk hlvl hlvl3
      (UmLvA.root E hact hmk1 hts)
      (by rw [hts, ← hmk1]; exact hW)
    obtain ⟨res, hres', hpost⟩ := spec_ex_fd hloop
    subst hpost
    rw [hres', bind_ok] at h
    simp only [L.write_eq, bind_ok] at h
    obtain ⟨a1, -, h⟩ := bind_eq_ok h
    have e2 := okinj h
    simp only [Prod.mk.injEq] at e2
    rw [← e2.1]
    exact L.mem_wr_same (E.foot_alignedE (fun y hy => R.yal y hy) w (S2EntryA.foot E.xal hw))
  · exfalso
    have := herr e rfl
    obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX (hr.kind E)
    rw [hv] at hv0
    cases hv0
    rw [extRootResX_okX hv hk0] at this
    cases this

set_option maxHeartbeats 4000000 in
/-- **`vspace::unmap_page_table` at an installed Stage-2 root zeroes the target word** (the dispatch of
`unmap_page_table_s2E`, then `ept_unmap_table_zeroA`). -/
theorem unmap_page_table_zeroA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536)
    (hinj : ∀ w1 w2, S2EntryA Pp X T2 Sh2 (L.mem s) σ w1 → S2EntryA Pp X T2 Sh2 (L.mem s) σ w2 →
      (L.mem s w1 &&& 3#u64) = 3#u64 → (L.mem s w2 &&& 3#u64) = 3#u64 → dTabA (L.mem s w1) = dTabA (L.mem s w2) →
      dTabA (L.mem s w1) ∈ T2 → w1 = w2)
    {va pt w r : U64} (hr : S2RootOfAsidA Pp X σ asid r) (hpt : pt ∈ T2)
    (hw : S2EntryA Pp X T2 Sh2 (L.mem s) σ w) (h3 : (L.mem s w &&& 3#u64) = 3#u64) (hd : dTabA (L.mem s w) = pt)
    (hW : WalkSlotA (· ∈ T2) (L.mem s) va r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w)
    {s2 : S} {a2 : A} (h : vspace.unmap_page_table st ar s a asid va pt = ok (s2, a2)) : L.mem s2 w = 0#u64 := by
  have hk := hr.kind E
  obtain ⟨r0, hr0, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r0 with w0 | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv, hkind⟩ := rawKindE R hX hrel
  rw [hv] at hv0
  cases hv0
  rcases hkind with ⟨-, h'⟩ | ⟨ht1, -, -⟩ | ⟨-, -, h'⟩
  · rw [h'] at hk0; cases hk0
  swap
  · rw [h'] at hk0; cases hk0
  have h1 : (w0 &&& 3#u64) = 1#u64 := (tagNE w0 1 1#u64 rfl).2 ht1
  have hu : vspace.unmap_page_table st ar s a asid va pt = ept.unmap_table st ar s a asid va pt := by
    unfold vspace.unmap_page_table
    rw [hr0, bind_ok]
    simp only [lift, bind_ok, rtag, rs2, h1, eq_self_iff_true, if_true, ↓reduceIte]
  rw [hu] at h
  exact ept_unmap_table_zeroA R E hX hIpa h16 hinj hr hpt hw h3 hd hW h

end

end

end Fl4ProofsA64.P3
