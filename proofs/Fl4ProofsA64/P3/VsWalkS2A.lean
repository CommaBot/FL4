/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **the walk bridge of `ept::lookup_slot`** (`lookup_walk_s2A`, the Stage-2
twin of `lookup_walkA`): the returned slot is on `WalkSlotA` of every address that shares the walk's indices with the
looked-up one (shifts at or above the returned one), from the active Stage-2 root. The loop is
`vspace::lookup_pt_slot_loop` (`ept_lookup_loopE`); the root level has `topMask + 1` entries. No premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkSlotA
import Fl4ProofsA64.P3.ExtVsTopA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- A valid table descriptor of a reachable Stage-2 table names a tracked table one level down. -/
theorem s2_child_validA {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {t i : U64}
    (hr : S2ReachA Pp X T2 Sh2 mem σ t) (ht : t ∈ T2) (h12 : 12 < Sh2 t) (hi : i.val < 512)
    (h3 : (mem (peAF t i) &&& 3#u64) = 3#u64) :
    dTabA (mem (peAF t i)) ∈ T2 ∧ Sh2 (dTabA (mem (peAF t i))) = Sh2 t - 9 := by
  obtain ⟨pt, hk, -, hrel⟩ := E.s2pt t ht
  have hd := (hrel hr i hi).1
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  rcases hpte : Fl4SpecA64.ptApply pt i.bv with _ | ⟨a, sm, at', r⟩ | ppn
  · rw [hpte] at hd
    have h0 : dBitA (mem (peAF t i)) 0 = false := hd
    rw [hb0] at h0; cases h0
  · rw [hpte] at hd
    have := hd.2.1.1 hb1
    omega
  · rw [hpte] at hd
    exact hd.2.2.2.2.2

/-- A valid root entry of an active Stage-2 root names a tracked table one level down. -/
theorem s2_root_childA {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {r i : U64}
    (hr : r ∈ X) (ha : ActiveS2RootA Pp X σ r) (hi : i.val < Fl4SpecA64.s2Geom.topMask + 1)
    (h3 : (mem (peAF r i) &&& 3#u64) = 3#u64) :
    dTabA (mem (peAF r i)) ∈ T2 ∧ Sh2 (dTabA (mem (peAF r i))) = Fl4SpecA64.s2Geom.topShift - 9 := by
  obtain ⟨es, hk, hrel⟩ := E.s2root r hr
  have hi1k : i.val < 1024 := by have := s2Top1k; omega
  have hd := (hrel ha i hi1k hi).1
  obtain ⟨hb0, hb1⟩ := (and3_bits_sh _).1 h3
  have htop : 12 < Fl4SpecA64.s2Geom.topShift := by rcases s2GeomNumE.1 with h | h <;> omega
  rcases hpte : es ⟨i.val, hi1k⟩ with _ | ⟨a, sm, at', r'⟩ | ppn
  · rw [hpte] at hd
    have h0 : dBitA (mem (peAF r i)) 0 = false := hd
    rw [hb0] at h0; cases h0
  · rw [hpte] at hd
    have := hd.2.1.1 hb1
    omega
  · rw [hpte] at hd
    exact hd.2.2.2.2.2

/-- `s2StartE` with the root level's entry count. -/
theorem s2StartE' {n : U64} (hnv : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) :
    ∃ g kk, ept.geom n = ok g ∧ kk ≤ 10 ∧ g.top_mask.val = 2 ^ kk - 1 ∧ g.top_shift.val < 64 ∧
      g.top_shift.val = Fl4SpecA64.s2Geom.topShift ∧
      (core.num.U64.wrapping_sub g.levels 1#u64).val = Fl4SpecA64.s2Geom.levels - 1 ∧
      Fl4SpecA64.s2Geom.topMask + 1 = 2 ^ kk := by
  obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, -⟩ := s2StartE hnv
  obtain ⟨g', hg', -, htm, -⟩ := ept_geomE n
  rw [hg] at hg'
  have hgg : g' = g := (ok_inj_ff hg').symm
  subst hgg
  have hg2 : Fl4SpecA64.s2GeomOf n.val = Fl4SpecA64.s2Geom := by rw [hnv]; rfl
  rw [hg2] at htm
  refine ⟨g', kk, hg, hkk, hmk, h64, hts, hrem, ?_⟩
  rw [← htm, hmk]
  exact Nat.sub_add_cancel Nat.one_le_two_pow

/-- Two addresses agree on the walk indices from shift `sh` up, for every entry count `2 ^ e` the walk can use
(the bits stay below bit 48: the Stage-2 IPA space). -/
def AgreeWA (va' va : U64) (sh : Nat) : Prop :=
  ∀ k e : Nat, sh ≤ k → k + e ≤ 48 → walkIdx va' k (2 ^ e) = walkIdx va k (2 ^ e)

theorem s2Geom_fit48 : ∃ e, Fl4SpecA64.s2Geom.topMask + 1 = 2 ^ e ∧ Fl4SpecA64.s2Geom.topShift + e ≤ 48 := by
  rcases s2Geom_casesX with h | h | h <;> rw [h] <;>
    first | exact ⟨10, by decide, by decide⟩ | exact ⟨5, by decide, by decide⟩ | exact ⟨9, by decide, by decide⟩

/-- The loop invariant below the root. -/
def LkS2WA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (va p : U64)
    (x : U64 × U64 × U64) : Prop :=
  ∃ t, t ∈ T2 ∧ S2ReachA Pp X T2 Sh2 mem σ t ∧ Sh2 t = x.1.val ∧ x.2.2.val ≤ 2 ∧ x.1.val = 12 + 9 * x.2.2.val ∧
    x.2.1 = peAF t (idxA va x.1) ∧
    ∀ va' : U64, AgreeWA va' va x.1.val →
      ∀ w, WalkSlotA (· ∈ T2) mem va' t x.1.val 512 w →
        WalkSlotA (· ∈ T2) mem va' p Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w

set_option maxHeartbeats 4000000 in
theorem lookup_walk_s2A {s : S} (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {p n : U64} (hp : p ∈ X)
    (hact : ActiveS2RootA Pp X σ p) (hn : n.val = Fl4SpecA64.fl4A64Platform.s2IpaBits) (va : U64) :
    ept.lookup_slot st s p va n ⦃ lu => ∀ va' : U64, AgreeWA va' va lu.shift.val →
      WalkSlotA (· ∈ T2) (L.mem s) va' p Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) lu.slot ⦄ := by
  obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, hmk1⟩ := s2StartE' hn
  obtain ⟨-, -, -, -, htop⟩ := s2StartE hn
  have hxal : 8192 ∣ p.val := E.xal p hp
  unfold ept.lookup_slot
  rw [hg, bind_ok, ept_entry_addrE _ _ _ _ h64 hmk, bind_ok]
  simp only [lift, bind_ok]
  rw [ept_lookup_loopE]
  have hidx0 : (idxME va g.top_shift kk).val = va.val / 2 ^ Fl4SpecA64.s2Geom.topShift % (Fl4SpecA64.s2Geom.topMask + 1) := by
    rw [idxME_val va _ hkk, hts, hmk1]
  have hwi : walkIdx va Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) = idxME va g.top_shift kk := by
    apply UScalar.eq_of_val_eq
    rw [walkIdx_val _ _ _ (by omega) (by have := s2GeomNumE.2.2.1; omega), hidx0]
  have hlvl := s2GeomNumE
  have loop : vspace.lookup_pt_slot_loop st s va g.top_shift (peAF p (idxME va g.top_shift kk))
      (core.num.U64.wrapping_sub g.levels 1#u64) ⦃ r => ∀ va' : U64,
        AgreeWA va' va r.1.val →
        WalkSlotA (· ∈ T2) (L.mem s) va' p Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) r.2 ⦄ := by
    unfold vspace.lookup_pt_slot_loop
    apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
      (inv := fun x => LkS2WA Pp X T2 Sh2 (L.mem s) σ va p x ∨
        x = (g.top_shift, peAF p (idxME va g.top_shift kk), core.num.U64.wrapping_sub g.levels 1#u64))
    · rintro ⟨sh, sl, lv⟩ hx
      rcases hx with ⟨t, ht, hre, hS, hl3, hsh, e, K⟩ | hx
      · simp only at hS hl3 hsh e K
        subst e
        have hfin : ∀ va' : U64, AgreeWA va' va sh.val →
            WalkSlotA (· ∈ T2) (L.mem s) va' p Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1)
              (peAF t (idxA va sh)) := by
          intro va' hv
          refine K va' hv _ ?_
          have := WalkSlotA.here (P := (· ∈ T2)) (mem := L.mem s) (va := va') t sh.val 512
          have e : walkIdx va' sh.val 512 = walkIdx va sh.val 512 := by
            simpa using hv sh.val 9 le_rfl (by omega)
          rwa [e, ← idxA_walkIdxA] at this
        dsimp only
        unfold vspace.lookup_pt_slot_loop.body
        split
        · rename_i hpos
          have hpos' : 0 < lv.val := by simpa using hpos
          rw [L.read_eq, bind_ok, is_table_eqA _ _ (by omega), bind_ok]
          have hidx := idxA_lt va sh
          by_cases ht3 : (L.mem s (peAF t (idxA va sh)) &&& 3#u64) = 3#u64
          · rw [if_pos (by simp [ht3])]
            have h12 : 12 < Sh2 t := by omega
            obtain ⟨hch, hchS⟩ := s2_child_validA E hre ht h12 hidx ht3
            step as ⟨lv1, hlv1⟩
            have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
              simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
            simp only [lift, bind_ok, table_of_eqA]
            rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
            simp only [bind_ok]
            refine (WP.spec_ok _).2 ⟨Or.inl ⟨_, hch, S2ReachA.stepPt hre ht h12 hidx ht3 hch, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
            · simp only; rw [h9]; omega
            · simp only; omega
            · simp only; rw [h9]; omega
            · intro va' hv w hw
              rw [h9] at hv
              simp only [h9] at hw
              have hk : walkIdx va' sh.val 512 = idxA va sh := by
                have e : walkIdx va' sh.val 512 = walkIdx va sh.val 512 := by
                  simpa using hv sh.val 9 (by omega) (by omega)
                rw [e, idxA_walkIdxA]
              refine K va' (fun k e hk' he => hv k e (by omega) he) w (.down t sh.val 512 w ?_ (by omega) ?_ ?_) <;> rw [hk]
              · exact ht3
              · exact hch
              · exact hw
            · show lv1.val < lv.val
              omega
          · rw [if_neg (by simp [ht3])]
            exact (WP.spec_ok _).2 hfin
        · exact (WP.spec_ok _).2 hfin
      · simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        have hlv0 : (core.num.U64.wrapping_sub g.levels 1#u64).val = Fl4SpecA64.s2Geom.levels - 1 := hrem
        have hi0 : (idxME va g.top_shift kk).val < Fl4SpecA64.s2Geom.topMask + 1 := by
          rw [hidx0]; exact Nat.mod_lt _ (by omega)
        have hfin0 : ∀ va' : U64, AgreeWA va' va g.top_shift.val →
            WalkSlotA (· ∈ T2) (L.mem s) va' p Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1)
              (peAF p (idxME va g.top_shift kk)) := by
          intro va' hv
          have := WalkSlotA.here (P := (· ∈ T2)) (mem := L.mem s) (va := va') p
            Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1)
          obtain ⟨e0, he0, hfit⟩ := s2Geom_fit48
          have e1 : walkIdx va' Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) =
              walkIdx va Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) := by
            rw [he0]; exact hv Fl4SpecA64.s2Geom.topShift e0 (by omega) (by omega)
          rw [e1, hwi] at this
          exact this
        dsimp only
        unfold vspace.lookup_pt_slot_loop.body
        split
        · rename_i hpos
          have hpos' : 0 < (core.num.U64.wrapping_sub g.levels 1#u64).val := by simpa using hpos
          rw [L.read_eq, bind_ok, is_table_eqA _ _ (by omega), bind_ok]
          by_cases ht3 : (L.mem s (peAF p (idxME va g.top_shift kk)) &&& 3#u64) = 3#u64
          · rw [if_pos (by simp [ht3])]
            obtain ⟨hch, hchS⟩ := s2_root_childA E hp hact hi0 ht3
            step as ⟨lv1, hlv1⟩
            have h9 : (core.num.U64.wrapping_sub g.top_shift 9#u64).val = g.top_shift.val - 9 := by
              simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
            simp only [lift, bind_ok, table_of_eqA]
            rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
            simp only [bind_ok]
            refine (WP.spec_ok _).2 ⟨Or.inl ⟨_, hch, S2ReachA.stepRoot hact hi0 ht3 hch, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
            · simp only; rw [h9]; omega
            · simp only; rcases hlvl.1 with h | h <;> rcases hlvl.2.2.2.1 with h' | h' <;> omega
            · simp only; rw [h9]; rcases hlvl.1 with h | h <;> rcases hlvl.2.2.2.1 with h' | h' <;> omega
            · intro va' hv w hw
              rw [h9] at hv
              simp only [h9] at hw
              have hk : walkIdx va' g.top_shift.val (Fl4SpecA64.s2Geom.topMask + 1) = idxME va g.top_shift kk := by
                obtain ⟨e0, he0, hfit⟩ := s2Geom_fit48
                have e1 : walkIdx va' Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) =
                    walkIdx va Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) := by
                  rw [he0]; exact hv Fl4SpecA64.s2Geom.topShift e0 (by omega) (by omega)
                rw [hts, e1]; exact hwi
              rw [← hts]
              refine .down p g.top_shift.val (Fl4SpecA64.s2Geom.topMask + 1) w ?_ (by omega) ?_ ?_ <;> rw [hk]
              · exact ht3
              · exact hch
              · exact hw
            · show lv1.val < _
              omega
          · rw [if_neg (by simp [ht3])]
            exact (WP.spec_ok _).2 hfin0
        · rename_i hz
          have hlv2 : 2 ≤ (core.num.U64.wrapping_sub g.levels 1#u64).val := by
            rw [hlv0]; rcases hlvl.2.2.2.1 with h | h <;> omega
          exact absurd hz (by scalar_tac)
    · exact Or.inr rfl
  refine WP.spec_bind loop ?_
  rintro ⟨sh, sl⟩ h
  exact (WP.spec_ok _).2 h

end

end Fl4ProofsA64.P3
