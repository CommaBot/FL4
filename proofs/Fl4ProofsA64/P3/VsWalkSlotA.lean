/-
P3 (aarch64, Stage 5 vsinv): **the walk bridge of `lookup_pt_slot`** (`lookup_walkA`): the returned slot is on
`WalkSlotA` of every address that shares the walk's indices with the looked-up one (shifts at or above the returned
one), from the root table. No premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

theorem idxA_walkIdxA (v sh : U64) : idxA v sh = walkIdx v sh.val 512 := by
  apply UScalar.eq_of_val_eq
  rw [idxA_val, walkIdx_val _ _ _ (by norm_num) (by norm_num)]

/-- The loop invariant: a table `p` of the walk with the continuation from the root. -/
def LkSlotWA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb vaddr root : U64) (x : U64 × U64 × U64) : Prop :=
  ∃ p ∈ Tb, VsReachA Pp Tb Y mem ksb p ∧ x.2.2.val ≤ 3 ∧ x.1.val = 12 + 9 * x.2.2.val ∧ Lv p + x.2.2.val = 3 ∧
    x.2.1 = peAF p (idxA vaddr x.1) ∧
    ∀ va : U64, (∀ k, x.1.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
      ∀ w, WalkSlotA (S1TabA Tb Y) mem va p x.1.val 512 w → WalkSlotA (S1TabA Tb Y) mem va root 39 512 w

set_option maxHeartbeats 4000000 in
theorem lookup_walkA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    {root : U64} (hr : root ∈ Tb) (h0 : Lv root = 0)
    (hreach : VsReachA Pp Tb Y (L.mem s) (L.ksb s) root) (vaddr : U64) :
    vspace.lookup_pt_slot st s root vaddr ⦃ lu => ∀ va : U64,
      (∀ k, lu.shift.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
      WalkSlotA (S1TabA Tb Y) (L.mem s) va root 39 512 lu.slot ⦄ := by
  unfold vspace.lookup_pt_slot
  rw [entry_addr_eqA _ _ _ (by simp)]
  simp only [bind_ok]
  have e39 : vspace.TOP_LEVEL_SHIFT.val = 39 := by simp
  have loop : vspace.lookup_pt_slot_loop st s vaddr vspace.TOP_LEVEL_SHIFT
      (peAF root (idxA vaddr vspace.TOP_LEVEL_SHIFT)) 3#u64 ⦃ r => ∀ va : U64,
        (∀ k, r.1.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
        WalkSlotA (S1TabA Tb Y) (L.mem s) va root 39 512 r.2 ⦄ := by
    unfold vspace.lookup_pt_slot_loop
    apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
      (inv := LkSlotWA Pp Tb Y Lv (L.mem s) (L.ksb s) vaddr root)
    · rintro ⟨sh, sl, lv⟩ ⟨p, hp, hre, hl3, hsh, hlv, e, K⟩
      simp only at hl3 hsh hlv e K
      subst e
      have hfin : ∀ va : U64, (∀ k, sh.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
          WalkSlotA (S1TabA Tb Y) (L.mem s) va root 39 512 (peAF p (idxA vaddr sh)) := by
        intro va hv
        refine K va hv _ ?_
        have := WalkSlotA.here (P := S1TabA Tb Y) (mem := L.mem s) (va := va) p sh.val 512
        rwa [hv _ le_rfl, ← idxA_walkIdxA] at this
      dsimp only
      unfold vspace.lookup_pt_slot_loop.body
      split
      · rename_i hpos
        have hpos' : 0 < lv.val := by simpa using hpos
        rw [L.read_eq, bind_ok, is_table_eqA _ _ (by omega), bind_ok]
        have hidx := idxA_lt vaddr sh
        by_cases ht3 : (L.mem s (peAF p (idxA vaddr sh)) &&& 3#u64) = 3#u64
        · rw [if_pos (by simp [ht3])]
          obtain ⟨tag, sh0, htag, hpath⟩ := hre
          have hsh0 : sh0 = sh.val := by
            rcases (hR.path_props hpath).2 with ⟨-, -, e⟩ | ⟨-, -, y, hy, -, hq⟩
            · omega
            · exact absurd (hq ▸ hp) (hR.ytb y hy)
          subst hsh0
          have hch := hR.child_tb hpath (Or.inl hp) (by omega) hidx ht3
          have hpath' : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag (sh.val - 9)
              (dTabA (L.mem s (peAF p (idxA vaddr sh)))) := .child hpath (Or.inl hp) (by omega) hidx ht3
          have hlv' : Lv (dTabA (L.mem s (peAF p (idxA vaddr sh)))) = Lv p + 1 := by
            rcases (hR.path_props hpath').2 with ⟨-, h3', e⟩ | ⟨-, -, y, hy, -, hq⟩
            · omega
            · exact absurd (hq ▸ hch) (hR.ytb y hy)
          step as ⟨lv1, hlv1⟩
          have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
            simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
          simp only [lift, bind_ok, table_of_eqA]
          rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
          simp only [bind_ok]
          refine (WP.spec_ok _).2 ⟨⟨_, hch, ⟨tag, _, htag, hpath'⟩, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
          · simp only; omega
          · simp only; rw [h9]; omega
          · simp only; rw [hlv']; omega
          · intro va hv w hw
            simp only [h9] at hv hw
            have hk : walkIdx va sh.val 512 = idxA vaddr sh := by
              rw [hv _ (by omega), idxA_walkIdxA]
            refine K va (fun k hk' => hv k (by omega)) w (.down p sh.val 512 w ?_ (by omega) ?_ ?_) <;> rw [hk]
            · exact ht3
            · exact Or.inl hch
            · exact hw
          · show lv1.val < lv.val
            omega
        · rw [if_neg (by simp [ht3])]
          exact (WP.spec_ok _).2 hfin
      · exact (WP.spec_ok _).2 hfin
    · refine ⟨root, hr, hreach, by simp, by simp [e39], by simp [h0], rfl, fun va _ w hw => ?_⟩
      simpa [e39] using hw
  refine WP.spec_bind loop ?_
  rintro ⟨sh, sl⟩ h
  exact (WP.spec_ok _).2 h

end

end Fl4ProofsA64.P3
