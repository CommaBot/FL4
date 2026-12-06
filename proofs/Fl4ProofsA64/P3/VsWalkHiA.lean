/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **the walk bridge of `lookup_pt_slot` from a high-window root**
(`lookup_walk_hiA`, the window twin of `lookup_walkA`): the returned slot is on `WalkSlotA` of every address that
shares the walk's indices with the looked-up one, from the window table `wa y 4096` at shift 30. The first step
(from the window root `y`, entry 511) is peeled by hand. No premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkSlotA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- The loop invariant below the window root. -/
def LkHiWA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb vaddr y : U64) (x : U64 × U64 × U64) : Prop :=
  ∃ p, S1TabA Tb Y p ∧ VsReachA Pp Tb Y mem ksb p ∧ x.2.2.val ≤ 2 ∧ x.1.val = 12 + 9 * x.2.2.val ∧
    (p ∈ Tb → Lv p + x.2.2.val = 3) ∧ (p ∉ Tb → x.2.2.val = 2) ∧ x.2.1 = peAF p (idxA vaddr x.1) ∧
    ∀ va : U64, (∀ k, x.1.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
      ∀ w, WalkSlotA (S1TabA Tb Y) mem va p x.1.val 512 w → WalkSlotA (S1TabA Tb Y) mem va (wa y 4096#u64) 30 512 w

set_option maxHeartbeats 4000000 in
theorem lookup_walk_hiA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {y : U64} (hy : y ∈ Y)
    (hact : ActiveHighRootA (L.mem s) (L.ksb s) Pp y)
    (hb : (L.mem s (peAF y 511#u64) &&& 3#u64) = 3#u64)
    (hd : dTabA (L.mem s (peAF y 511#u64)) = wa y 4096#u64)
    (vaddr : U64) (hhi : idxA vaddr 39#u64 = 511#u64) :
    vspace.lookup_pt_slot st s y vaddr ⦃ lu => ∀ va : U64,
      (∀ k, lu.shift.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
      WalkSlotA (S1TabA Tb Y) (L.mem s) va (wa y 4096#u64) 30 512 lu.slot ⦄ := by
  have hreach0 : VsReachA Pp Tb Y (L.mem s) (L.ksb s) (wa y 4096#u64) := by
    obtain ⟨asid, raw, ha, htag, hyr⟩ := hact
    refine ⟨2#u64, 30, Or.inr rfl, ?_⟩
    have := VsPathA.high (Pp := Pp) (Tb := Tb) (Y := Y) (mem := L.mem s) (ksb := L.ksb s) ha htag (hyr ▸ hy)
    rw [hyr] at this; exact this
  have hnb : wa y 4096#u64 ∉ Tb := hR.ytb y hy
  unfold vspace.lookup_pt_slot
  rw [entry_addr_eqA _ _ _ (by simp)]
  simp only [bind_ok]
  have e39 : vspace.TOP_LEVEL_SHIFT.val = 39 := by simp
  have loop : vspace.lookup_pt_slot_loop st s vaddr vspace.TOP_LEVEL_SHIFT
      (peAF y (idxA vaddr vspace.TOP_LEVEL_SHIFT)) 3#u64 ⦃ r => ∀ va : U64,
        (∀ k, r.1.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
        WalkSlotA (S1TabA Tb Y) (L.mem s) va (wa y 4096#u64) 30 512 r.2 ⦄ := by
    unfold vspace.lookup_pt_slot_loop
    apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
      (inv := fun x => LkHiWA Pp Tb Y Lv (L.mem s) (L.ksb s) vaddr y x ∨
        x = (vspace.TOP_LEVEL_SHIFT, peAF y (idxA vaddr vspace.TOP_LEVEL_SHIFT), 3#u64))
    · rintro ⟨sh, sl, lv⟩ hx
      rcases hx with ⟨p, hp, hre, hl3, hsh, hlvn, hlvn2, e, K⟩ | hx
      · simp only at hl3 hsh hlvn hlvn2 e K
        subst e
        have hfin : ∀ va : U64, (∀ k, sh.val ≤ k → walkIdx va k 512 = walkIdx vaddr k 512) →
            WalkSlotA (S1TabA Tb Y) (L.mem s) va (wa y 4096#u64) 30 512 (peAF p (idxA vaddr sh)) := by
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
              rcases (hR.path_props hpath).2 with ⟨hpt, -, e⟩ | ⟨-, e, y', hy', -, hq⟩
              · have := hlvn hpt; omega
              · have hpn : p ∉ Tb := hq ▸ hR.ytb y' hy'
                have := hlvn2 hpn; omega
            subst hsh0
            have hch := hR.child_tb hpath hp (by omega) hidx ht3
            have hpath' : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag (sh.val - 9)
                (dTabA (L.mem s (peAF p (idxA vaddr sh)))) := .child hpath hp (by omega) hidx ht3
            have hlv' : Lv (dTabA (L.mem s (peAF p (idxA vaddr sh)))) + (lv.val - 1) = 3 := by
              rcases (hR.path_props hpath').2 with ⟨-, h3', e⟩ | ⟨-, -, y', hy', -, hq⟩
              · omega
              · exact absurd (hq ▸ hch) (hR.ytb y' hy')
            step as ⟨lv1, hlv1⟩
            have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
              simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
            simp only [lift, bind_ok, table_of_eqA]
            rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
            simp only [bind_ok]
            refine (WP.spec_ok _).2 ⟨Or.inl ⟨_, Or.inl hch, ⟨tag, _, htag, hpath'⟩, ?_, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
            · simp only; omega
            · simp only; rw [h9]; omega
            · simp only; intro _; omega
            · simp only; intro h; exact absurd hch h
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
      · simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        have h511 : idxA vaddr vspace.TOP_LEVEL_SHIFT = 511#u64 := by
          have : vspace.TOP_LEVEL_SHIFT = 39#u64 := by unfold vspace.TOP_LEVEL_SHIFT; rfl
          rw [this]; exact hhi
        dsimp only
        unfold vspace.lookup_pt_slot_loop.body
        rw [h511]
        split
        · rw [L.read_eq, bind_ok, is_table_eqA _ _ (by rw [e39]; omega), bind_ok, if_pos (by simp [hb])]
          step as ⟨lv1, hlv1⟩
          have h9 : (core.num.U64.wrapping_sub vspace.TOP_LEVEL_SHIFT 9#u64).val = 30 := by
            simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits, vspace.TOP_LEVEL_SHIFT]
          simp only [lift, bind_ok, table_of_eqA]
          rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
          simp only [bind_ok]
          have hl2 : lv1.val = 2 := by scalar_tac
          rw [hd]
          refine (WP.spec_ok _).2 ⟨Or.inl ⟨wa y 4096#u64, Or.inr ⟨y, hy, rfl⟩, hreach0, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp only; omega
          · simp only; rw [h9, hl2]
          · intro h; exact absurd h hnb
          · intro _; simp only; omega
          · simp only
          · intro va hv w hw; simp only [h9] at hw; exact hw
          · show lv1.val < (3#u64 : U64).val
            rw [hl2]; decide
        · rename_i hz
          exact absurd hz (by scalar_tac)
    · exact Or.inr rfl
  refine WP.spec_bind loop ?_
  rintro ⟨sh, sl⟩ h
  exact (WP.spec_ok _).2 h

end

end Fl4ProofsA64.P3
