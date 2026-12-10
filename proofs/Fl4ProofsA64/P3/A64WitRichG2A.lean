/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2): **the CSpace / CDT / cap fields of the whole-record witness at `w1r`**
(`RichG2`, `P3/A64WitRichRecA`).

Pattern: every cap of `richOS` is a `w1` cap (the slot reads what `w1S` reads: `capR_split` + `capV_split`), one of the
five `w1v` caps `newC k`, a VCPU cap `vcC k`, the device Untyped `devC`, or `Null` (`tv`'s slots). The `w1` caps' facts
are lifted from `w1_stage3` (`W1W`: `JStage3EntryA` at `w1` with trivial `AR`, `J5`, `J7`); the new caps are checked
directly. Hypotheses: `BootLay1`, `BootCanon`, the layout side conditions of `w1_stage3`. Named premises: none.
New module.
-/
import Fl4ProofsA64.P3.A64WitRichG1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **`w1_stage3`'s record at `w1`** with the trivial arch relation and `J5` / `J7`. -/
abbrev W1W (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : Prop :=
  JStage3EntryA bst (A := Unit) (fun _ _ => True) (w1ZA kb ib nc) (w1H kb ib nc)
    (w1OS kb ib nc) w1U (w1H kb ib nc).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv
    (ib : U64).val ((ib : U64).val + nc * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
    (w1SchedScCoreA ib) nc (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) (w1S kb ib nc r now mt sl uw) ()
    (w1SUA kb ib nc now mt sl uw) (w1MA ib nc)

section g2
variable {kb ib r now mt sl sl' : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **The caps of `richOS`.** -/
theorem rcap_cases (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ richOS kb ib nc) :
    (x ∈ w1OS kb ib nc ∧ capA bst SR x = capA bst S1 x) ∨ (∃ k, k < 5 ∧ capA bst SR x = newC k) ∨
      (∃ k, k < 2 ∧ capA bst SR x = vcC k) ∨ capA bst SR x = devC ∨ capA bst SR x = .Null ∨
      capA bst SR x = tvC := by
  rcases capR_split P hx with ⟨hw, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split P hw with e' | ⟨k, hk, -, e', -⟩
    · exact Or.inl ⟨hw, e.trans e'⟩
    · exact Or.inr (Or.inl ⟨k, hk, e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- A typed-heap slot of `w1r` is a `richOS` slot. -/
theorem richIsSlot (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {y : U64}
    (hy : IsSlotA (richThA kb ib nc) y) : y ∈ richOS kb ib nc := by
  obtain ⟨p, ⟨r', hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · unfold richThA at hr
    split_ifs at hr with h1 h2
    · cases hr
    · cases hr
    · exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inl ⟨r', hr, i, hi, rfl⟩⟩)
  · by_cases h1 : p = bwv TVn
    · subst h1
      unfold tcbSlotsA at hi
      refine Or.inr ⟨bwv i, by rw [bwv_val (n := i) (by omega)]; exact hi, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_val (by rw [vTV]; omega), slotIdx_val (by rw [vTV]; norm_num)
        (by rw [bwv_val (n := i) (by omega)]; exact hi), bwv_val (n := i) (by omega), vTV]
    · unfold richThA at ht
      split_ifs at ht with h2
      · cases ht
      · exact Or.inl (w1v_isSlot hL hK P ⟨p, Or.inr ⟨ht, i, hi, rfl⟩⟩)

theorem newC_cap_cases {c : capability.Cap} {k : Nat} (hk : k < 5) (e : c = newC k) :
    c = .Ept (bwv S2n) 0#u64 true 2#u64 0#u64 ∨ c = .HighVSpace (bwv HWn) true 3#u64 ∨
      c = .PageTable (bwv T2n) true 2#u64 0#u64 ∨ c = .PageTable (bwv UPn) false 0#u64 0#u64 ∨
      c = .Frame (bwv FRn) .Large 3#u64 false false false 0#u64 0#u64 := by
  subst e
  interval_cases k <;> simp [newC]

/-- A cap that is none of the five pointing kinds satisfies `CapKindA`. -/
theorem capKind_other {H : Heap} {c : capability.Cap} (h1 : ∀ p b x y z w, c ≠ .Endpoint p b x y z w)
    (h2 : ∀ p b x y, c ≠ .Notification p b x y) (h3 : ∀ p g, c ≠ .Reply p g)
    (h4 : ∀ p sz, c ≠ .SchedContext p sz) (h5 : ∀ cpu, c ≠ .SchedControl cpu) : CapKindA H c :=
  ⟨fun p b x y z w e => absurd e (h1 p b x y z w), fun p b x y e => absurd e (h2 p b x y),
    fun p g e => absurd e (h3 p g), fun p sz e => absurd e (h4 p sz), fun cpu e => absurd e (h5 cpu)⟩

theorem capKind_new {H : Heap} {c : capability.Cap}
    (h : (∃ k, k < 5 ∧ c = newC k) ∨ (∃ k, k < 2 ∧ c = vcC k) ∨ c = devC ∨ c = .Null ∨ c = tvC) : CapKindA H c := by
  refine capKind_other ?_ ?_ ?_ ?_ ?_ <;> intro <;> intros <;>
  rcases h with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e <;> subst e <;> first | (interval_cases k <;> simp_all [newC, vcC]) | simp_all [vcC, devC, tvC]

/-- **No cap of `richOS` is a zombie.** -/
theorem rcap_noZombie (P : BootLay1 kb ib nc) {u : U64} (hu : u ∈ richOS kb ib nc) (p zt n : U64) :
    capA bst SR u ≠ .Zombie p zt n := by
  intro h
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact w1_no_zombie P hw p zt n (e.symm.trans h)
  · rw [e] at h; interval_cases k <;> simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h; simp [devC] at h
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

theorem rich_zombieNoVcpu (P : BootLay1 kb ib nc) : ZombieTcbNoVcpuA bst (richOS kb ib nc) SR :=
  fun u hu p n h => absurd h (rcap_noZombie P hu p _ n)

theorem rich_zombieTcb (P : BootLay1 kb ib nc) : ZombieTcbTA bst (richH kb ib nc) (richOS kb ib nc) SR :=
  fun u hu p n h => absurd h (rcap_noZombie P hu p _ n)

theorem rich_zombieBnd (P : BootLay1 kb ib nc) : UtZombieA bst (richOS kb ib nc) SR :=
  fun u hu p t n h => absurd h (rcap_noZombie P hu p t n)

theorem rich_zwf (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    DelInvA bst (richThA kb ib nc) SR :=
  fun y hy p zt n h => absurd h (rcap_noZombie P (richIsSlot hL hK P hy) p zt n)

theorem rich_capTy (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    CapTyA bst (richH kb ib nc) (richOS kb ib nc) SR := by
  intro u hu
  rcases rcap_cases P hu with ⟨hw, e⟩ | h
  · rw [e]
    have c := hW.capTy u hw
    exact ⟨fun p b x y z w h => richH_of_w1 P (c.1 p b x y z w h),
      fun p b x y h => richH_of_w1 P (c.2.1 p b x y h), fun p g h => richH_of_w1 P (c.2.2.1 p g h),
      fun p sz h => richH_of_w1 P (c.2.2.2.1 p sz h), c.2.2.2.2⟩
  · exact capKind_new h

theorem rich_utWin (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    UtWinCapA bst (richOS kb ib nc) SR := by
  intro u hu p sb fi h
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact hW.utWin u hw p sb fi (e.symm.trans h)
  · rw [e] at h; interval_cases k <;> simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h; simp [devC] at h
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

theorem rich_devWin (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    DevWinCapA bst (richOS kb ib nc) SR := by
  intro u hu
  have e1 := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact ⟨fun p sb fi h => (hW.devWin u hw).1 p sb fi (e.symm.trans h),
      fun p sz rt m e' a v h => (hW.devWin u hw).2 p sz rt m e' a v (e.symm.trans h)⟩
  · refine ⟨fun p sb fi h => ?_, fun p sz rt m e' a v h => ?_⟩ <;> rw [e] at h <;> interval_cases k <;>
      simp [newC] at h
  · refine ⟨fun p sb fi h => ?_, fun p sz rt m e' a v h => ?_⟩ <;> rw [e] at h <;> interval_cases k <;>
      simp [vcC] at h
  · refine ⟨fun p sb fi h => ?_, fun p sz rt m e' a v h => ?_⟩
    · rw [e] at h
      simp only [devC, capability.Cap.Untyped.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      have e12 : (12#u64 : U64).val = 12 := rfl
      rw [vDV, e1, e12]; norm_num
    · rw [e] at h; simp [devC] at h
  · refine ⟨fun p sb fi h => ?_, fun p sz rt m e' a v h => ?_⟩ <;> rw [e] at h <;> cases h
  · refine ⟨fun p sb fi h => ?_, fun p sz rt m e' a v h => ?_⟩ <;> rw [e] at h <;> simp [tvC] at h

theorem rich_devFr (P : BootLay1 kb ib nc) (σ : Fl4SpecA64.State Unit) :
    DevFrDisjA bst (richH kb ib nc) (richOS kb ib nc) SR σ := by
  intro y hy p size rights mapped ept asid va h
  rcases rcap_cases P hy with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact absurd (w1_noDevFrA P hw (e.symm.trans h)) id
  · rw [e] at h; interval_cases k <;> simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h; simp [devC] at h
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

/-! ## Old slots -/

/-- A `w1` slot that is no new root-CNode slot reads its `w1` cap. -/
theorem rcap_old (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc)
    (hn : ∀ i, i < 8192 → x.val = RRn + 32 * i → i < 53 + nc ∨ 64 + nc ≤ i) :
    capA bst SR x = capA bst S1 x := by
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hi := P.ibR
  have pos : x.val + 32 ≤ RRn ∨ (RTb ≤ x.val ∧ x.val + 32 ≤ RTb + 224) ∨
      ∃ i, i < 8192 ∧ x.val = RRn + 32 * i := by
    rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi7, -, ex⟩ | ⟨i, hi7, -, ex⟩ | h | ⟨j, hj, -, ex⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (by omega)
  have key : RRn + 32 * (53 + nc) ≤ x.val → x.val < RRn + 32 * (64 + nc) → False := by
    intro a b
    rcases pos with p | p | ⟨i, hi2, e2⟩
    · omega
    · omega
    · have := hn i hi2 e2; omega
  rcases capR_split P (Or.inl hx) with ⟨-, e⟩ | ⟨k, hk', hv, -⟩ | ⟨hv, -⟩ | ⟨i, hi', hv, -⟩ | ⟨hv, -⟩
  · rcases capV_split P hx with e' | ⟨k, hk', hv, -, -⟩
    · exact e.trans e'
    · exact (key (by omega) (by omega)).elim
  · exact (key (by omega) (by omega)).elim
  · exact (key (by omega) (by omega)).elim
  · exfalso
    rcases pos with p | p | ⟨i2, hi2, e2⟩ <;> omega
  · exact (key (by omega) (by omega)).elim

theorem capOf_hi {nc i : Nat} (h : 53 + nc ≤ i) : capOf nc i = .Null := by
  unfold capOf; rw [slotC_hi (by omega), tailC_big (by omega)]

/-- A `w1` slot reads its `w1` cap or was `Null` at `w1`. -/
theorem rcap_old_or_null (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    capA bst SR x = capA bst S1 x ∨ capA bst S1 x = .Null := by
  have h128 := P.w0.nc128
  have hb : x.val + 32 ≤ RRn ∨ (18446604435733233664 ≤ x.val ∧ x.val + 32 ≤ 18446604435733233664 + 224) ∨
      ∃ i, i < 8192 ∧ x.val = RRn + 32 * i := osR_loc P hx
  rcases capR_split P (Or.inl hx) with ⟨-, e⟩ | ⟨k, hk', hv, -⟩ | ⟨hv, -⟩ | ⟨i, hi', hv, -⟩ | ⟨hv, -⟩
  · rcases capV_split P hx with e' | ⟨k, hk', hv, -, e'⟩
    · exact Or.inl (e.trans e')
    · exact Or.inr e'
  · refine Or.inr ?_
    rw [cap_root P (i := 58 + nc + k) (by omega) (by omega)]
    exact capOf_hi (by omega)
  · refine Or.inr ?_
    rw [cap_root P (i := 63 + nc) (by omega) (by omega)]
    exact capOf_hi (by omega)
  · exfalso
    rcases hb with p | ⟨p1, p2⟩ | ⟨i2, hi2, e2⟩ <;> omega
  · refine Or.inr ?_
    rw [cap_root P (i := 62 + nc) (by omega) (by omega)]
    exact capOf_hi (by omega)

/-- The words below the root block are `w1`'s. -/
theorem rmem_old (P : BootLay1 kb ib nc) {b : U64} (hb : b.val + 8 ≤ RRn) :
    bL.mem SR b = bL.mem S1 b := by
  have h128 := P.w0.nc128
  have e1 : bL.mem SR b = bL.mem (w1vS kb ib nc r now mt sl uw) b := by
    exact richMem_keepEq (fun _ => richFM_keep (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [e1, memV_keep (b := b) (by omega) (by omega) (by omega) (by omega)]

/-! ## Original caps -/

theorem richTh_rr (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    richThA kb ib nc (bwv RRb) = some (.cnode 13) := by
  unfold richThA
  rw [if_neg (fun h => by have := congrArg UScalar.val h; rw [vRR, vTV] at this; omega),
    if_neg (fun h => by
      rcases h with h | h <;> (have := congrArg UScalar.val h; first | rw [vRR, vVR] at this | rw [vRR, vVB] at this) <;>
        omega)]
  exact w1vTh_old hL hK P (w1ThA_rr (kb := kb) (ib := ib) (nc := nc))

set_option maxHeartbeats 2000000 in
theorem fixC_null (i : Nat) : (fixC i).1 = .Null ∨ absCapA (fixC i).1 ≠ .nullCap := by
  unfold fixC; split_ifs <;> first | (left; rfl) | (right; simp [absCapA, frC])

set_option maxHeartbeats 2000000 in
theorem tailC_null (k : Nat) : (tailC k).1 = .Null ∨ absCapA (tailC k).1 ≠ .nullCap := by
  unfold tailC; split_ifs <;> first | (left; rfl) | (right; simp [absCapA, frC])

theorem capOf_isNull {nc i : Nat} (h : absCapA (capOf nc i) = .nullCap) : capOf nc i = .Null := by
  unfold capOf slotC at h ⊢
  by_cases h1 : i < 16
  · rw [if_pos h1] at h ⊢
    rcases fixC_null i with e | e
    · exact e
    · exact absurd h e
  by_cases h2 : i < 16 + nc
  · rw [if_neg h1, if_pos h2] at h ⊢
    exfalso; simp [absCapA] at h
  · rw [if_neg h1, if_neg h2] at h ⊢
    rcases tailC_null (i - (16 + nc)) with e | e
    · exact e
    · exact absurd h e

theorem rcapOf_isNull {nc j : Nat} (h : absCapA (rcapOf nc j) = .nullCap) : rcapOf nc j = .Null := by
  unfold rcapOf at h ⊢
  split_ifs at h ⊢
  · exfalso; unfold newC at h; split_ifs at h <;> simp [absCapA] at h
  · exfalso; simp [vcC, absCapA] at h
  · exfalso; simp [tvC, absCapA] at h
  · exfalso; simp [devC, absCapA] at h
  · exact capOf_isNull h

theorem richCs_wf (nc : Nat) : Fl4SpecA64.wellFormedCnodeN 13 (richCsA nc) := by
  unfold Fl4SpecA64.wellFormedCnodeN Fl4SpecA64.dom richCsA
  ext x; by_cases h : x.length = 13 <;> simp [h]

theorem rich_origLive (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    ∀ sl, (richSUA kb ib nc now mt sl' uw).isOriginalCap sl = true → AbsSlotA (richThA kb ib nc) sl := by
  intro sl h
  change richOrigA nc sl = true at h
  unfold richOrigA at h
  by_cases hx : sl.1 = specPtr (bwv RRb) ∧ sl.2.length = 13
  · refine ⟨bwv RRb, hx.1, Or.inl ?_⟩
    rw [hx.2]
    exact richTh_rr hL hK P
  · rw [if_neg hx] at h; cases h

theorem rich_nullOrig :
    ∀ sl, specCapAtA (richSUA kb ib nc now mt sl' uw) sl = some .nullCap →
      (richSUA kb ib nc now mt sl' uw).isOriginalCap sl = false := by
  rintro ⟨q, idx⟩ h
  change richOrigA nc (q, idx) = false
  unfold richOrigA
  by_cases hx : q = specPtr (bwv RRb) ∧ idx.length = 13
  · rw [if_pos hx]
    obtain ⟨hq, hl⟩ := hx
    subst hq
    unfold specCapAtA at h
    have hk : (richSUA kb ib nc now mt sl' uw).kheap (specPtr (bwv RRb)) = some (.cnode 13 (richCsA nc)) := richK_rr
    simp only at h
    rw [hk] at h
    simp only [richCs_wf nc, if_true] at h
    unfold richCsA at h
    rw [if_pos hl] at h
    have := rcapOf_isNull (Option.some.inj h)
    simp [this]
  · rw [if_neg hx]

theorem rich_idleAnchor (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    IdleAnchorOffA (st := bst) (richOS kb ib nc) SR := by
  intro u hu q b fi d h
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact hW.idleAnchor u hw q b fi d (e.symm.trans h)
  · rw [e] at h; interval_cases k <;> simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h
    simp only [devC, capability.Cap.Untyped.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    have e12 : (12#u64 : U64).val = 12 := rfl
    left; rw [fl4Ptr_idleSc, vDV]; norm_num
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

theorem rich_tabInj (hW : W1W kb ib nc r now mt sl uw) :
    ∀ i j p, (richSUA kb ib nc now mt sl uw).archState.armAsidTable i = some p →
      (richSUA kb ib nc now mt sl uw).archState.armAsidTable j = some p → i = j :=
  hW.tabInj

theorem rich_fhOK (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    ∀ t ∈ (richZA kb ib nc).T, NullOrEp (richH kb ib nc)
      (capA bst SR (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
  intro t ht
  have ht' : richH kb ib nc t = some .tcb := ht
  have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hi := P.ibR
  rcases richH_cases ht' with g | ⟨-, g⟩
  · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · have : t = bwv TVn := UScalar.eq_of_val_eq (e.trans vTV.symm)
      subst this
      refine Or.inl (capR_tv h128 (i := 3) (by norm_num) ?_)
      rw [slotIdx_val (by rw [vTV]; norm_num) (by omega), vTV, e3]
    all_goals cases h
  · have ht1 : t ∈ (w1H kb ib nc).tcbs := g
    have hf := hW.fhOK t (by rw [← hW.tcbs]; exact ht1)
    have key : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∈ w1OS kb ib nc ∧
        ∀ i, i < 8192 → (slotIdx t layout.tcb.SLOT_FAULT_HANDLER).val = RRn + 32 * i → i < 53 + nc ∨ 64 + nc ≤ i := by
      rcases w1T P ht1 with h | rfl
      · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
        refine ⟨Or.inl (Or.inl (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER, by omega, rfl⟩)), ?_⟩
        have hv := slotIdx_val (t := t) (i := layout.tcb.SLOT_FAULT_HANDLER) (by omega) (by omega)
        intro i hi' e'
        exfalso; omega
      · refine ⟨Or.inl (Or.inr ⟨layout.tcb.SLOT_FAULT_HANDLER, by omega, rfl⟩), ?_⟩
        have hv := slotIdx_val (t := bwv RTb) (i := layout.tcb.SLOT_FAULT_HANDLER) (by rw [vRT]; norm_num) (by omega)
        intro i hi' e'
        rw [vRT] at hv
        exfalso; omega
    rw [rcap_old P key.1 key.2]
    rcases hf with h | ⟨ep, b0, b1, b2, b3, b4, h, hep⟩
    · exact Or.inl h
    · exact Or.inr ⟨ep, b0, b1, b2, b3, b4, h, richH_of_w1 P hep⟩

theorem rich_vfh_fh (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    ∀ t ∈ (richZA kb ib nc).T, VfhC (capA bst SR (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
  intro t ht
  have ht' : richH kb ib nc t = some .tcb := ht
  have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hi := P.ibR
  rcases richH_cases ht' with g | ⟨-, g⟩
  · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · have : t = bwv TVn := UScalar.eq_of_val_eq (e.trans vTV.symm)
      subst this
      rw [capR_tv h128 (i := 3) (by norm_num) ?_]
      · exact VfhC.null
      rw [slotIdx_val (by rw [vTV]; norm_num) (by omega), vTV, e3]
    all_goals cases h
  · have ht1 : t ∈ (w1H kb ib nc).tcbs := g
    have hf := (hW.vfh t (by rw [← hW.tcbs]; exact ht1)).1
    have key : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∈ w1OS kb ib nc ∧
        ∀ i, i < 8192 → (slotIdx t layout.tcb.SLOT_FAULT_HANDLER).val = RRn + 32 * i → i < 53 + nc ∨ 64 + nc ≤ i := by
      rcases w1T P ht1 with h | rfl
      · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
        refine ⟨Or.inl (Or.inl (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_FAULT_HANDLER, by omega, rfl⟩)), ?_⟩
        have hv := slotIdx_val (t := t) (i := layout.tcb.SLOT_FAULT_HANDLER) (by omega) (by omega)
        intro i hi' e'
        exfalso; omega
      · refine ⟨Or.inl (Or.inr ⟨layout.tcb.SLOT_FAULT_HANDLER, by omega, rfl⟩), ?_⟩
        have hv := slotIdx_val (t := bwv RTb) (i := layout.tcb.SLOT_FAULT_HANDLER) (by rw [vRT]; norm_num) (by omega)
        intro i hi' e'
        rw [vRT] at hv
        exfalso; omega
    rw [rcap_old P key.1 key.2]
    exact hf

theorem rich_vfh_tmo (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    ∀ t ∈ (richZA kb ib nc).T, VfhC (capA bst SR (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) := by
  intro t ht
  have ht' : richH kb ib nc t = some .tcb := ht
  have e3 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hi := P.ibR
  rcases richH_cases ht' with g | ⟨-, g⟩
  · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · have : t = bwv TVn := UScalar.eq_of_val_eq (e.trans vTV.symm)
      subst this
      rw [capR_tv h128 (i := 4) (by norm_num) ?_]
      · exact VfhC.null
      rw [slotIdx_val (by rw [vTV]; norm_num) (by omega), vTV, e3]
    all_goals cases h
  · have ht1 : t ∈ (w1H kb ib nc).tcbs := g
    have hf := (hW.vfh t (by rw [← hW.tcbs]; exact ht1)).2
    have key : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ∈ w1OS kb ib nc ∧
        ∀ i, i < 8192 → (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER).val = RRn + 32 * i → i < 53 + nc ∨ 64 + nc ≤ i := by
      rcases w1T P ht1 with h | rfl
      · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
        refine ⟨Or.inl (Or.inl (Or.inl ⟨t, ⟨c, hc, e⟩, layout.tcb.SLOT_TIMEOUT_HANDLER, by omega, rfl⟩)), ?_⟩
        have hv := slotIdx_val (t := t) (i := layout.tcb.SLOT_TIMEOUT_HANDLER) (by omega) (by omega)
        intro i hi' e'
        exfalso; omega
      · refine ⟨Or.inl (Or.inr ⟨layout.tcb.SLOT_TIMEOUT_HANDLER, by omega, rfl⟩), ?_⟩
        have hv := slotIdx_val (t := bwv RTb) (i := layout.tcb.SLOT_TIMEOUT_HANDLER) (by rw [vRT]; norm_num) (by omega)
        intro i hi' e'
        rw [vRT] at hv
        exfalso; omega
    rw [rcap_old P key.1 key.2]
    exact hf

theorem rich_vfh (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    VfhA bst (richZA kb ib nc).T SR := fun t ht => ⟨rich_vfh_fh P hW t ht, rich_vfh_tmo P hW t ht⟩

theorem richTh_fr (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    richThA kb ib nc (bwv FRn) = some (.other (2 ^ 21)) := by
  unfold richThA
  rw [if_neg (fun h => by have := congrArg UScalar.val h; rw [vFR, vTV] at this; omega),
    if_neg (fun h => by
      rcases h with h | h <;> (have := congrArg UScalar.val h; first | rw [vFR, vVR] at this | rw [vFR, vVB] at this) <;>
        omega)]
  unfold w1vThA
  rw [if_pos rfl]

theorem richTh_fr_old (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {p : U64}
    (hF : FrPg p.val) : richThA kb ib nc p = some (.other 4096) := by
  have hF' := hF
  unfold FrPg at hF'
  unfold richThA
  rw [if_neg (fun h => by rw [h, vTV] at hF'; omega),
    if_neg (fun h => by
      rcases h with h | h <;> (rw [h] at hF'; first | rw [vVR] at hF' | rw [vVB] at hF') <;> omega)]
  exact w1vTh_old hL hK P (w1ThA_fr hF)

theorem rich_frTh (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    FrThA bst (richThA kb ib nc) (richOS kb ib nc) SR := by
  intro y hy p size rights x1 x2 x3 x4 bits hc hb
  rcases rcap_cases P hy with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · obtain ⟨rfl, hF⟩ := (w1_rootCap P hw).fr _ _ _ _ _ _ _ _ (e.symm.trans hc)
    rw [show 2 ^ bits.val = 4096 by simp [small_bits hb]]
    exact ⟨_, 4096, richTh_fr_old hL hK P hF, le_rfl, le_rfl⟩
  · rw [e] at hc
    have h4 : k = 4 := by
      interval_cases k <;> simp [newC] at hc <;> rfl
    subst h4
    simp [newC] at hc
    obtain ⟨rfl, rfl, -⟩ := hc
    have hL21 : capability.FrameSize.Large.bits = ok 21#u64 := rfl
    have hb' := okinj (hL21.symm.trans hb)
    subst hb'
    refine ⟨bwv FRn, 2 ^ 21, richTh_fr hL hK P, le_rfl, ?_⟩
    have e21 : (21#u64 : U64).val = 21 := rfl
    simp [e21]
  · rw [e] at hc; interval_cases k <;> simp [vcC] at hc
  · rw [e] at hc; simp [devC] at hc
  · rw [e] at hc; cases hc
  · rw [e] at hc; simp [tvC] at hc

theorem rich_utBlk (hW : W1W kb ib nc r now mt sl uw) (P : BootLay1 kb ib nc) :
    UtBlk39A bst (richOS kb ib nc) SR := by
  intro u hu q b fi d h
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact hW.utBlk u hw q b fi d (e.symm.trans h)
  · rw [e] at h; interval_cases k <;> simp [newC] at h
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h
    simp only [devC, capability.Cap.Untyped.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    decide
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

theorem rich_specZero (hW : W1W kb ib nc r now mt sl uw) (P : BootLay1 kb ib nc) :
    SpecZeroFreeA bst (richOS kb ib nc) SR (richSUA kb ib nc now mt sl uw) := by
  intro a ⟨u, hu, q, b, fi, d, hc, hd, h1, h2⟩
  rcases rcap_cases P hu with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · exact hW.specZero a ⟨u, hw, q, b, fi, d, e.symm.trans hc, hd, h1, h2⟩
  · rw [e] at hc; interval_cases k <;> simp [newC] at hc
  · rw [e] at hc; interval_cases k <;> simp [vcC] at hc
  · rw [e] at hc
    simp only [devC, capability.Cap.Untyped.injEq] at hc
    obtain ⟨-, -, -, rfl⟩ := hc
    cases hd
  · rw [e] at hc; cases hc
  · rw [e] at hc; simp [tvC] at hc

theorem rich_ptCapIn (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
    (hW : W1W kb ib nc r now mt sl uw) : PtCapInA (richZA kb ib nc) (bL.mem SR) := by
  intro y hy ptr asid va h
  have hyo := richIsSlot hL hK P hy
  change capA bst SR y = .PageTable ptr true asid va at h
  rcases rcap_cases P hyo with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · rcases hW.ptCapIn y ((Set.ext_iff.1 (w1OS_eqA hL hK P) y).2 hw) ptr asid va
      (by show capA bst S1 y = _; rw [← e]; exact h) with a | b
    · exact Or.inl a
    · exact absurd b (Set.notMem_empty _)
  · rw [e] at h
    have h2 : k = 2 := by interval_cases k <;> simp [newC] at h <;> rfl
    subst h2
    simp [newC] at h
    obtain ⟨rfl, -⟩ := h
    exact Or.inr (by show bwv T2n = bwv T2n; rfl)
  · rw [e] at h; interval_cases k <;> simp [vcC] at h
  · rw [e] at h; simp [devC] at h
  · rw [e] at h; cases h
  · rw [e] at h; simp [tvC] at h

/-- The two VCPU caps are in slots of `richOS`. -/
theorem rich_vc_slot (P : BootLay1 kb ib nc) {k : Nat} (hk : k < 2) :
    ∃ x, x ∈ richOS kb ib nc ∧ capA bst SR x = vcC k := by
  have h128 := P.w0.nc128
  have hv : (bwv (vcLo nc + 32 * k)).val = vcLo nc + 32 * k := bwv_val (by omega)
  refine ⟨bwv (vcLo nc + 32 * k), Or.inl (Or.inr ⟨58 + nc + k, by omega, by rw [hv]; omega⟩), ?_⟩
  exact capR_vc hk hv (by omega)

theorem rich_deadExt (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    DeadExtA bst (richZA kb ib nc) (richOS kb ib nc) ∅ (fun _ => []) SR (richSUA kb ib nc now mt sl uw) := by
  have h128 := P.w0.nc128
  have noV : ∀ v ∈ richV, ¬ DeadA bst (richOS kb ib nc) .vcpu SR v := by
    intro v hv hd
    simp only [richV, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · obtain ⟨x, hx, hc⟩ := rich_vc_slot (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl)
        (uw := uw) P (k := 0) (by norm_num)
      exact hd x hx (by rw [hc]; simp [vcC, NamesDA])
    · obtain ⟨x, hx, hc⟩ := rich_vc_slot (kb := kb) (ib := ib) (r := r) (now := now) (mt := mt) (sl := sl)
        (uw := uw) P (k := 1) (by norm_num)
      exact hd x hx (by rw [hc]; simp [vcC, NamesDA])
  refine
    { vcpu := fun v hv hd => (noV v hv hd).elim
      reply := fun r hr => absurd hr (Set.notMem_empty _)
      asid := ?_
      tvcpu := ?_
      vcDeadRun := fun v hv hd => (noV v hv hd).elim
      replyTcb := fun r hr => absurd hr (Set.notMem_empty _) }
  · intro i p h hd
    change w1AsidA i = some (specPtr p) at h
    unfold w1AsidA at h
    split_ifs at h
    have hp : p = bwv PLb := specPtr_inj (Option.some.inj h).symm
    have h6 : rs 6 ∈ w1OS kb ib nc := Or.inr ⟨6, by norm_num, rfl⟩
    have hc6 : capA bst S1 (rs 6) = .AsidPool (bwv PLb) 0#u64 := by
      rw [cap_root P (i := 6) (by norm_num) (rs_val (by norm_num))]; rfl
    have hc : capA bst SR (rs 6) = .AsidPool (bwv PLb) 0#u64 := by
      rw [rcap_old P h6 (fun i2 hi2 e2 => by rw [rs_val (by norm_num)] at e2; omega), hc6]
    exact hd (rs 6) (Or.inl h6) ⟨0#u64, by rw [hc, hp]⟩
  · intro t ht hd
    have ht' : richH kb ib nc t = some .tcb := ht
    have hk := P.kbR
    have hi := P.ibR
    rcases richH_cases ht' with g | ⟨-, g⟩
    · rcases newH_cases g with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · have : t = bwv TVn := UScalar.eq_of_val_eq (e.trans vTV.symm)
        subst this
        exact rich_tv_bind h128
      all_goals cases h
    · have ht1 : t ∈ (w1H kb ib nc).tcbs := g
      rcases w1T P ht1 with h | rfl
      · obtain ⟨c, hc, e, -⟩ := tw (r := r) (now := now) (mt := mt) P.w0 h (K := 0#u64) (k := 0) rfl (by omega)
        have hdw : DeadA bst (w1OS kb ib nc) .tcb S1 t := fun u hu => by
          rcases rcap_old_or_null P hu with e' | e'
          · rw [← e']; exact hd u (Or.inl hu)
          · rw [e']; exact not_namesD_nullA _ _
        have h0 := hW.deadExt.tvcpu t (by rw [← hW.tcbs]; exact ht1) hdw
        have hw : (wa t 3664#u64).val = t.val + 3664 := wal (y := 3664#u64) (k := 3664) rfl (by omega)
        rw [rmem_old P (by omega)]
        exact h0
      · exfalso
        have h1 : (rs 1) ∈ w1OS kb ib nc := Or.inr ⟨1, by norm_num, rfl⟩
        have hc1 : capA bst S1 (rs 1) = .Thread (bwv RTb) := by
          rw [cap_root P (i := 1) (by norm_num) (rs_val (by norm_num))]; rfl
        have hc : capA bst SR (rs 1) = .Thread (bwv RTb) := by
          rw [rcap_old P h1 (fun i2 hi2 e2 => by rw [rs_val (by norm_num)] at e2; omega), hc1]
        exact hd (rs 1) (Or.inl h1) (Or.inl hc)

theorem rich_userFr (P : BootLay1 kb ib nc) (hW : W1W kb ib nc r now mt sl uw) :
    UserFrSpecA bst (richH kb ib nc) (richOS kb ib nc) SR (richSUA kb ib nc now mt sl uw) := by
  intro y hy p size rights mapped ept asid va hc
  rcases rcap_cases P hy with ⟨hw, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
  · obtain ⟨b, pg, hb, hk, h1, h2⟩ := hW.userFr y hw p size rights mapped ept asid va (e.symm.trans hc)
    refine ⟨b, pg, richH_of_w1 P hb, ?_, h1, h2⟩
    have nn := w1H_not_new P hb
    have hne : ∀ X, (X = TVn ∨ X = VRn ∨ X = VBn ∨ X = FRn ∨ X = S2n ∨ X = HWn ∨ X = T2n ∨ X = UPn) →
        b.val ≠ X := by
      intro X hX e'
      unfold newH at nn
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e'] at nn
    have hk' : w1KA kb ib nc now mt sl (specPtr b) = some (.archObj (.dataPage false pg)) := hk
    have nTV : specPtr b ≠ specPtr (bwv TVn) := fun h => hne TVn (Or.inl rfl) (by rw [← vTV]; exact congrArg _ (specPtr_inj h))
    have nVR : specPtr b ≠ specPtr (bwv VRn) := fun h => hne VRn (by simp) (by rw [← vVR]; exact congrArg _ (specPtr_inj h))
    have nVB : specPtr b ≠ specPtr (bwv VBn) := fun h => hne VBn (by simp) (by rw [← vVB]; exact congrArg _ (specPtr_inj h))
    have nFR : specPtr b ≠ specPtr (bwv FRn) := fun h => hne FRn (by simp) (by rw [← vFR]; exact congrArg _ (specPtr_inj h))
    have nRT : specPtr b ≠ specPtr (bwv RTb) := fun h => by
      rw [h] at hk'; simp [w1KA, fl4Ptr_specPtr, vRT, vRR] at hk'
    have nRR : specPtr b ≠ specPtr (bwv RRb) := fun h => by
      rw [h] at hk'; simp [w1KA, fl4Ptr_specPtr, vRR] at hk'
    show richKA kb ib nc now mt sl (specPtr b) = _
    rw [richK_old nTV nVR nVB nRT nRR nFR]
    have nPL : b.val ≠ PLn := fun h => by
      have : b = bwv PLb := UScalar.eq_of_val_eq (h.trans vPL.symm)
      rw [this] at hk'; simp [w1KA, fl4Ptr_specPtr, vPL, vRR, vRT, vSC] at hk'
    unfold w1vKA
    rw [fl4Ptr_specPtr, if_neg (hne S2n (by simp)), if_neg (hne HWn (by simp)), if_neg (hne T2n (by simp)),
      if_neg (hne UPn (by simp)), if_neg nPL]
    exact hk'
  · rw [e] at hc
    have h4 : k = 4 := by interval_cases k <;> simp [newC] at hc <;> rfl
    subst h4
    simp [newC] at hc
    obtain ⟨rfl, rfl, -, rfl, -⟩ := hc
    refine ⟨bwv FRn, .armLargePage, ?_, richK_fr, le_rfl, le_rfl⟩
    rw [richH_eq]
    have hn : newH (bwv FRn) = some (.other 21) := by
      have f1 := vFR; have f2 := vTV; have f3 := vVR; have f4 := vVB
      unfold newH
      rw [if_neg (fun h => by omega), if_neg (fun h => by rcases h with h | h <;> omega), if_pos vFR]
    rw [hn]
    rfl
  · rw [e] at hc; interval_cases k <;> simp [vcC] at hc
  · rw [e] at hc; simp [devC] at hc
  · rw [e] at hc; cases hc
  · rw [e] at hc; simp [tvC] at hc

end g2

end

end Fl4ProofsA64.P3.Wit
