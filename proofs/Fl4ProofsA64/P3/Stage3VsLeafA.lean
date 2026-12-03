/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms; Architect 19:46Z: shared machinery in its own module): **the
record's P1 VSpace typing across a leaf write** and the facts that tie the record's ghost depths to the relation's.

* **`PoolSet.activeA` / `PoolSet.ofActiveA`**: the record's installed pools (`PoolSet`) are `VsRelA`'s active pools.
* **`recReach_alA`**: every table the record's typing reaches (`VsReach` from the installed pools) is 4096-aligned
  (a native root is a `Tb` table of the relation, a window root an 8192-aligned `Y` object, a child a descriptor's
  page address).
* **`recReach_pathA`** (the open check of the 19:46Z ruling: the lookup level ties to the record's depth): every node of
  a `VsRelA` walk (`VsPathA`, tags 0 / 2) is reached by the record's typing, lies in its tables and has record depth
  `(39 - shift) / 9`; so a reachable Stage-1 table's record depth is the relation's (`recLv_eqA`).
* **`VsTyR.leafWrA`**: one word written to a value that is no table descriptor for any reachable table of depth `< 3`
  holding that word (and no pool / ASID-table word), every other `VsR` word kept: the typing is kept at the same
  ghosts and the reachable tables only shrink. **`leafOkA`**: the side condition for a page / block descriptor written
  into a reachable Stage-1 table (`PteRelA`'s bit 1 at depth `< 3`; at depth 3 no other reachable table of depth `< 3`
  holds the word).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3VsZeroA
import Fl4ProofsA64.P3.VsMapPageA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem peAF_offA (t o : U64) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    ∃ i : U64, i.val = o.val / 8 ∧ peAF t i = wa t o := by
  refine ⟨⟨BitVec.ofNat 64 (o.val / 8)⟩, ?_, ?_⟩
  · show (BitVec.ofNat 64 (o.val / 8)).toNat = o.val / 8
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
  · unfold peAF
    congr 1
    apply UScalar.eq_of_val_eq
    have hv : (⟨BitVec.ofNat 64 (o.val / 8)⟩ : U64).val = o.val / 8 := by
      show (BitVec.ofNat 64 (o.val / 8)).toNat = o.val / 8
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hv]
    omega

theorem wm8_offA {i : U64} (hi : i.val < 512) :
    (core.num.U64.wrapping_mul i 8#u64).val < 4096 ∧ (core.num.U64.wrapping_mul i 8#u64).val % 8 = 0 := by
  have e : (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  rw [e]; omega

theorem addr_pptrA (w : U64) :
    core.num.U64.wrapping_add (w &&& vspace.ADDR_MASK) layout.PPTR_BASE = dTabA w := by
  unfold vspace.ADDR_MASK layout.PPTR_BASE dTabA dAddrA; rfl

theorem dTab_alA (w : U64) : (dTabA w).val % 4096 = 0 := by
  unfold dTabA
  rw [wa_valm, Nat.mod_mod_of_dvd _ (by norm_num : 4096 ∣ 2 ^ 64)]
  have h1 := (landM_A w.val).1
  have e : (dAddrA w).val = w.val &&& 281474976706560 := by
    unfold dAddrA; rw [UScalar.val_and]; rfl
  have e2 : (18446603336221196288#u64 : U64).val = 18446603336221196288 := rfl
  rw [e, e2]
  omega

/-- An installed pool of the record is an active pool of the relation. -/
theorem PoolSet.activeA {Pp : Set U64} {s : S} {p : U64} (h : p ∈ PoolSet st Pp s) :
    p ∈ Pp ∧ ActivePoolA (L.mem s) (L.ksb s) p := by
  obtain ⟨hp, o, h1, h2, h3, h4, h5⟩ := h
  refine ⟨hp, h5, ⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩, ?_, ?_⟩
  · show (BitVec.ofNat 64 _).toNat < 128
    rw [BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [← h4]
    unfold atAF
    congr 1
    apply UScalar.eq_of_val_eq
    have hv : (⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩ : U64).val = (o.val - 772352) / 8 := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
    rw [wa_valm]
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hv]
    omega

/-- An active pool of `Pp` is an installed pool of the record. -/
theorem PoolSet.ofActiveA {Pp : Set U64} {s : S} {p : U64} (hp : p ∈ Pp)
    (h : ActivePoolA (L.mem s) (L.ksb s) p) (hks : (L.ksb s).val + 788736 ≤ 2 ^ 64) : p ∈ PoolSet st Pp s := by
  obtain ⟨hne, hi, hhi, hm⟩ := h
  refine ⟨hp, core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64), ?_, ?_, ?_, hm, hne⟩
  all_goals
    have e : (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val = 772352 + hi.val * 8 := by
      rw [wa_valm]
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    rw [e]; omega

variable {Pp Tb X Y T2 : Set U64} {Lz Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **Every table the record's typing reaches is 4096-aligned.** -/
theorem recReach_alA {s : S} {Lv : U64 → Nat} (R : VsRelA Pp Tb Lz X Y (L.mem s) (L.ksb s) σ) {q : U64}
    (hr : VsReach st (PoolSet st Pp s) ∅ Lv s q) : q.val % 4096 = 0 := by
  induction hr with
  | hr h => exact absurd h (Set.notMem_empty _)
  | @root0 p o hp ho h8 hne h0 =>
    obtain ⟨hpp, hact⟩ := PoolSet.activeA hp
    obtain ⟨lo, hlo, he⟩ := peAF_offA p o ho h8
    have hk := R.kind p hpp hact lo (by omega)
    rw [he] at hk
    have ht0 : tagA (L.mem s (wa p o)) = 0 := (tag_iffA _).1 h0
    rcases hk with e | ⟨-, htb, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact absurd e hne
    · rw [untagA_of ht0] at htb
      exact Nat.mod_eq_zero_of_dvd (R.al _ htb)
    · omega
    · omega
  | @root2 p o hp ho h8 h2 =>
    obtain ⟨hpp, hact⟩ := PoolSet.activeA hp
    obtain ⟨lo, hlo, he⟩ := peAF_offA p o ho h8
    have hk := R.kind p hpp hact lo (by omega)
    rw [he] at hk
    have ht2 : tagA (L.mem s (wa p o)) = 2 := by
      unfold tagA; have := congrArg UScalar.val h2; rw [and3_valA] at this; exact this
    have hun : (L.mem s (wa p o) &&& ~~~3#u64) = untagA (L.mem s (wa p o)) := rfl
    rw [hun]
    rcases hk with e | ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, hy⟩
    · rw [e] at ht2; simp [tagA] at ht2
    · omega
    · omega
    · have := Nat.mod_eq_zero_of_dvd (R.yal _ hy)
      omega
  | step _ _ _ _ _ _ =>
    rw [addr_pptrA]; exact dTab_alA _

/-- **A `VsRelA` walk is reached by the record's typing, at record depth `(39 - shift) / 9`** (module docstring). -/
theorem recReach_pathA {s : S} {Tr : Set U64} {Lv : U64 → Nat}
    (R : VsRelA Pp Tb Lz X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tr Lv s) (hks : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    {tag : U64} {sh : Nat} {q : U64} (hp : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag sh q) :
    VsReach st (PoolSet st Pp s) ∅ Lv s q ∧ q ∈ Tr ∧ 9 * Lv q + sh = 39 := by
  induction hp with
  | @native asid raw hact ht0 _ =>
    obtain ⟨pool, hpool, hactP, lo, hlo, hw, hrne⟩ := hact.activePool
    have hP := PoolSet.ofActiveA (st := st) hpool hactP hks
    obtain ⟨o1, o2⟩ := wm8_offA hlo
    have hw' : L.mem s (wa pool (core.num.U64.wrapping_mul lo 8#u64)) = raw := hw
    have h0 : (L.mem s (wa pool (core.num.U64.wrapping_mul lo 8#u64)) &&& 3#u64) = 0#u64 := by
      rw [hw']; exact (tag_iffA raw).2 ht0
    have hne : L.mem s (wa pool (core.num.U64.wrapping_mul lo 8#u64)) ≠ 0#u64 := by rw [hw']; exact hrne
    have r0 := VsReach.root0 (st := st) (Lv := Lv) (Hr := ∅) hP o1 o2 hne h0
    obtain ⟨a, b⟩ := (h.pool pool hP _ o1 o2 hne).1 h0
    rw [hw'] at r0 a b
    exact ⟨r0, a, by omega⟩
  | @high asid raw hact ht2 hy =>
    obtain ⟨pool, hpool, hactP, lo, hlo, hw, hrne⟩ := hact.activePool
    have hP := PoolSet.ofActiveA (st := st) hpool hactP hks
    obtain ⟨o1, o2⟩ := wm8_offA hlo
    have hw' : L.mem s (wa pool (core.num.U64.wrapping_mul lo 8#u64)) = raw := hw
    have h2 : (L.mem s (wa pool (core.num.U64.wrapping_mul lo 8#u64)) &&& 3#u64) = 2#u64 := by
      rw [hw']
      apply UScalar.eq_of_val_eq
      rw [and3_valA]; exact ht2
    have r2 := VsReach.root2 (st := st) (Lv := Lv) (Hr := ∅) hP o1 o2 h2
    obtain ⟨a, b⟩ := (h.pool pool hP _ o1 o2 (fun e => by rw [e] at h2; exact absurd h2 (by decide))).2 h2
    have hun : (raw &&& ~~~3#u64) = untagA raw := rfl
    rw [hw', hun] at r2 a b
    obtain ⟨w0, w1, wt⟩ := E.wl0 _ hy
    obtain ⟨p1, p2⟩ := wm8_offA (i := 511#u64) (by decide)
    have h3 : (L.mem s (wa (untagA raw) (core.num.U64.wrapping_mul 511#u64 8#u64)) &&& 3#u64) = 3#u64 :=
      (and3_bitsA _).2 ⟨w0, w1⟩
    have r3 := VsReach.step r2 (by omega) p1 p2 h3
    obtain ⟨c, d⟩ := h.desc _ a r2 (by omega) _ p1 p2 h3
    have ew : wa (L.mem s (wa (untagA raw) (core.num.U64.wrapping_mul 511#u64 8#u64)) &&& vspace.ADDR_MASK)
        layout.PPTR_BASE = wa (untagA raw) 4096#u64 := by
      rw [addr_pptrA]; exact wt
    rw [ew] at r3 c d
    exact ⟨r3, c, by omega⟩
  | @child tag t i sh _ _ h12 hi h3 ih =>
    obtain ⟨rt, ht, hl⟩ := ih
    obtain ⟨o1, o2⟩ := wm8_offA hi
    have h3' : (L.mem s (wa t (core.num.U64.wrapping_mul i 8#u64)) &&& 3#u64) = 3#u64 := h3
    have r := VsReach.step rt (by omega) o1 o2 h3'
    obtain ⟨c, d⟩ := h.desc t ht rt (by omega) _ o1 o2 h3'
    have ew : wa (L.mem s (wa t (core.num.U64.wrapping_mul i 8#u64)) &&& vspace.ADDR_MASK) layout.PPTR_BASE =
        dTabA (L.mem s (peAF t i)) := addr_pptrA _
    rw [ew] at r c d
    exact ⟨r, c, by omega⟩

/-- **The record depth of a reachable Stage-1 table is the relation's** (the open check of the 19:46Z ruling). -/
theorem recLv_eqA {s : S} {Tr : Set U64} {Lv : U64 → Nat}
    (R : VsRelA Pp Tb Lz X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tr Lv s) (hks : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    {p : U64} (hp : p ∈ Tb) (hr : VsReachA Pp Tb Y (L.mem s) (L.ksb s) p) :
    VsReach st (PoolSet st Pp s) ∅ Lv s p ∧ p ∈ Tr ∧ Lv p = Lz p := by
  obtain ⟨tag, sh, htag, hpa⟩ := hr
  obtain ⟨a, b, c⟩ := recReach_pathA R E h hks hpa
  rcases (R.path_props hpa).2 with ⟨-, hl, hsh⟩ | ⟨-, -, y, hy, -, rfl⟩
  · exact ⟨a, b, by omega⟩
  · exact absurd hp (R.ytb y hy)

/-- **The record's typing across one leaf write** (module docstring). -/
theorem VsTyR.leafWrA {Tr : Set U64} {Lv : U64 → Nat} {s s' : S} {b w : U64}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tr Lv s) (hk : L.ksb s' = L.ksb s)
    (keep : ∀ b', VsR (L.ksb s) (utVsPtA st Pp Tr Lv s) b' → b' ≠ b → L.mem s' b' = L.mem s b')
    (hb : L.mem s' b = w) (nAs : ¬ AsW (L.ksb s) b)
    (nPool : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o ≠ b)
    (leaf : ∀ q, VsReach st (PoolSet st Pp s) ∅ Lv s q → Lv q < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      wa q o = b → (w &&& 3#u64) ≠ 3#u64) :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tr Lv s' ∧ utVsPtA st Pp Tr Lv s' ⊆ utVsPtA st Pp Tr Lv s := by
  have kAs : ∀ b', AsW (L.ksb s) b' → L.mem s' b' = L.mem s b' := fun b' hb' =>
    keep b' (Or.inr hb') (fun e => nAs (e ▸ hb'))
  have ep : PoolSet st Pp s' = PoolSet st Pp s := PoolSet.keepAsA hk kAs
  have kP : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      L.mem s' (wa p o) = L.mem s (wa p o) := fun p hp o ho h8 =>
    keep _ (Or.inl ⟨p, Or.inl hp, o, ho, h8, rfl⟩) (nPool p hp o ho h8)
  have kT : ∀ q, VsReach st (PoolSet st Pp s) ∅ Lv s q → Lv q < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (L.mem s' (wa q o) &&& 3#u64) = 3#u64 → L.mem s' (wa q o) = L.mem s (wa q o) := by
    intro q hq hl o ho h8 h3
    by_cases e : wa q o = b
    · rw [e, hb] at h3; exact absurd h3 (leaf q hq hl o ho h8 e)
    · exact keep _ (Or.inl ⟨q, Or.inr ⟨(h.sub.reach (hr_rt (Set.empty_subset _)) hq).1, hq⟩, o, ho, h8, rfl⟩) e
  have back : ∀ q, VsReach st (PoolSet st Pp s') ∅ Lv s' q → VsReach st (PoolSet st Pp s) ∅ Lv s q := by
    intro q hr
    rw [ep] at hr
    induction hr with
    | hr h0 => exact absurd h0 (Set.notMem_empty _)
    | @root0 p o hp ho h8 hne h0 =>
      rw [kP p hp o ho h8] at hne h0 ⊢; exact VsReach.root0 hp ho h8 hne h0
    | @root2 p o hp ho h8 h2 =>
      rw [kP p hp o ho h8] at h2 ⊢; exact VsReach.root2 hp ho h8 h2
    | @step q o _ hl ho h8 h3 ih =>
      have e := kT q ih hl o ho h8 h3
      rw [e] at h3 ⊢; exact VsReach.step ih hl ho h8 h3
  refine ⟨⟨fun o h1 h2 h8 hne => ?_, fun p hp o ho h8 hne => ?_, fun p hp hr hl o ho h8 h3 => ?_⟩, ?_⟩
  · rw [hk] at hne ⊢
    rw [kAs _ ⟨o, h1, h2, h8, rfl⟩] at hne ⊢
    rw [ep]; exact h.tbl o h1 h2 h8 hne
  · rw [ep] at hp
    rw [kP p hp o ho h8] at hne ⊢
    exact h.pool p hp o ho h8 hne
  · have hr0 := back p hr
    have e := kT p hr0 hl o ho h8 h3
    rw [e] at h3 ⊢
    exact h.desc p hp hr0 hl o ho h8 h3
  · intro q hq
    unfold utVsPtA at hq ⊢
    rw [ep] at hq
    rcases hq with hq | ⟨ht, hr⟩
    · exact Or.inl hq
    · exact Or.inr ⟨ht, back q (by rw [ep]; exact hr)⟩

/-- **The leaf side condition** for a descriptor written at `peAF p i` of a reachable Stage-1 table `p` whose bit 1
is clear below depth 3 (`PteRelA`'s page / block case; module docstring). -/
theorem leafOkA {s : S} {Tr : Set U64} {Lv : U64 → Nat}
    (R : VsRelA Pp Tb Lz X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tr Lv s) (hks : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    {p i w : U64} (hp : p ∈ Tb) (hr : VsReachA Pp Tb Y (L.mem s) (L.ksb s) p) (hi : i.val < 512)
    (hb1 : Lz p < 3 → dBitA w 1 = false) :
    ∀ q, VsReach st (PoolSet st Pp s) ∅ Lv s q → Lv q < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      wa q o = peAF p i → (w &&& 3#u64) ≠ 3#u64 := by
  intro q hq hl o ho h8 e
  by_cases hz : Lz p < 3
  · intro h3
    have := ((and3_bitsA w).1 h3).2
    rw [hb1 hz] at this
    exact absurd this (by decide)
  · exfalso
    have hqa := recReach_alA R hq
    have hpa : p.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (R.al p hp)
    obtain ⟨o1, o2⟩ := wm8_offA hi
    have hv := congrArg UScalar.val e
    unfold peAF at hv
    rw [wa_valm, wa_valm] at hv
    have hq64 := q.bv.isLt
    have hp64 := p.bv.isLt
    have hqv : q.val = q.bv.toNat := rfl
    have hpv : p.val = p.bv.toNat := rfl
    have hqp : q = p := UScalar.eq_of_val_eq (by
      simp only [Nat.reducePow] at hv hq64 hp64
      omega)
    subst hqp
    obtain ⟨-, -, hlv⟩ := recLv_eqA R E h hks hp hr
    have := R.lv q hp
    omega

end

end

end Fl4ProofsA64.P3
