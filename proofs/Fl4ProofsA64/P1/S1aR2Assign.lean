/-
P1 (aarch64, A64-S1A): Exact ASID entries and root-cap agreement through Assign.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Contract

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {OS Pp : Set U64} {s s' : S}

/-- The Assign scan returns 512 or a nonzero ASID whose pool word is empty. -/
theorem vspace.decode_loop1.emptyWord (base pool start : U64) (bound : start.val ≤ 512) :
    vspace.decode_loop1 st s base pool start ⦃ j =>
      j.val ≤ 512 ∧ (j.val < 512 →
        wa base j ≠ 0#u64 ∧ L.mem s (wa pool (core.num.U64.wrapping_mul j 8#u64)) = 0#u64) ⦄ := by
  unfold vspace.decode_loop1
  apply loop.spec_decr_nat (measure := fun j : U64 => 512 - j.val) (inv := fun j => j.val ≤ 512)
  · intro j hj
    unfold vspace.decode_loop1.body
    split
    · rename_i below
      have hlt : j.val < 512 := by simpa using below
      simp only [lift, bind_ok]
      split
      · step as ⟨next, inc⟩
        have progress : next.val ≤ 512 ∧ 512 - next.val < 512 - j.val := by scalar_tac
        first | exact (WP.spec_ok _).2 progress | exact progress
      · rename_i nonzero
        step as ⟨off, scaled⟩
        have same : off = core.num.U64.wrapping_mul j 8#u64 :=
          UScalar.eq_of_val_eq (by rw [mul8_val (by omega : j.val ≤ 511)]; exact scaled)
        try simp only [lift, bind_ok]
        rw [L.read_eq, bind_ok]
        split
        · step as ⟨next, inc⟩
          have progress : next.val ≤ 512 ∧ 512 - next.val < 512 - j.val := by scalar_tac
          first | exact (WP.spec_ok _).2 progress | exact progress
        · rename_i zero
          exact (WP.spec_ok _).2 ⟨hj, fun _ => ⟨nonzero, UScalar.eq_of_val_eq (by simpa [same] using zero)⟩⟩
    · rename_i notBelow
      exact (WP.spec_ok _).2 ⟨hj, fun h => (notBelow (by simpa using h)).elim⟩
  · exact bound

omit L in
/-- The three root kinds use identical free-entry scans. -/
theorem vspace.decode_loop2.eq_loop1 (base pool start : U64) :
    vspace.decode_loop2 st s base pool start = vspace.decode_loop1 st s base pool start := rfl

omit L in
theorem vspace.decode_loop3.eq_loop1 (base pool start : U64) :
    vspace.decode_loop3 st s base pool start = vspace.decode_loop1 st s base pool start := rfl


/-- At an aligned pool base, the ASID written by Assign selects exactly the
pool word the scan checked. -/
theorem assign_asid_offset {base index entry : U64} (hbase : base.val = index.val * 512)
    (hi : index.val < 128) (he : entry.val < 512) :
    (wa base entry).val = index.val * 512 + entry.val ∧
    (wa base entry &&& 511#u64) = entry := by
  have value : (wa base entry).val = index.val * 512 + entry.val := by
    rw [wadd_val (by rw [hbase]; omega), hbase]
  refine ⟨value, UScalar.eq_of_val_eq ?_⟩
  rw [UScalar.val_and, value, show (511#u64 : U64).val = 2 ^ 9 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A successful concrete lookup comes from the exact active pool and offset
selected by its ASID. -/
theorem vspace.find_asid_raw.active {Tb : Set U64} {Lv : U64 → Nat}
    (ty : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (asid : U64) :
    vspace.find_asid_raw st s asid ⦃ r =>
      ∀ raw, r = .Ok raw → ActiveAsidRoot st Pp s asid raw ⦄ := by
  unfold vspace.find_asid_raw vspace.ASID_BITS vspace.ASID_LOW_BITS
  step as ⟨upper, hu⟩
  split
  · exact (WP.spec_ok _).2 fun _ h => by cases h
  rename_i highZero
  have zero : upper.val = 0 := by simpa using highZero
  have bound : asid.val < 65536 := by
    rw [hu, Nat.shiftRight_eq_div_pow] at zero
    change asid.val / 65536 = 0 at zero
    omega
  step as ⟨i, hi⟩
  rw [vspace.asid_table.eq, bind_ok]
  split
  · exact (WP.spec_ok _).2 fun _ h => by cases h
  rename_i poolNZ
  let pool := L.mem s (wa (L.ksb s) (AtOff i))
  have poolActive : pool ∈ PoolSet st Pp s :=
    ty.tbl (AtOff i) (AtOff.v i).1 (AtOff.v i).2.1 (AtOff.v i).2.2 poolNZ
  let off := core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64
  have indexVal : i.val = asid.val / 512 := by
    rw [hi, Nat.shiftRight_eq_div_pow]
  have offsetVal : off.val = (asid.val % 512) * 8 := by
    rw [mul8_val (and511 asid), UScalar.val_and, show (511#u64 : U64).val = 2 ^ 9 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  simp only [lift, bind_ok, L.read_eq]
  split
  · exact (WP.spec_ok _).2 fun _ h => by cases h
  rename_i rawNZ
  refine (WP.spec_ok _).2 ?_
  intro raw same
  cases same
  exact ⟨i, off, by rw [indexVal]; omega, by rw [offsetVal]; omega, by rw [offsetVal]; omega,
    by rw [indexVal, offsetVal]; omega, pool, poolActive, rfl, rfl, rawNZ⟩

/-- The successful lookup has a live cap matching its kind, pointer and ASID. -/
theorem S1aR2Core.findBacked {H : Heap} {Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n asid raw : U64}
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (lookup : vspace.find_asid_raw st s asid = ok (.Ok raw)) :
    ∃ x ∈ OS, MappedAsidRoot (capA st s x) (raw &&& ~~~3#u64) asid (raw &&& 3#u64) := by
  have active := vspace.find_asid_raw.active h.stage1 asid
  rw [lookup, WP.spec_ok] at active
  exact h.root.backed asid raw (active raw rfl)

/-- A pool word written while the ASID table is fixed can only affect the ASID
formed from the active pool index and that word's offset. -/
theorem ActiveAsidRoot.replaceWord {pool off index asid raw value : U64}
    (idx : PoolIdx st OS s) (named : PoolNamed st OS s) (table : TabKeep st s s')
    (indexBound : index.val < 128) (nonzero : pool ≠ 0#u64)
    (atIndex : L.mem s (wa (L.ksb s) (AtOff index)) = pool)
    (write : L.mem s' (wa pool off) = value)
    (frame : ∀ q ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (q ≠ pool ∨ o ≠ off) → L.mem s' (wa q o) = L.mem s (wa q o))
    (entry : ActiveAsidRoot st Pp s' asid raw) :
    ActiveAsidRoot st Pp s asid raw ∨ (asid.val = index.val * 512 + off.val / 8 ∧ raw = value) := by
  obtain ⟨i, o, hi, ho, h8, ha, q, hq, hTable, hWord, hn⟩ := entry
  have beforePool := table.toDel.poolSet hq
  have beforeTable := (table.2 i).symm.trans hTable
  by_cases hp : q = pool
  · by_cases hOff : o = off
    · have same := idx.activeInjective named hi indexBound nonzero (beforeTable.trans hp) atIndex
      rw [hp, hOff] at hWord
      exact Or.inr ⟨by rw [← same, ← hOff]; exact ha, hWord.symm.trans write⟩
    · exact Or.inl ⟨i, o, hi, ho, h8, ha, q, beforePool, beforeTable,
        (frame q beforePool o ho h8 (Or.inr hOff)).symm.trans hWord, hn⟩
  · exact Or.inl ⟨i, o, hi, ho, h8, ha, q, beforePool, beforeTable,
      (frame q beforePool o ho h8 (Or.inl hp)).symm.trans hWord, hn⟩

private theorem mappedRootFields {c : capability.Cap} {p q a b tag tag' : U64}
    (h : MappedAsidRoot c p a tag) (h' : MappedAsidRoot c q b tag') :
    p = q ∧ a = b := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases h' with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e <;> exact ⟨rfl, rfl⟩

/-- Assign preserves root agreement when its cap rewrite names a previously
unassigned object and the ASID-pool write is the matching entry. -/
theorem RootAgreement.assignWord {slot pool off index assigned value : U64}
    (old : RootAgreement st OS Pp s) (idx : PoolIdx st OS s) (named : PoolNamed st OS s)
    (table : TabKeep st s s') (member : slot ∈ OS)
    (indexBound : index.val < 128) (nonzero : pool ≠ 0#u64)
    (atIndex : L.mem s (wa (L.ksb s) (AtOff index)) = pool)
    (asidValue : assigned.val = index.val * 512 + off.val / 8)
    (write : L.mem s' (wa pool off) = value)
    (frame : ∀ q ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (q ≠ pool ∨ o ≠ off) → L.mem s' (wa q o) = L.mem s (wa q o))
    (keep : ∀ x ∈ OS, x ≠ slot → capA st s' x = capA st s x)
    (wasUnmapped : ∀ p a tag, ¬ MappedAsidRoot (capA st s slot) p a tag)
    (fresh : ∀ x ∈ OS, ∀ a tag, ¬ MappedAsidRoot (capA st s x) (value &&& ~~~3#u64) a tag)
    (new : MappedAsidRoot (capA st s' slot) (value &&& ~~~3#u64) assigned (value &&& 3#u64)) :
    RootAgreement st OS Pp s' where
  backed asid raw entry := by
    rcases entry.replaceWord idx named table indexBound nonzero atIndex write frame with before | ⟨ea, rfl⟩
    · obtain ⟨x, hx, cap⟩ := old.backed asid raw before
      have ne : x ≠ slot := fun eq => by subst x; exact wasUnmapped _ _ _ cap
      exact ⟨x, hx, (keep x hx ne).symm ▸ cap⟩
    · have same := UScalar.eq_of_val_eq (ea.trans asidValue.symm)
      subst asid
      exact ⟨slot, member, new⟩
  agree x hx y hy p a b tag tag' cx cy := by
    by_cases ex : x = slot
    · subst x
      obtain ⟨obj, ea⟩ := mappedRootFields cx new
      by_cases ey : y = slot
      · subst y
        exact ea.trans (mappedRootFields cy new).2.symm
      · rw [keep y hy ey, obj] at cy
        exact (fresh y hy _ _ cy).elim
    · by_cases ey : y = slot
      · subst y
        have obj := (mappedRootFields cy new).1
        rw [keep x hx ex, obj] at cx
        exact (fresh x hx _ _ cx).elim
      · rw [keep x hx ex] at cx
        rw [keep y hy ey] at cy
        exact old.agree x hx y hy p a b tag tag' cx cy

/-- The old pool-index proof follows from the exact reverse table link. -/
theorem S1aPoolCaps.toIdx {H : Heap} {Pt : Set U64}
    (h : S1aPoolCaps st H OS Pt Pp s) : PoolIdx st OS s := by
  intro x hx p base cap
  obtain ⟨index, range, align, nz, link⟩ := h.cap x hx p base cap
  have bits : base.val >>> 9 = index.val := by
    rw [Nat.shiftRight_eq_div_pow, align]
    omega
  refine ⟨by rwa [bits], ?_⟩
  intro i bound
  rw [vspace.asid_table.eq, WP.spec_ok]
  intro entry _
  exact (congrArg UScalar.val (h.index i index p bound range nz entry link)).trans bits.symm

/-- Assign neither replaces a pool cap nor changes its ASID-table word.
Every active entry produced by the pool write uses its selected nonzero ASID. -/
theorem S1aPoolCaps.assign {H : Heap} {Vc Ub Pt : Set U64} {asid : U64}
    (before : S1aPoolCaps st H OS Pt Pp s) (assign : AsgPost st H OS s s')
    (layout : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (entries : ∀ a raw, ActiveAsidRoot st Pp s' a raw → ActiveAsidRoot st Pp s a raw ∨ a = asid)
    (nonzero : asid ≠ 0#u64) : S1aPoolCaps st H OS Pt Pp s' := by
  have word i : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
    rw [assign.ksb]
    exact assign.tab layout i
  have pool (c : capability.Cap) (p base : U64) (root : VsRootK c) :
      c ≠ .AsidPool p base := by
    rcases root with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h <;> cases h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi p hp nz
    obtain ⟨member, placed, obj, x, hx, base, cap, eq⟩ := before.present i hi p ((word i).symm.trans hp) nz
    have keep := (assign.cap x hx).resolve_right (fun changed => pool _ p base changed.1 cap)
    exact ⟨member, placed, obj, x, hx, base, keep.trans cap, eq⟩
  · intro x hx p base cap
    have keep := (assign.cap x hx).resolve_right (fun changed => pool _ p base changed.2 cap)
    obtain ⟨i, hi, eq, nz, entry⟩ := before.cap x hx p base (keep.symm.trans cap)
    exact ⟨i, hi, eq, nz, (word i).trans entry⟩
  · intro i j p hi hj nz lhs rhs
    exact before.index i j p hi hj nz ((word i).symm.trans lhs) ((word j).symm.trans rhs)
  · intro raw active
    rcases entries _ _ active with old | assigned
    · exact before.noZero raw old
    · exact nonzero assigned.symm

end Fl4ProofsA64.P1.W7.R.ST
