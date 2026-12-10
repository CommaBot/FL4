/-
P1 (aarch64, A64-S1A gen 26): **S1aVsUnm's `VsLk` at the boot witness `w1`**, with and without the kernel table
`kt` of S1aBootK (over A64-Boot's definitions only; no Boot file edited).

* **`capOf_vs`** (BootMdb1's `capsplit`, as S1aBootW1's `capOf_ptK`): no root CNode slot holds an unmapped
  `PageTable` / level-0 `Ept` cap, and every table a root CNode cap names is a page of `w1Pt`; **`w1_capV`** the same
  for every `w1` slot (`w1_capS`).
* **`w1_backed`**: the four tables of `w1Tb` are backed by mapped caps (root slot 3 the `Pml4` of the VSpace root,
  slots `16 + nc … 18 + nc` the mapped `PageTable`s `L1`, `L2`, `L3`).
* **`w1_vsLk`**: `VsLk` at `w1` with `Kt = ∅` and no Stage-2 objects (`Te = ∅`); **`w1K_vsLk`**: with `Kt = {kt}`
  over S1aBootK's `w1K_vs` table set `insert kt w1Tb` (levels with `kt` at 1): `kt` is reachable only through kernel
  TTBR1 copies and named by no cap.
* (gen 27) **`w1Tb_h`**: the four `w1Tb` tables are `other 12` objects of `w1H` (BootW1Items' `w1_pt`), giving
  `VsLk.vh` at both witnesses (`KtH`'s `Heap.add_of_not` off `kt`).

* (gen 41) Root-cap agreement and `PtFndAll` at both witnesses. At `w1` ASID 1 selects the boot VSpace;
  each of its three mapped PageTables has a unique concrete unmap path. `w0_s1aR2Core` and `w1K_s1aR2Core`
  assemble the common R2 entry facts.

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.S1aVsUnm
import Fl4ProofsA64.P1.S1aBootK
import Fl4ProofsA64.P1.S1aR2Contract
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **No root CNode slot holds an unmapped VSpace cap, and the tables its caps name are `w1Pt` pages.** -/
theorem capOf_vs (nc i : Nat) :
    (∀ p n, ¬ UnmCap (capOf nc i) p n) ∧ ∀ t, NamesV (capOf nc i) t → t ∈ w1Pt := by
  capsplit (refine ⟨fun p n h => ?_, fun t h => ?_⟩ <;>
    first
    | (rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩ <;> cases h; done)
    | (rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩ <;> cases h <;>
        first | exact Or.inl vVS | exact w1Pt_l1 | exact w1Pt_l2 | exact w1Pt_l3))

theorem capOf_root_asid (nc i : Nat) {ptr asid tag : U64} :
    MappedAsidRoot (capOf nc i) ptr asid tag → asid = 1#u64 := by
  capsplit (rintro (⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩) <;> cases e <;> rfl)

/-- The initial kernel has empty ASID entries and null caps. -/
theorem w0_rootAgreement {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) :
    RootAgreement bst (bootOS kb ib nc) Set.univ (bootS kb ib nc r now mt) where
  backed asid raw h := by
    obtain ⟨i, o, _, _, _, _, pool, hp, ht, _, _⟩ := h
    have hz : bL.mem (bootS kb ib nc r now mt) (wa kb (AtOff i)) = 0#u64 :=
      boot_asZero P _ (asW_at kb i)
    change bL.mem (bootS kb ib nc r now mt) (wa kb (AtOff i)) = pool at ht
    obtain ⟨_, _, _, _, _, _, hpool⟩ := hp
    exact (hpool (ht.symm.trans hz)).elim
  agree x hx _ _ _ _ _ _ _ hc _ := by
    rw [boot_null P x hx] at hc
    rcases hc with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e

/-- There are no mapped page tables in the initial kernel's slots. -/
theorem w0_ptFndAll {kb ib r now mt n : U64} {nc : Nat} (P : BootLay kb ib nc) (Lv Re bits : U64 → Nat) :
    PtFndAll bst (bootOS kb ib nc) Set.univ Lv Re bits n (bootS kb ib nc r now mt) := by
  intro x hx ptr a va hc
  rw [boot_null P x hx] at hc
  cases hc

/-- The pre-user boot witness satisfies the R2 entry facts with no tables or roots. -/
theorem w0_s1aR2Core {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) (Lv Re bits : U64 → Nat) (n : U64) :
    S1aR2Core bst (bootH kb ib nc) (bootOS kb ib nc) Set.univ ∅ ∅ ∅ ∅ Lv Re bits n (bootS kb ib nc r now mt) := by
  have emptyPool : ∀ q, q ∉ PoolSet bst Set.univ (bootS kb ib nc r now mt) := by
    intro q hp
    obtain ⟨_, o, h1, h2, h8, h, hn⟩ := hp
    exact hn (h.symm.trans (boot_asZero P _ ⟨o, h1, h2, h8, rfl⟩))
  have noUnm : ∀ x ∈ bootOS kb ib nc, ∀ p z, ¬ UnmCap (capA bst (bootS kb ib nc r now mt) x) p z := by
    intro x hx p z h
    rw [boot_null P x hx] at h
    rcases h with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e
  refine ⟨⟨fun _ _ h _ => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim,
    fun _ h => (Set.notMem_empty _ h).elim, fun x hx _ _ p z h => (noUnm x hx p z h).elim,
    fun x hx p z h => (noUnm x hx p z h).elim, ⟨fun x hx p z h => (noUnm x hx p z h).elim,
      fun _ _ h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩⟩,
    w0_ptFndAll P Lv Re bits, w0_rootAgreement P, ?_, ?_, fun _ h => (Set.notMem_empty _ h).elim⟩
  · exact ⟨fun o h1 h2 h8 hn => (hn (boot_asZero P _ ⟨o, h1, h2, h8, rfl⟩)).elim,
      fun q hp => (emptyPool q hp).elim, fun _ h => (Set.notMem_empty _ h).elim⟩
  · exact ⟨fun q hp => (emptyPool q hp).elim, fun _ h => (Set.notMem_empty _ h).elim,
      fun _ h => (Set.notMem_empty _ h).elim⟩

/-- The pre-user boot state has no live VSpace roots. -/
theorem w0_rootSlots {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) (Kt : Set U64) (n : U64) :
    S1aRootSlots bst (bootOS kb ib nc) Kt n (bootS kb ib nc r now mt) := by
  constructor
  · intro x hx p m a cap
    rw [boot_null P x hx] at cap
    cases cap
  · intro x hx p m a v cap
    rw [boot_null P x hx] at cap
    cases cap
  · intro x hx p m a cap
    rw [boot_null P x hx] at cap
    cases cap
  · intro x hx p m a cap
    rw [boot_null P x hx] at cap
    cases cap

/-- The complete R2 contract and kernel-table separation at the pre-user boot state. -/
theorem w0_s1aR2 {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
    (Lv Re bits : U64 → Nat) (n : U64) :
    S1aR2 bst (bootH kb ib nc) (bootOS kb ib nc) ∅ Set.univ ∅ ∅ ∅ ∅ Lv Re bits n
      (bootS kb ib nc r now mt) ∧ S1aKtUt bst (bootOS kb ib nc) ∅ (bootS kb ib nc r now mt) := by
  refine ⟨?_, w0_ktOutE.s1aKtUt⟩
  let s := bootS kb ib nc r now mt
  have ash (i : U64) : bL.mem s (wa kb (AtOff i)) = 0#u64 := boot_asZero P _ (asW_at kb i)
  have emptyPool : PoolSet bst Set.univ s ⊆ (∅ : Set U64) := by
    rintro p ⟨_, o, lo, hi, al, write, nz⟩
    exact (nz (write.symm.trans (boot_asZero P _ ⟨o, lo, hi, al, rfl⟩))).elim
  have emptyEntry a raw : ¬ ActiveAsidRoot bst Set.univ s a raw := by
    rintro ⟨_, _, _, _, _, _, p, present, _, _, _⟩
    exact emptyPool present
  have noPath tag a sh va t : ¬ S1aPath bst Set.univ n s tag a sh va t := by
    intro h
    induction h with
    | native entry _ => exact emptyEntry _ _ entry
    | high entry _ _ => exact emptyEntry _ _ entry
    | stage2 entry _ => exact emptyEntry _ _ entry
    | child _ _ _ _ _ _ ih => exact ih
  have noKey : ∀ x ∈ bootOS kb ib nc, ∀ k, s1aTableKey (capA bst s x) ≠ some k := by
    intro x hx k
    rw [boot_null P x hx]
    simp [s1aTableKey]
  refine ⟨w0_s1aR2Core P Lv Re bits n, ⟨emptyPool, by simp, ?_, HrOK.empty, ⟨by simp, by simp, by simp⟩⟩,
    ⟨?_, ?_, ?_, emptyEntry _⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    by simp [PtHG], w0_ptObjects P, ?_, w0_eptPlaced P ∅, w0_hvObjects P, ?_, by simp, ?_, ?_, by simp, by simp, w0_rootSlots P ∅ n⟩
  · rintro t ⟨p, hp, _⟩
    exact hp.elim
  · intro i _ p eq hn
    exact (hn (eq.symm.trans (ash i))).elim
  · intro x hx p base eq
    rw [boot_null P x hx] at eq
    cases eq
  · intro i j p hi hj hn eq _
    exact (hn (eq.symm.trans (ash i))).elim
  · intro x hx _ _ k hk _
    exact (noKey x hx k hk).elim
  · intro x hx _ _ k hk _ _
    exact (noKey x hx k hk).elim
  · intro x hx p a eq
    rw [boot_null P x hx] at eq
    cases eq
  · intro x hx p a eq
    rw [boot_null P x hx] at eq
    cases eq
  · intro tag a sh va t h
    exact (noPath tag a sh va t h).elim
  · intro tag a sh va t h
    exact (noPath tag a sh va t h).elim
  · intro tag a sh va t h
    exact (noPath tag a sh va t h).elim
  · intro x hx p m a v eq
    rw [boot_null P x hx] at eq
    cases eq
  · intro x hx p m a eq
    rw [boot_null P x hx] at eq
    cases eq
  · exact HiCap511.ofNoHv (fun x hx p m a eq => by rw [boot_null P x hx] at eq; cases eq)
  · ext p
    simp only [Set.mem_empty_iff_false, false_iff]
    rintro ⟨x, hx, m, a, eq⟩
    rw [boot_null P x hx] at eq
    cases eq
  · rintro t ⟨p, hp, _⟩
    exact hp.elim

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "OS1" => w1OS kb ib nc

omit P in
/-- (gen 27) **The `w1Tb` tables are `other 12` objects of `w1H`** (BootW1Items' `w1_pt`). -/
theorem w1Tb_h {t : U64} (ht : t ∈ w1Tb) : w1H kb ib nc t = some (.other 12) := by
  rcases ht with e | e | e | e
  · exact w1_pt t (Or.inl e)
  · exact w1_pt t (Or.inr (Or.inr (Or.inl e)))
  · exact w1_pt t (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact w1_pt t (Or.inr (Or.inr (Or.inr (Or.inr e))))

omit P in
/-- A cap that is no `PageTable`, `Pml4`, `HighVSpace` or `Ept` cap names no table. -/
theorem vs_triv (c : capability.Cap) (h1 : ∀ t m a v, c ≠ .PageTable t m a v) (h2 : ∀ t m a, c ≠ .Pml4 t m a)
    (h3 : ∀ t m a, c ≠ .HighVSpace t m a) (h4 : ∀ t l m a v, c ≠ .Ept t l m a v) :
    (∀ p n, ¬ UnmCap c p n) ∧ ∀ t, NamesV c t → t ∈ w1Pt := by
  refine ⟨fun p n h => ?_, fun t h => ?_⟩
  · rcases h with ⟨-, a, v, h⟩ | ⟨-, a, v, h⟩
    · exact h1 _ _ _ _ h
    · exact h4 _ _ _ _ _ h
  · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨m, a, h⟩ | ⟨R, m, a, h, -⟩ | ⟨l, m, a, v, h⟩
    · exact absurd h (h1 _ _ _ _)
    · exact absurd h (h2 _ _ _)
    · exact absurd h (h3 _ _ _)
    · exact absurd h (h3 _ _ _)
    · exact absurd h (h4 _ _ _ _ _)

/-- **Every `w1` slot: no unmapped VSpace cap, named tables in `w1Pt`.** -/
theorem w1_capV {y : U64} (hy : y ∈ OS1) :
    (∀ p n, ¬ UnmCap (capA bst S1 y) p n) ∧ ∀ t, NamesV (capA bst S1 y) t → t ∈ w1Pt := by
  rcases w1_capS P hy with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h]
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact capOf_vs nc i
  · exact capOf_vs nc 2
  · exact capOf_vs nc 3
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)
  · exact vs_triv _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h)

/-- A root CNode slot `i` and its cap. -/
theorem w1_slotCap {i : Nat} (hi : i < 8192) :
    bwv (RRb + 32 * i) ∈ OS1 ∧ capA bst S1 (bwv (RRb + 32 * i)) = capOf nc i :=
  ⟨slot_os hi, cap_root P hi (slotN hi)⟩

theorem w1_root_asid {x ptr asid tag : U64} (hx : x ∈ OS1)
    (hc : MappedAsidRoot (capA bst S1 x) ptr asid tag) : asid = 1#u64 := by
  rcases w1_capS P hx with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h] at hc
  · rcases hc with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
  · exact capOf_root_asid nc i hc
  · exact capOf_root_asid nc 2 hc
  · exact capOf_root_asid nc 3 hc
  · rcases hc with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
  · rcases hc with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e

theorem w1_asid_word (i : U64) (hi : i.val < 128) :
    bL.mem S1 (wa kb (AtOff i)) = if i.val = 0 then bwv PLb else 0#u64 := by
  have hoff := AtOff.val_eq i
  rw [Nat.mod_eq_of_lt hi] at hoff
  have hk := P.w0.kbw
  have hv : (wa kb (AtOff i)).val = kb.val + (AtOff i).val := wadd_val (by omega)
  have hal : Aligned (wa kb (AtOff i)) := by have := P.w0.kb64; show (wa kb (AtOff i)).val % 8 = 0; omega
  show (w1S kb ib nc r now mt sl uw).m (wa kb (AtOff i)) = _
  rw [w1S_m hal]
  by_cases e : i.val = 0
  · rw [if_pos e, w1M_ks P (o := 772352) (by omega) (by omega)]
    unfold ksW1
    rw [if_neg (by omega), if_pos rfl]
  · rw [if_neg e, w1M_ksOld P (by omega) hv (by omega) (by omega) (by omega)]
    exact (bootS_m hal).symm.trans (boot_asZero (r := r) (now := now) (mt := mt) P.w0 _ (asW_at kb i))

theorem w1_pool_word (o : U64) (ho : o.val < 4096) :
    bL.mem S1 (wa (bwv PLb) o) = if o.val = 8 then bwv VSb else 0#u64 := by
  have hv := pgv vPL (by norm_num) ho
  refine w1S_m_of (fun _ => (w1M_root P (o := 397312 + o.val) (by omega) (by omega)).trans (rootW_pl ho _))
    (fun hna => ?_)
  have : ¬ (wa (bwv PLb) o).val % 8 = 0 := hna
  rw [hv] at this; rw [if_neg (by omega)]

/-- The initial user VSpace is backed by the root CNode's mapped cap at ASID 1. -/
theorem w1_rootAgreement : RootAgreement bst OS1 Set.univ S1 where
  backed asid raw h := by
    obtain ⟨i, o, hi, ho, _, ha, pool, hp, ht, hw, hne⟩ := h
    change bL.mem S1 (wa kb (AtOff i)) = pool at ht
    obtain ⟨_, _, _, _, _, _, hpool⟩ := hp
    have htab := w1_tab P (wa kb (AtOff i)) (asW_at kb i) (fun hz => hpool (ht.symm.trans hz))
    have hi0 : i.val = 0 := by
      by_contra hne
      have hz := w1_asid_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P i hi
      rw [if_neg hne] at hz
      exact hpool (ht.symm.trans hz)
    rw [ht.symm.trans htab] at hw
    have hm := w1_pool_word (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P o ho
    change bL.mem S1 (wa (bwv PLb) o) = raw at hw
    rw [hm] at hw
    have e8 : o.val = 8 := by
      by_contra hn
      rw [if_neg hn] at hw
      exact hne hw.symm
    rw [if_pos e8] at hw
    subst raw
    have ea : asid = 1#u64 := UScalar.eq_of_val_eq (by rw [ha, hi0, e8]; rfl)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 3) (by omega)
    refine ⟨_, hy, ?_⟩
    rw [hc, cap3, ea]
    exact Or.inl ⟨rfl, rfl⟩
  agree _ hx _ hy _ _ _ _ _ cx cy := (w1_root_asid P hx cx).trans (w1_root_asid P hy cy).symm

theorem w1_active_pool {pool : U64} (hp : pool ∈ PoolSet bst Set.univ S1) : pool = bwv PLb := by
  obtain ⟨_, o, h1, h2, h8, hm, hn⟩ := hp
  change bL.mem S1 (wa kb o) = pool at hm
  exact hm.symm.trans (w1_tab P _ ⟨o, h1, h2, h8, rfl⟩ (fun hz => hn (hm.symm.trans hz)))

theorem w1_active_root {pool o : U64} (hp : pool ∈ PoolSet bst Set.univ S1) (ho : o.val < 4096)
    (hn : bL.mem S1 (wa pool o) ≠ 0#u64) : bL.mem S1 (wa pool o) = bwv VSb := by
  rw [w1_active_pool P hp, w1_pool_word P o ho] at hn ⊢
  by_cases e : o.val = 8
  · rw [if_pos e]
  · exact (hn (if_neg e)).elim

theorem w1_find : vspace.find_asid_raw bst S1 1#u64 = ok (.Ok (bwv VSb)) := by
  have ht : bL.mem S1 (wa kb (AtOff 0#u64)) = bwv PLb := by
    rw [w1_asid_word P _ (by simp)]
    rfl
  have hm : bL.mem S1 (wa (bwv PLb) 8#u64) = bwv VSb := by
    rw [w1_pool_word P _ (by simp)]
    rfl
  have ⟨lo, hi, al⟩ := AtOff.v 0#u64
  have hp : bwv PLb ∈ PoolSet bst Set.univ S1 := ⟨trivial, AtOff 0#u64, lo, hi, al, ht, by decide⟩
  exact ActiveAsidRoot.find (Pp := Set.univ) (s := S1)
    ⟨0#u64, 8#u64, by decide, by decide, by decide, rfl, bwv PLb, hp, ht, hm, by decide⟩

theorem w1_noStage2 (Re bits : U64 → Nat) {p : U64} :
    ¬ S2Reach bst (PoolSet bst Set.univ S1) Re bits S1 p := by
  intro h
  induction h with
  | @root pool off hp ho _ tag =>
    have nz : bL.mem S1 (wa pool off) ≠ 0#u64 := by
      intro e
      rw [e] at tag
      exact (show (0#u64 &&& 3#u64 : U64) ≠ 1#u64 by decide) tag
    rw [w1_active_root P hp ho nz] at tag
    exact (show (bwv VSb &&& 3#u64) ≠ 1#u64 by decide) tag
  | step _ _ _ _ _ ih => exact ih

omit P in
theorem capOf_tail (k : Nat) : capOf nc (16 + nc + k) = (tailC k).1 := by
  unfold capOf; rw [slotC_hi (by omega), show 16 + nc + k - (16 + nc) = k by omega]

/-- **The four `w1Tb` tables are backed by mapped caps** (module docstring). -/
theorem w1_backed {t : U64} (ht : t ∈ w1Tb) : ∃ y ∈ OS1, MapV (capA bst S1 y) t := by
  have h128 := P.w0.nc128
  have hpe : ∀ {n : Nat}, t.val = n → n < 2 ^ 64 → t = bwv n := fun e h => UScalar.eq_of_val_eq (by rw [e, wv h])
  rcases ht with e | e | e | e
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 3) (by omega)
    exact ⟨_, hy, by rw [hc, cap3]; exact Or.inr (Or.inl ⟨1#u64, rfl⟩)⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 0)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, 0#u64, rfl⟩⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 1)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, 0#u64, rfl⟩⟩
  · obtain rfl := hpe e (by norm_num)
    obtain ⟨hy, hc⟩ := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P (i := 16 + nc + 2)
      (by omega)
    exact ⟨_, hy, by rw [hc, capOf_tail]; exact Or.inl ⟨1#u64, bwv 4194304, rfl⟩⟩

omit P in
def W1PtCap (ptr asid va : U64) : Prop :=
  asid = 1#u64 ∧ ((ptr = bwv L1b ∧ va = 0#u64) ∨ (ptr = bwv L2b ∧ va = 0#u64) ∨
    (ptr = bwv L3b ∧ va = bwv 4194304))

omit P in
theorem capOf_pt_cap (nc i : Nat) {ptr a va : U64} :
    capOf nc i = .PageTable ptr true a va → W1PtCap ptr a va := by
  capsplit (intro e; cases e <;> (refine ⟨rfl, ?_⟩; first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem w1_pt_cap {x ptr a va : U64} (hx : x ∈ OS1)
    (hc : capA bst S1 x = .PageTable ptr true a va) : W1PtCap ptr a va := by
  rcases w1_capS P hx with h | ⟨i, -, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, -, h⟩ <;> rw [h] at hc
  · cases hc
  · exact capOf_pt_cap nc i hc
  · exact capOf_pt_cap nc 2 hc
  · exact capOf_pt_cap nc 3 hc
  · cases hc
  · cases hc

theorem w1_desc0 (o : U64) (ho : o.val < 4096) :
    bL.mem S1 (wa (bwv VSb) o) = if o.val = 0 then bwv (tabE L1b) else 0#u64 :=
  w1S_m_of (fun _ => (w1M_root P (o := 393216 + o.val) (by omega)
    (pgv vVS (by norm_num) ho |>.trans (by omega))).trans (rootW_vs ho _)) (fun hna => by
    have : ¬ (wa (bwv VSb) o).val % 8 = 0 := hna
    rw [pgv vVS (by norm_num) ho] at this; rw [if_neg (by omega)])

theorem w1_desc1 (o : U64) (ho : o.val < 4096) :
    bL.mem S1 (wa (bwv L1b) o) = if o.val = 0 then bwv (tabE L2b) else 0#u64 :=
  w1S_m_of (fun _ => (w1M_root P (o := 413696 + o.val) (by omega)
    (pgv vL1 (by norm_num) ho |>.trans (by omega))).trans (rootW_l1 ho _)) (fun hna => by
    have : ¬ (wa (bwv L1b) o).val % 8 = 0 := hna
    rw [pgv vL1 (by norm_num) ho] at this; rw [if_neg (by omega)])

theorem w1_desc2 (o : U64) (ho : o.val < 4096) :
    bL.mem S1 (wa (bwv L2b) o) = if o.val = 16 then bwv (tabE L3b) else 0#u64 :=
  w1S_m_of (fun _ => (w1M_root P (o := 417792 + o.val) (by omega)
    (pgv vL2 (by norm_num) ho |>.trans (by omega))).trans (rootW_l2 ho _)) (fun hna => by
    have : ¬ (wa (bwv L2b) o).val % 8 = 0 := hna
    rw [pgv vL2 (by norm_num) ho] at this; rw [if_neg (by omega)])

omit P in
def W1Edge (ptr b : U64) : Prop :=
  (ptr = bwv L1b ∧ b = bwv VSb) ∨ (ptr = bwv L2b ∧ b = bwv L1b) ∨
    (ptr = bwv L3b ∧ b = wa (bwv L2b) 16#u64)

theorem w1_edge {Lv : U64 → Nat} (hlv : ∀ p ∈ w1Tb, Lv p = w1Lv p)
    {p o : U64} (hp : p ∈ w1Tb) (hl : Lv p < 3) (ho : o.val < 4096)
    (h3 : (bL.mem S1 (wa p o) &&& 3#u64) = 3#u64) :
    W1Edge (wa (bL.mem S1 (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) (wa p o) := by
  rw [hlv p hp] at hl
  have hpe {k : Nat} (e : p.val = k) (h : k < 2 ^ 64) : p = bwv k :=
    UScalar.eq_of_val_eq (by rw [e, wv h])
  rcases hp with e | e | e | e
  · obtain rfl := hpe e (by norm_num)
    rw [w1_desc0 P o ho] at h3 ⊢
    by_cases e0 : o.val = 0
    · have eo : o = 0#u64 := UScalar.eq_of_val_eq e0
      rw [if_pos e0, tabE1, eo]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [if_neg e0] at h3
      exact (and3z h3).elim
  · obtain rfl := hpe e (by norm_num)
    rw [w1_desc1 P o ho] at h3 ⊢
    by_cases e0 : o.val = 0
    · have eo : o = 0#u64 := UScalar.eq_of_val_eq e0
      rw [if_pos e0, tabE2, eo]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [if_neg e0] at h3
      exact (and3z h3).elim
  · obtain rfl := hpe e (by norm_num)
    rw [w1_desc2 P o ho] at h3 ⊢
    by_cases e16 : o.val = 16
    · have eo : o = 16#u64 := UScalar.eq_of_val_eq e16
      rw [if_pos e16, tabE3, eo]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [if_neg e16] at h3
      exact (and3z h3).elim
  · obtain rfl := hpe e (by norm_num)
    rw [lv_l3] at hl
    omega

theorem w1_reach {Lv : U64 → Nat} (hlv : ∀ p ∈ w1Tb, Lv p = w1Lv p) {p : U64}
    (h : VsReach bst (PoolSet bst Set.univ S1) ∅ Lv S1 p) : p ∈ w1Tb := by
  induction h with
  | hr hp => exact (Set.notMem_empty _ hp).elim
  | root0 hp ho _ hn _ =>
    rw [w1_active_root P hp ho hn]
    exact Or.inl vVS
  | @root2 pool off hp ho _ h2 =>
    have hn : bL.mem S1 (wa pool off) ≠ 0#u64 := by
      intro e
      rw [e] at h2
      exact (show (0#u64 &&& 3#u64 : U64) ≠ 2#u64 by decide) h2
    rw [w1_active_root P hp ho hn] at h2
    exact ((show (bwv VSb &&& 3#u64) ≠ 2#u64 by decide) h2).elim
  | step _ hl ho _ h3 ih =>
    rcases w1_edge P hlv ih hl ho h3 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact Or.inr (Or.inl vL1)
    · rw [e]; exact Or.inr (Or.inr (Or.inl vL2))
    · rw [e]; exact Or.inr (Or.inr (Or.inr vL3))

omit P in
theorem w1_loop_continue {ptr va table shift level slot word next level' : U64}
    (hlevel : level < 3#u64) (ha : vspace.entry_addr table va shift = ok slot)
    (hm : bL.mem S1 slot = word) (ht : vspace.is_table word shift = ok true)
    (hp : vspace.table_of word = ok next) (hne : next ≠ ptr) (hs : level + 1#u64 = ok level') :
    vspace.unmap_page_table_loop bst S1 va ptr table shift level =
      vspace.unmap_page_table_loop bst S1 va ptr next (core.num.U64.wrapping_sub shift 9#u64) level' := by
  have step : vspace.unmap_page_table_loop.body bst S1 va ptr table shift level =
      ok (.cont (next, core.num.U64.wrapping_sub shift 9#u64, level')) := by
    unfold vspace.unmap_page_table_loop.body
    simp only [if_pos hlevel, ha, hm, ht, hp, hs, if_neg hne, lift, bind_ok, bL.read_eq, if_true]
  unfold vspace.unmap_page_table_loop
  conv_lhs =>
    rw [loop]
    dsimp only
    rw [step, bind_ok]

omit P in
theorem w1_loop_done {ptr va table shift level slot word : U64}
    (hlevel : level < 3#u64) (ha : vspace.entry_addr table va shift = ok slot)
    (hm : bL.mem S1 slot = word) (ht : vspace.is_table word shift = ok true)
    (hp : vspace.table_of word = ok ptr) :
    vspace.unmap_page_table_loop bst S1 va ptr table shift level = ok (some slot) := by
  have step : vspace.unmap_page_table_loop.body bst S1 va ptr table shift level =
      ok (.done (some slot)) := by
    unfold vspace.unmap_page_table_loop.body
    simp only [if_pos hlevel, ha, hm, ht, hp, lift, bind_ok, bL.read_eq, if_true, if_pos rfl]
  unfold vspace.unmap_page_table_loop
  rw [loop]
  dsimp only
  rw [step, bind_ok]

omit P in
theorem boot_is_table {e sh : U64} (hs : sh > vspace.PAGE_BITS) (he : (e &&& 3#u64) = 3#u64) :
    vspace.is_table e sh = ok true := by
  unfold vspace.is_table
  rw [if_pos hs, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec,
    eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  rw [show (1#u64 ||| 2#u64) = 3#u64 by decide, he]
  simp

omit P in
theorem boot_entry {table va shift index : U64} (hs : shift &&& 63#u64 = shift)
    (h : (va >>> shift : Result U64) = ok index) :
    vspace.entry_addr table va shift = ok (wa table (core.num.U64.wrapping_mul (index &&& 511#u64) 8#u64)) := by
  unfold vspace.entry_addr
  simp only [hs, h, lift, bind_ok]

set_option maxHeartbeats 2000000 in
theorem w1_walk {ptr a va b : U64} (hc : W1PtCap ptr a va) (he : W1Edge ptr b) :
    vspace.unmap_page_table_loop bst S1 va ptr (bwv VSb) vspace.TOP_LEVEL_SHIFT 0#u64 = ok (some b) := by
  have h0 : bL.mem S1 (bwv VSb) = bwv (tabE L1b) :=
    w1_desc0 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 0#u64 (by simp)
  have h1 : bL.mem S1 (bwv L1b) = bwv (tabE L2b) :=
    w1_desc1 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P 0#u64 (by simp)
  have h2 : bL.mem S1 (wa (bwv L2b) 16#u64) = bwv (tabE L3b) := by
    rw [w1_desc2 P _ (by simp)]
    rfl
  have t0 := boot_is_table (e := bwv (tabE L1b)) (sh := 39#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have t1 := boot_is_table (e := bwv (tabE L2b)) (sh := 30#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have t2 := boot_is_table (e := bwv (tabE L3b)) (sh := 21#u64) (by unfold vspace.PAGE_BITS; decide) rfl
  have p0 : vspace.table_of (bwv (tabE L1b)) = ok (bwv L1b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE1]
  have p1 : vspace.table_of (bwv (tabE L2b)) = ok (bwv L2b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE2]
  have p2 : vspace.table_of (bwv (tabE L3b)) = ok (bwv L3b) := by
    simp only [vspace.table_of, layout.pptr, lift, bind_ok, tabE3]
  have a0 : vspace.entry_addr (bwv VSb) 0#u64 39#u64 = ok (bwv VSb) :=
    boot_entry (index := 0#u64) rfl rfl
  have a1 : vspace.entry_addr (bwv L1b) 0#u64 30#u64 = ok (bwv L1b) :=
    boot_entry (index := 0#u64) rfl rfl
  have a0' : vspace.entry_addr (bwv VSb) (bwv 4194304) 39#u64 = ok (bwv VSb) :=
    boot_entry (index := 0#u64) rfl rfl
  have a1' : vspace.entry_addr (bwv L1b) (bwv 4194304) 30#u64 = ok (bwv L1b) :=
    boot_entry (index := 0#u64) rfl rfl
  have a2 : vspace.entry_addr (bwv L2b) (bwv 4194304) 21#u64 = ok (wa (bwv L2b) 16#u64) :=
    boot_entry (index := 2#u64) rfl rfl
  rcases hc with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases he with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;>
    try (exact ((by decide : _ ≠ _) hp).elim)
  all_goals rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl]
  · exact w1_loop_done (by decide) a0 h0 t0 p0
  · rw [w1_loop_continue (ptr := bwv L2b) (level := 0#u64) (level' := 1#u64)
      (by decide) a0 h0 t0 p0 (by decide) rfl]
    exact w1_loop_done (by decide) a1 h1 t1 p1
  · rw [w1_loop_continue (ptr := bwv L3b) (level := 0#u64) (level' := 1#u64)
      (by decide) a0' h0 t0 p0 (by decide) rfl]
    rw [show core.num.U64.wrapping_sub 39#u64 9#u64 = 30#u64 by rfl]
    rw [w1_loop_continue (ptr := bwv L3b) (level := 1#u64) (level' := 2#u64)
      (by decide) a1' h1 t1 p1 (by decide) rfl]
    exact w1_loop_done (by decide) a2 h2 t2 p2

/-- At the user boot witness each mapped PageTable agrees with the unique active walk. -/
theorem w1_ptFndAll (Lv Re bits : U64 → Nat) (hlv : ∀ t ∈ w1Tb, Lv t = w1Lv t) (n : U64) :
    PtFndAll bst OS1 Set.univ Lv Re bits n S1 := by
  intro x hx ptr a va hcap
  have hc := w1_pt_cap P hx hcap
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · intro pool hp o ho h8 hn
    rw [w1_active_root P hp ho hn]
    have hne : bwv VSb ≠ ptr := by
      rcases hc.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    exact ⟨fun _ => hne, fun h => (h rfl).elim⟩
  · rintro b ⟨p, o, h, -⟩
    exact (w1_noStage2 P Re bits h).elim
  · rintro b ⟨p, o, h, hl, ho, _, rfl, h3, et⟩
    have he := w1_edge P hlv (w1_reach P hlv h) hl ho h3
    rw [et] at he
    refine ⟨bwv VSb, bwv VSb, vspace.TOP_LEVEL_SHIFT, 0#u64, ?_, by decide, Or.inr ⟨by decide, rfl, rfl, rfl⟩,
      w1_walk P hc he⟩
    rw [hc.1]
    exact w1_find P

/-- **`VsLk` at `w1`** (module docstring; no kernel table, no Stage-2 object). -/
theorem w1_vsLk (Re bits : U64 → Nat) :
    VsLk bst (w1H kb ib nc) OS1 Set.univ w1Tb ∅ ∅ w1Lv Re bits S1 where
  bk1 t hr ht _ := w1_backed P ht
  bk2 t _ ht := absurd ht (by simp)
  kt t ht := absurd ht (by simp)
  ex x hx _ _ p n hu := absurd hu ((w1_capV P hx).1 p n)
  zr x hx p n hu := absurd hu ((w1_capV P hx).1 p n)
  vh := ⟨fun x hx p n hu => absurd hu ((w1_capV P hx).1 p n), fun t _ ht _ => Or.inl (w1Tb_h ht),
    fun t _ ht => absurd ht (by simp)⟩

/-- **`VsLk` at `w1` with the kernel table `kt`** (module docstring). -/
theorem w1K_vsLk (Re bits : U64 → Nat) :
    VsLk bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 Set.univ (insert (bwv KTb) w1Tb) ∅ {bwv KTb}
      (Function.update w1Lv (bwv KTb) 1) Re bits S1 where
  bk1 t hr ht hk := by
    rcases ht with rfl | ht
    · exact absurd rfl hk
    · exact w1_backed P ht
  bk2 t _ ht := absurd ht (by simp)
  kt t ht y hy hn := by
    have := (w1_capV P hy).2 t hn
    rw [Set.mem_singleton_iff.1 ht] at this
    rcases this with e | e | e | e | e <;> rw [vKT] at e <;> norm_num at e
  ex x hx _ _ p n hu := absurd hu ((w1_capV P hx).1 p n)
  zr x hx p n hu := absurd hu ((w1_capV P hx).1 p n)
  vh := ⟨fun x hx p n hu => absurd hu ((w1_capV P hx).1 p n), fun t _ ht hk => by
      rcases ht with rfl | ht
      · exact absurd rfl hk
      · exact Or.inl ((Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) hk).trans (w1Tb_h ht)),
    fun t _ ht => absurd ht (by simp)⟩

/-- The user boot witness satisfies R2, including its capless kernel TTBR1 table. -/
theorem w1K_s1aR2Core (Re bits : U64 → Nat) (n : U64) :
    S1aR2Core bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 Set.univ (insert (bwv KTb) w1Tb) ∅ ∅ {bwv KTb}
      (Function.update w1Lv (bwv KTb) 1) Re bits n S1 := by
  have hl p (hp : p ∈ w1Tb) : Function.update w1Lv (bwv KTb) 1 p = w1Lv p := by
    refine Function.update_of_ne (fun e => ?_) _ _
    rw [e] at hp
    rcases hp with e | e | e | e <;> rw [vKT] at e <;> norm_num at e
  refine ⟨w1K_vsLk P Re bits, w1_ptFndAll P _ Re bits hl n, w1_rootAgreement P, (w1K_vs P).1.toR, ?_,
    fun _ h => (Set.notMem_empty _ h).elim⟩
  refine ⟨fun pool hp o ho h8 hn => ?_, fun _ h => (Set.notMem_empty _ h).elim,
    fun _ h => (Set.notMem_empty _ h).elim⟩
  rw [w1_active_root P hp ho hn]
  exact Or.inl ⟨rfl, Set.notMem_empty _⟩

/-- The kernel table in the w1 B2 witness shares the same PageTable and Ept placement. -/
theorem w1K_tableObjects (Pt : Set U64) :
    PtObjects bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 S1 ∧
    EptPlaced bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 Pt S1 := by
  constructor
  · intro y hy t m a v cap
    have orig := w1_ptObjects P y hy t m a v cap
    by_cases member : t ∈ ({bwv KTb} : Set U64)
    · exact KtH.kt _ member
    · exact (Heap.add_of_not (kd := .other 12) member).trans orig
  · intro y hy t l m a v cap
    have none := w1_eptPlaced P ∅ y hy t l m a v cap
    exact (Set.notMem_empty _ (none.2 ⟨t, Set.mem_singleton t, Or.inl rfl⟩)).elim

theorem w1K_hvObjects : HvObjects bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 S1 :=
  fun _ hx p m a cap => ((w1_ptCapK P hx).2 p m a cap).elim

omit P in
theorem capOf_poolExact (i : Nat) {p base : U64} :
    capOf nc i = .AsidPool p base → p = bwv PLb ∧ base = 0#u64 := by
  capsplit (intro e; cases e <;> exact ⟨rfl, rfl⟩)

theorem w1_poolExact {x p base : U64} (hx : x ∈ OS1)
    (cap : capA bst S1 x = .AsidPool p base) : p = bwv PLb ∧ base = 0#u64 := by
  rcases w1_capS P hx with e | ⟨i, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at cap
  · cases cap
  · exact capOf_poolExact i cap
  · exact capOf_poolExact 2 cap
  · exact capOf_poolExact 3 cap
  · cases cap
  · cases cap

omit P in
theorem capOf_nativeExact (i : Nat) {p a : U64} {m : Bool} :
    capOf nc i = .Pml4 p m a → p = bwv VSb ∧ m = true ∧ a = 1#u64 := by
  capsplit (intro e; cases e <;> exact ⟨rfl, rfl, rfl⟩)

theorem w1_nativeExact {x p a : U64} {m : Bool} (hx : x ∈ OS1)
    (cap : capA bst S1 x = .Pml4 p m a) : p = bwv VSb ∧ m = true ∧ a = 1#u64 := by
  rcases w1_capS P hx with e | ⟨i, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at cap
  · cases cap
  · exact capOf_nativeExact i cap
  · exact capOf_nativeExact 2 cap
  · exact capOf_nativeExact 3 cap
  · cases cap
  · cases cap

omit P in
def W1TableRef (key : Nat × U64) (ref : Option (U64 × U64)) : Prop :=
  (key = (1, bwv VSb) ∨ key = (0, bwv L1b) ∨ key = (0, bwv L2b)) ∧ ref = some (1#u64, 0#u64) ∨
    key = (0, bwv L3b) ∧ ref = some (1#u64, bwv 4194304)

omit P in
theorem capOf_tableRef (i : Nat) (k : Nat × U64)
    (key : s1aTableKey (capOf nc i) = some k) : W1TableRef k (s1aTableRef (capOf nc i)) := by
  revert key
  capsplit (intro e; simp [fixC, tailC, frC, s1aTableKey] at e <;>
    (rw [← e]; first
      | exact Or.inl ⟨Or.inl rfl, rfl⟩
      | exact Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩
      | exact Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩))

theorem w1_tableRef {x : U64} (hx : x ∈ OS1) {k : Nat × U64}
    (key : s1aTableKey (capA bst S1 x) = some k) : W1TableRef k (s1aTableRef (capA bst S1 x)) := by
  rcases w1_capS P hx with e | ⟨i, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at key ⊢
  · cases key
  · exact capOf_tableRef i k key
  · exact capOf_tableRef 2 k key
  · exact capOf_tableRef 3 k key
  · cases key
  · cases key

theorem w1_asidIndex {i p : U64} (bound : i.val < 128) (nz : p ≠ 0#u64)
    (eq : bL.mem S1 (wa kb (AtOff i)) = p) : i = 0#u64 ∧ p = bwv PLb := by
  rw [w1_asid_word P i bound] at eq
  by_cases zero : i.val = 0
  · rw [if_pos zero] at eq
    exact ⟨UScalar.eq_of_val_eq zero, eq.symm⟩
  · exact (nz (eq.symm.trans (if_neg zero))).elim

theorem w1_entryExact {a raw : U64} (h : ActiveAsidRoot bst Set.univ S1 a raw) :
    a = 1#u64 ∧ raw = bwv VSb := by
  obtain ⟨x, hx, root⟩ := (w1_rootAgreement P).backed a raw h
  have id := w1_root_asid P hx root
  obtain ⟨_, o, _, ho, _, _, pool, active, _, word, nz⟩ := h
  exact ⟨id, word.symm.trans (w1_active_root P active ho (fun e => nz (word.symm.trans e)))⟩

omit P in
def W1Path (shift vaBase : Nat) (ptr : U64) : Prop :=
  (shift = 39 ∧ vaBase = 0 ∧ ptr = bwv VSb) ∨
    (shift = 30 ∧ vaBase = 0 ∧ ptr = bwv L1b) ∨
    (shift = 21 ∧ vaBase = 0 ∧ ptr = bwv L2b) ∨
    (shift = 12 ∧ vaBase = 4194304 ∧ ptr = bwv L3b)

theorem w1_path {tag a t n : U64} {shift vaBase : Nat} (path : S1aPath bst Set.univ n S1 tag a shift vaBase t) :
    tag = 0#u64 ∧ a = 1#u64 ∧ W1Path shift vaBase t := by
  induction path with
  | native entry _ =>
    obtain ⟨a, raw⟩ := w1_entryExact P entry
    exact ⟨rfl, a, Or.inl ⟨rfl, rfl, raw⟩⟩
  | high entry tag _ =>
    rw [(w1_entryExact P entry).2] at tag
    exact ((by decide : (bwv VSb &&& 3#u64) ≠ 2#u64) tag).elim
  | stage2 entry tag =>
    rw [(w1_entryExact P entry).2] at tag
    exact ((by decide : (bwv VSb &&& 3#u64) ≠ 1#u64) tag).elim
  | @child tag a t o shift vaBase _ level width _ _ descriptor ih =>
    obtain ⟨rfl, rfl, old⟩ := ih
    rcases old with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have ho : o.val < 4096 := by
        simp [s1aTableWidth, s1aTopShift] at width
        omega
      change (bL.mem S1 (wa (bwv VSb) o) &&& 3#u64) = 3#u64 at descriptor
      rw [w1_desc0 P o ho] at descriptor ⊢
      by_cases e : o.val = 0
      · rw [if_pos e, tabE1, e]
        exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · rw [if_neg e] at descriptor
        exact (and3z descriptor).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      change (bL.mem S1 (wa (bwv L1b) o) &&& 3#u64) = 3#u64 at descriptor
      rw [w1_desc1 P o ho] at descriptor ⊢
      by_cases e : o.val = 0
      · rw [if_pos e, tabE2, e]
        exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · rw [if_neg e] at descriptor
        exact (and3z descriptor).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      change (bL.mem S1 (wa (bwv L2b) o) &&& 3#u64) = 3#u64 at descriptor
      rw [w1_desc2 P o ho] at descriptor ⊢
      by_cases e : o.val = 16
      · rw [if_pos e, tabE3, e]
        exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      · rw [if_neg e] at descriptor
        exact (and3z descriptor).elim
    · omega

theorem w1_leafWord {o : U64} (ho : o.val < 4096) (h8 : o.val % 8 = 0 := by omega) :
    bL.mem S1 (wa (bwv L3b) o) = l3W o.val := by
  have addr := pgv vL3 (by norm_num) ho
  have hal : Aligned (wa (bwv L3b) o) := by show (wa (bwv L3b) o).val % 8 = 0; rw [addr]; omega
  rw [show bL.mem S1 (wa (bwv L3b) o) = w1M kb ib nc r now mt sl uw (wa (bwv L3b) o) from w1S_m hal]
  rw [w1M_root P (o := 421888 + o.val) (by omega) (addr.trans (by omega))]
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem w1_frameLeaf (j : Nat) (bound : j < 35) :
    let p := s1aLeafTarget (l3W (8 * j)) 12
    ∃ x ∈ OS1, capA bst S1 x = .Frame p .Small 3#u64 false true false 1#u64
      (bwv (4194304 + j * 4096)) ∧ p ≠ bwv KTb := by
  have ncBound := P.w0.nc128
  have slot i (hi : i < 8192) := w1_slotCap (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hi
  have atFixed i (hi : i < 16) :
      ∃ x ∈ OS1, capA bst S1 x = (fixC i).1 := by
    obtain ⟨hx, hc⟩ := slot i (by omega)
    exact ⟨_, hx, hc.trans (capOf_lo hi)⟩
  have atTail k (hk : k < 37) :
      ∃ x ∈ OS1, capA bst S1 x = (tailC k).1 := by
    obtain ⟨hx, hc⟩ := slot (16 + nc + k) (by omega)
    exact ⟨_, hx, hc.trans (capOf_tail k)⟩
  have emit {i} (haveCap : ∃ x ∈ OS1, capA bst S1 x = i)
      (eq : i = .Frame (s1aLeafTarget (l3W (8 * j)) 12) .Small 3#u64 false true false 1#u64
        (bwv (4194304 + j * 4096))) (off : s1aLeafTarget (l3W (8 * j)) 12 ≠ bwv KTb) :
      ∃ x ∈ OS1, capA bst S1 x = .Frame (s1aLeafTarget (l3W (8 * j)) 12) .Small 3#u64 false true false 1#u64
        (bwv (4194304 + j * 4096)) ∧ s1aLeafTarget (l3W (8 * j)) 12 ≠ bwv KTb := by
    obtain ⟨x, hx, cap⟩ := haveCap
    exact ⟨x, hx, cap.trans eq, off⟩
  unfold s1aLeafTarget vspace.ADDR_MASK layout.PPTR_BASE at emit ⊢
  cases j with
  | zero => exact emit (atTail 35 (by decide)) (by rfl) (by decide)
  | succ j =>
    cases j with
    | zero => exact emit (atFixed 10 (by decide)) (by rfl) (by decide)
    | succ j =>
      cases j with
      | zero => exact emit (atFixed 9 (by decide)) (by rfl) (by decide)
      | succ j =>
        have hj : j < 32 := by omega
        apply emit (atTail (3 + j) (by omega))
        · interval_cases j <;> rfl
        · interval_cases j <;> decide


set_option maxHeartbeats 4000000 in
theorem w1_pathBacking (n : U64) (Re bits : U64 → Nat) :
    S1aPathBacking bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 Set.univ (insert (bwv KTb) w1Tb) ∅
      (Function.update w1Lv (bwv KTb) 1) Re bits n S1 where
  tables tag a sh va t path := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Or.inr (Or.inl vVS), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl vL1)), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl vL2))), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr vL3))), by decide⟩
  children tag a sh va t path child := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [s1aTopShift] at child
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 0) (by have := P.w0.nc128; omega)
      exact ⟨_, member, 0#u64, cap.trans (capOf_tail 0), rfl⟩
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 1) (by have := P.w0.nc128; omega)
      exact ⟨_, member, 0#u64, cap.trans (capOf_tail 1), rfl⟩
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 2) (by have := P.w0.nc128; omega)
      exact ⟨_, member, bwv 4194304, cap.trans (capOf_tail 2), rfl⟩
  leaves tag a sh vaBase t path o width al range valid := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have ho : o.val < 4096 := by simp [s1aTableWidth, s1aTopShift] at width; omega
      rw [w1_desc0 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L1b)) 39) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 39) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      rw [w1_desc1 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L2b)) 30) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 30) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      rw [w1_desc2 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L3b)) 21) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 21) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      have word := w1_leafWord (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ho
      have small : o.val < 280 := by
        by_contra long
        have edge : 280 ≤ o.val := Nat.le_of_not_gt long
        have empty : l3W o.val = 0#u64 := by
          unfold l3W
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [word, empty] at valid
        exact (by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 12) valid
      let j := o.val / 8
      have val : o.val = 8 * j := by dsimp [j]; omega
      have bound : j < 35 := by omega
      have equal : bL.mem S1 (wa (bwv L3b) o) = l3W (8 * j) := by rw [word, val]
      simp only [equal]
      obtain ⟨x, hx, cap, off⟩ :=
        w1_frameLeaf (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P j bound
      have addr : s1aCapAddress 0#u64 n (bwv (4194304 + j * 4096)) =
          4194304 + o.val / 8 * 2 ^ 12 := by
        unfold s1aCapAddress
        rw [if_neg (by decide), wv (by omega : 4194304 + j * 4096 < 2 ^ 64)]
        rfl
      refine ⟨x, hx, .Small, 3#u64, false, _, rfl, cap, addr, Or.inr ⟨_, 12, ?_, le_rfl, le_rfl⟩⟩
      have old := w1_frameObj P hx cap (bits := 12#u64) (by rfl)
      exact (Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12)
        (fun h => off (Set.mem_singleton_iff.1 h))).trans old

/-- Boot's native root has a single lower-half edge and no extended root caps. -/
theorem w1_rootSlots (Kt : Set U64) (n : U64) : S1aRootSlots bst OS1 Kt n S1 := by
  constructor
  · intro x hx p m a cap o ho _
    obtain ⟨rfl, _, _⟩ := w1_nativeExact P hx cap
    rw [w1_desc0 P o ho.2, ite_eq_right (by omega : o.val ≠ 0)]
  · intro x hx p m a v cap
    have absent := w1_eptPlaced P ∅ x hx p 0#u64 m a v cap
    exact (Set.notMem_empty _ (absent.2 ⟨p, Set.mem_singleton p, Or.inl rfl⟩)).elim
  · intro x hx p m a cap
    exact ((w1_ptCapK P hx).2 p m a cap).elim
  · intro x hx p m a cap
    exact ((w1_ptCapK P hx).2 p m a cap).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The complete R2 contract and kernel-table separation at the user boot state. -/
theorem w1K_s1aR2 (Re bits : U64 → Nat) (n : U64) :
    S1aR2 bst (KtH (w1H kb ib nc) {bwv KTb}) OS1 (w1Pt ∪ {bwv KTb}) Set.univ
      (insert (bwv KTb) w1Tb) ∅ ∅ {bwv KTb} (Function.update w1Lv (bwv KTb) 1) Re bits n S1 ∧
      S1aKtUt bst OS1 {bwv KTb} S1 := by
  refine ⟨?_, (w1K_out P).s1aKtUt⟩
  have highAbsent : ∀ x ∈ OS1, ∀ p m a, capA bst S1 x ≠ .HighVSpace p m a :=
    fun _ hx p m a eq => (w1_ptCapK P hx).2 p m a eq
  have highEmpty : HvRt bst OS1 S1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨x, hx, m, a, eq⟩
    exact highAbsent x hx p m a eq
  have poolPlace : bwv PLb ∈ w1Pt ∪ ({bwv KTb} : Set U64) := Or.inl (Or.inr (Or.inl vPL))
  have poolExact : KtH (w1H kb ib nc) {bwv KTb} (bwv PLb) = some (.other 12) :=
    (Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12)
      (fun h => (by decide : bwv PLb ≠ bwv KTb) (Set.mem_singleton_iff.1 h))).trans (w1_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).obj
  have ⟨pt, ept⟩ := w1K_tableObjects (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    P (w1Pt ∪ {bwv KTb})
  refine ⟨w1K_s1aR2Core P Re bits n, ⟨fun p hp => ?_, (w1K_vs (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).2,
    ?_, HrOK.empty,
    ⟨by simp, by simp, by simp⟩⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, w1_pathBacking P n Re bits,
    ?_, (w1K_bundle (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).2.2.2.1.ph,
    pt, ?_, ept, w1K_hvObjects P, HiCap511.ofNoHv highAbsent, by simp,
    highEmpty.symm, ?_, ?_, ?_, w1_rootSlots P {bwv KTb} n⟩
  · rwa [w1_active_pool P hp]
  · rintro t ⟨p, hp, _⟩
    exact hp.elim
  · intro i bound p word nz
    obtain ⟨rfl, rfl⟩ := w1_asidIndex P bound nz word
    obtain ⟨member, cap⟩ := w1_slotCap P (i := 6) (by decide)
    exact ⟨trivial, poolPlace, poolExact, _, member, _, cap.trans (capOf_lo (by decide)), rfl⟩
  · intro x hx p base eq
    obtain ⟨rfl, rfl⟩ := w1_poolExact P hx eq
    refine ⟨0#u64, by decide, rfl, by decide, ?_⟩
    change bL.mem S1 (wa kb (AtOff 0#u64)) = bwv PLb
    rw [w1_asid_word P 0#u64 (by decide), ite_eq_left (show (0#u64 : U64).val = 0 from rfl)]
  · intro i j p hi hj nz left right
    exact (w1_asidIndex P hi nz left).1.trans (w1_asidIndex P hj nz right).1.symm
  · intro raw entry
    exact (by decide : 0#u64 ≠ 1#u64) (w1_entryExact P entry).1
  · intro x hx y hy key kx ky
    have left := w1_tableRef P hx kx
    have right := w1_tableRef P hy ky
    rcases left with ⟨kl, a⟩ | ⟨kl, a⟩ <;> rcases right with ⟨kr, b⟩ | ⟨kr, b⟩
    · exact a.trans b.symm
    · rcases kl with rfl | rfl | rfl <;> exact ((by decide : _ ≠ _) kr).elim
    · rcases kr with rfl | rfl | rfl <;> exact ((by decide : _ ≠ _) kl).elim
    · exact a.trans b.symm
  · intro x hx y hy k kx ky unm
    rcases w1_tableRef P hx kx with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [unm] at eq <;> cases eq
  · intro x hx p a eq
    exact (Bool.false_ne_true (w1_nativeExact P hx eq).2.1).elim
  · intro x hx p a eq
    exact (highAbsent x hx p false a eq).elim
  · intro x hx p m a v cap
    exact Or.inl ((w1_ptCapK P hx).1 p m a v cap)
  · intro x hx p m a cap
    obtain ⟨rfl, _, _⟩ := w1_nativeExact P hx cap
    exact ⟨(Heap.add_of_not (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12)
      (fun h => (by decide : bwv VSb ≠ bwv KTb) (Set.mem_singleton_iff.1 h))).trans (w1Tb_h (Or.inl vVS)),
      Or.inl (Or.inl vVS)⟩
  · rintro t ⟨p, hp, _⟩
    exact hp.elim
  · exact ⟨fun p hp => Or.inl hp, KtH.kt⟩
  · intro t ht _ o ho _ edge
    obtain rfl := Set.mem_singleton_iff.1 ht
    change (bL.mem S1 (wa (bwv KTb) o) &&& 3#u64) = 3#u64 at edge
    rw [w1M_kt P ho] at edge
    exact (and3z edge).elim


/-! ## R2 at the plain `w1` heap (`Kt = ∅`; the Stage-3 record's `w1` witness) -/

/-- `w1K_s1aR2Core` at the plain `w1` heap: no kernel table. -/
theorem w1_s1aR2Core (Re bits : U64 → Nat) (n : U64) :
    S1aR2Core bst (w1H kb ib nc) OS1 Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits n S1 := by
  refine ⟨w1_vsLk P Re bits, w1_ptFndAll P _ Re bits (fun _ _ => rfl) n, w1_rootAgreement P,
    (w1_column P Set.univ).1.2.2.2.2.1.toR, ?_,
    fun _ h => (Set.notMem_empty _ h).elim⟩
  refine ⟨fun pool hp o ho h8 hn => ?_, fun _ h => (Set.notMem_empty _ h).elim,
    fun _ h => (Set.notMem_empty _ h).elim⟩
  rw [w1_active_root P hp ho hn]
  exact Or.inl ⟨rfl, Set.notMem_empty _⟩

set_option maxHeartbeats 4000000 in
theorem w1_pathBackingPlain (n : U64) (Re bits : U64 → Nat) :
    S1aPathBacking bst (w1H kb ib nc) OS1 Set.univ w1Tb ∅
      w1Lv Re bits n S1 where
  tables tag a sh va t path := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Or.inl vVS, by decide⟩
    · exact ⟨Or.inr (Or.inl vL1), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inl vL2)), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr vL3)), by decide⟩
  children tag a sh va t path child := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [s1aTopShift] at child
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 0) (by have := P.w0.nc128; omega)
      exact ⟨_, member, 0#u64, cap.trans (capOf_tail 0), rfl⟩
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 1) (by have := P.w0.nc128; omega)
      exact ⟨_, member, 0#u64, cap.trans (capOf_tail 1), rfl⟩
    · obtain ⟨member, cap⟩ := w1_slotCap P (i := 16 + nc + 2) (by have := P.w0.nc128; omega)
      exact ⟨_, member, bwv 4194304, cap.trans (capOf_tail 2), rfl⟩
  leaves tag a sh vaBase t path o width al range valid := by
    obtain ⟨rfl, rfl, h⟩ := w1_path P path
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have ho : o.val < 4096 := by simp [s1aTableWidth, s1aTopShift] at width; omega
      rw [w1_desc0 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L1b)) 39) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 39) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      rw [w1_desc1 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L2b)) 30) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 30) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      rw [w1_desc2 P o ho] at valid
      split at valid
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid (bwv (tabE L3b)) 21) valid).elim
      · exact ((by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 21) valid).elim
    · have ho : o.val < 4096 := by simpa [s1aTableWidth, s1aTopShift] using width
      have word := w1_leafWord (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P ho
      have small : o.val < 280 := by
        by_contra long
        have edge : 280 ≤ o.val := Nat.le_of_not_gt long
        have empty : l3W o.val = 0#u64 := by
          unfold l3W
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [word, empty] at valid
        exact (by unfold s1aLeafValid; decide : ¬ s1aLeafValid 0#u64 12) valid
      let j := o.val / 8
      have val : o.val = 8 * j := by dsimp [j]; omega
      have bound : j < 35 := by omega
      have equal : bL.mem S1 (wa (bwv L3b) o) = l3W (8 * j) := by rw [word, val]
      simp only [equal]
      obtain ⟨x, hx, cap, -⟩ :=
        w1_frameLeaf (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P j bound
      have addr : s1aCapAddress 0#u64 n (bwv (4194304 + j * 4096)) =
          4194304 + o.val / 8 * 2 ^ 12 := by
        unfold s1aCapAddress
        rw [if_neg (by decide), wv (by omega : 4194304 + j * 4096 < 2 ^ 64)]
        rfl
      refine ⟨x, hx, .Small, 3#u64, false, _, rfl, cap, addr, Or.inr ⟨_, 12, ?_, le_rfl, le_rfl⟩⟩
      exact w1_frameObj P hx cap (bits := 12#u64) (by rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **R2 and the kernel-table separation at the plain `w1` heap**, over `w1Pt`. -/
theorem w1_s1aR2Plain (Re bits : U64 → Nat) (n : U64) :
    S1aR2 bst (w1H kb ib nc) OS1 w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv Re bits n S1 ∧
      S1aKtUt bst OS1 ∅ S1 := by
  refine ⟨?_, fun k hk => (Set.notMem_empty k hk).elim⟩
  have highAbsent : ∀ x ∈ OS1, ∀ p m a, capA bst S1 x ≠ .HighVSpace p m a :=
    fun _ hx p m a eq => (w1_ptCapK P hx).2 p m a eq
  have highEmpty : HvRt bst OS1 S1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨x, hx, m, a, eq⟩
    exact highAbsent x hx p m a eq
  have poolPlace : bwv PLb ∈ w1Pt := Or.inr (Or.inl vPL)
  have poolExact : w1H kb ib nc (bwv PLb) = some (.other 12) :=
    (w1_pool (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).obj
  have tbPt : w1Tb ⊆ w1Pt := by
    rintro p (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine ⟨w1_s1aR2Core P Re bits n, ⟨fun p hp => ?_, tbPt,
    ?_, HrOK.empty,
    ⟨by simp, by simp, by simp⟩⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, w1_pathBackingPlain P n Re bits,
    ?_, (w1_s1aPtCol (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).ph,
    w1_ptObjects (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, ?_,
    w1_eptPlaced (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P w1Pt, fun _ hx p m a cap => (highAbsent _ hx p m a cap).elim, HiCap511.ofNoHv highAbsent, by simp,
    highEmpty.symm, ?_, ?_, ?_, w1_rootSlots P ∅ n⟩
  · rwa [w1_active_pool P hp]
  · rintro t ⟨p, hp, _⟩
    exact hp.elim
  · intro i bound p word nz
    obtain ⟨rfl, rfl⟩ := w1_asidIndex P bound nz word
    obtain ⟨member, cap⟩ := w1_slotCap P (i := 6) (by decide)
    exact ⟨trivial, poolPlace, poolExact, _, member, _, cap.trans (capOf_lo (by decide)), rfl⟩
  · intro x hx p base eq
    obtain ⟨rfl, rfl⟩ := w1_poolExact P hx eq
    refine ⟨0#u64, by decide, rfl, by decide, ?_⟩
    change bL.mem S1 (wa kb (AtOff 0#u64)) = bwv PLb
    rw [w1_asid_word P 0#u64 (by decide), ite_eq_left (show (0#u64 : U64).val = 0 from rfl)]
  · intro i j p hi hj nz left right
    exact (w1_asidIndex P hi nz left).1.trans (w1_asidIndex P hj nz right).1.symm
  · intro raw entry
    exact (by decide : 0#u64 ≠ 1#u64) (w1_entryExact P entry).1
  · intro x hx y hy key kx ky
    have left := w1_tableRef P hx kx
    have right := w1_tableRef P hy ky
    rcases left with ⟨kl, a⟩ | ⟨kl, a⟩ <;> rcases right with ⟨kr, b⟩ | ⟨kr, b⟩
    · exact a.trans b.symm
    · rcases kl with rfl | rfl | rfl <;> exact ((by decide : _ ≠ _) kr).elim
    · rcases kr with rfl | rfl | rfl <;> exact ((by decide : _ ≠ _) kl).elim
    · exact a.trans b.symm
  · intro x hx y hy k kx ky unm
    rcases w1_tableRef P hx kx with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [unm] at eq <;> cases eq
  · intro x hx p a eq
    exact (Bool.false_ne_true (w1_nativeExact P hx eq).2.1).elim
  · intro x hx p a eq
    exact (highAbsent x hx p false a eq).elim
  · intro x hx p m a v cap
    exact (w1_ptCapK P hx).1 p m a v cap
  · intro x hx p m a cap
    obtain ⟨rfl, _, _⟩ := w1_nativeExact P hx cap
    exact ⟨w1Tb_h (Or.inl vVS), Or.inl vVS⟩
  · rintro t ⟨p, hp, _⟩
    exact hp.elim
  · exact ⟨Set.empty_subset _, fun t ht => (Set.notMem_empty t ht).elim⟩
  · exact fun t ht => (Set.notMem_empty t ht).elim


end w1

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
