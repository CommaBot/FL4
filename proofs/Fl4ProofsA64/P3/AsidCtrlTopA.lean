/-
P3 (aarch64, A64-P3 S3 gen 40, Architect 10:07Z Step 4): **Label 58 `ARMASIDControlMakePool`**
(`vspace.decode`'s `Cap::AsidControl` arm) on unified `ArchTopPostA`.

* **`decode_loop0_specA`**: `vspace.decode_loop0 st s 0#u64` scans the 128-entry ASID table
  (`atAF (L.ksb s) i`), returning either `128#u64` (full: `(dom (asidTable σ))ᶜ = ∅`) or the first
  free index `i < 128` (`BitVec.ofNat 7 i.val ∈ (dom (asidTable σ))ᶜ`).
* **`freeMemory_runA` / `retypeRegion_asidPoolA`**: deterministic spec outcomes of `deleteObjects`
  (via `doMachineOp (freeMemory ...)` + `detype`) and `retypeRegion ... .asidPoolObj` (updating
  `kheap (specPtr frame)` to an empty `ASIDPool`).
* **`makePool_perform_jA`**: the 5-step perform tail (`set_thread_state TS_RESTART`,
  `set_cap x (Untyped frame 12 4096 false)`, `clear_free frame 4096`, `cdt.insert (AsidPool frame base) x v`,
  `set_asid_table i frame`) refines `setThreadState .restart` + `performAsidControlInvocation (.makePool ...)`,
  preserving `JAtZAX` at `Z' = { Z with Pp := insert frame Z.Pp, G := G' }`, `TreeA` on `OS`, and `CarryA`,
  using `ObjAllocA.disjoint_of_drop` (every retained `JointObjectA Z H` misses `[frame, frame + 4096)`: `ObjAllocA` at the
  parent and the [J] dead-object drop `DeadDrop4KA`, Architect 21:51Z D1).
* **`decInv_asidControl_all_jA`**: full `Cap::AsidControl` top at `syscall.decode_invocation` against
  `fl4ArchDecodeInvocation` on `ArchTopPostA` (both `ARMASIDControlMakePool` and illegal labels).

Named premise (Architect 21:51Z D1, statement change): `hD` **[J] `DeadDrop4KA`** in `makePool_perform_jA` and
`decInv_asidControl_all_jA` (the dead objects of the childless parent untyped dropped, as spec `deleteObjects`;
producer the Untyped line's `UtDropA`), replacing `ObjNamedA.disjoint_of_childless`.
-/
import Fl4ProofsA64.P3.VsMakePoolA
import Fl4ProofsA64.P3.VsUniqGrowA
import Fl4ProofsA64.P3.FrReplyA
import Fl4ProofsA64.P3.NoChildA
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.CnodeDelStepA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.Stage3PoolJ5A

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## `vspace.decode_loop0` against `asidTable` -/

section loop0
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem decode_loop0_specA (s : S) :
    vspace.decode_loop0 st s 0#u64 ⦃ i =>
      i.val ≤ 128 ∧
      (∀ j : U64, j.val < i.val → L.mem s (atAF (L.ksb s) j) ≠ 0#u64) ∧
      (i.val < 128 → L.mem s (atAF (L.ksb s) i) = 0#u64) ⦄ := by
  unfold vspace.decode_loop0
  apply loop.spec_decr_nat (measure := fun i : U64 => 128 - i.val)
    (inv := fun i : U64 => i.val ≤ 128 ∧ ∀ j : U64, j.val < i.val → L.mem s (atAF (L.ksb s) j) ≠ 0#u64)
  · rintro i ⟨hi, hall⟩
    unfold vspace.decode_loop0.body vspace.N_ASID_POOLS
    have h128 : (1#u64 <<< fl4_abi.consts.bits.NUM_ASID_POOLS : Result U64) = ok 128#u64 := by
      apply eq_of_spec_fd; unfold fl4_abi.consts.bits.NUM_ASID_POOLS; step*
    rw [h128, bind_ok]
    by_cases hlt : i < 128#u64
    · rw [if_pos hlt]
      have hiLt : i.val < 128 := hlt
      have hat : vspace.asid_table st s i = ok (L.mem s (atAF (L.ksb s) i)) := by
        rw [asid_table_eq]
        have hiand : i &&& 127#u64 = i := UScalar.eq_of_val_eq (by
          rw [UScalar.val_and, show (127#u64 : U64).val = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            Nat.mod_eq_of_lt (by omega)])
        rw [hiand]
      rw [hat, bind_ok]
      by_cases hne : (L.mem s (atAF (L.ksb s) i) != 0#u64) = true
      · rw [if_pos hne]
        have hne' : L.mem s (atAF (L.ksb s) i) ≠ 0#u64 := bne_iff_ne.1 hne
        have hinc : (i + 1#u64) ⦃ i1 => i1.val = i.val + 1 ⦄ := by step as ⟨i1, hi1⟩; omega
        obtain ⟨i1, hi1Ok, hi1Val⟩ := spec_ex_fd hinc
        rw [hi1Ok, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
        by_cases hji : j.val < i.val
        · exact hall j hji
        · have : j = i := UScalar.eq_of_val_eq (by omega)
          subst this; exact hne'
      · rw [if_neg hne, WP.spec_ok]
        have hz : L.mem s (atAF (L.ksb s) i) = 0#u64 := by
          by_contra h; exact hne (bne_iff_ne.2 h)
        exact ⟨hi, hall, fun _ => hz⟩
    · rw [if_neg hlt, WP.spec_ok]
      have hge : 128 ≤ i.val := by
        have : ¬ (i.val < 128) := hlt; omega
      exact ⟨hi, hall, fun h => by omega⟩
  · exact ⟨by decide, fun j hj => by have : (0#u64 : U64).val = 0 := rfl; omega⟩

theorem asidTable_full_of_loop0A {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64}
    {s : S} {σ : Fl4SpecA64.State Unit}
    (hV : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hall : ∀ j : U64, j.val < 128 → L.mem s (atAF (L.ksb s) j) ≠ 0#u64) :
    (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ = ∅ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
  set j : U64 := ⟨BitVec.ofNat 64 x.toNat⟩
  have hjLt : j.val < 128 := by
    change (BitVec.ofNat 64 x.toNat).toNat < 128
    have hx : x.toNat < 2 ^ 7 := x.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hjEq : BitVec.ofNat 7 j.val = x := by
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ 7 := x.isLt
    have hbv : j.val = x.toNat := by
      change (BitVec.ofNat 64 x.toNat).toNat = x.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat, hbv, Nat.mod_eq_of_lt hx]
  have ht := hV.table j hjLt
  rw [hjEq] at ht
  have hne := hall j hjLt
  unfold Fl4SpecA64.dom Fl4SpecA64.asidTable
  change σ.archState.armAsidTable x ≠ none
  rw [ht]; unfold optPtrA; rw [if_neg hne]; intro h; cases h

theorem asidTable_free_of_loop0A {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64}
    {s : S} {σ : Fl4SpecA64.State Unit}
    (hV : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    {i : U64} (hi : i.val < 128) (hz : L.mem s (atAF (L.ksb s) i) = 0#u64) :
    BitVec.ofNat 7 i.val ∈ (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ := by
  simp only [Set.mem_compl_iff, Fl4SpecA64.dom, Fl4SpecA64.asidTable, Set.mem_setOf_eq, not_not]
  rw [hV.table i hi, hz]; rfl

end loop0

/-! ## Spec decode & perform helpers for `AsidControl` -/

section spec_helpers
open Fl4Spec Fl4SpecA64

theorem dec_asidCtrlA (calling : Bool) (lbl : U64) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (exs : List (Cap × CslotPtr)) (σ : State Unit) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (fl4LabelOf lbl.bv) args xSlot cte .asidControlCap exs).run σ =
      (NonDetE.liftME Fl4ArchInvocation.spec
        (decodeAsidControlInvocation (Z := Unit) (specLabelWord (fl4LabelOf lbl.bv)) args cte .asidControlCap exs)).run σ := by
  unfold fl4ArchDecodeInvocation archDecodeInvocation
  rfl

private theorem selectExt_runA (a : State DetExt → AsidHighIndex) (S : Set AsidHighIndex) (σ : State Unit) :
    (NonDetE.liftE (ε := SyscallError) (selectExt (Z := Unit) a S)).run σ =
      ({p | ∃ x ∈ S, p = (.ok x, σ)}, False) := by
  simp only [liftE_runD, selectExt, nd_bind_applyD, NonDet.get, NonDet.select, NonDet.assert,
    StateExt.selectSwitch, NonDet.pure, pure, Bool.false_eq_true, ↓reduceIte]
  apply Prod.ext
  · ext ⟨r, s'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, s1⟩, ⟨⟨_, s0⟩, h0, ⟨hx, ⟨hxs, hxe⟩, ⟨x1, ⟨_, hx1⟩, heq⟩⟩⟩, h2⟩
      cases h0; cases h2; cases hx1; cases heq
      exact ⟨hx.1, hxs, by simp [hxe]⟩
    · rintro ⟨x, hx, heq⟩; cases heq
      exact ⟨(x, σ), ⟨(σ, σ), rfl, ⟨(x, σ), ⟨hx, rfl⟩, ⟨((), σ), ⟨hx, rfl⟩, rfl⟩⟩⟩, rfl⟩
  · apply propext; simp only [iff_false, not_or, not_exists, not_and]
    refine ⟨⟨id, fun _ h0 => ?_⟩, fun _ _ => id⟩
    simp only [Set.mem_singleton_iff] at h0; subst h0
    refine ⟨id, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq] at hx
    refine ⟨by simp [hx.1], fun _ _ => id⟩

private theorem selectExt_bind_errA {α : Type} (a : State DetExt → AsidHighIndex) {S : Set AsidHighIndex}
    {x0 : AsidHighIndex} (hx0 : x0 ∈ S) {e : SyscallError} {σ : State Unit}
    {f : AsidHighIndex → SEMonad Unit α} (hf : ∀ x ∈ S, (f x).run σ = ({(.error e, σ)}, False)) :
    ((NonDetE.liftE (selectExt (Z := Unit) a S)) >>= f).run σ = ({(.error e, σ)}, False) := by
  rw [ExceptT.run_bind, nd_bind_applyD, selectExt_runA]
  apply Prod.ext
  · ext ⟨r, s'⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨v, s1⟩, ⟨x, hx, heq⟩, hr⟩
      cases heq; dsimp only at hr; rw [hf x hx] at hr; simpa using hr
    · rintro heq; cases heq
      exact ⟨(.ok x0, σ), ⟨x0, hx0, rfl⟩, by dsimp only; rw [hf x0 hx0]; exact Set.mem_singleton _⟩
  · apply propext; simp only [false_or, iff_false, not_exists, not_and]
    rintro ⟨v, s1⟩ ⟨x, hx, heq⟩
    cases heq; dsimp only; rw [hf x hx]; exact id

private theorem selectExt_bind_okA {α : Type} (a : State DetExt → AsidHighIndex) {S : Set AsidHighIndex}
    {x0 : AsidHighIndex} (hx0 : x0 ∈ S) {v : α} {σ : State Unit}
    {f : AsidHighIndex → SEMonad Unit α} (hf0 : (f x0).run σ = ({(.ok v, σ)}, False))
    (hfail : ∀ x ∈ S, ¬ ((f x).run σ).2) :
    (.ok v, σ) ∈ (((NonDetE.liftE (selectExt (Z := Unit) a S)) >>= f).run σ).1 ∧
      ¬ (((NonDetE.liftE (selectExt (Z := Unit) a S)) >>= f).run σ).2 := by
  rw [ExceptT.run_bind, nd_bind_applyD, selectExt_runA]
  refine ⟨⟨(.ok x0, σ), ⟨x0, hx0, rfl⟩, by dsimp only; rw [hf0]; exact Set.mem_singleton _⟩, ?_⟩
  simp only [false_or, not_exists, not_and]
  rintro ⟨r, s1⟩ ⟨x, hx, heq⟩
  cases heq; exact hfail x hx

private theorem spNoOv_fitA {p : U64} {n : Nat} (hn : n < 64) (h : SpNoOvA p n) : (specPtr p).toNat + 2 ^ n ≤ 2 ^ 64 := by
  unfold SpNoOvA at h
  have hk : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have h1 : (1 : Nat) ≤ 2 ^ n := Nat.one_le_two_pow
  have e1 : ((1 : BitVec 64) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt hk]
  have ha := (specPtr p).isLt
  generalize (1 : BitVec 64) <<< n = y at h e1
  by_contra hc
  have e2 : (specPtr p + y).toNat = (specPtr p).toNat + 2 ^ n - 2 ^ 64 := by
    rw [BitVec.toNat_add, e1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e3 : (specPtr p + y - 1).toNat = (specPtr p + y).toNat - 1 :=
    BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, e2]
      show 1 ≤ (specPtr p).toNat + 2 ^ n - 2 ^ 64
      omega)
  rw [BitVec.le_def, e3, e2] at h
  omega

private theorem foldl_upd_zeroA (L : List Int) (f : Int → Word8) (hf : ∀ i, f i = 0) (m : Word → Word8) (p a : Word) :
    (L.foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i) (f i)) m) a = m a ∨
      ((L.foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i) (f i)) m) a = 0 ∧
        ∃ i ∈ L, a = p + BitVec.ofInt 64 i) := by
  induction L generalizing m with
  | nil => exact Or.inl rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rcases ih (Function.update m (p + BitVec.ofInt 64 i) (f i)) with h | ⟨h, j, hj, e⟩
    · by_cases ha : a = p + BitVec.ofInt 64 i
      · right
        refine ⟨?_, i, List.mem_cons_self .., ha⟩
        rw [h, ha, Function.update_self, hf]
      · left
        rw [h, Function.update_of_ne ha]
    · exact Or.inr ⟨h, j, List.mem_cons_of_mem _ hj, e⟩

/-- `storeWord p 0` zeroes the eight bytes at `p` and keeps the others. -/
private theorem storeMem_zero_umA (um : Word → Word8) (p a : Word) :
    Fl4ProofsA64.P3.Endp.storeMem um p 0 a = um a ∨
      (Fl4ProofsA64.P3.Endp.storeMem um p 0 a = 0 ∧ ∃ y : Word, y.toNat < 8 ∧ a = p + y) := by
  have hf : ∀ i : Int, ((wordRsplit (0 : Word) : List Word8)).getD (7 - i.toNat) 0 = 0 := by
    intro i
    rw [Fl4ProofsA64.P3.Endp.wordRsplit_eq]
    generalize 7 - i.toNat = k
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
  unfold Fl4ProofsA64.P3.Endp.storeMem
  rcases foldl_upd_zeroA (intUpto 0 7)
    (fun i => ((wordRsplit (0 : Word) : List Word8)).getD (7 - i.toNat) 0) hf um p a with h | ⟨h, i, hi, e⟩
  · exact Or.inl h
  · right
    refine ⟨h, BitVec.ofInt 64 i, ?_, e⟩
    rw [Fl4ProofsA64.P3.Endp.intUpto_07] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mapMx_storeWord_exA (xs : List Word) (hal : ∀ p ∈ xs, p &&& mask 3 = 0) (ms : MachineState) :
    ∃ ms', ((), ms') ∈ (NonDet.mapMx (fun p => storeWord p 0) xs ms).1 ∧
      ∀ a, ms'.underlyingMemory a = ms.underlyingMemory a ∨
        (ms'.underlyingMemory a = 0 ∧ ∃ p ∈ xs, ∃ y : Word, y.toNat < 8 ∧ a = p + y) := by
  induction xs generalizing ms with
  | nil => exact ⟨ms, Set.mem_singleton _, fun a => Or.inl rfl⟩
  | cons p ps ih =>
    unfold NonDet.mapMx
    have hp : p &&& mask 3 = 0 := hal p (List.mem_cons_self ..)
    have hp' : p.toNat % 8 = 0 := by
      have h := congrArg BitVec.toNat hp
      rw [BitVec.toNat_and, show (mask 3 : BitVec 64).toNat = 7 from rfl,
        show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
      exact h
    have hms1 : ((), { ms with underlyingMemory := Fl4ProofsA64.P3.Endp.storeMem ms.underlyingMemory p 0 }) ∈
        (storeWord p 0 ms).1 := by
      rw [Fl4ProofsA64.P3.Endp.storeWord_eq ms p 0 hp']
      exact Set.mem_singleton _
    obtain ⟨ms2, hms2, hum⟩ := ih (fun q hq => hal q (List.mem_cons_of_mem p hq))
      { ms with underlyingMemory := Fl4ProofsA64.P3.Endp.storeMem ms.underlyingMemory p 0 }
    refine ⟨ms2, ⟨((), _), hms1, hms2⟩, fun a => ?_⟩
    rcases hum a with h | ⟨h, q, hq, y, hy, e⟩
    · rcases storeMem_zero_umA ms.underlyingMemory p a with h1 | ⟨h1, y, hy, e⟩
      · exact Or.inl (h.trans h1)
      · exact Or.inr ⟨h.trans h1, p, List.mem_cons_self .., y, hy, e⟩
    · exact Or.inr ⟨h, q, List.mem_cons_of_mem _ hq, y, hy, e⟩

private theorem uptoEnumRangeA (ptr : Word) (bits : Nat) (hfit : ptr.toNat + 2 ^ bits ≤ 2 ^ 64) (hb64 : bits < 64)
    (h8 : 2 ^ bits % 8 = 0) {p : Word}
    (hp : p ∈ uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1)) {y : Word} (hy : y.toNat < 8) :
    ptr ≤ p + y ∧ p + y ≤ ptr + 2 ^ bits - 1 := by
  unfold uptoEnumStep at hp
  split_ifs at hp with hlt
  · cases hp
  · rw [List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hws : BitVec.ofNat 64 wordSize = 8#64 := by decide
    have hsub : ptr + 8#64 - ptr = 8#64 := by bv_omega
    have hN : ptr + 2 ^ bits - 1 - ptr = 2 ^ bits - 1 := by bv_omega
    rw [hws, hsub, hN] at hx
    rw [hws, hsub]
    unfold uptoEnum at hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range'_1] at hk
    have hP : (2 ^ bits : BitVec 64).toNat = 2 ^ bits := by
      rw [BitVec.toNat_pow, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb64)]
    have h1 : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
    have hP1 : (2 ^ bits - 1 : BitVec 64).toNat = 2 ^ bits - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hP]; exact h1), hP]; rfl
    have hD : ((2 ^ bits - 1 : BitVec 64) / 8#64).toNat = (2 ^ bits - 1) / 8 := by
      rw [BitVec.toNat_udiv, hP1]; rfl
    rw [hD] at hk
    have hpl := ptr.isLt
    have hyl := y.isLt
    have hk' : k ≤ (2 ^ bits - 1) / 8 := by
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
    have hkl : k < 2 ^ 64 := by omega
    have e1 : (BitVec.ofNat 64 k * 8#64).toNat = 8 * k := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkl, show (8#64).toNat = 8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have e2 : (ptr + BitVec.ofNat 64 k * 8#64).toNat = ptr.toNat + 8 * k := by
      rw [BitVec.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]
    have e3 : (ptr + BitVec.ofNat 64 k * 8#64 + y).toNat = ptr.toNat + 8 * k + y.toNat := by
      rw [BitVec.toNat_add, e2, Nat.mod_eq_of_lt (by omega)]
    have e4 : (ptr + 2 ^ bits - 1).toNat = ptr.toNat + 2 ^ bits - 1 := by
      have e : ptr + 2 ^ bits - 1 = ptr + (2 ^ bits - 1) := by bv_omega
      rw [e, BitVec.toNat_add, hP1, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.le_def, BitVec.le_def, e3, e4]
    omega

private theorem deleteObjects_exA (ptr : Word) (bits : Nat) (hal : ptr.toNat % 8 = 0)
    (hfit : ptr.toNat + 2 ^ bits ≤ 2 ^ 64) (hb64 : bits < 64) (h8 : 2 ^ bits % 8 = 0) (σ : State Unit) :
    ∃ ms', ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} { σ with machineState := ms' }) ∈
      (deleteObjects (Z := Unit) ptr bits σ).1 ∧
      ∀ a, ms'.underlyingMemory a = σ.machineState.underlyingMemory a ∨
        (ms'.underlyingMemory a = 0 ∧ ptr ≤ a ∧ a ≤ ptr + 2 ^ bits - 1) := by
  have hall : ∀ p ∈ uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + 2 ^ bits - 1), p &&& mask 3 = 0 := by
    intro p hp
    unfold uptoEnumStep at hp
    split_ifs at hp with hlt
    · cases hp
    · rw [List.mem_map] at hp
      obtain ⟨x, _, rfl⟩ := hp
      have hws : BitVec.ofNat 64 wordSize = 8#64 := by decide
      have hm3 : (mask 3 : BitVec 64) = 7#64 := by decide
      rw [hws, hm3]
      have hsub : ptr + 8#64 - ptr = 8#64 := by bv_omega
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 3,
        BitVec.toNat_add, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
        show (0 : BitVec 64).toNat = 0 from rfl]
      omega
  obtain ⟨ms', hms', hum⟩ := mapMx_storeWord_exA _ hall σ.machineState
  refine ⟨ms', ?_, fun a => ?_⟩
  · unfold deleteObjects doMachineOp freeMemory
    refine ⟨((), { σ with machineState := ms' }), ?_, Set.mem_singleton _⟩
    refine ⟨(σ.machineState, σ), Set.mem_singleton _, ?_⟩
    refine ⟨(((), ms'), σ), ⟨hms', rfl⟩, ?_⟩
    exact ⟨((), { σ with machineState := ms' }), Set.mem_singleton _, Set.mem_singleton _⟩
  · rcases hum a with h | ⟨h, q, hq, y, hy, e⟩
    · exact Or.inl h
    · obtain ⟨r1, r2⟩ := uptoEnumRangeA ptr bits hfit hb64 h8 hq hy
      subst e
      exact Or.inr ⟨h, r1, r2⟩

private theorem retypeRegion_asidPool_memA (ptr : ObjRef) (σ : State Unit) :
    ([ptr], { σ with kheap := Function.update σ.kheap ptr (some (.archObj (.asidPool fun _ => none))) }) ∈
      (retypeRegion (Z := Unit) ptr 1 0 (.archObject .asidPoolObj) false σ).1 := by
  unfold retypeRegion
  have hne : (ApiObjectType.archObject .asidPoolObj ≠ .untyped) := by intro h; cases h
  have hptrs : ((List.range 1).map fun p => ptrAdd ptr (p * 2 ^ objBitsApi (.archObject .asidPoolObj) 0)) = [ptr] := by
    simp [ptrAdd]
  refine ⟨(2 ^ objBitsApi (.archObject .asidPoolObj) 0, σ), Set.mem_singleton _, ?_⟩
  refine ⟨([ptr], σ), by rw [hptrs]; exact Set.mem_singleton _, ?_⟩
  refine ⟨((), { σ with kheap := Function.update σ.kheap ptr (some (.archObj (.asidPool fun _ => none))) }), ?_,
    Set.mem_singleton _⟩
  unfold NonDet.when; simp only [hne, ↓reduceIte]
  refine ⟨(σ.kheap, σ), Set.mem_singleton _, ?_⟩
  refine ⟨(σ.curDomain, σ), Set.mem_singleton _, ?_⟩
  refine ⟨(Function.update σ.kheap ptr (some (.archObj (.asidPool fun _ => none))), σ),
    by simp [defaultObject, defaultArchObject], Set.mem_singleton _⟩

theorem asid_high_low_of_shl9A {i base : U64} (hi : i.val < 128) (hb : base.val = i.val * 512) :
    asidLowBitsOf (asidOfA base) = 0 ∧
    asidHighBitsOf (asidOfA base) = BitVec.ofNat 7 i.val ∧
    ((ucast asidRepLen (BitVec.ofNat 7 i.val) : Asid) <<< asidLowBits) = asidOfA base := by
  have hbLt : base.val < 2 ^ 16 := by omega
  have hbv : (asidOfA base).toNat = i.val * 512 := by
    unfold asidOfA
    have h16 : (asidRepLen : Nat) = 16 := rfl
    rw [BitVec.toNat_ofNat, hb, h16, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold asidLowBitsOf asidLowLen
    rw [BitVec.toNat_setWidth, hbv, show (0 : BitVec 9).toNat = 0 from rfl]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold asidHighBitsOf asidLowBits
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hbv, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, show 2 ^ 9 = 512 by decide,
      Nat.mul_div_cancel _ (by omega : 0 < 512), Nat.mod_eq_of_lt (by omega)]
  · apply BitVec.eq_of_toNat_eq
    unfold ucast asidRepLen asidLen asidLowBits asidLowLen
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbv,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, show 2 ^ 9 = 512 by decide, Nat.mod_eq_of_lt (by omega)]

private theorem run_ensureNoChildrenA {sl : CslotPtr} {σ : State Unit} :
    (ensureNoChildren (Z := Unit) sl).run σ =
      if ∃ c, σ.cdt c = some sl then ({(.error .revokeFirst, σ)}, False) else ({(.ok (), σ)}, False) := by
  unfold ensureNoChildren NonDetE.whenE
  rw [run_bind_okD (run_liftE_stD (m := NonDet.gets _) rfl)]
  by_cases h : ∃ c, σ.cdt c = some sl
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

end spec_helpers

/-! ## Disjointness of a childless 12-bit untyped frame from `JointObjectA` and `FootNA` -/

section frame_disj
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem not_mem_detype_of_disjA {frame p : U64} {bytes : Nat} (hb : 0 < bytes)
    (hal : frame.val % 4096 = 0) (hfit : frame.val + 4096 ≤ 2 ^ 64)
    (hd : p.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ p.val) :
    specPtr p ∉ ({x : Fl4SpecA64.ObjRef | specPtr frame ≤ x ∧ x ≤ specPtr frame + 2 ^ 12 - 1} : Set Fl4SpecA64.ObjRef) := by
  rintro ⟨h1, h2⟩
  have h1' : (specPtr frame).toNat ≤ (specPtr p).toNat := BitVec.le_def.1 h1
  have h2' : (specPtr p).toNat ≤ (specPtr frame + 2 ^ 12 - 1).toNat := BitVec.le_def.1 h2
  have hspAl : (specPtr frame).toNat % 4096 = 0 := by
    have := specPtr_mod frame (n := 12) (by omega)
    simpa [show 2 ^ 12 = 4096 by decide, hal] using this
  have hspFit : (specPtr frame).toNat + 4096 ≤ 2 ^ 64 := by
    have hlt := (specPtr frame).isLt
    omega
  have htop : (specPtr frame + 2 ^ 12 - 1).toNat = (specPtr frame).toNat + 4095 := by
    have hbv : specPtr frame + 2 ^ 12 - 1 = specPtr frame + 4095#64 := by
      rw [show (2 ^ 12 : BitVec 64) = 4096#64 by decide]; bv_omega
    rw [hbv, BitVec.toNat_add, show (4095#64 : BitVec 64).toNat = 4095 from rfl, Nat.mod_eq_of_lt (by omega)]
  set k : Nat := (specPtr p).toNat - (specPtr frame).toNat
  have hkLt : k < 4096 := by omega
  have hpk : specPtr p = specPtr frame + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hpEq : p = wa frame ⟨BitVec.ofNat 64 k⟩ := specPtr_inj (by rw [specPtr_wa]; exact hpk)
  have hpVal : p.val = frame.val + k := by
    rw [hpEq, wa_valP]
    have hkVal : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hkVal, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mem_off_frameA {frame b : U64}
    (hdisj : ∀ p bytes, JointObjectA Z H p bytes → p.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ p.val)
    (hksb : (L.ksb s).val + ksSizeA ≤ frame.val ∨ frame.val + 4096 ≤ (L.ksb s).val)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hJ : JAtZAX (L := L) AR Z s a σ m)
    (hscs : H.scs = Z.C)
    (hscFit : ∀ c ∈ H.scs, c.val + 2 ^ H.scBits c ≤ 2 ^ 64 ∧ 2 ^ H.scBits c ≥ 128)
    (hfrGe : 4096 ≤ frame.val)
    (hvsFit : ∀ p ∈ Z.Pp, p.val + 4096 ≤ 2 ^ 64)
    (hs1Fit : ∀ p ∈ Z.S1, p.val + 4096 ≤ 2 ^ 64)
    (hyFit : ∀ y ∈ Z.Y, y.val + 8192 ≤ 2 ^ 64)
    (hxFit : ∀ x ∈ Z.X, x.val + 8192 ≤ 2 ^ 64)
    (ht2Fit : ∀ t ∈ Z.T2, t.val + 4096 ≤ 2 ^ 64)
    (hfn : FootNA (L := L) Z s b) :
    ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) := by
  have hnodeOff : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 →
      ¬ (frame.val ≤ (L.nodeAt s c o).val ∧ (L.nodeAt s c o).val < frame.val + 4096) := by
    intro c hc o ho ⟨hb1, hb2⟩
    obtain ⟨n, _, hn128, hcs⟩ := hJ.1.csN
    have hcLt : c.val < 128 := by have := (hcs c).1 hc; omega
    have hnv : (L.nodeAt s c o).val = (L.ksb s).val + 223488 + c.val * 4288 + o.val := by
      unfold LawfulStore.nodeAt
      have h0 : (wa (L.ksb s) 223488#u64).val = (L.ksb s).val + 223488 := by
        rw [wa_valP, show (223488#u64 : U64).val = 223488 from rfl, Nat.mod_eq_of_lt (by unfold ksSizeA at hksFit; omega)]
      have h1 : (core.num.U64.wrapping_mul c 4288#u64).val = c.val * 4288 := by
        simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
      have h2 : (wa (wa (L.ksb s) 223488#u64) (core.num.U64.wrapping_mul c 4288#u64)).val =
          (L.ksb s).val + 223488 + c.val * 4288 := by
        rw [wa_valP, h0, h1, Nat.mod_eq_of_lt (by unfold ksSizeA at hksFit; omega)]
      rw [wa_valP, h2, Nat.mod_eq_of_lt (by unfold ksSizeA at hksFit; omega)]
    unfold ksSizeA at hksb; omega
  cases hfn with
  | node c w hc hw =>
    rcases hw with rfl | rfl | rfl | rfl
    · exact hnodeOff c hc _ (by simp [layout.node.CUR_THREAD])
    · exact hnodeOff c hc _ (by simp [layout.node.IDLE_THREAD])
    · exact hnodeOff c hc _ (by simp [layout.node.CUR_SC])
    · exact hnodeOff c hc _ (by simp [layout.node.IDLE_SC])
  | cur w hw =>
    rcases hw with rfl | rfl
    · exact hnodeOff _ hJ.1.sch.cpuCs _ (by simp [layout.node.SCHED_ACTION])
    · exact hnodeOff _ hJ.1.sch.cpuCs _ (by simp [layout.node.CUR_TIME])
  | cur2 w hw =>
    rcases hw with rfl | rfl
    · exact hnodeOff _ hJ.1.sch.cpuCs _ (by simp [layout.node.CONSUMED])
    · exact hnodeOff _ hJ.1.sch.cpuCs _ (by simp [layout.node.REPROGRAM])
  | tcb t _ ht hw =>
    intro ⟨hb1, hb2⟩
    have hth : Z.th t = some .tcb := (hJ.1.thT t).2 ht
    have hd := hdisj t ObjKindA.tcb.size (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩)))
    have hfit := hJ.1.place.fit t .tcb hth
    have hwb : t.val ≤ b.val ∧ b.val < t.val + ObjKindA.tcb.size := by
      simp only [ObjKindA.size] at hfit ⊢
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · have hstLt : layout.tcb.STATE.val < 4096 := by simp [layout.tcb.STATE]
        rw [stA, wa_valP, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [scA, wa_valP, show (3464#u64 : U64).val = 3464 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [affA, wa_valP, show (3520#u64 : U64).val = 3520 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [wa_valP, show (3664#u64 : U64).val = 3664 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [runVcpuA, wa_valP, show (3672#u64 : U64).val = 3672 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  | tcb2 t _ ht hw =>
    intro ⟨hb1, hb2⟩
    have hth : Z.th t = some .tcb := (hJ.1.thT t).2 ht
    have hd := hdisj t ObjKindA.tcb.size (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩)))
    have hfit := hJ.1.place.fit t .tcb hth
    have hwb : t.val ≤ b.val ∧ b.val < t.val + ObjKindA.tcb.size := by
      simp only [ObjKindA.size] at hfit ⊢
      rcases hw with rfl | rfl
      · rw [prioA, wa_valP, show (3448#u64 : U64).val = 3448 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [domA, wa_valP, show (3432#u64 : U64).val = 3432 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  | sc c hc =>
    intro ⟨hb1, hb2⟩
    have hcH : c ∈ H.scs := hscs.symm ▸ hc
    have hd := hdisj c (2 ^ H.scBits c) (JointObjectA.of_sc hcH)
    have ⟨hf, hg⟩ := hscFit c hcH
    have hv : (wa c 24#u64).val = c.val + 24 := by
      rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  | sc2 c hc =>
    intro ⟨hb1, hb2⟩
    have hcH : c ∈ H.scs := hscs.symm ▸ hc
    have hd := hdisj c (2 ^ H.scBits c) (JointObjectA.of_sc hcH)
    have ⟨hf, hg⟩ := hscFit c hcH
    have hv : (wa c 72#u64).val = c.val + 72 := by
      rw [wa_valP, show (72#u64 : U64).val = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  | irq i hi =>
    intro ⟨hb1, hb2⟩
    have hv := irqWordA_val hksFit hi
    unfold ksSizeA at hksb; omega
  | glob _ hw =>
    intro ⟨hb1, hb2⟩
    have hwb : (L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + ksSizeA := by
      unfold ksSizeA at hksFit ⊢
      rcases hw with rfl | rfl
      · rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [wa_valP, show (16#u64 : U64).val = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  | vcpu v _ hv hw =>
    intro ⟨hb1, hb2⟩
    have hd := hdisj v 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩)
    rcases hw with rfl | rfl
    · omega
    · by_cases hlt : v.val + 24 < 2 ^ 64
      · have h24 : (wa v 24#u64).val = v.val + 24 := by
          rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt hlt]
        omega
      · have hlt2 : v.val < 2 ^ 64 := by simpa using v.hBounds
        have h24 : (wa v 24#u64).val = v.val + 24 - 2 ^ 64 := by
          rw [wa_valP, show (24#u64 : U64).val = 24 from rfl,
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  | vs _ hw =>
    intro ⟨hb1, hb2⟩
    cases hw with
    | asid hi hhi =>
      have hv := atAF_valA (by unfold ksSizeA at hksFit; omega) hhi
      unfold ksSizeA at hksb; omega
    | pool p lo hp hlo =>
      have hd := hdisj p 4096 (Or.inl ⟨rfl, Or.inl hp⟩)
      have hv := peAF_valA (hvsFit p hp) hlo
      omega
    | pt p i hp hi =>
      have hd := hdisj p 4096 (Or.inl ⟨rfl, Or.inr (Or.inl hp)⟩)
      have hv := peAF_valA (hs1Fit p hp) hi
      omega
    | high y i hy hi =>
      have hd := hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩))
      have hf := hyFit y hy
      have hy4 : (wa y 4096#u64).val = y.val + 4096 := by
        rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hv := peAF_valA (by rw [hy4]; omega) hi
      omega
  | ext _ hw =>
    intro ⟨hb1, hb2⟩
    cases hw with
    | s2lo r i hr hi =>
      have hd := hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩))
      have hf := hxFit r hr
      have hv := peAF_valA (p := r) (by omega) hi
      omega
    | s2hi r i hr hi =>
      have hd := hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩))
      have hf := hxFit r hr
      have hr4 : (wa r 4096#u64).val = r.val + 4096 := by
        rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hv := peAF_valA (by rw [hr4]; omega) hi
      omega
    | s2pt t i ht hi =>
      have hd := hdisj t 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ht))⟩)
      have hv := peAF_valA (ht2Fit t ht) hi
      omega
    | wl0 y hy =>
      have hd := hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩))
      have hf := hyFit y hy
      have hv := peAF_valA (p := y) (lo := 511#u64) (by omega) (by decide)
      have h511 : (511#u64 : U64).val = 511 := rfl
      omega
    | wlo y i hy hi =>
      have hd := hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩))
      have hf := hyFit y hy
      have hv := peAF_valA (p := y) (lo := i) (by omega) (by omega)
      omega

private theorem isSlot_off_frameA {frame y : U64} {k : U64} (hk : k.val < 32)
    (hP : PlaceA Z.th (L.ksb s))
    (hdisj : ∀ p bytes, JointObjectA Z H p bytes → p.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ p.val)
    (hy : IsSlotA Z.th y) :
    ¬ (frame.val ≤ (wa y k).val ∧ (wa y k).val < frame.val + 4096) := by
  intro ⟨h1, h2⟩
  obtain ⟨p, ⟨r, hth, idx, hidx, rfl⟩ | ⟨hth, idx, hidx, rfl⟩⟩ := hy
  · have hd := hdisj p (ObjKindA.cnode r).size (Or.inr (Or.inr (Or.inl ⟨.cnode r, hth, rfl⟩)))
    have hfit := hP.fit p (.cnode r) hth
    have hsz : (ObjKindA.cnode r).size = 2 ^ r * 32 := by rw [ObjKindA.size, Nat.pow_add]
    rw [hsz] at hd hfit
    have hlt : idx * 32 + 32 ≤ 2 ^ r * 32 := by
      have : idx + 1 ≤ 2 ^ r := hidx
      calc idx * 32 + 32 = (idx + 1) * 32 := by omega
        _ ≤ 2 ^ r * 32 := Nat.mul_le_mul_right 32 this
    have hsv : (slotAddrA (specPtr p) (BitVec.ofNat 64 idx)).val = p.val + idx * 32 := by
      rw [slotAddrA_sp]
      change (p.bv + BitVec.ofNat 64 idx * 32#64).toNat = p.val + idx * 32
      have hidx64 : idx < 2 ^ 64 := by omega
      have hmul64 : idx * 32 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt hmul64,
        show p.bv.toNat = p.val from rfl, Nat.mod_eq_of_lt (by omega)]
    have hwv : (wa (slotAddrA (specPtr p) (BitVec.ofNat 64 idx)) k).val = p.val + idx * 32 + k.val := by
      rw [wa_valP, hsv, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hd := hdisj p ObjKindA.tcb.size (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩)))
    have hfit := hP.fit p .tcb hth
    simp only [ObjKindA.size] at hd hfit
    have hidxLt : idx < 7 := hidx
    have hsv : (slotAddrA (specPtr p) (BitVec.ofNat 64 idx)).val = p.val + idx * 32 := by
      rw [slotAddrA_sp]
      change (p.bv + BitVec.ofNat 64 idx * 32#64).toNat = p.val + idx * 32
      have hidx64 : idx < 2 ^ 64 := by omega
      have hmul64 : idx * 32 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt hmul64,
        show p.bv.toNat = p.val from rfl, Nat.mod_eq_of_lt (by omega)]
    have hwv : (wa (slotAddrA (specPtr p) (BitVec.ofNat 64 idx)) k).val = p.val + idx * 32 + k.val := by
      rw [wa_valP, hsv, Nat.mod_eq_of_lt (by omega)]
    omega

end frame_disj

/-! ## `MakePool` perform tail (`s1 → s2 → s3 → s4 → s5`) on `JAtZAX`, `TreeA`, `CarryA` -/

open Fl4SpecA64 in
/-- (vsx-D) `StateRelA.setAbsA` with the object's shape at a CNode slot: the holder is the old CNode with the one entry
updated. -/
theorem StateRelA.setAbsShapeA {th : TypedHeapA} {kb : U64} {mem mem' : U64 → U64} {σ : State Unit}
    (hR : StateRelA th mem σ) (hP : PlaceA th kb) {sl : CslotPtr} (hs : AbsSlotA th sl) {a : Fl4SpecA64.Cap}
    (hca : CapRelA (capAtA mem' (cslotAddrA sl)) a)
    (hcap : ∀ y, IsSlotA th y → y ≠ cslotAddrA sl → capAtA mem' y = capAtA mem y) :
    ∃ o, ((), setObjA σ sl.1 o) ∈ (Fl4SpecA64.setCap (Z := Unit) a sl σ).1 ∧ StateRelA th mem' (setObjA σ sl.1 o) ∧
      SpecSlotA σ (setObjA σ sl.1 o) ∧
      ∀ r cs, σ.kheap sl.1 = some (.cnode r cs) → o = .cnode r (Function.update cs sl.2 (some a)) := by
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
  · simp only at e1 hc; subst e1
    obtain ⟨cs, hk, hwf, -⟩ := hR.cnode p _ hc
    refine ⟨.cnode idx.length (Function.update cs idx (some a)), setCap_cnode_memA a hk hwf rfl,
      StateRelA.setCn hR hP hc hk rfl hca hcap rfl, SpecSlotA.setCn hk rfl (SpecGlobA.ofKey rfl), ?_⟩
    intro r cs' hk'
    simp only at hk'
    rw [hk] at hk'
    obtain ⟨rfl, rfl⟩ : idx.length = r ∧ cs = cs' := by
      injection Option.some.inj hk' with h1 h2
      exact ⟨h1, h2⟩
    rfl
  · simp only at e1 e2; subst e1 e2
    obtain ⟨x, hk, -⟩ := hR.tcb p ht
    refine ⟨.tcb (tcbSetA x i a), setCap_tcb_memA a hk hi, StateRelA.setTcbA hR hP ht hk hi hca hcap rfl,
      SpecSlotA.setTcbA hk i a, ?_⟩
    intro r cs' hk'
    simp only at hk'
    rw [hk] at hk'
    cases hk'

section perform
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem setcap_ut_treeA {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s1 : S}
    {G : List (List U64)} {par : U64 → Option U64} (hT : TreeA st OS G par s1)
    {x frame fi : U64} (hx : x ∈ OS) (hcx : capA st s1 x = .Untyped frame 12#u64 fi false) :
    let s2 := L.wr (L.wr s1 x ⟨(CapRt.encodeF (.Untyped frame 12#u64 4096#u64 false)).1⟩)
      (wa x 8#u64) ⟨(CapRt.encodeF (.Untyped frame 12#u64 4096#u64 false)).2⟩
    TreeA st OS G par s2 := by
  intro s2
  have hw : CapRt.EncWf (.Untyped frame 12#u64 4096#u64 false) := by
    have w := CapRt.decodeF_encWf (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv
    have e : CapRt.decodeF (L.mem s1 x).bv (L.mem s1 (wa x 8#u64)).bv = .Untyped frame 12#u64 fi false := hcx
    rw [e] at w; exact ⟨w.1, by decide⟩
  have ha0x := hO.al0 hx
  have ha8x := hO.al hx (k := 8#u64) (by simp) (by simp)
  have hsc_eq : obj.Slot.set_cap st x s1 (.Untyped frame 12#u64 4096#u64 false) = ok s2 :=
    set_cap_eq (CapRt.encode_eq _)
  obtain ⟨hcx2', hko'⟩ := setcap_frA hO hx hw hsc_eq
  have hcx2 : capA st s2 x = .Untyped frame 12#u64 4096#u64 false := hcx2'
  have hko : ∀ y ∈ OS, y ≠ x → capA st s2 y = capA st s1 y := hko'
  have hslotOff : ∀ y ∈ OS, ∀ k : U64, k = 16#u64 ∨ k = 24#u64 →
      L.mem s2 (wa y k) = L.mem s1 (wa y k) := fun y hy k hk => by
    have hay : Aligned (wa y k) := by
      rcases hk with rfl | rfl <;> exact hO.al hy (by simp) (by simp)
    have hfitx := hO.fit x hx; have hfity := hO.fit y hy
    have hne0 : x ≠ wa y k := by
      intro e
      have hkv : (wa y k).val = y.val + k.val := by
        rcases hk with rfl | rfl
        · rw [wa_valP, show (16#u64 : U64).val = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
        · rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hev := congrArg UScalar.val e; rw [hkv] at hev
      by_cases hyx : y = x
      · subst hyx
        rcases hk with rfl | rfl
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
      · rcases hO.disj x hx y hy (Ne.symm hyx) with hd | hd <;> rcases hk with rfl | rfl
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
    have hne8 : wa x 8#u64 ≠ wa y k := by
      intro e
      have hx8 : (wa x 8#u64).val = x.val + 8 := by
        rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hkv : (wa y k).val = y.val + k.val := by
        rcases hk with rfl | rfl
        · rw [wa_valP, show (16#u64 : U64).val = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
        · rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hev := congrArg UScalar.val e; rw [hx8, hkv] at hev
      by_cases hyx : y = x
      · subst hyx
        rcases hk with rfl | rfl
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
      · rcases hO.disj x hx y hy (Ne.symm hyx) with hd | hd <;> rcases hk with rfl | rfl
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
        · have : (16#u64 : U64).val = 16 := rfl; omega
        · have : (24#u64 : U64).val = 24 := rfl; omega
    rw [L.mem_wr_ne ha8x hay (fun e => hne8 (UScalar.eq_of_val_eq e)),
      L.mem_wr_ne ha0x hay (fun e => hne0 (UScalar.eq_of_val_eq e))]
  have hnx : ∀ y ∈ OS, NxA st s2 y = NxA st s1 y := fun y hy => by
    unfold NxA; rw [hslotOff y hy 24#u64 (Or.inr rfl)]
  have hLk : MdbLk st OS G s2 := by
    refine ⟨hT.lk.nodup, hT.lk.ne_nil, ?_, ?_, ?_, ?_⟩
    · intro ch hch i a b ha hb
      have haOS := ((hT.lk.members a).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? ha⟩)).1
      have hbOS := ((hT.lk.members b).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hb⟩)).1
      rw [hnx a haOS, hslotOff b hbOS 16#u64 (Or.inl rfl)]
      exact hT.lk.chain ch hch i a b ha hb
    · intro ch hch a ha
      have haOS := ((hT.lk.members a).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_head? ha⟩)).1
      rw [hslotOff a haOS 16#u64 (Or.inl rfl)]
      exact hT.lk.head ch hch a ha
    · intro ch hch a ha
      have haOS := ((hT.lk.members a).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getLast? ha⟩)).1
      rw [hnx a haOS]
      exact hT.lk.last ch hch a ha
    · intro y; rw [hT.lk.members y]
      constructor
      · rintro ⟨hy, hne⟩; refine ⟨hy, ?_⟩
        by_cases hyx : y = x
        · subst hyx; rw [hcx2]; intro h; cases h
        · rw [hko y hy hyx]; exact hne
      · rintro ⟨hy, hne⟩; refine ⟨hy, ?_⟩
        by_cases hyx : y = x
        · subst hyx; rw [hcx]; intro h; cases h
        · rw [hko y hy hyx] at hne; exact hne
  have hbaseEq : baseA (capA st s2 x) = baseA (capA st s1 x) := by rw [hcx2, hcx]; rfl
  have htopEq : topA (capA st s2 x) = topA (capA st s1 x) := by rw [hcx2, hcx]; rfl
  have hphysEq : physA (capA st s2 x) = physA (capA st s1 x) := by rw [hcx2, hcx]; rfl
  have hfiLe : fi.val ≤ 4096 := by
    have := hT.ut.fib x hx frame 12#u64 fi false hcx
    simpa [show (12#u64 : U64).val = 12 from rfl] using this
  have hUt : UtInvA st OS par s2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy hp
      by_cases hyx : y = x
      · subst hyx; rw [hbaseEq, htopEq]; exact hT.ut.reg _ hx (hphysEq ▸ hp)
      · rw [hko y hy hyx] at hp ⊢; exact hT.ut.reg y hy hp
    · intro u hu p b i d hcu y hyd
      have hyOS := (desc_in hT.parIn hyd).1
      have hcapY : physA (capA st s2 y) = physA (capA st s1 y) ∧
          baseA (capA st s2 y) = baseA (capA st s1 y) ∧
          topA (capA st s2 y) = topA (capA st s1 y) := by
        by_cases hyx : y = x
        · subst hyx; exact ⟨hphysEq, hbaseEq, htopEq⟩
        · rw [hko y hyOS hyx]; exact ⟨rfl, rfl, rfl⟩
      rw [hcapY.1, hcapY.2.1, hcapY.2.2]
      by_cases hux : u = x
      · subst hux; rw [hcx2] at hcu; cases hcu
        obtain ⟨hp, hb, ht⟩ := hT.ut.inc u hu frame 12#u64 fi false hcx y hyd
        exact ⟨hp, hb, by have : (4096#u64 : U64).val = 4096 := rfl; omega⟩
      · rw [hko u hu hux] at hcu
        exact hT.ut.inc u hu p b i d hcu y hyd
    · intro u hu p b i d hcu y hy hp
      have hcapY : physA (capA st s2 y) = physA (capA st s1 y) ∧
          baseA (capA st s2 y) = baseA (capA st s1 y) ∧
          topA (capA st s2 y) = topA (capA st s1 y) ∧
          isUtA (capA st s2 y) = isUtA (capA st s1 y) := by
        by_cases hyx : y = x
        · subst hyx; exact ⟨hphysEq, hbaseEq, htopEq, by rw [hcx2, hcx]; rfl⟩
        · rw [hko y hy hyx]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hcapU : baseA (capA st s2 u) = baseA (capA st s1 u) ∧
          topA (capA st s2 u) = topA (capA st s1 u) := by
        by_cases hux : u = x
        · subst hux; exact ⟨hbaseEq, htopEq⟩
        · rw [hko u hu hux]; exact ⟨rfl, rfl⟩
      rw [hcapY.1] at hp
      by_cases hux : u = x
      · subst hux; rw [hcx2] at hcu; cases hcu
        rcases hT.ut.noov u hu frame 12#u64 fi false hcx y hy hp with hdis | ⟨his, h1, h2⟩
        · left; unfold DisjRA at hdis ⊢; rw [hcapY.2.1, hcapY.2.2.1]
          have : (4096#u64 : U64).val = 4096 := rfl
          rcases hdis with h | h <;> [left; right] <;> omega
        · right; exact ⟨hcapY.2.2.2 ▸ his,
            ⟨by rw [hcapY.2.1, hcapU.1]; exact h1, by rw [hcapU.2, hcapY.2.2.1]; exact h2⟩⟩
      · rw [hko u hu hux] at hcu
        rcases hT.ut.noov u hu p b i d hcu y hy hp with hdis | ⟨his, h1, h2⟩
        · left; unfold DisjRA at hdis ⊢; rw [hcapY.2.1, hcapY.2.2.1]; exact hdis
        · right; exact ⟨hcapY.2.2.2 ▸ his,
            ⟨by rw [hcapY.2.1, hcapU.1]; exact h1, by rw [hcapU.2, hcapY.2.2.1]; exact h2⟩⟩
    · intro u1 hu1 u2 hu2 hne p b i1 i2 d1 d2 h1 h2
      by_cases e1 : u1 = x
      · subst e1; rw [hcx2] at h1; cases h1; exact Or.inl (by decide)
      · by_cases e2 : u2 = x
        · subst e2; rw [hcx2] at h2; cases h2; exact Or.inr (by decide)
        · rw [hko u1 hu1 e1] at h1; rw [hko u2 hu2 e2] at h2
          exact hT.ut.excl u1 hu1 u2 hu2 hne p b i1 i2 d1 d2 h1 h2
    · intro u hu p b i d hcu
      by_cases hux : u = x
      · subst hux; rw [hcx2] at hcu; cases hcu; decide
      · rw [hko u hu hux] at hcu; exact hT.ut.fib u hu p b i d hcu
    · intro u hu p b i d hcu y hy hyu hp hnd
      have hu' : ∃ i', capA st s1 u = .Untyped p b i' d := by
        by_cases hux : u = x
        · subst hux; rw [hcx2] at hcu; cases hcu; exact ⟨fi, hcx⟩
        · rw [hko u hu hux] at hcu; exact ⟨i, hcu⟩
      obtain ⟨i', hcu'⟩ := hu'
      have hnd1 : ¬ DisjA (capA st s1 y) (capA st s1 u) := fun hdis => hnd (by
        have h1 : baseA (capA st s2 y) = baseA (capA st s1 y) ∧ topA (capA st s2 y) = topA (capA st s1 y) := by
          by_cases e : y = x
          · subst e; exact ⟨hbaseEq, htopEq⟩
          · rw [hko y hy e]; exact ⟨rfl, rfl⟩
        have h2 : baseA (capA st s2 u) = baseA (capA st s1 u) ∧ topA (capA st s2 u) = topA (capA st s1 u) := by
          by_cases e : u = x
          · subst e; exact ⟨hbaseEq, htopEq⟩
          · rw [hko u hu e]; exact ⟨rfl, rfl⟩
        unfold DisjA at hdis ⊢; rw [h1.1, h1.2, h2.1, h2.2]; exact hdis)
      have hp1 : physA (capA st s1 y) = true := by
        by_cases e : y = x
        · subst e; exact hphysEq ▸ hp
        · rw [hko y hy e] at hp; exact hp
      exact hT.ut.drange u hu p b i' d hcu' y hy hyu hp1 hnd1
    · intro u y hyd hu
      have ⟨hyOS, huOS⟩ := desc_in hT.parIn hyd
      have hu1 : isUtA (capA st s1 y) = true := by
        by_cases e : y = x
        · subst e; rw [hcx]; rfl
        · rw [hko y hyOS e] at hu; exact hu
      have hres := hT.ut.anc u y hyd hu1
      by_cases e : u = x
      · subst e; rw [hcx2]; rfl
      · rw [hko u huOS e]; exact hres
  exact ⟨hLk, hT.tree, hUt⟩

private theorem insA_splitA {x y : U64} {c : List U64} (hx : x ∈ c) (hnd : c.Nodup) :
    ∃ a b, c = a ++ x :: b ∧ insA x y c = a ++ x :: y :: b := by
  induction c with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.mem_cons] at hx
    rcases List.nodup_cons.1 hnd with ⟨hnot, hnd'⟩
    rcases hx with rfl | htl
    · refine ⟨[], tl, rfl, ?_⟩
      unfold insA; simp
    · obtain ⟨a, b, h1, h2⟩ := ih htl hnd'
      have hne : hd ≠ x := fun e => hnot (e ▸ htl)
      refine ⟨hd :: a, b, by rw [h1]; rfl, ?_⟩
      unfold insA; simp [hne, h2]

private theorem insA_mem_iffA {x y z : U64} {c : List U64} (hx : x ∈ c) :
    z ∈ insA x y c ↔ z = y ∨ z ∈ c := by
  induction c with
  | nil => cases hx
  | cons hd tl ih =>
    unfold insA
    by_cases he : hd = x
    · subst he; simp [List.mem_cons]; tauto
    · rw [if_neg he]
      have htl : x ∈ tl := by
        simp only [List.mem_cons] at hx; rcases hx with rfl | h
        · exact absurd rfl he
        · exact h
      simp only [List.mem_cons, ih htl]; tauto

private theorem nodup_of_mem_flattenA {α : Type} {G : List (List α)} (hnd : G.flatten.Nodup)
    {c : List α} (hc : c ∈ G) : c.Nodup := by
  induction G with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hc with rfl | htl
    · exact hnd.1
    · exact ih hnd.2.1 htl

private theorem nodup_flatten_eqA {α : Type} {G : List (List α)} (hnd : G.flatten.Nodup)
    {c1 c2 : List α} (hc1 : c1 ∈ G) (hc2 : c2 ∈ G) {x : α} (h1 : x ∈ c1) (h2 : x ∈ c2) : c1 = c2 := by
  induction G with
  | nil => cases hc1
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hc1 with rfl | h1' <;> rcases List.mem_cons.1 hc2 with rfl | h2'
    · rfl
    · exact absurd h2 (fun hm => hnd.2.2 x h1 x (List.mem_flatten.2 ⟨c2, h2', hm⟩) rfl)
    · exact absurd h1 (fun hm => hnd.2.2 x h2 x (List.mem_flatten.2 ⟨c1, h1', hm⟩) rfl)
    · exact ih hnd.2.1 h1' h2'

private theorem idx_eq_of_getElem_sdA {a b : List U64} {ss sd : U64}
    (hnot : sd ∉ a ++ ss :: b) {idx : Nat} (h : (a ++ ss :: sd :: b)[idx]? = some sd) :
    idx = a.length + 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a ++ ss :: sd :: b)[idx]? = (a ++ [ss])[idx]? := by
      rw [show a ++ ss :: sd :: b = (a ++ [ss]) ++ sd :: b by simp [List.append_assoc],
        List.getElem?_append_left (by simp; omega)]
    rw [h1] at h
    have hm := List.mem_of_getElem? h
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with ha | rfl
    · exact hnot (List.mem_append_left _ ha)
    · exact hnot (List.mem_append_right _ (List.mem_cons_self ..))
  · have h1 : (a ++ ss :: sd :: b)[idx]? = b[idx - (a.length + 2)]? := by
      rw [show a ++ ss :: sd :: b = (a ++ [ss, sd]) ++ b by simp [List.append_assoc],
        List.getElem?_append_right (by simp; omega)]
      simp
    rw [h1] at h
    exact hnot (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? h)))

private theorem finMA_insAsidPoolA {mem1 mem2 : U64 → U64} {G : List (List U64)}
    {ss sd : U64} {p base : U64}
    (hF : FinMA mem1 G) (hnd : G.flatten.Nodup)
    (hsG : ss ∈ G.flatten) (hdG : sd ∉ G.flatten)
    (hssUt : okeyA (capAtA mem1 ss) = none)
    (hkeep : ∀ y ∈ G.flatten, capAtA mem2 y = capAtA mem1 y)
    (hsd : capAtA mem2 sd = .AsidPool p base)
    (hnoOvl : ∀ y ∈ G.flatten, ¬ OvlA (absCapA (.AsidPool p base)) (absCapA (capAtA mem1 y))) :
    FinMA mem2 (insG ss sd G) := by
  have hsdNe : sd ≠ ss := fun e => hdG (e ▸ hsG)
  have hnoKey : ∀ y ∈ G.flatten, okeyA (capAtA mem1 y) ≠ some (.pool p) := fun y hy hk => by
    exact hnoOvl y hy (ovl_of_keyA (a := .AsidPool p base) (b := capAtA mem1 y) hk.symm (by simp [okeyA]))
  have hmem_ins : ∀ y, y ∈ (insG ss sd G).flatten ↔ y = sd ∨ y ∈ G.flatten := by
    intro y
    constructor
    · intro hy
      obtain ⟨ch, hch, hych⟩ := List.mem_flatten.1 hy
      obtain ⟨ch0, hch0, rfl⟩ := List.mem_map.1 hch
      by_cases hss : ss ∈ ch0
      · rcases (insA_mem_iffA hss).1 hych with rfl | h0
        · exact Or.inl rfl
        · exact Or.inr (List.mem_flatten.2 ⟨ch0, hch0, h0⟩)
      · rw [insA_of_not_mem hss] at hych
        exact Or.inr (List.mem_flatten.2 ⟨ch0, hch0, hych⟩)
    · rintro (rfl | hy)
      · obtain ⟨ch0, hch0, hss⟩ := List.mem_flatten.1 hsG
        exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨ch0, hch0, rfl⟩,
          (insA_mem_iffA hss).2 (Or.inl rfl)⟩
      · obtain ⟨ch0, hch0, hy0⟩ := List.mem_flatten.1 hy
        refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨ch0, hch0, rfl⟩, ?_⟩
        by_cases hss : ss ∈ ch0
        · exact (insA_mem_iffA hss).2 (Or.inr hy0)
        · rw [insA_of_not_mem hss]; exact hy0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- conn
    intro ch1 hch1 ch2 hch2 x hx y hy ho
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hch1
    obtain ⟨c2, hc2, rfl⟩ := List.mem_map.1 hch2
    have hx' : x = sd ∨ x ∈ c1 := by
      by_cases h1 : ss ∈ c1
      · exact (insA_mem_iffA h1).1 hx
      · rw [insA_of_not_mem h1] at hx; exact Or.inr hx
    have hy' : y = sd ∨ y ∈ c2 := by
      by_cases h2 : ss ∈ c2
      · exact (insA_mem_iffA h2).1 hy
      · rw [insA_of_not_mem h2] at hy; exact Or.inr hy
    rcases hx' with rfl | hx1
    · rcases hy' with rfl | hy2
      · have h1 : ss ∈ c1 := by
          by_contra hn; rw [insA_of_not_mem hn] at hx; exact hdG (List.mem_flatten.2 ⟨c1, hc1, hx⟩)
        have h2 : ss ∈ c2 := by
          by_contra hn; rw [insA_of_not_mem hn] at hy; exact hdG (List.mem_flatten.2 ⟨c2, hc2, hy⟩)
        have hce : c1 = c2 := nodup_flatten_eqA hnd hc1 hc2 h1 h2
        subst hce; rfl
      · have hyG := List.mem_flatten.2 ⟨c2, hc2, hy2⟩
        rw [hsd, hkeep y hyG] at ho; exact absurd ho (hnoOvl y hyG)
    · rcases hy' with rfl | hy2
      · have hxG := List.mem_flatten.2 ⟨c1, hc1, hx1⟩
        rw [hsd, hkeep x hxG] at ho; exact absurd ho.symm (hnoOvl x hxG)
      · have hxG := List.mem_flatten.2 ⟨c1, hc1, hx1⟩
        have hyG := List.mem_flatten.2 ⟨c2, hc2, hy2⟩
        rw [hkeep x hxG, hkeep y hyG] at ho
        have := hF.conn c1 hc1 c2 hc2 x hx1 y hy2 ho
        subst this; rfl
  · -- chunk
    intro ch hch i j k y z y' hi hj hk hij hjk hkey hne hnf
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hch
    by_cases hss : ss ∈ c0
    · have hc0Nd : c0.Nodup := nodup_of_mem_flattenA hnd hc0
      obtain ⟨a, b, hc0Eq, hinsEq⟩ := insA_splitA (y := sd) hss hc0Nd
      rw [hinsEq] at hi hj hk
      have hsdNot : sd ∉ a ++ ss :: b := fun hm => hdG (List.mem_flatten.2 ⟨c0, hc0, hc0Eq.symm ▸ hm⟩)
      have hne_y_sd : y ≠ sd := by
        intro e; subst y
        have hy'G : y' ∈ G.flatten := by
          have hy'm := List.mem_of_getElem? hk
          have hy'ne : y' ≠ sd := by
            intro e'; subst y'
            have h1 := idx_eq_of_getElem_sdA hsdNot hi
            have h2 := idx_eq_of_getElem_sdA hsdNot hk
            omega
          simp only [List.mem_append, List.mem_cons] at hy'm
          rcases hy'm with h | rfl | rfl | h
          · exact List.mem_flatten.2 ⟨c0, hc0, hc0Eq.symm ▸ List.mem_append_left _ h⟩
          · exact hsG
          · exact absurd rfl hy'ne
          · exact List.mem_flatten.2 ⟨c0, hc0, hc0Eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩
        rw [hsd, hkeep y' hy'G] at hkey
        exact hnoKey y' hy'G hkey.symm
      have hne_y'_sd : y' ≠ sd := by
        intro e; subst e
        have hyG : y ∈ G.flatten := by
          have hym := List.mem_of_getElem? hi
          simp only [List.mem_append, List.mem_cons] at hym
          rcases hym with h | rfl | rfl | h
          · exact List.mem_flatten.2 ⟨c0, hc0, hc0Eq.symm ▸ List.mem_append_left _ h⟩
          · exact hsG
          · exact absurd rfl hne_y_sd
          · exact List.mem_flatten.2 ⟨c0, hc0, hc0Eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩
        rw [hsd, hkeep y hyG] at hkey
        exact hnoKey y hyG hkey
      have hmap : ∀ (t : Nat) (w : U64), (a ++ ss :: sd :: b)[t]? = some w → w ≠ sd →
          c0[if t < a.length + 1 then t else t - 1]? = some w ∧ t ≠ a.length + 1 := by
        intro t w ht hwne
        have htne : t ≠ a.length + 1 := by
          intro e; subst e
          have : (a ++ ss :: sd :: b)[a.length + 1]? = some sd := by
            rw [show a ++ ss :: sd :: b = (a ++ [ss]) ++ sd :: b by simp [List.append_assoc],
              List.getElem?_append_right (by simp)]
            simp
          rw [this] at ht; exact hwne (Option.some.inj ht).symm
        refine ⟨?_, htne⟩
        rw [hc0Eq]
        by_cases hlt : t < a.length + 1
        · rw [if_pos hlt]
          have h1 : (a ++ ss :: sd :: b)[t]? = (a ++ [ss])[t]? := by
            rw [show a ++ ss :: sd :: b = (a ++ [ss]) ++ sd :: b by simp [List.append_assoc],
              List.getElem?_append_left (by simp; omega)]
          have h2 : (a ++ ss :: b)[t]? = (a ++ [ss])[t]? := by
            rw [show a ++ ss :: b = (a ++ [ss]) ++ b by simp [List.append_assoc],
              List.getElem?_append_left (by simp; omega)]
          rw [h2, ← h1]; exact ht
        · rw [if_neg hlt]
          have hgt : a.length + 2 ≤ t := by omega
          have h1 : (a ++ ss :: sd :: b)[t]? = b[t - (a.length + 2)]? := by
            rw [show a ++ ss :: sd :: b = (a ++ [ss, sd]) ++ b by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega)]
            simp
          have h2 : (a ++ ss :: b)[t - 1]? = b[t - (a.length + 2)]? := by
            rw [show a ++ ss :: b = (a ++ [ss]) ++ b by simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega)]
            simp [show t - 1 - (a.length + 1) = t - (a.length + 2) by omega]
          rw [h2, ← h1]; exact ht
      obtain ⟨hi0, hine⟩ := hmap i y hi hne_y_sd
      obtain ⟨hk0, hkne⟩ := hmap k y' hk hne_y'_sd
      have hyG : y ∈ G.flatten := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hi0⟩
      have hy'G : y' ∈ G.flatten := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hk0⟩
      rw [hkeep y hyG, hkeep y' hy'G] at hkey
      rw [hkeep y hyG] at hne hnf ⊢
      by_cases hz_sd : z = sd
      · subst z
        have hj_eq : j = a.length + 1 := idx_eq_of_getElem_sdA hsdNot hj
        have hss_at : c0[a.length]? = some ss := by
          rw [hc0Eq, List.getElem?_append_right le_rfl]; simp
        by_cases hia : i = a.length
        · subst hia
          rw [if_pos (by omega)] at hi0
          rw [hss_at] at hi0; cases Option.some.inj hi0
          exact absurd hssUt hne
        · have hiLt : i < a.length := by omega
          have hkGt : a.length < (if k < a.length + 1 then k else k - 1) := by
            rw [if_neg (by omega)]; omega
          rw [if_pos (by omega)] at hi0
          have hch := hF.chunk c0 hc0 i a.length (if k < a.length + 1 then k else k - 1) y ss y'
            hi0 hss_at hk0 hiLt hkGt hkey hne hnf
          exact absurd (hssUt.symm.trans hch) hne.symm
      · obtain ⟨hj0, hjne⟩ := hmap j z hj hz_sd
        have hzG : z ∈ G.flatten := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hj0⟩
        rw [hkeep z hzG]
        have h1 : (if i < a.length + 1 then i else i - 1) < (if j < a.length + 1 then j else j - 1) := by
          split_ifs <;> omega
        have h2 : (if j < a.length + 1 then j else j - 1) < (if k < a.length + 1 then k else k - 1) := by
          split_ifs <;> omega
        exact hF.chunk c0 hc0 _ _ _ y z y' hi0 hj0 hk0 h1 h2 hkey hne hnf
    · rw [insA_of_not_mem hss] at hi hj hk
      have hyG := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hi⟩
      have hzG := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hj⟩
      have hy'G := List.mem_flatten.2 ⟨c0, hc0, List.mem_of_getElem? hk⟩
      rw [hkeep y hyG, hkeep y' hy'G] at hkey
      rw [hkeep y hyG] at hne hnf ⊢
      rw [hkeep z hzG]
      exact hF.chunk c0 hc0 i j k y z y' hi hj hk hij hjk hkey hne hnf
  · -- key
    intro x hx y hy hne ho hzx hzy hnf
    rcases (hmem_ins x).1 hx with rfl | hx0
    · rcases (hmem_ins y).1 hy with rfl | hy0
      · exact absurd rfl hne
      · rw [hsd, hkeep y hy0] at ho; exact absurd ho (hnoOvl y hy0)
    · rcases (hmem_ins y).1 hy with rfl | hy0
      · rw [hsd, hkeep x hx0] at ho; exact absurd ho.symm (hnoOvl x hx0)
      · rw [hkeep x hx0] at ho hzx hnf ⊢
        rw [hkeep y hy0] at ho hzy hnf ⊢
        exact hF.key x hx0 y hy0 hne ho hzx hzy hnf
  · -- zfin
    intro x hx y hy hne hzx ho
    rcases (hmem_ins x).1 hx with rfl | hx0
    · rw [hsd] at hzx; cases hzx
    · rcases (hmem_ins y).1 hy with rfl | hy0
      · rw [hsd, hkeep x hx0] at ho; exact absurd ho.symm (hnoOvl x hx0)
      · rw [hkeep x hx0] at hzx ho
        rw [hkeep y hy0] at ho
        exact hF.zfin x hx0 y hy0 hne hzx ho

/-- (vsx-D) The spec heap after `deleteObjects (specPtr frame) pageBits` with machine state `ms'`. -/
def poolDelA (σ1 : Fl4SpecA64.State Unit) (ms' : Fl4SpecA64.MachineState) (frame : U64) : Fl4SpecA64.State Unit :=
  Fl4SpecA64.detype {q | specPtr frame ≤ q ∧ q ≤ specPtr frame + 2 ^ Fl4SpecA64.pageBits - 1}
    { σ1 with machineState := ms' }

/-- (vsx-D) `retypeRegion` of the empty ASID pool at `specPtr frame`. -/
def poolRetA (σ3 : Fl4SpecA64.State Unit) (frame : U64) : Fl4SpecA64.State Unit :=
  { σ3 with kheap := Function.update σ3.kheap (specPtr frame) (some (.archObj (.asidPool fun _ => none))) }

/-- (vsx-D) The ASID-table update of the perform's last step. -/
def poolTabA (σ5 : Fl4SpecA64.State Unit) (i frame : U64) : Fl4SpecA64.State Unit :=
  { σ5 with archState := { σ5.archState with
    armAsidTable := Function.update σ5.archState.armAsidTable (BitVec.ofNat 7 i.val) (some (specPtr frame)) } }

variable (st) in
/-- **(vsx-D) What `makePool_perform_jA` also exposes**: the FL4 memory footprint of the five steps, the slot caps,
the table and pool words, and the spec outcome as three explicit updates of `σ1` with slot-only steps between them.
This is what the `JStage3A` lift (`P3/Stage3PoolA*`) needs besides `JAtZAX`. -/
structure MakePoolExpoA (H : Heap) (OS : Set U64) (s s5 : S) (σ1 σ' : Fl4SpecA64.State Unit)
    (parent dest : Fl4SpecA64.CslotPtr) (frame i base : U64) : Prop where
  w : WritesIn st s s5 (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
    (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = stA (L.curW s) ∨ b = atAF (L.ksb s) i)
  /-- the same footprint from the state after the caller's restart write (no `stA curW` disjunct). -/
  w1 : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s5 (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
    (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = atAF (L.ksb s) i)
  capP : capA st s5 (cslotAddrA parent) = .Untyped frame 12#u64 4096#u64 false
  capD : capA st s5 (cslotAddrA dest) = .AsidPool frame base
  capK : ∀ y ∈ OS, y ≠ cslotAddrA parent → y ≠ cslotAddrA dest → capA st s5 y = capA st s y
  /-- (E0.5c) the revocable bits of the non-empty slots other than the destination are kept. -/
  revK : ∀ y ∈ OS, y ≠ cslotAddrA dest → capA st s y ≠ .Null → Fl4ProofsA64.P1.W7.R.ST.revA st s5 y = Fl4ProofsA64.P1.W7.R.ST.revA st s y
  tab : L.mem s5 (atAF (L.ksb s) i) = frame
  pool : ∀ lo : U64, lo.val < 512 → L.mem s5 (peAF frame lo) = 0#u64
  spec : ∃ (ms' : Fl4SpecA64.MachineState) (ko3 : Fl4SpecA64.KernelObject) (σ5 : Fl4SpecA64.State Unit),
    (∀ a, ms'.underlyingMemory a = σ1.machineState.underlyingMemory a ∨
      (ms'.underlyingMemory a = 0 ∧ specPtr frame ≤ a ∧ a ≤ specPtr frame + 2 ^ Fl4SpecA64.pageBits - 1)) ∧
    SpecSlotA (poolDelA σ1 ms' frame) (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) ∧
    SpecSlotA (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame) σ5 ∧
    WfKeepA (poolDelA σ1 ms' frame) (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) ∧
    WfKeepA (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame) σ5 ∧
    (∀ r cs, (poolDelA σ1 ms' frame).kheap parent.1 = some (.cnode r cs) →
      ko3 = .cnode r (Function.update cs parent.2 (some (absCapA (.Untyped frame 12#u64 4096#u64 false))))) ∧
    (∃ (ko5 : Fl4SpecA64.KernelObject) (b v : Bool),
      σ5 = insFinA (setObjA (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame) dest.1 ko5) parent dest b v ∧
      ∀ r cs, (poolRetA (setObjA (poolDelA σ1 ms' frame) parent.1 ko3) frame).kheap dest.1 = some (.cnode r cs) →
        ko5 = .cnode r (Function.update cs dest.2 (some (absCapA (.AsidPool frame base))))) ∧
    σ' = poolTabA σ5 i frame

set_option maxHeartbeats 8000000 in
/-- The 5-step `MakePool` perform tail refines `setThreadState .restart` +
`performAsidControlInvocation (.makePool (specPtr frame) dest parent (asidOfA base))`,
preserving `JAtZAX` at `Z' = { Z with Pp := insert frame Z.Pp, G := G' }`, `TreeA` on `OS`, and `CarryA`. -/
theorem makePool_perform_jA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    {parent dest : Fl4SpecA64.CslotPtr} {frame fi i base : U64}
    (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hcd : capA st s (cslotAddrA dest) = .Null)
    (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
    (hbase : base.val = i.val * 512) (hD : DeadDrop4KA Z H frame fi) :
    (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false)
      let s3 ← st.clear_free s2 frame 4096#u64
      let s4 ← cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest)
      let s5 ← vspace.set_asid_table st s4 i frame
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, a)) ⦃ res =>
        ∃ σ1, Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        ∃ σ' rv, (.ok rv, σ') ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit)
            (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run σ1).1 ∧
          ∃ Z' : XSetsA,
            res = (.Ok (), res.2.1, a) ∧
            Z' = { Z with Pp := insert frame Z.Pp, G := Z'.G } ∧
            JAtZAX (L := L) AR Z' res.2.1 a σ' m ∧
            TreeA st OS Z'.G.chains Z'.G.par res.2.1 ∧
            (CarryA Z (L.mem s) σ → CarryA Z' (L.mem res.2.1) σ') ∧
            MakePoolExpoA st H OS s res.2.1 σ1 σ' parent dest frame i base ∧
            ((MdbInvA st Z.G.chains Z.G.par s ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s ∧ HandlersActiveA st Z.G.chains s) →
              (MdbInvA st Z'.G.chains Z'.G.par res.2.1 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z'.G.chains res.2.1 ∧
                HandlersActiveA st Z'.G.chains res.2.1)) ⦄ := by
  have hO := E.sys.ent.os
  have hRev := E.sys.sysl.sys.stz.1.2.1
  have hpS := hAp.isSlot E.j.1.place
  have hdS := hAd.isSlot E.j.1.place
  have hpO : cslotAddrA parent ∈ OS := RS.sub _ hpS
  have hdO : cslotAddrA dest ∈ OS := RS.sub _ hdS
  have hwa0 : ∀ y : U64, wa y 0#u64 = y := fun y =>
    UScalar.eq_of_val_eq (by rw [wa_valP, show (0#u64 : U64).val = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by simpa using y.hBounds)])
  have hksDisj : (L.ksb s).val + ksSizeA ≤ frame.val ∨ frame.val + 4096 ≤ (L.ksb s).val := by
    have hks := (E.sys.sysl.sys.stz.2.2 _ hpO frame 12#u64 fi hcp).2
    have h12 : (12#u64 : U64).val = 12 := rfl
    rw [h12] at hks
    unfold ksSizeA
    rcases hks with h | h <;> [left; right] <;> omega
  have hfrAl : frame.val % 4096 = 0 := by
    have h1 := (E.sys.sysl.sys.ur _ hpO frame 12#u64 fi false hcp).1.1
    have h12 : (12#u64 : U64).val = 12 := rfl
    rw [h12] at h1; exact h1
  have hfrAl8 : Aligned frame := by unfold Aligned; omega
  have hfrFit : frame.val + 4096 ≤ 2 ^ 64 := by
    have hfl : frame.val < 2 ^ 64 := by simpa using frame.hBounds
    omega
  have hfrCan : CapRt.Canonical frame := by
    have w := CapRt.decodeF_encWf (L.mem s (cslotAddrA parent)).bv (L.mem s (wa (cslotAddrA parent) 8#u64)).bv
    have e : CapRt.decodeF (L.mem s (cslotAddrA parent)).bv (L.mem s (wa (cslotAddrA parent) 8#u64)).bv =
      .Untyped frame 12#u64 fi false := hcp
    rw [e] at w; exact w.1
  have hfrNz : frame ≠ 0#u64 := by
    have hpos : 0 < frame.val := E.sys.sysl.ly.ut0 _ hpO frame 12#u64 fi hcp
    intro h; rw [h] at hpos; simp at hpos
  have hdisj : ∀ p bytes, JointObjectA Z H p bytes → p.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ p.val :=
    fun p bytes hp => by
      exact E.objAlloc.disjoint_of_drop hpO hcp hD hp
  -- Step 1: `sched.set_thread_state TS_RESTART`
  obtain ⟨Rp, Nt, extra, sp, hPpl⟩ := RS.pl
  obtain ⟨xT, hkT, hst, hset, E1, -, hOS1, -, -⟩ := E.restartA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
  rw [hst, bind_ok]
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread xT .restart
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s1 := treeA_of_mem hTr hOS1
  have hks1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
  have hcp1 : capA st s1 (cslotAddrA parent) = .Untyped frame 12#u64 fi false := by
    rw [hOS1.capA hpO, hcp]
  have hcd1 : capA st s1 (cslotAddrA dest) = .Null := by
    rw [hOS1.capA hdO, hcd]
  have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := fun y hy hn => by
    rw [hOS1.capA hy]; exact hnul y hy hn
  have hnd1 : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA parent) :=
    cdt.ensure_no_children.noDesc hO hTr hpO hcp (hRev _ hpO (by rw [hcp]; rfl)) hnc
  -- Spec step 2a: `deleteObjects (specPtr frame) pageBits`
  have hspAl8 : (specPtr frame).toNat % 8 = 0 := by
    have := specPtr_mod frame (n := 3) (by omega)
    simpa [show 2 ^ 3 = 8 by decide, show frame.val % 8 = 0 by omega] using this
  have hfitSp : (specPtr frame).toNat + 2 ^ 12 ≤ 2 ^ 64 := by
    obtain ⟨_, _, hwf0, _⟩ := StateRelA.getAbsA E.j.1.st hAp
    change CapWfA (capA st s (cslotAddrA parent)) at hwf0
    rw [hcp] at hwf0
    exact spNoOv_fitA (by omega) hwf0
  obtain ⟨ms', hdel, hdelUm⟩ := deleteObjects_exA (specPtr frame) Fl4SpecA64.pageBits hspAl8 hfitSp (by decide) (by decide) σ1
  set Dset : Set Fl4SpecA64.ObjRef := {q | specPtr frame ≤ q ∧ q ≤ specPtr frame + 2 ^ Fl4SpecA64.pageBits - 1}
  set σ2 : Fl4SpecA64.State Unit := Fl4SpecA64.detype Dset { σ1 with machineState := ms' }
  have hdet_inv : ∀ q ko, σ2.kheap q = some ko → σ1.kheap q = some ko := fun q ko h => by
    by_cases hd : q ∈ Dset
    · simp [σ2, Fl4SpecA64.detype, hd] at h
    · simpa [σ2, Fl4SpecA64.detype, hd] using h
  have hkh2_eq : ∀ p bytes, 0 < bytes → JointObjectA Z H p bytes → σ2.kheap (specPtr p) = σ1.kheap (specPtr p) := by
    intro p bytes hb hp
    have hnot : specPtr p ∉ Dset := not_mem_detype_of_disjA hb hfrAl hfrFit (hdisj p bytes hp)
    simp [σ2, Fl4SpecA64.detype, hnot]
  have hkh2_sc : ∀ c ∈ Z.C, σ2.kheap (scRenA m c) = σ1.kheap (scRenA m c) := by
    intro c hc
    unfold scRenA
    by_cases he : specPtr c = m.idleScOf m.curCore
    · rw [if_pos he]
      have hnot : Fl4SpecA64.idleScPtr ∉ Dset := by
        have h := not_mem_detype_of_disjA (p := fl4Ptr Fl4SpecA64.idleScPtr) (bytes := 4096) (by omega) hfrAl hfrFit
          (hdisj _ 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))
        simpa [Dset, Fl4SpecA64.pageBits, specPtr_fl4Ptr] using h
      simp [σ2, Fl4SpecA64.detype, hnot]
    · rw [if_neg he]
      exact hkh2_eq c (2 ^ H.scBits c) (Nat.pos_of_ne_zero (by positivity))
        (JointObjectA.of_sc (E.scs.symm ▸ hc))
  -- Step 2b: `obj.Slot.set_cap parent (.Untyped frame 12 4096 false)`
  have hwUt : CapRt.EncWf (.Untyped frame 12#u64 4096#u64 false) :=
    ⟨hfrCan, by decide⟩
  set s2 := L.wr (L.wr s1 (cslotAddrA parent) ⟨(CapRt.encodeF (.Untyped frame 12#u64 4096#u64 false)).1⟩)
    (wa (cslotAddrA parent) 8#u64) ⟨(CapRt.encodeF (.Untyped frame 12#u64 4096#u64 false)).2⟩
  have hsc_eq : obj.Slot.set_cap st (cslotAddrA parent) s1 (.Untyped frame 12#u64 4096#u64 false) = ok s2 :=
    set_cap_eq (CapRt.encode_eq _)
  rw [hsc_eq, bind_ok]
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := setcap_ut_treeA hO hTr1 hpO hcp1
  have hks2 : L.ksb s2 = L.ksb s := by simp [s2, hks1]
  have hcpu2 : L.cpu s2 = L.cpu s := by simp [s2, hcpu1]
  have hfr2 := setcap_frA hO hpO hwUt hsc_eq
  have hcp2 : capA st s2 (cslotAddrA parent) = .Untyped frame 12#u64 4096#u64 false := hfr2.1
  have hko2 : ∀ y ∈ OS, y ≠ cslotAddrA parent → capA st s2 y = capA st s1 y := hfr2.2
  have hne_pd : cslotAddrA dest ≠ cslotAddrA parent := fun e => by rw [e, hcp1] at hcd1; cases hcd1
  have hcd2 : capA st s2 (cslotAddrA dest) = .Null := by rw [hko2 _ hdO hne_pd, hcd1]
  -- Spec step 2c: `getCap parent` + `setCap (maxFreeIndexUpdate pcap) parent` on `σ2`
  have hR_detype : StateRelA Z.th (L.mem s1) σ2 := by
    refine ⟨fun p r hp => ?_, fun p hp => ?_⟩
    · obtain ⟨cs, hk, hw, hs⟩ := E1.j.1.st.cnode p r hp
      exact ⟨cs, by rw [hkh2_eq p (ObjKindA.cnode r).size (by simp [ObjKindA.size])
        (Or.inr (Or.inr (Or.inl ⟨.cnode r, hp, rfl⟩)))]; exact hk, hw, hs⟩
    · obtain ⟨t, hk, hs⟩ := E1.j.1.st.tcb p hp
      exact ⟨t, by rw [hkh2_eq p ObjKindA.tcb.size (by decide)
        (Or.inr (Or.inr (Or.inl ⟨.tcb, hp, rfl⟩)))]; exact hk, hs⟩
  obtain ⟨ap, hgp2, hpr2⟩ := hR_detype.getAbsA hAp
  have hap_eq : ap = .untypedCap false (specPtr frame) 12 fi.val := by
    have h := hpr2.2; change CapEqA (capA st s1 (cslotAddrA parent)) ap at h
    rw [hcp1] at h; exact h.symm
  have hmax_eq : Fl4SpecA64.maxFreeIndexUpdate ap = absCapA (.Untyped frame 12#u64 4096#u64 false) := by
    rw [hap_eq]; rfl
  obtain ⟨ko3, hset3, hR3, hSS3, hSh3⟩ := StateRelA.setAbsShapeA (mem' := L.mem s2) hR_detype (hks1 ▸ E1.j.1.place) hAp
    (a := Fl4SpecA64.maxFreeIndexUpdate ap)
    (by
      show CapRelA (capA st s2 _) _
      rw [hcp2, hmax_eq]
      have hwf : CapWfA (.Untyped frame 12#u64 4096#u64 false) := by
        have h := hpr2.1; change CapWfA (capA st s1 (cslotAddrA parent)) at h
        rw [hcp1] at h; exact h
      exact ⟨hwf, CapEqA.of_abs rfl⟩)
    (fun y hy hne => hko2 y (RS.sub y hy) hne)
  set σ3 : Fl4SpecA64.State Unit := setObjA σ2 parent.1 ko3
  -- Step 3: `st.clear_free s2 frame 4096#u64` (`L.zr s2 frame 4096#u64`)
  rw [L.clear_free_eq, bind_ok]
  set s3 := L.zr s2 frame 4096#u64
  have hks3 : L.ksb s3 = L.ksb s := by simp [s3, hks2]
  have hcpu3 : L.cpu s3 = L.cpu s := by simp [s3, hcpu2]
  have hzr_off : ∀ b, Aligned b → ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) → L.mem s3 b = L.mem s2 b := by
    intro b hal hoff
    have h4096 : (4096#u64 : U64).val = 4096 := rfl
    rw [L.mem_zr s2 frame 4096#u64 b hfrAl8 (by decide) (by rw [h4096]; exact hfrFit) hal,
      if_neg (by rw [h4096]; exact hoff)]
  have hzr_in : ∀ lo : U64, lo.val < 512 → L.mem s3 (peAF frame lo) = 0#u64 := by
    intro lo hlo
    have hv := peAF_valA hfrFit hlo
    have hal : Aligned (peAF frame lo) := by unfold Aligned; omega
    have h4096 : (4096#u64 : U64).val = 4096 := rfl
    rw [L.mem_zr s2 frame 4096#u64 (peAF frame lo) hfrAl8 (by decide) (by rw [h4096]; exact hfrFit) hal,
      if_pos (by rw [h4096]; omega)]
  have hzr_slot : ∀ y, IsSlotA Z.th y → ∀ k : U64, k.val < 32 → k.val % 8 = 0 →
      L.mem s3 (wa y k) = L.mem s2 (wa y k) := fun y hy k hk hk8 => by
    have hal : Aligned (wa y k) := hO.al (RS.sub y hy) hk hk8
    exact hzr_off (wa y k) hal (isSlot_off_frameA hk E.j.1.place hdisj hy)
  have hcap3_is : ∀ y, IsSlotA Z.th y → capA st s3 y = capA st s2 y := fun y hy => by
    unfold capA
    have h0 := hzr_slot y hy 0#u64 (by decide) (by decide)
    have h8 := hzr_slot y hy 8#u64 (by decide) (by decide)
    rw [hwa0] at h0; rw [h0, h8]
  have hcap3_all : ∀ y ∈ OS, capA st s3 y = capA st s2 y := fun y hy => by
    by_cases his : IsSlotA Z.th y
    · exact hcap3_is y his
    · have h2nul : capA st s2 y = .Null := by
        have hyx : y ≠ cslotAddrA parent := fun e => his (e ▸ hpS)
        rw [hko2 y hy hyx]; exact hnul1 y hy his
      rw [h2nul]
      have hal0 := hO.al0 hy
      have h4096 : (4096#u64 : U64).val = 4096 := rfl
      by_cases hin : frame.val ≤ y.val ∧ y.val < frame.val + 4096
      · unfold capA
        rw [L.mem_zr s2 frame 4096#u64 y hfrAl8 (by decide) (by rw [h4096]; exact hfrFit) hal0,
          if_pos (by rw [h4096]; exact hin)]
        rfl
      · have hy0 : L.mem s3 y = L.mem s2 y := hzr_off y hal0 hin
        unfold capA at h2nul ⊢
        rw [hy0]
        have hnull : ∀ w1, CapRt.decodeF (L.mem s2 y).bv w1 = .Null := by
          intro w1; unfold CapRt.decodeF at h2nul ⊢
          generalize ((L.mem s2 y).bv >>> 59).toNat = tag at h2nul ⊢
          rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
          all_goals first | rfl | cases h2nul | (cases h58 : (L.mem s2 y).bv.getLsbD 58 <;> (simp only [h58, Bool.false_eq_true, ↓reduceIte] at h2nul; cases h2nul))
        exact hnull _
  have hTr3 : TreeA st OS Z.G.chains Z.G.par s3 := by
    have hmem3 : ∀ y ∈ Z.G.chains.flatten, L.mem s3 y = L.mem s2 y ∧ L.mem s3 (wa y 8#u64) = L.mem s2 (wa y 8#u64) ∧
        L.mem s3 (wa y 16#u64) = L.mem s2 (wa y 16#u64) ∧ L.mem s3 (wa y 24#u64) = L.mem s2 (wa y 24#u64) := by
      intro y hy
      have ⟨hyO, hyNe⟩ := (hTr2.lk.members y).1 hy
      have hyIs : IsSlotA Z.th y := by
        by_contra hn
        have hyx : y ≠ cslotAddrA parent := fun e => hn (e ▸ hpS)
        rw [hko2 y hyO hyx, hnul1 y hyO hn] at hyNe; exact hyNe rfl
      refine ⟨?_, hzr_slot y hyIs 8#u64 (by decide) (by decide),
        hzr_slot y hyIs 16#u64 (by decide) (by decide), hzr_slot y hyIs 24#u64 (by decide) (by decide)⟩
      simpa [hwa0] using hzr_slot y hyIs 0#u64 (by decide) (by decide)
    refine ⟨⟨hTr2.lk.nodup, hTr2.lk.ne_nil,
      fun c hc i a b ha hb => by
        have hma := List.mem_flatten.2 ⟨c, hc, List.mem_of_getElem? ha⟩
        have hmb := List.mem_flatten.2 ⟨c, hc, List.mem_of_getElem? hb⟩
        have hch := hTr2.lk.chain c hc i a b ha hb
        exact ⟨by unfold NxA at *; rw [(hmem3 _ hma).2.2.2]; exact hch.1,
          by rw [(hmem3 _ hmb).2.2.1]; exact hch.2⟩,
      fun c hc a ha => by
        have hm := List.mem_flatten.2 ⟨c, hc, List.mem_of_head? ha⟩
        rw [(hmem3 _ hm).2.2.1]; exact hTr2.lk.head c hc a ha,
      fun c hc a ha => by
        have hm := List.mem_flatten.2 ⟨c, hc, List.mem_of_getLast? ha⟩
        unfold NxA; rw [(hmem3 _ hm).2.2.2]; exact hTr2.lk.last c hc a ha,
      fun y => by rw [hTr2.lk.members y]; constructor <;> rintro ⟨hy, hn⟩ <;>
        exact ⟨hy, by rwa [hcap3_all y hy] at *⟩⟩,
      hTr2.tree, ?_⟩
    refine ⟨fun y hy hp => by rw [hcap3_all y hy] at hp ⊢; exact hTr2.ut.reg y hy hp,
      fun u hu p b i d hc y hd => by
        rw [hcap3_all u hu] at hc; rw [hcap3_all y (desc_in hTr2.parIn hd).1]
        exact hTr2.ut.inc u hu p b i d hc y hd,
      fun u hu p b i d hc y hy hp => by
        rw [hcap3_all u hu] at hc ⊢; rw [hcap3_all y hy] at hp ⊢
        exact hTr2.ut.noov u hu p b i d hc y hy hp,
      fun u1 hu1 u2 hu2 hne p b i1 i2 d1 d2 h1 h2 => by
        rw [hcap3_all u1 hu1] at h1; rw [hcap3_all u2 hu2] at h2
        exact hTr2.ut.excl u1 hu1 u2 hu2 hne p b i1 i2 d1 d2 h1 h2,
      fun u hu p b i d hc => by rw [hcap3_all u hu] at hc; exact hTr2.ut.fib u hu p b i d hc,
      fun u hu p b i d hc y hy hyu hp hnd => by
        rw [hcap3_all u hu] at hc hnd; rw [hcap3_all y hy] at hp hnd
        exact hTr2.ut.drange u hu p b i d hc y hy hyu hp hnd,
      fun u y hd hu => by
        have ⟨hyO, huO⟩ := desc_in hTr2.parIn hd
        rw [hcap3_all y hyO] at hu; rw [hcap3_all u huO]
        exact hTr2.ut.anc u y hd hu⟩
  -- Spec step 3b: `retypeRegion (specPtr frame) 1 0 (.archObject .asidPoolObj) false` on `σ3`
  set σ4 : Fl4SpecA64.State Unit :=
    { σ3 with kheap := Function.update σ3.kheap (specPtr frame) (some (.archObj (.asidPool fun _ => none))) }
  have hret4 := retypeRegion_asidPool_memA (specPtr frame) σ3
  have hkh4_ne : ∀ p bytes, 0 < bytes → JointObjectA Z H p bytes → specPtr p ≠ specPtr frame := by
    intro p bytes hb hp e
    have hp_eq : p = frame := specPtr_inj e
    subst hp_eq
    rcases hdisj p bytes hp with h | h <;> omega
  have hR4 : StateRelA Z.th (L.mem s3) σ4 := by
    refine ⟨fun p r hp => ?_, fun p hp => ?_⟩
    · obtain ⟨cs, hk, hw, hs⟩ := hR3.cnode p r hp
      have hne := hkh4_ne p (ObjKindA.cnode r).size (by simp [ObjKindA.size])
        (Or.inr (Or.inr (Or.inl ⟨.cnode r, hp, rfl⟩)))
      refine ⟨cs, by simp [σ4, Function.update_of_ne hne, hk], hw, fun bs hbs => ?_⟩
      have hslot : IsSlotA Z.th (slotAddrA (specPtr p) (Fl4SpecA64.ofBl bs)) := by
        have hAb : AbsSlotA Z.th (specPtr p, bs) := ⟨p, rfl, Or.inl (by rw [hbs]; exact hp)⟩
        exact hAb.isSlot E.j.1.place
      have hc := hcap3_is _ hslot
      change capAtA (L.mem s3) _ = capAtA (L.mem s2) _ at hc
      unfold SlotRelA; rw [hc]; exact hs bs hbs
    · obtain ⟨t, hk, hs⟩ := hR3.tcb p hp
      have hne := hkh4_ne p ObjKindA.tcb.size (by decide) (Or.inr (Or.inr (Or.inl ⟨.tcb, hp, rfl⟩)))
      refine ⟨t, by simp [σ4, Function.update_of_ne hne, hk], fun bs hbs => ?_⟩
      have hslot : IsSlotA Z.th (slotAddrA (specPtr p) (BitVec.ofNat 64 bs)) :=
        ⟨p, Or.inr ⟨hp, bs, hbs, rfl⟩⟩
      have hc := hcap3_is _ hslot
      change capAtA (L.mem s3) _ = capAtA (L.mem s2) _ at hc
      unfold SlotRelA; rw [hc]; exact hs bs hbs
  have hcp3 : capA st s3 (cslotAddrA parent) = .Untyped frame 12#u64 4096#u64 false := by
    rw [hcap3_is _ hpS, hcp2]
  have hcd3 : capA st s3 (cslotAddrA dest) = .Null := by
    rw [hcap3_is _ hdS, hcd2]
  have hnul3 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s3 y = .Null := fun y hy hn => by
    rw [hcap3_all y hy]
    have hyx : y ≠ cslotAddrA parent := fun e => hn (e ▸ hpS)
    rw [hko2 y hy hyx]; exact hnul1 y hy hn
  have hrv3_slot : ∀ y, IsSlotA Z.th y → L.mem s3 (wa y 24#u64) = L.mem s1 (wa y 24#u64) := fun y hy => by
    rw [hzr_slot y hy 24#u64 (by decide) (by decide)]
    have ha0 := hO.al0 hpO
    have ha8 := hO.al hpO (k := 8#u64) (by simp) (by simp)
    have hay := hO.al (RS.sub y hy) (k := 24#u64) (by simp) (by simp)
    have hyO := RS.sub y hy
    have hfitp := hO.fit _ hpO; have hfity := hO.fit y hyO
    have hy24 : (wa y 24#u64).val = y.val + 24 := by
      rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hp8 : (wa (cslotAddrA parent) 8#u64).val = (cslotAddrA parent).val + 8 := by
      rw [wa_valP, show (8#u64 : U64).val = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hne8 : (wa (cslotAddrA parent) 8#u64).val ≠ (wa y 24#u64).val := by
      rw [hp8, hy24]
      by_cases e : cslotAddrA parent = y
      · rw [e]; omega
      · rcases hO.disj _ hpO y hyO e with hd | hd <;> omega
    have hne0 : (cslotAddrA parent).val ≠ (wa y 24#u64).val := by
      rw [hy24]
      by_cases e : cslotAddrA parent = y
      · rw [e]; omega
      · rcases hO.disj _ hpO y hyO e with hd | hd <;> omega
    rw [L.mem_wr_ne ha8 hay hne8, L.mem_wr_ne ha0 hay hne0]
  have hC4 : CdtRelA st Z.th s3 σ4 Z.G := by
    have hcdt_eq : σ4.cdt = σ1.cdt ∧ σ4.isOriginalCap = σ1.isOriginalCap := ⟨rfl, rfl⟩
    refine ⟨hTr3.sub (fun y hy => RS.sub y hy) hnul3,
      fun sl hsl => by rw [hcdt_eq.1]; exact E1.j.1.cdt.cdt sl hsl,
      fun sl q hq => by rw [hcdt_eq.1] at hq; exact E1.j.1.cdt.cdt_slot sl q hq,
      fun sl hsl => by
        rw [hcdt_eq.2, E1.j.1.cdt.orig sl hsl]
        unfold revA; rw [hrv3_slot _ (hsl.isSlot E.j.1.place)],
      E1.j.1.cdt.par_slot,
      fun a p hp => by
        have hpIs : IsSlotA Z.th p := by
          have ⟨pa, hpa⟩ := hTr3.tree.par_mem a p hp
          have ⟨_, hne⟩ := (hTr3.lk.members p).1 hpa
          by_contra hn; exact hne (hnul3 p ((hTr3.lk.members p).1 hpa).1 hn)
        unfold revA; rw [hrv3_slot p hpIs]; exact E1.j.1.cdt.prev a p hp⟩
  -- Step 4: `cdt.insert s3 (.AsidPool frame base) parent dest`
  have hbaseWf : CapWfA (.AsidPool frame base) := by
    change base.val < 2 ^ 16 ∧ base.val % 512 = 0; omega
  have hwAp : CapRt.EncWf (.AsidPool frame base) := hfrCan
  have hSBK : SameBadgeKindA (.AsidPool frame base) (capA st s3 (cslotAddrA parent)) := by
    rw [hcp3]; simp [SameBadgeKindA]
  have horig4 : σ4.isOriginalCap parent = true := by
    have h1 : σ4.isOriginalCap parent = σ1.isOriginalCap parent := rfl
    rw [h1, E1.j.1.cdt.orig parent hAp]
    have hr1 : revA (L.mem s1) (cslotAddrA parent) = revA (L.mem s) (cslotAddrA parent) := by
      unfold revA; rw [(hOS1 _ hpO).2.2.2]
    rw [hr1]
    exact revA_of_revocableA (E.sys.sysl.sys.stz.1.2.1 _ hpO (by rw [hcp]; rfl))
  have hInsB : insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))) = true := by
    rw [hcp3]
    unfold insBA
    rw [horig4]
    simp only [absCapA, Fl4SpecA64.shouldBeParentOf, Fl4SpecA64.sameRegionAs,
      Fl4SpecA64.isPhysical, Fl4SpecA64.objRefOf, Fl4SpecA64.aobjRef, Fl4SpecA64.ArchCap.acapObj,
      Fl4SpecA64.the, Fl4SpecA64.objSize, Fl4SpecA64.archObjSize, Fl4SpecA64.pageBits,
      decide_eq_true_eq, true_and, and_true]
    have hspAl : (specPtr frame).toNat % 4096 = 0 := by
      have := specPtr_mod frame (n := 12) (by omega)
      simpa [show 2 ^ 12 = 4096 by decide, hfrAl] using this
    have hspLt : (specPtr frame).toNat < 2 ^ 64 := (specPtr frame).isLt
    have hspFit : (specPtr frame).toNat + 4096 ≤ 2 ^ 64 := by omega
    have h4096 : (specPtr frame + (1 : BitVec 64) <<< 12 - 1).toNat = (specPtr frame).toNat + 4095 := by
      have hsub : specPtr frame + (1 : BitVec 64) <<< 12 - 1 = specPtr frame + 4095#64 := by
        rw [add_sub_assoc]; rfl
      rw [hsub, BitVec.toNat_add, show (4095#64 : BitVec 64).toNat = 4095 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hpow1 : (↑(1 <<< 12 : Nat) : BitVec 64) = (1 : BitVec 64) <<< 12 := by decide
    have hpow2 : (1 : BitVec 64) <<< (12#u64 : U64).val = (1 : BitVec 64) <<< 12 := rfl
    rw [hpow1, hpow2]
    refine ⟨rfl, BitVec.le_refl _, ?_, BitVec.le_refl _⟩
    rw [BitVec.le_def, h4096]; omega
  -- Track `capInsert` refinement, `TreeA` (via `UtInvA.insK`), and `WritesIn` on `OS_is`
  have hsn3 : capA st s3 (cslotAddrA parent) ≠ .Null := by rw [hcp3]; intro h; cases h
  have hpG3 : cslotAddrA parent ∈ Z.G.chains.flatten := (hTr3.lk.members _).2 ⟨hpO, hsn3⟩
  have hdG3 : cslotAddrA dest ∉ Z.G.chains.flatten := fun hm => ((hTr3.lk.members _).1 hm).2 hcd3
  have hpd3 : cslotAddrA parent ≠ cslotAddrA dest := fun e => hdG3 (e ▸ hpG3)
  have hne_slot : parent ≠ dest := fun e => hpd3 (by rw [e])
  set OS_is : Set U64 := {y ∈ OS | IsSlotA Z.th y}
  have hO_is : OSOK H.tcbs {b | InOS OS_is b} ∅ OS_is :=
    ⟨fun x hx => by
      have hfit := hO.fit x hx.1
      refine ⟨(hO.slot x hx.1).1, fun o ho _ => Or.inr ⟨⟨x, hx, ?_, ?_⟩, Set.notMem_empty _⟩⟩
      · rw [wa_valP, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [wa_valP, Nat.mod_eq_of_lt (by omega)]; omega,
     fun x hx => hO.fit x hx.1, fun x hx y hy => hO.disj x hx.1 y hy.1, fun x hx => hO.nz x hx.1⟩
  have hInsAll : cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest) ⦃ s4 =>
      (∃ σ5, ((), σ5) ∈ (Fl4SpecA64.capInsert (Z := Unit) (absCapA (.AsidPool frame base)) parent dest σ4).1 ∧
        StateRelA Z.th (L.mem s4) σ5 ∧
        CdtRelA st Z.th s4 σ5 (insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
          (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))) ∧
        TreeA st OS (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains)
          (insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
            (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))).par s4 ∧
        SpecSlotA σ4 σ5 ∧ WfKeepA σ4 σ5 ∧
          ∃ (ko5 : Fl4SpecA64.KernelObject) (b v : Bool), σ5 = insFinA (setObjA σ4 dest.1 ko5) parent dest b v ∧
            ∀ r cs, σ4.kheap dest.1 = some (.cnode r cs) →
              ko5 = .cnode r (Function.update cs dest.2 (some (absCapA (.AsidPool frame base))))) ∧
      WritesIn st s3 s4 (W7.CapW H.tcbs {b | InOS OS_is b} ∅) ∧
      (∀ y ∈ OS, y ≠ cslotAddrA dest → capA st s4 y = capA st s3 y) ∧
      capA st s4 (cslotAddrA dest) = .AsidPool frame base ∧
      (∀ y ∈ OS, y ≠ cslotAddrA dest → Fl4ProofsA64.P1.W7.R.ST.revA st s4 y = Fl4ProofsA64.P1.W7.R.ST.revA st s3 y) ⦄ := by
    unfold cdt.insert; rw [capA_eq, bind_ok]
    have F3 := hTr3.lk.lkF hO.nz
    have inOS3 : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hTr3.lk.members y).1 hy).1
    have inOSis3 : ∀ y ∈ Z.G.chains.flatten, y ∈ OS_is := fun y hy => by
      have ⟨hyO, hyNe⟩ := (hTr3.lk.members y).1 hy
      refine ⟨hyO, ?_⟩; by_contra hn; exact hyNe (hnul3 y hyO hn)
    have hNm3 : NxA st s3 (cslotAddrA parent) ≠ 0#u64 → NxA st s3 (cslotAddrA parent) ∈ Z.G.chains.flatten :=
      F3.nxm _ hpG3
    have hNd3 : NxA st s3 (cslotAddrA parent) ≠ cslotAddrA dest := fun e => by
      have h1 : NxA st s3 (cslotAddrA parent) ≠ 0#u64 := fun e0 => hO.nz _ hdO (e ▸ e0)
      exact hdG3 (e ▸ hNm3 h1)
    have hlr0 := cdt.insert_with_cap.lr hO (LR.self s3) hpO hdO hpd3 (hcO _ hdO) rfl hsn3 hwAp
      (fun h => inOS3 _ (hNm3 h))
    have hlr := cdt.insert_with_cap.lrF hO_is (LR.self s3) ⟨hpO, hpS⟩ ⟨hdO, hdS⟩ hpd3 (hcO _ hdO) rfl hsn3 hwAp
      (fun h => inOSis3 _ (hNm3 h))
    have hwk := insWC_walkA hO hpO hdO hpd3 rfl hwAp (fun h => inOS3 _ (hNm3 h))
    obtain ⟨asc, hgs, hsrel⟩ := hR4.getAbsA hAp
    obtain ⟨adc, hgd, hdrel⟩ := hR4.getAbsA hAd
    have hadc : adc = .nullCap := by
      have h := hdrel.2; change CapEqA (capA st s3 (cslotAddrA dest)) adc at h
      rw [hcd3] at h; exact h.symm
    subst hadc
    have hasc : asc = absCapA (capA st s3 (cslotAddrA parent)) := by
      have h := hsrel.2; change CapEqA (capA st s3 (cslotAddrA parent)) asc at h
      rw [hcp3] at h ⊢; exact h.symm
    subst hasc
    have hP3 : PlaceA Z.th (L.ksb s3) := hks3 ▸ E.j.1.place
    have hnotFull : ¬ FullCondA (capA st s3 (cslotAddrA parent)) (.AsidPool frame base) := by
      rw [hcp3]; unfold FullCondA; simp
    have hv : revFA (.AsidPool frame base) (capA st s3 (cslotAddrA parent)) =
        decide (Fl4SpecA64.isCapRevocable (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent)))) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact revFA_spec _ _ hSBK hbaseWf
    refine WP.spec_mono (WP.spec_and (WP.spec_and hlr hlr0) hwk) ?_
    rintro s4 ⟨⟨h1, ⟨hL, ed, -, ns, ek, -⟩⟩, hb, hdb, -, hnf⟩
    have hkeep4 : ∀ y ∈ OS, y ≠ cslotAddrA dest → capA st s4 y = capA st s3 y := fun y hy hne => by
      by_cases e : y = cslotAddrA parent
      · rw [e]; exact hnf hnotFull
      · exact ek y hy e hne
    have hLk4 : MdbLk st OS (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains) s4 := by
      refine hTr3.lk.ins hO.nz hpG3 hdO hcd3 (by rw [ed]; intro h; cases h)
        (fun y hy hyd => by rw [hkeep4 y hy hyd])
        (by rw [(hL _ hpO).2]; simp)
        (by rw [(hL _ hdO).1]; simp [hNd3.symm])
        (by rw [(hL _ hdO).2]; simp [hpd3.symm])
        (fun hN => by rw [(hL _ (inOS3 _ (hNm3 hN))).1]; simp [hN])
        (fun y hy h1 h2 => by rw [(hL y hy).2]; simp [h1, h2])
        (fun y hy h1 h2 => by rw [(hL y hy).1]; simp [h1, h2])
    have hUt4 : UtInvA st OS (Function.update Z.G.par (cslotAddrA dest) (some (cslotAddrA parent))) s4 := by
      refine UtInvA.insK hTr3.ut hTr3.parIn hpO hdO hpd3
        (fun z e => hdG3 (hTr3.tree.par_mem z _ e).2)
        (by cases e : Z.G.par (cslotAddrA dest) with
          | none => rfl
          | some q => exact absurd (hTr3.tree.par_mem _ q e).1 hdG3)
        hkeep4 hcp3 (by decide)
        (by rw [ed]; exact physA_ap _ _)
        (by rw [ed]; rfl)
        (by rw [ed, hcp3]; unfold baseA; rw [ptrA_ap, ptrA_ut])
        (by rw [ed, hcp3]; unfold topA; rw [ptrA_ap, ptrA_ut, sizeA_ap, sizeA_ut]; simp [fl4_abi.consts.bits.ASID_POOL])
        hnd1
    have hT4 : TreeA st OS (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains)
        (insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
          (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))).par s4 := by
      rw [hInsB]; simp only [insGA, ite_true]
      exact ⟨hLk4, by rw [insG_eq]; exact hTr3.tree.insert hpG3 hdG3 (Or.inl rfl), hUt4⟩
    have hsetUt4 : ((), σ4) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit)
        (absCapA (capA st s3 (cslotAddrA parent))) (absCapA (.AsidPool frame base)) parent σ4).1 := by
      unfold Fl4SpecA64.setUntypedCapAsFull
      rw [if_neg (fun h => hnotFull ((utCondA_iff _ _).1 h))]
      exact Set.mem_singleton _
    obtain ⟨ko5, hset5, hR5, hSS5, hSh5⟩ := StateRelA.setAbsShapeA (mem' := L.mem s4) hR4 hP3 hAd
      (a := absCapA (.AsidPool frame base))
      (by show CapRelA (capA st s4 _) _; rw [ed]; exact ⟨hbaseWf, CapEqA.of_abs rfl⟩)
      (fun y hy hne => hkeep4 y (RS.sub y hy) hne)
    have hmem5 := capInsert_memA hgs hgd hsetUt4 hset5
    let σ5 := insFinA (setObjA σ4 dest.1 ko5) parent dest
      (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))
      (decide (Fl4SpecA64.isCapRevocable (absCapA (.AsidPool frame base))
        (absCapA (capA st s3 (cslotAddrA parent)))))
    have hC5 : CdtRelA st Z.th s4 σ5 (insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
        (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))) := by
      refine CdtRelA.insertA hP3 hC4 hAp hAd _ (decide (Fl4SpecA64.isCapRevocable (absCapA (.AsidPool frame base))
        (absCapA (capA st s3 (cslotAddrA parent))))) ?_ (by simp [σ5, insFinA, setObjA]) (by simp [σ5, insFinA, setObjA]) ?_ hne_slot
        (fun h => by unfold insBA at h; exact (of_decide_eq_true h).1)
        (fun sl h => hdG3 (hC4.tree.tree.par_mem _ _
          (by have e := hC4.cdt sl (hC4.cdt_slot sl _ h).1; rw [h] at e; rw [← e]; rfl)).2)
      · refine hT4.sub (fun y hy => RS.sub y hy) fun y hy hn' => ?_
        have f2 : y ≠ cslotAddrA dest := fun e => hn' (e ▸ hdS)
        rw [hkeep4 y hy f2]; exact hnul3 y hy hn'
      · intro sl hsl
        by_cases e : sl = dest
        · rw [if_pos e, e, ← hv]; exact revA_of_val hdb
        · rw [if_neg e]
          exact revA_of_keep (hb _ (RS.sub _ (hsl.isSlot hP3)) (fun h => e (cslotAddrA_inj hP3 hsl hAd h)))
    exact ⟨⟨_, hmem5, hR5.of_kheap rfl, hC5, hT4, hSS5.trans (SpecSlotA.insFin _ _ _ _ _),
        (setCap_wfA _ _ _ _ hset5).trans (WfKeepA.of_kheap rfl), ko5, _, _, rfl, hSh5⟩,
      h1.1, hkeep4, ed, fun y hy hne => by
        have hbk := hb y hy hne
        unfold Fl4ProofsA64.P1.W7.R.ST.revA
        exact congrArg (fun w => w != 0#u64) hbk⟩
  -- J5 (group J5): the chain facts at `s3`, across the insert
  have hrev0 : Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA parent) = true :=
    revA_of_revocableA (hRev _ hpO (by rw [hcp]; rfl))
  have hmemSl : ∀ y ∈ Z.G.chains.flatten, IsSlotA Z.th y := fun y hy => by
    by_contra hn
    exact ((hTr.lk.members y).1 hy).2 (hnul y ((hTr.lk.members y).1 hy).1 hn)
  have h24_3 : ∀ y, IsSlotA Z.th y → L.mem s3 (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy =>
    (hzr_slot y hy 24#u64 (by decide) (by decide)).trans
      (((set_cap_links hO hpO y (RS.sub y hy)).2).trans (hOS1 y (RS.sub y hy)).2.2.2)
  have hcapS3 : ∀ y ∈ Z.G.chains.flatten, y ≠ cslotAddrA parent → capA st s3 y = capA st s y := fun y hy hne => by
    have hyO := ((hTr.lk.members y).1 hy).1
    rw [hcap3_all y hyO, hko2 y hyO hne, hOS1.capA hyO]
  have hJ3 : (MdbInvA st Z.G.chains Z.G.par s ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s ∧ HandlersActiveA st Z.G.chains s) →
      MdbInvA st Z.G.chains Z.G.par s3 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s3 := fun hJ =>
    poolJ5_keepA hTr.lk hTr.tree hJ.1 hJ.2.1 (src := cslotAddrA parent) (p := frame) (sb := 12#u64) (i := fi)
      (i' := 4096#u64) (d := false) (d' := false) hcapS3 hcp hcp3 (fun y hy => h24_3 y (hmemSl y hy))
  have hrev3 : Fl4ProofsA64.P1.W7.R.ST.revA st s3 (cslotAddrA parent) = true := by
    rw [revA_congr (h24_3 _ hpS)]; exact hrev0
  have hInsJ5 : (MdbInvA st Z.G.chains Z.G.par s ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s ∧ HandlersActiveA st Z.G.chains s) →
      cdt.insert st s3 (.AsidPool frame base) (cslotAddrA parent) (cslotAddrA dest) ⦃ s4 =>
        MdbInvA st (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains)
          (insParA Z.G.par (cslotAddrA parent) (cslotAddrA dest) true) s4 ∧
        Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains) s4 ⦄ := fun hJ => by
    obtain ⟨hI3, hR3⟩ := hJ3 hJ
    unfold cdt.insert; rw [capA_eq, bind_ok]
    exact WP.spec_mono (poolJ5_insA hO hTr3 hI3 hR3 hpO hdO hcp3 hcd3 (hcO _ hdO) hwAp hrev3 hnd1) fun _ h => ⟨h.1, h.2.1⟩
  refine WP.spec_bind (spec_and_impA hInsAll hInsJ5)
    fun s4 ⟨⟨⟨σ5, hins5, hR5, hC5, hT5, hSS5, hWf5, hShape5⟩, hw4, hkeep4, hsd4, hrv4⟩, hJ4imp⟩ => ?_
  -- Step 5: `vspace.set_asid_table s4 i frame`
  have hks4 : L.ksb s4 = L.ksb s := hw4.1.trans hks3
  have hcpu4 : L.cpu s4 = L.cpu s := hw4.2.1.trans hcpu3
  rw [vspace.set_asid_table.eq, hks4, bind_ok]
  have hAtEq : wa (L.ksb s) (AtOff i) = atAF (L.ksb s) i := by
    unfold AtOff atAF
    have hm : i &&& 127#u64 = i := UScalar.eq_of_val_eq (by rw [and_maskA _ 7 _ rfl]; exact Nat.mod_eq_of_lt hi)
    rw [hm]
  rw [hAtEq]
  set s5 := L.wr s4 (atAF (L.ksb s) i) frame
  set hiBv : Fl4SpecA64.AsidHighIndex := BitVec.ofNat 7 i.val
  set σ6 : Fl4SpecA64.State Unit :=
    { σ5 with archState := { σ5.archState with
        armAsidTable := Function.update σ5.archState.armAsidTable hiBv (some (specPtr frame)) } }
  have ⟨hlow0, hhiEq, _⟩ := asid_high_low_of_shl9A hi hbase
  -- Spec perform membership
  have hperf : (.ok ([] : List Fl4SpecA64.Data), σ6) ∈
      ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit)
        (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run σ1).1 := by
    unfold Fl4SpecA64.fl4ArchPerformInvocation Fl4SpecA64.archPerformInvocation
      Fl4SpecA64.performAsidControlInvocation
    dsimp only
    refine mem_liftED ?_
    refine ⟨((), σ6), ?_, Set.mem_singleton _⟩
    refine ⟨((), σ2), hdel, ?_⟩
    refine ⟨(ap, σ2), hgp2, ?_⟩
    refine ⟨((), σ3), hset3, ?_⟩
    refine ⟨([specPtr frame], σ4), hret4, ?_⟩
    refine ⟨((), σ5), hins5, ?_⟩
    refine ⟨((), σ5), by simp [Fl4Spec.NonDet.assert, hlow0], ?_⟩
    refine ⟨(σ5.archState.armAsidTable, σ5), Set.mem_singleton _, ?_⟩
    refine ⟨(Function.update σ5.archState.armAsidTable hiBv (some (specPtr frame)), σ5),
      by rw [hhiEq]; exact Set.mem_singleton _, Set.mem_singleton _⟩
  -- Memory preservation across `s1 → s2 → s3 → s4 → s5`
  have hksFit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := E.j.1.ksFit
  have hAtAl : Aligned (atAF (L.ksb s) i) :=
    FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl (atAF (L.ksb s) i) (.vs _ (.asid i hi))
  have hAtWr : L.mem s5 (atAF (L.ksb s) i) = frame := L.mem_wr_same hAtAl
  have hAtOffOS : ∀ y ∈ OS, ∀ k : U64, k.val < 32 → (atAF (L.ksb s) i).val ≠ (wa y k).val := fun y hy k hk e => by
    have hyw : (wa y k).val = y.val + k.val := by rw [wa_valP]; have := hO.fit y hy; omega
    exact (E.ap.vs _ (.asid i hi)).1 ⟨y, hy, by omega, by omega⟩
  have hcap5_eq : ∀ y ∈ OS, capA st s5 y = capA st s4 y := fun y hy => by
    unfold capA
    have ha0 := hO.al0 hy
    have ha8 := hO.al hy (k := 8#u64) (by simp) (by simp)
    rw [L.mem_wr_ne hAtAl ha0 (by simpa [hwa0] using hAtOffOS y hy 0#u64 (by decide)),
      L.mem_wr_ne hAtAl ha8 (hAtOffOS y hy 8#u64 (by decide))]
  have hTr5 : TreeA st OS (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains)
      (insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
        (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))).par s5 := by
    refine treeA_of_mem hT5 fun y hy => ?_
    have ha0 := hO.al0 hy
    have ha8 := hO.al hy (k := 8#u64) (by simp) (by simp)
    have ha16 := hO.al hy (k := 16#u64) (by simp) (by simp)
    have ha24 := hO.al hy (k := 24#u64) (by simp) (by simp)
    exact ⟨L.mem_wr_ne hAtAl ha0 (by simpa [hwa0] using hAtOffOS y hy 0#u64 (by decide)),
      L.mem_wr_ne hAtAl ha8 (hAtOffOS y hy 8#u64 (by decide)),
      L.mem_wr_ne hAtAl ha16 (hAtOffOS y hy 16#u64 (by decide)),
      L.mem_wr_ne hAtAl ha24 (hAtOffOS y hy 24#u64 (by decide))⟩
  -- Every `FootNA` word except `atAF (L.ksb s) i` keeps its `s1` value in `s5`!
  have hfn_s5 : ∀ b, FootNA (L := L) Z s1 b → b ≠ atAF (L.ksb s) i → L.mem s5 b = L.mem s1 b := by
    intro b hb hneAt
    have halB : Aligned b := FootNA.aligned E1.j.1
      (fun c hc o ho => by rw [nodeAt_ksb hks1]; exact bxi_nodes E.sys.ent.bxi c hc o ho)
      E.scAl E.ap.vcAl b hb
    have hb0 : FootNA (L := L) Z s b := by
      have hna := nodeAt_ksb hks1
      cases hb with
      | node c _ hc ho => simp only [hna] at ho; exact .node c _ hc ho
      | cur _ ho => simp only [hcpu1, hna] at ho; exact .cur _ ho
      | cur2 _ ho => simp only [hcpu1, hna] at ho; exact .cur2 _ ho
      | tcb y _ hy ho => exact .tcb y _ hy ho
      | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
      | sc c hc => exact .sc c hc
      | sc2 c hc => exact .sc2 c hc
      | irq i hi => rw [hks1] at *; exact .irq i hi
      | glob _ ho => rw [hks1] at ho; exact .glob _ ho
      | vcpu v _ hv hw => exact .vcpu v _ hv hw
      | vs _ h => rw [hks1] at h; exact .vs _ h
      | ext _ h => exact .ext _ h
    have hnotCap : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := footN_offA E b hb0
    have hnotCapIs : ¬ W7.CapW H.tcbs {b | InOS OS_is b} ∅ b := fun hc =>
      hnotCap (hc.imp id fun ⟨⟨y, hy, h1, h2⟩, h3⟩ => ⟨⟨y, hy.1, h1, h2⟩, h3⟩)
    have h54 : L.mem s5 b = L.mem s4 b := L.mem_wr_ne hAtAl halB (fun e => hneAt.symm (UScalar.eq_of_val_eq e))
    have h43 : L.mem s4 b = L.mem s3 b := hw4.2.2 b halB hnotCapIs
    have h32 : L.mem s3 b = L.mem s2 b := by
      refine hzr_off b halB (mem_off_frameA hdisj hksDisj E.j.1.ksFit E.j E.scs ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb0)
      · intro c hc; obtain ⟨z, hz⟩ := hc
        have hfit := E.sys.ent.heap.fits c (.sc z) hz
        have hge : 128 ≤ 2 ^ H.scBits c := by
          have hb7 := E.sys.ent.heap.scmin c z hz
          simp [Heap.scBits, hz, HKind.bits]
          calc 128 = 2 ^ 7 := by decide
            _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hb7
        exact ⟨by simpa [Heap.scBits, hz, HKind.bits] using hfit, hge⟩
      · have hfrPos : 0 < frame.val := E.sys.sysl.ly.ut0 _ hpO frame 12#u64 fi hcp
        omega
      · intro p hp
        have h1 : p.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E.j.1.vs.pal p hp)
        have h2 : p.val < 2 ^ 64 := by simpa using p.hBounds
        omega
      · intro p hp
        have h1 : p.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E.j.1.vs.al p hp)
        have h2 : p.val < 2 ^ 64 := by simpa using p.hBounds
        omega
      · intro y hy
        have h1 : y.val % 8192 = 0 := Nat.mod_eq_zero_of_dvd (E.j.1.vs.yal y hy)
        have h2 : y.val < 2 ^ 64 := by simpa using y.hBounds
        omega
      · intro x hx
        have h1 : x.val % 8192 = 0 := Nat.mod_eq_zero_of_dvd (E.j.1.ext.xal x hx)
        have h2 : x.val < 2 ^ 64 := by simpa using x.hBounds
        omega
      · intro t ht
        have h1 : t.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (E.j.1.ext.tal t ht)
        have h2 : t.val < 2 ^ 64 := by simpa using t.hBounds
        omega
    have h21 : L.mem s2 b = L.mem s1 b := by
      have ha0 := hO.al0 hpO
      have ha8 := hO.al hpO (k := 8#u64) (by simp) (by simp)
      have hne0 : (cslotAddrA parent).val ≠ b.val := fun e =>
        hnotCap (Or.inr ⟨by rw [← UScalar.eq_of_val_eq e]; exact ⟨_, hpO, by omega, by omega⟩, by simp⟩)
      have hne8 : (wa (cslotAddrA parent) 8#u64).val ≠ b.val := fun e =>
        hnotCap (Or.inr ⟨by rw [← UScalar.eq_of_val_eq e]; refine ⟨_, hpO, ?_, ?_⟩ <;> rw [wa_valP, show (8#u64 : U64).val = 8 from rfl] <;> have := hO.fit _ hpO <;> omega, by simp⟩)
      rw [L.mem_wr_ne ha8 halB hne8, L.mem_wr_ne ha0 halB hne0]
    rw [h54, h43, h32, h21]
  -- Also the new pool's 512 words stay `0#u64` in `s5`!
  have hpool5 : ∀ lo : U64, lo.val < 512 → L.mem s5 (peAF frame lo) = 0#u64 := by
    intro lo hlo
    have hv := peAF_valA hfrFit hlo
    have hal : Aligned (peAF frame lo) := by unfold Aligned; omega
    have hneAt : (atAF (L.ksb s) i).val ≠ (peAF frame lo).val := fun e => by
      have h1 := atAF_valA hksFit hi
      unfold ksSizeA at hksDisj; omega
    have hnotCapIs : ¬ W7.CapW H.tcbs {b | InOS OS_is b} ∅ (peAF frame lo) := by
      rintro (⟨t, ht, o, ho, heq⟩ | ⟨⟨y, hy, h1, h2⟩, -⟩)
      · have hth : Z.th t = some .tcb := (E.j.1.thT t).2 (E.tcbs ▸ ht)
        have hd := hdisj t ObjKindA.tcb.size (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩)))
        have hfit := E.j.1.place.fit t .tcb hth
        have hts : ObjKindA.tcb.size = 4096 := rfl
        rw [hts] at hd hfit
        have hto : (wa t o).val = t.val + o.val := by rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
        have hev := congrArg UScalar.val heq
        rw [hv, hto] at hev; omega
      · set k : U64 := ⟨BitVec.ofNat 64 ((peAF frame lo).val - y.val)⟩
        have hkv : k.val = (peAF frame lo).val - y.val := by
          change ((peAF frame lo).val - y.val) % 2 ^ 64 = _
          exact Nat.mod_eq_of_lt (by omega)
        have hwy : (wa y k).val = (peAF frame lo).val := by
          have := hO.fit y hy.1
          rw [wa_valP, hkv, Nat.mod_eq_of_lt (by omega)]; omega
        have hyk := isSlot_off_frameA (k := k) (by omega) E.j.1.place hdisj hy.2
        rw [hwy] at hyk; omega
    rw [L.mem_wr_ne hAtAl hal hneAt, hw4.2.2 _ hal hnotCapIs, hzr_in lo hlo]
  -- Spec `kheap` preservation for all non-CNode/TCB/slot objects from `σ1` to `σ6`
  have hkh6_nonSlot : ∀ q, q ∉ Dset → q ≠ specPtr frame →
      (∀ r cs, σ1.kheap q ≠ some (.cnode r cs)) → (∀ t, σ1.kheap q ≠ some (.tcb t)) →
      σ6.kheap q = σ1.kheap q := by
    intro q hqD hqF hnc hnt
    have h21 : σ2.kheap q = σ1.kheap q := by simp [σ2, Fl4SpecA64.detype, hqD]
    have h32 : σ3.kheap q = σ2.kheap q := by
      rcases hSS3.kh q with h | ⟨r, c1, c2, h1, _⟩ | ⟨t1, t2, h1, _, _⟩
      · exact h
      · rw [h21] at h1; exact absurd h1 (hnc r c1)
      · rw [h21] at h1; exact absurd h1 (hnt t1)
    have h43 : σ4.kheap q = σ3.kheap q := by simp [σ4, Function.update_of_ne hqF]
    have h54 : σ5.kheap q = σ4.kheap q := by
      rcases hSS5.kh q with h | ⟨r, c1, c2, h1, _⟩ | ⟨t1, t2, h1, _, _⟩
      · exact h
      · rw [h43, h32, h21] at h1; exact absurd h1 (hnc r c1)
      · rw [h43, h32, h21] at h1; exact absurd h1 (hnt t1)
    exact h54.trans (h43.trans (h32.trans h21))
  have hkh6_tcb : ∀ t, Z.th t = some .tcb →
      ∃ x1 x6, σ1.kheap (specPtr t) = some (.tcb x1) ∧ σ6.kheap (specPtr t) = some (.tcb x6) ∧
        tcbNcA x6 = tcbNcA x1 := by
    intro t ht
    obtain ⟨x1, hx1, -⟩ := E1.j.1.st.tcb t ht
    have h21 : σ2.kheap (specPtr t) = some (.tcb x1) := by
      rw [hkh2_eq t ObjKindA.tcb.size (by decide) (Or.inr (Or.inr (Or.inl ⟨.tcb, ht, rfl⟩))), hx1]
    have ⟨x3, hx3, he3⟩ : ∃ x3, σ3.kheap (specPtr t) = some (.tcb x3) ∧ tcbNcA x3 = tcbNcA x1 := by
      rcases hSS3.kh (specPtr t) with h | ⟨_, _, _, h1, _⟩ | ⟨t1, t2, h1, h2, hrest⟩
      · exact ⟨x1, h.trans h21, rfl⟩
      · rw [h21] at h1; cases h1
      · rw [h21] at h1; cases Option.some.inj h1; exact ⟨t2, h2, hrest⟩
    have h43 : σ4.kheap (specPtr t) = some (.tcb x3) := by
      have hne := hkh4_ne t ObjKindA.tcb.size (by decide) (Or.inr (Or.inr (Or.inl ⟨.tcb, ht, rfl⟩)))
      simp [σ4, Function.update_of_ne hne, hx3]
    rcases hSS5.kh (specPtr t) with h | ⟨_, _, _, h1, _⟩ | ⟨t1, t2, h1, h2, hrest⟩
    · exact ⟨x1, x3, hx1, h.trans h43, he3⟩
    · rw [h43] at h1; cases h1
    · rw [h43] at h1; cases Option.some.inj h1; exact ⟨x1, t2, hx1, h2, hrest.trans he3⟩
  -- `atAF (L.ksb s) i` is off every non-ASID-table `FootNA` word
  have hAtOffFoot : ∀ b, FootNA (L := L) Z s1 b → (∀ j : U64, j.val < 128 → b ≠ atAF (L.ksb s) j) → b ≠ atAF (L.ksb s) i :=
    fun b _ h => h i hi
  have hAtVal := atAF_valA hksFit hi
  have hAtNeNode : ∀ c ∈ Z.Cs, ∀ o, o.val < 4288 → L.nodeAt s1 c o ≠ atAF (L.ksb s) i := by
    intro c hc o ho e
    obtain ⟨n, _, hn128, hcs⟩ := E.j.1.csN
    have hcLt : c.val < 128 := by have := (hcs c).1 hc; omega
    have hnv : (L.nodeAt s1 c o).val = (L.ksb s).val + 223488 + c.val * 4288 + o.val := by
      rw [nodeAt_ksb hks1]; unfold LawfulStore.nodeAt
      have h0 : (wa (L.ksb s) 223488#u64).val = (L.ksb s).val + 223488 := by
        rw [wa_valP, show (223488#u64 : U64).val = 223488 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h1 : (core.num.U64.wrapping_mul c 4288#u64).val = c.val * 4288 := by
        simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
      have h2 : (wa (wa (L.ksb s) 223488#u64) (core.num.U64.wrapping_mul c 4288#u64)).val =
          (L.ksb s).val + 223488 + c.val * 4288 := by
        rw [wa_valP, h0, h1, Nat.mod_eq_of_lt (by omega)]
      rw [wa_valP, h2, Nat.mod_eq_of_lt (by omega)]
    have hev := congrArg UScalar.val e; rw [hnv, hAtVal] at hev; omega
  have hAtNeIrq : ∀ k : U64, k.val < 5376 → irqWordA (L.ksb s) k ≠ atAF (L.ksb s) i := by
    intro k hk e
    have hv := irqWordA_val E.j.1.ksFit hk
    have hev := congrArg UScalar.val e; rw [hv, hAtVal] at hev; omega
  have hAtNeGlob : ∀ o : U64, o.val < 772352 → wa (L.ksb s) o ≠ atAF (L.ksb s) i := by
    intro o ho e
    have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
    have hev := congrArg UScalar.val e; rw [hv, hAtVal] at hev; omega
  have hAtNeAt : ∀ j : U64, j.val < 128 → j ≠ i → atAF (L.ksb s) j ≠ atAF (L.ksb s) i := by
    intro j hj hne e
    have hv := atAF_valA hksFit hj
    have hev := congrArg UScalar.val e; rw [hv, hAtVal] at hev
    exact hne (UScalar.eq_of_val_eq (by omega))
  -- Assemble `Z'` and `JAtZAX`
  set G' := insGA Z.G (cslotAddrA parent) (cslotAddrA dest)
    (insBA σ4 parent (absCapA (.AsidPool frame base)) (absCapA (capA st s3 (cslotAddrA parent))))
  set Z' : XSetsA := { Z with Pp := insert frame Z.Pp, G := G' }
  have hks5 : L.ksb s5 = L.ksb s := by simp [s5, hks4]
  have hcpu5 : L.cpu s5 = L.cpu s := by simp [s5, hcpu4]
  have hks51 : L.ksb s5 = L.ksb s1 := by rw [hks5, hks1]
  have hcpu51 : L.cpu s5 = L.cpu s1 := by rw [hcpu5, hcpu1]
  -- Helper: `atAF (L.ksb s) i` is off TCBs and SCs
  have hAtOffHeap : ∀ b, (∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + ObjKindA.tcb.size) ∨
      (∃ c ∈ Z.C, c.val ≤ b.val ∧ b.val < c.val + 128) → b ≠ atAF (L.ksb s) i := by
    intro b hb e; subst e
    rcases hb with ⟨t, ht, h1, h2⟩ | ⟨c, hc, h1, h2⟩
    · have hht : t ∈ H.tcbs := E.tcbs.symm ▸ ht
      have hk := E.ko.1 t .tcb hht (fun _ h => by cases h)
      have hts : ObjKindA.tcb.size = 4096 := rfl
      rw [hts] at h2; simp [HKind.bits] at hk; omega
    · obtain ⟨z, hz⟩ : c ∈ H.scs := E.scs.symm ▸ hc
      have hk := E.ko.1 c (.sc z) hz (fun _ h => by cases h)
      have hb7 := E.sys.ent.heap.scmin c z hz
      have : 128 ≤ 2 ^ z := by
        calc 128 = 2 ^ 7 := by decide
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hb7
      simp [HKind.bits] at hk; omega
  have hAsI : AsW (L.ksb s) (atAF (L.ksb s) i) := atAF_asWA hi
  -- Spec global / TCB / SC preservation from `σ1` to `σ5` (and `σ6` agrees on everything except `armAsidTable`)
  have hGlob5 : SpecGlobA σ1 σ5 :=
    { cur := hSS5.cur.trans (hSS3.cur)
      idle := hSS5.idle.trans (hSS3.idle)
      csc := hSS5.csc.trans (hSS3.csc)
      act := hSS5.act.trans (hSS3.act)
      time := hSS5.time.trans (hSS3.time)
      irqS := hSS5.irqS.trans (hSS3.irqS)
      irqN := hSS5.irqN.trans (hSS3.irqN)
      rq := hSS5.rq.trans (hSS3.rq)
      rls := hSS5.rls.trans (hSS3.rls)
      cons := hSS5.cons.trans (hSS3.cons)
      repr := hSS5.repr.trans (hSS3.repr)
      dom := hSS5.dom.trans (hSS3.dom)
      domT := hSS5.domT.trans (hSS3.domT)
      vcur := hSS5.vcur.trans (hSS3.vcur)
      asid := hSS5.asid.trans (hSS3.asid)
      domk := DomKeepA.trans (σ2 := σ2) (DomKeepA.ofKey rfl) (hSS3.domk.trans (DomKeepA.trans (σ2 := σ4) (DomKeepA.ofKey rfl) hSS5.domk)) }
  have hTcbKeep6 : TcbKeepA Z.T σ1 σ6 := by
    intro t ht x hx1
    have hth : Z.th t = some .tcb := (E1.j.1.thT t).2 ht
    have h21 : σ2.kheap (specPtr t) = some (.tcb x) := by
      rw [hkh2_eq t ObjKindA.tcb.size (by decide) (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩))), hx1]
    obtain ⟨x3, hx3, hnc3⟩ := hSS3.tcb h21
    have h43 : σ4.kheap (specPtr t) = some (.tcb x3) := by
      have hne := hkh4_ne t ObjKindA.tcb.size (by decide) (Or.inr (Or.inr (Or.inl ⟨.tcb, hth, rfl⟩)))
      simp [σ4, Function.update_of_ne hne, hx3]
    obtain ⟨x5, hx5, hnc5⟩ := hSS5.tcb h43
    exact ⟨x5, hx5, hnc5.trans hnc3⟩
  have hScKeep6 : ∀ c ∈ Z.C, σ6.kheap (scRenA m c) = σ1.kheap (scRenA m c) := by
    intro c hc
    obtain ⟨sc, _, hsc1, _⟩ := E1.j.1.sch.sc c hc
    have h2 := hkh2_sc c hc
    have hneF : scRenA m c ≠ specPtr frame := by
      unfold scRenA; split_ifs with he
      · have := hkh4_ne (fl4Ptr Fl4SpecA64.idleScPtr) 4096 (by omega)
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
        simpa [specPtr_fl4Ptr] using this
      · exact hkh4_ne c (2 ^ H.scBits c) (Nat.pos_of_ne_zero (by positivity))
          (JointObjectA.of_sc (E.scs.symm ▸ hc))
    have h32 : σ3.kheap (scRenA m c) = σ2.kheap (scRenA m c) := by
      rcases hSS3.kh (scRenA m c) with h | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
      · exact h
      · rw [h2, hsc1] at h1; cases h1
      · rw [h2, hsc1] at h1; cases h1
    have h43 : σ4.kheap (scRenA m c) = σ3.kheap (scRenA m c) := by simp [σ4, Function.update_of_ne hneF]
    have h54 : σ5.kheap (scRenA m c) = σ4.kheap (scRenA m c) := by
      rcases hSS5.kh (scRenA m c) with h | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
      · exact h
      · rw [h43, h32, h2, hsc1] at h1; cases h1
      · rw [h43, h32, h2, hsc1] at h1; cases h1
    exact h54.trans (h43.trans (h32.trans h2))
  -- Build `JAtZAX` at `(Z', s5, a, σ6, m)`
  have hslot5_eq : ∀ y ∈ OS, L.mem s5 y = L.mem s4 y ∧ L.mem s5 (wa y 8#u64) = L.mem s4 (wa y 8#u64) ∧
      L.mem s5 (wa y 16#u64) = L.mem s4 (wa y 16#u64) ∧ L.mem s5 (wa y 24#u64) = L.mem s4 (wa y 24#u64) := by
    intro y hy
    have ha0 := hO.al0 hy
    have ha8 := hO.al hy (k := 8#u64) (by simp) (by simp)
    have ha16 := hO.al hy (k := 16#u64) (by simp) (by simp)
    have ha24 := hO.al hy (k := 24#u64) (by simp) (by simp)
    exact ⟨L.mem_wr_ne hAtAl ha0 (by simpa [hwa0] using hAtOffOS y hy 0#u64 (by decide)),
      L.mem_wr_ne hAtAl ha8 (hAtOffOS y hy 8#u64 (by decide)),
      L.mem_wr_ne hAtAl ha16 (hAtOffOS y hy 16#u64 (by decide)),
      L.mem_wr_ne hAtAl ha24 (hAtOffOS y hy 24#u64 (by decide))⟩
  have hcap5_cases : ∀ y, IsSlotA Z.th y →
      capAtA (L.mem s5) y = capAtA (L.mem s1) y ∨
      capAtA (L.mem s5) y = .Untyped frame 12#u64 4096#u64 false ∨
      capAtA (L.mem s5) y = .AsidPool frame base := by
    intro y hy
    change capA st s5 y = capA st s1 y ∨ capA st s5 y = .Untyped frame 12#u64 4096#u64 false ∨
      capA st s5 y = .AsidPool frame base
    rw [hcap5_eq y (RS.sub y hy)]
    by_cases e1 : y = cslotAddrA dest
    · subst e1; exact Or.inr (Or.inr hsd4)
    · rw [hkeep4 y (RS.sub y hy) e1, hcap3_is y hy]
      by_cases e2 : y = cslotAddrA parent
      · subst e2; exact Or.inr (Or.inl hcp2)
      · exact Or.inl (hko2 y (RS.sub y hy) e2)
  have hJ6 : JAtZAX (L := L) AR Z' s5 a σ6 m := by
    have hSt6 : StateRelA Z.th (L.mem s5) σ6 := by
      refine ⟨fun p r hp => ?_, fun p hp => ?_⟩
      · obtain ⟨cs, hk, hw, hs⟩ := hR5.cnode p r hp
        refine ⟨cs, hk, hw, fun bs hbs => ?_⟩
        have hAb : AbsSlotA Z.th (specPtr p, bs) := ⟨p, rfl, Or.inl (by rw [hbs]; exact hp)⟩
        have hc := hcap5_eq _ (RS.sub _ (hAb.isSlot E.j.1.place))
        change capAtA (L.mem s5) _ = capAtA (L.mem s4) _ at hc
        unfold cslotAddrA at hc
        unfold SlotRelA; rw [hc]; exact hs bs hbs
      · obtain ⟨t, hk, hs⟩ := hR5.tcb p hp
        refine ⟨t, hk, fun bs hbs => ?_⟩
        have hslot : IsSlotA Z.th (slotAddrA (specPtr p) (BitVec.ofNat 64 bs)) :=
          ⟨p, Or.inr ⟨hp, bs, hbs, rfl⟩⟩
        have hc := hcap5_eq _ (RS.sub _ hslot)
        change capAtA (L.mem s5) _ = capAtA (L.mem s4) _ at hc
        unfold SlotRelA; rw [hc]; exact hs bs hbs
    have hCdt6 : CdtRelA st Z.th s5 σ6 G' :=
      ⟨treeA_of_mem hC5.tree fun y hy => hslot5_eq y (RS.sub y hy), hC5.cdt, hC5.cdt_slot,
        fun sl hs => by
          have h4w := hslot5_eq (cslotAddrA sl) (RS.sub _ (hs.isSlot E.j.1.place))
          have hrv : revA (L.mem s5) (cslotAddrA sl) = revA (L.mem s4) (cslotAddrA sl) := by
            unfold revA; rw [h4w.2.2.2]
          rw [hrv]; exact hC5.orig sl hs,
        hC5.par_slot,
        fun a p hp => by
          have hpIs : IsSlotA Z.th p := by
            have ⟨_, hpa⟩ := hC5.tree.tree.par_mem a p hp
            exact ((hC5.tree.lk.members p).1 hpa).1
          have h4w := hslot5_eq p (RS.sub p hpIs)
          unfold revA; rw [h4w.2.2.2]; exact hC5.prev a p hp⟩
    have hSch6_s1 := E1.j.1.sch.of_spec (σ' := σ5) hTcbKeep6 hScKeep6 hGlob5
    have hIrq6_s1 := E1.j.1.irq.of_spec (σ' := σ5) hGlob5
    have hRest6_s1 := E1.j.1.rest.of_spec (σ' := σ5) hTcbKeep6 hScKeep6 hGlob5
    have hnode51 : ∀ c ∈ Z.Cs, ∀ o : U64,
        (o = layout.node.CUR_THREAD ∨ o = layout.node.IDLE_THREAD ∨ o = layout.node.CUR_SC ∨ o = layout.node.IDLE_SC) →
        L.mem s5 (L.nodeAt s5 c o) = L.mem s1 (L.nodeAt s1 c o) := fun c hc o ho => by
      rw [nodeAt_ksb hks51]
      have hoLt : o.val < 4288 := by
        rcases ho with rfl | rfl | rfl | rfl <;>
          simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC]
      exact hfn_s5 _ (.node c _ hc (by rcases ho with rfl | rfl | rfl | rfl <;> simp)) (hAtNeNode c hc o hoLt)
    have hcur51 : ∀ o : U64,
        (o = layout.node.SCHED_ACTION ∨ o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨ o = layout.node.REPROGRAM) →
        L.mem s5 (L.nodeAt s5 (L.cpu s5) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := fun o ho => by
      rw [hcpu51, nodeAt_ksb hks51]
      have hoLt : o.val < 4288 := by
        rcases ho with rfl | rfl | rfl | rfl <;>
          simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME, layout.node.CONSUMED, layout.node.REPROGRAM]
      have hfn : FootNA (L := L) Z s1 (L.nodeAt s1 (L.cpu s1) o) := by
        rcases ho with rfl | rfl | rfl | rfl
        · exact .cur _ (Or.inl rfl)
        · exact .cur _ (Or.inr rfl)
        · exact .cur2 _ (Or.inl rfl)
        · exact .cur2 _ (Or.inr rfl)
      exact hfn_s5 _ hfn (hAtNeNode _ E1.j.1.sch.cpuCs o hoLt)
    have htcb51 : ∀ t ∈ Z.T, ∀ w : U64,
        (w = stA t ∨ w = scA t ∨ w = affA t ∨ w = prioA t ∨ w = domA t) →
        L.mem s5 w = L.mem s1 w := fun t ht w hw => by
      have hfit := E.j.1.place.fit t .tcb ((E.j.1.thT t).2 ht)
      have hwb : t.val ≤ w.val ∧ w.val < t.val + ObjKindA.tcb.size := by
        simp only [ObjKindA.size] at hfit ⊢
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · have hstLt : layout.tcb.STATE.val < 4096 := by simp [layout.tcb.STATE]
          rw [stA, wa_valP, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [scA, wa_valP, show (3464#u64 : U64).val = 3464 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [affA, wa_valP, show (3520#u64 : U64).val = 3520 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [prioA, wa_valP, show (3448#u64 : U64).val = 3448 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [domA, wa_valP, show (3432#u64 : U64).val = 3432 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hfn : FootNA (L := L) Z s1 w := by
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact .tcb t _ ht (Or.inl rfl)
        · exact .tcb t _ ht (Or.inr (Or.inl rfl))
        · exact .tcb t _ ht (Or.inr (Or.inr (Or.inl rfl)))
        · exact .tcb2 t _ ht (Or.inl rfl)
        · exact .tcb2 t _ ht (Or.inr rfl)
      exact hfn_s5 w hfn (hAtOffHeap w (Or.inl ⟨t, ht, hwb.1, hwb.2⟩))
    have hsc51 : ∀ c ∈ Z.C, L.mem s5 (wa c 24#u64) = L.mem s1 (wa c 24#u64) ∧
        L.mem s5 (wa c 72#u64) = L.mem s1 (wa c 72#u64) := fun c hc => by
      obtain ⟨z, hz⟩ : c ∈ H.scs := E.scs.symm ▸ hc
      have hfit := E.sys.ent.heap.fits c (.sc z) hz
      have hb7 := E.sys.ent.heap.scmin c z hz
      have h128 : 128 ≤ 2 ^ z := by
        calc 128 = 2 ^ 7 := by decide
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hb7
      simp only [HKind.bits] at hfit
      have hw24 : (wa c 24#u64).val = c.val + 24 := by
        rw [wa_valP, show (24#u64 : U64).val = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hw72 : (wa c 72#u64).val = c.val + 72 := by
        rw [wa_valP, show (72#u64 : U64).val = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hfn_s5 _ (.sc c hc) (hAtOffHeap _ (Or.inr ⟨c, hc, by omega, by omega⟩)),
        hfn_s5 _ (.sc2 c hc) (hAtOffHeap _ (Or.inr ⟨c, hc, by omega, by omega⟩))⟩
    have hSch6 : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s5 σ6 m :=
      { core := by rw [hcpu51]; exact hSch6_s1.core
        cpuCs := by rw [hcpu51]; exact hSch6_s1.cpuCs
        curOfW := fun c hc => by rw [hnode51 c hc _ (Or.inl rfl)]; exact hSch6_s1.curOfW c hc
        curScOfW := fun c hc => by rw [hnode51 c hc _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hSch6_s1.curScOfW c hc
        cur := hSch6_s1.cur
        csc := hSch6_s1.csc
        idle := by
          unfold LawfulStore.idleW
          rw [hcpu51, hnode51 _ E1.j.1.sch.cpuCs _ (Or.inr (Or.inl rfl))]
          exact hSch6_s1.idle
        idleOf := fun c hc => by rw [hnode51 c hc _ (Or.inr (Or.inl rfl))]; exact hSch6_s1.idleOf c hc
        idleScOf := fun c hc => by rw [hnode51 c hc _ (Or.inr (Or.inr (Or.inr rfl)))]; exact hSch6_s1.idleScOf c hc
        act := by unfold LawfulStore.actionW; rw [hcur51 _ (Or.inl rfl)]; exact hSch6_s1.act
        time := by unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcur51 _ (Or.inr (Or.inl rfl))]; exact hSch6_s1.time
        aff := fun t ht => by rw [htcb51 t ht _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hSch6_s1.aff t ht
        affT := hSch6_s1.affT
        tcb := fun t ht => by
          rw [htcb51 t ht _ (Or.inl rfl), htcb51 t ht _ (Or.inr (Or.inl rfl))]
          exact hSch6_s1.tcb t ht
        sc := fun c hc => by rw [(hsc51 c hc).1]; exact hSch6_s1.sc c hc
        scOff := hSch6_s1.scOff }
    have hIrq6 : IrqRelA (L.mem s5) (L.ksb s5) σ6 :=
      { st := fun k hk => by
          rw [hks51, hfn_s5 _ (.irq k hk) (by rw [hks1]; exact hAtNeIrq k hk)]
          exact hIrq6_s1.st k hk
        node := fun k hk => by rw [hks51]; exact hIrq6_s1.node k hk
        nodeHi := fun k hk => by rw [hks51]; exact hIrq6_s1.nodeHi k hk }
    have hRest6 : SchedRestA (L := L) Z' s5 σ6 m :=
      { rq := by rw [hcpu51]; exact hRest6_s1.rq
        rqDom := hRest6_s1.rqDom
        rel := by rw [hcpu51]; exact hRest6_s1.rel
        consumed := by rw [hcur51 _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hRest6_s1.consumed
        repr := by rw [hcur51 _ (Or.inr (Or.inr (Or.inr rfl)))]; exact hRest6_s1.repr
        curDom := by
          rw [hks51, hfn_s5 _ (.glob _ (Or.inl rfl)) (by rw [hks1]; exact hAtNeGlob 8#u64 (by decide))]
          exact hRest6_s1.curDom
        domTime := by
          rw [hks51, hfn_s5 _ (.glob _ (Or.inr rfl)) (by rw [hks1]; exact hAtNeGlob 16#u64 (by decide))]
          exact hRest6_s1.domTime
        prio := fun t ht => by
          rw [htcb51 t ht _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
            htcb51 t ht _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
          exact hRest6_s1.prio t ht
        scMem := fun t ht => by rw [htcb51 t ht _ (Or.inr (Or.inl rfl))]; exact hRest6_s1.scMem t ht
        refillMax := fun c hc => by rw [(hsc51 c hc).2]; exact hRest6_s1.refillMax c hc }
    -- Reachability monotonicity across installing the empty pool `frame` at `(L.ksb s5, i)`
    have hPoolNeF : ∀ p ∈ Z.Pp, p ≠ frame := fun p hp0 e =>
      hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inl hp0⟩) (congrArg specPtr e)
    have hActP51 : ∀ p ∈ Z.Pp, ActivePoolA (L.mem s5) (L.ksb s5) p → ActivePoolA (L.mem s1) (L.ksb s1) p := by
      rintro p hp0 ⟨hpne, hi', hhi', htab⟩
      rw [hks5] at htab
      by_cases he : hi' = i
      · subst he; rw [hAtWr] at htab; exact absurd htab.symm (hPoolNeF p hp0)
      · rw [hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid hi' hhi')) (hAtNeAt hi' hhi' he), ← hks1] at htab
        exact ⟨hpne, hi', hhi', htab⟩
    have hActR51 : ∀ asid raw, ActiveAsidRootA (L.mem s5) (L.ksb s5) (insert frame Z.Pp) asid raw →
        ActiveAsidRootA (L.mem s1) (L.ksb s1) Z.Pp asid raw := by
      rintro asid raw ⟨hi', lo, hhi', hlo, ha', pool, hp, hpne, htab, hw, hrne⟩
      rcases Set.mem_insert_iff.1 hp with rfl | hp0
      · rw [hpool5 lo hlo] at hw; exact absurd hw.symm hrne
      · rw [hks5] at htab
        by_cases he : hi' = i
        · subst he; rw [hAtWr] at htab; exact absurd htab.symm (hPoolNeF pool hp0)
        · rw [hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid hi' hhi')) (hAtNeAt hi' hhi' he), ← hks1] at htab
          rw [hfn_s5 _ (.vs _ (.pool pool lo hp0 hlo)) (fun e => E.vsLeafA.2.2 pool hp0 lo hlo (e ▸ hAsI))] at hw
          exact ⟨hi', lo, hhi', hlo, ha', pool, hp0, hpne, htab, hw, hrne⟩
    have hActH51 : ∀ y, ActiveHighRootA (L.mem s5) (L.ksb s5) (insert frame Z.Pp) y →
        ActiveHighRootA (L.mem s1) (L.ksb s1) Z.Pp y := by
      rintro y ⟨asid, raw, ha, htag, hy⟩
      exact ⟨asid, raw, hActR51 asid raw ha, htag, hy⟩
    have hVsP51 : ∀ {tag sh q}, VsPathA (insert frame Z.Pp) Z.S1 Z.Y (L.mem s5) (L.ksb s5) tag sh q →
        VsPathA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) tag sh q := by
      intro tag sh q hp
      induction hp with
      | native ha htag htb => exact .native (hActR51 _ _ ha) htag htb
      | high ha htag hy => exact .high (hActR51 _ _ ha) htag hy
      | @child tag t k sh _ htY h12 hk h3 ih =>
        have hpe : L.mem s5 (peAF t k) = L.mem s1 (peAF t k) := by
          rcases htY with ht | ⟨y, hy, rfl⟩
          · exact hfn_s5 _ (.vs _ (.pt t k ht hk)) (fun e => E.vsLeafA.2.1 t ht k hk (e ▸ hAsI))
          · exact hfn_s5 _ (.vs _ (.high y k hy hk))
              (fun e => hT (wa y 4096#u64) k hk (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))) (e ▸ hAsI))
        rw [hpe] at h3 ⊢
        exact .child ih htY h12 hk h3
    have hVsR51 : ∀ q, VsReachA (insert frame Z.Pp) Z.S1 Z.Y (L.mem s5) (L.ksb s5) q →
        VsReachA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s1) q := by
      rintro q ⟨tag, sh, htag, hp⟩
      exact ⟨tag, sh, htag, hVsP51 hp⟩
    -- `VsRelA` at `Z'.Pp = insert frame Z.Pp`
    have hVs6 : VsRelA (insert frame Z.Pp) Z.S1 Z.Lv Z.X Z.Y (L.mem s5) (L.ksb s5) σ6 := by
      have htab1 : σ5.archState.armAsidTable = σ1.archState.armAsidTable := hGlob5.asid
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, E1.j.1.vs.lv, E1.j.1.vs.al, ?_, E1.j.1.vs.yal, E1.j.1.vs.ytb⟩
      · -- table
        intro hi' hhi'
        rw [hks5]
        by_cases he : hi' = i
        · subst he
          simp only [σ6, hiBv, Function.update_self, hAtWr, optPtrA, if_neg hfrNz]
        · have hneBv : BitVec.ofNat 7 hi'.val ≠ hiBv := fun e => he (UScalar.eq_of_val_eq (by
            have h1 := congrArg BitVec.toNat e
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            exact h1))
          simp only [σ6, Function.update_of_ne hneBv, htab1]
          rw [hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid hi' hhi')) (hAtNeAt hi' hhi' he)]
          simpa [hks1] using E1.j.1.vs.table hi' hhi'
      · -- tmem
        intro hi' hhi' hne
        rw [hks5] at hne ⊢
        by_cases he : hi' = i
        · subst he; rw [hAtWr]; exact Set.mem_insert frame Z.Pp
        · rw [hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid hi' hhi')) (hAtNeAt hi' hhi' he)] at hne ⊢
          rw [← hks1]
          exact Set.mem_insert_of_mem frame (E1.j.1.vs.tmem hi' hhi' (by rw [hks1]; exact hne))
      · -- pool
        intro p hp
        rcases Set.mem_insert_iff.1 hp with rfl | hp0
        · refine ⟨fun _ => none, ?_, fun _ lo hlo => by rw [hpool5 lo hlo]; rfl⟩
          have h54 : σ5.kheap (specPtr p) = σ4.kheap (specPtr p) := by
            rcases hSS5.kh (specPtr p) with h | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
            · exact h
            · simp [σ4] at h1
            · simp [σ4] at h1
          simpa [σ6, σ4] using h54
        · obtain ⟨f, hf1, hfe⟩ := E1.j.1.vs.pool p hp0
          have hkh : σ6.kheap (specPtr p) = some (.archObj (.asidPool f)) := by
            rw [hkh6_nonSlot (specPtr p)
              (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj p 4096 (Or.inl ⟨rfl, Or.inl hp0⟩)))
              (hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inl hp0⟩))
              (fun _ _ h => by rw [hf1] at h; cases h) (fun _ h => by rw [hf1] at h; cases h), hf1]
          refine ⟨f, hkh, fun ha lo hlo => ?_⟩
          rw [hfn_s5 _ (.vs _ (.pool p lo hp0 hlo)) (fun e => E.vsLeafA.2.2 p hp0 lo hlo (e ▸ hAsI))]
          exact hfe (hActP51 p hp0 ha) lo hlo
      · -- kind
        intro p hp ha lo hlo
        rcases Set.mem_insert_iff.1 hp with rfl | hp0
        · rw [hpool5 lo hlo]; exact Or.inl rfl
        · rw [hfn_s5 _ (.vs _ (.pool p lo hp0 hlo)) (fun e => E.vsLeafA.2.2 p hp0 lo hlo (e ▸ hAsI))]
          exact E1.j.1.vs.kind p hp0 (hActP51 p hp0 ha) lo hlo
      · -- asid0
        intro hne
        rw [hks5] at hne ⊢
        by_cases h0 : i = 0#u64
        · subst h0; rw [hAtWr]; exact hpool5 0#u64 (by decide)
        · have hne0 : (0#u64 : U64) ≠ i := Ne.symm h0
          have hmem0 := hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid 0#u64 (by decide))) (hAtNeAt 0#u64 (by decide) hne0)
          rw [hmem0] at hne ⊢
          have hne1 : L.mem s1 (atAF (L.ksb s1) 0#u64) ≠ 0#u64 := by rw [hks1]; exact hne
          have hp0 : L.mem s1 (atAF (L.ksb s1) 0#u64) ∈ Z.Pp := E1.j.1.vs.tmem 0#u64 (by decide) hne1
          rw [← hks1]
          rw [hfn_s5 _ (.vs _ (.pool _ 0#u64 hp0 (by decide)))
            (fun e => E.vsLeafA.2.2 _ hp0 0#u64 (by decide) (e ▸ hAsI))]
          exact E1.j.1.vs.asid0 hne1
      · -- pt
        intro p hp
        obtain ⟨t, ht1, hty, hpe⟩ := E1.j.1.vs.pt p hp
        have hkh : σ6.kheap (specPtr p) = some (.archObj (.pageTable t)) := by
          rw [hkh6_nonSlot (specPtr p)
            (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj p 4096 (Or.inl ⟨rfl, Or.inr (Or.inl hp)⟩)))
            (hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inr (Or.inl hp)⟩))
            (fun _ _ h => by rw [ht1] at h; cases h) (fun _ h => by rw [ht1] at h; cases h), ht1]
        refine ⟨t, hkh, hty, fun hr k hk => ?_⟩
        rw [hfn_s5 _ (.vs _ (.pt p k hp hk))
          (fun e => E.vsLeafA.2.1 p hp k hk (e ▸ hAsI))]
        exact hpe (hVsR51 p hr) k hk
      · -- high
        intro y hy
        obtain ⟨l1, hl1, hpe⟩ := E1.j.1.vs.high y hy
        have hkh : σ6.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1))) := by
          rw [hkh6_nonSlot (specPtr y)
            (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩))))
            (hkh4_ne y 8192 (by omega) (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩)))
            (fun _ _ h => by rw [hl1] at h; cases h) (fun _ h => by rw [hl1] at h; cases h), hl1]
        refine ⟨l1, hkh, fun ha k hk => ?_⟩
        rw [hfn_s5 _ (.vs _ (.high y k hy hk))
          (fun e => hT (wa y 4096#u64) k hk (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))) (e ▸ hAsI))]
        exact hpe (hActH51 y ha) k hk
      · -- pal
        intro p hp
        rcases Set.mem_insert_iff.1 hp with rfl | hp0
        · exact Nat.dvd_of_mod_eq_zero hfrAl
        · exact E1.j.1.vs.pal p hp0
    -- `ExtVsRelA` at `Z'.Pp = insert frame Z.Pp`
    have hExt6 : ExtVsRelA (insert frame Z.Pp) Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s5) σ6 := by
      have hExt1 := E1.j.1.ext
      have hS2Root51 : ∀ r ∈ Z.X, ∀ j : U64, j.val < 1024 → L.mem s5 (peAF r j) = L.mem s1 (peAF r j) := by
        intro r hr j hj
        by_cases hj5 : j.val < 512
        · exact hfn_s5 _ (.ext _ (.s2lo r j hr hj5))
            (fun e => hT r j hj5 (Or.inl (Or.inr ⟨r, hr, Or.inl rfl⟩)) (e ▸ hAsI))
        · set j' : U64 := ⟨BitVec.ofNat 64 (j.val - 512)⟩
          have hj'v : j'.val = j.val - 512 := by
            change (j.val - 512) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
          have hpeEq : peAF r j = peAF (wa r 4096#u64) j' := by
            have hral : r.val % 8192 = 0 := Nat.mod_eq_zero_of_dvd (hExt1.xal r hr)
            have hrlt : r.val < 2 ^ 64 := by simpa using r.hBounds
            apply UScalar.eq_of_val_eq
            unfold peAF
            have hm1 : (core.num.U64.wrapping_mul j 8#u64).val = 8 * j.val := by
              simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
            have hm2 : (core.num.U64.wrapping_mul j' 8#u64).val = 8 * j'.val := by
              simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
            have hr4 : (wa r 4096#u64).val = r.val + 4096 := by
              rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
            rw [wa_valP, wa_valP, hm1, hm2, hr4, hj'v, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hpeEq]
          exact hfn_s5 _ (.ext _ (.s2hi r j' hr (by omega)))
            (fun e => hT (wa r 4096#u64) j' (by omega) (Or.inl (Or.inr ⟨r, hr, Or.inr rfl⟩)) (e ▸ hAsI))
      have hActS2_51 : ∀ r, ActiveS2RootA (insert frame Z.Pp) Z.X σ6 r → ActiveS2RootA Z.Pp Z.X σ1 r := by
        rintro r ⟨hr, asid, p, f, ha0, hp, htab, hkh6, hf⟩
        rcases Set.mem_insert_iff.1 hp with rfl | hp0
        · obtain ⟨f0, hkhF, -⟩ := hVs6.pool p (Set.mem_insert p Z.Pp)
          have h54 : σ5.kheap (specPtr p) = σ4.kheap (specPtr p) := by
            rcases hSS5.kh (specPtr p) with h | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
            · exact h
            · simp [σ4] at h1
            · simp [σ4] at h1
          have hkhF' : σ6.kheap (specPtr p) = some (.archObj (.asidPool (fun _ => none))) := by
            simpa [σ6, σ4] using h54
          rw [hkhF'] at hkh6
          cases hkh6; simp at hf
        · obtain ⟨f1, hf1, -⟩ := E1.j.1.vs.pool p hp0
          have hneP : specPtr p ≠ specPtr frame := hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inl hp0⟩)
          have hkhEq : σ6.kheap (specPtr p) = σ1.kheap (specPtr p) :=
            hkh6_nonSlot (specPtr p)
              (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj p 4096 (Or.inl ⟨rfl, Or.inl hp0⟩)))
              hneP (fun _ _ h => by rw [hf1] at h; cases h) (fun _ h => by rw [hf1] at h; cases h)
          rw [hkhEq] at hkh6
          have hneHi : Fl4SpecA64.asidHighBitsOf asid ≠ hiBv := by
            intro he
            simp only [σ6, he, Function.update_self] at htab
            exact hneP (Option.some.inj htab).symm
          simp only [σ6, Function.update_of_ne hneHi, hGlob5.asid] at htab
          exact ⟨hr, asid, p, f, ha0, hp0, htab, hkh6, hf⟩
      have hS2R51 : ∀ q, S2ReachA (insert frame Z.Pp) Z.X Z.T2 Z.Sh2 (L.mem s5) σ6 q →
          S2ReachA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s1) σ1 q := by
        intro q hq
        induction hq with
        | root ha => exact .root (hActS2_51 _ ha)
        | @stepRoot r j ha hj h3 ht2 =>
          have ha1 := hActS2_51 _ ha
          have hj1k : j.val < 1024 := by
            unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf at hj
            split_ifs at hj <;> dsimp only at hj <;> omega
          rw [hS2Root51 r ha1.1 j hj1k] at h3 ht2 ⊢
          exact .stepRoot ha1 hj h3 ht2
        | @stepPt t k _ ht h12 hk h3 ht2 ih =>
          rw [hfn_s5 _ (.ext _ (.s2pt t k ht hk))
            (fun e => hT t k hk (Or.inl (Or.inl ht)) (e ▸ hAsI))] at h3 ht2 ⊢
          exact .stepPt ih ht h12 hk h3 ht2
      refine ⟨?_, ?_, hExt1.tsh, ?_, ?_, hExt1.xal, hExt1.tal, ?_, hExt1.t2x, ?_, ?_⟩
      · intro r hr
        obtain ⟨es, hes1, hpe⟩ := hExt1.s2root r hr
        have hkh : σ6.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) := by
          rw [hkh6_nonSlot (specPtr r)
            (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩))))
            (hkh4_ne r 8192 (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩)))
            (fun _ _ h => by rw [hes1] at h; cases h) (fun _ h => by rw [hes1] at h; cases h), hes1]
        refine ⟨es, hkh, fun ha j hj htm => ?_⟩
        rw [hS2Root51 r hr j hj]
        exact hpe (hActS2_51 r ha) j hj htm
      · intro t ht
        obtain ⟨pt, hpt1, hty, hpe⟩ := hExt1.s2pt t ht
        have hkh : σ6.kheap (specPtr t) = some (.archObj (.pageTable pt)) := by
          rw [hkh6_nonSlot (specPtr t)
            (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj t 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ht))⟩)))
            (hkh4_ne t 4096 (by omega) (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ht))⟩))
            (fun _ _ h => by rw [hpt1] at h; cases h) (fun _ h => by rw [hpt1] at h; cases h), hpt1]
        refine ⟨pt, hkh, hty, fun hr k hk => ?_⟩
        rw [hfn_s5 _ (.ext _ (.s2pt t k ht hk))
          (fun e => hT t k hk (Or.inl (Or.inl ht)) (e ▸ hAsI))]
        exact hpe (hS2R51 t hr) k hk
      · intro y hy
        rw [hfn_s5 _ (.ext _ (.wl0 y hy))
          (fun e => hYAs y hy 511#u64 (by decide) (e ▸ hAsI))]
        exact hExt1.wl0 y hy
      · intro y hy k hk
        rw [hfn_s5 _ (.ext _ (.wlo y k hy hk))
          (fun e => hYAs y hy k (by omega) (e ▸ hAsI))]
        exact hExt1.wlo y hy k hk
      · -- pgd
        intro p hp
        refine ⟨?_, (hExt1.pgd p hp).2⟩
        intro hvs
        rcases hvs with (rfl | hp0) | hp1 | ⟨y, hy, rfl⟩
        · rcases hp with ht2 | ⟨r, hr, rfl | rfl⟩
          · rcases hdisj p 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ht2))⟩) with h | h <;> omega
          · rcases hdisj p 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩)) with h | h <;> omega
          · have hral : r.val % 8192 = 0 := Nat.mod_eq_zero_of_dvd (hExt1.xal r hr)
            have hrlt : r.val < 2 ^ 64 := by simpa using r.hBounds
            have h4 : (wa r 4096#u64).val = r.val + 4096 := by
              rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
            rcases hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩)) with h | h <;> omega
        · exact (hExt1.pgd p hp).1 (Or.inl hp0)
        · exact (hExt1.pgd p hp).1 (Or.inr (Or.inl hp1))
        · exact (hExt1.pgd _ hp).1 (Or.inr (Or.inr ⟨y, hy, rfl⟩))
      · -- ypg
        intro y hy hvs
        rcases hvs with (rfl | hp0) | hp1 | ⟨y', hy', hEq⟩
        · rcases hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩)) with h | h <;> omega
        · exact hExt1.ypg y hy (Or.inl hp0)
        · exact hExt1.ypg y hy (Or.inr (Or.inl hp1))
        · exact hExt1.ypg y hy (Or.inr (Or.inr ⟨y', hy', hEq⟩))
      · -- ypp
        intro y hy hmem
        rcases Set.mem_insert_iff.1 hmem with hEq | hp0
        · have hyal : y.val % 8192 = 0 := Nat.mod_eq_zero_of_dvd (E1.j.1.vs.yal y hy)
          have hylt : y.val < 2 ^ 64 := by simpa using y.hBounds
          have h4 : (wa y 4096#u64).val = y.val + 4096 := by
            rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hfv := congrArg UScalar.val hEq
          rcases hdisj y 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hy⟩)) with h | h <;> omega
        · exact hExt1.ypp y hy hp0
    -- `VsUniqA` across installing the empty pool `frame` (`VsUniqA.of_poolGrow`)
    have hnone : σ1.archState.armAsidTable hiBv = none := by
      have h := E.j.1.vs.table i hi
      rw [hfree] at h
      exact h.trans (by unfold optPtrA; simp)
    have hz1 : L.mem s1 (atAF (L.ksb s1) i) = 0#u64 := by
      by_contra hne
      have h := E1.j.1.vs.table i hi
      rw [hnone] at h
      unfold optPtrA at h; rw [if_neg hne] at h; cases h
    have hkhEqP : ∀ p ∈ Z.Pp, σ6.kheap (specPtr p) = σ1.kheap (specPtr p) := fun p hp0 => by
      obtain ⟨f1, hf1, -⟩ := E1.j.1.vs.pool p hp0
      have hneP : specPtr p ≠ specPtr frame := hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inl hp0⟩)
      exact hkh6_nonSlot (specPtr p)
        (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj p 4096 (Or.inl ⟨rfl, Or.inl hp0⟩)))
        hneP (fun _ _ h => by rw [hf1] at h; cases h) (fun _ h => by rw [hf1] at h; cases h)
    have hneHiG : ∀ asid : Fl4SpecA64.Asid, σ1.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf asid) ≠ none →
        Fl4SpecA64.asidHighBitsOf asid ≠ hiBv := fun asid h he => h (by rw [he]; exact hnone)
    have hS2gen : ∀ (asid : Fl4SpecA64.Asid) (p : U64) (f : Fl4SpecA64.AsidPool), p ∈ insert frame Z.Pp →
        σ6.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf asid) = some (specPtr p) →
        σ6.kheap (specPtr p) = some (.archObj (.asidPool f)) →
        (∃ r', f (Fl4SpecA64.asidLowBitsOf asid) = some (.asidPoolVSpace r')) →
        p ∈ Z.Pp ∧ σ1.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf asid) = some (specPtr p) ∧
          σ1.kheap (specPtr p) = some (.archObj (.asidPool f)) := by
      intro asid p f hp htab hkh6 hex
      rcases Set.mem_insert_iff.1 hp with rfl | hp0
      · obtain ⟨f0, hkhF, -⟩ := hVs6.pool p (Set.mem_insert p Z.Pp)
        have h54 : σ5.kheap (specPtr p) = σ4.kheap (specPtr p) := by
          rcases hSS5.kh (specPtr p) with h | ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩
          · exact h
          · simp [σ4] at h1
          · simp [σ4] at h1
        have hkhF' : σ6.kheap (specPtr p) = some (.archObj (.asidPool (fun _ => none))) := by
          simpa [σ6, σ4] using h54
        rw [hkhF'] at hkh6
        cases hkh6
        obtain ⟨r', hf⟩ := hex
        simp at hf
      · obtain ⟨f1, hf1, -⟩ := E1.j.1.vs.pool p hp0
        have hneP : specPtr p ≠ specPtr frame := hkh4_ne p 4096 (by omega) (Or.inl ⟨rfl, Or.inl hp0⟩)
        rw [hkhEqP p hp0] at hkh6
        have hneHi : Fl4SpecA64.asidHighBitsOf asid ≠ hiBv := by
          intro he
          simp only [σ6, he, Function.update_self] at htab
          exact hneP (Option.some.inj htab).symm
        simp only [σ6, Function.update_of_ne hneHi, hGlob5.asid] at htab
        exact ⟨hp0, htab, hkh6⟩
    have hVsu6 : VsUniqA Z.th (insert frame Z.Pp) Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s5) (L.ksb s5) σ6 := by
      rw [hks51]
      refine E1.j.1.vsu.of_poolGrow E1.j.1.ext.xal ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro b hb
        rcases hb with ⟨r, k, hr, hk⟩ | ⟨r, k, hr, hk⟩ | ⟨t, k, ht, hk⟩ | ⟨y, hy⟩ | ⟨y, k, hy, hk⟩
        · exact hfn_s5 _ (.ext _ (.s2lo r k hr hk))
            (fun e => hT r k hk (Or.inl (Or.inr ⟨r, hr, Or.inl rfl⟩)) (e ▸ hAsI))
        · exact hfn_s5 _ (.ext _ (.s2hi r k hr hk))
            (fun e => hT (wa r 4096#u64) k hk (Or.inl (Or.inr ⟨r, hr, Or.inr rfl⟩)) (e ▸ hAsI))
        · exact hfn_s5 _ (.ext _ (.s2pt t k ht hk))
            (fun e => hT t k hk (Or.inl (Or.inl ht)) (e ▸ hAsI))
        · exact hfn_s5 _ (.ext _ (.wl0 y hy))
            (fun e => hYAs y hy 511#u64 (by decide) (e ▸ hAsI))
        · exact hfn_s5 _ (.ext _ (.wlo y k hy hk))
            (fun e => hYAs y hy k (by omega) (e ▸ hAsI))
      · intro t k htab hk
        rcases htab with ht | ⟨y, hy, rfl⟩
        · exact hfn_s5 _ (.vs _ (.pt t k ht hk)) (fun e => E.vsLeafA.2.1 t ht k hk (e ▸ hAsI))
        · exact hfn_s5 _ (.vs _ (.high y k hy hk))
            (fun e => hT (wa y 4096#u64) k hk (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))) (e ▸ hAsI))
      · intro a raw h
        rw [← hks51] at h
        exact hActR51 a raw h
      · rintro a raw ⟨hi', lo, hhi', hlo, ha', pool, hp, hpne, htab, hw, hrne⟩
        have he : hi' ≠ i := fun e => by subst e; exact hpne (htab.symm.trans hz1)
        refine ⟨hi', lo, hhi', hlo, ha', pool, Set.mem_insert_of_mem _ hp, hpne, ?_, ?_, hrne⟩
        · rw [hks1, hfn_s5 _ (by rw [← hks1]; exact .vs _ (.asid hi' hhi')) (hAtNeAt hi' hhi' he), ← hks1]
          exact htab
        · rw [hfn_s5 _ (.vs _ (.pool pool lo hp hlo)) (fun e => E.vsLeafA.2.2 pool hp lo hlo (e ▸ hAsI))]
          exact hw
      · rintro r ⟨hr, asid, p, f, ha0, hp, htab, hkh6, hf⟩
        obtain ⟨hp0, ht1, hk1⟩ := hS2gen asid p f hp htab hkh6 ⟨_, hf⟩
        exact ⟨hr, asid, p, f, ha0, hp0, ht1, hk1, hf⟩
      · rintro a r ⟨hr, p, f, ha0, hp, htab, hkh6, hf⟩
        obtain ⟨hp0, ht1, hk1⟩ := hS2gen _ p f hp htab hkh6 ⟨_, hf⟩
        exact ⟨hr, p, f, ha0, hp0, ht1, hk1, hf⟩
      · rintro a r ⟨hr, p, f, ha0, hp, htab, hkh6, hf⟩
        have hne : Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 a.val) ≠ hiBv :=
          hneHiG _ (by rw [htab]; exact fun h => by cases h)
        refine ⟨hr, p, f, ha0, Set.mem_insert_of_mem _ hp, ?_, ?_, hf⟩
        · simp only [σ6, Function.update_of_ne hne, hGlob5.asid]; exact htab
        · rw [hkhEqP p hp]; exact hkh6
      · exact PtClosedA.of_cap fun y hy => by
          rcases hcap5_cases y hy with h | h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h]; exact ⟨(fun _ _ _ _ e => by cases e), NoRootKindA.untyped _ _ _ _⟩)
          · exact Or.inr (by rw [h]; exact ⟨(fun _ _ _ _ e => by cases e),
              NoRootKindA.of_ne (fun _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e) (fun _ _ _ e => by cases e)⟩)
    -- Cap-based fields (`cv`, `pml`, `VcpuCoreA.cap`, `Stage2CoreA.cap`, `HighVSpaceCoreA.cap`)
    have hJAt6 : JAtZA (L := L) AR Z' s5 a σ6 m := by
      refine ⟨⟨hSt6, hCdt6, hSch6, E1.j.1.ar, hks51.symm ▸ E1.j.1.place, hIrq6, hRest6⟩,
        E1.j.1.thT, E1.j.1.csN, ?_, ?_, ?_, ?_, hks51.symm ▸ E1.j.1.ksFit, E1.j.1.scOffD,
        ?_, ?_, hVs6, hExt6, hVsu6⟩
      · intro c hc; rw [hnode51 c hc _ (Or.inr (Or.inl rfl))]; exact E1.j.1.idleT c hc
      · intro c hc; rw [hnode51 c hc _ (Or.inr (Or.inr (Or.inr rfl)))]; exact E1.j.1.idleC c hc
      · intro c hc; rw [hnode51 c hc _ (Or.inl rfl)]; exact E1.j.1.curT c hc
      · intro c hc; rw [hnode51 c hc _ (Or.inr (Or.inr (Or.inl rfl)))]; exact E1.j.1.cscC c hc
      · intro y hy; rcases hcap5_cases y hy with h | h | h <;> rw [h]
        · exact E1.j.1.cv y hy
        · trivial
        · trivial
      · intro y hy p mp asid h
        rcases hcap5_cases y hy with h' | h' | h' <;> rw [h'] at h
        · exact E1.j.1.pml y hy p mp asid h
        · cases h
        · cases h
    -- Extension records: `VcpuCoreA`, `Stage2CoreA`, `HighVSpaceCoreA`
    have hVc6 : VcpuCoreA (L := L) Z' s5 σ6 := by
      refine ⟨fun v hv => ?_, fun q x hq => ?_, fun t ht => ?_, fun y hy p h => ?_⟩
      · obtain ⟨x, hx1, h1, h2⟩ := E1.j.2.1.obj v hv
        have hkh : σ6.kheap (specPtr v) = some (.archObj (.vcpu x)) := by
          rw [hkh6_nonSlot (specPtr v)
            (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj v 4096 (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩)))
            (hkh4_ne v 4096 (by omega) (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hv)))⟩))
            (fun _ _ h => by rw [hx1] at h; cases h) (fun _ h => by rw [hx1] at h; cases h), hx1]
        refine ⟨x, hkh, ?_, ?_⟩
        · rw [hfn_s5 v (.vcpu v v hv (Or.inl rfl))
            (fun e => E.vsVc _ (.asid i hi) ⟨v, hv, 0#u64, by decide, by decide, by rw [hwa0]; exact e.symm⟩)]
          exact h1
        · rw [hfn_s5 _ (.vcpu v (wa v 24#u64) hv (Or.inr rfl))
            (fun e => E.vsVc _ (.asid i hi) ⟨v, hv, 24#u64, by decide, by decide, e.symm⟩)]
          exact h2
      · -- back
        have hq4 : σ4.kheap q = some (.archObj (.vcpu x)) := by
          rcases hSS5.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq
          · rw [h2] at hq; cases hq
          · rw [h2] at hq; cases hq
        have hq3 : σ3.kheap q = some (.archObj (.vcpu x)) := by
          by_cases he : q = specPtr frame
          · subst he; simp [σ4] at hq4
          · simpa [σ4, Function.update_of_ne he] using hq4
        have hq2 : σ2.kheap q = some (.archObj (.vcpu x)) := by
          rcases hSS3.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq3
          · rw [h2] at hq3; cases hq3
          · rw [h2] at hq3; cases hq3
        exact E1.j.2.1.back q x (hdet_inv q _ hq2)
      · obtain ⟨x1, x6, hx1, hx6, hnc⟩ := hkh6_tcb t ((E1.j.1.thT t).2 ht)
        obtain ⟨_, _, _, _, har', hex'⟩ := tcbNcA_eq hnc
        obtain ⟨x1', hx1', h1, h2⟩ := E1.j.2.1.tcb t ht
        rw [hx1] at hx1'; cases Option.some.inj hx1'
        have hfit := E.j.1.place.fit t .tcb ((E.j.1.thT t).2 ht)
        have hts : ObjKindA.tcb.size = 4096 := rfl
        rw [hts] at hfit
        have h1v : (wa t 3664#u64).val = t.val + 3664 := by
          rw [wa_valP, show (3664#u64 : U64).val = 3664 from rfl, Nat.mod_eq_of_lt (by omega)]
        have h2v : (runVcpuA t).val = t.val + 3672 := by
          unfold runVcpuA; rw [wa_valP, show (3672#u64 : U64).val = 3672 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ⟨x6, hx6, ?_, ?_⟩
        · rw [har', hfn_s5 _ (.tcb t (wa t 3664#u64) ht (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            (hAtOffHeap _ (Or.inl ⟨t, ht, by omega, by rw [hts]; omega⟩))]
          exact h1
        · rw [hex', hfn_s5 _ (.tcb t (runVcpuA t) ht (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            (hAtOffHeap _ (Or.inl ⟨t, ht, by omega, by rw [hts]; omega⟩))]
          exact h2
      · rcases hcap5_cases y hy with h' | h' | h' <;> rw [h'] at h
        · exact E1.j.2.1.cap y hy p h
        · cases h
        · cases h
    have hS26 : Stage2CoreA (L := L) Z' s5 σ6 := by
      refine ⟨fun r hr => ?_, fun q es hq => ?_, fun y hy p l mp asid va h => ?_⟩
      · obtain ⟨es, hes1⟩ := E1.j.2.2.1.obj r hr
        exact ⟨es, by rw [hkh6_nonSlot (specPtr r)
          (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩))))
          (hkh4_ne r 8192 (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl hr⟩)))
          (fun _ _ h => by rw [hes1] at h; cases h) (fun _ h => by rw [hes1] at h; cases h), hes1]⟩
      · have hq4 : σ4.kheap q = some (.archObj (.ext (.stage2Root es))) := by
          rcases hSS5.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq
          · rw [h2] at hq; cases hq
          · rw [h2] at hq; cases hq
        have hq3 : σ3.kheap q = some (.archObj (.ext (.stage2Root es))) := by
          by_cases he : q = specPtr frame
          · subst he; simp [σ4] at hq4
          · simpa [σ4, Function.update_of_ne he] using hq4
        have hq2 : σ2.kheap q = some (.archObj (.ext (.stage2Root es))) := by
          rcases hSS3.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq3
          · rw [h2] at hq3; cases hq3
          · rw [h2] at hq3; cases hq3
        exact E1.j.2.2.1.back q es (hdet_inv q _ hq2)
      · rcases hcap5_cases y hy with h' | h' | h' <;> rw [h'] at h
        · exact E1.j.2.2.1.cap y hy p l mp asid va h
        · cases h
        · cases h
    have hHv6 : HighVSpaceCoreA (L := L) Z' s5 σ6 := by
      refine ⟨fun r hr => ?_, fun q l1 hq => ?_, fun y hy p mp asid h => ?_⟩
      · obtain ⟨l1, hl1⟩ := E1.j.2.2.2.obj r hr
        exact ⟨l1, by rw [hkh6_nonSlot (specPtr r)
          (not_mem_detype_of_disjA (by omega) hfrAl hfrFit (hdisj r 8192 (Or.inr (Or.inl ⟨rfl, Or.inr hr⟩))))
          (hkh4_ne r 8192 (by omega) (Or.inr (Or.inl ⟨rfl, Or.inr hr⟩)))
          (fun _ _ h => by rw [hl1] at h; cases h) (fun _ h => by rw [hl1] at h; cases h), hl1]⟩
      · have hq4 : σ4.kheap q = some (.archObj (.ext (.highVSpace l1))) := by
          rcases hSS5.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq
          · rw [h2] at hq; cases hq
          · rw [h2] at hq; cases hq
        have hq3 : σ3.kheap q = some (.archObj (.ext (.highVSpace l1))) := by
          by_cases he : q = specPtr frame
          · subst he; simp [σ4] at hq4
          · simpa [σ4, Function.update_of_ne he] using hq4
        have hq2 : σ2.kheap q = some (.archObj (.ext (.highVSpace l1))) := by
          rcases hSS3.kh q with h | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2, _⟩
          · exact h.symm.trans hq3
          · rw [h2] at hq3; cases hq3
          · rw [h2] at hq3; cases hq3
        exact E1.j.2.2.2.back q l1 (hdet_inv q _ hq2)
      · rcases hcap5_cases y hy with h' | h' | h' <;> rw [h'] at h
        · exact E1.j.2.2.2.cap y hy p mp asid h
        · cases h
        · cases h
    exact ⟨hJAt6, hVc6, hS26, hHv6⟩
  -- Build `CarryA` preservation
  have hCarry : CarryA Z (L.mem s) σ → CarryA Z' (L.mem s5) σ6 := by
    intro hC
    refine ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => ?_), ?_⟩
    · rcases hcap5_cases y hy with h | h | h
      · exact Or.inl (by rw [h]; show capA st s1 y = capA st s y; exact hOS1.capA (RS.sub y hy))
      · exact Or.inr (fun _ _ _ he => by rw [h] at he; cases he)
      · exact Or.inr (fun _ _ _ he => by rw [h] at he; cases he)
    · have hty : TyKeepA σ σ6 := by
        have h10 := TyKeepA.stUpdA hkT .restart
        have h21 : TyKeepA σ1 σ2 :=
          ⟨fun o r cs ho => ⟨cs, hdet_inv o _ ho⟩, fun o t ho => ⟨t, hdet_inv o _ ho⟩⟩
        have h32 : TyKeepA σ2 σ3 := by
          refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
          · rcases hSS3.kh o with h | ⟨r', c1, c2, h1, h2⟩ | ⟨_, _, _, h2, _⟩
            · exact ⟨cs, h ▸ ho⟩
            · rw [h2] at ho; cases Option.some.inj ho; exact ⟨c1, h1⟩
            · rw [h2] at ho; cases ho
          · rcases hSS3.kh o with h | ⟨_, _, _, _, h2⟩ | ⟨t1, t2, h1, h2, _⟩
            · exact ⟨t, h ▸ ho⟩
            · rw [h2] at ho; cases ho
            · rw [h2] at ho; cases Option.some.inj ho; exact ⟨t1, h1⟩
        have h43 : TyKeepA σ3 σ4 := by
          refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
          · by_cases he : o = specPtr frame
            · simp [σ4, he] at ho
            · simp [σ4, he] at ho; exact ⟨cs, ho⟩
          · by_cases he : o = specPtr frame
            · simp [σ4, he] at ho
            · simp [σ4, he] at ho; exact ⟨t, ho⟩
        have h54 : TyKeepA σ4 σ5 := by
          refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
          · rcases hSS5.kh o with h | ⟨r', c1, c2, h1, h2⟩ | ⟨_, _, _, h2, _⟩
            · exact ⟨cs, h ▸ ho⟩
            · rw [h2] at ho; cases Option.some.inj ho; exact ⟨c1, h1⟩
            · rw [h2] at ho; cases ho
          · rcases hSS5.kh o with h | ⟨_, _, _, _, h2⟩ | ⟨t1, t2, h1, h2, _⟩
            · exact ⟨t, h ▸ ho⟩
            · rw [h2] at ho; cases ho
            · rw [h2] at ho; cases Option.some.inj ho; exact ⟨t1, h1⟩
        exact ((((h10.trans h21).trans h32).trans h43).trans h54).trans (TyKeepA.of_kheap rfl)
      have hfm3 : FinMA (L.mem s3) Z.G.chains := by
        have hok3 : ∀ y ∈ Z.G.chains.flatten, okeyA (capAtA (L.mem s3) y) = okeyA (capAtA (L.mem s) y) := fun y hy => by
          have hyO := ((hTr.lk.members y).1 hy).1
          show okeyA (capA st s3 y) = okeyA (capA st s y)
          rw [hcap3_all y hyO]
          by_cases e : y = cslotAddrA parent
          · subst e; rw [hcp2, hcp]; rfl
          · rw [hko2 y hyO e, hOS1.capA hyO]
        have hzb3 : ∀ y ∈ Z.G.chains.flatten, isZbA (capAtA (L.mem s3) y) = isZbA (capAtA (L.mem s) y) := fun y hy => by
          have hyO := ((hTr.lk.members y).1 hy).1
          show isZbA (capA st s3 y) = isZbA (capA st s y)
          rw [hcap3_all y hyO]
          by_cases e : y = cslotAddrA parent
          · subst e; rw [hcp2, hcp]; rfl
          · rw [hko2 y hyO e, hOS1.capA hyO]
        have hfr3 : ∀ y ∈ Z.G.chains.flatten, isFrameA (capAtA (L.mem s3) y) = isFrameA (capAtA (L.mem s) y) := fun y hy => by
          have hyO := ((hTr.lk.members y).1 hy).1
          show isFrameA (capA st s3 y) = isFrameA (capA st s y)
          rw [hcap3_all y hyO]
          by_cases e : y = cslotAddrA parent
          · subst e; rw [hcp2, hcp]; rfl
          · rw [hko2 y hyO e, hOS1.capA hyO]
        have hgr3 : ∀ y ∈ Z.G.chains.flatten, grefA (capAtA (L.mem s3) y) = grefA (capAtA (L.mem s) y) := fun y hy => by
          have hyO := ((hTr.lk.members y).1 hy).1
          show grefA (capA st s3 y) = grefA (capA st s y)
          rw [hcap3_all y hyO]
          by_cases e : y = cslotAddrA parent
          · subst e; rw [hcp2, hcp]; rfl
          · rw [hko2 y hyO e, hOS1.capA hyO]
        have hov3 : ∀ x ∈ Z.G.chains.flatten, ∀ y ∈ Z.G.chains.flatten,
            OvlA (absCapA (capAtA (L.mem s3) x)) (absCapA (capAtA (L.mem s3) y)) ↔
            OvlA (absCapA (capAtA (L.mem s) x)) (absCapA (capAtA (L.mem s) y)) := fun x hx y hy => by
          simp only [ovlA_iff, hgr3 x hx, hgr3 y hy]
        refine ⟨fun ch1 h1 ch2 h2 x hx y hy ho =>
            hC.2.fm.conn ch1 h1 ch2 h2 x hx y hy
              ((hov3 x (List.mem_flatten.2 ⟨ch1, h1, hx⟩) y (List.mem_flatten.2 ⟨ch2, h2, hy⟩)).1 ho),
          fun ch hch i j k y z y' hy hz hy' hij hjk heq hne hnf => by
            have hyf := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hy⟩
            have hzf := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hz⟩
            have hy'f := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hy'⟩
            rw [hok3 z hzf, hok3 y hyf]
            rw [hok3 y hyf, hok3 y' hy'f] at heq
            rw [hok3 y hyf] at hne hnf
            exact hC.2.fm.chunk ch hch i j k y z y' hy hz hy' hij hjk heq hne hnf,
          fun x hx y hy hne ho hzx hzy hnf => by
            rw [hok3 x hx, hok3 y hy]
            exact hC.2.fm.key x hx y hy hne ((hov3 x hx y hy).1 ho)
              (by rwa [← hzb3 x hx]) (by rwa [← hzb3 y hy]) (by rwa [← hfr3 x hx, ← hfr3 y hy]),
          fun x hx y hy hne hzx ho =>
            hC.2.fm.zfin x hx y hy hne (by rwa [← hzb3 x hx]) ((hov3 x hx y hy).1 ho)⟩
      have hnoOvl3 : ∀ y ∈ Z.G.chains.flatten,
          ¬ OvlA (absCapA (.AsidPool frame base)) (absCapA (capAtA (L.mem s3) y)) := by
        intro y hy ho
        have ⟨r, hr1, hr2⟩ := (ovlA_iff _ _).1 ho
        have hrEq : r = .objRef (specPtr frame) := Option.some.inj (by simpa [grefA] using hr1.symm)
        subst hrEq
        have hyO := ((hTr3.lk.members y).1 hy).1
        have hphys_of : ∀ c : capability.Cap, grefA c = some (.objRef (specPtr frame)) →
            physA c = true ∧ isUtA c = false ∧ baseA c = frame.val := by
          intro c hc
          cases c <;> simp only [grefA] at hc
          all_goals try cases hc
          all_goals
            have hp : _ = frame := specPtr_inj (by injection hc with h1; injection h1)
            subst hp
            refine ⟨?_, rfl, ?_⟩
            · exact okinj ((physA_eq _).symm.trans rfl)
            · unfold baseA; exact congrArg UScalar.val (okinj ((ptrA_eq _).symm.trans rfl))
        have hphys_base := hphys_of (capA st s3 y) hr2
        have hyne : y ≠ cslotAddrA parent := fun e => by
          have := hphys_base.2.1; rw [e, hcp3] at this; cases this
        have hdisjA : DisjA (capA st s3 y) (capA st s3 (cslotAddrA parent)) := by
          by_contra hndisj
          rcases hTr3.ut.drange _ hpO frame 12#u64 4096#u64 false hcp3 y hyO hyne hphys_base.1 hndisj with hd | hd
          · exact hnd1 y hd
          · have hut := hTr3.ut.anc y (cslotAddrA parent) hd (by rw [hcp3]; rfl)
            rw [hphys_base.2.1] at hut; cases hut
        have hbaseP : baseA (capA st s3 (cslotAddrA parent)) = frame.val := by
          rw [hcp3]; unfold baseA; rw [ptrA_ut]
        have htopP : topA (capA st s3 (cslotAddrA parent)) = frame.val + 4095 := by
          rw [hcp3]; unfold topA; rw [ptrA_ut, sizeA_ut]
          have hm : (mskA 12#u64).val = 4095 := mskA_val (by decide)
          rw [wa_valP, hm]; exact Nat.mod_eq_of_lt (by omega)
        have hregY := hTr3.ut.reg y hyO hphys_base.1
        rcases hdisjA with h1 | h2
        · rw [hbaseP] at h1; omega
        · rw [htopP] at h2; omega
      have hfm4 : FinMA (L.mem s4) (insG (cslotAddrA parent) (cslotAddrA dest) Z.G.chains) :=
        finMA_insAsidPoolA hfm3 hTr3.lk.nodup hpG3 hdG3
          (by show okeyA (capA st s3 _) = none; rw [hcp3]; rfl)
          (fun y hy => hkeep4 y ((hTr3.lk.members y).1 hy).1 (fun e => hdG3 (e ▸ hy)))
          hsd4 hnoOvl3
      have hfm5 : FinMA (L.mem s5) G'.chains := by
        have hcap5m : ∀ y ∈ G'.chains.flatten, capAtA (L.mem s5) y = capAtA (L.mem s4) y := fun y hy => by
          have hyO := ((hT5.lk.members y).1 hy).1
          exact hcap5_eq y hyO
        refine ⟨fun ch1 h1 ch2 h2 x hx y hy ho =>
            hfm4.conn ch1 h1 ch2 h2 x hx y hy (by
              rwa [hcap5m x (List.mem_flatten.2 ⟨ch1, h1, hx⟩), hcap5m y (List.mem_flatten.2 ⟨ch2, h2, hy⟩)] at ho),
          fun ch hch i j k y z y' hy hz hy' hij hjk heq hne hnf => by
            have hyf := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hy⟩
            have hzf := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hz⟩
            have hy'f := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hy'⟩
            rw [hcap5m z hzf, hcap5m y hyf]
            rw [hcap5m y hyf, hcap5m y' hy'f] at heq
            rw [hcap5m y hyf] at hne hnf
            exact hfm4.chunk ch hch i j k y z y' hy hz hy' hij hjk heq hne hnf,
          fun x hx y hy hne ho hzx hzy hnf => by
            rw [hcap5m x hx] at ho hzx hnf ⊢
            rw [hcap5m y hy] at ho hzy hnf ⊢
            exact hfm4.key x hx y hy hne ho hzx hzy hnf,
          fun x hx y hy hne hzx ho => by
            rw [hcap5m x hx] at hzx ho
            rw [hcap5m y hy] at ho
            exact hfm4.zfin x hx y hy hne hzx ho⟩
      exact ⟨hC.2.kt.of_typesA hty.1 hty.2, hfm5⟩
  have hExpo : MakePoolExpoA st H OS s s5 σ1 σ6 parent dest frame i base := by
    have sA : Aligned (stA (L.curW s)) := by
      rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)
    have hW1 : WritesIn st s1 s5 (fun b => W7.CapW H.tcbs {b | InOS OS b} ∅ b ∨
        (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = atAF (L.ksb s) i) := by
      refine ⟨hks5.trans hks1.symm, hcpu5.trans hcpu1.symm, fun b hb hn => ?_⟩
      have hnC : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := fun h => hn (Or.inl h)
      have hnF : ¬ (frame.val ≤ b.val ∧ b.val < frame.val + 4096) := fun h => hn (Or.inr (Or.inl h))
      have hnA : b ≠ atAF (L.ksb s) i := fun h => hn (Or.inr (Or.inr h))
      have hnotCapIs : ¬ W7.CapW H.tcbs {b | InOS OS_is b} ∅ b := fun hc =>
        hnC (hc.imp id fun ⟨⟨y, hy, h1, h2⟩, h3⟩ => ⟨⟨y, hy.1, h1, h2⟩, h3⟩)
      have h54 : L.mem s5 b = L.mem s4 b := L.mem_wr_ne hAtAl hb (fun e => hnA (UScalar.eq_of_val_eq e).symm)
      have h43 : L.mem s4 b = L.mem s3 b := hw4.2.2 b hb hnotCapIs
      have h32 : L.mem s3 b = L.mem s2 b := hzr_off b hb hnF
      have h21 : L.mem s2 b = L.mem s1 b := by
        have ha0 := hO.al0 hpO
        have ha8 := hO.al hpO (k := 8#u64) (by simp) (by simp)
        have hne0 : (cslotAddrA parent).val ≠ b.val := fun e =>
          hnC (Or.inr ⟨by rw [← UScalar.eq_of_val_eq e]; exact ⟨_, hpO, by omega, by omega⟩, by simp⟩)
        have hne8 : (wa (cslotAddrA parent) 8#u64).val ≠ b.val := fun e =>
          hnC (Or.inr ⟨by rw [← UScalar.eq_of_val_eq e]; refine ⟨_, hpO, ?_, ?_⟩ <;> rw [wa_valP, show (8#u64 : U64).val = 8 from rfl] <;> have := hO.fit _ hpO <;> omega, by simp⟩)
        rw [L.mem_wr_ne ha8 hb hne8, L.mem_wr_ne ha0 hb hne0]
      rw [h54, h43, h32, h21]
    refine ⟨⟨hks5, hcpu5, fun b hb hn => ?_⟩, hW1, ?_, ?_, ?_, ?_, hAtWr, hpool5, ?_⟩
    · exact (hW1.2.2 b hb (fun h => hn (h.elim Or.inl fun h => Or.inr (h.elim Or.inl fun h => Or.inr (Or.inr h))))).trans
        (L.mem_wr_ne sA hb (fun e => hn (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq e).symm)))))
    · rw [hcap5_eq _ hpO, hkeep4 _ hpO (fun e => hne_pd e.symm), hcp3]
    · rw [hcap5_eq _ hdO, hsd4]
    · intro y hy hyp hyd
      rw [hcap5_eq y hy, hkeep4 y hy hyd, hcap3_all y hy, hko2 y hy hyp, hOS1.capA hy]
    · intro y hy hyd hnn
      have hyG : y ∈ Z.G.chains.flatten := (hTr.lk.members y).2 ⟨hy, hnn⟩
      have ha24 := hO.al hy (k := 24#u64) (by simp) (by simp)
      have e54 : L.mem s5 (wa y 24#u64) = L.mem s4 (wa y 24#u64) :=
        L.mem_wr_ne hAtAl ha24 (hAtOffOS y hy 24#u64 (by decide))
      rw [revA_congr e54, hrv4 y hy hyd, revA_congr (h24_3 y (hmemSl y hyG))]
    · exact ⟨ms', ko3, σ5, hdelUm, hSS3, hSS5, setCap_wfA _ _ _ _ hset3, hWf5, (fun r cs hk => by rw [hSh3 r cs hk, hmax_eq]), hShape5, rfl⟩
  -- J5 at `s5`
  have hirq5 : ∀ j : U64, j.val < 5376 → L.mem s5 (irqStAddrA (L.ksb s) j) = L.mem s (irqStAddrA (L.ksb s) j) := by
    intro j hj
    have eI : irqStAddrA (L.ksb s) j = irqWordA (L.ksb s) j := rfl
    rw [eI]
    have hfn : FootNA (L := L) Z s1 (irqWordA (L.ksb s) j) := by rw [← hks1]; exact .irq j hj
    have hne : irqWordA (L.ksb s) j ≠ atAF (L.ksb s) i := fun e => by
      have h := congrArg UScalar.val e
      rw [irqWordA_val hksFit hj, atAF_valA hksFit hi] at h; omega
    rw [hfn_s5 _ hfn hne]
    have O := E.stOffA RS.vc
    have hsA : Aligned (stA (L.curW s)) := by
      rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)
    have hal : Aligned (irqWordA (L.ksb s) j) :=
      FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl _ (.irq j hj)
    exact L.mem_wr_ne hsA hal (fun e =>
      O.om _ (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))) (UScalar.eq_of_val_eq e).symm)
  have hG'par : G'.par = insParA Z.G.par (cslotAddrA parent) (cslotAddrA dest) true := by
    simp only [G', insGA, insParA, hInsB]
  have hJ5imp : (MdbInvA st Z.G.chains Z.G.par s ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st Z.G.chains s ∧ HandlersActiveA st Z.G.chains s) →
      (MdbInvA st G'.chains G'.par s5 ∧ Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G'.chains s5 ∧ HandlersActiveA st G'.chains s5) := by
    intro hJ
    obtain ⟨hI4, hR4⟩ := hJ4imp hJ
    have hI4' : MdbInvA st G'.chains G'.par s4 := by rw [hG'par]; exact hI4
    obtain ⟨hI5, hR5'⟩ := poolJ5_keepEqA hT5.lk hT5.tree hI4' hR4
      (fun y hy => hcap5_eq y ((hT5.lk.members y).1 hy).1)
      (fun y hy => by
        have hyO := ((hT5.lk.members y).1 hy).1
        have ha24 := hO.al hyO (k := 24#u64) (by simp) (by simp)
        exact L.mem_wr_ne hAtAl ha24 (hAtOffOS y hyO 24#u64 (by decide)))
    refine ⟨hI5, hR5', poolJ5_handlersA (frame := frame) (base := base) hJ.2.2 hpG3 (fun y hy j h => ?_) ?_ hks5 hirq5⟩
    · have hyO := ((hTr.lk.members y).1 hy).1
      have hyd : y ≠ cslotAddrA dest := fun e => hdG3 (e ▸ hy)
      rw [hcap5_eq y hyO, hkeep4 y hyO hyd] at h
      by_cases e : y = cslotAddrA parent
      · rw [e, hcp3] at h; cases h
      · rw [hcapS3 y hy e] at h; exact h
    · exact (hcap5_eq _ hdO).trans hsd4
  exact (WP.spec_ok _).2 ⟨σ1, hset, σ6, [], hperf, Z', rfl, rfl, hJ6, hTr5, hCarry, hExpo, hJ5imp⟩

end perform

/-! ## Complete `Cap::AsidControl` top (`decInv_asidControl_all_jA`) on `ArchTopPostA` -/

section asid_ctrl_top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxRecDepth 8000 in
private theorem labNA_ne_makePool_lt74 : ∀ n, n < 74 → n ≠ 58 →
    labNA n ≠ Fl4SpecA64.archL .armASIDControlMakePool := by
  decide

private theorem invType_specLabelWord_eqA {l : Fl4SpecA64.Fl4Label}
    (h : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord l) =
      .archInvocationLabel .armASIDControlMakePool) :
    l = Fl4SpecA64.archL .armASIDControlMakePool := by
  cases l with
  | spec l' =>
    unfold Fl4SpecA64.specLabelWord at h
    rw [invocationType_fromEnumA l'] at h
    rw [h]
  | ext e =>
    unfold Fl4SpecA64.specLabelWord at h
    have h0 : Fl4SpecA64.invocationType (0 : Fl4SpecA64.Word) = .genInvocationLabel .invalidInvocation :=
      invocationType_fromEnumA (.genInvocationLabel .invalidInvocation)
    rw [h0] at h; cases h

private theorem extra01_eqA {ex : Aeneas.Std.Array obj.Slot 3#usize} :
    vspace.extra ex 0#usize = ok (if exAtA ex 0 = 0#u64 then none else some (exAtA ex 0)) ∧
    vspace.extra ex 1#usize = ok (if exAtA ex 1 = 0#u64 then none else some (exAtA ex 1)) := by
  constructor
  · exact extra0_eqA (exAtA_idx0 ex)
  · unfold vspace.extra obj.Slot.is_null
    have hidx : ex.index_usize 1#usize = ok (exAtA ex 1) := exAtA_idx1 ex
    simp only [show ¬(1#usize ≥ 3#usize) by decide, ↓reduceIte, hidx, bind_ok]
    by_cases h : exAtA ex 1 = 0#u64 <;> simp [h]

/-- `ARMASIDControlMakePool` is the spec's `armASIDControlMakePool` label. -/
theorem makePool_labelA : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord
    (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv)) =
    .archInvocationLabel .armASIDControlMakePool := by
  rw [fl4LabelOf_bvA, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMASIDControlMakePool.val_eq,
    show labNA 58 = Fl4SpecA64.archL .armASIDControlMakePool from rfl]
  exact invocationType_fromEnumA _

/-- The spec's label-58 decode on two arguments and two extra caps, as `selectExt` then the rest. -/
theorem decCtlPrefixA {σ : Fl4SpecA64.State Unit} {cte : Fl4SpecA64.CslotPtr} {a0 a1 : U64} {arest : List U64}
    {e0 e1 : Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr} {erest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hNotEmp : (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ ≠ ∅) :
    (Fl4SpecA64.decodeAsidControlInvocation (Z := Unit)
      (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv))
      (List.map UScalar.bv (a0 :: a1 :: arest)) cte .asidControlCap (e0 :: e1 :: erest)).run σ =
    ((Fl4Spec.NonDetE.liftE (Fl4SpecA64.selectExt (Z := Unit)
        (fun _ => Fl4SpecA64.freeAsidSelect (Fl4SpecA64.asidTable σ))
        (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ)) >>= fun free => do
      let base' ← pure ((Fl4SpecA64.ucast Fl4SpecA64.asidRepLen free : Fl4SpecA64.Asid) <<< Fl4SpecA64.asidLowBits)
      let (p, n) ← match e0.1 with
        | .untypedCap false p n _ => pure (p, n)
        | _ => Fl4Spec.NonDetE.throwError (.invalidCapability 1)
      let frame ← if n = Fl4SpecA64.pageBits then do
          Fl4SpecA64.ensureNoChildren e0.2
          pure p
        else Fl4Spec.NonDetE.throwError (.invalidCapability 1)
      let destSlot ← Fl4SpecA64.lookupTargetSlot e1.1 (Fl4SpecA64.toBl a0.bv) (Fl4SpecA64.unat a1.bv)
      Fl4SpecA64.ensureEmpty destSlot
      pure (.invokeASIDControl (.makePool frame destSlot e0.2 base'))).run σ := by
  have hcond : (List.map UScalar.bv (a0 :: a1 :: arest)).length > 1 ∧ (e0 :: e1 :: erest).length > 1 := by simp
  unfold Fl4SpecA64.decodeAsidControlInvocation
  rw [if_pos makePool_labelA, if_pos hcond]
  rw [run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.gets _) rfl)]
  dsimp only [Fl4Spec.NonDetE.returnOk]; rw [ndE_pure_bindD]
  unfold Fl4Spec.NonDetE.whenE; rw [if_neg hNotEmp, ndE_pure_bindD]
  rfl

/-- **The spec's label-58 decode has the outcome `makePool` of a free ASID pool** (any free index is one outcome):
the parent's cap is a 4 KiB untyped without children, the destination is found and empty. -/
theorem makePool_decOkA {σ : Fl4SpecA64.State Unit} {cte : Fl4SpecA64.CslotPtr} {a0 a1 : U64} {arest : List U64}
    {e0 e1 : Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr} {erest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    {ptr fi : U64} {dest : Fl4SpecA64.CslotPtr} {i base : U64}
    (he0_eq : e0.1 = .untypedCap false (specPtr ptr) (12#u64 : U64).val fi.val)
    (hhasC : ¬ ∃ c, σ.cdt c = some e0.2)
    (he_l' : (Fl4SpecA64.lookupTargetSlot (Z := Unit) e1.1 (Fl4SpecA64.toBl a0.bv) (Fl4SpecA64.unat a1.bv)).run σ =
      ({(.ok dest, σ)}, False))
    (hee : (Fl4SpecA64.ensureEmpty (Z := Unit) dest).run σ = ({(.ok (), σ)}, False))
    (hiFree : BitVec.ofNat 7 i.val ∈ (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ)
    (hbaseSpec : ((Fl4SpecA64.ucast Fl4SpecA64.asidRepLen (BitVec.ofNat 7 i.val) : Fl4SpecA64.Asid) <<<
      Fl4SpecA64.asidLowBits) = asidOfA base) :
    (.ok (.spec (.invokeASIDControl (.makePool (specPtr ptr) dest e0.2 (asidOfA base)))), σ) ∈
    ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec
      (Fl4SpecA64.decodeAsidControlInvocation (Z := Unit)
        (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv))
        (List.map UScalar.bv (a0 :: a1 :: arest)) cte .asidControlCap (e0 :: e1 :: erest))).run σ).1 ∧
    ¬ ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.spec
      (Fl4SpecA64.decodeAsidControlInvocation (Z := Unit)
        (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv))
        (List.map UScalar.bv (a0 :: a1 :: arest)) cte .asidControlCap (e0 :: e1 :: erest))).run σ).2 := by
  have hNotEmp : (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ ≠ ∅ :=
    fun he => by rw [he] at hiFree; exact Set.notMem_empty _ hiFree
  have hpb : (specPtr ptr, (12#u64 : U64).val).2 = Fl4SpecA64.pageBits := rfl
  have hsub : (.ok (.invokeASIDControl (.makePool (specPtr ptr) dest e0.2 (asidOfA base))), σ) ∈
      ((Fl4SpecA64.decodeAsidControlInvocation (Z := Unit)
        (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv))
        (List.map UScalar.bv (a0 :: a1 :: arest)) cte .asidControlCap (e0 :: e1 :: erest)).run σ).1 ∧
      ¬ ((Fl4SpecA64.decodeAsidControlInvocation (Z := Unit)
        (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv))
        (List.map UScalar.bv (a0 :: a1 :: arest)) cte .asidControlCap (e0 :: e1 :: erest)).run σ).2 := by
    rw [decCtlPrefixA hNotEmp]
    refine selectExt_bind_okA _ hiFree ?_ fun free _ => ?_
    · rw [ndE_pure_bindD, he0_eq]; dsimp only
      rw [ndE_pure_bindD, if_pos hpb, run_bind_okD (by rw [run_ensureNoChildrenA, if_neg hhasC]),
        ndE_pure_bindD, run_bind_okD he_l', run_bind_okD hee, hbaseSpec]; rfl
    · rw [ndE_pure_bindD, he0_eq]; dsimp only
      rw [ndE_pure_bindD, if_pos hpb, run_bind_okD (by rw [run_ensureNoChildrenA, if_neg hhasC]),
        ndE_pure_bindD, run_bind_okD he_l', run_bind_okD hee]; exact id
  unfold Fl4Spec.NonDetE.liftME
  rw [ExceptT.run_bind, nd_bind_applyD]
  refine ⟨⟨(.ok _, σ), hsub.1, Set.mem_singleton _⟩, ?_⟩
  simp only [not_or, not_exists, not_and]
  refine ⟨hsub.2, fun r _ => ?_⟩
  cases r.1 <;> exact id

set_option maxHeartbeats 2000000 in
/-- **Complete `Cap::AsidControl` top** (`ARMASIDControlMakePool` label 58 and illegal labels)
at `syscall.decode_invocation` against `fl4ArchDecodeInvocation` on `ArchTopPostA`. -/
theorem decInv_asidControl_all_jA (ar : machine.Arch A)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (lbl length buf : U64) (cte : Fl4SpecA64.CslotPtr)
    (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hlen : length.val = args.length)
    (hargs : ∀ (k : U64) (v : U64), args[k.val]? = some v → msg.syscall_arg st s (L.curW s) buf k = ok v)
    (hex : ExtraOKA Z.th (L.mem s) ex exs) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) .AsidControl
      block call cd fp buf ex ⦃ res =>
        ArchTopPostA (L := L) AR Z OS m calling σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling
          (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte .asidControlCap exs).run σ) s a res ⦄ := by
  rw [dec_asidCtrlA]
  unfold syscall.decode_invocation vspace.decode
  rw [cur_thread_ok, bind_ok]
  by_cases hlbl : lbl = fl4_abi.label.ARMASIDControlMakePool
  · subst hlbl
    have hl := makePool_labelA
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, extra01_eqA.1, extra01_eqA.2, bind_ok]
    -- Check extra caps 0 and 1 and `length >= 2`
    by_cases hx0z : exAtA ex 0 = 0#u64
    · rw [if_pos hx0z]; dsimp only; simp only [error.truncated, bind_ok]
      have hexLt : ¬ (exs.length > 1) := by
        intro hgt
        obtain ⟨ps, hth, hy1, haddr, -⟩ := hex.2.1 0 (by omega)
        have hAb : AbsSlotA Z.th (exs[0]'(by omega)).2 := ⟨ps, hy1, Or.inl hth⟩
        exact E.sys.ent.os.nz _ (RS.sub _ (hAb.isSlot E.j.1.place)) (haddr.symm.trans hx0z)
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, run_liftME_errA ?_, Or.inl trivial⟩
      unfold Fl4SpecA64.decodeAsidControlInvocation
      rw [if_pos hl, if_neg (fun h => hexLt h.2)]; rfl
    rw [if_neg hx0z]; dsimp only
    by_cases hx1z : exAtA ex 1 = 0#u64
    · rw [if_pos hx1z]; dsimp only; simp only [error.truncated, bind_ok]
      have hexLt : ¬ (exs.length > 1) := by
        intro hgt
        obtain ⟨ps, hth, hy1, haddr, -⟩ := hex.2.1 1 hgt
        have hAb : AbsSlotA Z.th (exs[1]'hgt).2 := ⟨ps, hy1, Or.inl hth⟩
        exact E.sys.ent.os.nz _ (RS.sub _ (hAb.isSlot E.j.1.place)) (haddr.symm.trans hx1z)
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, run_liftME_errA ?_, Or.inl trivial⟩
      unfold Fl4SpecA64.decodeAsidControlInvocation
      rw [if_pos hl, if_neg (fun h => hexLt h.2)]; rfl
    rw [if_neg hx1z]; dsimp only
    have hexGt1 : exs.length > 1 := by
      by_contra hle; push_neg at hle
      exact hx1z (hex.2.2 1 (by omega) (by omega))
    by_cases hlen2 : length ≥ 2#u64
    swap
    · rw [if_neg hlen2]; simp only [error.truncated, bind_ok]
      have hargLt : ¬ ((args.map UScalar.bv).length > 1) := by
        simp only [List.length_map]; have : ¬ (2 ≤ length.val) := hlen2; omega
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, run_liftME_errA ?_, Or.inl trivial⟩
      unfold Fl4SpecA64.decodeAsidControlInvocation
      rw [if_pos hl, if_neg (fun h => hargLt h.1)]; rfl
    rw [if_pos hlen2]
    have hge2 : 2 ≤ args.length := by have : 2 ≤ length.val := hlen2; omega
    obtain ⟨a0, a1, arest, rfl⟩ : ∃ a0 a1 arest, args = a0 :: a1 :: arest := by
      match args, hge2 with | a0 :: a1 :: arest, _ => exact ⟨a0, a1, arest, rfl⟩
    obtain ⟨e0, e1, erest, rfl⟩ : ∃ e0 e1 erest, exs = e0 :: e1 :: erest := by
      match exs, hexGt1 with | e0 :: e1 :: erest, _ => exact ⟨e0, e1, erest, rfl⟩
    have hcond : (List.map UScalar.bv (a0 :: a1 :: arest)).length > 1 ∧ (e0 :: e1 :: erest).length > 1 := by simp
    have hsrc0 := hex.2.1 0 (by simp)
    have hsrc1 := hex.2.1 1 (by simp)
    obtain ⟨ps0, hth0, hy0, haddr0, hcr0⟩ := hsrc0
    obtain ⟨ps1, hth1, hy1, haddr1, hcr1⟩ := hsrc1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hth0 hy0 haddr0 hcr0 hth1 hy1 haddr1 hcr1
    have hAp : AbsSlotA Z.th e0.2 := ⟨ps0, hy0, Or.inl hth0⟩
    have hAr : AbsSlotA Z.th e1.2 := ⟨ps1, hy1, Or.inl hth1⟩
    rw [hargs 0#u64 a0 rfl, bind_ok, hargs 1#u64 a1 rfl, bind_ok, capA_eq, bind_ok, capA_eq, bind_ok]
    -- `decode_loop0`
    obtain ⟨i, hiOk, hiLe, hiAll, hiZ⟩ := spec_ex_fd (decode_loop0_specA (st := st) s)
    rw [hiOk, bind_ok]
    unfold vspace.N_ASID_POOLS
    have h128 : (1#u64 <<< fl4_abi.consts.bits.NUM_ASID_POOLS : Result U64) = ok 128#u64 := by
      apply eq_of_spec_fd; unfold fl4_abi.consts.bits.NUM_ASID_POOLS; step*
    rw [h128, bind_ok]
    by_cases hfull : i = 128#u64
    · subst hfull
      rw [if_pos rfl]
      have hEmp := asidTable_full_of_loop0A E.j.1.vs hiAll
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, run_liftME_errA ?_, Or.inl trivial⟩
      unfold Fl4SpecA64.decodeAsidControlInvocation
      rw [if_pos hl, if_pos hcond]
      rw [run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.gets _) rfl)]
      dsimp only [Fl4Spec.NonDetE.returnOk]; rw [ndE_pure_bindD]
      unfold Fl4Spec.NonDetE.whenE; rw [if_pos hEmp]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    rw [if_neg hfull]
    have hiLt : i.val < 128 := by
      have : i.val ≠ 128 := fun e => hfull (UScalar.eq_of_val_eq e); omega
    have hiFree := asidTable_free_of_loop0A E.j.1.vs hiLt (hiZ hiLt)
    have hNotEmp : (Fl4SpecA64.dom (Fl4SpecA64.asidTable σ))ᶜ ≠ ∅ :=
      fun he => by rw [he] at hiFree; exact Set.notMem_empty _ hiFree
    obtain ⟨base, hbaseOk, hbaseVal⟩ := spec_ex_fd (shl9_val hiLt)
    rw [hbaseOk, bind_ok]
    -- Helper: reduce `decodeAsidControlInvocation` to the `selectExt >>= ...` form
    have hDecPrefix := fun (_ : Fl4SpecA64.AsidHighIndex → Fl4SpecA64.SEMonad Unit Fl4SpecA64.ArchInvocation) =>
      decCtlPrefixA (cte := cte) (a0 := a0) (a1 := a1) (arest := arest) (e0 := e0) (e1 := e1) (erest := erest) hNotEmp
    -- Match on `untyped := capA st s (exAtA ex 0)`
    cases hcu : capA st s (exAtA ex 0) with
    | Untyped ptr size_bits fi is_device =>
      have he0_eq : e0.1 = .untypedCap is_device (specPtr ptr) size_bits.val fi.val := by
        have h := hcr0.2; change CapEqA (capA st s (exAtA ex 0)) e0.1 at h
        rw [hcu] at h; exact h.symm
      cases is_device with
      | true =>
        simp only [↓reduceIte, error.invalid_cap, bind_ok]
        refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, run_liftME_errA ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
        rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError (.invalidCapability 1))]
        refine selectExt_bind_errA _ hiFree fun free _ => ?_
        rw [ndE_pure_bindD, he0_eq]; dsimp only
        exact run_bind_errorD (run_throwErrorD _ σ) _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hsz : size_bits = fl4_abi.consts.bits.ASID_POOL
        swap
        · rw [if_neg hsz]; simp only [error.invalid_cap, bind_ok]
          have hne12 : size_bits.val ≠ Fl4SpecA64.pageBits := fun e =>
            hsz (UScalar.eq_of_val_eq (by simpa [Fl4SpecA64.pageBits, fl4_abi.consts.bits.ASID_POOL] using e))
          refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, run_liftME_errA ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
          rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError (.invalidCapability 1))]
          refine selectExt_bind_errA _ hiFree fun free _ => ?_
          rw [ndE_pure_bindD, he0_eq]; dsimp only
          rw [ndE_pure_bindD, if_neg hne12]
          exact run_bind_errorD (run_throwErrorD _ σ) _
        rw [if_pos hsz]
        have hsz12 : size_bits = 12#u64 := UScalar.eq_of_val_eq (by rw [hsz]; simp [fl4_abi.consts.bits.ASID_POOL])
        subst hsz12
        have hpb : (specPtr ptr, (12#u64 : U64).val).2 = Fl4SpecA64.pageBits := rfl
        -- `cdt.ensure_no_children`
        have hRev := E.sys.sysl.sys.stz.1.2.1
        have hpO : cslotAddrA e0.2 ∈ OS := RS.sub _ (hAp.isSlot E.j.1.place)
        have hcu' : capA st s (cslotAddrA e0.2) = .Untyped ptr 12#u64 fi false := by rw [← haddr0]; exact hcu
        have hncRel := noChildren_of_adjA E.j.1.place E.sys.ent.os hTr E.j.1.cdt hAp hpO hcu'
          (hRev _ hpO (by rw [hcu']; rfl))
        rw [haddr0]
        by_cases hhasC : ∃ c, σ.cdt c = some e0.2
        · have hncErr : cdt.ensure_no_children st s (cslotAddrA e0.2) =
              ok (core.result.Result.Err (error.Exc.Sys error.SysError.RevokeFirst)) := by
            unfold NoChildrenRelA at hncRel; rw [if_pos hhasC] at hncRel; exact hncRel
          rw [hncErr, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          refine (WP.spec_ok _).2 ⟨rfl, rfl, .revokeFirst, run_liftME_errA ?_, Or.inl trivial⟩
          rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError .revokeFirst)]
          refine selectExt_bind_errA _ hiFree fun free _ => ?_
          rw [ndE_pure_bindD, he0_eq]; dsimp only
          rw [ndE_pure_bindD, if_pos hpb]
          exact run_bind_errorD (by rw [run_ensureNoChildrenA, if_pos hhasC]) _
        · have hncOk : cdt.ensure_no_children st s (cslotAddrA e0.2) = ok (core.result.Result.Ok ()) := by
            unfold NoChildrenRelA at hncRel; rw [if_neg hhasC] at hncRel; exact hncRel
          rw [hncOk, bind_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          -- `cspace.lookup_target_slot`
          have hlt := lookup_slot_for_cnode_op_refinesA Z.th s σ E.j.1.st E.j.1.cv false
            (capA st s (exAtA ex 1)) e1.1 hcr1 (E.j.1.cv _ (by rw [haddr1]; exact hAr.isSlot E.j.1.place)) a0 a1
          obtain ⟨rl, hrl, e_l, he_l, hrel_l⟩ := spec_ex_fd hlt
          have he_l' : (Fl4SpecA64.lookupTargetSlot (Z := Unit) e1.1 (Fl4SpecA64.toBl a0.bv) (Fl4SpecA64.unat a1.bv)).run σ =
              ({(e_l, σ)}, False) := he_l
          rw [show cspace.lookup_target_slot st s (capA st s (exAtA ex 1)) a0 a1 =
            cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 from rfl, hrl, bind_ok]
          cases rl with
          | Err e =>
            cases e_l with
            | ok _ => exact hrel_l.elim
            | error e' =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
                core.convert.FromSame.from, bind_ok, bind_tc_ok]
              refine (WP.spec_ok _).2 ⟨rfl, rfl, e', run_liftME_errA ?_, Or.inl hrel_l⟩
              rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError e')]
              refine selectExt_bind_errA _ hiFree fun free _ => ?_
              rw [ndE_pure_bindD, he0_eq]; dsimp only
              rw [ndE_pure_bindD, if_pos hpb, run_bind_okD (by rw [run_ensureNoChildrenA, if_neg hhasC]), ndE_pure_bindD]
              exact run_bind_errorD he_l' _
          | Ok dst =>
            cases e_l with
            | error _ => exact hrel_l.elim
            | ok dest =>
              obtain ⟨hdstEq, pCn, hpCn1, hpCnTh, _⟩ := hrel_l
              subst hdstEq
              have hAd : AbsSlotA Z.th dest := ⟨pCn, hpCn1, Or.inl hpCnTh⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              -- `cdt.ensure_empty_slot`
              obtain ⟨ad, hadRel, hgd⟩ := E.j.1.st.slot_capA hpCn1 hpCnTh
              have hee := ensureEmpty_runA dest σ hgd
              unfold cdt.ensure_empty_slot
              rw [capA_eq, bind_ok]
              by_cases hdn : capA st s (cslotAddrA dest) = .Null
              · have hadn : ad = .nullCap := by have h := hadRel.2; change CapEqA (capA st s _) ad at h; rw [hdn] at h; exact h.symm
                simp only [hadn, ↓reduceIte] at hee
                rw [hdn, cap_is_null_nullA]
                simp only [bind_ok, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch]
                -- `1#u64 <<< (12#u64 &&& 63#u64)` = `4096#u64`
                have hsh12 : (1#u64 <<< (12#u64 &&& 63#u64)) ⦃ w => w = 4096#u64 ⦄ := by
                  step as ⟨w, hw⟩; apply UScalar.eq_of_val_eq; simpa [U64.size, U64.numBits] using hw
                simp only [lift, bind_ok, eq_of_spec_fd hsh12]
                have hperf := makePool_perform_jA E RS hT hYAs hTr hnul hcO hAp hAd hcu' hncOk hdn hiLt (hiZ hiLt) hbaseVal
                  (hD _ ptr fi hcu' hncOk)
                refine WP.spec_mono hperf fun res ⟨σ1, hset, σ', rv, hp, Z', hresEq, _, hJ', hT', hC', _⟩ => ?_
                rcases res with ⟨r, s', a'⟩
                rcases hresEq with ⟨rfl, rfl, rfl⟩
                have ⟨_, _, hbaseSpec⟩ := asid_high_low_of_shl9A hiLt hbaseVal
                have hDecOk := makePool_decOkA (cte := cte) (arest := arest) (erest := erest) he0_eq hhasC he_l' hee hiFree hbaseSpec
                exact ⟨_, hDecOk, σ1, hset, σ', rv, hp, Or.inl ⟨Z', hJ', hT', hC'⟩⟩
              · rw [cap_is_null_neA hdn]
                simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
                  core.convert.FromSame.from, bind_tc_ok]
                have hne : ad ≠ .nullCap := hadRel.ne_null hdn
                simp only [hne, ↓reduceIte] at hee
                refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, run_liftME_errA ?_, Or.inl trivial⟩
                rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError .deleteFirst)]
                refine selectExt_bind_errA _ hiFree fun free _ => ?_
                rw [ndE_pure_bindD, he0_eq]; dsimp only
                rw [ndE_pure_bindD, if_pos hpb, run_bind_okD (by rw [run_ensureNoChildrenA, if_neg hhasC]),
                  ndE_pure_bindD, run_bind_okD he_l']
                exact run_bind_errorD hee _
    | _ =>
      simp only [error.invalid_cap, bind_ok]
      have hnotUt : ∀ p n fi, e0.1 ≠ .untypedCap false p n fi := by
        intro p n fi h
        have hc := hcr0.2; change CapEqA (capA st s (exAtA ex 0)) e0.1 at hc
        rw [hcu, h] at hc
        first | cases hc | simp [CapEqA, absCapA, absFrameE] at hc
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, run_liftME_errA ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      rw [hDecPrefix (fun _ => Fl4Spec.NonDetE.throwError (.invalidCapability 1))]
      refine selectExt_bind_errA _ hiFree fun free _ => ?_
      rw [ndE_pure_bindD]
      cases h0 : e0.1 with
      | untypedCap d p n fi =>
        cases d with
        | true => dsimp only; exact run_bind_errorD (run_throwErrorD _ σ) _
        | false => exact absurd h0 (hnotUt p n fi)
      | _ => dsimp only; exact run_bind_errorD (run_throwErrorD _ σ) _
  · -- `lbl ≠ ARMASIDControlMakePool` -> `IllegalOperation`
    dsimp only
    have hne : (lbl != fl4_abi.label.ARMASIDControlMakePool) = true := bne_iff_ne.2 hlbl
    rw [bind_ok, if_pos hne]; simp only [error.illegal, bind_ok]
    have hnotL : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf lbl.bv)) ≠
        .archInvocationLabel .armASIDControlMakePool := by
      intro he
      have hlEq := invType_specLabelWord_eqA he
      rw [fl4LabelOf_bvA] at hlEq
      by_cases hlt : lbl.val < 74
      · exact labNA_ne_makePool_lt74 lbl.val hlt (fun h => hlbl (UScalar.eq_of_val_eq (by
          rw [h, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMASIDControlMakePool.val_eq]))) hlEq
      · rw [labNA_geA (by omega)] at hlEq; cases hlEq
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, run_liftME_errA ?_, Or.inl trivial⟩
    unfold Fl4SpecA64.decodeAsidControlInvocation
    rw [if_neg hnotL]; rfl

end asid_ctrl_top

end
end Fl4ProofsA64.P3

