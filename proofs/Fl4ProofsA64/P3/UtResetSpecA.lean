/-
P3 (aarch64, A64-P3 Untyped W2, spec side): **what spec `clear_memory` and `delete_objects` do exactly** (port of
`Fl4Proofs/P3/UtResetSpecJ`'s memory part).

* `storeWord0_out`, `mapStore0_out`: storing zeros over a list of words sets their bytes to zero and keeps every other
  part of the machine state.
* `upto8_bytes`: the bytes of the words of `uptoEnumStep a (a+8) c` are the range `[a, c]`.
* `clear_id`: `clear_memory` over bytes already zero is the identity.
* **`deleteObjects_outA`**: every outcome of `delete_objects` is `utDelStA`: the detype of the region (`utDA`, the set
  `UtDropA` drops) with the region's bytes zeroed.

No named premise. New definitions and lemmas only.
-/
import Fl4SpecA64
import Fl4ProofsA64.P3.UtClosA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Classical

noncomputable section

section Mach
open Fl4SpecA64 Fl4Spec

/-- The bytes of the 8-byte word at `q`. -/
def B8 (q y : Word) : Prop := ∃ k : Nat, k < 8 ∧ y = q + BitVec.ofNat 64 k

theorem fold_upd0 (q : Word) (v : Int → Word8) (hv : ∀ i, v i = 0) :
    ∀ (l : List Int) (m : Word → Word8),
      l.foldl (fun m i => Function.update m (q + BitVec.ofInt 64 i) (v i)) m =
        fun y => if ∃ i ∈ l, y = q + BitVec.ofInt 64 i then 0 else m y
  | [], m => by funext y; simp
  | i :: l, m => by
    simp only [List.foldl]
    rw [fold_upd0 q v hv l]
    funext y
    have hiff : (∃ j ∈ i :: l, y = q + BitVec.ofInt 64 j) ↔ y = q + BitVec.ofInt 64 i ∨
        ∃ j ∈ l, y = q + BitVec.ofInt 64 j := by
      constructor
      · rintro ⟨j, hj, e⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact Or.inl e
        · exact Or.inr ⟨j, hj, e⟩
      · rintro (e | ⟨j, hj, e⟩)
        · exact ⟨i, List.mem_cons.2 (Or.inl rfl), e⟩
        · exact ⟨j, List.mem_cons.2 (Or.inr hj), e⟩
    by_cases h1 : ∃ j ∈ l, y = q + BitVec.ofInt 64 j
    · rw [if_pos h1, if_pos (hiff.2 (Or.inr h1))]
    · rw [if_neg h1]
      by_cases h2 : y = q + BitVec.ofInt 64 i
      · rw [if_pos (hiff.2 (Or.inl h2)), h2, Function.update_self, hv]
      · rw [if_neg (fun h => (hiff.1 h).elim h2 h1), Function.update_of_ne h2]

theorem intUpto_bytes (q y : Word) : (∃ i ∈ intUpto 0 7, y = q + BitVec.ofInt 64 i) ↔ B8 q y := by
  have h8 : ((7 : Int) - 0 + 1).toNat = 8 := rfl
  unfold intUpto
  rw [h8]
  constructor
  · rintro ⟨i, hi, e⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    refine ⟨k, List.mem_range.1 hk, ?_⟩
    rw [e]; congr 1; simp
  · rintro ⟨k, hk, e⟩
    refine ⟨(0 : Int) + (k : Int), List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, ?_⟩
    rw [e]; congr 1; simp

theorem getD_zero8 : ∀ (l : List Word8) (k : Nat), (∀ a ∈ l, a = 0) → l.getD k 0 = 0
  | [], _, _ => rfl
  | a :: l, 0, h => h a (List.mem_cons.2 (Or.inl rfl))
  | _ :: l, k + 1, h => getD_zero8 l k (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

theorem wordRsplit0_getD (k : Nat) : ((wordRsplit (0 : Word) : List Word8)).getD k 0 = 0 := by
  refine getD_zero8 _ k (fun a ha => ?_)
  unfold wordRsplit at ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  simp

/-- **Storing a zero word** (module docstring). -/
theorem storeWord0_out {q : Word} {ms : MachineState} {x : Unit × MachineState}
    (hx : x ∈ (storeWord q 0 ms).1) :
    x.2 = { ms with underlyingMemory := fun y => if B8 q y then 0 else ms.underlyingMemory y } := by
  unfold storeWord at hx
  obtain ⟨z, hz, hx⟩ := hx
  obtain ⟨-, rfl⟩ := hz
  rw [Set.mem_singleton_iff.1 hx]
  dsimp only
  rw [fold_upd0 q _ (fun i => wordRsplit0_getD _)]
  refine congrArg (fun u => ({ ms with underlyingMemory := u } : MachineState)) (funext fun y => ?_)
  by_cases h : B8 q y
  · rw [if_pos ((intUpto_bytes q y).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((intUpto_bytes q y).1 h')), if_neg h]

/-- **Storing zeros over a list of words** (module docstring). -/
theorem mapStore0_out : ∀ (l : List Word) (ms : MachineState) (x : Unit × MachineState),
    x ∈ (NonDet.mapMx (fun p => storeWord p 0) l ms).1 →
    x.2 = { ms with underlyingMemory := fun y => if ∃ q ∈ l, B8 q y then 0 else ms.underlyingMemory y }
  | [], ms, x, hx => by
    rw [Set.mem_singleton_iff.1 hx]
    have e : (fun y => if ∃ q ∈ ([] : List Word), B8 q y then (0 : Word8) else ms.underlyingMemory y) =
        ms.underlyingMemory := funext fun y => by simp
    rw [e]
  | a :: l, ms, x, hx => by
    obtain ⟨z, hz, hx⟩ := hx
    rw [mapStore0_out l z.2 x hx, storeWord0_out hz]
    refine congrArg (fun u => ({ ms with underlyingMemory := u } : MachineState)) (funext fun y => ?_)
    show (if ∃ q ∈ l, B8 q y then (0 : Word8) else (if B8 a y then 0 else ms.underlyingMemory y)) = _
    have hiff : (∃ q ∈ a :: l, B8 q y) ↔ B8 a y ∨ ∃ q ∈ l, B8 q y := by
      constructor
      · rintro ⟨q, hq, e⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Or.inl e
        · exact Or.inr ⟨q, hq, e⟩
      · rintro (e | ⟨q, hq, e⟩)
        · exact ⟨a, List.mem_cons.2 (Or.inl rfl), e⟩
        · exact ⟨q, List.mem_cons.2 (Or.inr hq), e⟩
    by_cases h1 : ∃ q ∈ l, B8 q y
    · rw [if_pos h1, if_pos (hiff.2 (Or.inr h1))]
    · rw [if_neg h1]
      by_cases h2 : B8 a y
      · rw [if_pos h2, if_pos (hiff.2 (Or.inl h2))]
      · rw [if_neg h2, if_neg (fun h => (hiff.1 h).elim h2 h1)]

theorem toNat_add_n_sub1 {a : Word} {n : Nat} (hn0 : 0 < n) (hfit : a.toNat + n ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 n - 1).toNat = a.toNat + n - 1 := by
  have hn : n ≤ 2 ^ 64 := by omega
  rcases Nat.lt_or_ge n (2 ^ 64) with hlt | hge
  · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have h1 : (1 : Word).toNat = 1 := rfl
    rw [h1]
    rcases Nat.lt_or_ge (a.toNat + n) (2 ^ 64) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : a.toNat + n = 2 ^ 64 := by omega
      rw [this, Nat.mod_self]; omega
  · have hn' : n = 2 ^ 64 := by omega
    have ha : a.toNat = 0 := by omega
    subst hn'
    have : a = 0 := BitVec.eq_of_toNat_eq (by rw [ha]; rfl)
    subst this
    decide

/-- **The bytes of the words of `uptoEnumStep a (a + 8) c`** are `[a, c]`
(`c = a + n - 1`, `8 ∣ a`, `8 ∣ n`, no wrap). -/
theorem upto8_bytes {a c : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0) (hn0 : 0 < n)
    (hfit : a.toNat + n ≤ 2 ^ 64) (hc : c.toNat = a.toNat + n - 1) (y : Word) :
    (∃ q ∈ uptoEnumStep a (a + BitVec.ofNat 64 wordSize) c, B8 q y) ↔
      a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + n := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hca : ¬ c < a := by rw [BitVec.lt_def, hc]; omega
  have hb : a + BitVec.ofNat 64 wordSize - a = 8#64 := by
    rw [add_sub_cancel_left]; rfl
  have hd : ((c - a) / 8#64).toNat = (n - 1) / 8 := by
    rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc]; omega), hc]
    have : (8#64 : Word).toNat = 8 := rfl
    rw [this]; congr 1; omega
  unfold uptoEnumStep uptoEnum
  rw [if_neg hca, hb, hd]
  have h0 : (0 : Word).toNat = 0 := rfl
  rw [h0]
  have hy := y.isLt
  constructor
  · rintro ⟨q, hq, k, hk, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hj
    have hj8 : 8 * j + 8 ≤ n := by omega
    have e : (a + BitVec.ofNat 64 j * 8#64 + BitVec.ofNat 64 k).toNat = a.toNat + 8 * j + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h64, Nat.reduceMod]
      rw [h64] at hfit
      omega
    rw [e]; omega
  · rintro ⟨h1, h2⟩
    set d := y.toNat - a.toNat with hd'
    refine ⟨a + BitVec.ofNat 64 (d / 8) * 8#64, List.mem_map.2 ⟨BitVec.ofNat 64 (d / 8),
      List.mem_map.2 ⟨d / 8, by rw [List.mem_range'_1]; omega, rfl⟩, rfl⟩, d % 8, Nat.mod_lt _ (by decide), ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h64, Nat.reduceMod]
    rw [h64] at hfit hy
    omega

/-- `doMachineOp`'s outcomes. -/
theorem dmo_mem {α : Type} {mop : NonDet MachineState α} {σ : State Unit} {z : α × State Unit}
    (hz : z ∈ (doMachineOp (Z := Unit) mop σ).1) :
    ∃ ms', (z.1, ms') ∈ (mop σ.machineState).1 ∧ z.2 = { σ with machineState := ms' } := by
  unfold doMachineOp at hz
  obtain ⟨a, ha, hz⟩ := hz
  rw [Set.mem_singleton_iff.1 ha] at hz
  obtain ⟨⟨⟨r, ms'⟩, s'⟩, ⟨hb1, hb2⟩, hz⟩ := hz
  simp only at hb2
  subst hb2
  obtain ⟨c, hc, hz⟩ := hz
  rw [Set.mem_singleton_iff.1 hc] at hz
  rw [Set.mem_singleton_iff.1 hz]
  exact ⟨ms', hb1, rfl⟩

theorem dmo_has {α : Type} {mop : NonDet MachineState α} {σ : State Unit} {r : α} {ms' : MachineState}
    (h : (r, ms') ∈ (mop σ.machineState).1) :
    (r, { σ with machineState := ms' }) ∈ (doMachineOp (Z := Unit) mop σ).1 :=
  ⟨(σ.machineState, σ), Set.mem_singleton _, ((r, ms'), σ), ⟨h, rfl⟩, ((), { σ with machineState := ms' }),
    Set.mem_singleton _, Set.mem_singleton _⟩

/-- **Clearing bytes already zero** is the identity (module docstring). -/
theorem clear_id {a : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0) (hn0 : 0 < n)
    (hfit : a.toNat + n ≤ 2 ^ 64) {σ : State Unit}
    (hz : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n → σ.machineState.underlyingMemory y = 0) :
    ∀ x ∈ (doMachineOp (Z := Unit) (clearMemory a n) σ).1, x.2 = σ := by
  intro x hx
  obtain ⟨ms', hms, e⟩ := dmo_mem hx
  rw [e]
  unfold clearMemory at hms
  have h1 := mapStore0_out _ _ _ hms
  simp only at h1
  rw [h1]
  have hfun : (fun y => if ∃ q ∈ uptoEnumStep a (a + BitVec.ofNat 64 wordSize) (a + BitVec.ofNat 64 n - 1), B8 q y
      then (0 : Word8) else σ.machineState.underlyingMemory y) = σ.machineState.underlyingMemory := by
    funext y
    split_ifs with h
    · rw [upto8_bytes ha hn hn0 hfit (toNat_add_n_sub1 hn0 hfit) y] at h
      exact (hz y h.1 h.2).symm
    · rfl
  rw [hfun]

theorem pow2_word {sz : Nat} (hsz : sz < 64) : ((2 : Word) ^ sz) = BitVec.ofNat 64 (2 ^ sz) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_pow, BitVec.toNat_ofNat]
  have : (2 : BitVec 64).toNat = 2 := rfl
  rw [this]

/-- The state after `delete_objects` (`deleteObjects_outA`). -/
def utDelStA (pu : Word) (sz : Nat) (σ : State Unit) : State Unit :=
  detype {x | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1} { σ with machineState := { σ.machineState with underlyingMemory :=
    fun x => if pu.toNat ≤ x.toNat ∧ x.toNat < pu.toNat + 2 ^ sz then 0 else σ.machineState.underlyingMemory x } }

/-- **`delete_objects`' outcome** (module docstring). -/
theorem deleteObjects_outA {pu : Word} {sz : Nat} (hp : pu.toNat % 8 = 0) (hsz : 3 ≤ sz) (hsz' : sz < 64)
    (hfit : pu.toNat + 2 ^ sz ≤ 2 ^ 64) (σ : State Unit) {y : Unit × State Unit}
    (hy : y ∈ (deleteObjects (Z := Unit) pu sz σ).1) :
    y.2 = utDelStA pu sz σ := by
  unfold deleteObjects at hy
  obtain ⟨z, hz, hy⟩ := hy
  rw [Set.mem_singleton_iff.1 hy]
  obtain ⟨ms', hms, e⟩ := dmo_mem hz
  rw [e]
  unfold freeMemory at hms
  have h1 := mapStore0_out _ _ _ hms
  simp only at h1
  rw [h1]
  have hn8 : 2 ^ sz % 8 = 0 := by
    have : 8 ∣ 2 ^ sz := by
      have := Nat.pow_dvd_pow 2 hsz; simpa using this
    omega
  have hc : (pu + 2 ^ sz - 1).toNat = pu.toNat + 2 ^ sz - 1 := by
    rw [pow2_word hsz']; exact toNat_add_n_sub1 (Nat.two_pow_pos _) hfit
  have hfun : (fun x => if ∃ q ∈ uptoEnumStep pu (pu + BitVec.ofNat 64 wordSize) (pu + 2 ^ sz - 1),
      B8 q x then (0 : Word8) else σ.machineState.underlyingMemory x) = fun x =>
      if pu.toNat ≤ x.toNat ∧ x.toNat < pu.toNat + 2 ^ sz then 0 else σ.machineState.underlyingMemory x := by
    funext x
    have hb := upto8_bytes hp hn8 (Nat.two_pow_pos _) hfit hc x
    by_cases h : ∃ q ∈ uptoEnumStep pu (pu + BitVec.ofNat 64 wordSize) (pu + 2 ^ sz - 1), B8 q x
    · rw [if_pos h, if_pos (hb.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hb.2 h'))]
  rw [hfun]
  rfl

/-- The detyped set of `utDelStA` at a region of the spec is `utDA`'s. -/
theorem utDelSt_kheapA (p : U64) (sz : Nat) (σ : State Unit) :
    (utDelStA (specPtr p) sz σ).kheap = (detype (utDA p sz) σ).kheap := rfl

end Mach

end

end Fl4ProofsA64.P3
