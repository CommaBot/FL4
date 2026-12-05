/-
P3 (aarch64, A64-P3 Untyped W2, spec side): **the outcomes of l4v `reset_untyped_cap`** (`resetUntypedCap`), as
memberships, including the preempted exit.

* `utChunkA` is one chunk of the loop (`resetUntypedCap_chunksA`: the chunked branch is `mapMEx utChunkA` over the
  chunk indices); `ut_chunk_memA`: a clear, a cap write and a preemption-point outcome give a chunk outcome.
* `ut_chunk_idxA`: for a used untyped (`0 < fi ≤ 2^sz`) the indices are `k, k-1, .., 0` with `k = (fi - 1) / chunk`,
  FL4's descending offsets.
* `ut_chunks_okA` / `ut_chunks_errA` / `ut_chunks_nilA`: a chunk's `Ok` continues the loop; its preemption ends it.
* Tops: `ut_reset_noop_memA` (unused), `ut_reset_small_memA` (device or below a chunk), `ut_reset_loop_okA`,
  `ut_reset_loop_errA` (preempted).
* `ut_clear_exA`, `ut_delete_exA`: `clear_memory` and `delete_objects` have an outcome on aligned regions; with
  `deleteObjects_outA` the latter's is `utDelStA`.

The cap writes, the preemption points and `arch_post_reset_untyped` are premises of each outcome: their producers are
the record's relations (`UtResetA`). No named premise. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.UtResetSpecA
import Fl4ProofsA64.P3.DelSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Classical

noncomputable section

section
open Fl4SpecA64 Fl4Spec

private theorem ut_mapMx_store_exA (xs : List Word) (hal : ∀ p ∈ xs, p &&& mask 3 = 0) (ms : MachineState) :
    ∃ ms', ((), ms') ∈ (NonDet.mapMx (fun p => storeWord p 0) xs ms).1 := by
  induction xs generalizing ms with
  | nil => exact ⟨ms, Set.mem_singleton _⟩
  | cons p ps ih =>
    unfold NonDet.mapMx
    have hp : p &&& mask 3 = 0 := hal p (List.mem_cons_self ..)
    have hsw : ∃ ms1, ((), ms1) ∈ (storeWord p 0 ms).1 := by
      unfold storeWord NonDet.assert NonDet.modify
      simp [hp]
      exact ⟨_, ⟨((), ms), Set.mem_singleton _, Set.mem_singleton _⟩⟩
    obtain ⟨ms1, hms1⟩ := hsw
    obtain ⟨ms2, hms2⟩ := ih (fun q hq => hal q (List.mem_cons_of_mem p hq)) ms1
    exact ⟨ms2, ⟨((), ms1), hms1, hms2⟩⟩

private theorem ut_step_alA {ptr hi : Word} (hal : ptr.toNat % 8 = 0) :
    ∀ p ∈ uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) hi, p &&& mask 3 = 0 := by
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

/-- `clear_memory` of an aligned region has an outcome. -/
theorem ut_clear_exA {ptr : Word} (hal : ptr.toNat % 8 = 0) (n : Nat) (σ : State Unit) :
    ∃ ms', ((), { σ with machineState := ms' }) ∈ (doMachineOp (Z := Unit) (clearMemory ptr n) σ).1 := by
  obtain ⟨ms', h⟩ := ut_mapMx_store_exA _ (ut_step_alA (hi := ptr + BitVec.ofNat 64 n - 1) hal) σ.machineState
  exact ⟨ms', dmo_has h⟩

/-- `delete_objects` of an aligned region has an outcome (`utDelStA`, by `deleteObjects_outA`). -/
theorem ut_delete_exA {ptr : Word} {sz : Nat} (hal : ptr.toNat % 8 = 0) (hsz : 3 ≤ sz) (hsz' : sz < 64)
    (hfit : ptr.toNat + 2 ^ sz ≤ 2 ^ 64) (σ : State Unit) :
    ((), utDelStA ptr sz σ) ∈ (deleteObjects (Z := Unit) ptr sz σ).1 := by
  obtain ⟨ms', h⟩ := ut_mapMx_store_exA _ (ut_step_alA (hi := ptr + 2 ^ sz - 1) hal) σ.machineState
  have hm : ((), { σ with machineState := ms' }) ∈ (doMachineOp (Z := Unit) (freeMemory ptr sz) σ).1 := dmo_has h
  have : ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ sz - 1} { σ with machineState := ms' }) ∈
      (deleteObjects (Z := Unit) ptr sz σ).1 := by
    unfold deleteObjects
    exact mem_bind_ndD hm rfl
  have e := deleteObjects_outA hal hsz hsz' hfit σ this
  simp only at e
  rwa [e] at this

/-! ## One chunk and the loop -/

/-- One chunk of `reset_untyped_cap`'s loop. -/
def utChunkA (dev : Bool) (pu : Word) (sz : Nat) (sl : CslotPtr) (i : Nat) : PMonad Unit Unit := do
  NonDetE.liftE (doMachineOp
    (clearMemory (pu + (BitVec.ofNat 64 i <<< resetChunkBits)) (2 ^ resetChunkBits)))
  NonDetE.liftE (setCap (.untypedCap dev pu sz (i * 2 ^ resetChunkBits)) sl)
  preemptionPoint

theorem ut_chunk_memA {dev : Bool} {pu : Word} {sz i : Nat} {sl : CslotPtr} {σ σ1 σ2 σ3 : State Unit}
    {e : Except Unit Unit}
    (hc : ((), σ1) ∈ (doMachineOp (Z := Unit)
      (clearMemory (pu + (BitVec.ofNat 64 i <<< resetChunkBits)) (2 ^ resetChunkBits)) σ).1)
    (hs : ((), σ2) ∈ (setCap (Z := Unit) (.untypedCap dev pu sz (i * 2 ^ resetChunkBits)) sl σ1).1)
    (hp : (e, σ3) ∈ ((preemptionPoint (Z := Unit)).run σ2).1) :
    (e, σ3) ∈ ((utChunkA dev pu sz sl i).run σ).1 := by
  unfold utChunkA
  exact mem_bindE_okD (mem_liftED hc) (mem_bindE_okD (mem_liftED hs) hp)

theorem ut_chunks_nilA (dev : Bool) (pu : Word) (sz : Nat) (sl : CslotPtr) (σ : State Unit) :
    (.ok (), σ) ∈ ((NonDetE.mapMEx (utChunkA dev pu sz sl) []).run σ).1 := mem_of_runD (run_returnOkD _ σ)

theorem ut_chunks_okA {dev : Bool} {pu : Word} {sz i : Nat} {is : List Nat} {sl : CslotPtr} {σ σ' : State Unit}
    {y : Except Unit Unit × State Unit} (h : (.ok (), σ') ∈ ((utChunkA dev pu sz sl i).run σ).1)
    (hr : y ∈ ((NonDetE.mapMEx (utChunkA dev pu sz sl) is).run σ').1) :
    y ∈ ((NonDetE.mapMEx (utChunkA dev pu sz sl) (i :: is)).run σ).1 :=
  mem_bindE_okD (f := fun _ => NonDetE.mapMEx (utChunkA dev pu sz sl) is) h hr

theorem ut_chunks_errA {dev : Bool} {pu : Word} {sz i : Nat} {is : List Nat} {sl : CslotPtr} {σ σ' : State Unit}
    (h : (.error (), σ') ∈ ((utChunkA dev pu sz sl i).run σ).1) :
    (.error (), σ') ∈ ((NonDetE.mapMEx (utChunkA dev pu sz sl) (i :: is)).run σ).1 :=
  mem_bindE_errD (f := fun _ => NonDetE.mapMEx (utChunkA dev pu sz sl) is) h

/-- The chunk indices below the free index are `0 .. (fi - 1) / c`. -/
theorem ut_chunk_idxA {c fi N : Nat} (hc : 0 < c) (hfi : 0 < fi) (hle : fi ≤ N * c) :
    (List.range N).filter (fun i => decide (i * c < fi)) = List.range ((fi - 1) / c + 1) := by
  have hk : (fi - 1) / c < N := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  have hiff : ∀ i, i * c < fi ↔ i < (fi - 1) / c + 1 := by
    intro i
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hc]
    omega
  obtain ⟨d, hd⟩ : ∃ d, N = (fi - 1) / c + 1 + d := ⟨N - ((fi - 1) / c + 1), by omega⟩
  generalize hm : (fi - 1) / c + 1 = m at hiff hd ⊢
  subst hd
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 (fun i hi => by
      simpa using (hiff i).2 (List.mem_range.1 hi)), List.filter_eq_nil_iff.2 (fun i hi => ?_), List.append_nil]
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  simp only [decide_eq_true_eq, hiff]
  omega

/-! ## The whole reset -/

theorem ut_reset_noop_memA {sl : CslotPtr} {σ : State Unit} {cap : Cap}
    (hg : (cap, σ) ∈ (getCap (Z := Unit) sl σ).1) (h0 : freeIndexOf cap = 0) :
    (.ok (), σ) ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1 := by
  unfold resetUntypedCap
  refine mem_bindE_okD (mem_liftED hg) ?_
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (mem_of_runD (run_returnOkD _ σ)) ?_
  rw [ite_eq_left h0]
  exact mem_of_runD (run_returnOkD _ σ)

/-- Device, or below a chunk: clear (RAM only), set the free index to 0, `arch_post_reset_untyped`. -/
theorem ut_reset_small_memA {sl : CslotPtr} {σ σD σC σS σ' : State Unit} {dev : Bool} {pu : Word} {sz fi : Nat}
    (hg : (.untypedCap dev pu sz fi, σ) ∈ (getCap (Z := Unit) sl σ).1) (hfi : fi ≠ 0)
    (hsm : dev = true ∨ sz < resetChunkBits)
    (hD : ((), σD) ∈ (deleteObjects (Z := Unit) pu sz σ).1)
    (hC : ((), σC) ∈ (NonDet.unless (dev = true) (doMachineOp (Z := Unit) (clearMemory pu (2 ^ sz))) σD).1)
    (hS : ((), σS) ∈ (setCap (Z := Unit) (.untypedCap dev pu sz 0) sl σC).1)
    (hA : ((), σ') ∈ (archPostResetUntyped (Z := Unit) dev sz σS).1) :
    (.ok (), σ') ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1 := by
  unfold resetUntypedCap
  refine mem_bindE_okD (mem_liftED hg) ?_
  refine mem_bindE_okD (a := sz) (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (a := pu) (mem_of_runD (run_returnOkD _ σ)) ?_
  rw [ite_eq_right (show ¬ freeIndexOf (.untypedCap dev pu sz fi) = 0 from hfi)]
  refine mem_bindE_okD (mem_liftED hD) ?_
  refine mem_bindE_okD (a := dev) (mem_of_runD (run_returnOkD _ σD)) ?_
  rw [ite_eq_left hsm]
  exact mem_bindE_okD (mem_liftED (mem_bind_ndD hC hS)) (mem_liftED hA)

/-- The chunked reset that runs to the end. -/
theorem ut_reset_loop_okA {sl : CslotPtr} {σ σD σm σ' : State Unit} {pu : Word} {sz fi : Nat}
    (hg : (.untypedCap false pu sz fi, σ) ∈ (getCap (Z := Unit) sl σ).1) (hfi : 0 < fi) (hle : fi ≤ 2 ^ sz)
    (hbig : resetChunkBits ≤ sz) (hD : ((), σD) ∈ (deleteObjects (Z := Unit) pu sz σ).1)
    (hm : (.ok (), σm) ∈ ((NonDetE.mapMEx (utChunkA false pu sz sl)
      (List.range ((fi - 1) / 2 ^ resetChunkBits + 1)).reverse).run σD).1)
    (hA : ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sz σm).1) :
    (.ok (), σ') ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1 := by
  have hidx := ut_chunk_idxA (c := 2 ^ resetChunkBits) (fi := fi) (N := 2 ^ (sz - resetChunkBits))
    (Nat.two_pow_pos _) hfi (by rw [← Nat.pow_add, Nat.sub_add_cancel hbig]; exact hle)
  unfold resetUntypedCap
  refine mem_bindE_okD (mem_liftED hg) ?_
  refine mem_bindE_okD (a := sz) (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (a := pu) (mem_of_runD (run_returnOkD _ σ)) ?_
  rw [ite_eq_right (show ¬ freeIndexOf (.untypedCap false pu sz fi) = 0 from Nat.pos_iff_ne_zero.1 hfi)]
  refine mem_bindE_okD (mem_liftED hD) ?_
  refine mem_bindE_okD (a := false) (mem_of_runD (run_returnOkD _ σD)) ?_
  rw [ite_eq_right (show ¬ (false = true ∨ sz < resetChunkBits) by simp; omega)]
  refine mem_bindE_okD (a := ()) (s' := σm) ?_ (mem_liftED hA)
  simp only [freeIndexOf]
  change (.ok (), σm) ∈ ((NonDetE.mapMEx (utChunkA false pu sz sl)
    ((List.range (2 ^ (sz - resetChunkBits))).filter
      (fun i => decide (i * 2 ^ resetChunkBits < fi))).reverse).run σD).1
  rw [hidx]
  exact hm

/-- The chunked reset that is preempted. -/
theorem ut_reset_loop_errA {sl : CslotPtr} {σ σD σm : State Unit} {pu : Word} {sz fi : Nat}
    (hg : (.untypedCap false pu sz fi, σ) ∈ (getCap (Z := Unit) sl σ).1) (hfi : 0 < fi) (hle : fi ≤ 2 ^ sz)
    (hbig : resetChunkBits ≤ sz) (hD : ((), σD) ∈ (deleteObjects (Z := Unit) pu sz σ).1)
    (hm : (.error (), σm) ∈ ((NonDetE.mapMEx (utChunkA false pu sz sl)
      (List.range ((fi - 1) / 2 ^ resetChunkBits + 1)).reverse).run σD).1) :
    (.error (), σm) ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1 := by
  have hidx := ut_chunk_idxA (c := 2 ^ resetChunkBits) (fi := fi) (N := 2 ^ (sz - resetChunkBits))
    (Nat.two_pow_pos _) hfi (by rw [← Nat.pow_add, Nat.sub_add_cancel hbig]; exact hle)
  unfold resetUntypedCap
  refine mem_bindE_okD (mem_liftED hg) ?_
  refine mem_bindE_okD (a := sz) (mem_of_runD (run_returnOkD _ σ)) ?_
  refine mem_bindE_okD (a := pu) (mem_of_runD (run_returnOkD _ σ)) ?_
  rw [ite_eq_right (show ¬ freeIndexOf (.untypedCap false pu sz fi) = 0 from Nat.pos_iff_ne_zero.1 hfi)]
  refine mem_bindE_okD (mem_liftED hD) ?_
  refine mem_bindE_okD (a := false) (mem_of_runD (run_returnOkD _ σD)) ?_
  rw [ite_eq_right (show ¬ (false = true ∨ sz < resetChunkBits) by simp; omega)]
  refine mem_bindE_errD ?_
  simp only [freeIndexOf]
  change (.error (), σm) ∈ ((NonDetE.mapMEx (utChunkA false pu sz sl)
    ((List.range (2 ^ (sz - resetChunkBits))).filter
      (fun i => decide (i * 2 ^ resetChunkBits < fi))).reverse).run σD).1
  rw [hidx]
  exact hm

end

end

end Fl4ProofsA64.P3
