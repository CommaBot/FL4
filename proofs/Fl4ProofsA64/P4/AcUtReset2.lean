/-
P4 (DESIGN.md §9), S2b, AArch64: **`resetUntypedCap` keeps `Integrity` and `PasRefined`** (l4v
`reset_untyped_cap_integrity` / `_pas_refined`, `Retype_AC`), on every outcome (a preemption error included: each
chunk iteration leaves a state that already satisfies both).

Premises: `srcSlot` is in an object of the subject's label and holds `untypedCap dev base sz fi`; `UtGeom base sz`
derived (`UtValid.geom`); `3 ≤ resetChunkBits`, the platform constant **[P]** `ResetChunkBitsP` (`kernelConfig` is opaque in the port; Rust `RESET_CHUNK_BITS = 16`, `crates/fl4-core/src/untyped.rs:17`). The range is subject-labelled by
the cap's `untyped` edge and `PolicyWf.1`.
-/
import Fl4ProofsA64.P4.AcUtReset1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- **[P] `resetChunkBits = 16`**: the platform constant `RESET_CHUNK_BITS` (`crates/fl4-core/src/untyped.rs:17`);
`kernelConfig` is opaque in the port, so the reset's chunk size is a named platform premise. -/
def ResetChunkBitsP : Prop := resetChunkBits = 16

theorem ResetChunkBitsP.ge3 (h : ResetChunkBitsP) : 3 ≤ resetChunkBits := by unfold ResetChunkBitsP at h; omega

theorem PIV.unless (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : ¬ c → PIV aag m) :
    PIV aag (NonDet.unless c m) := by
  unfold NonDet.unless
  exact PIV.ite c (fun _ => PIV.pure ()) h

/-- The address and extent of the `i`-th reset chunk. -/
theorem chunk_addr {base : Word} {sz cb i : Nat} (hcb64 : cb < 64) (hcbsz : cb ≤ sz) (hsz : sz < 64)
    (hno : base.toNat + 2 ^ sz ≤ 2 ^ 64) (hi : i < 2 ^ (sz - cb)) :
    (base + (BitVec.ofNat 64 i <<< cb)).toNat = base.toNat + i * 2 ^ cb ∧ i * 2 ^ cb + 2 ^ cb ≤ 2 ^ sz := by
  have hpow : 2 ^ sz = 2 ^ (sz - cb) * 2 ^ cb := by rw [← Nat.pow_add]; congr 1; omega
  have hprod : (i + 1) * 2 ^ cb ≤ 2 ^ sz := by
    rw [hpow]; exact Nat.mul_le_mul_right _ hi
  have hsz2 : 2 ^ sz < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hsz
  have h1 : i * 2 ^ cb + 2 ^ cb ≤ 2 ^ sz := by
    have := hprod; rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have h2 : 1 ≤ 2 ^ cb := Nat.one_le_two_pow
  have hile : i ≤ i * 2 ^ cb := Nat.le_mul_of_pos_right i h2
  have hi64 : i < 2 ^ 64 := by omega
  have hprod64 : i * 2 ^ cb < 2 ^ 64 := by omega
  refine ⟨?_, h1⟩
  have e1 : (BitVec.ofNat 64 i <<< cb).toNat = i * 2 ^ cb := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
      Nat.mod_eq_of_lt hprod64]
  rw [BitVec.toNat_add, e1]
  exact Nat.mod_eq_of_lt (by omega)

theorem chunk_pive {p : ObjRef} {cref : CnodeIndex} {dev : Bool} {base : ObjRef} {sz i : Nat} (hg : UtGeom base sz)
    (hs : aag.objAbs p = aag.subject)
    (hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject)
    (hcb3 : 3 ≤ resetChunkBits) (hcbsz : resetChunkBits ≤ sz) (hi : i < 2 ^ (sz - resetChunkBits)) :
    PIVE aag (do
          NonDetE.liftE (doMachineOp
            (clearMemory (base + (BitVec.ofNat 64 i <<< resetChunkBits)) (2 ^ resetChunkBits)))
          NonDetE.liftE (setCap (.untypedCap dev base sz (i * 2 ^ resetChunkBits)) (p, cref))
          preemptionPoint : PMonad Z Unit) := by
  have hlt64 := hg.lt64
  have hnw := hg.nowrap
  have hcb64 : resetChunkBits < 64 := by omega
  obtain ⟨ha, hb⟩ := chunk_addr hcb64 hcbsz hg.lt64 hg.nowrap hi
  have h8 : 8 ∣ 2 ^ resetChunkBits := by
    have : 2 ^ resetChunkBits = 2 ^ 3 * 2 ^ (resetChunkBits - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.dvd_mul_right _ _
  have h8le : 8 ≤ 2 ^ resetChunkBits :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ resetChunkBits := Nat.pow_le_pow_right (by norm_num) hcb3
  have hlt : 2 ^ resetChunkBits < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hcb64
  refine PIVE.bind (PIVE.liftE (clear_piv h8 h8le ?_ hlt ?_)) fun _ =>
    PIVE.bind (PIVE.liftE (setUtCap_piv hs hreg)) fun _ => preemptionPoint_pive
  · rw [ha]; omega
  · intro x hx1 hx2
    rw [ha] at hx1 hx2
    apply hreg x <;> omega

/-- The continuation of `resetUntypedCap` after it has read the cap (spelled out so the proof can name it). -/
def resetCont (srcSlot : CslotPtr) (cap : Cap) : PMonad Z Unit := do
  let sz ← NonDetE.returnOk (bitsOf cap)
  let base ← NonDetE.returnOk (objRefOf cap)
  if freeIndexOf cap = 0
  then NonDetE.returnOk ()
  else do
    NonDetE.liftE (deleteObjects base sz)
    let dev ← NonDetE.returnOk (isDeviceUntypedCap cap)
    if dev ∨ sz < resetChunkBits
    then NonDetE.liftE (do
      NonDet.unless dev (doMachineOp (clearMemory base (2 ^ sz)))
      setCap (.untypedCap dev base sz 0) srcSlot)
    else
      NonDetE.mapMEx (fun i => do
          NonDetE.liftE (doMachineOp
            (clearMemory (base + (BitVec.ofNat 64 i <<< resetChunkBits)) (2 ^ resetChunkBits)))
          NonDetE.liftE (setCap (.untypedCap dev base sz (i * 2 ^ resetChunkBits)) srcSlot)
          preemptionPoint)
        ((List.range (2 ^ (sz - resetChunkBits))).filter
          (fun i => decide (i * 2 ^ resetChunkBits < freeIndexOf cap))).reverse
    NonDetE.liftE (archPostResetUntyped dev sz)

theorem resetUntypedCap_eq (srcSlot : CslotPtr) :
    (resetUntypedCap srcSlot : PMonad Z Unit) = (NonDetE.liftE (getCap srcSlot) >>= resetCont srcSlot) := rfl

theorem resetCont_pive {p : ObjRef} {cref : CnodeIndex} {dev : Bool} {base : ObjRef} {sz fi : Nat}
    (hg : UtGeom base sz) (hs : aag.objAbs p = aag.subject)
    (hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject)
    (hcb3 : 3 ≤ resetChunkBits) :
    PIVE aag (resetCont (p, cref) (.untypedCap dev base sz fi) : PMonad Z Unit) := by
  unfold resetCont
  simp only [bitsOf, objRefOf, freeIndexOf, isDeviceUntypedCap]
  refine PIVE.bind_ret (PIVE.bind_ret ?_)
  by_cases hfi : fi = 0
  · rw [if_pos hfi]; exact PIVE.returnOk _
  · rw [if_neg hfi]
    refine PIVE.bind (PIVE.liftE (deleteObjects_piv hg hreg)) fun _ => PIVE.bind_ret ?_
    have hpost : PIVE aag (NonDetE.liftE (archPostResetUntyped dev sz) : PMonad Z Unit) :=
      PIVE.liftE (archPostResetUntyped_piv (aag := aag) (Z := Z) dev sz)
    refine PIVE.ite _ (fun _ => PIVE.bind (PIVE.liftE ?_) fun _ => hpost) (fun hn => PIVE.bind ?_ fun _ => hpost)
    · refine PIV.bind (Z := Z) (aag := aag) (PIV.unless (Z := Z) _ fun hd => ?_) fun _ => setUtCap_piv hs hreg
      have h8 : 8 ∣ 2 ^ sz := by
        have : 2 ^ sz = 2 ^ 3 * 2 ^ (sz - 3) := by rw [← Nat.pow_add]; congr 1; have := hg.ge3; omega
        rw [this]; exact Nat.dvd_mul_right _ _
      have h8le : 8 ≤ 2 ^ sz :=
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ sz := Nat.pow_le_pow_right (by norm_num) hg.ge3
      exact clear_piv h8 h8le hg.nowrap (Nat.pow_lt_pow_right (by norm_num) hg.lt64) hreg
    · have hcbsz : resetChunkBits ≤ sz := by
        by_contra hc
        exact hn (Or.inr (by omega))
      exact PIVE.mapMEx _ fun i hi => by
        simp only [List.mem_reverse, List.mem_filter, List.mem_range] at hi
        exact chunk_pive hg hs hreg hcb3 hcbsz hi.1

theorem resetUntypedCap_step {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {dev : Bool} {base : ObjRef}
    {sz fi : Nat} {y : Except Unit Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs p = aag.subject)
    (hcap : capsOfState σ (p, cref) = some (.untypedCap dev base sz fi)) (hg : UtGeom base sz)
    (hcb3 : 3 ≤ resetChunkBits) (h : y ∈ ((resetUntypedCap (p, cref) : PMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject := by
    intro x h1 h2
    have hx : x ∈ untypedRange (Cap.untypedCap dev base sz fi) := ⟨h1, h2⟩
    have := hp.objs _ _ _ (.untyped (p, cref) _ x hcap hx)
    rw [hs] at this
    exact (hp.wf.1 _ this).symm
  rw [resetUntypedCap_eq] at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a', s', hm, e1⟩ := liftE_mem h1
    obtain ⟨hc, e2⟩ := getCap_memC hm
    simp only at hc e2 e1
    have e3 := (Prod.mk.inj e1).2
    subst e3
    have e4 : a = a' := (Except.ok.inj (Prod.mk.inj e1).1)
    subst e4
    rw [hcap] at hc
    have e5 := (Option.some.inj hc).symm
    subst e5
    rw [e2] at h2
    exact resetCont_pive hg hs hreg hcb3 σ hp y h2
  · obtain ⟨a', s', hm, e1⟩ := liftE_mem h1
    exact absurd (Prod.mk.inj e1).1 (by simp)

end

end Fl4ProofsA64.P4
