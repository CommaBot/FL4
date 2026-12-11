/-
P4 (DESIGN.md §9), S2b, AArch64: **the leaves of `resetUntypedCap`**: `freeMemory`/`clearMemory` on a subject-labelled
range, `detype` of a subject-labelled range (`deleteObjects`), the `setCap` of the reset Untyped cap and
`archPostResetUntyped` each keep `Integrity` and `PasRefined` (l4v `Retype_AC`: `deleteObjects_respects`,
`clearMemory_respects`, `freeMemory_respects`, `reset_untyped_cap_integrity` leaves).

`UtGeom` (the `3 ≤ bits < 64` / no-wrap facts of an Untyped cap, derived from `UtValid` by `UtValid.geom`, which
`AcInvUtA.utValid_of_entry` derives from the entry record); every range is subject-labelled (`hreg`, from the Untyped
cap's `untyped` edge).
-/
import Fl4ProofsA64.P4.AcUtIVE
import Fl4ProofsA64.P4.AcUtMem2
import Fl4ProofsA64.P4.AcUtCreate
import Fl4ProofsA64.P4.AcCsDecodeInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The size facts of an Untyped cap `untypedCap _ base sz _` the memory write-set argument needs. -/
structure UtGeom (base : ObjRef) (sz : Nat) : Prop where
  ge3 : 3 ≤ sz
  lt64 : sz < 64
  nowrap : base.toNat + 2 ^ sz ≤ 2 ^ 64

theorem doMachineOp_mem {α : Type} {mop : NonDet MachineState α} {σ : State Z} {x : α × State Z}
    (h : x ∈ ((doMachineOp mop : SMonad Z α) σ).1) :
    ∃ ms', x.2 = { σ with machineState := ms' } ∧ (x.1, ms') ∈ (mop σ.machineState).1 := by
  obtain ⟨y, hy, hx1⟩ := h
  have hy' : y = (σ.machineState, σ) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { σ with machineState := z.1.2 }) := by
    have : z.2 = σ := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { σ with machineState := z.1.2 }) := hx3
  subst hx3'
  exact ⟨z.1.2, rfl, hz1⟩

theorem regOwn_step {σ : State Z} {ms' : MachineState} (hp : PasRefined aag σ) (hm : MemOnly σ.machineState ms')
    (hown : ∀ x, ms'.underlyingMemory x ≠ σ.machineState.underlyingMemory x → aag.objAbs x = aag.subject) :
    Integrity aag σ { σ with machineState := ms' } ∧ PasRefined aag { σ with machineState := ms' } :=
  ⟨Integrity.of_ownedChange (fun _ h => absurd rfl h) hown hm.dev hm.vcpu hm.fpu rfl rfl rfl rfl rfl
      (fun _ h => by rcases h with h | h <;> exact absurd rfl h),
    hp.of_same rfl rfl rfl rfl⟩

theorem clear_piv {ptr : Word} {L' : Nat} (h8 : 8 ∣ L') (hL : 8 ≤ L') (hno : ptr.toNat + L' ≤ 2 ^ 64)
    (hlt : L' < 2 ^ 64)
    (hown : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + L' → aag.objAbs x = aag.subject) :
    PIV aag (doMachineOp (clearMemory ptr L') : SMonad Z Unit) := by
  intro s hs x hx
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem hx
  obtain ⟨hmo, hw⟩ := clearMemory_spec h8 hL hno hlt hm
  rw [e]
  exact regOwn_step hs hmo fun z hz => (fun h => hown z h.1 h.2) (hw z hz)

theorem free_piv {ptr : Word} {b : Nat} (hb3 : 3 ≤ b) (hb : b < 64) (hno : ptr.toNat + 2 ^ b ≤ 2 ^ 64)
    (hown : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + 2 ^ b → aag.objAbs x = aag.subject) :
    PIV aag (doMachineOp (freeMemory ptr b) : SMonad Z Unit) := by
  intro s hs x hx
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem hx
  obtain ⟨hmo, hw⟩ := freeMemory_spec hb3 hb hno hm
  rw [e]
  exact regOwn_step hs hmo fun z hz => (fun h => hown z h.1 h.2) (hw z hz)

theorem detype_piv (S : Set ObjRef) (hS : ∀ x ∈ S, aag.objAbs x = aag.subject) :
    PIV aag (NonDet.modify (detype S) : SMonad Z Unit) := by
  intro s hs x hx
  have : x = ((), detype S s) := hx
  subst this
  refine ⟨Integrity.of_ownedChange (fun q hq => ?_) (fun _ h => absurd rfl h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ h => by rcases h with h | h <;> exact absurd rfl h), ?_⟩
  · by_cases hqS : q ∈ S
    · exact hS q hqS
    · exfalso; apply hq; simp [detype, hqS]
  · refine PasRefined.of_noEdgeHeap hs (fun q hq => Or.inl ?_) (fun q t hq ht => ?_) rfl rfl rfl
    · by_cases hqS : q ∈ S
      · have : (detype S s).kheap q = none := by simp [detype, hqS]
        rw [this]; exact NoEdgeObj.none
      · exfalso; apply hq; simp [detype, hqS]
    · by_cases hqS : q ∈ S
      · have : (detype S s).kheap q = none := by simp [detype, hqS]
        rw [this] at ht; exact absurd ht (by simp)
      · exfalso; apply hq; simp [detype, hqS]

theorem detypeSet_range {ptr : Word} {b : Nat} (hb : b < 64) (hno : ptr.toNat + 2 ^ b ≤ 2 ^ 64) {x : Word}
    (hx : x ∈ {x : Word | ptr ≤ x ∧ x ≤ ptr + 2 ^ b - 1}) :
    ptr.toNat ≤ x.toNat ∧ x.toNat < ptr.toNat + 2 ^ b := by
  obtain ⟨h1, h2⟩ := hx
  have hlt : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hb
  have hpow : (2 : BitVec 64) ^ b = BitVec.ofNat 64 (2 ^ b) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_pow]
  rw [hpow] at h2
  have h0 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  bv_omega

theorem deleteObjects_piv {base : ObjRef} {sz : Nat} (hg : UtGeom base sz)
    (hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject) :
    PIV aag (deleteObjects base sz : SMonad Z Unit) := by
  unfold deleteObjects
  exact PIV.bind (free_piv hg.ge3 hg.lt64 hg.nowrap hreg) fun _ =>
    detype_piv _ fun x hx => (fun h => hreg x h.1 h.2) (detypeSet_range hg.lt64 hg.nowrap hx)

theorem MKp.lift (f : MachineRestMonad Unit) : MKp (machineOpLift f) :=
  fun ms y hy => machineOpLift_keep f ms y.1 y.2 hy

theorem archPostResetUntyped_piv (dev : Bool) (sz : Nat) : PIV aag (archPostResetUntyped dev sz : SMonad Z Unit) := by
  unfold archPostResetUntyped
  exact PIV.when _ fun _ => PIV.doMachineOp
    (MKp.bind (MKp.lift _) fun _ => MKp.bind (MKp.lift _) fun _ => MKp.bind (MKp.lift _) fun _ => MKp.lift _)

theorem setUtCap_piv {p : ObjRef} {cref : CnodeIndex} {dev : Bool} {base : ObjRef} {sz f : Nat}
    (hs : aag.objAbs p = aag.subject)
    (hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject) :
    PIV aag (setCap (.untypedCap dev base sz f) (p, cref) : SMonad Z Unit) := by
  intro s hs' x hx
  have hpol : CapPolicyOk aag s p (.untypedCap dev base sz f) :=
    CapPolicyOk.of_new hs' hs (fun o ho => by simp [objRefsAc, objRefs] at ho)
      (fun o ho => by simp only [untypedRange, ptrRange, Set.mem_setOf_eq] at ho; exact hreg o ho.1 ho.2)
      (fun r r' rep t hc => by cases hc) (fun a hc => by cases hc) (by simp [capIrqsControlled])
      (fun r r' hc => by cases hc)
  obtain ⟨I, P, -⟩ := setCap_step hs' hs hpol hx
  exact ⟨I, P⟩

theorem PIVE.bind_ret {ε α β : Type} {a : α} {f : α → NonDetE (State Z) ε β} (h : PIVE aag (f a)) :
    PIVE aag (NonDetE.returnOk a >>= f) := fun σ hs y hy => h σ hs y (bindE_ret hy)

end

end Fl4ProofsA64.P4
