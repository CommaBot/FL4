/-
P4 (DESIGN.md §9), S4a', AArch64: **`performAsidControlInvocation` (MakePool) keeps `Integrity` and `PasRefined`**
(l4v `perform_asid_control_invocation_pas_refined`).

* `deleteObjects_mem`: `deleteObjects` is a machine-state step followed by a `detype` (kheap only, `curDomain` kept).
* `authDerived_maxFree`: `maxFreeIndexUpdate c` confers what `c` confers.
* `VsReach.of_tblGrow`, `asidTableSet_step`: registering an empty pool in the ASID table keeps `Integrity ∧ PasRefined`
  when the pool and every ASID of its range are the subject's.
* `performAsidControlInvocation_makePool_step`: premises: the region and the pool are the subject's (`UtGeom`, `hreg`),
  the parent/destination slots are the subject's, the new pool cap is `CapPolicyOk` from every state ([W-cap]),
  and the ASIDs of the pool's range are the subject's.
-/
import Fl4ProofsA64.P4.AcVsPool
import Fl4ProofsA64.P4.AcUtRetype
import Fl4ProofsA64.P4.AcUtReset1
import Fl4ProofsA64.P4.AcTcbInst
import Fl4ProofsA64.P4.AcIpcGrant

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem deleteObjects_mem {ptr : Word} {bits : Nat} {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((deleteObjects ptr bits : SMonad Z Unit) σ).1) :
    ∃ ms, x.2 = detype {y | ptr ≤ y ∧ y ≤ ptr + 2 ^ bits - 1} { σ with machineState := ms } := by
  unfold deleteObjects at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ms, e1, -⟩ := doMachineOp_mem hy1
  have e2 : x = ((), detype {y | ptr ≤ y ∧ y ≤ ptr + 2 ^ bits - 1} y1.2) := h1
  exact ⟨ms, by rw [e2]; simp only [e1]⟩

theorem authDerived_maxFree (c : Cap) : AuthDerived (maxFreeIndexUpdate c) c := by
  cases c <;> first | exact AuthDerived.refl _ | skip
  rename_i dev p sz f
  exact
    { refs := fun o h => by simpa [maxFreeIndexUpdate, freeIndexUpdate, objRefsAc, objRefs] using h
      auth := fun a h => by simpa [maxFreeIndexUpdate, freeIndexUpdate, capAuthConferred] using h
      untyped := fun o h => by simpa [maxFreeIndexUpdate, freeIndexUpdate, untypedRange] using h
      reply := fun r r' h => by simp [maxFreeIndexUpdate, freeIndexUpdate] at h
      asid := fun a asid h _ => by simp [maxFreeIndexUpdate, freeIndexUpdate] at h
      irq := fun i h => by simpa [maxFreeIndexUpdate, freeIndexUpdate, capIrqsControlled] using h }

theorem VsReach.of_tblGrow {σ σ' : State Z} {hi0 : AsidHighIndex} {fr : ObjRef} {f : AsidPool}
    (hk : σ'.kheap = σ.kheap)
    (ht : σ'.archState.armAsidTable = Function.update σ.archState.armAsidTable hi0 (some fr))
    (hfr : σ.kheap fr = some (.archObj (.asidPool f))) (hemp : ∀ lo, f lo = none) {q : ObjRef} {sh : Nat}
    (hr : VsReach σ' q sh) : VsReach σ q sh ∨ q = fr := by
  induction hr with
  | pool hi p0 f0 hp0 hf =>
    by_cases hh : hi = hi0
    · subst hh
      rw [ht, Function.update_self] at hp0
      exact Or.inr (Option.some.inj hp0).symm
    · rw [ht, Function.update_of_ne hh] at hp0
      exact Or.inl (.pool hi p0 f0 hp0 (by rw [← hk]; exact hf))
  | root pl sh0 r ko0 hr' hk' hpe ih =>
    rcases ih with ih | rfl
    · refine Or.inl ?_
      have : rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by rw [hk]
      rw [this]
      exact .root pl sh0 r ko0 ih (by rw [← hk]; exact hk') hpe
    · rw [hk, hfr] at hk'
      cases hk'
      obtain ⟨lo, hlo⟩ := hpe
      rw [hemp] at hlo
      cases hlo
  | child q0 sh0 ko0 e0 p0 hr' hk' hpe ht2 hsh hpp ih =>
    rcases ih with ih | rfl
    · exact Or.inl (.child q0 sh0 ko0 e0 p0 ih (by rw [← hk]; exact hk') hpe ht2 hsh hpp)
    · rw [hk, hfr] at hk'
      cases hk'
      simp [PteIn] at hpe

/-- Registering an empty pool `fr` in the ASID table: the pool and its ASID range are the subject's. -/
theorem asidTableSet_step {σ : State Z} (hp : PasRefined aag σ) {fr : ObjRef} {f : AsidPool} {base : Asid}
    (hfr : σ.kheap fr = some (.archObj (.asidPool f))) (hemp : ∀ lo, f lo = none)
    (hown : aag.objAbs fr = aag.subject)
    (hrange : ∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a = aag.subject) :
    Integrity aag σ { σ with archState := { σ.archState with
        armAsidTable := Function.update σ.archState.armAsidTable (asidHighBitsOf base) (some fr) } } ∧
      PasRefined aag { σ with archState := { σ.archState with
        armAsidTable := Function.update σ.archState.armAsidTable (asidHighBitsOf base) (some fr) } } := by
  set σ' : State Z := { σ with archState := { σ.archState with
        armAsidTable := Function.update σ.archState.armAsidTable (asidHighBitsOf base) (some fr) } } with hσ'
  have hk : σ'.kheap = σ.kheap := rfl
  have ht : σ'.archState.armAsidTable = Function.update σ.archState.armAsidTable (asidHighBitsOf base) (some fr) := rfl
  refine ⟨?_, ?_⟩
  · exact
    { obj := fun x => Relation.ReflTransGen.refl
      cdt := fun q => Or.inl rfl
      irq := fun i => IntegrityIrq.refl _ _ _ _
      rq := fun d p => IntegrityRq.refl _ _ _ _
      relq := IntegrityRelQ.refl _ _ _ _
      mem := fun x => .orefl rfl
      dev := fun x => .orefl rfl
      asids := fun x a => by
        refine ⟨fun hne => ⟨fun y hy => ?_, fun a' ha0 hh => ?_⟩, fun hn pool hy => ?_⟩
        · by_cases hh : asidHighBitsOf a = asidHighBitsOf base
          · rw [ht, hh, Function.update_self] at hy
            cases Option.some.inj hy
            show aag.objAbs fr ∈ ({aag.subject} : Set L)
            rw [hown]; rfl
          · exact absurd (by rw [ht, Function.update_of_ne hh]) hne
        · have hh' : asidHighBitsOf a' = asidHighBitsOf base := by
            by_cases hh : asidHighBitsOf a = asidHighBitsOf base
            · rw [← hh]; exact hh
            · exact absurd (by rw [ht, Function.update_of_ne hh]) hne
          show aag.asidAbs a' ∈ ({aag.subject} : Set L)
          rw [hrange a' ha0 hh']; rfl
        · exact ⟨⟨pool, hy⟩, fun pool' h hne => by
            have : pool' = pool := by
              have h' : σ.kheap x = some (.archObj (.asidPool pool')) := h
              rw [hy] at h'
              simpa using h'.symm
            exact absurd this.symm hne⟩
      hyp := fun x => ⟨rfl, fun _ => ⟨rfl, VcpuRunRel.refl _ _⟩⟩
      fpu := fun x _ => rfl }
  · refine hp.of_vsGrow (fun q ko hv => Iff.rfl) rfl rfl (fun q y hy => ?_) (fun hi p0 hp0 => ?_)
      (fun asid pp root f' ht' hf he => ?_)
    · obtain ⟨sh, ko, hr, hq, hx⟩ := hy
      rcases VsReach.of_tblGrow hk ht hfr hemp hr with hr0 | rfl
      · exact Or.inl ⟨sh, ko, hr0, hq, hx⟩
      · exfalso
        rw [hk, hfr] at hq
        cases Option.some.inj hq
        simp only [VsEdge, Set.mem_setOf_eq] at hx
        rcases hx with ⟨r, ⟨lo, hlo⟩, -⟩ | ⟨e0, hpe, -⟩
        · rw [hemp] at hlo; cases hlo
        · simp [PteIn] at hpe
    · by_cases hh : hi = asidHighBitsOf base
      · subst hh
        right
        rw [ht, Function.update_self] at hp0
        cases Option.some.inj hp0
        intro a ha0 hha
        have := hrange a ha0 hha
        rw [hown, this]
        exact hp.wf.2.1 _
      · left
        rw [ht, Function.update_of_ne hh] at hp0
        exact hp0
    · by_cases hh : asidHighBitsOf asid = asidHighBitsOf base
      · exfalso
        rw [ht, hh, Function.update_self] at ht'
        have e1 : pp = fr := (Option.some.inj ht').symm
        subst e1
        rw [hk, hfr] at hf
        have e2 : f = f' := by simpa using hf
        subst e2
        rw [hemp] at he
        cases he
      · left
        refine ⟨by rw [ht, Function.update_of_ne hh] at ht'; exact ht', f', hf, he⟩

/-- **`performAsidControlInvocation` (MakePool) keeps `Integrity` and `PasRefined`.** -/
theorem performAsidControlInvocation_makePool_step {σ : State Z} (hp : PasRefined aag σ) (frame : ObjRef)
    (slot parent : CslotPtr) (base : Asid) (hg : UtGeom frame pageBits)
    (hreg : ∀ x : Word, frame.toNat ≤ x.toNat → x.toNat < frame.toNat + 2 ^ pageBits → aag.objAbs x = aag.subject)
    (hpar : aag.objAbs parent.1 = aag.subject) (hsl : aag.objAbs slot.1 = aag.subject)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hpol : ∀ s : State Z, CapPolicyOk aag s slot.1 (.archObjectCap (.asidPoolCap frame base)))
    (hrange : ∀ a, a ≠ 0 → asidHighBitsOf a = asidHighBitsOf base → aag.asidAbs a = aag.subject)
    {x : Unit × State Z}
    (h : x ∈ ((performAsidControlInvocation (.makePool frame slot parent base) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨pp, pc⟩ := parent
  unfold performAsidControlInvocation at h
  have hfr : aag.objAbs frame = aag.subject := hreg frame le_rfl (by have := Nat.pos_pow_of_pos pageBits (by decide : 0 < 2); omega)
  -- deleteObjects
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨i1, p1⟩ := deleteObjects_piv hg hreg σ hp y1 hy1
  obtain ⟨ms, e1⟩ := deleteObjects_mem hy1
  have hcd1 : y1.2.curDomain = σ.curDomain := by rw [e1]; rfl
  -- getCap
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨hc2, e2⟩ := getCap_memC hy2
  rw [e2] at h2
  -- setCap
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hpol3 : CapPolicyOk aag y1.2 pp (maxFreeIndexUpdate y2.1) :=
    CapPolicyOk.of_derived (σ' := y1.2) (CapPolicyOk.of_slot p1 hc2) (authDerived_maxFree _) (fun _ _ hh => hh)
  rw [e2] at hy3
  obtain ⟨i3, p3, -⟩ := setCap_step p1 hpar hpol3 hy3
  obtain ⟨ko, ko', hk3, hup3, e3⟩ := setCap_mem hy3
  have hcd3 : y3.2.curDomain = σ.curDomain := by rw [e3, ← hcd1]; rfl
  -- retypeRegion
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have hy4' : y4 ∈ ((retypeRegionWith objBitsApi frame 1 0 (.archObject .asidPoolObj) false : SMonad Z (List ObjRef)) y3.2).1 := hy4
  have hdom3 : aag.subject ∈ aag.domainAbs y3.2.curDomain := by rw [hcd3]; exact hdom
  obtain ⟨i4, p4, -, hobj4, -, -, hcd4⟩ := retypeRegionWith_step p3 (fun k hk => by
      have : k = 0 := by omega
      subst this
      simpa [ptrAdd] using hfr) hdom3 hy4'
  have hpool4 : ∃ f, y4.2.kheap frame = some (.archObj (.asidPool f)) ∧ ∀ lo, f lo = none := by
    have := hobj4 (by simp) frame (by
      have e : y4.1 = [ptrAdd frame (0 * 2 ^ objBitsApi (.archObject .asidPoolObj) 0)] := by
        obtain ⟨e1', -, -⟩ := retypeRegionWith_mem hy4'
        simpa using e1'
      rw [e]; simp [ptrAdd])
    refine ⟨fun _ => none, ?_, fun _ => rfl⟩
    rw [this]; simp [defaultObject, defaultArchObject]
  -- capInsert
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨i5, p5⟩ := capInsert_step_pol p4 hpar hsl hpol hy5
  have cf5 := capInsert_cf hy5
  obtain ⟨f, hf4, hemp⟩ := hpool4
  have hf5 : y5.2.kheap frame = some (.archObj (.asidPool f)) :=
    cf5.other frame _ (fun t e => by cases e) (fun r cs e => by cases e) (fun s n e => by cases e) hf4
  -- assert, gets, pure, modify
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨hlow, e6⟩ := vsAssert_mem hy6
  subst e6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 : y7 = (asidTable y5.2, y5.2) := hy7
  subst e7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 : y8 = (Function.update (asidTable y5.2) (asidHighBitsOf base) (some frame), y5.2) := pure_mem hy8
  subst e8
  have e9 : x = ((), { y5.2 with archState := { y5.2.archState with
      armAsidTable := Function.update (asidTable y5.2) (asidHighBitsOf base) (some frame) } }) := h8
  subst e9
  obtain ⟨i6, p6⟩ := asidTableSet_step p5 hf5 hemp hfr hrange
  exact ⟨Integrity.trans i1 (Integrity.trans i3 (Integrity.trans i4 (Integrity.trans i5 i6))), p6⟩

end

end Fl4ProofsA64.P4
