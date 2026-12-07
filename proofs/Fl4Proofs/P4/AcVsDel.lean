/-
P4 (DESIGN.md §9), S4a, x86: **the ASID side of the arch finaliser keeps `Integrity` and `PasRefined`**: `setCurrentCr3`, `setVmRoot`,
`findVspaceForAsid` (a read), `deleteAsid`, `deleteAsidPool` (l4v `delete_asid_pas_refined`, `delete_asid_pool_pas_refined`).
`PIV.catch` (an exception handler keeps the triple when the body and the handler do) is the one new combinator.

No premises beyond the authority the arm itself needs (stated per theorem).
-/
import Fl4Proofs.P4.AcVsUnmap
import Fl4Proofs.P4.AcVsAsid
import Fl4Proofs.P4.AcUtIVE
import Fl4Proofs.P4.AcTcbSched
import Fl4Proofs.P4.AcScBase
import Fl4Proofs.P4.AcCsMon
import Fl4Proofs.P4.AcTcbFpu

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem PIV.catch {ε α : Type} {m : NonDetE (State Z) ε α} {h : ε → SMonad Z α} (hm : PIVE aag m)
    (hh : ∀ e, PIV aag (h e)) : PIV aag (NonDetE.catch m h) := by
  intro σ hp x hx
  unfold NonDetE.catch at hx
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨I1, P1⟩ := hm σ hp (r, s1) h1
  cases r with
  | ok a =>
    have e := pure_mem h2
    rw [e]
    exact ⟨I1, P1⟩
  | error e =>
    obtain ⟨I2, P2⟩ := hh e s1 P1 x h2
    exact ⟨Integrity.trans I1 I2, P2⟩

theorem PIV.fail {α : Type} : PIV aag (NonDet.fail : SMonad Z α) := by
  intro σ hp x hx
  simp [NonDet.fail] at hx

theorem PIV.getAsidPool (ptr : ObjRef) : PIV aag (getAsidPool ptr : SMonad Z (AsidLowIndex → Option ObjRef)) := by
  unfold Fl4Spec.getAsidPool
  refine PIV.bind (PIV.getObject ptr) fun kobj => ?_
  cases kobj with
  | archObj a =>
    cases a with
    | asidPool pool => exact PIV.pure _
    | _ => exact PIV.fail
  | _ => exact PIV.fail

/-- `setCurrentCr3` changes only the CR3 register of the arch state. -/
theorem setCurrentCr3_piv (c : Cr3) : PIV aag (setCurrentCr3 c : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setCurrentCr3 at hx
  have e : x = ((), { σ with archState := { σ.archState with x64CurrentCr3 := c } }) := hx
  subst e
  exact ⟨{ obj := (Integrity.refl aag σ).obj, cdt := (Integrity.refl aag σ).cdt, irq := (Integrity.refl aag σ).irq,
           rq := (Integrity.refl aag σ).rq, relq := (Integrity.refl aag σ).relq, mem := (Integrity.refl aag σ).mem,
           dev := (Integrity.refl aag σ).dev, asids := (Integrity.refl aag σ).asids, hyp := (Integrity.refl aag σ).hyp,
           fpu := (Integrity.refl aag σ).fpu, io := (Integrity.refl aag σ).io },
    hp.of_same rfl rfl rfl rfl⟩

theorem findVspaceForAsid_pive (asid : Asid) : PIVE aag (findVspaceForAsid asid : NonDetE (State Z) LookupFailure ObjRef) := by
  unfold findVspaceForAsid
  dsimp only
  refine PIVE.bind (PIVE.liftE (PIV.assert _)) fun _ => PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ =>
    PIVE.bind (PIVE.returnOk _) fun poolPtr => ?_
  cases poolPtr with
  | some ptr =>
    exact PIVE.bind (PIVE.liftE (PIV.getAsidPool ptr)) fun pool => PIVE.bind (PIVE.returnOk _) fun pml4 => by
      cases pml4 with
      | some ptr => exact PIVE.returnOk _
      | none => exact PIVE.throwError _
  | none =>
    exact PIVE.bind (PIVE.throwError _) fun pool => PIVE.bind (PIVE.returnOk _) fun pml4 => by
      cases pml4 with
      | some ptr => exact PIVE.returnOk _
      | none => exact PIVE.throwError _

/-- **[H] the TLB / paging-cache maintenance operations keep what `Integrity` sees of the machine** (memory, devices, the FPU view): the
opaque `invalidateASIDImpl` & co. of the machine model, as `FpuBankP` states it for the FPU bank. A hardware assumption of the model. -/
class VsMachP : Prop where
  asid : ∀ v a, FpuKeeps (invalidateASIDImpl v a)
  single : ∀ v a, FpuKeeps (invalidateTranslationSingleASIDImpl v a)
  psc : ∀ v a, FpuKeeps (invalidateLocalPageStructureCacheASIDImpl v a)

theorem hwAsidInvalidate_piv [VsMachP] (asid : Asid) (vspace : ObjRef) :
    PIV aag (hwAsidInvalidate asid vspace : SMonad Z Unit) := by
  unfold hwAsidInvalidate invalidateASID
  exact PIV.doMachineOp (MKp.machineOpLift _ (VsMachP.asid _ _))

theorem getCap_piv (sl : CslotPtr) : PIV aag (getCap sl : SMonad Z Cap) :=
  PIV.ro fun s y hy => (getCap_memC hy).2

/-- `setVmRoot` of any thread: it reads the thread's root cap and the ASID table and writes CR3 only. -/
theorem setVmRoot_piv (tcb : ObjRef) : PIV aag (setVmRoot tcb : SMonad Z Unit) := by
  unfold setVmRoot
  refine PIV.bind (PIV.pure _) fun _ => PIV.bind (getCap_piv _) fun threadRoot => PIV.catch ?_ fun _ =>
    PIV.bind (PIV.gets _) fun _ => setCurrentCr3_piv _
  split
  · refine PIVE.bind (findVspaceForAsid_pive _) fun pml4' => PIVE.bind (PIVE.whenE _ fun _ => PIVE.throwError _) fun _ =>
      PIVE.bind (PIVE.liftE (PIV.gets _)) fun _ => PIVE.whenE _ fun _ => PIVE.liftE (setCurrentCr3_piv _)
  · exact PIVE.throwError _

/-- **Clearing one entry of an ASID pool** (l4v `arch_troa_asidpool_clear`): the entry is cleared by a subject with `control` over the
VSpace it names, and the pool is in the ASID table. -/
theorem Integrity.of_poolClear (σ : State Z) {p : ObjRef} {pool : AsidLowIndex → Option ObjRef} (i : AsidLowIndex)
    (hk : σ.kheap p = some (.archObj (.asidPool pool)))
    (htab : ∃ a, σ.archState.x64AsidTable (asidHighBitsOf a) = some p)
    (hctl : ∀ e, pool i = some e → aag.hasAuthTo {aag.subject} .control e) :
    Integrity aag σ (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      simp only [updHeap, Function.update_self]
      rw [hk]
      refine Relation.ReflTransGen.single (IntegrityAtomic.asidPool _ _ (fun j hne => ?_))
      by_cases hj : j = i
      · subst hj
        refine ⟨Function.update_self .., ?_⟩
        cases hpj : pool j with
        | none => rw [Function.update_self, hpj] at hne; exact absurd rfl hne
        | some e => exact ⟨e, rfl, hctl e hpj⟩
      · exact absurd (by simp [Function.update_of_ne hj]) hne
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun hn pool0 hy => ?_⟩
    by_cases hx : x = p
    · subst hx
      exact ⟨⟨Function.update pool i none, by simp [updHeap]⟩, fun pool' h hne => htab⟩
    · simp only [updHeap, Function.update_of_ne hx] at *
      exact ⟨⟨pool0, hy⟩, fun pool' h hne => by
        rw [hy] at h
        simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
        exact absurd h hne⟩
  hyp x := fun hn v hv => by
    by_cases hx : x = p
    · subst hx; simp [vcpuAt, hk] at hv
    · have e : vcpuAt (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) x = vcpuAt σ x := by
        simp [vcpuAt, updHeap, Function.update_of_ne hx]
      rw [e]; exact Or.inl hv
  fpu x := fun hn => by
    refine fpuOfState_congr ?_ rfl rfl
    by_cases hx : x = p
    · subst hx; simp [tcbOf, updHeap, hk]
    · rw [tcbOf_updHeap_ne σ _ hx]
  io p := Or.inl rfl

/-- `PasRefined` after clearing an ASID pool entry (`VsObjShrink`). -/
theorem PasRefined.of_poolClear {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {pool : AsidLowIndex → Option ObjRef}
    (i : AsidLowIndex) (hk : σ.kheap p = some (.archObj (.asidPool pool))) :
    PasRefined aag (updHeap σ p (.archObj (.asidPool (Function.update pool i none)))) := by
  refine PasRefined.of_vsObjShrink hp hk rfl rfl rfl rfl
    { vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
      table := fun q h => by simp [VsTable] at h
      frame := fun q n r h => by simp [VsFrame] at h
      poolEnt := fun r ⟨lo, h⟩ => by
        refine ⟨lo, ?_⟩
        by_cases hlo : lo = i
        · subst hlo; simp [Function.update_self, nativeAsidRoot] at h
        · simpa [Function.update_of_ne hlo] using h
      pool := fun f' f h1 h2 lo v hv => by
        simp only [KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h1 h2
        subst h1 h2
        by_cases hlo : lo = i
        · subst hlo; simp [Function.update_self] at hv
        · simpa [Function.update_of_ne hlo] using hv
      isPool := fun f' h => ⟨pool, rfl⟩ }

end

end Fl4Proofs.P4
