/-
P4 (DESIGN.md §9), x86: **the arch finalisers keep `TL`** (`fl4Finalise_arch`): the page, table and ASID unmaps (`unmapPage`, `unmapPageTable`,
`unmapPd`, `unmapPdpt`, `deleteAsid`, `deleteAsidPool`) write only arch objects, the arch state and the machine, so they keep the link fields.
With it `InstKeeps` and `SchedHook` hold with no premise (`instKeepsU`, `schedHookU`). Ported from the A64 `AcTcbScLArch`.
-/
import Fl4Proofs.P4.AcTcbScLInst
import Fl4Proofs.P4.AcVsWalk

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

section
variable {ε α β : Type}

instance ktLiftE (m : SMonad Unit α) [h : IsKT m] : IsKT (NonDetE.liftE m : SMonad Unit (Except ε α)) :=
  ⟨fun τ x hx hl => by obtain ⟨a, s', ha, e⟩ := liftE_mem hx; rw [e]; exact h.kt τ (a, s') ha hl⟩
instance ktThrowE (e : ε) : IsKT (NonDetE.throwError e : SMonad Unit (Except ε α)) :=
  ⟨fun τ x hx hl => by rw [throwE_mem hx]; exact hl⟩
instance ktReturnOkE (a : α) : IsKT (NonDetE.returnOk a : SMonad Unit (Except ε α)) :=
  ⟨fun τ x hx hl => by rw [returnOkE_mem hx]; exact hl⟩
instance ktPureE (a : α) : IsKT ((Pure.pure a : NonDetE (State Unit) ε α) : SMonad Unit (Except ε α)) := ktReturnOkE a
instance ktBindE (m : NonDetE (State Unit) ε α) (f : α → NonDetE (State Unit) ε β)
    [h1 : IsKT (m : SMonad Unit (Except ε α))] [h2 : ∀ a, IsKT ((f a : NonDetE (State Unit) ε β) : SMonad Unit (Except ε β))] :
    IsKT ((m >>= f : NonDetE (State Unit) ε β) : SMonad Unit (Except ε β)) :=
  ⟨fun τ x hx hl => by
    rcases bindE_mem hx with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
    · exact (h2 a).kt s' x h2' (h1.kt τ _ h1' hl)
    · rw [h2']; exact h1.kt τ _ h1' hl⟩
instance ktCatch (m : NonDetE (State Unit) ε α) (h : ε → SMonad Unit α) [h1 : IsKT (m : SMonad Unit (Except ε α))]
    [h2 : ∀ e, IsKT (h e)] : IsKT (NonDetE.catch m h : SMonad Unit α) :=
  ⟨fun τ x hx hl => by
    unfold NonDetE.catch at hx
    obtain ⟨⟨r, s'⟩, hr, hx'⟩ := bind_mem hx
    have hl' := h1.kt τ (r, s') hr hl
    cases r with
    | ok a =>
      have : x = (a, s') := hx'
      rw [this]; exact hl'
    | error e => exact (h2 e).kt s' x hx' hl'⟩
instance ktPureOk (a : α) : IsKT ((NonDet.pure ∘ Except.ok) a : SMonad Unit (Except ε α)) :=
  (inferInstance : IsKT (NonDet.pure (Except.ok a) : SMonad Unit (Except ε α)))
instance ktThrowOpt (e : ε) (o : Option α) : IsKT ((NonDetE.throwOpt e o : NonDetE (State Unit) ε α) : SMonad Unit (Except ε α)) := by
  cases o
  · exact ktThrowE e
  · exact ktReturnOkE _
instance ktRun (m : NonDetE (State Unit) ε α) [h : IsKT (m : SMonad Unit (Except ε α))] :
    IsKT (ExceptT.run m : SMonad Unit (Except ε α)) := h
end

macro "kte" : tactic => `(tactic|
  repeat' (first
    | infer_instance
    | refine @ktBindE _ _ _ _ _ ?_ (fun _ => ?_)
    | refine @ktBind _ _ _ _ ?_ (fun _ => ?_)
    | refine @ktWhen _ _ _ ?_
    | refine @ktUnless _ _ _ ?_
    | refine @ktIte _ _ _ _ _ ?_ ?_
    | refine @ktMaybeM _ _ _ ?_
    | refine @ktMapM _ _ _ _ ?_
    | intro _
    | simp only [letFun]
    | split))

/-- A write of an arch object over an arch object keeps the link fields. -/
theorem SK.updArch {σ : State Unit} {p : ObjRef} {ao ao' : ArchKernelObj} (hk : σ.kheap p = some (.archObj ao)) :
    SK σ (updHeap σ p (.archObj ao')) := by
  have ne : ∀ u (ko : KernelObject), (∀ a, ko ≠ .archObj a) → ((updHeap σ p (.archObj ao')).kheap u = some ko ↔ σ.kheap u = some ko) := by
    intro u ko hn
    by_cases hu : u = p
    · subst hu
      simp only [updHeap, Function.update_self, hk, Option.some.injEq]
      exact ⟨fun h => absurd h.symm (hn _), fun h => absurd h.symm (hn _)⟩
    · simp [updHeap, Function.update_of_ne hu]
  exact ⟨fun u x h => ⟨x, (ne u _ (fun _ e => by cases e)).1 h, rfl⟩, fun u x h => ⟨x, (ne u _ (fun _ e => by cases e)).2 h, rfl⟩,
    fun u y k h => ⟨y, k, (ne u _ (fun _ e => by cases e)).1 h, rfl⟩, fun u y k h => ⟨y, k, (ne u _ (fun _ e => by cases e)).2 h, rfl⟩⟩

instance (p : ObjRef) (e : PTE) : IsKT (storePte p e : SMonad Unit Unit) :=
  ⟨fun _ x hx hl => by obtain ⟨t, hk, h⟩ := storePte_mem hx; rw [h]; exact hl.of_SK (SK.updArch hk)⟩
instance (p : ObjRef) (e : PDE) : IsKT (storePde p e : SMonad Unit Unit) :=
  ⟨fun _ x hx hl => by obtain ⟨t, hk, h⟩ := storePde_mem hx; rw [h]; exact hl.of_SK (SK.updArch hk)⟩
instance (p : ObjRef) (e : PDPTE) : IsKT (storePdpte p e : SMonad Unit Unit) :=
  ⟨fun _ x hx hl => by obtain ⟨t, hk, h⟩ := storePdpte_mem hx; rw [h]; exact hl.of_SK (SK.updArch hk)⟩
instance (p : ObjRef) (e : PML4E) : IsKT (storePml4e p e : SMonad Unit Unit) :=
  ⟨fun _ x hx hl => by obtain ⟨t, hk, h⟩ := storePml4e_mem hx; rw [h]; exact hl.of_SK (SK.updArch hk)⟩
instance (p : ObjRef) (f : AsidLowIndex → Option ObjRef) : IsKT (setAsidPool p f : SMonad Unit Unit) := by
  unfold setAsidPool; infer_instance
instance (a : ObjRef) (v : VSpaceRef) (r : ObjRef) (asid : Asid) : IsKT (flushTable a v r asid : SMonad Unit Unit) := by
  unfold flushTable NonDet.forMx; generalize (uptoEnum (0 : BitVec 9) (-1)) = lst; kts
  intro c; kts

instance (f : State Unit → ArchState) :
    IsKT (NonDet.modify (fun s : State Unit => { s with archState := f s }) : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by have : x = ((), _) := hx; subst this; exact hl.of_SK (SK.of_kheap rfl)⟩
instance (g : State Unit → MachineState) :
    IsKT (NonDet.modify (fun s : State Unit => { s with machineState := g s }) : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by have : x = ((), _) := hx; subst this; exact hl.of_SK (SK.of_kheap rfl)⟩
instance (asid : Asid) (v : ObjRef) : IsKT (hwAsidInvalidate asid v : SMonad Unit Unit) := by
  unfold hwAsidInvalidate; infer_instance
instance (t : ObjRef) : IsKT (setVmRoot t : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => hl.of_SK (SK.of_kheap (setVmRoot_kh t τ x hx).1)⟩

instance (base : Asid) (p : ObjRef) : IsKT (deleteAsidPool base p : SMonad Unit Unit) := by unfold deleteAsidPool; kte
instance (asid : Asid) (p : ObjRef) : IsKT (deleteAsid asid p : SMonad Unit Unit) := by unfold deleteAsid; kte
instance (sz : VMPageSize) (asid : Asid) (va : VSpaceRef) (p : ObjRef) : IsKT (unmapPage sz asid va p : SMonad Unit Unit) := by
  unfold unmapPage; kte
instance (asid : Asid) (va : VSpaceRef) (p : ObjRef) : IsKT (unmapPageTable asid va p : SMonad Unit Unit) := by
  unfold unmapPageTable; kte

instance (asid : Asid) (va : VSpaceRef) (p : ObjRef) : IsKT (unmapPd asid va p : SMonad Unit Unit) := by unfold unmapPd; kte
instance (asid : Asid) (va : VSpaceRef) (p : ObjRef) : IsKT (unmapPdpt asid va p : SMonad Unit Unit) := by unfold unmapPdpt; kte

/-- **`hA`**: the arch finalisers keep `TL`. -/
theorem fl4Finalise_arch (a : ArchCap) (b : Bool) : IsKT (finaliseCap (.archObjectCap a) b : SMonad Unit (Cap × Cap)) := by
  cases a <;> (simp only [finaliseCap, archFinaliseCap]; cases b <;> kte)

/-- **`InstKeeps`**, unconditional (the arch finalisers keep `TL`: `fl4Finalise_arch`). -/
theorem instKeepsU {L : Type} [HasIoAbs L] {aag : PASX L} (t : ObjRef) (ht : aag.objAbs t = aag.subject) : InstKeeps aag t :=
  instKeeps fl4Finalise_arch t ht

/-- **`TcbHooks.sched`**, unconditional: no `hA`. -/
theorem schedHookU {L : Type} [HasIoAbs L] {aag : PASX L} : SchedHook aag := schedHook' fl4Finalise_arch

end


end Fl4Proofs.P4
