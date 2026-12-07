/-
P4 (DESIGN.md §9), S2f-follow (`TcbScL`), AArch64: **the install of a TCB cap keeps `TL`** (`instKeeps`): `fl4CapDelete` keeps
`K ∧ TL` for any `K` the finaliser arms keep (`FinOk.andTL`, `finStable_tl`: the cap writes and the preemption point keep `TL`;
`FinK''` is not touched), then `capInsert` keeps `TL`. So `TcbHooks.sched` is the **unconditional** `schedHook`: `InstKeeps` has
guards (`PasRefined`, `FinK''`, `TL` at the start).
Premise (named, S4 [W]): `ArchTL`, the arch finalisers keep `TL` (as `ArchFinOk` for `K`). New module.
-/
import Fl4ProofsA64.P4.AcTcbScLFin

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

instance (c1 : Cap) (s1 : CslotPtr) (c2 : Cap) (s2 : CslotPtr) : IsKT (capSwap c1 s1 c2 s2 : SMonad Unit Unit) := by
  unfold capSwap; kts
instance (s1 s2 : CslotPtr) : IsKT (capSwapForDelete s1 s2 : SMonad Unit Unit) := by unfold capSwapForDelete; kts
instance (f : Cdt → Cdt) : IsKT (updateCdt f : SMonad Unit Unit) := by unfold updateCdt; kts
instance (a b : Cap) (sl : ObjRef × List Bool) : IsKT (setUntypedCapAsFull a b sl : SMonad Unit Unit) := by
  unfold setUntypedCapAsFull; kts
instance (c : Cap) (a b : CslotPtr) : IsKT (capInsert c a b : SMonad Unit Unit) := by unfold capInsert; kts

/-- The cap writes of `recDel` and its preemption points keep `K ∧ TL`. -/
theorem finStable_tl {K : State Unit → Prop} (hS : FinStable aag K) : FinStable aag (fun σ => K σ ∧ TL σ) where
  setCap σ c slot x hp h hz ho hx := ⟨hS.setCap σ c slot x hp h.1 hz ho hx, (inferInstance : IsKT (setCap c slot)).kt σ x hx h.2⟩
  empty σ slot cl x hp h ho hx := ⟨hS.empty σ slot cl x hp h.1 ho hx, (inferInstance : IsKT (emptySlot slot cl)).kt σ x hx h.2⟩
  swap σ s1 s2 x hp h h1 h2 hx :=
    ⟨hS.swap σ s1 s2 x hp h.1 h1 h2 hx, (inferInstance : IsKT (capSwapForDelete s1 s2)).kt σ x hx h.2⟩
  preempt σ y h hy := ⟨hS.preempt σ y h.1 hy, h.2.of_SK (SK.of_kheap (preemptionPoint_khe σ y hy).1)⟩

/-- The finaliser keeps `K ∧ TL`. -/
theorem FinOk.andTL {K : State Unit → Prop} (hF : FinOk aag K fl4FinaliseCap)
    (hT : ∀ cap b, IsKT (fl4FinaliseCap cap b : SMonad Unit (Cap × Cap))) :
    FinOk aag (fun σ => K σ ∧ TL σ) fl4FinaliseCap :=
  fun cap σ slot hp hk hh hc ho x hx =>
    let r := hF cap σ slot hp hk.1 hh hc ho x hx
    ⟨r.1, r.2.1, ⟨r.2.2.1, (hT cap _).kt σ x hx hk.2⟩, r.2.2.2⟩

theorem fl4CapDelete_tl {K : State Unit → Prop} (hF : FinOk aag K fl4FinaliseCap) (hS : FinStable aag K)
    (hT : ∀ cap b, IsKT (fl4FinaliseCap cap b : SMonad Unit (Cap × Cap))) {slot : CslotPtr} {σ : State Unit}
    (hp : PasRefined aag σ) (hk : K σ) (htl : TL σ) (hown : aag.objAbs slot.1 = aag.subject)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (fl4CapDelete slot σ).1) : TL y.2 :=
  (capDelete_fin (hF.andTL hT) (finStable_tl hS) hp ⟨hk, htl⟩ hown (by rw [Fl4ProofsA64.P3.capDeleteGA_fl4]; exact hy)).2.2.2

/-- **`fl4InstallTcbCap` keeps `TL`.** -/
theorem fl4InstallTcbCap_tl {K : State Unit → Prop} (hF : FinOk aag K fl4FinaliseCap) (hS : FinStable aag K)
    (hT : ∀ cap b, IsKT (fl4FinaliseCap cap b : SMonad Unit (Cap × Cap))) {target : ObjRef} {slot : CslotPtr} {n : Nat}
    {o : Option (Cap × CslotPtr)} {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ) (htl : TL σ)
    (hown : aag.objAbs target = aag.subject) {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((fl4InstallTcbCap target slot n o : PMonad Unit Unit) σ).1) : TL y.2 := by
  unfold fl4InstallTcbCap at hy
  cases o with
  | none => rw [returnOkE_mem hy]; exact htl
  | some p =>
    obtain ⟨newCap, src⟩ := p
    rcases bindE_mem hy with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
    · have F := fl4CapDelete_tl hF hS hT hp hk htl (slot := (target, tcbCnodeIndex n)) hown h1
      by_cases hn : newCap = .nullCap
      · unfold NonDetE.unlessE at h2
        rw [if_pos hn] at h2
        have e : y = (Except.ok (), s') := h2
        rw [e]; exact F
      · unfold NonDetE.unlessE at h2
        rw [if_neg hn] at h2
        obtain ⟨a2, s2, ha2, hy2⟩ := liftE_mem h2
        subst hy2
        exact IsKT.kt (self := by kts) s' (a2, s2) ha2 F
    · subst h2
      exact fl4CapDelete_tl hF hS hT hp hk htl (slot := (target, tcbCnodeIndex n)) hown h1

/-- **`InstKeeps`**: the install keeps `TcbScLink t`, given the arch finalisers keep `TL` (`ArchTL` **[W]**, S4). -/
theorem instKeeps
    (hA : ∀ a b, (∀ v, a ≠ .vcpuCap v) → IsKT (fl4FinaliseCap (.archObjectCap a) b : SMonad Unit (Cap × Cap))) (t : ObjRef)
    (ht : aag.objAbs t = aag.subject) : InstKeeps aag t := fun hr ha σ1 slot n o y hp hk htl hy a _ =>
  (fl4InstallTcbCap_tl (fl4FinaliseCap_finOk hr ha) (finStable_k'' aag) (fl4Finalise_kt hA) hp hk htl ht hy) t

/-- **`TcbHooks.sched`**, unconditional but for `ArchTL`. -/
theorem schedHook'
    (hA : ∀ a b, (∀ v, a ≠ .vcpuCap v) → IsKT (fl4FinaliseCap (.archObjectCap a) b : SMonad Unit (Cap × Cap))) :
    SchedHook aag :=
  schedHook (fun t ht => instKeeps hA t ht)

end

end Fl4ProofsA64.P4
