/-
P4 (DESIGN.md §9), S4a, x86: **`[W] ArchFinOk` discharged** (`archFinOk`): the arms of every arch cap but the VCPU cap, from the ASID ops
(`deleteAsid`, `deleteAsidPool`, `AcVsDel`) and the four unmaps (`AcVsOps`), each keeping `Integrity`, `PasRefined` and `K = FinK` (`PIVS`,
`FinK.keep`). The I/O port arm (`freeIoportRange` is `postCapDeletion`'s) writes nothing and hands `CleanupOk` the cap's ports.

Premises (`ArchFinHyp`, bundled): the table alignment (`VsAligned`) and the user-half address of a mapped cap (`VaBound`) are `FinK` fields,
not premises (the former `va` premise is machine-checked false: `old_va_false`, `AcVsFinCex`). The one premise is `[S]` `AsidTagClass aag`, a
condition on the policy alone; with `PasRefined` of the held PML4 / EPT-root cap it gives the subject's `control` over the pool entry that cap's
`deleteAsid` clears (`ArchFinHyp.ctl`).
-/
import Fl4Proofs.P4.AcVsOps
import Fl4Proofs.P4.AcFinKpp

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem MappedAt.asid : ∀ {c a v}, MappedAt c a v → a ∈ acapAsid c
  | .pdPointerTableCap _ (some (a0, v0)), _, _, ⟨rfl, rfl⟩ => ⟨v0, rfl⟩
  | .pageDirectoryCap _ (some (a0, v0)), _, _, ⟨rfl, rfl⟩ => ⟨v0, rfl⟩
  | .pageTableCap _ (some (a0, v0)), _, _, ⟨rfl, rfl⟩ => ⟨v0, rfl⟩
  | .pageCap _ _ _ _ _ (some (a0, v0)), _, _, ⟨rfl, rfl⟩ => ⟨v0, rfl⟩

/-- **`AsidTagClass`** ([S], VT-x out of scope; a well-formedness of the policy, not a `[J]`): an object's label does not depend on the guest tag bit of an
ASID-pool entry. `deleteAsid` clears an entry `e` with `asidEntryRoot e` the root of the held cap, native (`e` = the root) or guest-tagged (root + 1).
P3 does not give that entries are untagged: `EptCore.NoGuestTag` is only a hypothesis of the boot constructions, and no record or `ScopeE8` keeps it. -/
def AsidTagClass (aag : PASX L) : Prop := ∀ e, aag.objAbs e = aag.objAbs (asidEntryRoot e)

/-- The premises of `archFinOk` (module docstring). -/
structure ArchFinHyp (aag : PASX L) : Prop where
  tag : AsidTagClass aag

theorem ArchFinHyp.ctl (H : ArchFinHyp aag) (σ : State Unit) (slot : CslotPtr) (p : ObjRef) (a : Asid) (_ : FinK σ) (hp : PasRefined aag σ)
    (hc : capsOfState σ slot = some (.archObjectCap (.pml4Cap p (some a))) ∨
      ∃ lv d, capsOfState σ slot = some (.archObjectCap (.eptCap p lv (some (a, d)))))
    (ho : aag.objAbs slot.1 = aag.subject) (e : ObjRef) (he : asidEntryRoot e = p) : aag.hasAuthTo {aag.subject} .control e := by
  have key : (aag.objAbs slot.1, Auth.control, aag.objAbs p) ∈ aag.policy := by
    rcases hc with h | ⟨lv, d, h⟩ <;> exact hp.objs _ _ _ (.caps slot _ p .control h rfl rfl)
  refine ⟨aag.subject, rfl, ?_⟩
  rw [H.tag e, he, ← ho]
  exact key

/-- A cap the subject holds with ASID `a` gives the subject control of `a`'s label. -/
theorem asid_subject {σ : State Unit} (hp : PasRefined aag σ) {sl : CslotPtr} {c : ArchCap} {a : Asid}
    (hc : capsOfState σ sl = some (.archObjectCap c)) (ho : aag.objAbs sl.1 = aag.subject) (ha : a ∈ acapAsid c) :
    aag.asidAbs a = aag.subject := by
  have := hp.asids _ _ _ (StateAsidsToPolicy.asid sl c a hc ha)
  rw [ho] at this
  exact (hp.wf.1 _ this).symm

/-- An arm that runs one op and returns the null caps. -/
theorem op_core {σ : State Unit} {m : SMonad Unit Unit} {x : (Cap × Cap) × State Unit}
    (hx : x ∈ ((m >>= fun _ => (return (Cap.nullCap, Cap.nullCap) : SMonad Unit (Cap × Cap))) σ).1)
    (hm : ∀ y ∈ (m σ).1, PIVS aag σ y.2) : x.1 = (.nullCap, .nullCap) ∧ PIVS aag σ x.2 := by
  obtain ⟨y, hy, h2⟩ := bind_mem hx
  rw [pure_mem h2]
  exact ⟨rfl, hm y hy⟩

theorem archFin_arm [VsMachP] (H : ArchFinHyp aag) {K : State Unit → Prop} (hKk : ∀ σ, K σ → FinK σ)
    (hKv : ∀ σ σ' : State Unit, K σ → VsKS σ σ' → K σ') (a : ArchCap) (hv : ∀ v, a ≠ .vcpuCap v) :
    FinArm aag K finaliseCap (.archObjectCap a) := by
  intro σ slot hp hkK hh hc ho x hx
  have hk := hKk σ hkK
  have hal := hk.vsAligned
  have hva : ∀ c a v, capsOfState σ slot = some (.archObjectCap c) → MappedAt c a v →
      UserPml4 (ucast 9 (getPml4Index v)) := fun c a v hc' m => hk.capVa _ ⟨slot, hh, hc'⟩ c a v rfl m
  have hra := hk.rootAligned
  have hx' : x ∈ (archFinaliseCap a (decide (isFinalCap' (.archObjectCap a) σ)) σ).1 := hx
  generalize decide (isFinalCap' (.archObjectCap a) σ) = fin at hx'
  have core : (x.1 = (.nullCap, .nullCap) ∧ PIVS aag σ x.2) ∨
      ∃ f l o, a = .ioPortCap f l o ∧ x = ((.nullCap, .archObjectCap (.ioPortCap f l o)), σ) := by
    have dflt : x = ((.nullCap, .nullCap), σ) → (x.1 = (.nullCap, .nullCap) ∧ PIVS aag σ x.2) ∨
        ∃ f l o, a = .ioPortCap f l o ∧ x = ((.nullCap, .archObjectCap (.ioPortCap f l o)), σ) := fun e =>
      Or.inl ⟨by rw [e], by rw [e]; exact PIVS.refl hp⟩
    unfold archFinaliseCap at hx'
    revert hc hv
    split at hx'
    · rename_i ptr b
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => deleteAsidPool_piv b ptr (fun a' ha0 hh =>
        Set.mem_singleton_iff.2 (asid_subject hp hc ho (a := a') ⟨hh, ha0⟩)) hp hy)
    · rename_i ptr a0
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => deleteAsid_piv a0 ptr
        (H.ctl σ slot ptr a0 hk hp (Or.inl hc) ho) hp hy)
    · rename_i ptr a0 v0
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => unmapPdpt_piv hp hra (asid_subject hp hc ho (a := a0) (MappedAt.asid ⟨rfl, rfl⟩))
        (hva _ a0 v0 hc ⟨rfl, rfl⟩) hy)
    · rename_i ptr a0 v0
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => unmapPd_piv hp hal hra (asid_subject hp hc ho (a := a0) (MappedAt.asid ⟨rfl, rfl⟩))
        (hva _ a0 v0 hc ⟨rfl, rfl⟩) hy)
    · rename_i ptr a0 v0
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => unmapPageTable_piv hp hal hra (asid_subject hp hc ho (a := a0) (MappedAt.asid ⟨rfl, rfl⟩))
        (hva _ a0 v0 hc ⟨rfl, rfl⟩) hy)
    · rename_i d ptr r mt sz a0 v0
      intro _ hc
      exact Or.inl (op_core hx' fun y hy => unmapPage_piv hp hal hra (asid_subject hp hc ho (a := a0) (MappedAt.asid ⟨rfl, rfl⟩))
        (hva _ a0 v0 hc ⟨rfl, rfl⟩) hy)
    · rename_i f l o
      intro _ _
      exact Or.inr ⟨f, l, o, rfl, pure_mem hx'⟩
    · rename_i ptr lv a0 d
      intro _ hc
      refine Or.inl (op_core hx' fun y hy => ?_)
      unfold NonDet.when at hy
      by_cases h0 : lv = 0
      · rw [if_pos h0] at hy
        exact deleteAsid_piv a0 ptr (H.ctl σ slot ptr a0 hk hp (Or.inr ⟨lv, d, hc⟩) ho) hp hy
      · rw [if_neg h0] at hy
        rw [pure_mem hy]; exact PIVS.refl hp
    · intro _ _
      exact dflt (pure_mem hx')
  rcases core with ⟨e1, P⟩ | ⟨f, l, o, rfl, e⟩
  · refine ⟨P.1, P.2, hKv σ _ hkK P.3, ?_, ?_, ?_⟩ <;> rw [e1]
    · exact Or.inl rfl
    · exact CapPolicyOk.nullCap _ _
    · exact CleanupOk.null
  · subst e
    refine ⟨Integrity.refl aag σ, hp, hkK, Or.inl rfl, CapPolicyOk.nullCap _ _, ⟨fun i h => (by cases h), ?_⟩⟩
    rintro f' l' o' q h hfq hql
    cases h
    exact ⟨aag.subject, rfl, by
      have := hp.io _ _ _ (StateIoToPolicy.port slot f l o q hc hfq hql)
      rwa [ho] at this⟩

/-- A VSpace step keeps the blocked-queue and link facts: they read only non-VSpace objects. -/
theorem VsKS.brl {σ σ' : State Unit} (h : VsKS σ σ') : BRL σ σ' := by
  have e : ∀ q ko, ¬ IsVsObj ko → (σ'.kheap q = some ko ↔ σ.kheap q = some ko) := h.2.2.2
  have t : ∀ q x, σ'.kheap q = some (.tcb x) ↔ σ.kheap q = some (.tcb x) := fun q x => e q _ (by simp [IsVsObj])
  have p : ∀ q y, σ'.kheap q = some (.endpoint y) ↔ σ.kheap q = some (.endpoint y) := fun q y => e q _ (by simp [IsVsObj])
  have n : ∀ q y, σ'.kheap q = some (.notification y) ↔ σ.kheap q = some (.notification y) := fun q y =>
    e q _ (by simp [IsVsObj])
  have s : ∀ q y k, σ'.kheap q = some (.schedContext y k) ↔ σ.kheap q = some (.schedContext y k) := fun q y k =>
    e q _ (by simp [IsVsObj])
  have c : ∀ q r cs, σ'.kheap q = some (.cnode r cs) ↔ σ.kheap q = some (.cnode r cs) := fun q r cs =>
    e q _ (by simp [IsVsObj])
  exact
    { tcb := fun q x hx => ⟨x, (t q x).1 hx, rfl⟩
      ep := fun q y hy => ⟨y, (p q y).2 hy, rfl⟩
      ntfn := fun q y _ hy hw => ⟨y, (n q y).2 hy, hw⟩
      sc := fun q y k hy => ⟨y, k, (s q y k).1 hy, rfl⟩
      scF := fun q y k hy => ⟨y, k, (s q y k).2 hy, rfl⟩
      nt := fun q y hy => ⟨y, (n q y).1 hy, rfl⟩
      ntF := fun q y hy => ⟨y, (n q y).2 hy, rfl⟩
      scY := fun q y k hy => ⟨y, k, (s q y k).1 hy, rfl⟩
      scYF := fun q y k hy => ⟨y, k, (s q y k).2 hy, rfl⟩
      tcY := fun q x hx => ⟨x, (t q x).1 hx, rfl⟩
      tcYF := fun q x hx => ⟨x, (t q x).2 hx, rfl⟩
      cap := fun cp _ av => by
        obtain ⟨sl, hh, hc⟩ := av
        refine ⟨sl, ?_, by rw [← h.2.2.1 sl]; exact hc⟩
        rcases hh with ⟨x, hx⟩ | ⟨r, cs, hx, hw⟩
        · exact Or.inl ⟨x, (t _ x).1 hx⟩
        · exact Or.inr ⟨r, cs, (c _ r cs).1 hx, hw⟩ }

/-- **`[W] ArchFinOk`, discharged** for `K = FinK`. -/
theorem archFinOk [VsMachP] (H : ArchFinHyp aag) : ArchFinOk aag FinK :=
  ⟨fun a hv => archFin_arm H (fun _ h => h) (fun _ _ hk s => hk.keep s.1 s.2.1) a hv⟩

/-- **`[W] ArchFinOk`, discharged** for `K = FinK''`, the loop invariant of the entry assembly. -/
theorem archFinOk'' [VsMachP] (H : ArchFinHyp aag) : ArchFinOk aag FinK'' :=
  ⟨fun a hv => archFin_arm H (fun _ h => h.k)
    (fun _ _ hk s => ⟨⟨hk.k.keep s.1 s.2.1, hk.blk.of_BR s.brl.toBR⟩, hk.links.of_BRL s.brl⟩) a hv⟩

end

end Fl4Proofs.P4
