/-
P4 (DESIGN.md §9), X2 gate (a) stage 1, x86: **the VSpace facts of `ArchEnvA` (`hv`, `hal`, `hra`, `hinj`) hold together on a state with VSpace objects.**
`σV` is S2f's `σU` with an ASID table naming one pool, the pool naming a PML4 with a PDPT / PD / page-table chain under it, a second set of
empty tables, and a CNode `cV` holding every kind of arch cap `VsCapsA` speaks of, mapped and unmapped. Satisfiability only: no invocation runs.
That each clause's trigger is present in `σV` (the caps in `cV`'s slots, the chain reached from the table) is by construction of `capsV` / `objsV`;
no theorem here states it.
-/
import Fl4Proofs.P4.AcWitA

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def vP : ObjRef := ptrFromPAddr 0x800000#64
def vR : ObjRef := ptrFromPAddr 0x801000#64
def v3 : ObjRef := ptrFromPAddr 0x802000#64
def v2 : ObjRef := ptrFromPAddr 0x803000#64
def v1 : ObjRef := ptrFromPAddr 0x804000#64
def vR0 : ObjRef := ptrFromPAddr 0x805000#64
def v30 : ObjRef := ptrFromPAddr 0x806000#64
def v20 : ObjRef := ptrFromPAddr 0x807000#64
def v10 : ObjRef := ptrFromPAddr 0x808000#64
def cV : ObjRef := ptrFromPAddr 0x809000#64

def only0 {α : Type} (d x : α) : BitVec 9 → α := fun i => if i = 0 then x else d

def capsV : List ArchCap :=
  [.asidPoolCap vP 0, .pml4Cap vR0 none, .pml4Cap vR (some 1),
   .pageCap false 0x600000#64 ∅ .vmVSpaceMap .x64SmallPage (some (1, 0)), .pageCap false 0xA00000#64 ∅ .vmNoMap .x64LargePage none,
   .pageTableCap v10 none, .pageTableCap v1 (some (1, 0)), .pageDirectoryCap v20 none, .pageDirectoryCap v2 (some (1, 0)),
   .pdPointerTableCap v30 none, .pdPointerTableCap v3 (some (1, 0))]

def idxV (l : List Bool) : Nat := l.foldl (fun n b => 2 * n + b.toNat) 0

def csV : CnodeContents := fun l =>
  if l.length = 4 then some ((capsV[idxV l]?.map Cap.archObjectCap).getD .nullCap) else none

def objsV : List (ObjRef × KernelObject) :=
  [(vP, .archObj (.asidPool (only0 none (some vR)))),
   (vR, .archObj (.pageMapL4 (only0 .invalidPML4E (.pdPointerTablePML4E 0x802000#64 ∅ ∅)))),
   (v3, .archObj (.pdPointerTable (only0 .invalidPDPTE (.pageDirectoryPDPTE 0x803000#64 ∅ ∅)))),
   (v2, .archObj (.pageDirectory (only0 .invalidPDE (.pageTablePDE 0x804000#64 ∅ ∅)))),
   (v1, .archObj (.pageTable fun _ => .invalidPTE)), (vR0, .archObj (.pageMapL4 fun _ => .invalidPML4E)),
   (v30, .archObj (.pdPointerTable fun _ => .invalidPDPTE)), (v20, .archObj (.pageDirectory fun _ => .invalidPDE)),
   (v10, .archObj (.pageTable fun _ => .invalidPTE)), (cV, .cnode 4 csV)]

def σV : State Unit :=
  { σU with
    kheap := fun p => (objsV.lookup p).or (σU.kheap p)
    archState := { σU.archState with x64AsidTable := fun hi => if hi = 0 then some vP else none } }

theorem σV_obj {p : ObjRef} {ko : KernelObject} (h : (p, ko) ∈ objsV) : σV.kheap p = some ko := by
  have e : objsV.lookup p = some ko := by
    simp only [objsV, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  simp [σV, e]

theorem csV_wf : wellFormedCnodeN 4 csV := by
  ext l
  by_cases h : l.length = 4 <;> simp [dom, csV, h]

theorem σV_tab {hi : AsidHighIndex} {p : ObjRef} (h : σV.archState.x64AsidTable hi = some p) : hi = 0 ∧ p = vP := by
  change (if hi = 0 then some vP else none) = some p at h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem σV_asidTabInj : AsidTabInj σV := fun _ _ _ h h' => (σV_tab h).1.trans (σV_tab h').1.symm

theorem σV_pool {r : ObjRef} {ko : KernelObject} (h : σV.kheap vP = some ko) (he : PoolEnt ko r) : r = vR := by
  rw [σV_obj (ko := .archObj (.asidPool (only0 none (some vR)))) (by simp [objsV])] at h
  cases h
  obtain ⟨lo, h⟩ := he
  unfold only0 at h
  split at h
  · simp [nativeAsidRoot] at h; exact h.2.symm
  · cases h

/-- What is reached from the ASID table: the pool and the chain under it. -/
theorem σV_reach {q : ObjRef} (h : VsReach σV q) : q = vP ∨ q = vR ∨ q = v3 ∨ q = v2 ∨ q = v1 := by
  induction h with
  | pool _ _ _ ht _ => exact Or.inl (σV_tab ht).2
  | root pl r ko _ hk he ih =>
    rcases ih with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (σV_pool hk he))
    all_goals
      cases hk; exact he.elim
  | child q p ko _ hk ht ih =>
    rcases ih with rfl | rfl | rfl | rfl | rfl <;> cases hk
    · exact ht.elim
    · obtain ⟨i, t, _, _, _, hf, rfl⟩ := ht
      unfold only0 at hf; split at hf <;> cases hf
      exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨i, t, _, _, hf, rfl⟩ := ht
      unfold only0 at hf; split at hf <;> cases hf
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨i, t, _, _, hf, rfl⟩ := ht
      unfold only0 at hf; split at hf <;> cases hf
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact ht.elim

theorem σV_rootAligned : RootAlignedA σV := fun _ pl ko r ht hk he => by
  rw [(σV_tab ht).2] at hk
  rw [σV_pool hk he]
  unfold isAligned
  decide

theorem σV_vsAligned : VsAligned σV := fun q ko p hr hk ht => by
  have h := σV_reach (VsReach.child q p ko hr hk ht)
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem σV_arch {sl : CslotPtr} {c : ArchCap} (h : capsOfState σV sl = some (.archObjectCap c)) : c ∈ capsV ∨ c = pgU := by
  obtain ⟨o, l⟩ := sl
  unfold capsOfState at h
  by_cases ho : o = cV
  · subst ho
    rw [σV_obj (ko := .cnode 4 csV) (by simp [objsV])] at h
    simp only [Fl4Spec.capOf, csV] at h
    split_ifs at h
    cases e : capsV[idxV l]? <;> simp [e] at h
    exact Or.inl (h ▸ List.mem_of_getElem? e)
  · have hk : σV.kheap o = σU.kheap o ∨ ∃ a, σV.kheap o = some (.archObj a) := by
      simp only [σV, objsV, List.lookup_cons, List.lookup_nil]
      repeat' split
      all_goals simp_all
    refine Or.inr (σU_arch (sl := (o, l)) ?_)
    unfold capsOfState
    rcases hk with e | ⟨a, e⟩ <;> rw [e] at h
    · exact h
    · simp [Fl4Spec.capOf] at h

theorem σV_vsCaps : VsCapsA σV where
  pool _ p b _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    obtain ⟨rfl, rfl⟩ := k
    exact ⟨by decide, _, rfl⟩
  pml4 _ r m _ h hm := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
    exact ⟨_, rfl, fun _ _ => rfl⟩
  page _ dev b R mt sz asid v _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    obtain ⟨-, -, -, -, -, -, rfl⟩ := k
    unfold UserPml4; decide
  pageLarge _ dev b R mt md _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    obtain ⟨-, rfl, -⟩ := k
    decide
  pt _ p m _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, fun e => ?_, fun a v e => ?_⟩ <;> cases e
    · exact ⟨_, rfl, fun _ => rfl⟩
    · unfold UserPml4; decide
  pd _ p m _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, fun e => ?_, fun a v e => ?_⟩ <;> cases e
    · exact ⟨_, rfl, fun _ => rfl⟩
    · unfold UserPml4; decide
  pdpt _ p m _ h := by
    rcases σV_arch h with k | k <;> simp [capsV, pgU] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨by decide, by decide, fun e => ?_, fun a v e => ?_⟩ <;> cases e
    · exact ⟨_, rfl, fun _ => rfl⟩
    · unfold UserPml4; decide

end

end Fl4Proofs.P4
