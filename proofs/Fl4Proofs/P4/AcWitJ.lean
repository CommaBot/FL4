/-
P4 (DESIGN.md §9), X2 gate (a), x86: **the joint witness**: one state for the bundles of the generic syscall bodies
(`ArmEnv`, `ArmFacts`, `RestHooks`, `ArchEnvA`), policy `witAagS`. `σJ a`'s heap is the object list `objsJ a` alone: the root thread of `σw` (with its
`tcbArch` free) and its SC, the idle thread and SC, the notification / endpoint / reply objects of `AcWitK`, the page tables of `AcWitVs` with its ASID
table, and CNodes holding a notification, SC, untyped, endpoint, reply and the arch caps. No Domain cap: `witAagS` may not change domains, so
`ArmEnv.domains` is vacuous here (`σK_armEnv` shows it non-vacuously). Satisfiability only: no invocation runs.
-/
import Fl4Proofs.P4.AcWitK
import Fl4Proofs.P4.AcWitVs
import Fl4Proofs.P4.AcWitSys

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

def cJ : ObjRef := 0x90a000#64
def pJ : ObjRef := 0x90b000#64

def rootJ (a : ArchTcb) : Tcb := { rootTcbV with tcbCtable := .cnodeCap cJ 2 [], tcbArch := a }

def csJ : CnodeContents := fun l =>
  if l = [false, false] then some (.notificationCap nK 0 ∅) else if l = [false, true] then some (.schedContextCap sK 0)
  else if l = [true, false] then some (.untypedCap false pJ 12 0) else if l.length = 2 then some .nullCap else none

def objsJ (a : ArchTcb) : List (ObjRef × KernelObject) :=
  [(rT.bv, .tcb (rootJ a)), (rS.bv, .schedContext rootScV 0), (idleThreadPtr, .tcb idleTcbV), (idleScPtr, .schedContext idleScV 0),
   (nK, .notification ntfnK), (tK, .tcb tcbT), (eK, .endpoint (.sendEP [uK])), (uK, .tcb tcbU), (sK, .schedContext scK 0),
   (wK, .tcb tcbW), (rK, .reply { replyTcb := some vK, replySc := none }), (vK, .tcb tcbV), (cJ, .cnode 2 csJ), (dK, .cnode 1 csD)] ++ objsV

def σJ (a : ArchTcb) : State Unit :=
  { σw with kheap := fun p => (objsJ a).lookup p, archState := { σw.archState with x64AsidTable := σV.archState.x64AsidTable } }

theorem lookup_mem {p : ObjRef} {ko : KernelObject} {l : List (ObjRef × KernelObject)} (h : l.lookup p = some ko) : (p, ko) ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem σJ_tcb {a : ArchTcb} {t : ObjRef} {x : Tcb} (h : (σJ a).kheap t = some (.tcb x)) :
    (t = rT.bv ∧ x = rootJ a) ∨ (t = idleThreadPtr ∧ x = idleTcbV) ∨ (t = tK ∧ x = tcbT) ∨ (t = uK ∧ x = tcbU) ∨
      (t = wK ∧ x = tcbW) ∨ (t = vK ∧ x = tcbV) := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_sc {a : ArchTcb} {p : ObjRef} {y : SchedContext} {k : Nat} (h : (σJ a).kheap p = some (.schedContext y k)) :
    (p = rS.bv ∧ y = rootScV ∧ k = 0) ∨ (p = idleScPtr ∧ y = idleScV ∧ k = 0) ∨ (p = sK ∧ y = scK ∧ k = 0) := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_ntfn {a : ArchTcb} {p : ObjRef} {z : Notification} (h : (σJ a).kheap p = some (.notification z)) : p = nK ∧ z = ntfnK := by
  simpa [objsJ, objsV] using lookup_mem h

theorem σJ_cap {a : ArchTcb} {sl : CslotPtr} {c : Cap} (h : capsOfState (σJ a) sl = some c) :
    c = .nullCap ∨ c = .cnodeCap cJ 2 [] ∨ c = .notificationCap nK 0 ∅ ∨ c = .schedContextCap sK 0 ∨ c = .untypedCap false pJ 12 0 ∨
      c = .endpointCap eK 0 ∅ ∨ c = .replyCap rK ∅ ∨ ∃ ac ∈ capsV, c = .archObjectCap ac := by
  unfold capsOfState at h
  cases e : (σJ a).kheap sl.1 with
  | none => rw [e] at h; cases h
  | some ko =>
    rw [e] at h
    have m := lookup_mem e
    simp only [objsJ, objsV, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    repeat' (rcases (m : _ ∨ _) with m | m)
    all_goals obtain ⟨-, rfl⟩ := m
    all_goals simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, rootJ, rootTcbV, idleTcbV, JBootQ.idleTcbV, tcbT, tcbU, tcbW,
      tcbV, csJ, csD, csV] at h
    all_goals (try split_ifs at h)
    all_goals (try (cases h <;> simp <;> done))
    cases e' : capsV[idxV sl.2]? <;> simp [e'] at h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.mem_of_getElem? e', rfl⟩))))))

end

end Fl4Proofs.P4
