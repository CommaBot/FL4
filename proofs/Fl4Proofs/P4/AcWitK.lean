/-
P4 (DESIGN.md §9), X2 gate (a) stage 2, x86: **the notification / link facts of `RestHooks` and `FinK''`, and `ArmEnv.domains`, are non-vacuously
satisfiable.** `σK`'s heap is the object list `objsK` alone: a notification `nK` that `tK` is bound to and waits on, an endpoint `eK` with a sender
`uK` queued, a scheduling context `sK` linked to `nK` and yielded from `wK`, and a CNode `cK` holding a notification, an SC and a Domain cap.
Satisfiability only, clause group by clause group: no invocation runs, and `FinK` is not claimed.
-/
import Fl4Proofs.P4.AcArmRestAll
import Fl4Proofs.P4.AcWitU

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

def nK : ObjRef := 0x900000#64
def tK : ObjRef := 0x901000#64
def eK : ObjRef := 0x902000#64
def uK : ObjRef := 0x903000#64
def sK : ObjRef := 0x904000#64
def wK : ObjRef := 0x905000#64
def cK : ObjRef := 0x906000#64

def ntfnK : Notification := { ntfnObj := .waitingNtfn [tK], ntfnBoundTcb := some tK, ntfnSc := some sK }
def tcbT : Tcb := { JBootQ.idleTcbV with tcbState := .blockedOnNotification nK, tcbBoundNotification := some nK, tcbSchedContext := none }
def tcbU : Tcb := { JBootQ.idleTcbV with tcbState := .blockedOnSend eK ⟨0, false, false, false⟩, tcbSchedContext := none }
def tcbW : Tcb := { JBootQ.idleTcbV with tcbState := .running, tcbYieldTo := some sK, tcbSchedContext := none }
def scK : SchedContext := { defaultSchedContext with scNtfn := some nK, scYieldFrom := some wK }

def csK : CnodeContents := fun l =>
  if l = [false, false] then some (.notificationCap nK 0 ∅) else if l = [false, true] then some (.schedContextCap sK 0)
  else if l = [true, false] then some .domainCap else if l.length = 2 then some .nullCap else none

def objsK : List (ObjRef × KernelObject) :=
  [(nK, .notification ntfnK), (tK, .tcb tcbT), (eK, .endpoint (.sendEP [uK])), (uK, .tcb tcbU), (sK, .schedContext scK 0),
   (wK, .tcb tcbW), (cK, .cnode 2 csK)]

def σK : State Unit := { (initASt : State Unit) with kheap := fun p => objsK.lookup p }

theorem σK_mem {p : ObjRef} {ko : KernelObject} (h : σK.kheap p = some ko) : (p, ko) ∈ objsK := by
  change objsK.lookup p = some ko at h
  revert h
  generalize objsK = l
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    intro h
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem σK_ntfnObj : σK.kheap nK = some (.notification ntfnK) := rfl
theorem σK_tT : σK.kheap tK = some (.tcb tcbT) := rfl

theorem σK_bs : BoundShape {nK} σK := fun n hn x t tc h ht hc => by
  rw [Set.mem_singleton_iff] at hn; subst hn
  cases σK_ntfnObj.symm.trans h
  cases ht
  cases σK_tT.symm.trans hc
  rfl

theorem σK_qb : NtfnQueueBlockedA {nK} σK := fun n x q hn h hq t ht => by
  rw [Set.mem_singleton_iff] at hn; subst hn
  cases σK_ntfnObj.symm.trans h
  cases hq
  rw [List.mem_singleton] at ht; subst ht
  exact ⟨tcbT, rfl, rfl⟩

theorem σK_bnd : ∀ t tc n, σK.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n → n ∈ ({nK} : Set ObjRef) := by
  intro t tc n h hb
  have m := σK_mem h
  simp [objsK] at m
  rcases m with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hb
  rfl

theorem σK_ntfn_triggers : nK ∈ ({nK} : Set ObjRef) ∧ σK.kheap nK = some (.notification ntfnK) ∧ ntfnK.ntfnObj = .waitingNtfn [tK] ∧
    ntfnK.ntfnBoundTcb = some tK ∧ σK.kheap tK = some (.tcb tcbT) ∧ tcbT.tcbBoundNotification = some nK :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem σK_tcb {t : ObjRef} {x : Tcb} (h : σK.kheap t = some (.tcb x)) :
    (t = tK ∧ x = tcbT) ∨ (t = uK ∧ x = tcbU) ∨ (t = wK ∧ x = tcbW) := by
  simpa [objsK] using σK_mem h

theorem σK_blkQ : BlkQ σK where
  ep t x e h hb := by
    rcases σK_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb
    exact ⟨_, rfl, List.mem_singleton.2 rfl⟩
  ntfn t x n h hb := by
    rcases σK_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb
    exact ⟨ntfnK, _, rfl, rfl, List.mem_singleton.2 rfl⟩

theorem σK_blk_triggers : σK.kheap uK = some (.tcb tcbU) ∧ epBlocked tcbU.tcbState = some eK ∧
    σK.kheap tK = some (.tcb tcbT) ∧ tcbT.tcbState = .blockedOnNotification nK := ⟨rfl, rfl, rfl, rfl⟩

theorem σK_sc {p : ObjRef} {y : SchedContext} {k : Nat} (h : σK.kheap p = some (.schedContext y k)) : p = sK ∧ y = scK ∧ k = 0 := by
  simpa [objsK] using σK_mem h

theorem σK_ntfn {p : ObjRef} {z : Notification} (h : σK.kheap p = some (.notification z)) : p = nK ∧ z = ntfnK := by
  simpa [objsK] using σK_mem h

theorem σK_cap {sl : CslotPtr} {c : Cap} (h : capsOfState σK sl = some c) : c = .nullCap ∨ csK sl.2 = some c := by
  unfold capsOfState at h
  cases e : σK.kheap sl.1 with
  | none => rw [e] at h; cases h
  | some ko =>
    rw [e] at h
    have m := σK_mem e
    simp [objsK] at m
    rcases m with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    all_goals simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, tcbT, tcbU, tcbW, JBootQ.idleTcbV] at h
    all_goals first | exact Or.inr h | (split_ifs at h <;> cases h <;> exact Or.inl rfl) | cases h

theorem σK_links : Links σK where
  scNtfn sc y k n h _ hn := by
    obtain ⟨rfl, rfl, -⟩ := σK_sc h
    cases hn
    exact ⟨ntfnK, rfl, rfl⟩
  ntfnSc p _ z sc y k h _ hs := by
    obtain ⟨rfl, -⟩ := σK_ntfn h
    obtain ⟨-, rfl, -⟩ := σK_sc hs
    rfl
  noIdleSc sc n := fun ⟨sl, _, h⟩ => by
    rcases σK_cap h with e | e
    · cases e
    · unfold csK at e
      split_ifs at e <;> cases e
      decide
  yl :=
    { yFwd := fun sc y k t h ht => by
        obtain ⟨rfl, rfl, -⟩ := σK_sc h
        cases ht
        exact ⟨tcbW, rfl, rfl⟩
      yBwd := fun t x sc h hy => by
        rcases σK_tcb h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hy
        exact ⟨scK, 0, rfl, rfl⟩ }

theorem csK_wf : wellFormedCnodeN 2 csK := by
  ext l
  by_cases h : l.length = 2
  · simp only [dom, csK, h, if_true, Set.mem_setOf_eq]
    split_ifs <;> simp
  · have n : ∀ m : List Bool, m.length = 2 → l ≠ m := fun m hm e => h (e ▸ hm)
    simp [dom, csK, h, n [false, false] rfl, n [false, true] rfl, n [true, false] rfl]

theorem σK_links_triggers : HolderOkA σK cK ∧ NamedNtfn σK nK ∧ Avail σK (.schedContextCap sK 0) ∧
    σK.kheap sK = some (.schedContext scK 0) ∧ sK ≠ idleScPtr ∧ scK.scNtfn = some nK ∧ ntfnK.ntfnSc = some sK ∧
    scK.scYieldFrom = some wK ∧ σK.kheap wK = some (.tcb tcbW) ∧ tcbW.tcbYieldTo = some sK := by
  have hh : HolderOkA σK cK := Or.inr ⟨2, csK, rfl, csK_wf⟩
  exact ⟨hh, ⟨0, ∅, (cK, [false, false]), hh, rfl⟩, ⟨(cK, [false, true]), hh, rfl⟩, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `ArmEnv.domains`: a subject that holds the Domain cap and may change domains -/

def witAagD : PASX Unit := { witAagU with mayChangeDomains := True }

theorem witAagD_wf : witAagD.PolicyWf := by
  unfold PAS.PolicyWf
  simp [witAagD, witAagU]

theorem σK_refinedD : PasRefined witAagD σK :=
  { witAagU_refined σK with
    wf := witAagD_wf, objs := fun _ _ _ _ => Set.mem_univ _, asids := fun _ _ _ _ => Set.mem_univ _
    irqs := fun _ _ _ _ => Set.mem_univ _, io := fun _ _ _ _ => Set.mem_univ _ }

theorem σK_armEnv : ArmEnv witAagD σK := ⟨trivial, fun _ _ _ => trivial⟩

theorem σK_domains_triggers : capsOfState σK (cK, [true, false]) = some .domainCap ∧ witAagD.objAbs cK = witAagD.subject ∧
    witAagD.mayChangeDomains := ⟨rfl, rfl, trivial⟩

end

end Fl4Proofs.P4
