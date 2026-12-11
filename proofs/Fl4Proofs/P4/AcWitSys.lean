/-
P4 (DESIGN.md §9), X2 W9 gate closure, x86: **the `FAULT_IP`-first entries' integrity is not vacuous** (`sys`, `unk`, `trap`).
State: `σwA c a` = the root-thread witness `σw` after the entry's own `FAULT_IP` write, i.e. `σw` with the root TCB's `tcbArch` replaced (`khA c a`).
The write is the first step of these entries (`fl4SyscallFaultIP`), so every premise is discharged at that family of states, not at `σw`:
`NR` (P3's three boot facts through `khA_cases`), `Unb` (no TCB bound to a notification), `BudgetSuff` (after the timestamp, from `WClockX`),
`IpcInvA`, `VfhSpecA` (the heap proofs of `AcWitFault`, with the root TCB's arch free), `SigInv witAagS ∅` (from `Unb`; no notification).
Policy `witAagS` of `AcWitFault`. Entries: `sys n .sysYield` (`handleYield` is a charge-frame step, keeps `Unb`), `unk n` (`unknownSyscall`: the
fault of the current thread, whose fault-handler slot is null, so it only sets the thread inactive), `trap v` (same, `unknownSyscall`/`userLevelFault`).
Named premise: `OpaqueWX` (`FpuBankP` is an instance derived from `X86HwP`).
**Limit:** as `AcWitFault`: `σw` has no endpoint, notification, untyped or arch object, and the policy gives every object to the subject. The syscall
witnessed is `Yield`; the other ten syscalls are not run on this state (they need a state holding the caps they decode).
-/
import Fl4Proofs.P4.AcWitFault
import Fl4Proofs.P4.AcEntryUnk
import Fl4Proofs.P4.AcEntryRecv

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P3.VirtR7eK Fl4Proofs.P3.VirtScope8

noncomputable section

/-! ## The states: `σw` with the root TCB's arch changed -/

/-- The witness heap with the root TCB's `tcbArch` replaced. -/
def khA (c : Cap) (a : ArchTcb) : KHeap := Function.update kh1 rT.bv (some (.tcb { rootTcbV with tcbCtable := c, tcbArch := a }))

def σwA (c : Cap) (a : ArchTcb) : State Unit := { σw with kheap := khA c a }

theorem khA_cases {c : Cap} {a : ArchTcb} {p : ObjRef} {o : KernelObject} (h : khA c a p = some o) :
    (p = rT.bv ∧ o = .tcb { rootTcbV with tcbCtable := c, tcbArch := a }) ∨ (p ≠ rT.bv ∧ kh1 p = some o) := by
  unfold khA at h
  by_cases e : p = rT.bv
  · subst e; rw [Function.update_self] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [Function.update_of_ne e] at h; exact Or.inr ⟨e, h⟩

theorem khA_objs {c : Cap} {a : ArchTcb} {p : ObjRef} {o : KernelObject} (h : khA c a p = some o) :
    (p = rT.bv ∧ o = .tcb { rootTcbV with tcbCtable := c, tcbArch := a }) ∨ (p = rS.bv ∧ o = .schedContext rootScV 0) ∨
      (p = rC.bv ∧ o = .cnode 1 rootCs) ∨ o = .tcb idleTcbV ∨ o = .schedContext idleScV 0 ∨ o = cn0 ∨
      o = .archObj (.pageMapL4 globalPml4) ∨ o = .archObj (.pdPointerTable globalPdpt) ∨
      o = .archObj (.pageDirectory globalPd) := by
  rcases khA_cases h with h1 | ⟨hne, h'⟩
  · exact Or.inl h1
  · rcases kh1_objs h' with ⟨e, -⟩ | h2
    · exact absurd e hne
    · exact Or.inr h2

theorem khA_rS (c : Cap) (a : ArchTcb) : khA c a rS.bv = some (.schedContext rootScV 0) := by
  unfold khA; rw [Function.update_of_ne rT_ne_rS.symm]; exact kh1_rS

theorem khA_rT (c : Cap) (a : ArchTcb) : khA c a rT.bv = some (.tcb { rootTcbV with tcbCtable := c, tcbArch := a }) := by
  unfold khA; rw [Function.update_self]

theorem khA_idleT (c : Cap) (a : ArchTcb) : khA c a idleThreadPtr = some (.tcb idleTcbV) := by
  have h : idleThreadPtr ≠ rT.bv := by decide
  unfold khA; rw [Function.update_of_ne h]; exact kh1_idleT

theorem khA_idleS (c : Cap) (a : ArchTcb) : khA c a idleScPtr = some (.schedContext idleScV 0) := by
  have h : idleScPtr ≠ rT.bv := by decide
  unfold khA; rw [Function.update_of_ne h]; exact kh1_idleS

/-- The root CSpace cap is the null cap or the root CNode cap. -/
def CN (c : Cap) : Prop := c = .nullCap ∨ c = rootCnCap

theorem tcbMap_cases {c : Cap} {a : ArchTcb} {l : CnodeIndex} {c' : Cap}
    (h : tcbCnodeMap { rootTcbV with tcbCtable := c, tcbArch := a } l = some c') : c' = c ∨ c' = .nullCap := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> (try cases h) <;> (try exact Or.inr rfl)
  all_goals first | exact Or.inl rfl | skip

/-- Every outcome of the `FAULT_IP` write at a state `σwA c a0` is a state `σwA c a`. -/
theorem faultIP_shapeC {c : Cap} {a0 : ArchTcb} {w : Unit × State Unit}
    (h : w ∈ ((Fl4Spec.fl4SyscallFaultIP (Z := Unit) (σwA c a0).curThread (σwA c a0)).1)) : ∃ a, w.2 = σwA c a := by
  unfold Fl4Spec.fl4SyscallFaultIP at h
  obtain ⟨tcb, uc', hk, -, hh, he⟩ := asUser_memX h
  have e1 : tcb = { rootTcbV with tcbCtable := c, tcbArch := a0 } := by
    have h0 : (σwA c a0).kheap (σwA c a0).curThread = some (.tcb { rootTcbV with tcbCtable := c, tcbArch := a0 }) := khA_rT c a0
    rw [hk] at h0
    exact KernelObject.tcb.inj (Option.some.inj h0)
  subst e1
  refine ⟨archTcbContextSet uc' a0, ?_⟩
  have hh' : w.2.kheap = khA c (archTcbContextSet uc' a0) := by
    rw [hh]
    show Function.update (khA c a0) rT.bv _ = Function.update kh1 rT.bv _
    unfold khA
    rw [Function.update_idem]
  calc w.2 = { σwA c a0 with kheap := w.2.kheap } := he
    _ = σwA c (archTcbContextSet uc' a0) := by rw [hh']; rfl

/-- Every outcome of the `FAULT_IP` write at `σw` is `σwA rootCnCap a`. -/
theorem faultIP_shape {w : Unit × State Unit} (h : w ∈ ((Fl4Spec.fl4SyscallFaultIP (Z := Unit) σw.curThread σw).1)) :
    ∃ a, w.2 = σwA rootCnCap a := by
  unfold Fl4Spec.fl4SyscallFaultIP at h
  obtain ⟨tcb, uc', hk, -, hh, he⟩ := asUser_memX h
  have e1 : tcb = rootTcbV := by
    have h0 : σw.kheap σw.curThread = some (.tcb rootTcbV) := kh1_rT
    rw [hk] at h0
    exact KernelObject.tcb.inj (Option.some.inj h0)
  subst e1
  refine ⟨archTcbContextSet uc' rootTcbV.tcbArch, ?_⟩
  rw [he, hh]
  rfl

/-! ## The facts at `σwA c a` -/

theorem unb_khA {σ : State Unit} {c : Cap} {a : ArchTcb} (hk : σ.kheap = khA c a) : Unb σ := by
  intro t tc h
  rw [hk] at h
  rcases khA_cases h with ⟨-, e⟩ | ⟨-, h'⟩
  · cases e; rfl
  · exact σw_unbound (s := σw) rfl t tc h'

theorem notVirt_CN {c : Cap} (h : CN c) : ¬ IsVirtCap c := by
  rcases h with rfl | rfl <;> simp [IsVirtCap, rootCnCap]

theorem nr_σwA (hcN : CN c) (a : ArchTcb) : VirtR7e.NR (σwA c a) := by
  refine VirtNvK2.nr_boot ?_ ?_ ?_
  · intro p ko hk c' hc hv
    rcases khA_cases hk with ⟨-, rfl⟩ | ⟨-, h⟩
    · obtain ⟨l, hl⟩ := hc
      rcases tcbMap_cases hl with rfl | rfl
      · exact notVirt_CN hcN hv
      · exact hv
    · exact VirtWit10.σ1Q_noVirtCaps p ko h c' hc hv
  · intro p ao hk
    rcases khA_cases hk with ⟨-, e⟩ | ⟨-, h⟩
    · cases e
    · exact VirtWit10.σ1Q_noVirtObjects p ao h
  · intro p x hk
    rcases khA_cases hk with ⟨-, e⟩ | ⟨-, h⟩
    · cases e; intro h; cases h
    · exact VirtWit10.σ1Q_noRunVM p x h

theorem σwA_curTime (c : Cap) (a : ArchTcb) : (σwA c a).curTime = 0 := rfl
theorem σwA_consumed (c : Cap) (a : ArchTcb) : (σwA c a).consumedTime = 0 := rfl

theorem σwA_budgetSuff (hc : WClockX) (c : Cap) (a : ArchTcb) : ∀ x ∈ (updateTimeStamp (σwA c a)).1, BudgetSuff x.2 := by
  intro x hx y hy
  obtain ⟨cur, ms', hm, hk, hs, hcon⟩ := updateTimeStamp_shape hx
  have hcur := hc cur ms' hm
  have hr := (getsThe_mem' hy).1
  have hrS : (σwA c a).kheap (σwA c a).curSc = some (.schedContext rootScV 0) := khA_rS c a
  have e : readObject (Z := Unit) (σwA c a).curSc x.2 = some (.schedContext rootScV 0) := by
    show x.2.kheap (σwA c a).curSc = _
    rw [hk]; exact hrS
  have hMB := Fl4Proofs.P3.SInvR.minBudget_le_maxPeriod
  have hc' := BitVec.le_def.1 hcur
  have hMB' := BitVec.le_def.1 hMB
  rw [BitVec.toNat_sub] at hc'
  have h1 : ¬ MAX_PERIOD < cur := by
    rw [BitVec.lt_def]; omega
  have h2 : MIN_BUDGET ≤ MAX_PERIOD - cur := by
    rw [BitVec.le_def, BitVec.toNat_sub]; omega
  simp only [readScRefillSufficient, readRefillHead, readSchedContext, hs, hcon, σwA_curTime, σwA_consumed] at hr
  simp [Bind.bind, ReaderT.bind, Option.bind, e, Lookup.oreturn, Lookup.oassert, Lookup.ofail, rootScV, idleScV, refillHd,
    refillSufficient, refillCapacity, h1, h2] at hr
  rw [hr.symm]
  have the_some : ∀ {α : Type} [Inhabited α] (a : α), the (some a) = a := fun _ => rfl
  simp only [the_some, if_neg h1]
  exact decide_eq_true h2

theorem σwA_tcbF {σ : State Unit} {c : Cap} {a : ArchTcb} (hk : σ.kheap = khA c a) {p : ObjRef} {t : Tcb}
    (h : σ.kheap p = some (.tcb t)) :
    (p = rT.bv ∧ t = { rootTcbV with tcbCtable := c, tcbArch := a }) ∨ (p = idleThreadPtr ∧ t = idleTcbV) := by
  rw [hk] at h
  rcases khA_cases h with ⟨hp, e⟩ | ⟨hne, h'⟩
  · exact Or.inl ⟨hp, KernelObject.tcb.inj e⟩
  · rcases kh1_tcb_of h' with ⟨hp, -⟩ | r
    · exact absurd hp hne
    · exact Or.inr r

theorem σwA_caps {σ : State Unit} {c : Cap} {a : ArchTcb} (hcN : CN c) (hk : σ.kheap = khA c a) {sl : CslotPtr} {c' : Cap}
    (h : capsOfState σ sl = some c') :
    c' = .nullCap ∨ c' = rootCnCap ∨ c' = .threadCap rT.bv ∨ c' = .schedContextCap rS.bv 0 := by
  obtain ⟨p, cref⟩ := sl
  unfold capsOfState at h
  rw [hk] at h
  cases ho : khA c a p with
  | none => rw [ho] at h; cases h
  | some ko =>
    rw [ho] at h
    simp only at h
    rcases khA_cases ho with ⟨-, e⟩ | ⟨hne, h1⟩
    · subst e
      rcases tcbMap_cases (c := c) (a := a) h with rfl | rfl
      · rcases hcN with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · have h3 : capsOfState σw (p, cref) = some c' := by
        unfold capsOfState
        show (match kh1 p with | some ko => capOf ko cref | none => none) = _
        rw [h1]; exact h
      exact σw_caps (σ := σw) rfl h3

theorem σwA_ipcInv {σ : State Unit} {c : Cap} {a : ArchTcb} (hcN : CN c) (hk : σ.kheap = khA c a) (hc : σ.curThread = rT.bv) : IpcInvA σ := by
  have noEp : ∀ p y, σ.kheap p ≠ some (.endpoint y) := fun p y h => by
    rw [hk] at h
    rcases khA_objs h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> cases e
  have noNt : ∀ p y, σ.kheap p ≠ some (.notification y) := fun p y h => by
    rw [hk] at h
    rcases khA_objs h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> cases e
  have noRp : ∀ p y, σ.kheap p ≠ some (.reply y) := fun p y h => by
    rw [hk] at h
    rcases khA_objs h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> cases e
  have st : ∀ t x, σ.kheap t = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .idleThreadState := fun t x h => by
    rcases σwA_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have sc : ∀ p y n, σ.kheap p = some (.schedContext y n) → y.scReplies = [] ∧ y.scNtfn = none := fun p y n h => by
    rw [hk] at h
    rcases khA_cases h with ⟨-, e⟩ | ⟨-, h'⟩
    · cases e
    · rcases kh1_sc_of h' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have krT : σ.kheap rT.bv = some (.tcb { rootTcbV with tcbCtable := c, tcbArch := a }) := by rw [hk]; exact khA_rT c a
  have kidT : σ.kheap idleThreadPtr = some (.tcb idleTcbV) := by rw [hk]; exact khA_idleT c a
  have krS : σ.kheap rS.bv = some (.schedContext rootScV 0) := by rw [hk]; exact khA_rS c a
  have kidS : σ.kheap idleScPtr = some (.schedContext idleScV 0) := by rw [hk]; exact khA_idleS c a
  have hsc : ∀ p y n, σ.kheap p = some (.schedContext y n) →
      (p = rS.bv ∧ y = rootScV ∧ n = 0) ∨ (p = idleScPtr ∧ y = idleScV ∧ n = 0) := fun p y n h => by
    rw [hk] at h
    rcases khA_cases h with ⟨-, e⟩ | ⟨-, h'⟩
    · cases e
    · exact kh1_sc_of h'
  refine
    { q := ?_, qr := ?_, k := ?_, al := ?_, dv := ?_, dir := ?_, cur := ?_, cn := ?_ }
  · refine
      { blkEp := fun t x e h hb => ?_, blkNtfn := fun t x n h hb => ?_, tcbBound := fun t x n h hb => ?_,
        tcbSc := fun t x s h hs => ?_, scTcb := fun p y n t h ht => ?_, scNtfn := fun p y n m h _ hn => ?_,
        tcbReply := fun t x r h hb => ?_ }
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> simp [epBlocked] at hb
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> cases hb
    · rcases σwA_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV] at hb
    · rcases σwA_tcbF hk h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : rS.bv = s := by simpa [rootTcbV] using hs
        exact ⟨_, _, krS, rfl⟩
      · obtain rfl : idleScPtr = s := by simpa [idleTcbV] using hs
        exact ⟨_, _, kidS, rfl⟩
    · rcases hsc p y n h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · obtain rfl : rT.bv = t := by simpa [rootScV] using ht
        exact ⟨_, krT, rfl⟩
      · obtain rfl : idleThreadPtr = t := by simpa [idleScV] using ht
        exact ⟨_, kidT, rfl⟩
    · rw [(sc p y n h).2] at hn; cases hn
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> rcases hb with hb | ⟨_, _, hb⟩ <;> cases hb
  · refine { scStack := fun p y n h => ?_, scStackUniq := fun p y n _ _ _ r h _ hr _ => ?_,
             tcbReplySc := fun _ _ r z _ _ _ h _ => absurd h (noRp r z),
             capReplySc := fun _ r _ z _ _ _ h _ => absurd h (noRp r z) }
    · rw [(sc p y n h).1]; exact ⟨List.nodup_nil, fun r hr => absurd hr (by simp)⟩
    · rw [(sc p y n h).1] at hr; exact absurd hr (by simp)
  · refine
      { epCap := fun sl p b r _ h => ?_, ntfnCap := fun sl p b r _ h => ?_, replyCap := fun sl r rr _ h => ?_,
        frame := fun sl dev p R mt sz md _ h => ?_,
        rootAligned := fun _ pl ko r _ h hp => ?_,
        vsAligned := fun _ ko p _ h ht => ?_, capVa := fun c' ⟨sl, _, h⟩ ac a v ec m => ?_ }
    · rcases σwA_caps hcN hk h with e | e | e | e <;> cases e
    · rcases σwA_caps hcN hk h with e | e | e | e <;> cases e
    · rcases σwA_caps hcN hk h with e | e | e | e <;> cases e
    · rcases σwA_caps hcN hk h with e | e | e | e <;> cases e
    · have hv : IsVsObj ko := hp.vs
      rw [hk] at h
      rcases khA_objs h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> subst e <;>
        cases hp
    · rw [hk] at h
      rcases khA_cases h with ⟨-, e⟩ | ⟨-, h'⟩
      · subst e; exact ht.elim
      · exact kh1_tableAligned h' ht
    · subst ec
      rcases σwA_caps hcN hk h with e | e | e | e <;> cases e
  · intro t x h
    rcases σwA_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV]
  · intro t x dev p R mt sz md h hf
    rcases σwA_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV] at hf
  · intro p y h; exact absurd h (noEp p y)
  · refine ⟨⟨{ rootTcbV with tcbCtable := c, tcbArch := a }, rS.bv, by rw [hc]; exact krT, rfl, rfl⟩⟩
  · intro sl c _ h o r g e
    rcases σwA_caps hcN hk h with e' | e' | e' | e' <;> rw [e'] at e <;> cases e
    exact ⟨rootCs, by rw [hk]; unfold khA; rw [Function.update_of_ne rT_ne_rC.symm]; exact kh1_rC, rootCs_wf⟩

theorem σwA_vfh {σ : State Unit} {c : Cap} {a : ArchTcb} (hk : σ.kheap = khA c a) : VfhSpecA σ := by
  intro t x h
  rcases σwA_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨Or.inr rfl, Or.inr rfl⟩

theorem σwA_faultPre (hc : WClockX) {c : Cap} (hcN : CN c) (a : ArchTcb) : FaultPre witAagS (σwA c a) := by
  intro x hx
  obtain ⟨hk, hcur⟩ := updateTimeStamp_cur hx
  have hk' : x.2.kheap = khA c a := hk
  have hcur' : x.2.curThread = rT.bv := hcur
  exact ⟨σwA_budgetSuff hc c a x hx, rfl, σwA_ipcInv hcN hk' hcur', σwA_vfh hk'⟩

/-! ## `SigInv` from `Unb`, through the gates -/

theorem sigInv_of_unb {s : State Unit} (hb : Unb s) : SigInv witAagS (∅ : Set ObjRef) s :=
  { pas := witAagS_refined _
    qb := fun n y q hn => absurd hn (Set.notMem_empty _)
    bs := fun n hn => absurd hn (Set.notMem_empty _)
    bnd := fun t tc n hk h => by rw [hb t tc hk] at h; cases h }

theorem unb_of_frameC {σ σ' : State Unit} (hu : Unb σ) (F : FrameC σ σ') : Unb σ' := by
  intro t tc h
  rcases F.kheap t with e | ⟨sc, n, sc', a, b, c⟩
  · rw [e] at h; exact hu t tc h
  · rw [b] at h; cases h

/-- The budget gate keeps `Unb`, and a restart leaves the state as it was. -/
theorem cbr_unb {τ : State Unit} (hb : BudgetSuff τ) (hu : Unb τ) {r : Bool} {x : State Unit}
    (h : (r, x) ∈ ((checkBudgetRestart : SMonad Unit Bool) τ).1) : Unb x ∧ (r = true → x = τ) := by
  have R := checkBudgetRestart_spec (aag := witAagS) trivial (witAagS_refined τ) hb rfl (r, x) h
  refine ⟨?_, R.2.2⟩
  unfold checkBudgetRestart at h
  obtain ⟨⟨b, s1⟩, g1, g⟩ := bind_mem h
  have es1 : s1 = τ := checkBudget_suff_state hb (b, s1) g1
  rw [es1] at g
  obtain ⟨⟨c, s2⟩, g2, g'⟩ := bind_mem g
  have e2 : (c, s2) = (τ.curThread, τ) := g2
  obtain ⟨-, es2⟩ := Prod.mk.inj e2
  rw [es2] at g'
  obtain ⟨⟨st, s3⟩, g3, g''⟩ := bind_mem g'
  unfold getThreadState at g3
  obtain ⟨tc, -, e3⟩ := threadGet_memF g3
  have es3 : s3 = τ := (Prod.mk.inj e3).2
  rw [es3] at g''
  obtain ⟨⟨u4, s4⟩, g4, g5⟩ := bind_mem g''
  have es4 : x = s4 := (Prod.mk.inj (pure_mem g5)).2
  rw [es4]
  rcases when_cases g4 with ⟨-, e4⟩ | ⟨-, g6⟩
  · have : s4 = τ := (Prod.mk.inj e4).2
    rw [this]; exact hu
  · exact setThreadState_unbound hu g6

/-- A gated fault body at `σwA c a`: the exit state has `SigInv witAagS ∅` if the body keeps `Unb`. -/
theorem gatedSigA (hc : WClockX) (c : Cap) (a : ArchTcb) (body : SMonad Unit Unit)
    (hbody : ∀ τ : State Unit, τ.kheap = khA c a → τ.curThread = rT.bv → ∀ x ∈ (body τ).1, Unb x.2) :
    ∀ x ∈ (gatedBody body (σwA c a)).1, SigInv witAagS (∅ : Set ObjRef) x.2 := by
  intro x hx
  refine sigInv_of_unb ?_
  unfold gatedBody at hx
  obtain ⟨⟨u0, τ⟩, h0, h1⟩ := bind_mem hx
  obtain ⟨hk, hcur⟩ := updateTimeStamp_cur h0
  have hk' : τ.kheap = khA c a := hk
  have hcur' : τ.curThread = rT.bv := hcur
  have U : Unb τ := unb_khA hk'
  obtain ⟨⟨r, τ1⟩, h2, h3⟩ := bind_mem h1
  have C := cbr_unb (σwA_budgetSuff hc c a _ h0) U h2
  rcases when_cases h3 with ⟨hr, e⟩ | ⟨hr, h4⟩
  · rw [e]; exact C.1
  · have e1 : τ1 = τ := C.2 hr
    rw [e1] at h4
    exact hbody τ hk' hcur' x h4

/-- The fault of the current thread (the root thread) keeps `Unb`. -/
theorem fh_cap_null_A {σ : State Unit} {c : Cap} {a : ArchTcb} (hk : σ.kheap = khA c a) :
    capsOfState σ (getTcbFaultHandlerPtr rT.bv) = some .nullCap := by
  unfold capsOfState getTcbFaultHandlerPtr
  rw [hk, khA_rT]
  simp [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, tcbCnodeIndex, rootTcbV, idleTcbV]
  try decide

theorem curFault_unb (c : Cap) (a : ArchTcb) (ex : Fault) : ∀ τ : State Unit, τ.kheap = khA c a → τ.curThread = rT.bv →
    ∀ x ∈ ((do let thread ← NonDet.gets fun s : State Unit => s.curThread; handleFault thread ex : SMonad Unit Unit) τ).1,
      Unb x.2 := by
  intro τ hk hcur x hx
  obtain ⟨⟨th, s1⟩, g1, g2⟩ := bind_mem hx
  have e2 : (th, s1) = (τ.curThread, τ) := g1
  obtain ⟨eth, es1⟩ := Prod.mk.inj e2
  rw [eth, es1, hcur] at g2
  exact handleFault_unb (unb_khA hk) (fh_cap_null_A hk) ex g2

/-- The gated shape of a syscall event keeps `Unb` and (with a body that does not throw) does not throw. -/
theorem gatedP_unb (body : PMonad Unit Unit) {σ : State Unit}
    (hS : ∀ x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1, BudgetSuff x.2 ∧ x.2.kheap = σ.kheap ∧ x.2.curThread = σ.curThread)
    (hu : Unb σ)
    (hbody : ∀ τ, τ.kheap = σ.kheap → τ.curThread = σ.curThread → Unb τ → ∀ y ∈ (body τ).1, Unb y.2 ∧ ∀ e, y.1 ≠ Except.error e) :
    ∀ y ∈ ((gatedP body) σ).1, Unb y.2 ∧ ∀ e, y.1 ≠ Except.error e := by
  intro y hy
  unfold gatedP at hy
  rcases bindE_mem hy with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a', s1', g1, e1⟩ := liftE_mem h1
  have es1 : s1 = s1' := (Prod.mk.inj e1).2
  rw [es1] at h2
  cases a'
  have Hs := hS ((), s1') g1
  have U1 : Unb s1' := fun t tc h => hu t tc (by rw [← Hs.2.1]; exact h)
  rcases bindE_mem h2 with ⟨r, s2, h3, h4⟩ | ⟨e, s2, h3, -⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  obtain ⟨r', s2', g2, e2⟩ := liftE_mem h3
  have er : r = r' := by simpa using (Prod.mk.inj e2).1
  have es2 : s2 = s2' := (Prod.mk.inj e2).2
  subst er
  rw [es2] at h4
  have C := cbr_unb Hs.1 U1 g2
  unfold NonDetE.whenE at h4
  by_cases hr : r = true
  · rw [if_pos hr] at h4
    have e1' : s2' = s1' := C.2 hr
    rw [e1'] at h4
    exact hbody s1' Hs.2.1 Hs.2.2 U1 y h4
  · rw [if_neg hr] at h4
    have ey : y = (Except.ok (), s2') := returnOkE_mem h4
    rw [ey]
    exact ⟨C.1, fun e h => by cases h⟩

/-! ## The events at the post-write states -/

/-- The set of post-write states. -/
def PostW (c : Cap) (τ : State Unit) : Prop := ∃ a, τ = σwA c a

theorem postW_faultIP : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σw.curThread σw).1, PostW rootCnCap w.2 :=
  fun w hw => faultIP_shape hw

theorem postW_nr : ∀ w ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σw.curThread σw).1, VirtR7e.NR w.2 := by
  intro w hw
  obtain ⟨a, e⟩ := faultIP_shape hw
  rw [e]; exact nr_σwA (Or.inr rfl) a

/-- **A syscall event at the post-write states** `σwA c a`: its body keeps `Integrity`, `PasRefined`, `Unb` and does not throw. -/
theorem sys_iv [X86HwP] (hc : WClockX) (c : Cap) (sc : Syscall)
    (hres : ∀ (a : ArchTcb) (τ : State Unit), τ.kheap = khA c a → τ.curThread = rT.bv →
      ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true sc : PMonad Unit Unit) τ).1,
        Integrity witAagS τ y.2 ∧ PasRefined witAagS y.2 ∧ Unb y.2 ∧ ∀ e, y.1 ≠ Except.error e) :
    IV witAagS (PostW c) (fl4CallKernel true (.syscallEvent sc) : SMonad Unit Unit) (fun _ s => PasRefined witAagS s) := by
  refine callKernel_syscall_integrity (Sg := (∅ : Set ObjRef)) trivial trivial trivial trivial true sc (PostW c)
    (fun σ _ => witAagS_refined σ) ?_ ?_ ?_
  · rintro σ ⟨a, rfl⟩ x hx
    exact ⟨σwA_budgetSuff hc c a x hx, rfl⟩
  · rintro σ ⟨a, rfl⟩ τ h0 hp y hy
    obtain ⟨hk, hcur⟩ := updateTimeStamp_cur h0
    have R := hres a τ hk hcur y hy
    exact ⟨R.1, R.2.1⟩
  · rintro σ ⟨a, rfl⟩ y hy
    have R := gatedP_unb (fl4HandleSyscall (Z := Unit) true sc) (σ := σwA c a)
      (fun x hx => ⟨σwA_budgetSuff hc c a x hx, updateTimeStamp_cur hx⟩) (unb_khA (c := c) (a := a) rfl)
      (fun τ hk hcur _ y hy => ⟨(hres a τ hk hcur y hy).2.2.1, (hres a τ hk hcur y hy).2.2.2⟩) y hy
    exact ⟨sigInv_of_unb R.1, fun e h => absurd h (R.2 e)⟩

theorem sysYield_res (c : Cap) (a : ArchTcb) (τ : State Unit) (hk : τ.kheap = khA c a) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysYield : PMonad Unit Unit) τ).1,
      Integrity witAagS τ y.2 ∧ PasRefined witAagS y.2 ∧ Unb y.2 ∧ ∀ e, y.1 ≠ Except.error e := by
  intro y hy
  have hy' : y ∈ ((withoutPreemption (handleYield : SMonad Unit Unit) : PMonad Unit Unit) τ).1 := hy
  obtain ⟨a', s', h, e⟩ := liftE_mem hy'
  rw [e]
  have F := (inferInstance : IsFC (handleYield : SMonad Unit Unit)).fc τ (a', s') h
  exact ⟨Integrity.of_frameC F trivial, PasRefined.of_frameC (witAagS_refined τ) F,
    unb_of_frameC (unb_khA hk) F, fun e h => by cases h⟩

theorem sysYield_iv [X86HwP] (hc : WClockX) (c : Cap) :
    IV witAagS (PostW c) (fl4CallKernel true (.syscallEvent .sysYield) : SMonad Unit Unit) (fun _ s => PasRefined witAagS s) :=
  sys_iv hc c .sysYield fun a τ hk _ => sysYield_res c a τ hk true

theorem fipEv_iv [X86HwP] (hc : WClockX) {c : Cap} (hcN : CN c) :
    ∀ ev, (∃ n, KEvSpec n true ev) →
      IV witAagS (PostW c) (fl4CallKernel true ev : SMonad Unit Unit) (fun _ s => PasRefined witAagS s) := by
  rintro ev ⟨k, hk⟩
  have hF : ∀ σ, PostW c σ → FaultPre witAagS σ := by
    rintro σ ⟨a, rfl⟩; exact σwA_faultPre hc hcN a
  have hP : ∀ σ, PostW c σ → PasRefined witAagS σ := fun σ _ => witAagS_refined σ
  cases hk with
  | sysU n m =>
    exact callKernel_unknownSyscall_iv (Sg := (∅ : Set ObjRef)) trivial trivial trivial m (PostW c) hP hF
      (by rintro σ ⟨a, rfl⟩; exact gatedSigA hc c a _ (curFault_unb c a _))
  | trapU v m =>
    exact callKernel_unknownSyscall_iv (Sg := (∅ : Set ObjRef)) trivial trivial trivial m (PostW c) hP hF
      (by rintro σ ⟨a, rfl⟩; exact gatedSigA hc c a _ (curFault_unb c a _))
  | trapF v w1 w2 =>
    exact callKernel_userFault_iv (Sg := (∅ : Set ObjRef)) trivial trivial trivial w1 w2 (PostW c) hP hF
      (by rintro σ ⟨a, rfl⟩; exact gatedSigA hc c a _ (curFault_unb c a _))

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntrySys_integrity` is not vacuous** (module docstring), at `Yield`. -/
theorem wit_sys_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (n : I64)
    (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σw ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.sys n .sysYield) s σw := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  exact kernelEntrySys_integrity (aag := witAagS) ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) n .sysYield s σw
    (witAagS_refined _) rfl postW_nr (fun w _ t _ reg hreg => absurd hreg (by simp [sysReg])) (PostW rootCnCap) postW_faultIP
    (sysYield_iv O.clk rootCnCap)

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntryFipEv_integrity` is not vacuous** at the unknown-syscall entry. -/
theorem wit_unk_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (n : I64)
    (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σw ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.unk n) s σw := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  exact kernelEntryFipEv_integrity (aag := witAagS) ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) (S3Ev.unk n) s σw
    (witAagS_refined _) rfl postW_nr (PostW rootCnCap) postW_faultIP (fipEv_iv O.clk (Or.inr rfl))
    (fun σ' h => by obtain ⟨ev, hk, hf⟩ := h; exact ⟨ev, ⟨_, hk⟩, hf⟩)

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntryFipEv_integrity` is not vacuous** at the trap entry. -/
theorem wit_trap_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (v : U64)
    (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σw ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.trap v) s σw := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  exact kernelEntryFipEv_integrity (aag := witAagS) ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) (S3Ev.trap v) s σw
    (witAagS_refined _) rfl postW_nr (PostW rootCnCap) postW_faultIP (fipEv_iv O.clk (Or.inr rfl))
    (fun σ' h => by obtain ⟨ev, hk, hf⟩ := h; exact ⟨ev, ⟨_, hk⟩, hf⟩)

end

end Fl4Proofs.P4
