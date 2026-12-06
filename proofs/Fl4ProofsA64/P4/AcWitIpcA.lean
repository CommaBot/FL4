/-
P4 (DESIGN.md §9), S3b, AArch64: **`σ_ipc`, a self-contained pure-spec IPC scenario** (Architect ruling, replacing the
rich Rust world).  Two labels (`S` the subject, `B` a bystander), two TCBs `tS` (current, running, owns the SC `scS`) and
`tR` (label `B`), one endpoint `ep`, one notification `nt`, one Reply `rp`, one CNode `cn` (holding the subject's endpoint,
notification and reply caps) on top of `initAStFl4` (idle thread, idle SC, FL4's 5376 IRQ-node CNodes).  Three variants
of `tR`'s state:
* `call`  — `tR` waits on `ep` with `rp` reserved (the Call + SC-donation branch);
* `reply` — `tR` is blocked on `rp` and the SC `scS` was donated to `tS` (the Reply branch);
* `ntfn`  — `tR` waits on `nt` and is bound to it (the signal / timer-wake branch).
The scenario satisfies `PasRefined`, `AcInvA`, `AcInvQA`, `AcInvQcapA`, `AcInvQrA` (this file) for each variant.
Pure spec: no Rust relation (the joint P3/P4 witness lives at `w1`).  No premises.
-/
import Fl4ProofsA64.P4.AcInvQA
import Fl4ProofsA64.P4.AcCsLookup

namespace Fl4ProofsA64.P4.WitIpc

open Fl4AcBase Fl4SpecA64 Fl4ProofsA64.P3 Fl4ProofsA64.P4
open Classical

noncomputable section

inductive Var where
  | call | reply | ntfn
deriving DecidableEq

/-- The objects' addresses (all far from the IRQ node `initIrqNodePtr..+0x2a000` and from the idle objects). -/
def aW (k : Nat) : ObjRef := pptr_base + BitVec.ofNat 64 (0x100000 * (k + 1))

abbrev tS : ObjRef := aW 0
abbrev tR : ObjRef := aW 1
abbrev scS : ObjRef := aW 3
abbrev ep : ObjRef := aW 4
abbrev nt : ObjRef := aW 5
abbrev rp : ObjRef := aW 6
abbrev cn : ObjRef := aW 7

theorem aW_toNat {k : Nat} (hk : k < 16) : (aW k).toNat = 0x8000000000 + 0x100000 * (k + 1) := by
  have hp : pptr_base.toNat = 0x8000000000 := by unfold pptr_base pptrBase; rfl
  unfold aW
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp]
  omega

theorem aW_inj {i j : Nat} (hi : i < 16) (hj : j < 16) (h : aW i = aW j) : i = j := by
  have h1 := aW_toNat hi
  have h2 := aW_toNat hj
  rw [h] at h1
  omega

/-! ## The objects, by variant -/

def baseTcb : Tcb :=
  { tcbCtable := .nullCap, tcbVtable := .nullCap, tcbIpcframe := .nullCap, tcbFaultHandler := .nullCap,
    tcbTimeoutHandler := .nullCap, tcbState := .inactive, tcbIpcBuffer := 0, tcbFault := none,
    tcbBoundNotification := none, tcbMcpriority := 0, tcbSchedContext := none, tcbYieldTo := none,
    tcbPriority := 1, tcbDomain := 0, tcbFlags := ∅, tcbArch := initArchTcb, tcbExt := ExtTcb.default .nullCap }

def tcbS (_v : Var) : Tcb :=
  { baseTcb with tcbCtable := .cnodeCap cn 3 [], tcbState := .running, tcbSchedContext := some scS }

def tcbR (v : Var) : Tcb :=
  { baseTcb with
    tcbState := match v with
      | .call => .blockedOnReceive ep (some rp) ⟨false⟩
      | .reply => .blockedOnReply rp
      | .ntfn => .blockedOnNotification nt,
    tcbBoundNotification := match v with
      | .ntfn => some nt
      | _ => none }

def scObj (v : Var) : SchedContext :=
  { defaultSchedContext with
    scTcb := some tS, scBudget := 10, scPeriod := 20, scRefillMax := 2,
    scRefills := [{ rTime := 0, rAmount := 10 }],
    scReplies := match v with
      | .reply => [rp]
      | _ => [] }

def epObj (v : Var) : Endpoint :=
  match v with
  | .call => .recvEP [tR]
  | _ => .idleEP

def ntObj (v : Var) : Notification :=
  match v with
  | .ntfn => { ntfnObj := .waitingNtfn [tR], ntfnBoundTcb := some tR, ntfnSc := none }
  | _ => { ntfnObj := .idleNtfn, ntfnBoundTcb := none, ntfnSc := none }

def rpObj (v : Var) : Reply :=
  match v with
  | .call => { replyTcb := some tR, replySc := none }
  | .reply => { replyTcb := some tR, replySc := some scS }
  | .ntfn => { replyTcb := none, replySc := none }

/-- The subject's CNode: the endpoint cap (call), the notification cap (signal), the reply cap. -/
def cnCap : CnodeIndex → Cap
  | [false, false, true] => .endpointCap ep 0 {Rights.allowWrite, Rights.allowGrantReply}
  | [false, true, false] => .notificationCap nt 0 {Rights.allowWrite}
  | [false, true, true] => .replyCap rp {}
  | _ => .nullCap

def cnContents : CnodeContents := fun idx => if idx.length = 3 then some (cnCap idx) else none

def kh (v : Var) (p : ObjRef) : Option KernelObject :=
  if p = tS then some (.tcb (tcbS v))
  else if p = tR then some (.tcb (tcbR v))
  else if p = scS then some (.schedContext (scObj v) 0)
  else if p = ep then some (.endpoint (epObj v))
  else if p = nt then some (.notification (ntObj v))
  else if p = rp then some (.reply (rpObj v))
  else if p = cn then some (.cnode 3 cnContents)
  else initKheapAt initIrqNodePtr fl4IrqCount p

def sg (v : Var) : State Unit :=
  { initAStFl4 (Z := Unit) initIrqNodePtr with kheap := kh v, curThread := tS, curSc := scS }

def mc : McState :=
  { curCore := 0, idleThreadOf := fun _ => idleThreadPtr, idleScOf := fun _ => idleScPtr,
    tcbAffinity := fun t => if t = tS ∨ t = tR ∨ t = idleThreadPtr then some 0 else none }

@[simp] theorem aW_eq_iff {i j : Nat} (hi : i < 16) (hj : j < 16) : aW i = aW j ↔ i = j :=
  ⟨aW_inj hi hj, fun h => h ▸ rfl⟩

/-! ## Distinctness from the initial objects -/

theorem irq_lt (irq : Irq) : irq.toNat < 8192 := irq.isLt

theorem initIrq_toNat (irq : Irq) :
    (initIrqNodePtr + (ucast 64 irq <<< cteLevelBits)).toNat = 0x8000000000 + 0xc000 + irq.toNat * 32 := by
  have hp : initIrqNodePtr.toNat = 0x8000000000 + 0xc000 := by
    unfold initIrqNodePtr pptr_base pptrBase; rfl
  have hi := irq_lt irq
  simp only [BitVec.toNat_add, hp, BitVec.toNat_shiftLeft, ucast, BitVec.toNat_setWidth, cteLevelBits,
    Nat.shiftLeft_eq]
  omega

theorem aW_ne_irq {k : Nat} (hk : k < 16) (irq : Irq) :
    initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) ≠ aW k := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [initIrq_toNat, aW_toNat hk] at h1
  have := irq_lt irq
  omega

theorem aW_ne_idleT {k : Nat} (hk : k < 16) : aW k ≠ idleThreadPtr := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [aW_toNat hk] at h1
  have : idleThreadPtr.toNat = 0x8000000000 + 0x1000 := by unfold idleThreadPtr pptr_base pptrBase; rfl
  omega

theorem aW_ne_idleSc {k : Nat} (hk : k < 16) : aW k ≠ idleScPtr := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [aW_toNat hk] at h1
  have : idleScPtr.toNat = 0x8000000000 + 0x3000 := by unfold idleScPtr pptr_base pptrBase; rfl
  omega

theorem aW_ne_gpt {k : Nat} (hk : k < 16) : aW k ≠ armGlobalPtPtr := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [aW_toNat hk] at h1
  have : armGlobalPtPtr.toNat = 0x8000000000 + 0x4000 := by unfold armGlobalPtPtr pptr_base pptrBase; rfl
  omega

/-- The initial heap is empty at the scenario's objects. -/
theorem init_aW {k : Nat} (hk : k < 16) : initKheapAt initIrqNodePtr fl4IrqCount (aW k) = none := by
  unfold initKheapAt
  simp only [Function.update_apply]
  rw [if_neg (aW_ne_gpt hk), if_neg (aW_ne_idleSc hk), if_neg (aW_ne_idleT hk)]
  rw [if_neg]
  rintro ⟨irq, -, h⟩
  exact aW_ne_irq hk irq h

theorem mc_wf : mc.WF 1 where
  curCore_lt := Nat.zero_lt_one
  idleThread_inj := fun c d hc hd _ => (Nat.lt_one_iff.mp hc).trans (Nat.lt_one_iff.mp hd).symm
  idleSc_inj := fun c d hc hd _ => (Nat.lt_one_iff.mp hc).trans (Nat.lt_one_iff.mp hd).symm
  affinity_lt := by
    intro t c h
    unfold mc at h
    dsimp only at h
    split_ifs at h <;> simp_all

/-! ## Heap lookups -/

theorem kh_cases (v : Var) (p : ObjRef) :
    (p = tS ∧ kh v p = some (.tcb (tcbS v))) ∨ (p = tR ∧ kh v p = some (.tcb (tcbR v))) ∨
    (p = scS ∧ kh v p = some (.schedContext (scObj v) 0)) ∨ (p = ep ∧ kh v p = some (.endpoint (epObj v))) ∨
    (p = nt ∧ kh v p = some (.notification (ntObj v))) ∨ (p = rp ∧ kh v p = some (.reply (rpObj v))) ∨
    (p = cn ∧ kh v p = some (.cnode 3 cnContents)) ∨
    (p ≠ tS ∧ p ≠ tR ∧ p ≠ scS ∧ p ≠ ep ∧ p ≠ nt ∧ p ≠ rp ∧ p ≠ cn ∧
      kh v p = initKheapAt initIrqNodePtr fl4IrqCount p) := by
  unfold kh
  by_cases h1 : p = tS
  · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
  rw [if_neg h1]
  by_cases h2 : p = tR
  · rw [if_pos h2]; exact Or.inr (Or.inl ⟨h2, rfl⟩)
  rw [if_neg h2]
  by_cases h3 : p = scS
  · rw [if_pos h3]; exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  rw [if_neg h3]
  by_cases h4 : p = ep
  · rw [if_pos h4]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)))
  rw [if_neg h4]
  by_cases h5 : p = nt
  · rw [if_pos h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))
  rw [if_neg h5]
  by_cases h6 : p = rp
  · rw [if_pos h6]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl⟩)))))
  rw [if_neg h6]
  by_cases h7 : p = cn
  · rw [if_pos h7]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, rfl⟩))))))
  rw [if_neg h7]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩))))))

theorem tcbCnodeMap_some {x : Tcb} {b : CnodeIndex} {c : Cap} (h : tcbCnodeMap x b = some c) :
    c = x.tcbCtable ∨ c = x.tcbVtable ∨ c = x.tcbIpcframe ∨ c = x.tcbFaultHandler ∨ c = x.tcbTimeoutHandler ∨
    c = x.tcbExt.tcbStage2 ∨ c = x.tcbExt.tcbHighVSpace := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> simp_all

/-- What the initial heap holds. -/
theorem init_cases {p : ObjRef} {o : KernelObject} (h : initKheapAt initIrqNodePtr fl4IrqCount p = some o) :
    (∃ irq : Irq, irq.toNat < fl4IrqCount ∧ initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) = p ∧
        o = .cnode 0 (emptyCnode 0)) ∨
    (p = idleThreadPtr ∧ ∃ x : Tcb, o = .tcb x ∧ x.tcbState = .idleThreadState ∧
        x.tcbSchedContext = some idleScPtr ∧ x.tcbFault = none ∧ x.tcbBoundNotification = none ∧
        x.tcbCtable = .nullCap ∧ x.tcbVtable = .nullCap ∧ x.tcbIpcframe = .nullCap ∧
        x.tcbFaultHandler = .nullCap ∧ x.tcbTimeoutHandler = .nullCap ∧ x.tcbExt.tcbStage2 = .nullCap ∧
        x.tcbExt.tcbHighVSpace = .nullCap ∧ x.tcbArch.tcbVcpu = none ∧ x.tcbExt.tcbRunVcpu = none) ∨
    (p = idleScPtr ∧ ∃ y : SchedContext, o = .schedContext y 0 ∧ y.scTcb = some idleThreadPtr ∧
        y.scNtfn = none ∧ y.scReplies = [] ∧ y.scRefills ≠ []) ∨
    (p = armGlobalPtPtr ∧ o = .archObj globalPtObj) := by
  unfold initKheapAt at h
  simp only [Function.update_apply] at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inr (Or.inr (Or.inr ⟨h1, (Option.some.inj h).symm⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨h2, _, (Option.some.inj h).symm, rfl, rfl, rfl, by simp [MIN_REFILLS]⟩))
  · refine Or.inr (Or.inl ⟨h3, _, (Option.some.inj h).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨irq, hirq, he⟩ := h4
    exact Or.inl ⟨irq, hirq, he, (Option.some.inj h).symm⟩

/-! ## Lookups -/

theorem kh_far (v : Var) (p : ObjRef) (h : ∀ k, k < 16 → p ≠ aW k) :
    kh v p = initKheapAt initIrqNodePtr fl4IrqCount p := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  have h7 := h 7 (by norm_num)
  unfold kh
  simp [h0, h1, h3, h4, h5, h6, h7]

theorem kh_tS (v : Var) : kh v tS = some (.tcb (tcbS v)) := by simp [kh]
theorem kh_tR (v : Var) : kh v tR = some (.tcb (tcbR v)) := by simp [kh]
theorem kh_scS (v : Var) : kh v scS = some (.schedContext (scObj v) 0) := by simp [kh]
theorem kh_ep (v : Var) : kh v ep = some (.endpoint (epObj v)) := by simp [kh]
theorem kh_nt (v : Var) : kh v nt = some (.notification (ntObj v)) := by simp [kh]
theorem kh_rp (v : Var) : kh v rp = some (.reply (rpObj v)) := by simp [kh]
theorem kh_cn (v : Var) : kh v cn = some (.cnode 3 cnContents) := by simp [kh]

theorem idleT_toNat : idleThreadPtr.toNat = 0x8000000000 + 0x1000 := by
  unfold idleThreadPtr pptr_base pptrBase; rfl
theorem idleSc_toNat : idleScPtr.toNat = 0x8000000000 + 0x3000 := by
  unfold idleScPtr pptr_base pptrBase; rfl
theorem gpt_toNat : armGlobalPtPtr.toNat = 0x8000000000 + 0x4000 := by
  unfold armGlobalPtPtr pptr_base pptrBase; rfl

theorem irq_inj {i j : Irq}
    (h : initIrqNodePtr + (ucast 64 i <<< cteLevelBits) = initIrqNodePtr + (ucast 64 j <<< cteLevelBits)) : i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [initIrq_toNat, initIrq_toNat] at h1
  exact BitVec.eq_of_toNat_eq (by omega)

theorem irq_ne_idleT (irq : Irq) : initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) ≠ idleThreadPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [initIrq_toNat, idleT_toNat] at h1
  omega

theorem irq_ne_idleSc (irq : Irq) : initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) ≠ idleScPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [initIrq_toNat, idleSc_toNat] at h1
  omega

theorem irq_ne_gpt (irq : Irq) : initIrqNodePtr + (ucast 64 irq <<< cteLevelBits) ≠ armGlobalPtPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [initIrq_toNat, gpt_toNat] at h1
  omega

theorem idleT_ne_idleSc : idleThreadPtr ≠ idleScPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [idleT_toNat, idleSc_toNat] at h1
  omega

theorem idleT_ne_gpt : idleThreadPtr ≠ armGlobalPtPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [idleT_toNat, gpt_toNat] at h1
  omega

theorem idleSc_ne_gpt : idleScPtr ≠ armGlobalPtPtr := fun e => by
  have h1 := congrArg BitVec.toNat e
  rw [idleSc_toNat, gpt_toNat] at h1
  omega

theorem kh_node (v : Var) (irq : Irq) (hirq : irq.toNat < fl4IrqCount) :
    kh v (initIrqNodePtr + (ucast 64 irq <<< cteLevelBits)) = some (.cnode 0 (emptyCnode 0)) := by
  rw [kh_far v _ (fun k hk => aW_ne_irq hk irq)]
  unfold initKheapAt
  simp only [Function.update_apply]
  rw [if_neg (irq_ne_gpt irq), if_neg (irq_ne_idleSc irq), if_neg (irq_ne_idleT irq), if_pos ⟨irq, hirq, rfl⟩]

theorem kh_nodeOut (v : Var) (irq : Irq) (hirq : fl4IrqCount ≤ irq.toNat) :
    kh v (initIrqNodePtr + (ucast 64 irq <<< cteLevelBits)) = none := by
  rw [kh_far v _ (fun k hk => aW_ne_irq hk irq)]
  unfold initKheapAt
  simp only [Function.update_apply]
  rw [if_neg (irq_ne_gpt irq), if_neg (irq_ne_idleSc irq), if_neg (irq_ne_idleT irq), if_neg]
  rintro ⟨j, hj, e⟩
  have := irq_inj e
  subst this
  omega

theorem kh_idleT (v : Var) : kh v idleThreadPtr = initKheapAt initIrqNodePtr fl4IrqCount idleThreadPtr :=
  kh_far v _ fun k hk => (aW_ne_idleT hk).symm

theorem kh_idleSc (v : Var) : kh v idleScPtr = initKheapAt initIrqNodePtr fl4IrqCount idleScPtr :=
  kh_far v _ fun k hk => (aW_ne_idleSc hk).symm

theorem init_idleT_ex : ∃ x : Tcb, initKheapAt initIrqNodePtr fl4IrqCount idleThreadPtr = some (.tcb x) ∧
    x.tcbState = .idleThreadState ∧ x.tcbSchedContext = some idleScPtr := by
  unfold initKheapAt
  simp [Function.update_apply, idleT_ne_gpt, idleT_ne_idleSc]

theorem init_idleSc_ex : ∃ y : SchedContext, initKheapAt initIrqNodePtr fl4IrqCount idleScPtr = some (.schedContext y 0) ∧
    y.scTcb = some idleThreadPtr := by
  unfold initKheapAt
  simp [Function.update_apply, idleSc_ne_gpt]

/-! ## `SInvXA` -/

theorem sg_rq (v : Var) (d : Domain) (p : Priority) : (sg v).readyQueues d p = [] := rfl
theorem sg_rl (v : Var) : (sg v).releaseQueue = [] := rfl
theorem sg_ct (v : Var) : (sg v).consumedTime = 0 := rfl

/-- Every TCB of the scenario is `tS`, `tR` or the idle thread, with no fault, and caps as listed. -/
theorem tcb_cases (v : Var) {t : ObjRef} {x : Tcb} (h : kh v t = some (.tcb x)) :
    (t = tS ∧ x = tcbS v) ∨ (t = tR ∧ x = tcbR v) ∨
    (t = idleThreadPtr ∧ x.tcbState = .idleThreadState ∧ x.tcbSchedContext = some idleScPtr ∧
      x.tcbFault = none ∧ x.tcbBoundNotification = none ∧ x.tcbCtable = .nullCap ∧ x.tcbVtable = .nullCap ∧
      x.tcbIpcframe = .nullCap ∧ x.tcbFaultHandler = .nullCap ∧ x.tcbTimeoutHandler = .nullCap ∧
      x.tcbExt.tcbStage2 = .nullCap ∧ x.tcbExt.tcbHighVSpace = .nullCap ∧ x.tcbArch.tcbVcpu = none ∧
      x.tcbExt.tcbRunVcpu = none) := by
  rcases kh_cases v t with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [hk] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨e, y, e2, hs, hsc, hf, hb, c1, c2, c3, c4, c5, c6, c7, av, rv⟩ | ⟨e, y, e2, -⟩ |
      ⟨e, e2⟩
    · cases e
    · cases e2
      exact Or.inr (Or.inr ⟨e, hs, hsc, hf, hb, c1, c2, c3, c4, c5, c6, c7, av, rv⟩)
    · cases e2
    · cases e2

theorem wf0 : wellFormedCnodeN 0 (emptyCnode 0) := by
  unfold wellFormedCnodeN emptyCnode
  ext x
  simp [dom]

theorem irqNode_sg (v : Var) : IrqNodeFl4 (sg v) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j _ _ e
    exact irq_inj e
  · intro irq hirq
    exact ⟨emptyCnode 0, kh_node v irq hirq, wf0⟩
  · rintro irq hirq n ⟨cs, hk, -⟩
    have h1 : (sg v).kheap ((sg v).interruptIrqNode irq) = none := kh_nodeOut v irq hirq
    rw [h1] at hk
    cases hk

theorem notNodeCap {v : Var} {a : Cap} (h : ∀ r n g, a = .cnodeCap r n g → ∃ k, k < 16 ∧ r = aW k) :
    ¬ NodeCapA (sg v).interruptIrqNode a := by
  rintro ⟨irq, -, n, g, e⟩
  obtain ⟨k, hk, hr⟩ := h _ _ _ e
  exact aW_ne_irq hk irq hr

theorem notNodeNull (v : Var) : ¬ NodeCapA (sg v).interruptIrqNode .nullCap :=
  notNodeCap fun r n g e => by cases e

theorem specIrq (v : Var) : SpecIrqA (sg v) where
  node := irqNode_sg v
  slot := by
    intro irq hirq o b a h hc
    have h1 : (sg v).kheap ((sg v).interruptIrqNode irq) = some (.cnode 0 (emptyCnode 0)) := kh_node v irq hirq
    rw [h1] at h
    cases h
    have hc' : emptyCnode 0 b = some a := hc
    unfold emptyCnode at hc'
    split_ifs at hc'
    cases hc'
    exact Or.inl rfl
  ref := by
    intro p o b a h hc
    have h' : kh v p = some o := h
    rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
      ⟨-, -, -, -, -, -, -, hk⟩
    · rw [hk] at h'; cases h'
      rcases tcbCnodeMap_some (show tcbCnodeMap (tcbS v) b = some a from hc) with e | e | e | e | e | e | e <;>
        (rw [e]; first
          | exact notNodeCap fun r n g e' => ⟨7, by norm_num, by cases e'; rfl⟩
          | exact notNodeNull v)
    · rw [hk] at h'; cases h'
      rcases tcbCnodeMap_some (show tcbCnodeMap (tcbR v) b = some a from hc) with e | e | e | e | e | e | e <;>
        (rw [e]; exact notNodeNull v)
    · rw [hk] at h'; cases h'; cases hc
    · rw [hk] at h'; cases h'; cases hc
    · rw [hk] at h'; cases h'; cases hc
    · rw [hk] at h'; cases h'; cases hc
    · rw [hk] at h'; cases h'
      have hc' : cnContents b = some a := hc
      unfold cnContents at hc'
      split_ifs at hc'
      cases hc'
      refine notNodeCap fun r n g e' => ?_
      exfalso
      unfold cnCap at e'
      split at e' <;> cases e'
    · rw [hk] at h'
      rcases init_cases h' with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -⟩ | ⟨-, y, e2, -⟩ |
        ⟨-, e2⟩
      · cases e
        have hc' : emptyCnode 0 b = some a := hc
        unfold emptyCnode at hc'
        split_ifs at hc'
        cases hc'
        exact notNodeNull v
      · cases e2
        rcases tcbCnodeMap_some (show tcbCnodeMap y b = some a from hc) with e | e | e | e | e | e | e <;>
          (rw [e]; first | (rw [c1]; exact notNodeNull v) | (rw [c2]; exact notNodeNull v) |
            (rw [c3]; exact notNodeNull v) | (rw [c4]; exact notNodeNull v) | (rw [c5]; exact notNodeNull v) |
            (rw [c6]; exact notNodeNull v) | (rw [c7]; exact notNodeNull v))
      · cases e2; cases hc
      · cases e2; cases hc

theorem sinv (v : Var) : SInvXA (sg v) mc 1 where
  mc := mc_wf
  view := rfl
  curTcb := ⟨tcbS v, kh_tS v⟩
  idleTcb := by
    obtain ⟨x, hx, hs, -⟩ := init_idleT_ex
    exact ⟨x, by show kh v idleThreadPtr = _; rw [kh_idleT]; exact hx, hs⟩
  onlyIdle := by
    intro t x h hs
    rcases tcb_cases v h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨e, -⟩
    · simp [tcbS, baseTcb] at hs
    · cases v <;> simp [tcbR, baseTcb] at hs
    · exact ⟨0, by omega, e⟩
  idleSc := by
    obtain ⟨x, hx, -, hsc⟩ := init_idleT_ex
    obtain ⟨y, hy, hyt⟩ := init_idleSc_ex
    exact ⟨x, y, 0, by show kh v idleThreadPtr = _; rw [kh_idleT]; exact hx, hsc,
      by show kh v idleScPtr = _; rw [kh_idleSc]; exact hy, hyt⟩
  curSc := ⟨scObj v, 0, kh_scS v⟩
  ctQ := fun _ d p h => by simp [sg_rq] at h
  idleQ := fun d p c _ h => by simp [sg_rq] at h
  rq := fun d p t h => by simp [sg_rq] at h
  rls := fun t h => by simp [sg_rl] at h
  rpos := by
    intro p y k h hact
    rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
      ⟨-, -, -, -, -, -, -, hk⟩
    · rw [show (sg v).kheap tS = kh v tS from rfl, hk] at h; cases h
    · rw [show (sg v).kheap tR = kh v tR from rfl, hk] at h; cases h
    · rw [show (sg v).kheap scS = kh v scS from rfl, hk] at h
      cases h
      simp [scObj]
    · rw [show (sg v).kheap ep = kh v ep from rfl, hk] at h; cases h
    · rw [show (sg v).kheap nt = kh v nt from rfl, hk] at h; cases h
    · rw [show (sg v).kheap rp = kh v rp from rfl, hk] at h; cases h
    · rw [show (sg v).kheap cn = kh v cn from rfl, hk] at h; cases h
    · rw [show (sg v).kheap p = kh v p from rfl, hk] at h
      rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -, -, -, hne⟩ | ⟨-, e2⟩
      · cases e
      · cases e2
      · cases e2; exact hne
      · cases e2
  irqN := specIrq v
  zc := fun t x _ _ h => by simp [sg_rl] at h
  rlsRun := fun t h => by simp [sg_rl] at h
  curScReady := fun h => absurd (sg_ct v) h
  faultSt := by
    intro t x h hf
    exfalso
    rcases tcb_cases v h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, hf', -⟩
    · simp [tcbS, baseTcb] at hf
    · simp [tcbR, baseTcb] at hf
    · exact hf hf'
/-! ## The policy (`S` = `true` the subject, `B` = `false` the bystander) -/

/-- Labels: `tR`, `ep`, `nt`, `rp` belong to the bystander `B`; everything else to the subject `S`. -/
def labelOf (p : ObjRef) : Bool := !decide (p = tR ∨ p = ep ∨ p = nt ∨ p = rp)

/-- Reflexive edges for every authority except `B`'s `grant`, plus the cross edges the scenario needs (`S` calls and
signals `B`'s objects, replies to `B`; `B` may reply to `S`), closed under `PolicyWf`. -/
def pol : AuthGraph Bool := {x : Bool × Auth × Bool |
  (x.1 = x.2.2 ∧ ¬ (x.1 = false ∧ x.2.1 = Auth.grant)) ∨
  x = (true, Auth.syncSend, false) ∨ x = (true, Auth.call, false) ∨ x = (true, Auth.reset, false) ∨
  x = (true, Auth.notify, false) ∨ x = (true, Auth.reply, false) ∨ x = (false, Auth.reply, true) ∨
  x = (true, Auth.deleteDerived, false) ∨ x = (false, Auth.deleteDerived, true)}

def aag : PASA Bool :=
  { objAbs := labelOf, asidAbs := fun _ => true, irqAbs := fun _ => true, policy := pol, subject := true,
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True,
    mayChangeDomains := True, domainAbs := fun _ => Set.univ }

theorem polWf : aag.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a' h
    cases a' <;> simp [aag, pol] at h ⊢
  · intro a
    simp [aag, pol]
  · intro s r ep h1 h2
    cases s <;> cases r <;> cases ep <;> simp [aag, pol] at h1 h2 ⊢
  · intro _ i n h
    simp [aag, pol]
  · intro s ep h
    cases s <;> cases ep <;> simp [aag, pol] at h ⊢
  · intro s r ep h1 h2
    cases s <;> cases r <;> cases ep <;> simp [aag, pol] at h1 h2 ⊢
  · intro s r h
    cases s <;> cases r <;> simp [aag, pol] at h ⊢
  · intro l1 l2 l3 h1 h2
    cases l1 <;> cases l2 <;> cases l3 <;> simp [aag, pol] at h1 h2 ⊢
  · intro s r ep h1 h2 h3
    cases s <;> cases r <;> cases ep <;> simp [aag, pol] at h1 h2 h3 ⊢
  · intro t n sc h1 h2
    cases t <;> cases n <;> cases sc <;> simp [aag, pol] at h1 h2 ⊢
  · intro _ l n h
    cases l <;> cases n <;> simp [aag, pol] at h ⊢
  · intro _ d
    simp [aag]

theorem labelOf_tS : labelOf tS = true := by simp [labelOf]
theorem labelOf_tR : labelOf tR = false := by simp [labelOf]
theorem labelOf_scS : labelOf scS = true := by simp [labelOf]
theorem labelOf_ep : labelOf ep = false := by simp [labelOf]
theorem labelOf_nt : labelOf nt = false := by simp [labelOf]
theorem labelOf_rp : labelOf rp = false := by simp [labelOf]
theorem labelOf_cn : labelOf cn = true := by simp [labelOf]

theorem labelOf_irq (irq : Irq) : labelOf (initIrqNodePtr + (ucast 64 irq <<< cteLevelBits)) = true := by
  have a1 := aW_ne_irq (k := 1) (by norm_num) irq
  have a4 := aW_ne_irq (k := 4) (by norm_num) irq
  have a5 := aW_ne_irq (k := 5) (by norm_num) irq
  have a6 := aW_ne_irq (k := 6) (by norm_num) irq
  simp [labelOf, a1, a4, a5, a6]

/-- The caps of the scenario (the subject's slots). -/
def epCapV : Cap := .endpointCap ep 0 {Rights.allowWrite, Rights.allowGrantReply}
def ntCapV : Cap := .notificationCap nt 0 {Rights.allowWrite}
def rpCapV : Cap := .replyCap rp {}

theorem capsCases (v : Var) {ptr : CslotPtr} {cap : Cap} (h : capsOfState (sg v) ptr = some cap) :
    cap = .nullCap ∨ (ptr.1 = tS ∧ cap = .cnodeCap cn 3 []) ∨
    (ptr.1 = cn ∧ (cap = epCapV ∨ cap = ntCapV ∨ cap = rpCapV)) := by
  unfold capsOfState at h
  have h' : ∃ o, kh v ptr.1 = some o ∧ capOf o ptr.2 = some cap := by
    cases hk : kh v ptr.1 with
    | none => simp [show (sg v).kheap ptr.1 = kh v ptr.1 from rfl, hk] at h
    | some o => exact ⟨o, rfl, by simpa [show (sg v).kheap ptr.1 = kh v ptr.1 from rfl, hk] using h⟩
  obtain ⟨o, hk, hc⟩ := h'
  rcases kh_cases v ptr.1 with ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ |
    ⟨-, -, -, -, -, -, -, hk'⟩
  · rw [hk'] at hk; cases hk
    rcases tcbCnodeMap_some hc with c | c | c | c | c | c | c <;> simp [tcbS, baseTcb] at c <;>
      first | exact Or.inl c | exact Or.inr (Or.inl ⟨e, c⟩)
  · rw [hk'] at hk; cases hk
    rcases tcbCnodeMap_some hc with c | c | c | c | c | c | c <;> simp [tcbR, baseTcb] at c <;> exact Or.inl c
  · rw [hk'] at hk; cases hk; cases hc
  · rw [hk'] at hk; cases hk; cases hc
  · rw [hk'] at hk; cases hk; cases hc
  · rw [hk'] at hk; cases hk; cases hc
  · rw [hk'] at hk; cases hk
    have hc' : cnContents ptr.2 = some cap := hc
    unfold cnContents at hc'
    split_ifs at hc'
    cases hc'
    unfold cnCap
    split
    · exact Or.inr (Or.inr ⟨e, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨e, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr ⟨e, Or.inr (Or.inr rfl)⟩)
    · exact Or.inl rfl
  · rw [hk'] at hk
    rcases init_cases hk with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -⟩ | ⟨-, y, e2, -⟩ |
      ⟨-, e2⟩
    · cases e
      have hc' : emptyCnode 0 ptr.2 = some cap := hc
      unfold emptyCnode at hc'
      split_ifs at hc'
      cases hc'
      exact Or.inl rfl
    · cases e2
      rcases tcbCnodeMap_some hc with c | c | c | c | c | c | c <;>
        (first | (rw [c1] at c; exact Or.inl c) | (rw [c2] at c; exact Or.inl c) | (rw [c3] at c; exact Or.inl c) |
          (rw [c4] at c; exact Or.inl c) | (rw [c5] at c; exact Or.inl c) | (rw [c6] at c; exact Or.inl c) |
          (rw [c7] at c; exact Or.inl c))
    · cases e2; cases hc
    · cases e2; cases hc

/-! ## Object cases -/

theorem sc_cases (v : Var) {p : ObjRef} {y : SchedContext} {k : Nat} (h : kh v p = some (.schedContext y k)) :
    (p = scS ∧ y = scObj v) ∨ (p = idleScPtr ∧ y.scTcb = some idleThreadPtr ∧ y.scNtfn = none ∧ y.scReplies = [] ∧
      y.scRefills ≠ []) := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨e, y2, e2, h1, h2, h3, h4⟩ | ⟨-, e2⟩
    · cases e
    · cases e2
    · cases e2; exact Or.inr ⟨e, h1, h2, h3, h4⟩
    · simp [globalPtObj] at e2

theorem ntfn_cases (v : Var) {p : ObjRef} {z : Notification} (h : kh v p = some (.notification z)) :
    p = nt ∧ z = ntObj v := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -⟩ | ⟨-, e2⟩ <;>
      first | cases e | cases e2 | simp [globalPtObj] at e2

theorem ep_cases (v : Var) {p : ObjRef} {z : Endpoint} (h : kh v p = some (.endpoint z)) : p = ep ∧ z = epObj v := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -⟩ | ⟨-, e2⟩ <;>
      first | cases e | cases e2 | simp [globalPtObj] at e2

theorem rp_cases (v : Var) {p : ObjRef} {z : Reply} (h : kh v p = some (.reply z)) : p = rp ∧ z = rpObj v := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -⟩ | ⟨-, e2⟩ <;>
      first | cases e | cases e2 | simp [globalPtObj] at e2

/-! ## `PasRefined` -/

theorem labelOf_far {p : ObjRef} (h1 : p ≠ tR) (h4 : p ≠ ep) (h5 : p ≠ nt) (h6 : p ≠ rp) : labelOf p = true := by
  simp [labelOf, h1, h4, h5, h6]

theorem labelOf_idleT : labelOf idleThreadPtr = true :=
  labelOf_far (aW_ne_idleT (k := 1) (by norm_num)).symm (aW_ne_idleT (k := 4) (by norm_num)).symm
    (aW_ne_idleT (k := 5) (by norm_num)).symm (aW_ne_idleT (k := 6) (by norm_num)).symm

theorem labelOf_idleSc : labelOf idleScPtr = true :=
  labelOf_far (aW_ne_idleSc (k := 1) (by norm_num)).symm (aW_ne_idleSc (k := 4) (by norm_num)).symm
    (aW_ne_idleSc (k := 5) (by norm_num)).symm (aW_ne_idleSc (k := 6) (by norm_num)).symm

theorem pol_refl (l : Bool) (a : Auth) (h : ¬ (l = false ∧ a = .grant)) : (l, a, l) ∈ pol := Or.inl ⟨rfl, h⟩

theorem pol_TT (a : Auth) : (true, a, true) ∈ pol := pol_refl true a (by simp)

theorem pol_BB (a : Auth) (h : a ≠ .grant) : (false, a, false) ∈ pol := pol_refl false a (by simp [h])

theorem tcbOf_kh {v : Var} {t : ObjRef} {x : Tcb} (h : tcbOf (sg v) t = some x) : kh v t = some (.tcb x) := by
  unfold tcbOf at h
  cases hk : (sg v).kheap t with
  | none => rw [hk] at h; cases h
  | some o =>
    rw [hk] at h
    cases o <;> simp at h
    subst h
    exact hk

theorem no_vcpu (v : Var) (p : ObjRef) (vc : Vcpu) : kh v p ≠ some (.archObj (.vcpu vc)) := by
  intro h
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, hk⟩
  all_goals first | (rw [hk] at h; cases h; done) | skip
  rw [hk] at h
  rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -⟩ | ⟨-, y, e2, -⟩ | ⟨-, e2⟩
  · cases e
  · cases e2
  · cases e2
  · simp [globalPtObj] at e2

theorem pas (v : Var) : PasRefined aag (sg v) where
  wf := polWf
  irqMap := fun i => labelOf_irq i
  domMap := fun _ _ _ => Set.mem_univ _
  objs := by
    intro x a y h
    cases h with
    | caps ptr cap _ _ h1 h2 h3 =>
      rcases capsCases v h1 with hn | ⟨he, hc⟩ | ⟨he, hc⟩
      · subst hn; simp [objRefsAc, objRefs] at h2
      · subst hc
        simp only [objRefsAc, objRefs, Set.mem_singleton_iff] at h2
        subst h2
        simp only [aag, he, labelOf_tS, labelOf_cn]
        exact pol_TT a
      · simp only [aag, he, labelOf_cn]
        rcases hc with rfl | rfl | rfl
        · simp only [objRefsAc, objRefs, epCapV, Set.mem_singleton_iff] at h2
          subst h2
          simp [capAuthConferred, capRightsToAuth, epCapV] at h3
          rw [labelOf_ep]
          rcases h3 with rfl | rfl | rfl <;> simp [pol]
        · simp only [objRefsAc, objRefs, ntCapV, Set.mem_singleton_iff] at h2
          subst h2
          simp [capAuthConferred, capRightsToAuth, ntCapV] at h3
          rw [labelOf_nt]
          rcases h3 with rfl | rfl <;> simp [pol]
        · simp only [objRefsAc, objRefs, rpCapV, Set.mem_singleton_iff] at h2
          subst h2
          simp [capAuthConferred, replyCapRightsToAuth, rpCapV] at h3
          rw [labelOf_rp]
          subst h3
          simp [pol]
    | untyped ptr cap _ h1 h2 =>
      rcases capsCases v h1 with hn | ⟨he, hc⟩ | ⟨he, hc⟩
      · subst hn; simp [untypedRange] at h2
      · subst hc; simp [untypedRange] at h2
      · rcases hc with rfl | rfl | rfl <;> simp [untypedRange, epCapV, ntCapV, rpCapV] at h2
    | threadSt _ _ st _ h1 h2 =>
      have h1' : ∃ x', tcbOf (sg v) x = some x' ∧ x'.tcbState = st := by
        cases hq : tcbOf (sg v) x with
        | none => simp [tcbStates, hq] at h1
        | some x' => exact ⟨x', rfl, by simpa [tcbStates, hq] using h1⟩
      obtain ⟨x', hx, hs⟩ := h1'
      rcases tcb_cases v (tcbOf_kh hx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs', -⟩
      · simp [tcbS, baseTcb] at hs; subst hs; simp [tcbStToAuth] at h2
      · cases v <;> simp [tcbR, baseTcb] at hs <;> subst hs <;> simp [tcbStToAuth] at h2
        · obtain ⟨rfl, rfl⟩ := h2
          simp only [aag, labelOf_tR, labelOf_ep]; exact pol_BB _ (by simp)
        · obtain ⟨rfl, rfl⟩ := h2
          simp only [aag, labelOf_tR, labelOf_nt]; exact pol_BB _ (by simp)
      · rw [hs'] at hs; subst hs; simp [tcbStToAuth] at h2
    | bound _ _ _ h1 h2 =>
      obtain ⟨t, ht, hb⟩ := h1
      rcases tcb_cases v (tcbOf_kh ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, hb', -⟩
      · simp [tcbS, baseTcb] at hb
      · cases v <;> simp [tcbR, baseTcb] at hb
        subst hb
        simp only [aag, labelOf_tR, labelOf_nt]
        rcases h2 with rfl | rfl | rfl <;> exact pol_BB _ (by simp)
      · rw [hb'] at hb; cases hb
    | cdt slot slot' h1 => simp [sg, initAStFl4, initAStAt, initASt, initCdt] at h1
    | cdtDel slot slot' h1 => simp [sg, initAStFl4, initAStAt, initASt, initCdt] at h1
    | hrefTcb _ _ h1 =>
      obtain ⟨t', ht, hb⟩ := h1
      rcases tcb_cases v (tcbOf_kh ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩
      · simp [tcbS, baseTcb, initArchTcb] at hb
      · simp [tcbR, baseTcb, initArchTcb] at hb
      · rw [hv] at hb; cases hb
    | hrefVcpu _ _ h1 =>
      obtain ⟨c, hc, -⟩ := h1
      exact absurd hc (no_vcpu v x c)
    | runTcb _ _ h1 =>
      obtain ⟨t', ht, hb⟩ := h1
      rcases tcb_cases v (tcbOf_kh ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩
      · simp [tcbS, baseTcb, ExtTcb.default] at hb
      · simp [tcbR, baseTcb, ExtTcb.default] at hb
      · rw [hv] at hb; cases hb
    | runVcpu _ _ h1 =>
      obtain ⟨c, hc, -⟩ := h1
      exact absurd hc (no_vcpu v x c)
    | scTcb _ _ h1 =>
      obtain ⟨s, n, hs, ht⟩ := h1
      have hs' : kh v x = some (.schedContext s n) := hs
      rcases sc_cases v hs' with ⟨rfl, rfl⟩ | ⟨rfl, h1', -⟩
      · simp [scObj] at ht; subst ht
        simp only [aag, labelOf_scS, labelOf_tS]; exact pol_TT _
      · rw [h1'] at ht; cases ht
        simp only [aag]; rw [labelOf_idleSc, labelOf_idleT]; exact pol_TT _
    | tcbSc _ _ h1 =>
      obtain ⟨x', ht, hs⟩ := h1
      rcases tcb_cases v (tcbOf_kh ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, hsc, -⟩
      · simp [tcbS, baseTcb] at hs; subst hs
        simp only [aag, labelOf_scS, labelOf_tS]; exact pol_TT _
      · simp [tcbR, baseTcb] at hs
      · rw [hsc] at hs; cases hs
        simp only [aag, labelOf_idleSc, labelOf_idleT]; exact pol_TT _
    | ntfnSc _ _ h1 =>
      obtain ⟨z, hz, hs⟩ := h1
      have hz' : kh v x = some (.notification z) := hz
      obtain ⟨-, rfl⟩ := ntfn_cases v hz'
      cases v <;> simp [ntObj] at hs
    | replyCapTcb ptr r _ h1 =>
      obtain ⟨r', hc, rep, hr, ht⟩ := h1
      rcases capsCases v hc with hn | ⟨he, hc'⟩ | ⟨he, hc'⟩
      · cases hn
      · cases hc'
      · simp only [aag, he, labelOf_cn]
        rcases hc' with e | e | e
        · cases e
        · cases e
        · simp only [rpCapV, Cap.replyCap.injEq] at e
          obtain ⟨rfl, -⟩ := e
          have hr' : kh v rp = some (.reply rep) := hr
          rw [kh_rp] at hr'
          cases hr'
          cases v <;> simp [rpObj] at ht <;> subst ht <;> simp [labelOf_tR, pol]
  asids := by
    intro l a l' h
    cases h with
    | asid ptr ac asid h1 h2 =>
      rcases capsCases v h1 with hn | ⟨he, hc⟩ | ⟨he, hc⟩
      · cases hn
      · cases hc
      · rcases hc with e | e | e <;> cases e
    | pool asid pp h1 h2 => simp [sg, initAStFl4, initAStAt, initASt, initArchState] at h1
  irqs := by
    intro l a l' h
    cases h with
    | controlled ptr cap irq h1 h2 =>
      rcases capsCases v h1 with hn | ⟨he, hc⟩ | ⟨he, hc⟩
      · subst hn; simp [capIrqsControlled] at h2
      · subst hc; simp [capIrqsControlled] at h2
      · rcases hc with rfl | rfl | rfl <;> simp [capIrqsControlled, epCapV, ntCapV, rpCapV] at h2

/-! ## `AcInvA` -/

theorem init_caps_null {a : ObjRef} {o : KernelObject} {b : CnodeIndex} {c : Cap}
    (h : initKheapAt initIrqNodePtr fl4IrqCount a = some o) (hc : capOf o b = some c) : c = .nullCap := by
  rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -⟩ | ⟨-, y, e2, -⟩ |
    ⟨-, e2⟩
  · cases e
    have hc' : emptyCnode 0 b = some c := hc
    unfold emptyCnode at hc'
    split_ifs at hc'
    cases hc'
    rfl
  · cases e2
    rcases tcbCnodeMap_some (show tcbCnodeMap y b = some c from hc) with e | e | e | e | e | e | e <;>
      first | (rw [c1] at e; exact e) | (rw [c2] at e; exact e) | (rw [c3] at e; exact e) | (rw [c4] at e; exact e) |
        (rw [c5] at e; exact e) | (rw [c6] at e; exact e) | (rw [c7] at e; exact e)
  · cases e2; cases hc
  · cases e2; cases hc

theorem sg_orig (v : Var) (sl : CslotPtr) : (sg v).isOriginalCap sl = false := by
  obtain ⟨a, b⟩ := sl
  show initIocAt initIrqNodePtr fl4IrqCount (a, b) = false
  unfold initIocAt
  rw [decide_eq_false_iff_not]
  rintro ⟨o, ho, c, hc, hne⟩
  exact hne (init_caps_null ho hc)

theorem acInvA (v : Var) : AcInvA (sg v) mc 1 where
  sinv := sinv v
  cdtSlot := fun sl q h => by simp [sg, initAStFl4, initAStAt, initASt, initCdt] at h
  cdtOrig := fun sl q h => by simp [sg, initAStFl4, initAStAt, initASt, initCdt] at h
  origSlot := fun sl h => by rw [sg_orig] at h; cases h
  nullOrig := fun sl _ _ => sg_orig v sl
  capOk := by
    intro sl cap _ hc
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · subst hn; trivial
    · subst hc'
      refine ⟨⟨by norm_num, by norm_num, by simp⟩, cnContents, ?_⟩
      exact kh_cn v
    · rcases hc' with rfl | rfl | rfl <;> trivial

/-! ## `AcInvQA`, `AcInvQcapA`, `AcInvQrA` -/

theorem acInvQ (v : Var) : AcInvQA (sg v) where
  blkEp := by
    intro t x e h hb
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩
    · simp [tcbS, baseTcb, epBlocked] at hb
    · cases v <;> simp [tcbR, baseTcb, epBlocked] at hb
      subst hb
      exact ⟨epObj .call, kh_ep .call, by simp [epObj, Endpoint.epQueue]⟩
    · rw [hs] at hb; simp [epBlocked] at hb
  blkNtfn := by
    intro t x n h hb
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩
    · simp [tcbS, baseTcb] at hb
    · cases v <;> simp [tcbR, baseTcb] at hb
      subst hb
      exact ⟨ntObj .ntfn, [tR], kh_nt .ntfn, rfl, by simp⟩
    · rw [hs] at hb; cases hb
  tcbBound := by
    intro t x n h hb
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, hb', -⟩
    · simp [tcbS, baseTcb] at hb
    · cases v <;> simp [tcbR, baseTcb] at hb
      subst hb
      exact ⟨ntObj .ntfn, kh_nt .ntfn, rfl⟩
    · rw [hb'] at hb; cases hb
  tcbSc := by
    intro t x sc h hs
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, hsc, -⟩
    · simp [tcbS, baseTcb] at hs; subst hs
      exact ⟨scObj v, 0, kh_scS v, rfl⟩
    · simp [tcbR, baseTcb] at hs
    · rw [hsc] at hs; cases hs
      obtain ⟨y, hy, hyt⟩ := init_idleSc_ex
      exact ⟨y, 0, by show kh v idleScPtr = _; rw [kh_idleSc]; exact hy, hyt⟩
  scTcb := by
    intro sc y k t h ht
    rcases sc_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, h1, -⟩
    · simp [scObj] at ht; subst ht
      exact ⟨tcbS v, kh_tS v, rfl⟩
    · rw [h1] at ht; cases ht
      obtain ⟨x, hx, -, hsc⟩ := init_idleT_ex
      exact ⟨x, by show kh v idleThreadPtr = _; rw [kh_idleT]; exact hx, hsc⟩
  scNtfn := by
    intro sc y k n h hne hn
    rcases sc_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, -, h2, -⟩
    · simp [scObj, defaultSchedContext] at hn
    · rw [h2] at hn; cases hn
  tcbReply := by
    intro t x r h hb
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩
    · simp [tcbS, baseTcb] at hb
    · cases v <;> simp [tcbR, baseTcb] at hb <;> subst hb
      · exact ⟨rpObj .call, kh_rp .call, rfl⟩
      · exact ⟨rpObj .reply, kh_rp .reply, rfl⟩
    · rw [hs] at hb; simp at hb

theorem acInvQcap (v : Var) : AcInvQcapA (sg v) where
  epCap := by
    intro sl p b r _ hc
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e <;> simp [epCapV, ntCapV, rpCapV] at e
      obtain ⟨rfl, -, -⟩ := e
      refine ⟨epObj v, kh_ep v, ?_⟩
      intro u hu
      cases v <;> simp [epObj, Endpoint.epQueue] at hu
      subst hu
      exact ⟨tcbR .call, kh_tR .call, rp, ⟨false⟩, rfl⟩
  ntfnCap := by
    intro sl p b r _ hc
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e <;> simp [epCapV, ntCapV, rpCapV] at e
      obtain ⟨rfl, -, -⟩ := e
      refine ⟨ntObj v, kh_nt v, ?_, ?_⟩
      · intro q hq u hu
        cases v <;> simp [ntObj] at hq
        subst hq
        simp at hu; subst hu
        exact ⟨tcbR .ntfn, kh_tR .ntfn, rfl⟩
      · intro t ht
        cases v <;> simp [ntObj] at ht
        subst ht
        exact ⟨tcbR .ntfn, kh_tR .ntfn, rfl⟩
  replyCap := by
    intro sl r rr _ hc
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e <;> simp [epCapV, ntCapV, rpCapV] at e
      obtain ⟨rfl, -⟩ := e
      refine ⟨rpObj v, kh_rp v, ?_⟩
      intro t ht
      cases v <;> simp [rpObj] at ht <;> subst ht
      · exact ⟨tcbR .call, kh_tR .call, Or.inr ⟨ep, ⟨false⟩, rfl⟩⟩
      · exact ⟨tcbR .reply, kh_tR .reply, Or.inl rfl⟩

theorem acInvQr (v : Var) : AcInvQrA (sg v) where
  scStack := by
    intro sc y k h
    rcases sc_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, -, -, h3, -⟩
    · cases v <;> simp [scObj]
      exact ⟨rpObj .reply, kh_rp .reply, rfl⟩
    · rw [h3]; simp
  scStackUniq := by
    intro sc y k sc' y' k' r h h' hr hr'
    rcases sc_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, -, -, h3, -⟩
    · rcases sc_cases v h' with ⟨rfl, rfl⟩ | ⟨rfl, -, -, h3', -⟩
      · rfl
      · rw [h3'] at hr'; cases hr'
    · rw [h3] at hr; cases hr
  tcbReplySc := by
    intro t x r z p h hb hz hp
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -⟩
    · simp [tcbS, baseTcb] at hb
    · cases v <;> simp [tcbR, baseTcb] at hb <;> subst hb
      · have hz' : kh .call rp = some (.reply z) := hz
        rw [kh_rp] at hz'; cases hz'
        simp [rpObj] at hp
      · have hz' : kh .reply rp = some (.reply z) := hz
        rw [kh_rp] at hz'; cases hz'
        simp [rpObj] at hp; subst hp
        exact ⟨scObj .reply, 0, kh_scS .reply, by simp [scObj]⟩
    · rw [hs] at hb; simp at hb
  capReplySc := by
    intro sl r rr z p _ hc hz hp
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e <;> simp [epCapV, ntCapV, rpCapV] at e
      obtain ⟨rfl, -⟩ := e
      have hz' : kh v rp = some (.reply z) := hz
      rw [kh_rp] at hz'; cases hz'
      cases v <;> simp [rpObj] at hp <;> subst hp
      exact ⟨scObj .reply, 0, kh_scS .reply, by simp [scObj]⟩

end

end Fl4ProofsA64.P4.WitIpc
