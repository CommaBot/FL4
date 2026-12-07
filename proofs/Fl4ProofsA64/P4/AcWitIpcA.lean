/-
P4 (DESIGN.md §9), S3b, AArch64: **`σ_ipc`, a self-contained pure-spec IPC scenario** (Architect ruling A′: the
branch-coverage witness; the *joint* Rust + P4 witness is `wit_syscall_integrityA` at `w1`, built with S3b's syscall top).

**The state.** `sg v` is FL4's initial state `initAStFl4` (idle thread, idle SC, the 5376 IRQ-node CNodes) plus: `tS`
(current, running, subject label `S`, owns the SC `scS`), `tR` (label `B`, the bystander), the endpoint `ep`, the
notification `nt`, the Reply object `rp` (all three `B`), the Reply object `rs` (label `S`), and the CNode `cn` (label
`S`) holding the subject's endpoint cap (`write` + `grantReply`: `syncSend`, `call`), notification cap (`write`: `notify`,
`ntfnBind`) and the cap of its own Reply object `rs` (rights `{}`: no `Grant`).  **S0 delta 2 (G2)**: a Reply object carries the
label of the thread that receives on it and of the holder of its cap, so the bystander server `tR` reserves `rp` (label `B`)
in the `call` variant and the subject server `tS` replies through `rs` (label `S`, held by `cn`) in the `reply` variant.
Three variants `v` of `tR`'s state, one proof script for all three:
* `call`  — `tR` waits on `ep` with `rp` reserved (the Call + SC-donation branch);
* `reply` — `tR` is blocked on `rs` and `scS` was donated to `tS` (the Reply branch: `tS` replies on `rs`);
* `ntfn`  — `tR` waits on `nt` and is bound to it (the signal / timer-wake branch).

**What is proved** (no premises, no sorry): `sinv` (`SInvXA`, with `IrqNodeFl4` for FL4's 5376 IRQs: `irqNode_sg`,
`specIrq`), `polWf` (`PolicyWf` of the two-label policy `pol`, with `mayChangeDomains`, `mayFireTimers`, `maySendIrqs`),
`pas` (`PasRefined`: every `StateObjsToPolicy` constructor), `acInvA`, `acInvQ`, `acInvQcap`, `acInvQr`, `sigInv`
(S1's `SigInv` for `{nt}`).  **Branches**: `call_exercise` (`tcbCallDonate` + `ep` + `replyLink`), `reply_exercise`
(`tcbReply` + `replyDrop` on `rs`; the SC hand-back is a write of an owned SC), `signal_exercise` (`tcbNtfnWake` + `ntfn`) each show `Integrity` of
a concrete post state that changes the bystander's TCB, endpoint, notification and Reply object; `bystander_isolated`: a
change of the bystander's priority is not an `Integrity` step.

**Honest coverage.** This is *not* a Rust-related world: the P3 `JStage3EntryA` premise and the P4 premises are
witnessed together only at `w1` (the syscall witness, S3b); the three branches are witnessed here, at `σ_ipc`, which no
P3 record relates.  No IRQ handler is bound to `nt` (IRQ-handler branches are witnessed by S1's `wit_irq_integrityA`).
-/
import Fl4ProofsA64.P4.AcInvQA
import Fl4ProofsA64.P4.AcCsLookup
import Fl4ProofsA64.P4.AcSignal3
import Fl4ProofsA64.P4.AcNeg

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
abbrev rs : ObjRef := aW 8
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
      | .reply => .blockedOnReply rs
      | .ntfn => .blockedOnNotification nt,
    tcbBoundNotification := match v with
      | .ntfn => some nt
      | _ => none }

def scObj (v : Var) : SchedContext :=
  { defaultSchedContext with
    scTcb := some tS, scBudget := 10, scPeriod := 20, scRefillMax := 2,
    scRefills := [{ rTime := 0, rAmount := 10 }],
    scReplies := match v with
      | .reply => [rs]
      | _ => [] }

def epObj (v : Var) : Endpoint :=
  match v with
  | .call => .recvEP [tR]
  | _ => .idleEP

def ntObj (v : Var) : Notification :=
  match v with
  | .ntfn => { ntfnObj := .waitingNtfn [tR], ntfnBoundTcb := some tR, ntfnSc := none }
  | _ => { ntfnObj := .idleNtfn, ntfnBoundTcb := none, ntfnSc := none }

/-- The Reply object of the bystander server `tR` (label `B`), reserved by `tR` in the `call` variant. -/
def rpObj (v : Var) : Reply :=
  match v with
  | .call => { replyTcb := some tR, replySc := none }
  | _ => { replyTcb := none, replySc := none }

/-- The Reply object of the subject server `tS` (label `S`, G2: its holder `cn` is `S`'s): in the `reply` variant it links the
blocked caller `tR` and the donated context. -/
def rsObj (v : Var) : Reply :=
  match v with
  | .reply => { replyTcb := some tR, replySc := some scS }
  | _ => { replyTcb := none, replySc := none }

/-- The subject's CNode: the endpoint cap (call), the notification cap (signal) and the cap of its own Reply object `rs`
(S0 delta 2, G2: a reply cap's holder carries the Reply object's label). -/
def cnCap : CnodeIndex → Cap
  | [false, false, true] => .endpointCap ep 0 {Rights.allowWrite, Rights.allowGrantReply}
  | [false, true, false] => .notificationCap nt 0 {Rights.allowWrite}
  | [false, true, true] => .replyCap rs {}
  | _ => .nullCap

def cnContents : CnodeContents := fun idx => if idx.length = 3 then some (cnCap idx) else none

def kh (v : Var) (p : ObjRef) : Option KernelObject :=
  if p = tS then some (.tcb (tcbS v))
  else if p = tR then some (.tcb (tcbR v))
  else if p = scS then some (.schedContext (scObj v) 0)
  else if p = ep then some (.endpoint (epObj v))
  else if p = nt then some (.notification (ntObj v))
  else if p = rp then some (.reply (rpObj v))
  else if p = rs then some (.reply (rsObj v))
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
    (p = rs ∧ kh v p = some (.reply (rsObj v))) ∨
    (p = cn ∧ kh v p = some (.cnode 3 cnContents)) ∨
    (p ≠ tS ∧ p ≠ tR ∧ p ≠ scS ∧ p ≠ ep ∧ p ≠ nt ∧ p ≠ rp ∧ p ≠ rs ∧ p ≠ cn ∧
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
  by_cases h6' : p = rs
  · rw [if_pos h6']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6', rfl⟩))))))
  rw [if_neg h6']
  by_cases h7 : p = cn
  · rw [if_pos h7]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, rfl⟩)))))))
  rw [if_neg h7]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h6, h6', h7, rfl⟩)))))))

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
        x.tcbExt.tcbHighVSpace = .nullCap ∧ x.tcbArch.tcbVcpu = none ∧ x.tcbExt.tcbRunVcpu = none ∧
        x.tcbYieldTo = none) ∨
    (p = idleScPtr ∧ ∃ y : SchedContext, o = .schedContext y 0 ∧ y.scTcb = some idleThreadPtr ∧
        y.scNtfn = none ∧ y.scReplies = [] ∧ y.scRefills ≠ [] ∧ y.scYieldFrom = none) ∨
    (p = armGlobalPtPtr ∧ o = .archObj globalPtObj) := by
  unfold initKheapAt at h
  simp only [Function.update_apply] at h
  split_ifs at h with h1 h2 h3 h4
  · exact Or.inr (Or.inr (Or.inr ⟨h1, (Option.some.inj h).symm⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨h2, _, (Option.some.inj h).symm, rfl, rfl, rfl, by simp [MIN_REFILLS], rfl⟩))
  · refine Or.inr (Or.inl ⟨h3, _, (Option.some.inj h).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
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
  have h8 := h 8 (by norm_num)
  unfold kh
  simp [h0, h1, h3, h4, h5, h6, h7, h8]

theorem kh_tS (v : Var) : kh v tS = some (.tcb (tcbS v)) := by simp [kh]
theorem kh_tR (v : Var) : kh v tR = some (.tcb (tcbR v)) := by simp [kh]
theorem kh_scS (v : Var) : kh v scS = some (.schedContext (scObj v) 0) := by simp [kh]
theorem kh_ep (v : Var) : kh v ep = some (.endpoint (epObj v)) := by simp [kh]
theorem kh_nt (v : Var) : kh v nt = some (.notification (ntObj v)) := by simp [kh]
theorem kh_rp (v : Var) : kh v rp = some (.reply (rpObj v)) := by simp [kh]
theorem kh_rs (v : Var) : kh v rs = some (.reply (rsObj v)) := by simp [kh]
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
      x.tcbExt.tcbRunVcpu = none ∧ x.tcbYieldTo = none) := by
  rcases kh_cases v t with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [hk] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨e, y, e2, hs, hsc, hf, hb, c1, c2, c3, c4, c5, c6, c7, av, rv, yt⟩ | ⟨e, y, e2, -⟩ |
      ⟨e, e2⟩
    · cases e
    · cases e2
      exact Or.inr (Or.inr ⟨e, hs, hsc, hf, hb, c1, c2, c3, c4, c5, c6, c7, av, rv, yt⟩)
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
    rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
      ⟨-, -, -, -, -, -, -, -, hk⟩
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
      rcases init_cases h' with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -, -⟩ | ⟨-, y, e2, -⟩ |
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
    rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
      ⟨-, -, -, -, -, -, -, -, hk⟩
    · rw [show (sg v).kheap tS = kh v tS from rfl, hk] at h; cases h
    · rw [show (sg v).kheap tR = kh v tR from rfl, hk] at h; cases h
    · rw [show (sg v).kheap scS = kh v scS from rfl, hk] at h
      cases h
      simp [scObj]
    · rw [show (sg v).kheap ep = kh v ep from rfl, hk] at h; cases h
    · rw [show (sg v).kheap nt = kh v nt from rfl, hk] at h; cases h
    · rw [show (sg v).kheap rp = kh v rp from rfl, hk] at h; cases h
    · rw [show (sg v).kheap rs = kh v rs from rfl, hk] at h; cases h
    · rw [show (sg v).kheap cn = kh v cn from rfl, hk] at h; cases h
    · rw [show (sg v).kheap p = kh v p from rfl, hk] at h
      rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -, -, -, hne, -⟩ | ⟨-, e2⟩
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
  x = (true, Auth.deleteDerived, false) ∨ x = (false, Auth.deleteDerived, true) ∨
  x = (true, Auth.schedBind, false) ∨ x = (false, Auth.schedBind, true) ∨ x = (true, Auth.ntfnBind, false)}

def aag : PASA Bool :=
  { objAbs := labelOf, asidAbs := fun _ => true, irqAbs := fun _ => true, policy := pol, subject := true,
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True,
    mayChangeDomains := True, domainAbs := fun _ => Set.univ, replyGrantLabels := ∅ }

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
  refine ⟨fun _ d => by simp [aag], ?_, ?_, ?_, ?_⟩
  · intro s t ep sc h1 h2 h3
    cases s <;> cases t <;> cases ep <;> cases sc <;> simp [aag, pol] at h1 h2 h3 ⊢
  · intro t c sc h1 h2
    cases t <;> cases c <;> cases sc <;> simp [aag, pol] at h1 h2 ⊢
  · intro s n h
    cases s <;> cases n <;> simp [aag, pol] at h ⊢
  · intro s t ep _ _ h3
    simp [aag] at h3

theorem labelOf_tS : labelOf tS = true := by simp [labelOf]
theorem labelOf_tR : labelOf tR = false := by simp [labelOf]
theorem labelOf_scS : labelOf scS = true := by simp [labelOf]
theorem labelOf_ep : labelOf ep = false := by simp [labelOf]
theorem labelOf_nt : labelOf nt = false := by simp [labelOf]
theorem labelOf_rp : labelOf rp = false := by simp [labelOf]
theorem labelOf_cn : labelOf cn = true := by simp [labelOf]
theorem labelOf_rs : labelOf rs = true := by simp [labelOf]

theorem labelOf_irq (irq : Irq) : labelOf (initIrqNodePtr + (ucast 64 irq <<< cteLevelBits)) = true := by
  have a1 := aW_ne_irq (k := 1) (by norm_num) irq
  have a4 := aW_ne_irq (k := 4) (by norm_num) irq
  have a5 := aW_ne_irq (k := 5) (by norm_num) irq
  have a6 := aW_ne_irq (k := 6) (by norm_num) irq
  simp [labelOf, a1, a4, a5, a6]

/-- The caps of the scenario (the subject's slots). -/
def epCapV : Cap := .endpointCap ep 0 {Rights.allowWrite, Rights.allowGrantReply}
def ntCapV : Cap := .notificationCap nt 0 {Rights.allowWrite}
def rpCapV : Cap := .replyCap rs {}

theorem capsCases (v : Var) {ptr : CslotPtr} {cap : Cap} (h : capsOfState (sg v) ptr = some cap) :
    cap = .nullCap ∨ (ptr.1 = tS ∧ cap = .cnodeCap cn 3 []) ∨
    (ptr.1 = cn ∧ (cap = epCapV ∨ cap = ntCapV ∨ cap = rpCapV)) := by
  unfold capsOfState at h
  have h' : ∃ o, kh v ptr.1 = some o ∧ capOf o ptr.2 = some cap := by
    cases hk : kh v ptr.1 with
    | none => simp [show (sg v).kheap ptr.1 = kh v ptr.1 from rfl, hk] at h
    | some o => exact ⟨o, rfl, by simpa [show (sg v).kheap ptr.1 = kh v ptr.1 from rfl, hk] using h⟩
  obtain ⟨o, hk, hc⟩ := h'
  rcases kh_cases v ptr.1 with ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ | ⟨e, hk'⟩ |
    ⟨-, -, -, -, -, -, -, -, hk'⟩
  · rw [hk'] at hk; cases hk
    rcases tcbCnodeMap_some hc with c | c | c | c | c | c | c <;> simp [tcbS, baseTcb] at c <;>
      first | exact Or.inl c | exact Or.inr (Or.inl ⟨e, c⟩)
  · rw [hk'] at hk; cases hk
    rcases tcbCnodeMap_some hc with c | c | c | c | c | c | c <;> simp [tcbR, baseTcb] at c <;> exact Or.inl c
  · rw [hk'] at hk; cases hk; cases hc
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
    rcases init_cases hk with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -, -⟩ | ⟨-, y, e2, -⟩ |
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
      y.scRefills ≠ [] ∧ y.scYieldFrom = none) := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨e, y2, e2, h1, h2, h3, h4, h5⟩ | ⟨-, e2⟩
    · cases e
    · cases e2
    · cases e2; exact Or.inr ⟨e, h1, h2, h3, h4, h5⟩
    · simp [globalPtObj] at e2

theorem ntfn_cases (v : Var) {p : ObjRef} {z : Notification} (h : kh v p = some (.notification z)) :
    p = nt ∧ z = ntObj v := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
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

theorem ep_cases (v : Var) {p : ObjRef} {z : Endpoint} (h : kh v p = some (.endpoint z)) : p = ep ∧ z = epObj v := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h
    rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y2, e2, -⟩ | ⟨-, y2, e2, -⟩ | ⟨-, e2⟩ <;>
      first | cases e | cases e2 | simp [globalPtObj] at e2

theorem rp_cases (v : Var) {p : ObjRef} {z : Reply} (h : kh v p = some (.reply z)) :
    (p = rp ∧ z = rpObj v) ∨ (p = rs ∧ z = rsObj v) := by
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  · rw [hk] at h; cases h; exact Or.inr ⟨rfl, rfl⟩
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
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  all_goals first | (rw [hk] at h; cases h; done) | skip
  rw [hk] at h
  rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -⟩ | ⟨-, y, e2, -⟩ | ⟨-, e2⟩
  · cases e
  · cases e2
  · cases e2
  · simp [globalPtObj] at e2

theorem noVsReach (v : Var) {q : ObjRef} {sh : Nat} (hr : VsReach (sg v) q sh) : False := by
  induction hr with
  | pool hi p f h _ => simp [sg, initAStFl4, initAStAt, initASt, initArchState] at h
  | root _ _ _ _ _ _ _ ih => exact ih
  | child _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem pas (v : Var) : PasRefined aag (sg v) where
  wf := polWf
  irqMap := fun i => labelOf_irq i
  domMap := fun _ _ _ => Set.mem_univ _
  objs := by
    intro x a y h
    cases h with
    | vref _ _ _ h1 => obtain ⟨sh, ko, hr, -⟩ := h1; exact (noVsReach v hr).elim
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
          rcases h3 with rfl | rfl | rfl <;> simp [pol]
        · simp only [objRefsAc, objRefs, rpCapV, Set.mem_singleton_iff] at h2
          subst h2
          simp [capAuthConferred, replyCapRightsToAuth, rpCapV] at h3
          rw [labelOf_rs]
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
      rcases tcb_cases v (tcbOf_kh ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩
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
    | scYieldFrom _ _ h1 =>
      obtain ⟨s, n, hs, ht⟩ := h1
      have hs' : kh v x = some (.schedContext s n) := hs
      rcases sc_cases v hs' with ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, -, hy⟩
      · simp [scObj, defaultSchedContext] at ht
      · rw [hy] at ht; cases ht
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
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hr, ht⟩ := h1
      rcases rp_cases v hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases v <;> (try simp [rpObj, rsObj] at ht) <;>
        (try subst ht) <;> simp [aag, labelOf_rs, labelOf_rp, labelOf_tR, pol]
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hc, ha, rep, hr, ht⟩ := h1
      rcases capsCases v hc with hn | ⟨he, hc'⟩ | ⟨he, hc'⟩
      · cases hn
      · cases hc'
      · simp only [aag, he, labelOf_cn]
        rcases hc' with e | e | e
        · cases e
        · cases e
        · simp only [rpCapV, Cap.replyCap.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hr' : kh v rs = some (.reply rep) := hr
          rw [kh_rs] at hr'
          cases hr'
          have ha' : a = Auth.reply := by simpa [replyCapRightsToAuth] using ha
          subst ha'
          cases v <;> simp [rsObj] at ht <;> subst ht <;> simp [labelOf_tR, pol]
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hs0, hr⟩ := h1
      have hs' : kh v x = some (.schedContext s0 n0) := hs0
      rcases sc_cases v hs' with ⟨rfl, rfl⟩ | ⟨rfl, h1', -, h3, -⟩
      · cases v <;> simp [scObj] at hr <;> subst hr <;> simp [aag, labelOf_scS, labelOf_rs, pol]
      · rw [h3] at hr; simp at hr
  replyCapLabel := by
    intro sl r rr h
    rcases capsCases v h with hn | ⟨he, hc'⟩ | ⟨he, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e
      · cases e
      · cases e
      · simp only [rpCapV, Cap.replyCap.injEq] at e
        obtain ⟨rfl, -⟩ := e
        simp [aag, he, labelOf_cn, labelOf_rs]
  replyGrantLabel := by
    intro sl r rr h hg
    rcases capsCases v h with hn | ⟨he, hc'⟩ | ⟨he, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e
      · cases e
      · cases e
      · simp only [rpCapV, Cap.replyCap.injEq] at e
        obtain ⟨-, rfl⟩ := e
        simp at hg
  recvReplyLabel := by
    intro t x ep r pl h hs
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs', -⟩
    · simp [tcbS, baseTcb] at hs
    · cases v <;> simp [tcbR, baseTcb] at hs
      obtain ⟨-, rfl, -⟩ := hs
      simp [aag, labelOf_tR, labelOf_rp]
    · rw [hs'] at hs; simp at hs
  asids := by
    intro l a l' h
    cases h with
    | asid ptr ac asid h1 h2 =>
      rcases capsCases v h1 with hn | ⟨he, hc⟩ | ⟨he, hc⟩
      · cases hn
      · cases hc
      · rcases hc with e | e | e <;> cases e
    | pool asid pp h1 h2 => simp [sg, initAStFl4, initAStAt, initASt, initArchState] at h1
    | lookup asid pp root h1 h2 => simp [sg, initAStFl4, initAStAt, initASt, initArchState] at h1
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
  rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, -, -, -⟩ | ⟨-, y, e2, -⟩ |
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
      · exact ⟨rsObj .reply, kh_rs .reply, rfl⟩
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
      refine ⟨rsObj v, kh_rs v, ?_⟩
      intro t ht
      cases v <;> simp [rsObj] at ht <;> subst ht
      exact ⟨tcbR .reply, kh_tR .reply, Or.inl rfl⟩

theorem acInvQr (v : Var) : AcInvQrA (sg v) where
  scStack := by
    intro sc y k h
    rcases sc_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, -, -, h3, -⟩
    · cases v <;> simp [scObj]
      exact ⟨rsObj .reply, kh_rs .reply, rfl⟩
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
      · have hz' : kh .reply rs = some (.reply z) := hz
        rw [kh_rs] at hz'; cases hz'
        simp [rsObj] at hp; subst hp
        exact ⟨scObj .reply, 0, kh_scS .reply, by simp [scObj]⟩
    · rw [hs] at hb; simp at hb
  capReplySc := by
    intro sl r rr z p _ hc hz hp
    rcases capsCases v hc with hn | ⟨-, hc'⟩ | ⟨-, hc'⟩
    · cases hn
    · cases hc'
    · rcases hc' with e | e | e <;> simp [epCapV, ntCapV, rpCapV] at e
      obtain ⟨rfl, -⟩ := e
      have hz' : kh v rs = some (.reply z) := hz
      rw [kh_rs] at hz'; cases hz'
      cases v <;> simp [rsObj] at hp <;> subst hp
      exact ⟨scObj .reply, 0, kh_scS .reply, by simp [scObj]⟩

/-! ## `SigInv` -/

theorem sigInv (v : Var) : SigInv aag {nt} (sg v) where
  pas := pas v
  qb := by
    intro n x q hn hk hq u hu
    have hk' : kh v n = some (.notification x) := hk
    obtain ⟨rfl, rfl⟩ := ntfn_cases v hk'
    cases v <;> simp [ntObj] at hq
    subst hq
    simp at hu; subst hu
    exact ⟨tcbR .ntfn, kh_tR .ntfn, rfl⟩
  inv0 := by
    intro p t h
    rcases tcb_cases v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hs, -, -, -, -, -, -, -, -, -, -, -, -, hy⟩
    · simp [tcbS, baseTcb]
    · cases v <;> simp [tcbR, baseTcb]
    · exact ⟨hy, fun e => by rw [hs] at e; cases e⟩
  bs := by
    intro n hS x t tc hn hb ht
    obtain ⟨-, rfl⟩ := ntfn_cases v (show kh v n = _ from hn)
    cases v <;> simp [ntObj] at hb
    subst hb
    have ht' : kh .ntfn tR = some (.tcb tc) := ht
    rw [kh_tR] at ht'
    cases ht'
    simp [tcbR, baseTcb]
    exact Eq.symm hS
  bnd := by
    intro t tc n h hb
    have h' : kh v t = some (.tcb tc) := h
    rcases tcb_cases v h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -, -, -, hb', -⟩
    · simp [tcbS, baseTcb] at hb
    · cases v <;> simp [tcbR, baseTcb] at hb <;> simp [hb]
    · rw [hb'] at hb; cases hb

/-! ## Exercising the branches -/

theorem tcbOf_iff {σ : State Unit} {x : ObjRef} {t : Tcb} : tcbOf σ x = some t ↔ σ.kheap x = some (.tcb t) := by
  unfold tcbOf
  constructor
  · intro h
    cases hk : σ.kheap x with
    | none => rw [hk] at h; cases h
    | some o =>
      rw [hk] at h
      cases o with
      | tcb t' => simp at h; subst h; rfl
      | _ => simp at h
  · intro h; rw [h]

/-- A heap change that touches only objects with an atomic integrity step, no ASID pool, no VCPU and keeps every
TCB's architecture part. -/
theorem Integrity.of_heap {σ : State Unit} {k' : KHeap}
    (hobj : ∀ x, IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs x)) (σ.kheap x) (k' x))
    (hpool : ∀ x pool, σ.kheap x ≠ some (.archObj (.asidPool pool)))
    (hvc : ∀ x, vcpuAt σ x = none)
    (hvc' : ∀ x, vcpuAt { σ with kheap := k' } x = none)
    (harch : ∀ x, (∀ t, σ.kheap x = some (.tcb t) → ∃ t', k' x = some (.tcb t') ∧ t'.tcbArch = t.tcbArch) ∧
      (∀ t', k' x = some (.tcb t') → ∃ t, σ.kheap x = some (.tcb t) ∧ t.tcbArch = t'.tcbArch)) :
    Integrity aag σ { σ with kheap := k' } where
  obj := hobj
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := ⟨fun h => absurd rfl h, fun _ pool hy => absurd hy (hpool x pool)⟩
  hyp x := by
    refine ⟨rfl, fun _ => ?_⟩
    rw [hvc x, hvc' x]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    obtain ⟨f1, f2⟩ := harch x
    unfold fpuOfState
    cases h0 : tcbOf σ x with
    | none =>
      cases h1 : tcbOf { σ with kheap := k' } x with
      | none => rfl
      | some t' =>
        obtain ⟨t, ht, -⟩ := f2 t' (tcbOf_iff.mp h1)
        have := tcbOf_iff.mpr ht
        rw [h0] at this; cases this
    | some t =>
      obtain ⟨t', ht', ha⟩ := f1 t (tcbOf_iff.mp h0)
      have e : tcbOf { σ with kheap := k' } x = some t' := tcbOf_iff.mpr ht'
      rw [e]
      simp [ha]

theorem no_pool (v : Var) (p : ObjRef) (pool : AsidPool) : kh v p ≠ some (.archObj (.asidPool pool)) := by
  intro h
  rcases kh_cases v p with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ |
    ⟨-, -, -, -, -, -, -, -, hk⟩
  all_goals first | (rw [hk] at h; cases h; done) | skip
  rw [hk] at h
  rcases init_cases h with ⟨irq, -, -, e⟩ | ⟨-, y, e2, -⟩ | ⟨-, y, e2, -⟩ | ⟨-, e2⟩
  · cases e
  · cases e2
  · cases e2
  · simp [globalPtObj] at e2

theorem vcpuAt_none (σ : State Unit) (h : ∀ x vc, σ.kheap x ≠ some (.archObj (.vcpu vc))) (x : ObjRef) :
    vcpuAt σ x = none := by
  unfold vcpuAt
  cases hk : σ.kheap x with
  | none => rfl
  | some o =>
    cases o with
    | archObj a =>
      cases a with
      | vcpu vc => exact absurd hk (h x vc)
      | _ => rfl
    | _ => rfl

/-- One edit of the scenario's seven mutable objects. -/
def kE (v : Var) (ts tr sc e n r q : Option KernelObject) (p : ObjRef) : Option KernelObject :=
  if p = tS then ts else if p = tR then tr else if p = scS then sc else if p = ep then e
  else if p = nt then n else if p = rp then r else if p = rs then q else kh v p

theorem kE_far {v : Var} {ts tr sc e n r q : Option KernelObject} {p : ObjRef}
    (h1 : p ≠ tS) (h2 : p ≠ tR) (h3 : p ≠ scS) (h4 : p ≠ ep) (h5 : p ≠ nt) (h6 : p ≠ rp) (h7 : p ≠ rs) :
    kE v ts tr sc e n r q p = kh v p := by simp [kE, h1, h2, h3, h4, h5, h6, h7]

theorem kE_tS {v ts tr sc e n r q} : kE v ts tr sc e n r q tS = ts := by simp [kE]
theorem kE_tR {v ts tr sc e n r q} : kE v ts tr sc e n r q tR = tr := by simp [kE]
theorem kE_scS {v ts tr sc e n r q} : kE v ts tr sc e n r q scS = sc := by simp [kE]
theorem kE_ep {v ts tr sc e n r q} : kE v ts tr sc e n r q ep = e := by simp [kE]
theorem kE_nt {v ts tr sc e n r q} : kE v ts tr sc e n r q nt = n := by simp [kE]
theorem kE_rp {v ts tr sc e n r q} : kE v ts tr sc e n r q rp = r := by simp [kE]
theorem kE_rs {v ts tr sc e n r q} : kE v ts tr sc e n r q rs = q := by simp [kE]

/-- An object that is neither a TCB nor an arch object. -/
def PlainObj (o : Option KernelObject) : Prop :=
  ∀ o', o = some o' → (∀ t, o' ≠ .tcb t) ∧ ∀ a, o' ≠ .archObj a

def sgE (v : Var) (ts tr sc e n r q : Option KernelObject) : State Unit :=
  { (sg v) with kheap := kE v ts tr sc e n r q }

theorem integrity_kE (v : Var) {ts tr sc e n r q : Option KernelObject}
    (hS : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs tS)) (kh v tS) ts)
    (hR : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs tR)) (kh v tR) tr)
    (hSc : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs scS)) (kh v scS) sc)
    (hE : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs ep)) (kh v ep) e)
    (hN : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs nt)) (kh v nt) n)
    (hP : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs rp)) (kh v rp) r)
    (hQ : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs rs)) (kh v rs) q)
    (tsT : ∃ t', ts = some (.tcb t') ∧ t'.tcbArch = (tcbS v).tcbArch)
    (trT : ∃ t', tr = some (.tcb t') ∧ t'.tcbArch = (tcbR v).tcbArch)
    (scP : PlainObj sc) (eP : PlainObj e) (nP : PlainObj n) (rP : PlainObj r) (qP : PlainObj q) :
    Integrity aag (sg v) (sgE v ts tr sc e n r q) := by
  have hcases : ∀ x, x = tS ∨ x = tR ∨ x = scS ∨ x = ep ∨ x = nt ∨ x = rp ∨ x = rs ∨
      (x ≠ tS ∧ x ≠ tR ∧ x ≠ scS ∧ x ≠ ep ∧ x ≠ nt ∧ x ≠ rp ∧ x ≠ rs) := by
    intro x
    by_cases h1 : x = tS; · exact Or.inl h1
    by_cases h2 : x = tR; · exact Or.inr (Or.inl h2)
    by_cases h3 : x = scS; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : x = ep; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : x = nt; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    by_cases h6 : x = rp; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    by_cases h7 : x = rs; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h6, h7⟩))))))
  apply Integrity.of_heap
  · intro x
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rw [show (sg v).kheap tS = kh v tS from rfl, kE_tS]; exact hS
    · rw [show (sg v).kheap tR = kh v tR from rfl, kE_tR]; exact hR
    · rw [show (sg v).kheap scS = kh v scS from rfl, kE_scS]; exact hSc
    · rw [show (sg v).kheap ep = kh v ep from rfl, kE_ep]; exact hE
    · rw [show (sg v).kheap nt = kh v nt from rfl, kE_nt]; exact hN
    · rw [show (sg v).kheap rp = kh v rp from rfl, kE_rp]; exact hP
    · rw [show (sg v).kheap rs = kh v rs from rfl, kE_rs]; exact hQ
    · rw [show (sg v).kheap x = kh v x from rfl, kE_far h1 h2 h3 h4 h5 h6 h7]
      try exact IntegrityObj.refl _ _
  · intro x pool; exact no_pool v x pool
  · exact vcpuAt_none _ fun x vc => no_vcpu v x vc
  · apply vcpuAt_none
    intro x vc hx
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨t', e1, -⟩ := tsT
      have hx' : kE v ts tr sc e n r q tS = some (.archObj (.vcpu vc)) := hx
      rw [kE_tS, e1] at hx'; cases hx'
    · obtain ⟨t', e1, -⟩ := trT
      have hx' : kE v ts tr sc e n r q tR = some (.archObj (.vcpu vc)) := hx
      rw [kE_tR, e1] at hx'; cases hx'
    · have hx' : kE v ts tr sc e n r q scS = some (.archObj (.vcpu vc)) := hx
      rw [kE_scS] at hx'; exact (scP _ hx').2 _ rfl
    · have hx' : kE v ts tr sc e n r q ep = some (.archObj (.vcpu vc)) := hx
      rw [kE_ep] at hx'; exact (eP _ hx').2 _ rfl
    · have hx' : kE v ts tr sc e n r q nt = some (.archObj (.vcpu vc)) := hx
      rw [kE_nt] at hx'; exact (nP _ hx').2 _ rfl
    · have hx' : kE v ts tr sc e n r q rp = some (.archObj (.vcpu vc)) := hx
      rw [kE_rp] at hx'; exact (rP _ hx').2 _ rfl
    · have hx' : kE v ts tr sc e n r q rs = some (.archObj (.vcpu vc)) := hx
      rw [kE_rs] at hx'; exact (qP _ hx').2 _ rfl
    · exact no_vcpu v x vc (by rw [← kE_far (ts := ts) (tr := tr) (sc := sc) (e := e) (n := n) (r := r) (q := q) h1 h2 h3 h4 h5 h6 h7]; exact hx)
  · intro x
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨t', e1, ea⟩ := tsT
      refine ⟨fun t ht => ⟨t', by rw [kE_tS, e1], ?_⟩, fun t'' ht => ⟨tcbS v, kh_tS v, ?_⟩⟩
      · have ht' : kh v tS = some (.tcb t) := ht
        rw [kh_tS] at ht'; cases ht'; exact ea
      · rw [kE_tS, e1] at ht; cases ht; exact ea.symm
    · obtain ⟨t', e1, ea⟩ := trT
      refine ⟨fun t ht => ⟨t', by rw [kE_tR, e1], ?_⟩, fun t'' ht => ⟨tcbR v, kh_tR v, ?_⟩⟩
      · have ht' : kh v tR = some (.tcb t) := ht
        rw [kh_tR] at ht'; cases ht'; exact ea
      · rw [kE_tR, e1] at ht; cases ht; exact ea.symm
    · refine ⟨fun t ht => ?_, fun t' ht => ?_⟩
      · have ht' : kh v scS = some (.tcb t) := ht
        rw [kh_scS] at ht'; cases ht'
      · rw [kE_scS] at ht; exact absurd rfl ((scP _ ht).1 t')
    · refine ⟨fun t ht => ?_, fun t' ht => ?_⟩
      · have ht' : kh v ep = some (.tcb t) := ht
        rw [kh_ep] at ht'; cases ht'
      · rw [kE_ep] at ht; exact absurd rfl ((eP _ ht).1 t')
    · refine ⟨fun t ht => ?_, fun t' ht => ?_⟩
      · have ht' : kh v nt = some (.tcb t) := ht
        rw [kh_nt] at ht'; cases ht'
      · rw [kE_nt] at ht; exact absurd rfl ((nP _ ht).1 t')
    · refine ⟨fun t ht => ?_, fun t' ht => ?_⟩
      · have ht' : kh v rp = some (.tcb t) := ht
        rw [kh_rp] at ht'; cases ht'
      · rw [kE_rp] at ht; exact absurd rfl ((rP _ ht).1 t')
    · refine ⟨fun t ht => ?_, fun t' ht => ?_⟩
      · have ht' : kh v rs = some (.tcb t) := ht
        rw [kh_rs] at ht'; cases ht'
      · rw [kE_rs] at ht; exact absurd rfl ((qP _ ht).1 t')
    · have e := kE_far (v := v) (ts := ts) (tr := tr) (sc := sc) (e := e) (n := n) (r := r) (q := q) h1 h2 h3 h4 h5 h6 h7
      refine ⟨fun t ht => ⟨t, ?_, rfl⟩, fun t' ht => ⟨t', ?_, rfl⟩⟩
      · rw [e]; exact ht
      · rw [e] at ht; exact ht

theorem own_tS : aag.objAbs tS ∈ ({aag.subject} : Set Bool) := by show labelOf tS ∈ ({true} : Set Bool); simp [labelOf_tS]
theorem own_scS : aag.objAbs scS ∈ ({aag.subject} : Set Bool) := by show labelOf scS ∈ ({true} : Set Bool); simp [labelOf_scS]

/-- S0 delta 2: the context's label is a subject's peer (`schedBind` to the subject, reflexive). -/
theorem own_scS' : ∃ s ∈ ({aag.subject} : Set Bool), (aag.objAbs scS, Auth.schedBind, s) ∈ aag.policy :=
  ⟨aag.subject, rfl, by show (labelOf scS, Auth.schedBind, true) ∈ pol; rw [labelOf_scS]; exact pol_TT _⟩

theorem plain_some {o : KernelObject} (h1 : ∀ t, o ≠ .tcb t) (h2 : ∀ a, o ≠ .archObj a) : PlainObj (some o) :=
  fun o' h => by cases h; exact ⟨h1, h2⟩

theorem plain_scS (v : Var) : PlainObj (kh v scS) := fun o h => by
  rw [kh_scS] at h; cases h; exact ⟨fun _ => by simp, fun _ => by simp⟩
theorem plain_ep (v : Var) : PlainObj (kh v ep) := fun o h => by
  rw [kh_ep] at h; cases h; exact ⟨fun _ => by simp, fun _ => by simp⟩
theorem plain_nt (v : Var) : PlainObj (kh v nt) := fun o h => by
  rw [kh_nt] at h; cases h; exact ⟨fun _ => by simp, fun _ => by simp⟩
theorem plain_rp (v : Var) : PlainObj (kh v rp) := fun o h => by
  rw [kh_rp] at h; cases h; exact ⟨fun _ => by simp, fun _ => by simp⟩

theorem plain_rs (v : Var) : PlainObj (kh v rs) := fun o h => by
  rw [kh_rs] at h; cases h; exact ⟨fun _ => by simp, fun _ => by simp⟩

theorem plain_keep (v : Var) {x : ObjRef} (hx : ∀ t, kh v x ≠ some (.tcb t)) (ha : ∀ a, kh v x ≠ some (.archObj a)) :
    PlainObj (kh v x) := fun o' h => ⟨fun t e => hx t (by rw [h, e]), fun a e => ha a (by rw [h, e])⟩

/-- **The Call + SC-donation branch** (`tS` calls `ep`, the waiting receiver `tR` of the bystander gets `tS`'s scheduling
context and is linked to the Reply object `rp`): the post state carries `Integrity` for the subject. The bystander's
TCB, its endpoint and its Reply object change through `tcbCallDonate`, `ep` and `replyLink`. -/
theorem call_exercise :
    Integrity aag (sg .call) (sgE .call
      (some (.tcb { (tcbS .call) with tcbState := .blockedOnReply rp, tcbSchedContext := none }))
      (some (.tcb { (tcbR .call) with tcbState := .running, tcbSchedContext := some scS }))
      (some (.schedContext { (scObj .call) with scTcb := some tR, scReplies := [rp] } 0))
      (some (.endpoint .idleEP)) (kh .call nt) (some (.reply { replyTcb := some tS, replySc := some scS }))
      (kh .call rs)) := by
  refine integrity_kE .call ?_ ?_ ?_ ?_ (IntegrityObj.refl _ _) ?_ (IntegrityObj.refl _ _) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    (plain_some (fun _ => by simp) (fun _ => by simp)) (plain_some (fun _ => by simp) (fun _ => by simp))
    (plain_nt .call)
    (plain_some (fun _ => by simp) (fun _ => by simp)) (plain_rs .call)
  · rw [kh_tS]; exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ own_tS)
  · rw [kh_tR]
    exact Relation.ReflTransGen.single (IntegrityAtomic.tcbCallDonate (tcbR .call)
      (tcbR .call).tcbArch.tcbContext.userRegs ep scS
      (Or.inr ⟨rfl, ⟨true, rfl, by show (true, Auth.call, labelOf ep) ∈ pol; simp [labelOf_ep, pol]⟩⟩) rfl own_scS')
  · rw [kh_scS]; exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ own_scS)
  · rw [kh_ep]
    exact Relation.ReflTransGen.single (IntegrityAtomic.ep (epObj .call) .idleEP .syncSend true (by simp) rfl
      (by show (true, Auth.syncSend, labelOf ep) ∈ pol; simp [labelOf_ep, pol]))
  · rw [kh_rp]
    exact Relation.ReflTransGen.single (IntegrityAtomic.replyLink (rpObj .call) tS (some scS) false true rfl
      (by show (true, Auth.call, false) ∈ pol; simp [pol]) (by show (labelOf rp, Auth.receive, false) ∈ pol; simp [labelOf_rp, pol]) own_tS
      (Or.inr ⟨scS, rfl, own_scS'⟩))

/-- **The Reply branch** (`tS` replies to `tR` on `rp`): the donated scheduling context goes back to `tR`, the Reply
object is dropped (`tcbReply`, `replyDrop`). -/
theorem reply_exercise :
    Integrity aag (sg .reply) (sgE .reply
      (some (.tcb { (tcbS .reply) with tcbSchedContext := none }))
      (some (.tcb { (tcbR .reply) with tcbState := .running, tcbSchedContext := some scS }))
      (some (.schedContext { (scObj .reply) with scTcb := some tR, scReplies := [] } 0))
      (kh .reply ep) (kh .reply nt) (kh .reply rp) (some (.reply { replyTcb := none, replySc := none }))) := by
  refine integrity_kE .reply ?_ ?_ ?_ (IntegrityObj.refl _ _) (IntegrityObj.refl _ _) (IntegrityObj.refl _ _) ?_
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    (plain_some (fun _ => by simp) (fun _ => by simp))
    (plain_ep .reply) (plain_nt .reply) (plain_rp .reply)
    (plain_some (fun _ => by simp) (fun _ => by simp))
  · rw [kh_tS]; exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ own_tS)
  · rw [kh_tR]
    exact Relation.ReflTransGen.single (IntegrityAtomic.tcbReply (tcbR .reply)
      (tcbR .reply).tcbArch.tcbContext.userRegs .running (some scS) (Or.inl rfl)
      ⟨Or.inl trivial, ⟨true, rfl, by show (true, Auth.reply, labelOf tR) ∈ pol; simp [labelOf_tR, pol]⟩⟩)
  · rw [kh_scS]; exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ own_scS)
  · rw [kh_rs]
    exact Relation.ReflTransGen.single (IntegrityAtomic.replyDrop (rsObj .reply) tR rfl
      (Or.inr ⟨true, rfl, by show (true, Auth.reply, labelOf tR) ∈ pol; simp [labelOf_tR, pol]⟩))

/-- **The signal / timer-wake branch** (`tS` signals `nt`, or `tR`'s timer fires it; `tR` waits on and is bound to
`nt`): the waiting thread of the bystander is woken (`tcbNtfnWake`) and the notification goes idle (`ntfn`). -/
theorem signal_exercise :
    Integrity aag (sg .ntfn) (sgE .ntfn (kh .ntfn tS)
      (some (.tcb { (tcbR .ntfn) with tcbState := .running })) (kh .ntfn scS) (kh .ntfn ep)
      (some (.notification { (ntObj .ntfn) with ntfnObj := .idleNtfn })) (kh .ntfn rp) (kh .ntfn rs)) := by
  refine integrity_kE .ntfn (IntegrityObj.refl _ _) ?_ (IntegrityObj.refl _ _) (IntegrityObj.refl _ _) ?_
    (IntegrityObj.refl _ _) (IntegrityObj.refl _ _) ⟨tcbS .ntfn, kh_tS .ntfn, rfl⟩ ⟨_, rfl, rfl⟩
    (plain_scS .ntfn) (plain_ep .ntfn) (plain_some (fun _ => by simp) (fun _ => by simp)) (plain_rp .ntfn)
    (plain_rs .ntfn)
  · rw [kh_tR]
    exact Relation.ReflTransGen.single (IntegrityAtomic.tcbNtfnWake (tcbR .ntfn)
      (tcbR .ntfn).tcbArch.tcbContext.userRegs nt (tcbR .ntfn).tcbSchedContext (tcbR .ntfn).tcbFault true rfl
      (by show (true, Auth.notify, labelOf nt) ∈ pol; simp [labelOf_nt, pol])
      (by show (labelOf tR, Auth.receive, labelOf nt) ∈ pol; simp [labelOf_tR, labelOf_nt, pol]) rfl
      (Or.inl rfl) (Or.inl rfl))
  · rw [kh_nt]
    exact Relation.ReflTransGen.single (IntegrityAtomic.ntfn (ntObj .ntfn) _ .notify true (by simp) rfl
      (by show (true, Auth.notify, labelOf nt) ∈ pol; simp [labelOf_nt, pol]))

/-- **The bystander is isolated**: a change of `tR`'s priority is not an `Integrity` step of the subject. -/
theorem bystander_isolated (v : Var) (p : Priority) (hp : p ≠ (tcbR v).tcbPriority) :
    ¬ Integrity aag (sg v) (sgE v (kh v tS) (some (.tcb { (tcbR v) with tcbPriority := p }))
      (kh v scS) (kh v ep) (kh v nt) (kh v rp) (kh v rs)) :=
  not_integrity_tcbPriority (p := tR) (t := tcbR v) (t' := { (tcbR v) with tcbPriority := p })
    (by show labelOf tR ∉ ({true} : Set Bool); simp [labelOf_tR]) (kh_tR v)
    (kE_tR (v := v) (ts := kh v tS) (tr := some (.tcb { (tcbR v) with tcbPriority := p })) (sc := kh v scS)
      (e := kh v ep) (n := kh v nt) (r := kh v rp) (q := kh v rs))
    hp

end

end Fl4ProofsA64.P4.WitIpc
