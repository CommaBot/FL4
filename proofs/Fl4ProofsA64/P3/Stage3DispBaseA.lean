/-
P3 (aarch64, A64-P3 Stage 3, T3 dispatch): **the shape of the dispatch top** (after x86 `VEAnyX.outerS3`).

* `A64RelS3`: **the record at a body's end** (the `KRec` of `P3/Stage3KEntryTopA`): the Stage-3 record at some ghost
  sets whose cores are `Cs`, with the body-end facts `BodyOKA` (`P3/Stage3BodyOKA`). `AR` is arbitrary: a line that
  also tracks a machine relation instantiates it (`withMRA AR0 MR ms`).
* `DispPostA`: what one system-call invocation gives. FL4's `decode_invocation`, **at the cap the invoked slot
  holds** (`capA st s slot`), returns; the spec outcome `Out` holds of some spec state; the current thread word is
  kept; `A64RelS3` holds there.

A group of lifted arms is an inductive scope predicate (`VsScopeA`, `CnScopeA`) with a `sound` theorem into
`DispPostA`; the top (`Stage3DispTopA`) is their disjunction. A new group adds a module and a disjunct.

* `A64RelPS3` (integration): the record at a **preempted** invocation's end, with `Sched.BodyPPA` (`BodyOKA` less
  `OffOKA`, head readiness under `BodyExitA.budget`'s guard) for `BodyOKA`, at a hidden view `m'` grown from `m`
  (`A64RelPS3at`). `A64RelRS3 r` /
  `A64RelES3 e` pick it by FL4's result / the spec's outcome; `DispPostRA` is `DispPostA` with `A64RelRS3`
  (`DispPostA.toR`), what the dispatch top gives.

The post does not re-establish `JSyscallA`: `syscall.finish` does, from `A64RelS3`.

`InvSpecA` is the spec side of one invocation, the shape each group discharges from its arms (`<Group>.invSpecA`,
e.g. `Stage3InvSpecIpcA`).

Named premises: none here.
-/
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3ChKeepA
import Fl4SpecA64.Ext.Invocation
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.McGrowA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

/-- The success epilogue of `fl4HandleInvocationR` (spec side, after the perform). -/
def epiSpecA (calling : Bool) (t : Fl4SpecA64.ObjRef) (reply : List Fl4SpecA64.Data) :
    Fl4SpecA64.SMonad Unit Unit := do
  let state ← Fl4SpecA64.getThreadState t
  match state with
  | .restart => do
    Fl4Spec.NonDet.when calling <| Fl4SpecA64.replyFromKernel t (0, reply)
    Fl4SpecA64.setThreadState t .running
  | _ => return ()

open Fl4Spec Fl4SpecA64 Classical in
/-- **The spec side of the perform of a done / preempted invocation.** A done one returns `reply`, either at the
state `σ'` the record holds at (the caller no longer `Restart` unless the reply is empty: the perform replies itself),
or at an earlier state `σ2` from which the spec's own epilogue (`epiSpecA`: reply and resume) reaches `σ'` (arms FL4
replies for inside its decode: `ARMPageGetAddress`, `ARMPageTestAndClearAccessed`). `done` is `false` for a preempted
perform. -/
def PerfSpecA (blocking calling donate done : Bool) (oper : Fl4Invocation) (t : ObjRef) (σ1 σ' : Fl4SpecA64.State Unit) :
    Prop :=
  if done then
    ∃ reply, ((.ok reply, σ') ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate oper).run σ1).1 ∧
        ∀ x, σ'.kheap t = some (.tcb x) → x.tcbState = .restart → reply = []) ∨
      ∃ σ2, (.ok reply, σ2) ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate oper).run σ1).1 ∧
        ((), σ') ∈ (epiSpecA calling t reply σ2).1
  else (.error (), σ') ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate oper).run σ1).1

/-- **What a preempted invocation's exit state keeps for the preemption path's charge** (G3 input, integration): no
switch is pending, the current thread is in no ready queue and not in the release queue, its TCB has no scheduling
context or the current one, it is runnable while the action is `resume_cur_thread`, and the thread bound to an active
non-idle current SC is outside the release queue, and the current SC is chargeable (`CurScChargeableA`, carried by
the deletion loop). Only
a `Preempted` invocation owes it (CNode Delete / Revoke today, from G2's `DelPreSchedA`; the other groups' `done = false`
case is closed by their decode result). -/
def PreExitA (σ : Fl4SpecA64.State Unit) : Prop :=
  (∀ t, σ.schedulerAction ≠ .switchThread t) ∧ (∀ d p, σ.curThread ∉ σ.readyQueues d p) ∧
    (∀ x, σ.kheap σ.curThread = some (.tcb x) →
      x.tcbSchedContext = none ∨ x.tcbSchedContext = some σ.curSc) ∧
    σ.curThread ∉ σ.releaseQueue ∧
    (σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      Fl4SpecA64.runnable x.tcbState = true) ∧
    (∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → Fl4SpecA64.scActive y = true →
      σ.curSc ≠ Fl4SpecA64.idleScPtr → ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue) ∧
    CurScChargeableA σ

open Fl4Spec Fl4SpecA64 Classical in
/-- [J] **The spec side of one invocation** (module docstring). `done` is `false` for a preempted perform, which then
also leaves `PreExitA` at the final state. -/
def InvSpecA (calling blocking donate done : Bool) (label : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (cptr : Fl4SpecA64.CapRef) (slot : Fl4SpecA64.CslotPtr) (cap : Fl4SpecA64.Cap)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
    (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∃ oper σ1, (.ok oper, σ) ∈
      ((fl4DecodeInvocation (Z := Unit) calling false label args cptr slot cap excaps buffer).run σ).1 ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    PerfSpecA blocking calling donate done oper σ.curThread σ1 σ' ∧ (done = false → PreExitA σ')

/-! ## Pinning the scopes' spec data -/

section pin
open Fl4Spec Fl4SpecA64 Classical

/-- **The front end's outcomes** of the current thread's invocation at the FL4 slot `slot`: message info, the spec
slot and its cap, the extra caps, the IPC buffer and the message words. Each is determined (`σ`, `slot`). -/
structure FrontPinA (th : TypedHeapA) (σ : State Unit) (slot : U64) (mi : MessageInfo) (sl : CslotPtr) (c : Cap)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (args : List Data) : Prop where
  hmi : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False)
  hslot : slot = cslotAddrA sl
  habs : AbsSlotA th sl
  hcap : getCap (Z := Unit) sl σ = ({(c, σ)}, False)
  hbuf : lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False)
  hex : (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False)
  hargs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False)

/-- **The pin of an arm's spec operation**: the spec decode of the actual cap and message has the outcome `oper`
(membership: l4v's ASID-pool assign picks any free ASID). Discharged by `P3/Stage3Pin{Vs,Cn}A`. -/
def DecPinA (calling : Bool) (th : TypedHeapA) (σ : State Unit) (slot : U64) (oper : Fl4Invocation) : Prop :=
  ∃ mi sl c excaps buffer args, FrontPinA th σ slot mi sl c excaps buffer args ∧
    ∀ cptr : CapRef, (.ok oper, σ) ∈
      ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args cptr sl c excaps buffer).run σ).1

/-- **`InvSpecA` from a pinned operation** and its perform from the restarted state. -/
theorem InvSpecA.ofPin {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {σ σ1 σ' : State Unit} {slot : U64}
    {call blk don : Bool} {oper : Fl4Invocation} (pin : DecPinA call th σ slot oper)
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA th σ slot mi sl c excaps buffer args) (cptr : CapRef)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4PerformInvocation (Z := Unit) blk call don oper).run σ1).1) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨mi0, sl0, c0, ex0, b0, a0, F0, hdec⟩ := pin
  have e1 := single_fstA (F0.hmi.symm.trans F.hmi)
  subst e1
  have e2 := cslotAddrA_inj hP F0.habs F.habs (F0.hslot.symm.trans F.hslot)
  subst e2
  have e3 := single_fstA (F0.hcap.symm.trans F.hcap)
  have e4 := single_fstA (F0.hbuf.symm.trans F.hbuf)
  subst e3 e4
  have e5 := Except.ok.inj (single_fstA (F0.hex.symm.trans F.hex))
  have e6 := single_fstA (F0.hargs.symm.trans F.hargs)
  subst e5 e6
  refine ⟨oper, σ1, hdec cptr, hset, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨hperf, fun _ _ _ => rfl⟩⟩

/-- `InvSpecA.ofPin` for a preempted perform (`done = false`). -/
theorem InvSpecA.ofPinPre {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {σ σ1 σ' : State Unit} {slot : U64}
    {call blk don : Bool} {oper : Fl4Invocation} (pin : DecPinA call th σ slot oper)
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA th σ slot mi sl c excaps buffer args) (cptr : CapRef)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.error (), σ') ∈ ((fl4PerformInvocation (Z := Unit) blk call don oper).run σ1).1)
    (pre : PreExitA σ') :
    InvSpecA call blk don false mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨mi0, sl0, c0, ex0, b0, a0, F0, hdec⟩ := pin
  have e1 := single_fstA (F0.hmi.symm.trans F.hmi)
  subst e1
  have e2 := cslotAddrA_inj hP F0.habs F.habs (F0.hslot.symm.trans F.hslot)
  subst e2
  have e3 := single_fstA (F0.hcap.symm.trans F.hcap)
  have e4 := single_fstA (F0.hbuf.symm.trans F.hbuf)
  subst e3 e4
  have e5 := Except.ok.inj (single_fstA (F0.hex.symm.trans F.hex))
  have e6 := single_fstA (F0.hargs.symm.trans F.hargs)
  subst e5 e6
  refine ⟨oper, σ1, hdec cptr, hset, ?_, fun _ => pre⟩
  unfold PerfSpecA
  rw [if_neg Bool.false_ne_true]
  exact hperf

/-- An invocation whose perform is a non-preemptible step and the empty reply. -/
theorem perform_thenNilA {m : PMonad Unit Unit} {σ σ' : State Unit} (h : (.ok (), σ') ∈ (m.run σ).1) :
    (.ok [], σ') ∈ ((do m; Fl4Spec.NonDetE.returnOk ([] : List Data) : PMonad Unit (List Data)).run σ).1 := by
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok (), σ'), h, Set.mem_singleton _⟩

end pin

open Fl4SpecA64 in
/-- [J] **What a preempted invocation leaves for `after_invocation`'s preemption path** (integration): `BodyOKA` with
the head facts weakened to `OffReadyA` under `BodyExitA.budget`'s guard. Both a body end (`BodyOKA.toPP`) and the
deletion loop's `Preempted` exit (`BodyPreA.toPP`) give it. -/
structure Sched.BodyPPA (σ : State Unit) (m : McState) : Prop where
  validTime : ValidMachineTimeA σ
  ready : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → (σ.curSc = idleScPtr ∨ scActive y = true) →
    σ.consumedTime ≠ 0 ∨ σ.schedulerAction = .resumeCurThread → OffReadyA σ
  ctAct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
    ActivateStateOKA x.tcbState
  sw : SwA σ
  scNotIdle : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc
  owner : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true → σ.curSc ≠ idleScPtr →
    σ.consumedTime ≠ 0 → ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue

open Fl4SpecA64 in
theorem Sched.BodyOKA.toPP {σ : State Unit} {m : McState} (B : Sched.BodyOKA σ m) : Sched.BodyPPA σ m :=
  ⟨B.validTime, fun y n hk hg hc => (B.budget y n hk hg hc).1, B.ctAct, B.sw, B.scNotIdle, B.owner⟩

variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The record at a body's end** (module docstring). `n` is the core bound (`finish` uses
`fl4A64Platform.numNodes`); `Cs` the entry's kernel cores (`XSetsA.Cs`, which no body changes). -/
def A64RelS3fx (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    Z.Cs = Cs ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m ∧
    Sched.BodyOKA σ m

/-- **The record at a body's end, at the view the body left** (R1): `A64RelS3at … m m'` is `A64RelS3fx` at the grown
view `m'` (`McGrowA m m'`: a Retype that creates a TCB or resets changes the ghost `McState`). -/
def A64RelS3at (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m m' : Fl4SpecA64.McState) : Prop :=
  McGrowA m m' ∧ A64RelS3fx st AR ar nA n Cs s a σ m'

/-- **The record at a body's end** (module docstring): `A64RelS3 … m` hides the view `m'` the body left. -/
def A64RelS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ m' : Fl4SpecA64.McState, A64RelS3at st AR ar nA n Cs s a σ m m'

/-- **The record at a preempted invocation's end, at a fixed view** (integration): `A64RelS3fx` with `BodyPPA` for
`BodyOKA`. -/
def A64RelPS3fx (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    Z.Cs = Cs ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m ∧
    Sched.BodyPPA σ m

/-- **The record at a preempted invocation's end, at the view the invocation left** (as `A64RelS3at`: a preempted
Untyped reset has already dropped the dead threads' affinities). -/
def A64RelPS3at (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m m' : Fl4SpecA64.McState) : Prop :=
  McGrowA m m' ∧ A64RelPS3fx st AR ar nA n Cs s a σ m'

/-- **The record at a preempted invocation's end** (module docstring): `A64RelPS3 … m` hides the view `m'`. -/
def A64RelPS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ m' : Fl4SpecA64.McState, A64RelPS3at st AR ar nA n Cs s a σ m m'

/-- The record by FL4's invocation result: `A64RelPS3` after `Preempted`, `A64RelS3` otherwise. -/
def A64RelRS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64)
    (r : core.result.Result Unit error.Exc) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    Prop :=
  match r with
  | .Err .Preempted => A64RelPS3 st AR ar nA n Cs s a σ m
  | _ => A64RelS3 st AR ar nA n Cs s a σ m

/-- The record by the spec's invocation outcome: `A64RelPS3` after a preemption, `A64RelS3` otherwise. -/
def A64RelES3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64)
    (e : Except Unit Unit) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (Clock : A → Fl4SpecA64.MachineState → Prop) : Prop :=
  match e with
  | .ok _ => A64RelS3 st AR ar nA n Cs s a σ m
  | .error _ => A64RelPS3 st AR ar nA n Cs s a σ m ∧ PreExitA σ ∧ Clock a σ.machineState

/-- **`DispPostA` with the record by result** (integration: what the dispatch top gives). -/
def DispPostRA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (m : Fl4SpecA64.McState) (Clock : A → Fl4SpecA64.MachineState → Prop) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  ∃ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
    syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra = ok (r, s', a') ∧
      Out σ' ∧ L.curW s' = L.curW s ∧ A64RelRS3 st AR ar nA n Cs r s' a' σ' m ∧
      (r = .Err error.Exc.Preempted → Clock a' σ'.machineState)

/-- **`DispPostA` with a successful decode** (every arm of the VSpace and CNode groups). -/
def DispPostOkA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (m : Fl4SpecA64.McState) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  ∃ (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
    syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (core.result.Result.Ok (), s', a') ∧
      Out σ' ∧ L.curW s' = L.curW s ∧ A64RelS3 st AR ar nA n Cs s' a' σ' m

/-- **One invocation's result** (module docstring). -/
def DispPostA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (m : Fl4SpecA64.McState) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (Out : Fl4SpecA64.State Unit → Prop) : Prop :=
  ∃ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
    syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra = ok (r, s', a') ∧
      Out σ' ∧ L.curW s' = L.curW s ∧ A64RelS3 st AR ar nA n Cs s' a' σ' m ∧ r ≠ .Err error.Exc.Preempted

variable {st}

theorem DispPostOkA.post {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s : S}
    {a : A} {m : Fl4SpecA64.McState} {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : Fl4SpecA64.State Unit → Prop}
    (h : DispPostOkA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out :=
  let ⟨s', a', σ', h⟩ := h
  ⟨_, s', a', σ', h.1, h.2.1, h.2.2.1, h.2.2.2, fun e => by cases e⟩

theorem VsErrRelA.ne_preempted {e : error.Exc} {e' : Fl4SpecA64.SyscallError} (h : VsErrRelA e e') :
    e ≠ error.Exc.Preempted := by
  rintro rfl
  rcases h with h | ⟨n, h, -⟩
  · exact h
  · cases h

theorem A64RelS3.toR {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s : S}
    {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} (R : A64RelS3 st AR ar nA n Cs s a σ m)
    (r : core.result.Result Unit error.Exc) (hnp : r ≠ .Err error.Exc.Preempted) :
    A64RelRS3 st AR ar nA n Cs r s a σ m := by
  rcases r with _ | (_ | _ | _ | _) <;> first | exact R | exact absurd rfl hnp

theorem DispPostA.toR {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s : S}
    {a : A} {m : Fl4SpecA64.McState} {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : Fl4SpecA64.State Unit → Prop}
    {Clock : A → Fl4SpecA64.MachineState → Prop}
    (h : DispPostA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out) :
    DispPostRA st AR ar nA n Cs s a m Clock lbl len slot blk call don fp buf extra Out :=
  let ⟨r, s', a', σ', e, o, c, R, hnp⟩ := h
  ⟨r, s', a', σ', e, o, c, R.toR r hnp, fun h => absurd h hnp⟩

theorem A64RelS3.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (B : Sched.BodyOKA σ m) (hCs : Z.Cs = Cs := by rfl) : A64RelS3 st AR ar nA n Cs s a σ m :=
  ⟨m, McGrowA.refl m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

theorem A64RelS3.ofJg {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64} (hg : McGrowA m m')
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m')
    (B : Sched.BodyOKA σ m') (hCs : Z.Cs = Cs := by rfl) : A64RelS3 st AR ar nA n Cs s a σ m :=
  ⟨m', hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

theorem A64RelS3fx.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (B : Sched.BodyOKA σ m) (hCs : Z.Cs = Cs := by rfl) : A64RelS3fx st AR ar nA n Cs s a σ m :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

/-- `A64RelS3` over a grown view is `A64RelS3` at the base view. -/
theorem A64RelS3.grow {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState} {n : Nat} {Cs : Set U64} (hg : McGrowA m m')
    (R : A64RelS3 st AR ar nA n Cs s a σ m') : A64RelS3 st AR ar nA n Cs s a σ m :=
  let ⟨m'', h, R'⟩ := R
  ⟨m'', hg.trans h, R'⟩

theorem A64RelPS3.ofJg {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64} (hg : McGrowA m m')
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m')
    (B : Sched.BodyPPA σ m') (hCs : Z.Cs = Cs := by rfl) : A64RelPS3 st AR ar nA n Cs s a σ m :=
  ⟨m', hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

theorem A64RelPS3.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (B : Sched.BodyPPA σ m) (hCs : Z.Cs = Cs := by rfl) : A64RelPS3 st AR ar nA n Cs s a σ m :=
  A64RelPS3.ofJg (McGrowA.refl m) J B hCs

/-- A record at the grown view `m'` is a record at `m`. -/
theorem A64RelS3fx.toS3 {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState} {n : Nat} {Cs : Set U64} (hg : McGrowA m m')
    (R : A64RelS3fx st AR ar nA n Cs s a σ m') : A64RelS3 st AR ar nA n Cs s a σ m :=
  ⟨m', hg, R⟩

end

end Fl4ProofsA64.P3
