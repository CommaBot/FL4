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

The post does not re-establish `JSyscallA`: `syscall.finish` does, from `A64RelS3`.

`InvSpecA` is the spec side of one invocation, the shape each group discharges from its arms (`<Group>.invSpecA`,
e.g. `Stage3InvSpecIpcA`).

Named premises: none here.
-/
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4SpecA64.Ext.Invocation
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EmptyA
import Fl4ProofsA64.P3.CnodeCopyA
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

open Fl4Spec Fl4SpecA64 Classical in
/-- [J] **The spec side of one invocation** (module docstring). `done` is `false` for a preempted perform. -/
def InvSpecA (calling blocking donate done : Bool) (label : Fl4SpecA64.Data) (args : List Fl4SpecA64.Data)
    (cptr : Fl4SpecA64.CapRef) (slot : Fl4SpecA64.CslotPtr) (cap : Fl4SpecA64.Cap)
    (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
    (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  ∃ oper σ1, (.ok oper, σ) ∈
      ((fl4DecodeInvocation (Z := Unit) calling false label args cptr slot cap excaps buffer).run σ).1 ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    PerfSpecA blocking calling donate done oper σ.curThread σ1 σ'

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
  refine ⟨oper, σ1, hdec cptr, hset, ?_⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨hperf, fun _ _ _ => rfl⟩⟩

/-- An invocation whose perform is a non-preemptible step and the empty reply. -/
theorem perform_thenNilA {m : PMonad Unit Unit} {σ σ' : State Unit} (h : (.ok (), σ') ∈ (m.run σ).1) :
    (.ok [], σ') ∈ ((do m; Fl4Spec.NonDetE.returnOk ([] : List Data) : PMonad Unit (List Data)).run σ).1 := by
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok (), σ'), h, Set.mem_singleton _⟩

end pin

variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The record at a body's end** (module docstring). `n` is the core bound (`finish` uses
`fl4A64Platform.numNodes`); `Cs` the entry's kernel cores (`XSetsA.Cs`, which no body changes). -/
def A64RelS3 (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    Z.Cs = Cs ∧
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m ∧
    Sched.BodyOKA σ m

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
      Out σ' ∧ L.curW s' = L.curW s ∧ A64RelS3 st AR ar nA n Cs s' a' σ' m

variable {st}

theorem DispPostOkA.post {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {n : Nat} {Cs : Set U64} {s : S}
    {a : A} {m : Fl4SpecA64.McState} {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : Fl4SpecA64.State Unit → Prop}
    (h : DispPostOkA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar nA n Cs s a m lbl len slot blk call don fp buf extra Out :=
  let ⟨s', a', σ', h⟩ := h
  ⟨_, s', a', σ', h⟩

theorem A64RelS3.ofJ {AR : A → HwRootA → Prop} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Cs : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (B : Sched.BodyOKA σ m) (hCs : Z.Cs = Cs := by rfl) : A64RelS3 st AR ar nA n Cs s a σ m :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCs, J, B⟩

end

end Fl4ProofsA64.P3
