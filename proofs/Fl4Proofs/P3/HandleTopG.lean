/-
P3 (line mmuAD, gen 42b66, option (b) step b1): **`handle_invocation` generic over the spec's decoder and
dispatcher** (`handle_invocation_refinesMXPG`).

FL4's `syscall::handle_invocation` decodes every cap with one `decode_invocation`; the spec has two top-level
handlers that differ only there: `fl4HandleInvocationR` (Ext/ReplyError: `fl4DecodeInvocation`,
`fl4PerformInvocation`) and `fl4HandleInvocationVF` (Ext/VirtKernelF: `fl4DecodeInvocationV`,
`fl4PerformInvocationVF onCore remoteCur`). This module states the composition once, over an invocation type `ι`
with a decoder `dec` and a dispatcher `perf`:

* **`hiG dec perf rep`**: the spec's handler with `dec` / `perf`; `fl4HandleInvocationR_hiG` and
  `fl4HandleInvocationVF_hiG` (both `rfl`). The phases `hiMEG` / `hiMFinG` (HandleTop's `hiME` / `hiMFin`;
  JAtZV3HiTop's `hiMEV` / `hiMFinVF` are their instances at the extended dispatcher), `hi_memG`, `hiMEG_run`,
  `hiMFinG_ok`, `hiMFinG_pre` (the lookup phase `hiMF` does not depend on `dec` / `perf`).
* The posts over `perf`: **`TopPostDMXG`** (an empty result on success: HandleTopX's `TopPostDMX`),
  `TopPostDMXPG` (XTopJointCnDel's `TopPostDMXP`), **`TopPostRMXG`** (a decode that replies itself, with data:
  VsDecReply's `TopPostRMX`), `DecOKDMXPG`, `DecOKRMXG`, **`XCapPG`** (XTopJointCnDel's `XCapP`: both arms),
  **`HIPostMXPG`** (XTopJointEntry's `HIPostMXP`). Each native def is the instance at `fl4DecodeInvocation` /
  `fl4PerformInvocation` by `rfl` (`TopPostDMX_G`, `TopPostRMX_G`, `XCapP_G`); the native defs are unchanged.
* **`handle_invocation_refinesMXPG`**: XTopJointEntry's `handle_invocation_refinesMXP` over `(dec, perf)` (its
  proof moved here; the native theorem is now its instance). The premises are the native theorem's with `hPK` over
  `perf` and `hDec` asking `XCapPG dec perf`.

`ifP_ok` / `ifP_X` moved here from XTopJointEntry (statements unchanged).

No named premise; no existing statement changed.
-/
import Fl4Proofs.P3.XTopJointCnDel
import Fl4Spec.Ext.VirtKernelF
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical

noncomputable section

/-! ## The spec's handler over a decoder and a dispatcher -/

section
open Fl4Spec
variable {Z : Type} [StateExt Z] {ι : Type}

/-- **`fl4HandleInvocationR` over a decoder `dec` and a dispatcher `perf`** (module docstring). -/
def hiG (dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) → Option ObjRef →
      SEMonad Z ι)
    (perf : Bool → Bool → Bool → ι → PMonad Z (List Data)) (reportError : Bool)
    (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) : PMonad Z Unit := do
  let thread ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
  let info ← withoutPreemption <| getMessageInfo thread
  syscall
    (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <|
                         lookupCapAndSlot thread cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
       let extracaps ← lookupExtraCaps thread buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer))
    (fun fault => NonDet.when blocking <| handleFault thread fault)
    (fun (slot, cap, extracaps, buffer) => do
          let args ← NonDetE.liftE <| getMrs thread buffer info
          dec firstPhase info.miLabel args cptr slot cap extracaps buffer)
    (fun err => NonDet.when calling <|
          fl4ReplyFromKernelError reportError thread <| msgFromSyscallError err)
    (fun oper => do
          withoutPreemption <| setThreadState thread .restart
          let reply ← perf blocking calling canDonate oper
          withoutPreemption <| do
              let state ← getThreadState thread
              match state with
              | .restart => do
                NonDet.when calling <|
                  replyFromKernel thread (0, reply)
                setThreadState thread .running
              | _ => return ())

/-- `fl4HandleInvocationR` is `hiG` at the native decoder and dispatcher. -/
theorem fl4HandleInvocationR_hiG (rep calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    fl4HandleInvocationR (Z := Z) rep calling blocking canDonate firstPhase cptr =
      hiG fl4DecodeInvocation fl4PerformInvocation rep calling blocking canDonate firstPhase cptr := rfl

/-- `fl4HandleInvocationVF` is `hiG` at the extended decoder and dispatcher. -/
theorem fl4HandleInvocationVF_hiG (onCore remoteCur : ObjRef → Bool) (rep calling blocking canDonate firstPhase : Bool)
    (cptr : CapRef) :
    fl4HandleInvocationVF (Z := Z) onCore remoteCur rep calling blocking canDonate firstPhase cptr =
      hiG fl4DecodeInvocationV (fl4PerformInvocationVF onCore remoteCur) rep calling blocking canDonate firstPhase
        cptr := rfl

end

section
open Fl4Spec
variable {ι : Type}

/-- The decode phase over `dec` (HandleTop's `hiME`). -/
def hiMEG (dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) → Option ObjRef →
      SEMonad Unit ι)
    (thread : ObjRef) (info : MessageInfo) (cptr : CapRef) (firstPhase : Bool) :
    CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef → SEMonad Unit ι :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs thread buffer info
    dec firstPhase info.miLabel args cptr slot cap extracaps buffer

/-- The invocation phase over `perf` (HandleTop's `hiMFin`). -/
def hiMFinG (perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)) (thread : ObjRef)
    (calling blocking canDonate : Bool) : ι → PMonad Unit Unit :=
  fun oper => do
    withoutPreemption <| setThreadState thread .restart
    let reply ← perf blocking calling canDonate oper
    withoutPreemption <| do
        let state ← getThreadState thread
        match state with
        | .restart => do
          NonDet.when calling <|
            replyFromKernel thread (0, reply)
          setThreadState thread .running
        | _ => return ()

theorem hi_memG (dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) →
      Option ObjRef → SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)) (rep : Bool) {σ : State Unit}
    {calling blocking canDonate firstPhase : Bool} {cptr : CapRef} {mi : MessageInfo} {t : ObjRef}
    (hcur : σ.curThread = t) (hmi : getMessageInfo (Z := Unit) t σ = ({(mi, σ)}, False))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((syscall (hiMF t mi cptr) (fun fault => NonDet.when blocking <| handleFault t fault)
      (hiMEG dec t mi cptr firstPhase)
      (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep t <| msgFromSyscallError err)
      (hiMFinG perf t calling blocking canDonate)).run σ).1) :
    y ∈ ((hiG (Z := Unit) dec perf rep calling blocking canDonate firstPhase cptr).run σ).1 := by
  unfold hiG
  refine mem_bindE_ok (a := σ.curThread) (s' := σ) (mem_liftE (x := (σ.curThread, σ)) rfl) ?_
  refine mem_bindE_ok (a := mi) (s' := σ) (mem_liftE (x := (mi, σ)) (by rw [hcur, hmi]; rfl)) ?_
  rw [hcur]
  exact h

theorem hiMEG_run {dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) →
      Option ObjRef → SEMonad Unit ι}
    {σ : State Unit} {t : ObjRef} {mi : MessageInfo} {cptr : CapRef} {fp : Bool} {a : Cap}
    {sl : CslotPtr} {buffer : Option ObjRef} {exs : List (Cap × CslotPtr)} {args : List Data}
    (hm : getMrs (Z := Unit) t buffer mi σ = ({(args, σ)}, False)) :
    ExceptT.run (hiMEG dec t mi cptr fp (sl, a, exs, buffer)) σ =
      (dec fp mi.miLabel args cptr sl a exs buffer).run σ := by
  unfold hiMEG
  exact run_bind_ok (run_liftE hm) _

theorem hiMFinG_ok {perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)}
    {σ σ1 σy : State Unit} {t : ObjRef} {calling blocking canDonate : Bool} {inv : ι}
    {rr : List Data} {z : Unit × State Unit}
    (hst : setThreadState (Z := Unit) t .restart σ = ({((), σ1)}, False))
    (hy : (.ok rr, σy) ∈ ((perf blocking calling canDonate inv).run σ1).1)
    (hz : z ∈ (specTail calling t rr σy).1) :
    ((.ok z.1, z.2) : Except Unit Unit × State Unit) ∈ ((hiMFinG perf t calling blocking canDonate inv).run σ).1 := by
  unfold hiMFinG withoutPreemption
  refine mem_bindE_ok (a := ()) (s' := σ1) (mem_liftE (x := ((), σ1)) (by rw [hst]; rfl)) ?_
  refine mem_bindE_ok (a := rr) (s' := σy) hy ?_
  exact mem_liftE hz

theorem hiMFinG_pre {perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)}
    {σ σ1 σy : State Unit} {t : ObjRef} {calling blocking canDonate : Bool} {inv : ι}
    (hst : setThreadState (Z := Unit) t .restart σ = ({((), σ1)}, False))
    (hy : (.error (), σy) ∈ ((perf blocking calling canDonate inv).run σ1).1) :
    ((.error (), σy) : Except Unit Unit × State Unit) ∈ ((hiMFinG perf t calling blocking canDonate inv).run σ).1 := by
  unfold hiMFinG withoutPreemption
  refine mem_bindE_ok (a := ()) (s' := σ1) (mem_liftE (x := ((), σ1)) (by rw [hst]; rfl)) ?_
  exact mem_bindE_err hy

end

/-! ## The posts over the dispatcher -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A) {ι : Type}

/-- **HandleTopX's `TopPostDMX` over a dispatcher `perf`** (an empty result on success). -/
def TopPostDMXG (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X : S → A → Fl4Spec.State Unit → Prop) (σ : Fl4Spec.State Unit) (blk call don : Bool)
    (m : Fl4Spec.SEMonad Unit ι) (s : S) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ (∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∧
    X res.2.1 res.2.2 σ) ∨
  (∃ inv, DecOut m σ inv ∧ ∃ σ1,
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ y ∈ ((perf blk call don inv).run σ1).1, (∃ th' G',
      ((res.1 = .Ok () ∧ y.1 = .ok []) ∨ (res.1 = .Err .Preempted ∧ y.1 = .error ())) ∧
      Placed th' ∧ CRel th' (L.mem res.2.1) y.2 G' ∧ FinInv th' (L.mem res.2.1) y.2 G' ∧
      DomRel (L.mem res.2.1) (L.ksb res.2.1) y.2 ∧ MdbOKV (L.ksb res.2.1) (L.mem res.2.1) G') ∧
      X res.2.1 res.2.2 y.2)

theorem TopPostDMX_G {X : S → A → Fl4Spec.State Unit → Prop} {σ : Fl4Spec.State Unit} {blk call don : Bool}
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation} {s : S} {res : core.result.Result Unit error.Exc × S × A} :
    TopPostDMX (L := L) X σ blk call don m s res =
      TopPostDMXG (L := L) Fl4Spec.fl4PerformInvocation X σ blk call don m s res := rfl

/-- XTopJointCnDel's `TopPostDMXP` over `perf`: `XP` after a preempted invocation. -/
def TopPostDMXPG (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (σ : Fl4Spec.State Unit) (blk call don : Bool)
    (m : Fl4Spec.SEMonad Unit ι) (s : S) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  TopPostDMXG (L := L) perf (fun s a σ => if res.1 = .Err .Preempted then XP s a σ else X s a σ) σ blk call don m s res

/-- **VsDecReply's `TopPostRMX` over `perf`**: a decode that replies itself (the result's data written by FL4's
decode, `Running` set). -/
def TopPostRMXG (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X : S → A → Fl4Spec.State Unit → Prop) (σ : Fl4Spec.State Unit) (blk call don : Bool)
    (m : Fl4Spec.SEMonad Unit ι) (ct : U64) (s : S)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ (∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∧
    X res.2.1 res.2.2 σ) ∨
  res.1 = .Ok () ∧ L.mem res.2.1 (stA ct) ≠ sched.TS_RESTART ∧
  ∃ inv, DecOut m σ inv ∧ ∃ σ1,
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ rr σy, (.ok rr, σy) ∈ ((perf blk call don inv).run σ1).1 ∧
      ∃ z ∈ (specTail call ct.bv rr σy).1, RelTopM (L := L) res.2.1 z.2 ∧ X res.2.1 res.2.2 z.2

theorem TopPostRMX_G {X : S → A → Fl4Spec.State Unit → Prop} {σ : Fl4Spec.State Unit} {blk call don : Bool}
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4Invocation} {ct : U64} {s : S}
    {res : core.result.Result Unit error.Exc × S × A} :
    TopPostRMX (L := L) X σ blk call don m ct s res =
      TopPostRMXG (L := L) Fl4Spec.fl4PerformInvocation X σ blk call don m ct s res := rfl

/-- XTopJointCnDel's `DecOKDMXP` over `(dec, perf)`. -/
abbrev DecOKDMXPG (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (s : S) (ar : A) (σ : Fl4Spec.State Unit)
    (lbl length slot : U64) (c : capability.Cap) (blk call don fp : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slbl : Fl4Spec.Data)
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) : Prop :=
  syscall.decode_invocation st arI s ar lbl length slot c blk call don fp buf extra ⦃ res =>
    TopPostDMXPG (L := L) perf X XP σ blk call don (dec fp slbl args ci sl (absCap c) excaps buffer) s res ⦄

/-- VsDecReply's `DecOKRMX` over `(dec, perf)`. -/
abbrev DecOKRMXG (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X : S → A → Fl4Spec.State Unit → Prop) (s : S) (ar : A) (σ : Fl4Spec.State Unit)
    (lbl length slot : U64) (c : capability.Cap)
    (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slbl : Fl4Spec.Data)
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (ct : U64) : Prop :=
  syscall.decode_invocation st arI s ar lbl length slot c blk call don fp buf extra ⦃ res =>
    TopPostRMXG (L := L) perf X σ blk call don (dec fp slbl args ci sl (absCap c) excaps buffer) ct s res ⦄

/-- **XTopJointCnDel's `XCapP` over `(dec, perf)`**: the decode and invocation of the cap, with an empty result
(`DecOKDMXPG`) or replying itself with data (`DecOKRMXG`). -/
def XCapPG (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (s : S) (ar : A) (σ : Fl4Spec.State Unit) (lbl length slot : U64)
    (c : capability.Cap) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (slbl : Fl4Spec.Data) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (ct : U64) : Prop :=
  DecOKDMXPG (L := L) arI dec perf X XP s ar σ lbl length slot c blk call don fp buf extra slbl args ci sl excaps
      buffer ∨
    DecOKRMXG (L := L) arI dec perf X s ar σ lbl length slot c blk call don fp buf extra slbl args ci sl excaps buffer ct

theorem XCapP_G {X XP : S → A → Fl4Spec.State Unit → Prop} {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    {lbl length slot : U64} {c : capability.Cap} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slbl : Fl4Spec.Data} {args : List Fl4Spec.Data}
    {ci : Fl4Spec.CapRef} {sl : Fl4Spec.CslotPtr} {excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    {buffer : Option Fl4Spec.ObjRef} {ct : U64} :
    XCapP (L := L) arI X XP s ar σ lbl length slot c blk call don fp buf extra slbl args ci sl excaps buffer ct =
      XCapPG (L := L) arI Fl4Spec.fl4DecodeInvocation Fl4Spec.fl4PerformInvocation X XP s ar σ lbl length slot c blk
        call don fp buf extra slbl args ci sl excaps buffer ct := rfl

/-- **XTopJointEntry's `HIPostMXP` over `(dec, perf)`**: an outcome of `hiG dec perf rep` of FL4's kind, related,
with `XP` after a preempted invocation and `X` after any other. -/
def HIPostMXPG (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (rep : Bool) (σ : Fl4Spec.State Unit)
    (calling blocking canDonate firstPhase : Bool) (cptr : Fl4Spec.CapRef)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ y ∈ ((hiG (Z := Unit) dec perf rep calling blocking canDonate firstPhase cptr).run σ).1,
    ((res.1 = .Ok () ∧ y.1 = .ok ()) ∨ (res.1 = .Err .Preempted ∧ y.1 = .error ())) ∧
    RelTopM (L := L) res.2.1 y.2 ∧
    (if res.1 = .Err .Preempted then XP res.2.1 res.2.2 y.2 else X res.2.1 res.2.2 y.2)

theorem ifP_ok {X XP : S → A → Fl4Spec.State Unit → Prop} {r : core.result.Result Unit error.Exc} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} (h : r = .Ok ()) (hx : X s a σ) :
    (if r = .Err .Preempted then XP s a σ else X s a σ) := by
  subst h; rw [if_neg (fun h => by cases h)]; exact hx

theorem ifP_X {X XP : S → A → Fl4Spec.State Unit → Prop} {r : core.result.Result Unit error.Exc} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} (h : r ≠ .Err .Preempted)
    (hx : if r = .Err .Preempted then XP s a σ else X s a σ) : X s a σ := by
  rw [if_neg h] at hx; exact hx

/-! ## The composition -/

/-- The decoder receives the successful lookup equation for the invoked cap and slot. -/
theorem handle_invocation_refinesMXPG_atLookup
    (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (rep : Bool) (s : S) (ar : A) (σ : Fl4Spec.State Unit) (th : TypedHeap) (G : MdbGhost)
    (hP : Placed th) (hCR : CRel th (L.mem s) σ G) (hFI : FinInv th (L.mem s) σ G)
    (hDR : DomRel (L.mem s) (L.ksb s) σ) (hFR : MdbOKV (L.ksb s) (L.mem s) G)
    (hX0 : X s ar σ)
    (ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : σ.curThread = ct.bv) (htcb : th ct = some .tcb)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    -- the front end's reads (`HIRead`)
    (info : msginfo.MessageInfo) (hinfo : msg.msg_info st s ct = ok info)
    (mi : Fl4Spec.MessageInfo) (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    (buf : U64) (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    (buffer : Option Fl4Spec.ObjRef)
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr)))
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False))
    (hrr : (∃ e exs, r2 = .Ok e ∧ er = .ok exs) ∨
      (∃ f f', r2 = .Err f ∧ er = .error f' ∧ (blocking = true → faults.handle_fault st arI s ar ct f ⦃ r =>
        ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv f' σ).1, RelTopM (L := L) r.1 z.2 ∧ X r.1 r.2 z.2 ⦄)))
    (args : List Fl4Spec.Data) (hmrs : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False))
    -- the fault of a failed lookup
    (hFL : blocking = true → ∀ lf lf', LookupFaultRel lf lf' →
      faults.handle_fault st arI s ar ct (.Cap cptr false lf) ⦃ r =>
        ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv (.capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) false lf') σ).1,
          RelTopM (L := L) r.1 z.2 ∧ X r.1 r.2 z.2 ⦄)
    -- the success tail (from `X` with the invoker still current) and the error reply (at the entry state)
    (hRepS : ∀ (s1 : S) (a1 : A) (σ' : Fl4Spec.State Unit), RelTopM (L := L) s1 σ' → X s1 a1 σ' →
      σ'.curThread = ct.bv → flTail (st := st) ct is_call s1 a1 ⦃ res => res.1 = .Ok () ∧
        ∃ z ∈ (specTail is_call ct.bv [] σ').1, RelTopM (L := L) res.2.1 z.2 ∧ X res.2.1 res.2.2 z.2 ⦄)
    (hRepF : ∀ (a1 : A) (e : error.SysError) (e' : Fl4Spec.SyscallError), X s a1 σ → ErrRel (.Sys e) e' →
      ((if is_call then do
          let s2 ← syscall.reply_error st s ct e
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a1)
        else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s, a1)) :
        Result ((core.result.Result Unit error.Exc) × S × A)) ⦃ res =>
        res.1 = .Ok () ∧ ∃ z ∈ ((Fl4Spec.NonDet.when is_call <|
          Fl4Spec.fl4ReplyFromKernelError rep ct.bv (Fl4Spec.msgFromSyscallError e')) σ).1,
          RelTopM (L := L) res.2.1 z.2 ∧ X res.2.1 res.2.2 z.2 ⦄)
    -- the invocation keeps the current thread
    (hPK : ∀ inv σ1 y, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      y ∈ ((perf blocking is_call can_donate inv).run σ1).1 →
      y.2.curThread = ct.bv)
    -- the decode and invocation of the cap
    (hDec : ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) →
      (Fl4Spec.lookupCapAndSlot (Z := Unit) ct.bv (Fl4Spec.toBl cptr.bv)).run σ =
        ({(.ok (absCap c, sl), σ)}, False) → r2 = .Ok e → er = .ok exs →
      XCapPG (L := L) arI dec perf X XP s ar σ info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e mi.miLabel args (Fl4Spec.toBl cptr.bv) sl exs buffer ct) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      HIPostMXPG (L := L) dec perf X XP rep σ is_call blocking can_donate first_phase (Fl4Spec.toBl cptr.bv) res ⦄ := by
  have hRT0 : RelTopM (L := L) s σ := ⟨th, G, hP, hCR, hFI, hDR, hFR⟩
  unfold syscall.handle_invocation
  rw [hct]; simp only [bind_ok, hinfo]
  refine WP.spec_bind (lookup_slot_refines (Z := Unit) th s σ hCR.1 hCR.2.1 ct htcb cptr) ?_
  rintro r ⟨e, he, hrel, hok⟩
  cases r with
  | Err lf =>
    cases e with
    | ok v => exact hrel.elim
    | error lf' =>
      simp only
      have hl : (Fl4Spec.lookupCapAndSlot (Z := Unit) ct.bv (Fl4Spec.toBl cptr.bv)).run σ =
          ({(.error lf', σ)}, False) := by
        unfold Fl4Spec.lookupCapAndSlot; exact run_bind_error (s := σ) he _
      have hmF := hiMF_lookup_err (mi := mi) hl
      cases blocking
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨(.ok (), σ), hi_memG dec perf rep hcur hmi (mem_syscall_fault (z := ((), σ)) hmF
          (mem_when (fun h => by cases h) (fun _ => rfl))), Or.inl ⟨rfl, rfl⟩, hRT0, ifP_ok rfl hX0⟩
      · simp only [↓reduceIte]
        refine WP.spec_bind (hFL rfl lf lf' hrel) ?_
        rintro ⟨s1, a1⟩ ⟨z, hz, hRT, hXz⟩
        refine (WP.spec_ok _).2 ?_
        exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_fault hmF
          (mem_when (fun _ => hz) (fun h => by cases h))), Or.inl ⟨rfl, rfl⟩, hRT, ifP_ok rfl hXz⟩
  | Ok r1 =>
    cases e with
    | error lf' => exact hrel.elim
    | ok v =>
      obtain ⟨sl, rest⟩ := v
      obtain ⟨hsl, -⟩ := hrel
      obtain ⟨p, hp, hth, -⟩ := hok
      obtain ⟨c, a, hc, hca, hget⟩ := hCR.1.slot_cap hp hth
      have hl : (Fl4Spec.lookupCapAndSlot (Z := Unit) ct.bv (Fl4Spec.toBl cptr.bv)).run σ =
          ({(.ok (a, sl), σ)}, False) := by
        unfold Fl4Spec.lookupCapAndSlot
        rw [run_bind_ok he]
        simp only
        rw [run_bind_ok (run_liftE hget)]
        rfl
      simp only
      rw [slot_cap_eq, hsl, hc]
      simp only [bind_ok, hbuf, hr2]
      rcases hrr with ⟨ex, exs, rfl, rfl⟩ | ⟨f, f', rfl, rfl, hfh⟩
      · simp only
        rw [msgLen_eq]; simp only [bind_ok]
        have hca' : absCap c = a := hca.2
        subst hca'
        have hmF := hiMF_ok (mi := mi) hl hbuffer her
        have hmE := hiMEG_run (dec := dec) (cptr := Fl4Spec.toBl cptr.bv) (fp := first_phase) (a := absCap c)
          (sl := sl) (exs := exs) hmrs
        rcases hDec sl c ex exs ⟨p, hp, hth⟩ hc hget hl rfl rfl with hD | hD
        swap
        · refine WP.spec_bind hD ?_
          rintro ⟨r3, s1, a1⟩ (⟨e3, he3, hs1, ⟨e', hdec, herr⟩, hXe⟩ | ⟨hok3, hne, inv, hdec, σ1, hst, rr, σy, hy, z, hz, hRT, hXz⟩)
          · simp only at he3 hs1
            subst he3 hs1
            cases e3 with
            | Sys e2 =>
              refine WP.spec_mono (hRepF a1 e2 e' hXe herr) ?_
              rintro res ⟨hres, z, hz, hRT, hXz⟩
              exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_err hmF (by rw [hmE, hdec]; rfl) hz),
                Or.inl ⟨hres, rfl⟩, hRT, ifP_ok hres hXz⟩
            | Fault _ => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
            | Lookup _ => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
            | Preempted => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
          simp only at hok3; subst hok3
          refine WP.spec_bind (tcb_state_spec' (st := st) s1 ct) ?_
          rintro v rfl
          rw [if_neg hne]
          refine (WP.spec_ok _).2 ?_
          exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_fin hmF (by rw [hmE]; exact hdec.1)
            (hiMFinG_ok (by rw [← hcur]; exact hst) hy hz)), Or.inl ⟨rfl, rfl⟩, hRT, ifP_ok rfl hXz⟩
        refine WP.spec_bind hD ?_
        rintro ⟨r3, s1, a1⟩ hq
        rcases hq with ⟨e3, he3, hs1, ⟨e', hdec, herr⟩, hXe⟩ |
            ⟨inv, hdec, σ1, hst, y, hy, ⟨th', G', hcase, hP', hCR', hFI', hDR', hFR'⟩, hXy⟩
        · simp only at he3 hs1
          subst he3 hs1
          cases e3 with
          | Sys e2 =>
            refine WP.spec_mono (hRepF a1 e2 e' (ifP_X (r := .Err (.Sys e2)) (fun h => by cases h) hXe) herr) ?_
            rintro res ⟨hres, z, hz, hRT, hXz⟩
            exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_err hmF (by rw [hmE, hdec]; rfl) hz),
              Or.inl ⟨hres, rfl⟩, hRT, ifP_ok hres hXz⟩
          | Fault _ => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
          | Lookup _ => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
          | Preempted => exact absurd herr (by rintro (h | ⟨n, h, -⟩) <;> cases h)
        · rcases hcase with ⟨hok3, hyr⟩ | ⟨hpre, hyr⟩
          · simp only at hok3
            subst hok3
            refine WP.spec_mono (hRepS s1 a1 y.2 ⟨th', G', hP', hCR', hFI', hDR', hFR'⟩
              (ifP_X (r := .Ok ()) (fun h => by cases h) hXy) (hPK inv σ1 y hst hy)) ?_
            rintro res ⟨hres, z, hz, hRT, hXz⟩
            obtain ⟨y1, y2⟩ := y
            simp only at hyr; subst hyr
            exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_fin hmF (by rw [hmE]; exact hdec.1)
              (hiMFinG_ok (by rw [← hcur]; exact hst) hy hz)), Or.inl ⟨hres, rfl⟩, hRT, ifP_ok hres hXz⟩
          · simp only at hpre
            subst hpre
            refine (WP.spec_ok _).2 ?_
            obtain ⟨y1, y2⟩ := y
            simp only at hyr; subst hyr
            exact ⟨(.error (), y2), hi_memG dec perf rep hcur hmi (mem_syscall_fin hmF (by rw [hmE]; exact hdec.1)
              (hiMFinG_pre (by rw [← hcur]; exact hst) hy)), Or.inr ⟨rfl, rfl⟩,
              ⟨th', G', hP', hCR', hFI', hDR', hFR'⟩, hXy⟩
      · simp only
        have hmF := hiMF_extra_err (cptr := Fl4Spec.toBl cptr.bv) hl hbuffer her
        cases blocking
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨(.ok (), σ), hi_memG dec perf rep hcur hmi (mem_syscall_fault (z := ((), σ)) hmF
            (mem_when (fun h => by cases h) (fun _ => rfl))), Or.inl ⟨rfl, rfl⟩, hRT0, ifP_ok rfl hX0⟩
        · simp only [↓reduceIte]
          refine WP.spec_bind (hfh rfl) ?_
          rintro ⟨s1, a1⟩ ⟨z, hz, hRT, hXz⟩
          refine (WP.spec_ok _).2 ?_
          exact ⟨(.ok z.1, z.2), hi_memG dec perf rep hcur hmi (mem_syscall_fault hmF
            (mem_when (fun _ => hz) (fun h => by cases h))), Or.inl ⟨rfl, rfl⟩, hRT, ifP_ok rfl hXz⟩

/-- **`handle_invocation` refines `hiG dec perf rep`, keeping `X` (`XP` if preempted)**: XTopJointEntry's
`handle_invocation_refinesMXP` over the spec's decoder and dispatcher (module docstring). -/
theorem handle_invocation_refinesMXPG
    (dec : Bool → Fl4Spec.Data → List Fl4Spec.Data → Fl4Spec.CapRef → Fl4Spec.CslotPtr → Fl4Spec.Cap →
      List (Fl4Spec.Cap × Fl4Spec.CslotPtr) → Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit ι)
    (perf : Bool → Bool → Bool → ι → Fl4Spec.PMonad Unit (List Fl4Spec.Data))
    (X XP : S → A → Fl4Spec.State Unit → Prop) (rep : Bool) (s : S) (ar : A) (σ : Fl4Spec.State Unit) (th : TypedHeap) (G : MdbGhost)
    (hP : Placed th) (hCR : CRel th (L.mem s) σ G) (hFI : FinInv th (L.mem s) σ G)
    (hDR : DomRel (L.mem s) (L.ksb s) σ) (hFR : MdbOKV (L.ksb s) (L.mem s) G)
    (hX0 : X s ar σ)
    (ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : σ.curThread = ct.bv) (htcb : th ct = some .tcb)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    -- the front end's reads (`HIRead`)
    (info : msginfo.MessageInfo) (hinfo : msg.msg_info st s ct = ok info)
    (mi : Fl4Spec.MessageInfo) (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    (buf : U64) (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    (buffer : Option Fl4Spec.ObjRef)
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr)))
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False))
    (hrr : (∃ e exs, r2 = .Ok e ∧ er = .ok exs) ∨
      (∃ f f', r2 = .Err f ∧ er = .error f' ∧ (blocking = true → faults.handle_fault st arI s ar ct f ⦃ r =>
        ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv f' σ).1, RelTopM (L := L) r.1 z.2 ∧ X r.1 r.2 z.2 ⦄)))
    (args : List Fl4Spec.Data) (hmrs : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False))
    -- the fault of a failed lookup
    (hFL : blocking = true → ∀ lf lf', LookupFaultRel lf lf' →
      faults.handle_fault st arI s ar ct (.Cap cptr false lf) ⦃ r =>
        ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv (.capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) false lf') σ).1,
          RelTopM (L := L) r.1 z.2 ∧ X r.1 r.2 z.2 ⦄)
    -- the success tail (from `X` with the invoker still current) and the error reply (at the entry state)
    (hRepS : ∀ (s1 : S) (a1 : A) (σ' : Fl4Spec.State Unit), RelTopM (L := L) s1 σ' → X s1 a1 σ' →
      σ'.curThread = ct.bv → flTail (st := st) ct is_call s1 a1 ⦃ res => res.1 = .Ok () ∧
        ∃ z ∈ (specTail is_call ct.bv [] σ').1, RelTopM (L := L) res.2.1 z.2 ∧ X res.2.1 res.2.2 z.2 ⦄)
    (hRepF : ∀ (a1 : A) (e : error.SysError) (e' : Fl4Spec.SyscallError), X s a1 σ → ErrRel (.Sys e) e' →
      ((if is_call then do
          let s2 ← syscall.reply_error st s ct e
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a1)
        else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s, a1)) :
        Result ((core.result.Result Unit error.Exc) × S × A)) ⦃ res =>
        res.1 = .Ok () ∧ ∃ z ∈ ((Fl4Spec.NonDet.when is_call <|
          Fl4Spec.fl4ReplyFromKernelError rep ct.bv (Fl4Spec.msgFromSyscallError e')) σ).1,
          RelTopM (L := L) res.2.1 z.2 ∧ X res.2.1 res.2.2 z.2 ⦄)
    -- the invocation keeps the current thread
    (hPK : ∀ inv σ1 y, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      y ∈ ((perf blocking is_call can_donate inv).run σ1).1 →
      y.2.curThread = ct.bv)
    -- the decode and invocation of the cap
    (hDec : ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) → r2 = .Ok e → er = .ok exs →
      XCapPG (L := L) arI dec perf X XP s ar σ info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e mi.miLabel args (Fl4Spec.toBl cptr.bv) sl exs buffer ct) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      HIPostMXPG (L := L) dec perf X XP rep σ is_call blocking can_donate first_phase (Fl4Spec.toBl cptr.bv) res ⦄ :=
  handle_invocation_refinesMXPG_atLookup arI dec perf X XP rep s ar σ th G hP hCR hFI hDR hFR hX0
    ct hct hcur htcb is_call blocking can_donate first_phase cptr info hinfo mi hmi buf hbuf buffer
    hbuffer r2 hr2 er her hrr args hmrs hFL hRepS hRepF hPK
    (fun sl c e exs hsl hc hget _ he hexs => hDec sl c e exs hsl hc hget he hexs)

end

end

end Fl4Proofs.P3
