/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the SchedContext dispatch group** (`Stage3DispBaseA`): Bind of a notification
(`JSyscallA.scBindNtfnA`), UnbindObject of the SC's notification (`JSyscallA.scUnbindNtfnA`) Consumed
(`JSyscallA.scConsumedA`), YieldTo's reply arm (`JSyscallA.scYieldReplyA`) its requeue arm
(`JSyscallA.scYieldRequeueA`), its switch arm (`JSyscallA.scYieldSwitchRecA`) and SchedControl ConfigureFlags
(`JSyscallA.scCfgA`), Bind of a thread (`JSyscallA.scBindTcbArmA`) and UnbindObject of the SC's thread
(`JSyscallA.scUnbindTcbArmA`), and Unbind (`JSyscallA.scUnbindArmA`).

A new arm is a constructor of `ScScopeA` and a case of `ScScopeA.sound`.

Named premises: [P] `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; Consumed's [P] `hmax`, `htu`; YieldTo's [P] `hmb`, [J] `hbound`, [S] `hyf`,
`hon`, `hns` (reply arm), `hsch`, `hlt` (requeue arm) or `hsch`, `hnlt` (switch arm); [S] `h1` (`numNodes = 1`, the remote stall); ConfigureFlags' [P] `hT`, `hAgree`, [S] `hdec`
(the spec decoder accepts; the `Err` returns are not lifted); its `hex` is a decode-site case hypothesis (front end).
Thread Bind's [P] `hmb`; the thread arms' decode-site case hypotheses: the decoder's checks and `hsl` (the target's spec
thread cap at a slot). The index `m` is the record's machine state.
New module.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3ScNtfnA
import Fl4ProofsA64.P3.Stage3ScConsumedA
import Fl4ProofsA64.P3.Stage3ScYieldSwA
import Fl4ProofsA64.P3.Stage3ScCfgRecA
import Fl4ProofsA64.P3.Stage3ScBindArmA
import Fl4ProofsA64.P3.Stage3ScUnbA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The SchedContext arms in scope** (module docstring), indexed as the other groups. -/
inductive ScScopeA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : State Unit) (m : McState) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (State Unit → Prop) → Prop
  | bindNtfn
      {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextBind)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
      (hn : obj.Sc.ntfn st sc s = ok 0#u64) (hn' : obj.Ntfn.sc st p s = ok 0#u64) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextBind (specPtr sc)
            (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ')}, False))
  | unbindNtfn
      {slot lbl len buf sc sz p badge : U64} {blk call don send recv : Bool}
      {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextUnbindObject)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)))
      (hn : obj.Sc.ntfn st sc s = ok p) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (specPtr sc)
            (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false))) σ1 = ({([], σ')}, False))

  | consumed
      {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextConsumed) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ3 => ∃ xc σ1 σ2 d, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextConsumed (specPtr sc)) σ1 = ({(d, σ2)}, False) ∧
          getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)

  | yieldReply
      {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextYieldTo)
      (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
      (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
      (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
      (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s)
      (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
      (hns : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
        schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = false) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ3 => ∃ xc σ1 σ2 d, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (specPtr sc)) σ1 = ({(d, σ2)}, False) ∧
          getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)

  | yieldRequeue
      {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hmax : maxTicksToUs = core.num.U64.MAX.bv)
      (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextYieldTo)
      (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
      (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
      (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s)
      (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
      (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
      (hlt : L.mem s (prioA (L.mem s (scTcbA sc))) < L.mem s (prioA (L.curW s)))
      (hsch : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
        schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = true) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ3 => ∃ xc σ1 σ2 d, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (specPtr sc)) σ1 = ({(d, σ2)}, False) ∧
          getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1)

  | yieldSwitch
      {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextYieldTo)
      (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
      (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
      (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s)
      (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
      (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
      (hnlt : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) < L.mem s (prioA (L.curW s)))
      (hsch : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
        schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = true) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ2 => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (specPtr sc)) σ1 = ({([], σ2)}, False))

  | configure
      {slot lbl len buf cpu : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hT : ScCfgTimeAgreeA ar a) (hAgree : fl4MinBudget = MIN_BUDGET)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedControl cpu)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedControlConfigureFlags)
      {slbl : Data} (hslbl : genInvocationType slbl = .schedControlConfigureFlags)
      {args : List U64} (hlen : len.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      {x0 p sb : U64} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx0n : x0 ≠ 0#u64)
      (hc0 : capA st s x0 = .SchedContext p sb)
      {excaps : List Fl4SpecA64.Cap} (hex : ExtraRelA Z.th (L.mem s) x0 excaps)
      {bS pS : Ticks} {mr : Nat} {bd fl : Word}
      (hdec : (decodeFl4SchedControlInvocation (Z := Unit) slbl (args.map UScalar.bv) excaps).run σ =
        ({(.ok (.invokeSchedControlConfigureFlags (specPtr p) bS pS mr bd fl), σ)}, False)) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ2 => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeFl4SchedControlConfigureFlags (Z := Unit)
            (.invokeSchedControlConfigureFlags (specPtr p) bS pS mr bd fl) σ1 = ({((), σ2)}, False) ∧
          (∃ y k, σ1.kheap (specPtr p) = some (.schedContext y k) ∧
            σ2.consumedTime = if y.scTcb ≠ none ∧ σ1.curSc = specPtr p then 0 else σ1.consumedTime))

  | bindTcb
      {slot lbl len buf sc sz t : U64} {blk call don b : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextBind)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
      {sl : CslotPtr} (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
      (hn : obj.Sc.tcb st sc s = ok 0#u64) (ht0 : obj.Tcb.sc st t s = ok 0#u64)
      (hbl : sched.is_blocked st s t = ok b) (hrel : b = true → sporadic.sc_released st s sc = ok true) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextBind (specPtr sc) (.threadCap (specPtr t))) σ1 =
            ({([], σ')}, False))
  | unbindTcb
      {slot lbl len buf sc sz t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextUnbindObject)
      (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
      (htw : obj.Sc.tcb st sc s = ok t) (hne : t ≠ L.curW s) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (specPtr sc) (.threadCap (specPtr t))) σ1 =
            ({([], σ')}, False))
  | unbind
      {slot lbl len buf sc sz t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
      (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
      (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
      (hlbl : lbl = fl4_abi.label.SchedContextUnbind)
      (htw : obj.Sc.tcb st sc s = ok t) (hne : t ≠ L.curW s) :
      ScScopeA AR Z OS ar s a σ m lbl len slot blk call don false buf extra
        (fun σ' => ∃ xc σ1, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
          setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
          invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (specPtr sc)) σ1 = ({([], σ')}, False))

variable {st}

/-- **The SchedContext group is sound** with a successful decode (module docstring). -/
theorem ScScopeA.soundOk {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : ScScopeA st AR Z OS ar s a σ m lbl len slot blk call don fp buf extra Out) :
    DispPostOkA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | bindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn hn' =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.scBindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hn hn'
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, J2⟩ :=
      J.scUnbindNtfnA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he hn
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩

  | consumed hCs h1 hmax htu hslot hcov hcap hext hSC hlbl =>
    obtain ⟨xc, σ1, σ2, d, σ3, s3, hkc, e1, hsp, hinv, hst2, hrun, hdec, Q, Rl, J2⟩ :=
      J.scConsumedA hA hM hPl hfm hCs h1 hmax htu hslot hcov hcap hext hSC hlbl
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, σ2, d, hkc, e1, hsp, hinv, hst2, hrun⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | yieldReply hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hprio hy hyf hon hbound hns =>
    obtain ⟨xc, σ1, σ2, d, σ3, s3, hkc, e1, hsp, hinv, hst2, hrun, hdec, Q, Rl, J2⟩ :=
      J.scYieldReplyA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hprio hy hyf hon hbound
        hns
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, σ2, d, hkc, e1, hsp, hinv, hst2, hrun⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩
  | yieldRequeue hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio hlt hsch =>
    obtain ⟨xc, σ1, σ2, d, σ3, s3, hkc, e1, hsp, hinv, hst2, hrun, hdec, Q, Rl, J2⟩ :=
      J.scYieldRequeueA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio
        hlt hsch
    exact ⟨_, _, σ3, hdec, ⟨xc, σ1, σ2, d, hkc, e1, hsp, hinv, hst2, hrun⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2, A64RelS3.ofJ J2.1 J2.2.1⟩

  | configure hCs h1 hT hAgree hslot hcov hcap hext hSC hlbl hslbl hlen hargs hx0 hx0n hc0 hex hdec =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hcons, hdec', Q, Rl, Ac', J2⟩ :=
      J.scCfgA hA hM hPl hfm hCs h1 hT hAgree hslot hcov hcap hext hSC hlbl hslbl hlen hargs hx0 hx0n hc0 hex hdec
    exact ⟨_, _, σ2, hdec', ⟨xc, σ1, hkc, e1, hsp, hspec, hcons⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2,
      A64RelS3.ofJ J2.1 J2.2.1⟩
  | yieldSwitch hCs h1 hmb hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio hnlt hsch =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hinv, hdec, Q, Rl, J2⟩ :=
      J.scYieldSwitchRecA hA hM hPl hfm hCs h1 hmb hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio hnlt
        hsch
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hinv⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2,
      A64RelS3.ofJ J2.1 J2.2.1⟩
  | bindTcb hCs h1 hmb hslot hcov hcap hext hSC hlbl he hsl hn ht0 hbl hrel =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, Ac', J2⟩ :=
      J.scBindTcbArmA hA hM hPl hfm hCs h1 hmb hslot hcov hcap hext hSC hlbl he hsl hn ht0 hbl hrel
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2,
      A64RelS3.ofJ J2.1 J2.2.1⟩
  | unbindTcb hCs h1 hslot hcov hcap hext hSC hlbl he htw hne =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, Ac', J2⟩ :=
      J.scUnbindTcbArmA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl he htw hne
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2,
      A64RelS3.ofJ J2.1 J2.2.1⟩
  | unbind hCs h1 hslot hcov hcap hext hSC hlbl htw hne =>
    obtain ⟨xc, σ1, σ2, s2, hkc, e1, hsp, hspec, hdec, Q, Rl, Ac', stack', J2⟩ :=
      J.scUnbindArmA hA hM hPl hfm hCs h1 hslot hcov hcap hext hSC hlbl htw hne
    exact ⟨_, _, σ2, hdec, ⟨xc, σ1, hkc, e1, hsp, hspec⟩, Sched.curW_keptA J.toJStage3A J2.1 J2.2.2,
      A64RelS3.ofJ J2.1 J2.2.1⟩

/-- **The SchedContext group is sound** (module docstring). -/
theorem ScScopeA.sound {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : ScScopeA st AR Z OS ar s a σ m lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out :=
  (ScScopeA.soundOk hA hM hPl J hfm h).post

end

end

end Fl4ProofsA64.P3
