/-
P3 (aarch64, A64-P3 Stage 4, T3 dispatch): **the Untyped dispatch group** (`Stage3DispBaseA`): `UntypedRetype` on a RAM
Untyped cap whose slot already has a CDT child (so no reset), every object type.

* `UtScopeA.retype`: the arm in scope, carrying the arm's case hypotheses (`JSyscallA.untypedRetypeA`, `P3/Stage3UtArmA`).
* `UtScopeA.retypeRst`: the same Retype on an Untyped without a CDT child, so it resets first: [S] the reset never runs the
  chunk loop (`sb < 16 ∨ fi = 0`, one core), [P] the Stage-2 IPA width, `resetChunkBits = 16` and the post-reset barriers
  (`JSyscallA.untypedRetypeRstA`).
  The spec outcome is `fl4InvokeUntypedA64` of the decoded invocation from the restarted state.
* `UtScopeA.retypeRstBig`: a reset that runs the chunk loop to completion (a used untyped of at least 64 KiB;
  `JSyscallA.untypedRetypeRstBigA`). The preempted reset is `UtPreScopeA` (`P3/Stage3DispUtPreA`).
* `UtScopeA.retypeDev`: Stage 6 `dev`: the same Retype on a *device* Untyped with a CDT child (children are Untypeds or frames; `JSyscallA.untypedRetypeDevA`,
  `P3/Stage3UtDevArmA`); no `hVP`/`hKt`/`hK0` (no TCB, VCPU or `HighVSpace` is created).
* `UtScopeA.retypeDevRst`: the same on a device Untyped *without* a CDT child, which resets first (a device reset clears nothing;
  no chunk loop; `JSyscallA.untypedRetypeDevRstA`). [S] one core, [P] the Stage-2 IPA width.
* `UtScopeA.soundOk`, `UtScopeA.sound`: the decode succeeds and the record holds again.
* `UtScopeA.invSpecA`: the spec side, from the pinned operation.

Still outside the scope: `UntypedRetypeShared`, an `Err` (`A64FrameMasks`): `ErrScopeA`.

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, `hvi`/`hvirt` (the virtualization word), `hfan`, `hVP`,
`hKt`/`hK0`; [J] `JSyscallA`.
-/
import Fl4ProofsA64.P3.Stage3UtArmA
import Fl4ProofsA64.P3.Stage3UtBigArmA
import Fl4ProofsA64.P3.Stage3UtDevArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The Untyped arms in scope** (module docstring). Indexed as the other groups. -/
inductive UtScopeA (AR : A → HwRootA → Prop) (n : Nat) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | retype (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
      (blk call don : Bool)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hslc : capA st s slot = .Untyped p sb fi false)
      (sl : Fl4SpecA64.CslotPtr) (hsl : slot = cslotAddrA sl)
      (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
      (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ Fl4SpecA64.fl4A64Virt = false)
      (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
      (slbl : Fl4SpecA64.Data)
      (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
      (hchild : ∃ x, σ.cdt x = some sl)
      (inv : Fl4SpecA64.UntypedInvocation)
      (hdecS : (Fl4SpecA64.fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
      (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) (k : U64 → U64)
      (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
      (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtScopeA AR n Z OS ar s a σ lbl length slot blk call don false buf extra
        (fun σ' => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1)
  | retypeDev (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
      (blk call don : Bool)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hslc : capA st s slot = .Untyped p sb fi true)
      (sl : Fl4SpecA64.CslotPtr) (hsl : slot = cslotAddrA sl)
      (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
      (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ Fl4SpecA64.fl4A64Virt = false)
      (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
      (slbl : Fl4SpecA64.Data)
      (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
      (hchild : ∃ x, σ.cdt x = some sl)
      (inv : Fl4SpecA64.UntypedInvocation)
      (hdecS : (Fl4SpecA64.fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtScopeA AR n Z OS ar s a σ lbl length slot blk call don false buf extra
        (fun σ' => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1)
  | retypeRst (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
      (blk call don : Bool)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hslc : capA st s slot = .Untyped p sb fi false)
      (sl : Fl4SpecA64.CslotPtr) (hsl : slot = cslotAddrA sl)
      (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
      (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ Fl4SpecA64.fl4A64Virt = false)
      (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
      (slbl : Fl4SpecA64.Data)
      (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
      (hnochild : ¬ ∃ x, σ.cdt x = some sl)
      (inv : Fl4SpecA64.UntypedInvocation)
      (hdecS : (Fl4SpecA64.fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
      (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) (k : U64 → U64)
      (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
      (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
      -- [S] one core; the reset never runs the chunk loop (a free index of zero, or a block below the chunk size)
      (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (hS : sb.val < 16 ∨ fi = 0#u64)
      -- [P] the Stage-2 IPA width, the reset chunk size, the post-reset barriers of a used untyped
      (hIpa : S2IpaE ar a) (hchunk : resetChunkBits = 16)
      -- `hPost` is [P]: `dsbImpl` / `invalidate_I_PoUImpl` / `isbImpl` are `opaque : MachineRestMonad Unit` (l4v `consts'`), so it is an opaque machine-barrier platform fact (class of `OpaqueWA`)
      (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtScopeA AR n Z OS ar s a σ lbl length slot blk call don false buf extra
        (fun σ' => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1)
  | retypeDevRst (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
      (blk call don : Bool)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hslc : capA st s slot = .Untyped p sb fi true)
      (sl : Fl4SpecA64.CslotPtr) (hsl : slot = cslotAddrA sl)
      (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
      (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ Fl4SpecA64.fl4A64Virt = false)
      (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
      (slbl : Fl4SpecA64.Data)
      (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
      (hnochild : ¬ ∃ x, σ.cdt x = some sl)
      (inv : Fl4SpecA64.UntypedInvocation)
      (hdecS : (Fl4SpecA64.fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
      -- [S] one core
      (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
      -- [P] the Stage-2 IPA width
      (hIpa : S2IpaE ar a)
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtScopeA AR n Z OS ar s a σ lbl length slot blk call don false buf extra
        (fun σ' => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1)
  | retypeRstBig (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
      (blk call don : Bool)
      (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
      (hslc : capA st s slot = .Untyped p sb fi false)
      (sl : Fl4SpecA64.CslotPtr) (hsl : slot = cslotAddrA sl)
      (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
      (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ Fl4SpecA64.fl4A64Virt = false)
      (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
      (slbl : Fl4SpecA64.Data)
      (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
      (args : List U64) (hlen : length.val = args.length)
      (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
      (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
      (hnochild : ¬ ∃ x, σ.cdt x = some sl)
      (inv : Fl4SpecA64.UntypedInvocation)
      (hdecS : (Fl4SpecA64.fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
      (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) (k : U64 → U64)
      (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
      (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
      -- [S] one core
      (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
      -- [P] the preemption point's platform and entry clock, the chunk size, the post-reset barriers
      (Clock : A → Fl4SpecA64.MachineState → Prop) (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
      (hCnt : Sched.CounterStepA σ) (hchunk : resetChunkBits = 16)
      (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
      -- the case: a used untyped of at least a chunk, and the reset completes
      (hfi : fi ≠ 0#u64) (hbig : 16 ≤ sb.val) (s3 : S) (a3 : A)
      (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
        ok (core.result.Result.Ok (), s3, a3))
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtScopeA AR n Z OS ar s a σ lbl length slot blk call don false buf extra
        (fun σ' => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1)

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Every Untyped arm in scope runs (its decode succeeds) and keeps the record.** -/
theorem UtScopeA.soundOk (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : UtScopeA st AR n Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostOkA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out := by
  cases h with
  | retype slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hchild inv hdecS hVP k hKt hK0 hpin =>
    exact JSyscallA.untypedRetypeA hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl len
      buf args hlen hargs exs hex hchild inv hdecS hVP hKt hK0
  | retypeDev slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hchild inv hdecS hpin =>
    exact JSyscallA.untypedRetypeDevA hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl len
      buf args hlen hargs exs hex hchild inv hdecS
  | retypeRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN h1 hCs hS hIpa hchunk hPost hpin =>
    exact JSyscallA.untypedRetypeRstA hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl len
      buf args hlen hargs exs hex hnochild inv hdecS hVP hKt hK0 hnN h1 hCs hS hIpa hchunk hPost
  | retypeDevRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl
      hlbl args hlen hargs exs hex hnochild inv hdecS hnN h1 hCs hIpa hpin =>
    exact JSyscallA.untypedRetypeDevRstA hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl
      len buf args hlen hargs exs hex hnochild inv hdecS hnN h1 hCs hIpa
  | retypeRstBig slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl
      hlbl args hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN hCs Clock P hCl hCnt hchunk hPost hfi hbig s3 a3
      hres hpin =>
    exact JSyscallA.untypedRetypeRstBigA hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl
      len buf args hlen hargs exs hex hnochild inv hdecS hVP hKt hK0 hnN hCs P hCl hCnt hchunk hPost hfi hbig hres

/-- **The Untyped group is sound.** -/
theorem UtScopeA.sound (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : UtScopeA st AR n Z OS ar s a σ lbl len slot blk call don fp buf extra Out) :
    DispPostA st AR ar hPl.ipa n Z.Cs s a m lbl len slot blk call don fp buf extra Out :=
  (UtScopeA.soundOk hA hPl J hfm h).post

/-- **The Untyped group's `InvSpecA`**, from the pinned operation. -/
theorem UtScopeA.invSpecA
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop} {σ' : Fl4SpecA64.State Unit}
    (hP : PlaceA Z.th (L.ksb s))
    (h : UtScopeA st AR n Z OS ar s a σ lbl len slot blk call don fp buf extra Out)
    (hst : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False))
    (hOut : Out σ') {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  cases h with
  | retype slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl hlbl
      args' hlen hargs exs hex hchild inv hdecS hVP k hKt hK0 hpin =>
    obtain ⟨xT, hk, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (hst xT hk) ?_
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e]
    exact perform_thenNilA hperf
  | retypeDev slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl hlbl
      args' hlen hargs exs hex hchild inv hdecS hpin =>
    obtain ⟨xT, hk, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (hst xT hk) ?_
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e]
    exact perform_thenNilA hperf
  | retypeRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl hlbl
      args' hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN h1 hCs hS hIpa hchunk hPost hpin =>
    obtain ⟨xT, hk, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (hst xT hk) ?_
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e]
    exact perform_thenNilA hperf
  | retypeDevRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl
      hlbl args' hlen hargs exs hex hnochild inv hdecS hnN h1 hCs hIpa hpin =>
    obtain ⟨xT, hk, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (hst xT hk) ?_
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e]
    exact perform_thenNilA hperf
  | retypeRstBig slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl
      hlbl args' hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN hCs Clock P hCl hCnt hchunk hPost hfi hbig s3 a3
      hres hpin =>
    obtain ⟨xT, hk, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (hst xT hk) ?_
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e]
    exact perform_thenNilA hperf

end

end

end Fl4ProofsA64.P3
