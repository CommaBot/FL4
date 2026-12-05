/-
P3 (aarch64, A64-P3 Stage 5, line prst, T3 dispatch): **the preempted Untyped reset** (`Stage3DispBaseA`), the Untyped
counterpart of `TcbPreScopeA`.

* `UtPreScopeA.retypeRstPre`: a Retype of a RAM Untyped without a CDT child whose `reset_untyped`, from the restarted
  state, returns `Preempted` (the case hypothesis `hres`). The spec outcome is a preempted `fl4InvokeUntypedA64` of the
  decoded invocation, with `PreExitA`.
* `UtPreScopeA.soundPre`, `UtPreScopeA.sound`: the decode returns `Preempted`, `A64RelPS3` holds and the clock relation
  holds (`DispPostRA`).
* `UtPreScopeA.invSpecA`: the spec side (`done = false`).

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, `hvi`/`hvirt`, `hfan`, `DelPlatA`, `hCl`, `resetChunkBits
= 16`, the post-reset barriers; [S] one core; [J] `JSyscallA`, `CounterStepA`. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.Stage3UtPreArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The preempted Untyped arm in scope** (module docstring). Indexed as the other groups, with the clock relation. -/
inductive UtPreScopeA (AR : A → HwRootA → Prop) (n : Nat) (Z : XSetsA) (OS : Set U64) (ar : machine.Arch A) (s : S)
    (a : A) (σ : Fl4SpecA64.State Unit) (Clock : A → Fl4SpecA64.MachineState → Prop) :
    U64 → U64 → U64 → Bool → Bool → Bool → Bool → U64 → Aeneas.Std.Array obj.Slot 3#usize →
    (Fl4SpecA64.State Unit → Prop) → Prop
  | retypeRstPre (slot p sb fi : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (lbl length buf : U64)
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
      -- [S] one core
      (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
      (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
      -- [P] the preemption point's platform and entry clock, the chunk size, the post-reset barriers
      (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState) (hCnt : Sched.CounterStepA σ)
      (hchunk : resetChunkBits = 16)
      (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
      -- the case: the reset is preempted
      (s3 : S) (a3 : A)
      (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
        ok (core.result.Result.Err .Preempted, s3, a3))
      (hpin : DecPinA call Z.th σ slot (.invokeUntyped inv)) :
      UtPreScopeA AR n Z OS ar s a σ Clock lbl length slot blk call don false buf extra
        (fun σ' => (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.error (), σ') ∈ ((Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv).run
            (stUpdA σ σ.curThread xT .restart)).1) ∧ PreExitA σ')

variable {st}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {Clock : A → Fl4SpecA64.MachineState → Prop}

/-- **The preempted arm runs and keeps the record**: its decode returns `Preempted`. -/
theorem UtPreScopeA.soundPre (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : UtPreScopeA st AR n Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out) :
    ∃ (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Err .Preempted, s', a') ∧ Out σ' ∧ L.curW s' = L.curW s ∧
      A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m ∧ Clock a' σ'.machineState := by
  cases h with
  | retypeRstPre slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan slbl
      hlbl args hlen hargs exs hex hnochild inv hdecS hnN hCs P hCl hCnt hchunk hPost s3 a3 hres hpin =>
    obtain ⟨s', a', σ', e, o, c, R, clk, pre⟩ := JSyscallA.untypedRetypeRstPreA (blk := blk) (call := call) (don := don)
      (fp := false) hA hPl J hfm hslot hcov hext hslc sl hsl hsrc vi hvi hvirt hfan lbl slbl hlbl len buf args hlen
      hargs exs hex hnochild inv hdecS hnN hCs P hCl hCnt hchunk hPost hres
    exact ⟨s', a', σ', e, ⟨o, pre⟩, c, R, clk⟩

/-- **The preempted Untyped group is sound** (the record by result). -/
theorem UtPreScopeA.sound (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop}
    (h : UtPreScopeA st AR n Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out) :
    DispPostRA st AR ar hPl.ipa n Z.Cs s a m Clock lbl len slot blk call don fp buf extra Out :=
  let ⟨s', a', σ', e, o, c, R, clk⟩ := UtPreScopeA.soundPre hA hPl J hfm h
  ⟨_, s', a', σ', e, o, c, R, fun _ => clk⟩

/-- **The preempted group's `InvSpecA`**, from the pinned operation. -/
theorem UtPreScopeA.invSpecA
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : Fl4SpecA64.State Unit → Prop} {σ' : Fl4SpecA64.State Unit}
    (hP : PlaceA Z.th (L.ksb s))
    (h : UtPreScopeA st AR n Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out)
    (hst : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False))
    (hOut : Out σ') {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args)
    (cptr : CapRef) :
    InvSpecA call blk don false mi.miLabel args cptr sl c excaps buffer σ σ' := by
  cases h with
  | retypeRstPre slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sl' hsl hsrc vi hvi hvirt hfan slbl
      hlbl args' hlen hargs exs hex hnochild inv hdecS hnN hCs P hCl hCnt hchunk hPost s3 a3 hres hpin =>
    obtain ⟨⟨xT, hk, hperf⟩, pre⟩ := hOut
    refine InvSpecA.ofPinPre hP hpin F cptr (hst xT hk) ?_ pre
    have e : Fl4SpecA64.fl4PerformInvocation (Z := Unit) blk call don (.invokeUntyped inv) =
        (do Fl4SpecA64.fl4InvokeUntypedA64 (Z := Unit) inv; Fl4Spec.NonDetE.returnOk ([] : List Data)) := rfl
    rw [e, ExceptT.run_bind]
    exact mem_bindA.2 ⟨(.error (), σ'), hperf, Set.mem_singleton _⟩

end

end

end Fl4ProofsA64.P3
