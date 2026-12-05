/-
P3 (aarch64, A64-P3 Stage-3 integration, hpre): **the callers' `hPre` from `afterPreemptA`** (common part).

* `ExitFactsA`: the four exit-state facts `afterPreemptA` consumes at the reached state `(s', a', τ)` besides
  `A64RelPS3` and `PreExitA`: [P] `clk`, [J] `T` (`EntryTimeoutFromA`), (`hX` = `BufOffXA` is derived from the record, `BufOffXA.ofBufOff`), [J] `hSend`
  (`SendPA`). In this checkpoint they are an explicit hypothesis of `hPre_ofA`; the carry (step 3) replaces
  the hypothesis by facts carried in the deletion loop's record.
* `hPre_ofA`: the body of every caller's plug-in `hPre` (`sendBodyScopeA`, `cnodeCopyBodyA`, `VsBodyA`,
  `sendBodyErrA`, `SendScopeA.hPre`) with `pending := pendingIrqA poll preemptServiceA`.

Named premises: those of `afterPreemptA` (module docstring of `P3/Stage3AfterPreemptA`).
-/
import Fl4ProofsA64.P3.Stage3AfterPreemptA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The exit-state facts `afterPreemptA` consumes at `(s', a', τ)` (module docstring). -/
structure ExitFactsA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Cs : Set U64) (nA : U64) (m : McState) (Clock : A → MachineState → Prop) (s : S) (a : A)
    (σ : State Unit) : Prop where
  clk : Clock a σ.machineState
  T : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ m → EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ
  hSend : ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64), Z.Cs = Cs →
      SendPA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock

variable (st) in
/-- **`hX` from the record**: the tracked buffer words are in every `Ub` bounding the live frames (`BufOffA.ubA`) and
the J7 `Pt`'s words are off `Ub` (`VrOK.ub`). -/
theorem BufOffXA.ofBufOff {Z : XSetsA} {H : Heap} {OS Pp Tb : Set U64} {Lv : U64 → Nat}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {s : S} (B : BufOffA st Z OS s Bf) : BufOffXA st Z H OS Pp Tb Lv Bf s :=
  fun _ _ fu vr b hv hb => vr.ub b hv (B.ubA fu hb)

variable {AR : A → HwRootA → Prop} {nA : U64} {n : Nat} {Cs : Set U64} {s : S} {a : A} {m : McState}

/-- **The callers' `hPre` from `afterPreemptA`** (module docstring). -/
theorem hPre_ofA {Clock : A → MachineState → Prop} {poll : SMonad Unit (Option Word)}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hnA : nA = hPl.ipa) (K : IrqArchA ar AR (fun _ _ => True))
    (hMax : kernelConfig.maxIRQ = 5375) (hpoll : PollAgreeA ar AR poll) (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes)
    (one : fl4A64Platform.numNodes = 1) (hnd : numDomains = 1) (hn : n = fl4A64Platform.numNodes)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hExit : ∀ (s' : S) (a' : A) (τ : State Unit), A64RelPS3 st AR ar nA n Cs s' a' τ m → PreExitA τ →
      ExitFactsA st ar AR Cs nA m Clock s' a' τ)
    (line : ∀ (s' : S) (a' : A) (r : S × A) (τ : State Unit) (irq : U64) (a'' : A) (τ' : State Unit),
      syscall.mcs_preemption_point st ar s' a' = ok r → A64RelS3 st AR ar nA n Cs r.1 r.2 τ m →
      ar.take_pending_irq r.2 = ok (irq, a'') → irq ≠ syscall.NO_IRQ → (some irq.bv, τ') ∈ (poll τ).1 →
      IrqLineA st r.1 irq) :
    ∀ (s' : S) (a' : A) (τ : State Unit), A64RelPS3 st AR ar nA n Cs s' a' τ m → PreExitA τ →
      syscall.after_invocation st ar s' a' (.Err .Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s'' a'' υ => A64RelS3 st AR ar nA n Cs s'' a'' υ m)
          (fl4PreemptionPath (pendingIrqA poll preemptServiceA)) τ r.2 ⦄ := by
  intro s' a' τ hRel hPre
  have F := hExit s' a' τ hRel hPre
  subst hn
  exact afterPreemptA hA hPl hnA K hMax hpoll hCs one hnd rfl hag hmb hLimit hmax htu hconv F.clk F.T (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J => BufOffXA.ofBufOff st J.bufOff) F.hSend
    hRel hPre (line s' a')

end

end

end Fl4ProofsA64.P3
