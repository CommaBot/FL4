/-
P4 (DESIGN.md §9), S3b-W, AArch64: **`kernelEntryComb_integrityA` is not vacuous at the combined witness**
(`wit_comb_integrityA`).

At the P3 combined witness (`wit_comb_top`: the receive witness state `witSAc cFail` with the REPLY register failing too, so the first
half of `ReplyRecv` is a no-op and the second half the cap-fault receive) the premises of `kernelEntryComb_integrityA` are
instantiated as for Send (`AcWitSyscallS3b`): the P3 side is `CombEntryHyps`, the policy is `wsAag`, `hown`, the flags and
`hNoVM` are proved (`wit_pc`, `budgetOk_vm`, `wit_noVmC`).

Hypotheses (not yet theorems; see `handoff/a64p9-p4-hooks.md`): `ArmEnv`'s [W] hooks (`ArchInvOk`, `FinRest`, `ArchFinOk`, S2f's `del` /
`delSrc`), `hHooks` (`RestHooksA`), and `hY` (the `tcbYieldTo = none` half of `Inv0` and `NotRecvBound` at the outcome, line (b); the
`runningVM` half is `wit_combNoVm`). Arms exercised: first half `lookupFail`, second half the cap-fault receive. Named premises:
`OpaqueWA` [P], the witness parameters. New module.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntryRecvS3b
import Fl4ProofsA64.P3.A64WitRcCombA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

variable {mt sl : U64} {uw : U64 → U64}

/-- No thread of the receive / combined witness state runs a guest. -/
theorem wit_noVmC (c0 : WitMsg) : NoVmA (witSAc c0 wNow mt sl uw) := by
  intro p x hx
  change Function.update (w1KA KB IB 1 wNow mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA c0))) p = some (.tcb x) at hx
  by_cases c : p = specPtr (bwv RTb)
  · subst c
    rw [Function.update_self] at hx
    cases hx
    intro h; cases h
  · rw [Function.update_of_ne c] at hx
    unfold w1KA bootKA at hx
    split_ifs at hx <;> cases hx <;> intro h <;> cases h

/-- A property of the post-budget record of the combined witness run, guarded by the run. -/
abbrev WAtC (r : U64) (a : WA)
    (P : (U64 → U64 → List U64) → (U64 → List U64) → BS → WA → State Unit → Prop) : Prop :=
  AtPostBudgetA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅
    w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) (witSc cFail r wNow mt sl uw) a
    (witSAc cFail wNow mt sl uw) P

/-- **`kernelEntryComb_integrityA` at the combined witness, modulo the hooks that are not yet theorems** (module docstring). -/
theorem wit_comb_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64}
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64)
    (hnum : number = syscallNumberA .sysReplyRecv)
    (hArch : ArchInvOk (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread))
    (hFR : FinRest (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) FinK)
    (hAF : ArchFinOk (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) FinK)
    (hdel : ∀ slp : CslotPtr, (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).objAbs slp.1 =
      (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).subject →
      PIV (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) (capDeleteOne slp : SMonad Unit Unit))
    (hdelSrc : ∀ slp src c, (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).objAbs slp.1 =
      (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).subject → ∀ s : State Unit,
      PasRefined (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) s →
      capsOfState s src = some c → ∀ x ∈ ((capDeleteOne slp : SMonad Unit Unit) s).1, capsOfState x.2 src = some c)
    (hHooks : WAtC (mt := mt) (sl := sl) (uw := uw) r a
      (fun _ _ _ _ τ => RestHooksA (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) τ))
    (hY : ∀ s' a' τp, kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number false .sysReplyRecv) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number false .sysReplyRecv) (witSAc cFail wNow mt sl uw)).1 →
      A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs s' a' τp (w1MA IB 1) →
        (∀ p t, τp.kheap p = some (.tcb t) → t.tcbYieldTo = none) ∧ ∀ n, NotRecvBound n τp) :
    (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) (witSAc cFail wNow mt sl uw) ∧
    ((wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number false .sysReplyRecv) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread)
            (witSAc cFail wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) τ)
        (kOpA (.syscall number false .sysReplyRecv) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number false .sysReplyRecv))))
        (witSAc cFail wNow mt sl uw) out ⦄ := by
  obtain ⟨Hy, -⟩ := wit_comb_top O hsl hr a ha number false hnum
  have := Hy.plain
  have hNoVM : WAtC (mt := mt) (sl := sl) (uw := uw) r a
      (fun _ _ _ _ τ => ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM) := by
    intro Q Rl sb ab τ ⟨τPC, pc, ebr, eb⟩ J
    have e : τPC = witSAc cFail wNow mt sl uw := by
      have := pc.symm.trans wit_pc
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst this))).2
    subst e
    have hm : (true, τ) ∈ (fl4BudgetOk (Z := Unit) (witSAc cFail wNow mt sl uw)).1 := by
      rw [eb]; exact Set.mem_singleton _
    intro x hx hv
    obtain ⟨y, hy, hvy⟩ := budgetOk_vm hm τ.curThread x hx hv
    exact wit_noVmC cFail _ y hy hvy
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntryComb_integrityA Hy.hM Hy.hPl Hy.Env Hy.hlimit Hy.hag Hy.hconv Hy.v2 Hy.arch Hy.P number .sysReplyRecv hnum
    Hy.hc Hy.run Hy.I Hy.hCharge Hy.hScope Hy.hGap
    (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread)
    ⟨trivial, trivial, Set.mem_univ _, O.hlimit, O.hag, O.chunk, hArch, hFR, hAF, hdel, hdelSrc⟩ trivial trivial O.maxIRQ
    (wsAag_refined _ _) (wsAag_own _ _) hNoVM hHooks
    (fun s' a' τp e m' R => ⟨fun p t h => ⟨(hY s' a' τp e m' R).1 p t h,
      wit_combNoVm O hsl hr a ha number false m' p t h⟩, (hY s' a' τp e m' R).2⟩)

end

end Fl4ProofsA64.P4
