/-
P4 (DESIGN.md §9), S3b, AArch64: **`kernelEntrySyscall_integrityA` is not vacuous** (`wit_syscall_integrityA`).

At the P3 Send witness (`wit_top_send`: the `w1` boot state, the root thread running, a CNode Copy message through slot 2;
oracle = VGIC maintenance) every premise is instantiated, the whole of `EntryDebtA` included:
* the P3 side is `wit_top_send`'s `SendEntryHyps`; the policy is `wsAag σ0 c0` (`AcWitPolS3b`): two labels, the subject
  unable to control the bystander;
* `noVM`, `hooks`, `finish`: no thread of the run runs a guest (`budgetOk_vm`, `wit_postBudget`, `wit_bodyNoVm`);
* `preempt`: the witness's invocation returns `ok` (`wit_postBudget`), so the preemption path is **not exercised**.
Named premises: `OpaqueWA` [P], `hI` (the witness world's oracle), the witness parameters. Arm exercised: Send class only.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntrySyscallS3b
import Fl4ProofsA64.P3.A64Wit2TopA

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

/-- No thread of the witness state runs a guest. -/
theorem wit_noVm : NoVmA (witSA wNow mt sl uw) := fun p x h => (witI_objs (mt := mt) (sl := sl) (uw := uw)).1 p x h

/-- **`hNoVM` at the witness**: the post-budget state of the witness run has no `runningVM` thread. -/
theorem wit_hNoVM {τ : State Unit}
    (h : (true, τ) ∈ (fl4BudgetOk (Z := Unit) (witSA wNow mt sl uw)).1) :
    ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM := fun x hx hv => by
  obtain ⟨y, hy, hvy⟩ := budgetOk_vm h τ.curThread x hx hv
  exact wit_noVm _ y hy hvy


/-- A property of the post-budget record of the witness run, guarded by the run (`AtPostBudgetA` at the witness). -/
abbrev WAt (r : U64) (a : WA)
    (P : (U64 → U64 → List U64) → (U64 → List U64) → BS → WA → State Unit → Prop) : Prop :=
  AtPostBudgetA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
    (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅
    w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) (witS r wNow mt sl uw) a
    (witSA wNow mt sl uw) P

/-- **`kernelEntrySyscall_integrityA` at the Send witness** (module docstring). -/
theorem wit_syscall_integrityA (O : OpaqueWA)
    (hI : ∀ n, Fl4SpecA64.irqOracle n = Fl4SpecA64.irqVGICMaintenance) (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64} (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) (number : I64) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call) (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) :
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) ∧
    ((wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witS r wNow mt sl uw) a (.syscall number false call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) τ)
        (kOpA (.syscall number false call) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a (.syscall number false call))))
        (witSA wNow mt sl uw) out ⦄ := by
  obtain ⟨Hy, -⟩ := wit_top_send O hI U hsl hr a ha number false call hnum hc
  have := Hy.plain
  have hNoVM : WAt (mt := mt) (sl := sl) (uw := uw) r a
      (fun _ _ _ _ τ => ∀ x, τ.kheap τ.curThread = some (.tcb x) → x.tcbState ≠ .ext .runningVM) := by
    intro Q Rl sb ab τ ⟨τPC, pc, ebr, eb⟩ J
    have e : τPC = witSA wNow mt sl uw := by
      have := pc.symm.trans wit_pc
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst this))).2
    subst e
    exact wit_hNoVM (by rw [eb]; exact Set.mem_singleton _)
  obtain ⟨τ0, eτ, nvτ, -, invOk⟩ := Wit.wit_postBudget O U hsl hr a ha (mt := mt) (r := r)
  have post : ∀ {sb : BS} {ab : WA} {τ : State Unit}, PostBudgetA bst AR1 (witS r wNow mt sl uw) a (witSA wNow mt sl uw)
      sb ab τ → sb = witS r wNow mt sl uw ∧ τ = τ0 := by
    intro sb ab τ ⟨τPC, pc, ebr, eb⟩
    have e : τPC = witSA wNow mt sl uw := by
      have := pc.symm.trans wit_pc
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst this))).2
    subst e
    obtain ⟨a1, hb, -⟩ := Wit.wit_budget_id O hsl hr a ha (uw := uw) (mt := mt) (r := r)
    refine ⟨?_, ?_⟩
    · rw [show faultIpWrA bst (witS r wNow mt sl uw) = witS r wNow mt sl uw from Wit.wit_faultIP_id] at ebr
      exact congrArg (fun p => p.2.1) (ok_inj_ff (ebr.symm.trans hb))
    · rw [eτ] at eb
      exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eb))).2.symm
  have hHooks : WAt (mt := mt) (sl := sl) (uw := uw) r a
      (fun _ _ _ _ τ => RestHooksA (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) τ) :=
    fun _ _ sb ab τ P _ => ⟨by rw [(post P).2]; exact nvτ⟩
  have hFm : WAt (mt := mt) (sl := sl) (uw := uw) r a
      (fun _ _ sb _ τ => ∀ (calling blocking donate : Bool) (τ1 : State Unit) (s1 : BS) (a1 : WA),
        (.error (), τ1) ∈ ((fl4HandleInvocationR (Z := Unit) false calling blocking donate false
          (Fl4SpecA64.toBl (bL.mem sb (regWA (bL.curW sb) layout.reg.CAP)).bv)).run τ).1 →
        A64RelPS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs s1 a1 τ1 (w1MA IB 1) →
        ∀ (r' : BS × WA) (τm : State Unit), syscall.mcs_preemption_point bst AR1 s1 a1 = ok r' →
          A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs r'.1 r'.2 τm (w1MA IB 1) →
            FinFacts τm ∧ NoVirtNext τm) := by
    intro Q Rl sb ab τ P J calling blocking donate τ1 s1 a1 h
    rw [(post P).1, (post P).2] at h
    cases (invOk false calling blocking donate _ h).1
  have hV : ∀ s' a' τp, kBodyA bst AR1 (witS r wNow mt sl uw) a (.syscall number false call) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number false call) (witSA wNow mt sl uw)).1 →
      A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs s' a' τp (w1MA IB 1) →
        FinFacts τp := fun _ _ _ _ m _ => Wit.wit_bodyNoVm O U hsl hr a ha number false call hc m
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  have notRecv : ¬ IsRecvCall call := by rcases hc with rfl | rfl | rfl <;> simp [IsRecvCall]
  have notComb : ¬ IsCombCall call := by rcases hc with rfl | rfl | rfl <;> simp [IsCombCall]
  have notYield : call ≠ .sysYield := by rcases hc with rfl | rfl | rfl <;> decide
  exact kernelEntrySyscall_integrityA Hy.hA Hy.hM Hy.hPl Hy.hIP Hy.Env Hy.hlimit Hy.hag Hy.hconv Hy.v2
    (fun a' => Wit2.ar1_limit O a') Hy.arch Hy.P number false call hnum (fun _ => rfl) Hy.run Hy.I Hy.hCharge
    ⟨fun _ => Hy.hScope, fun h => absurd h notRecv, fun h => absurd h notComb⟩ Hy.hGap
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) trivial trivial (Set.mem_univ _) trivial trivial
    trivial O.chunk O.ipaBits O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _)
    ⟨fun _ => hNoVM, fun _ => hHooks, fun _ => hFm, hV⟩

end

end Fl4ProofsA64.P4
