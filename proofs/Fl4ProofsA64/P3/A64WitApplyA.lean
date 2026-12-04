/-
P3 (aarch64, A64-P3 non-vacuity witness, part 7): **Plan B's `cnodeCopyBodyA` applied at the witness.**

`wit_apply`: the dispatch body of `Send` (`JSyscallA.cnodeCopyBodyA`, `P3/Stage3ScopeA`) at the witness state `witS`
over `w1Ar witAr` on a one-node platform. Of the body's premises, `hSel` is `wit_hSel`, the antecedents of `hErr` and
`hPre` are false (`wit_noDecodeErr`, `wit_notPreempted`), the record is `wit_syscallA` and the platform premises are
`witAr_total` / `witAr_spi` / `witAr_plat`. **Only `hFault` is left.**

Named premises: [S] `numNodes = 1`; `hFault` (the body's own: `handle_fault` refines the spec's at every fault of the
witness state, for a blocking invocation). Other hypotheses: `sl ≥ MIN_BUDGET`, `WitUw uw` (both satisfiable,
`witParams_ex`). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitTopA
import Fl4ProofsA64.P3.Stage3ScopeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
  Classical

noncomputable section

/-- **Plan B's CNode Copy `Send` body at the witness, from `hFault` alone** (module docstring). -/
theorem wit_apply (r now mt sl : U64) (uw : U64 → U64) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (rep : Bool) {pending : SMonad Unit Unit}
    (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (bL.mem (witS r now mt sl uw) (regWA (bL.curW (witS r now mt sl uw)) layout.reg.CAP))
        (bL.mem (witS r now mt sl uw) (regWA (bL.curW (witS r now mt sl uw)) layout.reg.REPLY))
        (bL.mem (witS r now mt sl uw) (regWA (bL.curW (witS r now mt sl uw)) layout.reg.NBSEND_RECV_DEST))
        .sysSend calling blocking donate false
        (bL.mem (witS r now mt sl uw) (regWA (bL.curW (witS r now mt sl uw)) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault bst (w1Ar witAr) (witS r now mt sl uw) () (bL.curW (witS r now mt sl uw)) f ⦃ q =>
        ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) (witSA now mt sl uw).curThread f' (witSA now mt sl uw)).1 ∧
          A64RelS3 bst (fun _ _ => True) (w1Ar witAr) witAr_plat.ipa 1 witZA.Cs q.1 q.2 τ (w1MA IB 1) ⦄) :
    syscall.dispatch_syscall bst (w1Ar witAr) (witS r now mt sl uw) () (syscallNumberA .sysSend) ⦃ q =>
      StepPostA (fun s a τ => A64RelS3 bst (fun _ _ => True) (w1Ar witAr) witAr_plat.ipa 1 witZA.Cs s a τ (w1MA IB 1))
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) .sysSend))
        (witSA now mt sl uw) q ⦄ :=
  (wit_syscallA (fun _ _ => True) witAr r now mt sl uw witAr_plat.ipa trivial h1 hsl).cnodeCopyBodyA
    witAr_total witAr_spi witAr_plat wit_frameMasks rep (pending := pending) .sysSend (Or.inl rfl) hFault
    (wit_hSel (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw))
    (fun _ _ _ _ _ _ _ _ _ _ _ g1 g2 g3 g4 g5 _ => (wit_noDecodeErr U g1 g2 g3 g4 g5).elim)
    (fun _ _ _ _ _ _ _ g _ => (wit_notPreempted U g).elim)

end

end Fl4ProofsA64.P3.Wit
