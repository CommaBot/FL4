/-
P3 (aarch64, A64-P3 non-vacuity witness, line witrc, part 3): **the combined witness at `ReplyRecv` and `NBSendWait`.**

`NBSendWait` reads the same REPLY cptr as `ReplyRecv` (`CombCptrA` uses `NBSEND_RECV_DEST` only for `NBSendRecv`), so the combined witness
`witSc cFail` of `P3/A64WitRcCombA` serves it unchanged: first half `lookupFail`, receive half the cap-fault arm (independent of `receiveReply`).
`wit_combScopeW` and `wit_comb_topW` are `wit_combScope` and `wit_comb_top` with the call a parameter
(`call = .sysReplyRecv ∨ call = .sysNBSendWait`). `NBSendRecv` (cptr from `x8`, which is `0` at the witness) is not covered.
Named premises: `OpaqueWA` [P], the witness parameters. New module; nothing in the existing files is edited.
-/
import Fl4ProofsA64.P3.A64WitRcCombA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-- **`CombScopeA` at the post-budget state of the combined witness** (`ReplyRecv`): the first half's slot lookup
fails (a no-op), the receive half is the cap-fault arm at the same state. -/
theorem wit_combScopeW {Z : XSetsA} {r mt sl : U64} {uw : U64 → U64} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : RcJ Z cFail r wNow mt sl uw ab τ) (rep : Bool) {call : Syscall}
    (hcall : call = .sysReplyRecv ∨ call = .sysNBSendWait) :
    CombScopeA bst Wit2.AR1 (w1OS KB IB 1) ∅ ∅ ∅ Z.T rep call (witSc cFail r wNow mt sl uw) ab τ := by
  have hl : cspace.lookup_slot bst (witSc cFail r wNow mt sl uw) (bL.curW (witSc cFail r wNow mt sl uw))
      (CombCptrA bst (witSc cFail r wNow mt sl uw) call) =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) := by
    unfold CombCptrA
    rw [if_neg (by rcases hcall with rfl | rfl <;> decide)]
    exact wit_replyLookup_fail
  refine ⟨.lookupFail hl, fun receiveReply _ s3 σ3 e1 e2 => ?_⟩
  obtain ⟨e1', -⟩ := Jr.lookupFailA rep hl
  obtain ⟨-, h2⟩ := Prod.mk.inj (ok_inj_ff (e1.symm.trans e1'))
  obtain ⟨hs, -⟩ := Prod.mk.inj h2
  obtain ⟨-, hs3⟩ := Prod.mk.inj (lookupFail_uniqueW Jr rep hl _ e2)
  subst hs
  subst hs3
  exact .capFaultNull (wit_lookupCap_fail (c0 := cFail) rfl) wit_faultCap (wit_faultHandler_null Jr)


set_option maxHeartbeats 4000000 in
/-- **`kernelEntryComb_recGA` at the combined witness** (`ReplyRecv`): the premises and the conclusion at one state. -/
theorem wit_comb_topW (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool)
    (call : Syscall) (hcall : call = .sysReplyRecv ∨ call = .sysNBSendWait)
    (hnum : number = syscallNumberA call) :
    ∃ Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep call))) number rep call,
      kCodeA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call) ⦃ out =>
        StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
              (.syscall number rep call))))
          (witSAc cFail wNow mt sl uw) out ⦄ := by
  let Hy : CombEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a
          (.syscall number rep call))) number rep call :=
    { plain := ⟨fun _ => rfl⟩
      hM := Wit2.ar1_spi
      hPl := Wit2.ar1_plat
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := hcall.elim Or.inl (fun h => Or.inr (Or.inr h))
      run := wit_kRunsC number rep _ hnum (hcall.elim Or.inl (fun h => Or.inr (Or.inr h)))
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC _ eb _ Jr _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witSc cFail r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        exact wit_combScopeW Jr rep hcall
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep call) }
  exact ⟨Hy, Hy.concl⟩

end

end Fl4ProofsA64.P3.Wit
