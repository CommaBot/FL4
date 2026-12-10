/-
P4 (DESIGN.md §9), confidentiality **C4, `hC`: `fastFinalise` keeps the CDT** (at `State DetExt`).

P3's `SPresA` library is `State Unit` only; E1's truncation simulation (`ConfTruncSim`/`ConfTruncFin`, `tsl_fastFinalise`: every `DetExt` outcome of `fastFinalise` truncates to a `Unit` outcome) lifts it:
`fastFinalise_presA` at `Unit` (P3, unchanged) keeps every scheduler-frame field, in particular the CDT, and `trunc` keeps `cdt`. This closes the `[W] hC` premise of `capDeleteOne_rr`.
No premise; no `sorry`.
-/
import Fl4ProofsA64.P4.ConfTruncFin
import Fl4ProofsA64.P4.AcFinCaps
import Fl4ProofsA64.P4.AcIpcPush
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.DelNtfnUnlinkA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

open Fl4ProofsA64.P3.Sched in
instance (g : Option ObjRef → Option ObjRef) : TcbSlotFn (tcbBoundNotificationUpdate g) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩

open Fl4ProofsA64.P3.Sched in
instance (t : ObjRef) (v : Option ObjRef) : SPresInst (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t v) :=
  ⟨threadSet_presA (tcbBoundNotificationUpdate fun _ => v) t⟩

open Fl4ProofsA64.P3.Sched in
/-- **`fastFinalise` is a scheduler step** at `State Unit` (in particular it keeps the CDT and every IRQ state). -/
theorem fastFinalise_presA (cap : Cap) (f : Bool) : SPresA (fastFinalise (Z := Unit) cap f) := by
  cases cap with
  | nullCap => unfold fastFinalise; exact PresR.pure _
  | endpointCap p b r => unfold fastFinalise; exact PresR.when (cancelAllIpc_presA _)
  | notificationCap p b r =>
    unfold fastFinalise
    refine PresR.when ?_
    refine PresR.bind ?_ fun _ => PresR.bind ?_ fun _ => cancelAllSignals_presA _
    · unfold schedContextMaybeUnbindNtfn doUnbindNtfnSc
      spres
    · unfold unbindMaybeNotification doUnbindNotification
      spres
      all_goals (unfold NonDet.maybeM; split <;> spres)
  | replyCap r rr =>
    unfold fastFinalise
    refine PresR.when ?_
    unfold getReplyTcb NonDet.liftM
    spres
  | _ => unfold fastFinalise; exact PresR.fail

/-- **`hC`**: `fastFinalise` keeps the CDT at `State DetExt`. -/
theorem fastFinalise_keepCdt (σ : State DetExt) (cap : Cap) (f : Bool) (z : Unit × State DetExt)
    (h : z ∈ ((fastFinalise cap f : SMonad DetExt Unit) σ).1) : z.2.cdt = σ.cdt := by
  obtain ⟨b, hb, hm⟩ := tsl_fastFinalise cap f σ z.1 z.2 h
  exact (fastFinalise_presA cap f (trunc σ) (b, trunc z.2) hm).1.cdt

end

end Fl4ProofsA64.P4
