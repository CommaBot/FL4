/-
P4 (DESIGN.md §9), S1, AArch64: **`IV.ofFC`** and the integrity of the schedule without the TCB-timer step. A charge
frame (`FCOp`) is an integrity step that keeps `PasRefined`, under `mayEditReadyQueues`.
`fl4ScheduleRest_iv`: `awaken`, `checkDomainTime`, `fl4SelectThread`, `fl4ScAndTimer`. No premises beyond
`mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcSched4

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem IV.ofFC (hm : aag.mayEditReadyQueues) {α : Type} {m : SMonad Z α} (h : FCOp m) :
    IV aag (PasRefined aag) m (fun _ s => PasRefined aag s) := fun σ hs x hx =>
  ⟨Integrity.of_frameC (h σ x hx) hm, PasRefined.of_frameC hs (h σ x hx)⟩

theorem fl4ScheduleRest_iv (hm : aag.mayEditReadyQueues) (limit : Nat) (timer : State Z → Fl4TimerView) :
    IV aag (PasRefined aag) (fl4ScheduleRest limit timer : SMonad Z Unit) (fun _ s => PasRefined aag s) :=
  IV.ofFC hm (inferInstance : IsFC _).fc

end

end Fl4ProofsA64.P4
