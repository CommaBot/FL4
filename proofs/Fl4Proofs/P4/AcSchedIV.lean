/-
P4 (DESIGN.md §9), S1, x86: **`IV.ofFC`**. A charge frame (`FCOp`) is an integrity step that keeps `PasRefined`, under
`mayEditReadyQueues`. The integrity of `schedule` is not here: its thread switch writes the FPU (open ruling).
-/
import Fl4Proofs.P4.AcSched4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem IV.ofFC (hm : aag.mayEditReadyQueues) {α : Type} {m : SMonad Z α} (h : FCOp m) :
    IV aag (PasRefined aag) m (fun _ s => PasRefined aag s) := fun σ hs x hx =>
  ⟨Integrity.of_frameC (h σ x hx) hm, PasRefined.of_frameC hs (h σ x hx)⟩

end

end Fl4Proofs.P4
