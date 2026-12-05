/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect 00:54Z): **`UtIpcHeapA`**, the IPC ghosts' objects in the heap.
Defined here (a leaf module) so that both `JStage3A` and the Untyped line (`UtClosA`) import the one definition.

* **[J] `UtIpcHeapA`**: the IPC ghost sets' notifications, endpoints and replies are P1 heap objects of those kinds.
-/
import Fl4ProofsA64.P1.QueueSchedInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4ProofsA64.P1

/-- **[J]** The IPC ghosts' objects are P1 heap objects of their kinds. -/
structure UtIpcHeapA (H : Heap) (N E Rp : Set U64) : Prop where
  ntfn : ∀ n ∈ N, H n = some .ntfn
  ep : ∀ e ∈ E, H e = some .ep
  reply : ∀ r ∈ Rp, H r = some .reply

end Fl4ProofsA64.P3
