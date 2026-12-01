/-
P3 (aarch64, A64-P3 S3 gen 30, ruling 01:13Z item 3, first step): **the VSpace arm of `decode_invocation`** —
FL4's `syscall::decode_invocation` on a frame or page-table cap is `vspace::decode`'s arm for it, i.e. exactly the
decoders the map / unmap tops are stated on (`vspace.decode_frame`: `page_map_jA` / `page_map_jTA`,
`page_unmap_decJA`, `page_unmapU_decJA`, `page_unmapS1_decJA`, `page_unmapZ_decJA`, `page_unmapS2U_decJA`;
`vspace.decode_page_table`: `pt_map_jA` / `pt_map_jTA`, `pt_unmap_decJA`, `pt_unmapU_decJA`, `pt_unmapS1_decJA`).

* **`decInv_frameA`**, **`decInv_ptA`**: the two equations (`cur_thread` read twice, no state change before the
  arch decoder). The x86 counterpart is the `vspace.decode` dispatch of `P3/VsDecTop`.

So every VSpace top is a statement about `decode_invocation` after one rewrite. No named premise; new module, no
existing statement changed.
-/
import Fl4ProofsA64.P3.VsMapJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`decode_invocation` on a frame cap is `vspace::decode_frame`** (module docstring). -/
theorem decInv_frameA (ar : machine.Arch A) (s : S) (a : A) (lbl length : U64) (slot : obj.Slot)
    (p : U64) (sz : capability.FrameSize) (rt : U64) (d m e : Bool) (asid va : U64) (block call cd fp : Bool)
    (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    syscall.decode_invocation st ar s a lbl length slot (.Frame p sz rt d m e asid va) block call cd fp buf extra =
      vspace.decode_frame st ar s a lbl length slot (.Frame p sz rt d m e asid va) call buf extra := by
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok]

/-- **`decode_invocation` on a page-table cap is `vspace::decode_page_table`** (module docstring). -/
theorem decInv_ptA (ar : machine.Arch A) (s : S) (a : A) (lbl length : U64) (slot : obj.Slot)
    (p : U64) (m : Bool) (asid va : U64) (block call cd fp : Bool)
    (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    syscall.decode_invocation st ar s a lbl length slot (.PageTable p m asid va) block call cd fp buf extra =
      vspace.decode_page_table st ar s a lbl length slot (.PageTable p m asid va) buf extra := by
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok]

end

end Fl4ProofsA64.P3
