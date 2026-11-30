/-
# P2 (line P2-A64I, generation 4): the PageMap label facts, AArch64

AArch64 only (hand-written). x86_64's `lbl_map_ne_copy` / `lbl_map_ne_mint` / `lbl_map_ne_del` (`P3/StPostInvAcc.lean`,
in one paragraph with `lbl_mint_ne_copy` / `lbl_del_ne_*`, which `P2/InvJA.lean` / `P2/InvCMJA.lean` already state) for
`ARMPageMap`, with x86_64's statements and proofs.

No premises. No existing statement changes.
-/
import Fl4ProofsA64.P2.InvCMJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

theorem lbl_map_ne_copy : fl4_abi.label.ARMPageMap ≠ fl4_abi.label.CNodeCopy := by
  unfold fl4_abi.label.ARMPageMap fl4_abi.label.CNodeCopy; decide
theorem lbl_map_ne_mint : fl4_abi.label.ARMPageMap ≠ fl4_abi.label.CNodeMint := by
  unfold fl4_abi.label.ARMPageMap fl4_abi.label.CNodeMint; decide
theorem lbl_map_ne_del : fl4_abi.label.ARMPageMap ≠ fl4_abi.label.CNodeDelete := by
  unfold fl4_abi.label.ARMPageMap fl4_abi.label.CNodeDelete; decide

end Fl4ProofsA64.P1
