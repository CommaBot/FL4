/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **FL4's AArch64
`USER_TOP`** (generation 7).

l4v's `user_vtop` is `pptrUserTop` (`Machine_A`, l4v's hypervisor configuration:
`mask 44`, or `mask 40` on 40-bit PA platforms; the EL2 Stage-2 input range).
FL4's AArch64 kernel runs at EL1 with a 48-bit, 4-level Stage-1 user half and
checks every user virtual address against `fl4_abi::consts::USER_TOP =
0x0000_7fff_ffff_ffff` (`crates/fl4-abi/src/consts.rs:126-129`: "AArch64 without
EL2 has the same value"; `vspace.rs` `decode_page_table` 1131, `decode_page_map`
771). `fl4UserVtop` is that value; `Machine.userVtop` reads it (an `-- FL4 hook`
line), so l4v's `ARMPageTableMap` / `ARMPageMap` decoders reject exactly the
addresses FL4 rejects.

A leaf module (only `BitVec`), so `Fl4SpecA64.Machine` can import it.
-/
import Fl4Spec.Monad

namespace Fl4SpecA64

/-- FL4: the highest user virtual address (`fl4_abi::consts::USER_TOP`,
2^47 - 1). -/
def fl4UserVtop : BitVec 64 := 0x0000_7fff_ffff_ffff

end Fl4SpecA64
