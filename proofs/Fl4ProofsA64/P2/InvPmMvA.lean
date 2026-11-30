-- GENERATED from Fl4Proofs/P2/InvPmMvA.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 15): `mv` pieces — the encoded Frame cap's first word

* **`nof_enc_framePm`**: the first word `Cap::encode` gives for any Frame cap is a Frame word (`NullOrFrame`): its
  tag bits are 13 whatever the fields (the ASID's high nibble sits at bits 54–57, the size code at 48–49, the
  rights at 50–51). slhuf's `nof_enc_frame8` (int19 InvCMAcc8) proves the unmapped ASID-0 case the same way
  (`P3.encode_eq`, `P3.tag_gen … (by bvext)`, `P3.codeF_hb`). This is what the `gd … PWs` store needs to let the
  PageMap decode's `set_cap` write the slot's `CAP0` (`OwnMap.gds_write_cap0`).

No named premise. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): the decode is AArch64's (`dpm_congrAF`, `P2/InvPmCongrF.lean`;
`dpm_runA`, `install_page.guardA`; the decode-state facts `pm_s2A`, `pm_decWalkA`); rule 8: the block reads `IoRSR (ptU K)`;
the walk's words off the PTE set are read by `hRv` (x86_64: cut by `G`, `hGv`); the buffer words are the [J] premise
`hbuf : InvBufJ8` (x86_64: P3 `invBufJ8_of`); `move`'s check lifts by `stepOKV_of_stepOK hK.base` (x86_64
`stepOKV_ofOwnPm`, `K.vcpus = ∅`). A line `-- a64: not ported` marks a declaration left out; other deltas are marked `-- a64:`.
Gen 12 (Architect 05:53Z, in place): no `K.vcpus = ∅` (`GateEp` drops it, `PmPreG` carries the [J] `VcKsA` / `VcTabA`);
`pmAccG2C`'s `hRv` asks only `VsW` words in no VCPU (`pm_decWalkV`), `pmRSU_ioRSR` / `pm_isProgOn` take [J] `hK`
and the `VcKsA` of `PmPreG`.
-/
import Fl4ProofsA64.P2.InvPmCongrF  -- a64: x86_64 P2.InvPmBlkF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (NullOrFrame)

open Fl4ProofsA64.P1.CapRt in
/-- **A Frame cap's first encoded word is a Frame word** (module docstring). -/
theorem nof_enc_framePm {p r asid va : U64} {sz : capability.FrameSize} {d m ep : Bool} {w0 w1 : U64}
    (h : capability.Cap.encode (.Frame p sz r d m ep asid va) = ok (w0, w1)) : NullOrFrame w0 := by
  rw [Fl4ProofsA64.P1.CapRt.encode_eq] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, -⟩ := e
  subst e0
  right
  have h4 := Fl4ProofsA64.P1.CapRt.codeF_hb sz
  have htag := Fl4ProofsA64.P1.CapRt.tag_gen (w := (Fl4ProofsA64.P1.CapRt.encodeF (.Frame p sz r d m ep asid va)).1)
    (k := 13) (by bvext) (by decide)
  have e1 : ((Fl4ProofsA64.P1.CapRt.encodeF (.Frame p sz r d m ep asid va)).1 >>> 59).toNat =
      (Fl4ProofsA64.P1.CapRt.encodeF (.Frame p sz r d m ep asid va)).1.toNat / 2 ^ 59 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (⟨(Fl4ProofsA64.P1.CapRt.encodeF (.Frame p sz r d m ep asid va)).1⟩ : U64).val =
      (Fl4ProofsA64.P1.CapRt.encodeF (.Frame p sz r d m ep asid va)).1.toNat := rfl
  rw [e2, ← e1]
  exact htag

end Fl4ProofsA64.P2.E2EP
