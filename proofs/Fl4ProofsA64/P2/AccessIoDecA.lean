-- GENERATED from Fl4Proofs/P2/AccessIoDecA.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.dec_alt` of the I/O port path (line p2io)

* `IoDS.safe`: the declined run's writes (`FAULT_IP`, `CUR_TIME`, `CONSUMED`) are
  aligned words no owner depends on (`SafeW`);
* `io_dec_alt`: **`PathObl.dec_alt`** for `syscall.handle_ioport_local`: a run that
  declines at `s` declines at every alternative `s'` (`io_alt_not_acc`), the same way
  on the store guarded to writes of `IoDS s` and on `mguard` (`handle_dec_m`).

Premises: those of `IoPre`; `RegionOK`, `IoLayA` [J].

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoDecl
import Fl4ProofsA64.P2.AccessIoDec2
import Fl4ProofsA64.P2.AccessIoStep  -- a64: `SafeW` (x86_64 via AccessIoAlt)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}

/-- The declined run's writes are aligned safe words. -/
theorem IoDS.safe (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {b : U64} (hb : IoDS (st := st) s b) :
    Aligned b ∧ SafeW K b := by
  rcases hb with rfl | rfl | rfl
  · obtain ⟨k, hk, e⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hk' : k.val = 528 := by rw [hk]; simp [layout.reg.FAULT_IP]  -- a64: 392->528
    have ht := P.hT _ P.cT
    rw [e]
    refine ⟨field_aligned P.tA (by omega) (by omega), Or.inr (Or.inl ⟨_, k.val, ht,
      P.lay.tcbw _ ht k (by omega) (by omega), by omega, tcb_wadd_val P.tA (by omega),
      by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
  · exact ⟨nodeAt_aligned P.np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]),
      Or.inl ⟨_, P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME]))⟩⟩
  · exact ⟨nodeAt_aligned P.np (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]),
      Or.inl ⟨_, P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED]))⟩⟩

-- a64: not ported io_dec_alt

end

end Fl4ProofsA64.P2.PathObl
