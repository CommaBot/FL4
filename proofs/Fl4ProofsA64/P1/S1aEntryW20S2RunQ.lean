/-
P1 (aarch64, A64-P1 Wave-20 slot 4, root-current witness, part 5): **`SnRun` at `(S2, a)` for the CNode Copy message, with no interface left** (prefix `s2runq_`).

`s2_snRun_final`: `SnRun bst AR1 (w1H …) (bootCs 1) (w1OS …) (w1H …).scs witExtra SL2 false S2 a 2#u64` for every `a : WA`. The two placement
interfaces of `S1aEntryW20S2RunP.s2_snRun'` are the instances of Wave 20 slot 3's generic lemmas:
* `syscall.decode_invocation.cnode_cpPlace` (the CNode `Copy` arm keeps `SysPlace`), at `s2_decPre`, `s2_sysPlace`, `s2_sys`, and `hvr` from `s2_s1aChainD`'s `DelIn`;
* `sched.set_thread_state.sysPlace` (`set_thread_state` keeps `SysPlace`), with `SchedQueuesInvX` from the `BlkOK` the decode leaves.

Named premises: [P] none beyond the arch facts `ar1_total`, `ar1_plat` (proved); [W] `WitUw uw` (the two IPC-buffer words). `a` is any arch state. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2RunP
import Fl4ProofsA64.P1.S1aSysPlaceCp2
import Fl4ProofsA64.P1.S1aEntryW19S2Chain

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "SL2" => (bwv (RRb + 64))

/-- **`SnRun` at the root-current state `S2`** (module docstring). -/
theorem s2_snRun_final (U : WitUw uw) (a : WA) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs witExtra SL2 false S2 a 2#u64 := by
  obtain ⟨Ub', -, D⟩ := s2_s1aChainD (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    Wit2.ar1_total Wit2.ar1_plat (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have c : obj.Slot.cap bst SL2 S2 = ok RC := by rw [capA_eq, wit_cap2]
  refine s2_snRun' U a ?_ ?_
  · exact syscall.decode_invocation.cnode_cpPlace (ar := AR1) s2_decPre s2_sysPlace s2_sys.1 s2_sys.2 D.I.del.vr c a
      (lbl := 24#u64) (Or.inl (by simp [fl4_abi.label.CNodeCopy])) rfl 5#u64 false false false false (bwv IPb)
  · intro s' hb P
    exact sched.set_thread_state.sysPlace hb.1.choose_spec.choose_spec P w1_rtT _

end

end Fl4ProofsA64.P3.Wit
