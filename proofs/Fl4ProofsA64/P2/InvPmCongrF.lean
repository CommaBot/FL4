/-
# P2 (AArch64, line P2-A64I gen 8): the AArch64 PageMap decode on two stores, the slot's `set_cap` per cap

AArch64 only (hand-written), the counterpart of x86_64's `dpm_congrF` (`P2/InvPmMvB.lean`). `move` runs the accepted
PageMap run on the checked store `gd st R (PWs …)`, which lets the invoked slot's `CAP0` write through only for a
Null / Frame word (`OwnMap.gds_write_cap0`); the AArch64 decode (`crates/fl4-core/src/arch/aarch64/vspace.rs`,
`decode_page_map`) writes the slot once, with the cap `Frame f.ptr f.size f.rights f.is_device true false asid vaddr`
(`asid` from `check_vspace`, `vaddr` the first message argument). So:

* **`dpm_congrAF`**: gen 7's `dpm_congrA` (`P2/InvPmRunA.lean`) with the slot's `set_cap` asked only for that cap.

No named premise. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.InvPmBlkE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl

section congr
variable {S : Type} {A : Type} (ar : machine.Arch A)

/-- **`decode_page_map` on two stores answering its accesses alike, the slot's write asked for the written cap only**
(module docstring). -/
theorem dpm_congrAF (m1 m2 : machine.Store S) {x : S} {a : A} {length buf : U64} {slot : obj.Slot}
    {ex : Array obj.Slot 3#usize} {fp rt asid va : U64} {mp : Bool} {t x0 root rasid v0 v1 v2 : U64}
    {lu : vspace.PtSlot} (hc1 : sched.cur_thread m1 x = ok t) (hc2 : sched.cur_thread m2 x = ok t)
    (hx0 : vspace.extra ex 0#usize = ok (some x0))
    (ha0 : msg.syscall_arg m1 x t buf 0#u64 = ok v0) (hb0 : msg.syscall_arg m2 x t buf 0#u64 = ok v0)
    (ha1 : msg.syscall_arg m1 x t buf 1#u64 = ok v1) (hb1 : msg.syscall_arg m2 x t buf 1#u64 = ok v1)
    (ha2 : msg.syscall_arg m1 x t buf 2#u64 = ok v2) (hb2 : msg.syscall_arg m2 x t buf 2#u64 = ok v2)
    (hk1 : obj.Slot.cap m1 x0 x = ok (.Pml4 root true rasid)) (hk2 : obj.Slot.cap m2 x0 x = ok (.Pml4 root true rasid))
    (hcv1 : vspace.check_vspace m1 x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hcv2 : vspace.check_vspace m2 x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hl1 : vspace.lookup_pt_slot m1 x root v0 = ok lu) (hl2 : vspace.lookup_pt_slot m2 x root v0 = ok lu)
    (hst : sched.set_thread_state m1 x t sched.TS_RESTART = sched.set_thread_state m2 x t sched.TS_RESTART)
    (hsc : ∀ y, obj.Slot.set_cap m1 slot y (.Frame fp .Small rt false true false rasid v0) =
      obj.Slot.set_cap m2 slot y (.Frame fp .Small rt false true false rasid v0))
    (hip : ∀ y a' e' as' va' f' at', vspace.install_page m1 ar y a' lu e' root as' va' f' at' false =
      vspace.install_page m2 ar y a' lu e' root as' va' f' at' false) :
    vspace.decode_page_map m1 ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex =
      vspace.decode_page_map m2 ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex := by
  unfold vspace.decode_page_map
  simp only [hc1, hc2, hx0, ha0, hb0, ha1, hb1, ha2, hb2, hk1, hk2, hcv1, hcv2, hl1, hl2, hst, hsc, hip,
    bind_ok, Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]

end congr

end Fl4ProofsA64.P2.E2EP
