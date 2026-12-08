/-
P4 (DESIGN.md §9), x86: **`TcbHooks` instantiated** at the side invariant `G := Links`: `fin` / `archFin` from `finRest_K''` / `archFinOk''`,
`susp` from `suspend_guarded`, `restart` from `restart_fin`, `hG` from `Links.carry`. Premises left: `SchedHook` (not yet ported), the [S]
`ArchFinHyp` (`AsidTagClass`), `[VsMachP]` and `[FpuBankP]`.
-/
import Fl4Proofs.P4.AcArmRestTcb
import Fl4Proofs.P4.AcFinThread
import Fl4Proofs.P4.AcVsFin

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem tcbHooks_of_sched [VsMachP] [FpuBankP] (hm : aag.mayEditReadyQueues) (H : ArchFinHyp aag) (hs : SchedHook aag) : TcbHooks aag Links where
  fin := finRest_K'' hm
  archFin := archFinOk'' H
  susp _ ht _ hp _ hx := suspend_guarded hm ht hp.1 hp.2 hx
  restart _ ht := restart_fin hm ht
  sched := hs
  hG _ _ _ k C := k.links.carry C

end Fl4Proofs.P4
