/-
P3 (line mmuAD, Wave 3 finish-fact families): the `FaultTcbsS` tactic of SpecInvFaultTcbsF1 under a name no other file
defines. This module imports no file that redefines `ft_auto` (XTopJointFinVsSpec) or `ik_step0` (ScSchedIdle), so the
quotation resolves to SpecInvNativeScopeK's `ik_step0` and SpecInvFaultTcbsF1's `ft_leaf`.
-/
import Fl4Proofs.P3.SpecInvFaultTcbsF3

namespace Fl4Proofs.P3.SInv

/-- SpecInvFaultTcbsF1's `ft_auto`. -/
macro "ftl_auto" : tactic => `(tactic| repeat' (first | ft_leaf | ik_step0 | ik_unfold | (unfold NonDetE.whenE) | (unfold NonDetE.unlessE) | (unfold NonDet.when) | (unfold NonDet.unless)))

end Fl4Proofs.P3.SInv
