import Fl4ProofsA64.P3.S1aMainRun7Closed

/-!
P3 (aarch64, W36 slot 4): **the definitions of the exit of entry 8** (`TT`'s `SysYield`, the root thread `RT` current again):
`Step8W`, `Step8Vals`, `Main8`, `MainRun8Post`. Definitions only: nothing is proved here; `MainRun8Post` is the conclusion of `main_run_8` (`S1aMainRun8`).

Source of each `Main8` field, tagged in its docstring: [C] an existing fact at the exit of step 5 / 7 carried over the write sets,
[V] a value of the step-8 exit, [N] a fact no earlier record states, [L] boot layout.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

/-- **The words entry 8 may write**, a function of `y7`, the exit of step 7: `Step7W` with the caller `p.t`, the thread switched in `p.r`, and the
charged SC `p.sc` (head index `0`, tail index `1`). -/
abbrev Step8W (p : MainP) (y7 : BS) (b : U64) : Prop := Step7W p.t p.r p.sc 0#u64 1#u64 y7 b

/-- **The values entry 8 changes**, at its exit `y`: `Step7Vals` with the SC brought in `p.rsc` and the charged SC `p.sc`. -/
abbrev Step8Vals (p : MainP) (y7 y : BS) : Prop := Step7Vals p.rsc p.sc 0#u64 1#u64 y7 y

/-- **The facts entries 9–11 read at the exit `y` of entry 8**, over the heap `H` and the parameters `p`
(`p.vQ255 = p.t`: `t` is the queued thread). -/
structure Main8 (H : Heap) (p : MainP) (y : BS) : Prop where
  /-- [C] the root CNode, the root thread, both SCs, the node and kernel-state words -/
  old : MainOld H p y
  /-- [V] `t` is `Running` -/
  tState : bL.mem y (stA p.t) = sched.TS_RUNNING
  /-- [V] `t` is queued -/
  tInq : bL.mem y (inqA p.t) = sched.Q_QUEUED
  /-- [V] `t` is the only thread of the `(cpu, 255)` ready queue -/
  q255 : Q255Words (st := bst) y (bL.cpu y) p.t
  /-- [C] `t`'s SC -/
  tSc : bL.mem y (scA p.t) = p.sc
  /-- [C] -/
  tPrio : bL.mem y (prioA p.t) = 255#u64
  /-- [C] -/
  tAff : bL.mem y (affA p.t) = bL.cpu y
  /-- [C] -/
  tDom : bL.mem y (domA p.t) = p.dom
  /-- [C] -/
  tYield : bL.mem y (yieldA p.t) = 0#u64
  /-- [C] -/
  tFlags : bL.mem y (wa p.t 3456#u64) = 0#u64
  /-- [C] `t`'s CSpace root: the root CNode cap installed by step 5 -/
  tCn : capA bst y (slotIdx p.t 0#u64) = .CNode p.cp p.crg p.cg p.cd
  /-- [N] `t` has no IPC buffer (slot 2) -/
  tNoBuf : capA bst y (slotIdx p.t 2#u64) = .Null
  /-- [C] `t`'s `FAULT_TYPE` is `NullFault` (written by step 6, `MainRun6Post`) -/
  tFault : bL.mem y (faultA p.t) = 0#u64
  /-- [N] the root thread's domain -/
  rDom : bL.mem y (domA p.r) = p.dom
  /-- [N] the root thread has no bound notification -/
  rBntfn : bL.mem y (wa p.r 3368#u64) = 0#u64
  /-- [C] root slot 53: the Untyped after the SC and the TCB retypes -/
  slUt : capA bst y (mainSlot p.cn 53#u64) = .Untyped (bwv UTb) 20#u64 8192#u64 false
  /-- [C] root slot 1001: the new TCB's cap (a CDT child of slot 53) -/
  slNew : capA bst y (mainSlot p.cn 1001#u64) = .Thread p.t
  /-- [C] the CDT successor of slot 53 is slot 1001 (set by step 3, kept by steps 4–8): entry 9's `nxOk` -/
  nx53 : nxA bst y (mainSlot p.cn 53#u64) = mainSlot p.cn 1001#u64
  /-- [N] root slot 1002 is free (the destination of entry 9) -/
  slFree : capA bst y (mainSlot p.cn 1002#u64) = .Null
  /-- [L] the kernel-state block and the core -/
  ksb : bL.ksb y = KB
  /-- [L] -/
  cpu0 : bL.cpu y = 0#u64
  /-- [C] the heap: the new TCB, and no other TCB than idle, root and `t` -/
  tIn : p.t ∈ H.tcbs
  tcbs : ∀ u ∈ H.tcbs, u = p.idl ∨ u = p.r ∨ u = p.t
  /-- [C] layout -/
  dRsc : MainDisj bst y p.r p.t p.rsc p.cn
  dSc : MainDisj bst y p.r p.t p.sc p.cn
  ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
  ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn

/-- **The parameters of `Main8`**: those of step 7 with `t` in the ready queue. -/
abbrev mainP8 (sl : U64) (y5 : BS) : MainP :=
  (mainP7 sl y5).withV { (mainP7 sl y5).vals with vQ255 := (mainP7 sl y5).t }

/-- **The post-condition of `main_run_8`**: `MainRun7Post` at `z`, `y` (the exit of step 7), then the run, the exit state, the root thread's `RunCtx`,
the `syscall` equation that pins `y8` from `y`, the values and write set of entry 8, `SysPlace` for entry 9's extra cap and source slot, and `Main8`. -/
def MainRun8Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z y y8 : BS) : Prop :=
  MainRun7Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y ∧
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g3 y8 ∧
  S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y8 ∧
  RunCtx bst g3.H.tcbs (mainP7 sl y5).r (mainP7 sl y5).rsc (mainP7 sl y5).cn (bwv IPb) y8 ∧
  (∃ (b : Bool) (a8 : WA), syscall.syscall bst AR1 (usrS4 TT y [] []) a fl4_abi.syscall.SysYield false = ok (b, y8, a8)) ∧
  Step8Vals (mainP7 sl y5) y y8 ∧
  WritesIn bst y y8 (Step8W (mainP7 sl y5) y) ∧
  SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y8 (rcExtra (tcbExt (bwv RRb) mainCf)) (bwv (RRb + 32 * 53)) ∧
  Main8 g3.H (mainP8 sl y5) y8

end

end Fl4ProofsA64.P3.Wit
