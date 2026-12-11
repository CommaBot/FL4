import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aSendWake

/-!
P3 (aarch64, W36 slot 1): **the definitions of the exit of entry 10** (`RT`'s `SysWait` on the new endpoint, the second thread `TT` current):
`Main10`, `MainRun10Post`. Definitions only: nothing is proved here; `MainRun10Post` is the conclusion of `main_run_10` (`S1aMainRun10Closed`, through `main_run_10_of` in `S1aMainRun10`).

`Main10 H p e y` is what step 11 (`TT`'s `Send`) reads at `y`; `p.vQ255 = 0` (no thread of the current core is ready at priority 255).
`MainRun10Post` is stated over the record `g` of step 9 and does not mention the post-condition of step 9: the chain of conclusions adds it.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)

/-- **The facts step 11 reads at the exit `y` of entry 10**, over the heap `H`, the parameters `p` and the endpoint `e`. -/
structure Main10 (H : Heap) (p : MainP) (e : U64) (y : BS) : Prop where
  /-- the root CNode, the root thread, both SCs, the node and kernel-state words (`p.vQ255 = 0`) -/
  old : MainOld H p y
  /-- `t` is current and `Running` on `p.sc`, with the root CNode as CSpace root and no IPC buffer word in the context -/
  run : RunCtx0 bst H.tcbs p.t p.sc p.cp y
  /-- `r` is the only waiter of `e`, blocked in a receive -/
  wait : EpWaiter bst e p.r y
  tPrio : bL.mem y (prioA p.t) = 255#u64
  tAff : bL.mem y (affA p.t) = bL.cpu y
  tDom : bL.mem y (domA p.t) = p.dom
  tFault : bL.mem y (faultA p.t) = 0#u64
  /-- `t` has no IPC buffer (slot 2) -/
  tNoBuf : capA bst y (slotIdx p.t 2#u64) = .Null
  /-- the waiter's SC and domain -/
  rSc : bL.mem y (scA p.r) = p.rsc
  rDom : bL.mem y (domA p.r) = p.dom
  /-- root slot 1001: the second thread's cap; root slot 1002: the endpoint's cap -/
  slNew : capA bst y (mainSlot p.cn 1001#u64) = .Thread p.t
  slEp : capA bst y (mainSlot p.cn 1002#u64) = .Endpoint e 0#u64 true true true true
  /-- root slot 53: the Untyped after step 9's retype, and its CDT successor (the endpoint's slot) -/
  slSrc : capA bst y (mainSlot p.cn 53#u64) = .Untyped (bwv UTb) 20#u64 8208#u64 false
  nxSrc : nxA bst y (mainSlot p.cn 53#u64) = mainSlot p.cn 1002#u64
  /-- the endpoint's place: the main-line address, off every TCB window; its head and tail words are outside the heap's words -/
  eAt : e = bwv (UTb + 8192)
  ep : EpPlaced H.tcbs e
  eOut : epHeadA e ∉ H.omega ∧ epTSA e ∉ H.omega
  /-- the kernel-state block, the core, the heap's TCBs, the layout -/
  ksb : bL.ksb y = KB
  cpu0 : bL.cpu y = 0#u64
  rIn : p.r ∈ H.tcbs
  tIn : p.t ∈ H.tcbs
  tcbs : ∀ u ∈ H.tcbs, u = p.idl ∨ u = p.r ∨ u = p.t
  dRsc : MainDisj bst y p.r p.t p.rsc p.cn
  dSc : MainDisj bst y p.r p.t p.sc p.cn
  ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
  ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn

/-- **The post-condition of step 10**: `y9` the exit of step 9, `y` the exit of step 10; `g` the record of step 9 (unchanged by step 10). The run, the exit
state, the `syscall` equation (the root thread's user step sets its `CAP` register to `1002`), `SysPlace` for the extra cap and source slot of step 9
(carried), the queue at priority 255 empty, and `Main10`. -/
def MainRun10Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (g : S1aG BS) (p : MainP) (e : U64)
    (y9 y : BS) : Prop :=
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g y ∧
  S1aExitState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te {bwv KTb} g.U g.Lv Re g.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g.Ty y ∧
  (∃ (b : Bool) (a8 : WA), syscall.syscall bst AR1 (usrS4 RT y9 [] [(layout.reg.CAP, 1002#u64)]) a fl4_abi.syscall.SysWait false =
    ok (b, y, a8)) ∧
  SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS y (rcExtra (tcbExt (bwv RRb) mainCf)) (bwv (RRb + 32 * 53)) ∧
  (∃ (Q : U64 → U64 → List U64) (R : U64 → List U64),
    SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H y Q R ∧ Q (bL.cpu y) 255#u64 = []) ∧
  Main10 g.H p e y

end

end Fl4ProofsA64.P3.Wit
