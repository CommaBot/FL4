import Fl4ProofsA64.P3.S1aMainWit
import Fl4ProofsA64.P3.S1aMainPin
import Fl4ProofsA64.P3.S1aMainKeep
import Fl4ProofsA64.P3.S1aMainIdl

/-!
P3 (aarch64, W36 slot 4): **the state predicate of the main line** (`MainP`, `MainInv`, `MainEnd`).
`MainInv p y` is stated at the exit of step 3 (the Retype of the new TCB), before the user step of step 4: the words, caps, heap members and layout facts that steps 4 to 7 read. `RunCtx` and the clock facts are not repeated here.
The values that are fixed along the line but have no literal (cap contents, times, refill words, domain) are the parameters `MainP`.
The words that steps 4 to 7 change are parameters too (`MainP.vMcp … vQ255`; their values at the exit of step 3 are `MainP.AtExit3`), so `MainInv` is carried along the line by `MainInv.of_writes` (S2) with those parameters replaced.
Premises: none (definitions). No [S]/[J]/[W]. Satisfiability on the run is not shown here **[V?]**. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

local notation "wa" => core.num.U64.wrapping_add

/-- Root-CNode slot `k` of the CNode at `cn`. -/
def mainSlot (cn k : U64) : U64 := wa cn (core.num.U64.wrapping_mul k 32#u64)

/-- **The parameters of the main line.** `r` the root thread, `t` the new TCB, `cn` the root CNode, `rsc` the root SC, `sc` the new SC, `idl` the idle TCB. -/
structure MainP where
  r : U64
  t : U64
  cn : U64
  rsc : U64
  sc : U64
  idl : U64
  /-- the second field of the `SchedContext` cap in slot `1000` -/
  c0 : U64
  /-- the root `CNode` cap (slot `2`) -/
  cp : U64
  crg : U64
  cg : U64
  cd : U64
  /-- the VSpace cap (slot `3`) -/
  vq : U64
  vm : U64
  /-- `CUR_TIME`, `CUR_DOMAIN`, `DOMAIN_TIME` -/
  now : U64
  dom : U64
  dtime : U64
  /-- the root SC ring: size, head, tail and the head / tail refills -/
  mx : U64
  hi : U64
  ti : U64
  hT : U64
  hA : U64
  tT : U64
  tA : U64
  /-- the two refills of the new SC -/
  t0 : U64
  a0 : U64
  t1 : U64
  a1 : U64
  /-- the words steps 4 to 7 change (their values at the exit of step 3 are in `MainP.AtExit3`): `t`'s MCP and SC words, the SC's TCB word, `t`'s slot-0 / slot-1 words, the CDT successors of root slots 2 and 3, `t`'s STATE and `IN_QUEUES`, and the head word of the `(cpu, 255)` ready queue -/
  vMcp : U64
  vSc : U64
  vScTcb : U64
  vS0a : U64
  vS0b : U64
  vS1a : U64
  vS1b : U64
  vNxCn : U64
  vNxVs : U64
  vState : U64
  vInq : U64
  vQ255 : U64

/-- **The words and facts of `MainInv` that hold already before step 3 and that step 3's write set does not touch** (module docstring of `MainInv`): the old part. -/
structure MainOld (H : Heap) (p : MainP) (y : BS) : Prop where
  -- the root CNode
  slFh : capA bst y (mainSlot p.cn 0#u64) = .Null
  slTcb : capA bst y (mainSlot p.cn 1#u64) = .Thread p.r
  slCn : capA bst y (mainSlot p.cn 2#u64) = .CNode p.cp p.crg p.cg p.cd
  slVs : capA bst y (mainSlot p.cn 3#u64) = .Pml4 p.vq true p.vm
  slSc : capA bst y (mainSlot p.cn 1000#u64) = .SchedContext p.sc p.c0
  /-- the CDT successors of slots `2` and `3` (step 5 inserts after them) -/
  nxCn : bL.mem y (wa (mainSlot p.cn 2#u64) 24#u64) = p.vNxCn
  nxVs : bL.mem y (wa (mainSlot p.cn 3#u64) 24#u64) = p.vNxVs
  -- the root thread
  rMcp : bL.mem y (wa p.r 3440#u64) = 255#u64
  rPrio : bL.mem y (prioA p.r) = 255#u64
  rAff : bL.mem y (affA p.r) = bL.cpu y
  /-- the root thread's domain is the current one -/
  rDom : bL.mem y (domA p.r) = p.dom
  /-- the root thread has no bound notification -/
  rBntfn : bL.mem y (wa p.r 3368#u64) = 0#u64
  -- the new SC
  scTcb : bL.mem y (scTcbA p.sc) = p.vScTcb
  scCore : bL.mem y (scCoreA p.sc) = bL.cpu y
  scSpor : bL.mem y (sporA p.sc) = 0#u64
  scPeriod : bL.mem y (periodA p.sc) = 0#u64
  scMax : bL.mem y (maxA p.sc) = 2#u64
  scHead : bL.mem y (headA p.sc) = 0#u64
  scTail : bL.mem y (tailA p.sc) = 1#u64
  scR0 : bL.mem y (rtA p.sc 0#u64) = p.t0 ∧ bL.mem y (raA p.sc 0#u64) = p.a0
  scR1 : bL.mem y (rtA p.sc 1#u64) = p.t1 ∧ bL.mem y (raA p.sc 1#u64) = p.a1
  -- the root SC
  rscMax : bL.mem y (maxA p.rsc) = p.mx
  rscMax0 : p.mx ≠ 0#u64
  /-- the root SC is the `2^7`-byte boot SC with `MIN_REFILLS = 2` slots: its whole refill ring (`rsc + 96 .. rsc + 128`) lies in the `128`-byte region of `MainDisj` -/
  rscMx2 : p.mx = 2#u64
  rscHi2 : p.hi.val < 2
  rscTi2 : p.ti.val < 2
  rscHead : bL.mem y (headA p.rsc) = p.hi
  rscTail : bL.mem y (tailA p.rsc) = p.ti
  rscPeriod : bL.mem y (periodA p.rsc) = 0#u64
  /-- the root SC is not a sporadic server -/
  rscSpor : bL.mem y (sporA p.rsc) = 0#u64
  rscRh : bL.mem y (rtA p.rsc p.hi) = p.hT ∧ bL.mem y (raA p.rsc p.hi) = p.hA
  rscRt : bL.mem y (rtA p.rsc p.ti) = p.tT ∧ bL.mem y (raA p.rsc p.ti) = p.tA
  -- the node and the kernel state
  consumed : bL.mem y (bL.nodeA y layout.node.CONSUMED) = 0#u64
  curTime : bL.curTime y = p.now
  q255 : (bL.rqQ y (bL.cpu y) 255#u64).head = p.vQ255
  idleSc : bL.mem y (bL.nodeA y layout.node.IDLE_SC) ≠ p.rsc
  /-- nor is it the new SC (step 8 reads this) -/
  idleScNew : bL.mem y (bL.nodeA y layout.node.IDLE_SC) ≠ p.sc
  /-- the idle thread of the current core (step 7's `switch_ok` reads it) -/
  idleW : bL.idleW y = p.idl
  domTime : bL.mem y (wa (bL.ksb y) layout.ks.DOMAIN_TIME) = p.dtime
  domTime0 : p.dtime ≠ 0#u64
  curDom : bL.mem y (wa (bL.ksb y) layout.ks.CUR_DOMAIN) = p.dom
  rscIn : p.rsc ∈ H.scs
  scIn : p.sc ∈ H.scs
  idlMcp : (bL.mem y (wa p.idl 3440#u64)).val < 256
  dScs : p.sc.val + 128 ≤ p.rsc.val ∨ p.rsc.val + 128 ≤ p.sc.val
  scAl : p.sc.val % 8 = 0
  rscAl : p.rsc.val % 8 = 0
  sc0 : p.sc ≠ 0#u64
  rsc0 : p.rsc ≠ 0#u64
  cnAl : p.cn.val % 8 = 0
  cn0 : 0 < p.cn.val
  /-- the kernel-state block base is word-aligned (`ksb` is unchanged along the line; `DOMAIN_TIME`, `CUR_DOMAIN` are `ksb + 16`, `ksb + 8`) -/
  ksbAl : (bL.ksb y).val % 8 = 0

/-- **The words and facts that step 3 (the Retype of the new TCB `t`) creates**: the new part. -/
structure MainNew (H : Heap) (p : MainP) (y : BS) : Prop where
  slNew : capA bst y (mainSlot p.cn 1001#u64) = .Thread p.t
  -- the new TCB
  tSlot0 : bL.mem y (slotIdx p.t 0#u64) = p.vS0a ∧ bL.mem y (wa (slotIdx p.t 0#u64) 8#u64) = p.vS0b
  tSlot1 : bL.mem y (slotIdx p.t 1#u64) = p.vS1a ∧ bL.mem y (wa (slotIdx p.t 1#u64) 8#u64) = p.vS1b
  tSlot2 : bL.mem y (slotIdx p.t 2#u64) = 0#u64 ∧ bL.mem y (wa (slotIdx p.t 2#u64) 8#u64) = 0#u64
  tSlot3 : bL.mem y (slotIdx p.t 3#u64) = 0#u64 ∧ bL.mem y (wa (slotIdx p.t 3#u64) 8#u64) = 0#u64
  tState : bL.mem y (stA p.t) = p.vState
  tMcp : bL.mem y (wa p.t 3440#u64) = p.vMcp
  tSc : bL.mem y (scA p.t) = p.vSc
  tYield : bL.mem y (yieldA p.t) = 0#u64
  /-- `FLAGS` of the new TCB (step 7's `RunCtx0.flags`) -/
  tFlags : bL.mem y (wa p.t 3456#u64) = 0#u64
  tAff : bL.mem y (affA p.t) = bL.cpu y
  tInq : bL.mem y (inqA p.t) = p.vInq
  tRunVcpu : bL.mem y (wa p.t 3664#u64) = 0#u64
  tVcpu : vcpu.bound bst y p.t = ok 0#u64
  tDom : bL.mem y (domA p.t) = p.dom
  -- the heap
  tIn : p.t ∈ H.tcbs
  tcbs : ∀ u ∈ H.tcbs, u = p.idl ∨ u = p.r ∨ u = p.t
  -- layout
  dRsc : MainDisj bst y p.r p.t p.rsc p.cn
  dSc : MainDisj bst y p.r p.t p.sc p.cn
  dIdlR : IdlDisj bst y p.idl p.r p.t p.rsc p.cn
  dIdlS : IdlDisj bst y p.idl p.r p.t p.sc p.cn
  /-- the pinned kernel-state words are outside every region a retype writes (`dpA` of each TCB, the new window, the root CNode) -/
  ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
  ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn

/-- **The facts steps 4 to 7 read**, at the exit of step 3 (module docstring): `MainInv` = the old part and the new part. -/
structure MainInv (H : Heap) (p : MainP) (y : BS) : Prop extends MainOld H p y, MainNew H p y

/-- **The values of the changing words at the exit of step 3** (the `MainP` fields `vMcp … vQ255`). `vNxCn`, `vNxVs` are the *raw* words of the CDT successor fields of root slots 2 and 3 (they carry the MDB flag bits: `bwv (3 * P48b + RTb % P48b)` on the boot state); the successors they encode are `sxF vNxCn = r` and `sxF vNxVs = r + 32` (`BootMdb1.sx_rt0w`, `sx_rt1w`). Every other changing word is stored raw and equal to its parameter. -/
def MainP.AtExit3 (p : MainP) : Prop :=
  p.vMcp = 0#u64 ∧ p.vSc = 0#u64 ∧ p.vScTcb = 0#u64 ∧ p.vS0a = 0#u64 ∧ p.vS0b = 0#u64 ∧ p.vS1a = 0#u64 ∧ p.vS1b = 0#u64 ∧
    sxF p.vNxCn = p.r ∧ sxF p.vNxVs = wa p.r 32#u64 ∧ p.vState = sched.TS_INACTIVE ∧ p.vInq = 0#u64 ∧ p.vQ255 = 0#u64

/-- **The end of the main line**: the new thread is the current one and runs. -/
def MainEnd (t : U64) (y : BS) : Prop := bL.curW y = t ∧ bL.mem y (stA t) = sched.TS_RUNNING

end Fl4ProofsA64.P3
