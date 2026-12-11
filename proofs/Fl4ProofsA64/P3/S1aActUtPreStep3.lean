import Fl4ProofsA64.P3.S1aActUtPreDefs
import Fl4ProofsA64.P1.S1aActCloseK
import Fl4ProofsA64.P1.S1aActUtDecFr0
import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P3.S1aBudArch
import Fl4ProofsA64.P3.S1aActUtPreGeom

/-!
P3 (aarch64, W36 slot 1): **the definitions of main-line step 3, the Retype of a Thread (TCB) into root slot `1001`**: the `Post_3` bundle `Post3`, the write set `W3` and the conclusion `Step3Post`. The statement of the leaf is `Step3StmtG` (`S1aActUtStep3`).

* `W3 s c cn UT t H`: the restart's words (`STATE` of the invoking thread, `SCHED_ACTION`), the creation's word-level footprint `RFw'` (source slot `cn + 32·53`, its old successor, the destination slot `cn + 32·1001`, the object window `[t, t + 2^12)`, the debug chain words), the prefix's `FAULT_IP` register word and `finish`'s five scheduler words (`SchedResW`).
* `Post3 … y`: slot `1001` holds `Thread t`; `g'.H` is `g.H` plus the TCB `t`; `g'.OS` contains slot `1001`; `t` is a TCB address inside the Untyped (`UT + nfi ≤ t`, `t + 2^12 ≤ UT + 2^20`); the new TCB's window words (`WinT`) and zero words (`TcbInit0`) at `y`; its `domain` word is the `CUR_DOMAIN` word (`t + 3432`); slot `53` is `Untyped UT 20 (t + 2^12 - UT) false`; `SysPlace` over `g'` at `y` (`Send`); `ksb` / `cpu` unchanged.

Premises: none (definitions only). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The words step 3 may write** (module docstring): no existential, a function of the entry state `s`, the invoking thread `c`, the CNode `cn`, the Untyped `UT`, the new TCB `t` and the heap `H`. -/
def W3 (s : BS) (c cn t : U64) (cf : Tcb3Cfg) (H : Heap) (b : U64) : Prop :=
  b = stA c ∨ b = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.SCHED_ACTION ∨ b = Endp.regA c layout.reg.FAULT_IP ∨
  SchedResW (rcPre s c) b ∨
  RFw' bst H (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (WKA 1#u64) (tcbSrc cn cf)
    (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) t 12#u64 (djA cn cf.d) 1 b

/-- **The facts about the exit state of step 3** (module docstring). -/
structure Post3 (g g' : S1aG BS) (s y : BS) (extra : Aeneas.Std.Array obj.Slot 3#usize) (c cn UT nfi t : U64) (cf : Tcb3Cfg) : Prop where
  cap : capA bst y (tcbDst cn cf) = .Thread t
  heap : g'.H t = some .tcb ∧ g'.H.tcbs = insert t g.H.tcbs ∧ (∀ x, x ≠ t → g'.H x = g.H x)
  os : tcbDst cn cf ∈ g'.OS
  addr : TcbAddr t ∧ UT.val + nfi.val ≤ t.val ∧ t.val + 2 ^ 12 ≤ UT.val + 2 ^ cf.sb.val
  win : WinT bst y t 12#u64 1
  zero : TcbInit0 bst y t
  dom : bL.mem y (wa t 3432#u64) = bL.mem y (wa (bL.ksb y) 8#u64)
  src : capA bst y (tcbSrc cn cf) = .Untyped UT cf.sb (core.num.U64.wrapping_sub (wa t 4096#u64) UT) false
  place : SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y extra (tcbSrc cn cf)
  keep : bL.ksb y = bL.ksb s ∧ bL.cpu y = bL.cpu s
  /-- the source slot's old CDT successor (the entry's), if nonzero, is a slot of `g.OS` -/
  nxOS : nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf) ≠ 0#u64 →
    nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf) ∈ g.OS

/-- **The conclusion of step 3** (the witnesses `g'`, `y`, `a'` are parameters): one entry of the run relation from `g` to `g'`, the call returning `y`, the write set `W3`, `RunCtx` over the grown set of TCBs and `Post3`. -/
def Step3Post (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) (g g' : S1aG BS)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot c sc cn ib UT nfi t : U64) (cf : Tcb3Cfg) (s y : BS) (a a' : WA) : Prop :=
  S1aStepG bst AR1 Kt Re KLv n ia ie K extra slot g s g' y ∧
  syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
  WritesIn bst (rcPre s c) y (W3 s c cn t cf g.H) ∧ RunCtx bst g'.H.tcbs c sc cn ib y ∧
  Post3 g g' s y extra c cn UT nfi t cf

end

end Fl4ProofsA64.P3
