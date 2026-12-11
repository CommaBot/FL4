import Fl4ProofsA64.P3.S1aActUtPreDefs
import Fl4ProofsA64.P1.S1aActCloseK
import Fl4ProofsA64.P1.S1aActUtDecFr0
import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P3.S1aBudArch
import Fl4ProofsA64.P3.S1aActUtPreGeom

/-!
P3 (aarch64, W36 slot 1): **the statement of main-line step 3, the Retype of a Thread (TCB) into root slot `1001`** (`Step3Stmt`; the `Post_3` bundle `Post3`, the write set `W3`).

`Step3Stmt` is the *form* of the step-3 leaf (S4's assembly interface `w36-assembly-iface.md` §1), as a `Prop`: at a `RunCtx` state `s` (the state after the user step) whose chain is an entry state of `g` (`S1aEntryState`), with the message and target facts `TcbMsg` / `TcbTgt`, the arch clock and the budget words,
the entry is one step of the run relation that **may change the quantities** (`S1aStepG … g s g' y`), the call returns `y`, the words it writes lie in the explicit set `W3` (no existential), `RunCtx` holds at `y` over the grown set of TCBs, and `Post3` holds.

* `W3 s c cn UT t H`: the restart's words (`STATE` of the invoking thread, `SCHED_ACTION`), the creation's word-level footprint `RFw'` (source slot `cn + 32·53`, its old successor, the destination slot `cn + 32·1001`, the object window `[t, t + 2^12)`, the debug chain words), the prefix's `FAULT_IP` register word and `finish`'s five scheduler words (`SchedResW`).
* `Post3 … y`: slot `1001` holds `Thread t`; `g'.H` is `g.H` plus the TCB `t`; `g'.OS` contains slot `1001`; `t` is a TCB address inside the Untyped (`UT + nfi ≤ t`, `t + 2^12 ≤ UT + 2^20`); the new TCB's window words (`WinT`) and zero words (`TcbInit0`) at `y`; its `domain` word is the `CUR_DOMAIN` word (`t + 3432`); slot `53` is `Untyped UT 20 (t + 2^12 - UT) false`; `SysPlace` over `g'` at `y` (`Send`); `ksb` / `cpu` unchanged.

Premises: none (definitions only; the statement is the leaf's obligation). New file only.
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

/-- **The form of the step-3 leaf** (module docstring; S4's `w36-assembly-iface.md` §1). The budget premises are the unified ones (`BudArchOK`, S1aBudArch): the clock return as antecedent, the head refill's amount, `CONSUMED ≤ amt` and `min_budget ≤ amt − CONSUMED`. -/
def Step3Stmt (Kt : Set U64) (Re KLv : U64 → Nat) (n : U64) (ia ie : Nat) (K : capability.Cap → Prop) : Prop :=
  ∀ {cf : Tcb3Cfg} {g : S1aG BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {T : Set U64}
    {c sc cn ib UT nfi t hi amt : U64} {s : BS} {a : WA},
    S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n ia ie K g.Ty extra slot s →
    RunCtx bst T c sc cn ib s → T = g.H.tcbs → cn.val + 32 * 8192 ≤ 2 ^ 64 →
    TcbMsg (rcPre s c) c cn ib UT nfi cf → TcbTgt (rcPre s c) cn UT nfi t cf →
    ClockStill (st := bst) AR1 a (rcPre s c) → bL.rhead (rcPre s c) sc = hi →
    bL.mem (rcPre s c) (raA sc hi) = amt →
    BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val) →
    KTab AR1 Kt KLv → CurScRun (rcPre s c) c sc →
    TcbGeom (rcPre s c) g.H c sc cn t (nxA bst (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (tcbSrc cn cf)) →
    extra = rcExtra (tcbExt cn cf) → slot = tcbSrc cn cf →
    bL.mem (rcPre s c) (wa (bL.ksb (rcPre s c)) 8#u64) = 0#u64 →
    ∃ (g' : S1aG BS) (y : BS) (a' : WA),
      Step3Post Kt Re KLv n ia ie K g g' extra slot c sc cn ib UT nfi t cf s y a a'

end

end Fl4ProofsA64.P3
