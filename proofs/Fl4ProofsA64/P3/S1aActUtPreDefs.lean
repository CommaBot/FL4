import Fl4ProofsA64.P3.S1aCfgSys
import Fl4ProofsA64.P1.S1aActUtPlaceN

/-!
P3 (aarch64, W36 slot 1): **the message and target facts of main-line step 3, the Retype of a Thread (TCB) into root slot `1001`** (`TcbMsg`, `TcbTgt`).

Same style as `CfgMsg` / `CfgTgt` (`S1aCfgDisp`): `TcbMsg` lists the words the entry reads (the CAP register, `MSG_INFO`, the four register arguments, the buffer words, the two caps it looks at); `TcbTgt` lists the facts about the source Untyped and the destination
(a source `Untyped UT 20 nfi` with a CDT child, so no reset; slot `1001` empty; the aligned object window `[t, t + 2^12)` inside the free part). No witness literal appears: `UT`, `nfi`, `t`, the root CNode `cn` and the buffer `ib` are parameters.

Premises: none (definitions). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The mainline's slot conventions of the Retype of a Thread**, parameters of the step (nothing mainline-specific is a literal below): the source Untyped's slot index `k` (the invoked cptr), the destination slot index `d` (the Retype's destination offset), the index `x` of the root CNode cap in the extra-cap cptr word, and the size bits `sb` of the source Untyped; all slots lie in the root CNode (`< 2^13`). The ABI constants (the message word encoding, the arguments `X2 = 1` (the TCB type), the buffer word positions `5`, `6`, `122`, the TCB's `12` bits, the root CNode's shape `13`/`51` of `RunCtx`) stay. -/
structure Tcb3Cfg : Type where
  k : U64
  d : U64
  x : U64
  sb : U64
  klt : k.val < 8192
  dlt : d.val + 1 ≤ 8192
  xlt : x.val < 8192

/-- **The slots of the step**: the source Untyped `cn + 32·k`, the destination `cn + 32·d`, the extra cap (the root CNode cap) `cn + 32·x`. -/
abbrev tcbSrc (cn : U64) (cf : Tcb3Cfg) : U64 := wa cn (core.num.U64.wrapping_mul cf.k 32#u64)
abbrev tcbDst (cn : U64) (cf : Tcb3Cfg) : U64 := wa cn (core.num.U64.wrapping_mul cf.d 32#u64)
abbrev tcbExt (cn : U64) (cf : Tcb3Cfg) : U64 := wa cn (core.num.U64.wrapping_mul cf.x 32#u64)

/-- **The Retype message and its two capabilities at `s`**, for type `nt` with size argument `us` (`X2 = nt`, `X3 = us`). -/
structure RtMsg (s : BS) (c cn ib UT nfi nt us : U64) (cf : Tcb3Cfg) : Prop where
  cptr : bL.mem s (regWA c layout.reg.CAP) = cf.k
  info : bL.mem s (regWA c layout.reg.MSG_INFO) = 4230#u64
  x2 : bL.mem s (regWA c layout.reg.X2) = nt
  x3 : bL.mem s (regWA c layout.reg.X3) = us
  x4 : bL.mem s (regWA c layout.reg.X4) = 0#u64
  x5 : bL.mem s (regWA c layout.reg.X5) = 0#u64
  ibne : ib ≠ 0#u64
  w5 : bL.mem s (bufWA ib 5#u64) = cf.d
  w6 : bL.mem s (bufWA ib 6#u64) = 1#u64
  w122 : bL.mem s (bufWA ib 122#u64) = cf.x
  capUT : capA bst s (tcbSrc cn cf) = .Untyped UT cf.sb nfi false
  capCN : capA bst s (tcbExt cn cf) = .CNode cn 13#u64 51#u64 0#u64


/-- **The target of the Retype** of an object of `2^sz` bytes (`TcbTgt` is the `sz = 12` instance). -/
structure RtTgt (s : BS) (cn UT nfi t sz : U64) (cf : Tcb3Cfg) : Prop where
  child : ∀ v, cdt.ensure_no_children bst s (tcbSrc cn cf) ≠ ok (core.result.Result.Ok v)
  align : untyped.align_up (wa UT nfi) sz = ok t
  lo : UT.val + nfi.val ≤ t.val
  fits : t.val + 2 ^ sz.val ≤ UT.val + 2 ^ cf.sb.val
  dest : capA bst s (tcbDst cn cf) = .Null
  win : RtWin UT cf.sb

/-- **The Retype-of-a-Thread message and its two capabilities at `s`**: `RtMsg` with `X2 = 1` (the TCB type) and `X3 = 0` (size argument); `MSG_INFO = 4230` (label `UntypedRetype = 1`, one extra cap, length `6`), `X4 = X5 = 0`, buffer words `5 = cf.d` (destination offset) and `6 = 1` (window), the invoked cptr `cf.k` names the source Untyped slot, the extra cap's cptr (buffer word `122`) is `cf.x`, naming the root CNode cap. -/
abbrev TcbMsg (s : BS) (c cn ib UT nfi : U64) (cf : Tcb3Cfg) : Prop := RtMsg s c cn ib UT nfi 1#u64 0#u64 cf

/-- **The target of the Retype of a Thread**: `RtTgt` of an object of `2^12` bytes (source slot with a CDT child, the aligned window `[t, t + 2^12)` in the free part of the source, empty destination slot, source Untyped in the kernel window). -/
abbrev TcbTgt (s : BS) (cn UT nfi t : U64) (cf : Tcb3Cfg) : Prop := RtTgt s cn UT nfi t 12#u64 cf

end

end Fl4ProofsA64.P3
