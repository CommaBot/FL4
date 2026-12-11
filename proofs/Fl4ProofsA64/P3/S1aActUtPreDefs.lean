import Fl4ProofsA64.P3.S1aCfgSys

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

/-- **The Retype-of-a-Thread message and its two capabilities at `s`**: the invoked cptr `53` names the source Untyped slot `s53 = cn + 32·53`; the extra cap's cptr (buffer word `122`) is `2`, naming the root CNode cap `sa = cn + 32·2`;
`MSG_INFO = 4230` (label `UntypedRetype = 1`, one extra cap, length `6`); the arguments `X2 = 1` (the TCB type), `X3 = X4 = X5 = 0` (size bits, node index, node depth), buffer words `5 = 1001` (destination offset) and `6 = 1` (window). -/
structure TcbMsg (s : BS) (c cn ib UT nfi : U64) : Prop where
  cptr : bL.mem s (regWA c layout.reg.CAP) = 53#u64
  info : bL.mem s (regWA c layout.reg.MSG_INFO) = 4230#u64
  x2 : bL.mem s (regWA c layout.reg.X2) = 1#u64
  x3 : bL.mem s (regWA c layout.reg.X3) = 0#u64
  x4 : bL.mem s (regWA c layout.reg.X4) = 0#u64
  x5 : bL.mem s (regWA c layout.reg.X5) = 0#u64
  ibne : ib ≠ 0#u64
  w5 : bL.mem s (bufWA ib 5#u64) = 1001#u64
  w6 : bL.mem s (bufWA ib 6#u64) = 1#u64
  w122 : bL.mem s (bufWA ib 122#u64) = 2#u64
  capUT : capA bst s (wa cn (core.num.U64.wrapping_mul 53#u64 32#u64)) = .Untyped UT 20#u64 nfi false
  capCN : capA bst s (wa cn (core.num.U64.wrapping_mul 2#u64 32#u64)) = .CNode cn 13#u64 51#u64 0#u64

/-- **The target of the Retype of a Thread**: the source slot has a CDT child (so the decode does not reset), the object is the aligned window `[t, t + 2^12)` inside the free part of the source (`lo`: `t` is not below the free index, i.e. the alignment did not wrap), and the destination slot `1001` is empty. -/
structure TcbTgt (s : BS) (cn UT nfi t : U64) : Prop where
  child : ∀ v, cdt.ensure_no_children bst s (wa cn (core.num.U64.wrapping_mul 53#u64 32#u64)) ≠ ok (core.result.Result.Ok v)
  align : untyped.align_up (wa UT nfi) 12#u64 = ok t
  lo : UT.val + nfi.val ≤ t.val
  fits : t.val + 2 ^ 12 ≤ UT.val + 2 ^ 20
  dest : capA bst s (wa cn (core.num.U64.wrapping_mul 1001#u64 32#u64)) = .Null

/-- **The root thread's SchedContext at the entry of the Retype of a Thread** (what `finish` needs after the Retype): `CONSUMED = 0`, the SC is non-null and active (`rmax ≠ 0`), and its `max` word is aligned and is not the thread's `STATE` word. The step's caller (S4's `MainInv`) supplies them: after step 1 the new SC is not the root's; the root SC's words are the boot ones. -/
structure TcbSc (s : BS) (c sc : U64) : Prop where
  cons : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64
  sc0 : sc ≠ 0#u64
  rm : bL.rmax s sc ≠ 0#u64
  amax : Aligned (maxA sc)
  nmax : maxA sc ≠ stA c

end

end Fl4ProofsA64.P3
