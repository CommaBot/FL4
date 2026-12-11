import Fl4ProofsA64.P3.S1aActUtPreDefs

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the geometry of the Retype of a Thread** (`TcbGeom`; definition only).

The address facts that make the Retype's word-level footprint (`RFw'` at the new TCB `t`) miss the words the run context reads (`RcFoot c`, `maxA sc`, the node's `CONSUMED` word): the regions are pairwise disjoint. On the main line they are `mainDisj_w1` / `Slots3` (`S1aMainWit`) moved along `rcPre` by `MainDisj.node_congr`.
`TcbGeom s H c sc cn t nx`, at the state `s` (the entry state `rcPre s c`), the heap `H` of the entry (without `t`), the current thread `c`, its SC `sc`, the root CNode `cn`, the new TCB `t` and `nx`, the old CDT successor of the source slot:
* `c`, `t` are TCB addresses (4 KiB, aligned), `[c, c+4096)` and `[t, t+4096)` are disjoint; the root CNode `[cn, cn+2^18)` fits, is 8-aligned and misses `c`'s and `t`'s windows and `sc`'s 128 bytes; `[sc, sc+128)` fits, is 8-aligned and misses `t`;
* the node block (the `4288` bytes at `nodeAt s (cpu s) 0`) misses `c`, `t`, `sc` and the root CNode, `cpu s = 0`, and the node's words at distinct offsets are distinct;
* every TCB of `H` is a `TcbAddr`, off `sc` and off the node block;
* `nx` is `0`, a root-CNode slot, or one of the first seven slots of a TCB of `H`.
Premises: none (a definition). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-- **The geometry of the Retype of a Thread** (module docstring). -/
structure TcbGeom (s : BS) (H : Heap) (c sc cn t nx : U64) : Prop where
  tc : TcbAddr c
  tt : TcbAddr t
  tct : t.val + 4096 ≤ c.val ∨ c.val + 4096 ≤ t.val
  cnFit : cn.val + 2 ^ 18 ≤ 2 ^ 64
  cnAl : cn.val % 8 = 0
  cnc : cn.val + 2 ^ 18 ≤ c.val ∨ c.val + 4096 ≤ cn.val
  cnt : cn.val + 2 ^ 18 ≤ t.val ∨ t.val + 4096 ≤ cn.val
  cnsc : cn.val + 2 ^ 18 ≤ sc.val ∨ sc.val + 128 ≤ cn.val
  scFit : sc.val + 128 ≤ 2 ^ 64
  scAl : sc.val % 8 = 0
  sct : sc.val + 128 ≤ t.val ∨ t.val + 4096 ≤ sc.val
  cpu0 : bL.cpu s = 0#u64
  nc : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < c.val ∨ c.val + 4096 ≤ (bL.nodeAt s (bL.cpu s) o).val
  nt : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < t.val ∨ t.val + 4096 ≤ (bL.nodeAt s (bL.cpu s) o).val
  nsc : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < sc.val ∨ sc.val + 128 ≤ (bL.nodeAt s (bL.cpu s) o).val
  ncn : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val < cn.val ∨ cn.val + 2 ^ 18 ≤ (bL.nodeAt s (bL.cpu s) o).val
  ninj : ∀ o o' : U64, o.val < 4288 → o'.val < 4288 → o ≠ o' → bL.nodeAt s (bL.cpu s) o ≠ bL.nodeAt s (bL.cpu s) o'
  tcbs : ∀ u : U64, H u = some .tcb → TcbAddr u
  tcbSc : ∀ u : U64, H u = some .tcb → u.val + 4096 ≤ sc.val ∨ sc.val + 128 ≤ u.val
  tcbN : ∀ u : U64, H u = some .tcb → ∀ o : U64, o.val < 4288 →
    (bL.nodeAt s (bL.cpu s) o).val < u.val ∨ u.val + 4096 ≤ (bL.nodeAt s (bL.cpu s) o).val
  nxOk : nx = 0#u64 ∨ (cn.val ≤ nx.val ∧ nx.val + 32 ≤ cn.val + 2 ^ 18) ∨
    ∃ (u : U64) (i : Nat), H u = some .tcb ∧ i < 7 ∧ nx.val = u.val + 32 * i

end

end Fl4ProofsA64.P3
