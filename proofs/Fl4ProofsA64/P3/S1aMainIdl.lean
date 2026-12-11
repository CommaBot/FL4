import Fl4ProofsA64.P3.S1aMainDisj

/-!
P3 (aarch64, W36 slot 2): **the idle thread's TCB is apart from the main-line regions** (companion of `MainDisj`).

Step 3's retype writes the `dpA` word of every TCB of the heap, the idle thread `idl` included, and the main-line
invariant pins `idl`'s MCP word, so the pins need `idl`'s 4 KiB apart from what the later steps write: the current
thread `r`, the new thread `t`, an SC (`sc`; use one instance for the root SC and one for the new SC), the root CNode
`cn` and the node block; **`KsDisj`** (S4's statement) for the pinned kernel-state words. A separate bundle, so that `MainDisj`'s signature and its users are unchanged.
Premises: none (a definition and its transport). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

/-- **The idle TCB's region** (module docstring). -/
structure IdlDisj {S : Type _} (st : machine.Store S) [L : LawfulStore st] (s : S) (idl r t sc cn : U64) : Prop where
  ti : TcbAddr idl
  ir : idl.val + 4096 ≤ r.val ∨ r.val + 4096 ≤ idl.val
  it : idl.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ idl.val
  isc : sc.val + 128 ≤ idl.val ∨ idl.val + 4096 ≤ sc.val
  icn : cn.val + 2 ^ 18 ≤ idl.val ∨ idl.val + 4096 ≤ cn.val
  nI : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < idl.val ∨ idl.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val

/-- **The regions move with the state only through `ksb` and `cpu`.** -/
theorem IdlDisj.node_congr {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s s' : S} {idl r t sc cn : U64}
    (M : IdlDisj st s idl r t sc cn) (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s) : IdlDisj st s' idl r t sc cn :=
  { M with nI := fun o ho => by rw [hc, nodeAt_of_ksb hk]; exact M.nI o ho }

/-- A word `k` lies outside `[u, u + 4096)` for `u ∈ {r, t, idl}` and outside the root CNode (the two kernel-state words
the main line pins, `DOMAIN_TIME` and `CUR_DOMAIN`, against what step 3's retype writes). -/
structure KsDisj (k idl r t cn : U64) : Prop where
  kr : k.val < r.val ∨ r.val + 4096 ≤ k.val
  kt : k.val < t.val ∨ t.val + 4096 ≤ k.val
  ki : k.val < idl.val ∨ idl.val + 4096 ≤ k.val
  kc : k.val < cn.val ∨ cn.val + 2 ^ 18 ≤ k.val

end Fl4ProofsA64.P3
