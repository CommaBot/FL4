import Fl4ProofsA64.P3.S1aMainDisj

/-!
P3 (aarch64, W36 slot 2/4): **`IdlDisj`: the idle TCB's 4 KiB is disjoint from the main line's regions** (S2's statement, copied; same text as `par/w36-s2` `S1aMainIdl`), and **`KsDisj`**: the two kernel-state words the main line pins (`DOMAIN_TIME`, `CUR_DOMAIN`) lie outside the regions a retype writes (`r`, `t`, `idl`, root CNode).
`RFw'` contains `dpA u` (`u + 3584`) for every TCB `u` of the heap, and the new TCB's window; these give "not written" for every pinned word.
Premises: none (definitions). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

structure IdlDisj (st : machine.Store S) [L : LawfulStore st] (s : S) (idl r t sc cn : U64) : Prop where
  ti : TcbAddr idl
  ir : idl.val + 4096 ≤ r.val ∨ r.val + 4096 ≤ idl.val
  it : idl.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ idl.val
  isc : sc.val + 128 ≤ idl.val ∨ idl.val + 4096 ≤ sc.val
  icn : cn.val + 2 ^ 18 ≤ idl.val ∨ idl.val + 4096 ≤ cn.val
  nI : ∀ o : U64, o.val < 4288 → (L.nodeAt s (L.cpu s) o).val < idl.val ∨ idl.val + 4096 ≤ (L.nodeAt s (L.cpu s) o).val

theorem IdlDisj.node_congr {s s' : S} {idl r t sc cn : U64} (M : IdlDisj st s idl r t sc cn) (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s) : IdlDisj st s' idl r t sc cn :=
  { M with nI := fun o ho => by rw [hc, nodeAt_of_ksb hk]; exact M.nI o ho }

/-- A word `k` lies outside `[u, u + 4096)` for `u ∈ {r, t, idl}` and outside the root CNode. -/
structure KsDisj (k idl r t cn : U64) : Prop where
  kr : k.val < r.val ∨ r.val + 4096 ≤ k.val
  kt : k.val < t.val ∨ t.val + 4096 ≤ k.val
  ki : k.val < idl.val ∨ idl.val + 4096 ≤ k.val
  kc : k.val < cn.val ∨ cn.val + 2 ^ 18 ≤ k.val

end

end Fl4ProofsA64.P3
