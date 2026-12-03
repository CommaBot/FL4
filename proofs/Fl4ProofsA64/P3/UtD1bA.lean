/-
P3 (aarch64, A64-P3 Untyped, record edit D1b): **the shapes of the three clauses the merge line adds to the record**,
and that the VSpace ones give the reset's `hvs`.

Architect ruling: `hvs` is met by narrowing the P3 record's VSpace typing to the reachable tables. A deleted pool's or
an unreachable root's stale entry may name a page that has since been reused, so the full `VsTy` over `Tb` cannot be
kept across a retype. Merged P1 / P2 definitions are unchanged.

* `EntryInvA3`: `P2.S1b.EntryInvA` with `vs` narrowed to `VsTyR` over the installed pools (`PoolSet`) and no
  unconditional high roots (`S1aR2Core.stage1`'s shape).
* `UtVsOkA`: the installed pools' and reachable tables' words, and the ASID table's, are placed (A64 P1's `VrOK`).
* `utHvs_ofA`: with `UtVsOkA`, no such word is a word of a slot of `OS` (the reset's `hvs`).
* `utVsTyR_keepA`: so the narrowed typing is kept by writes into slots (and by zeroing or keeping).
* `UtBufAlA`: `hsal`. The third clause is `UtZombieA` (`P3/UtSysPlaceA`).

No named premise. Definitions and lemmas only; nothing here edits the record.
-/
import Fl4ProofsA64.P3.UtSysPlaceA
import Fl4ProofsA64.P1.QueueReach
import Fl4ProofsA64.P1.QueueVsWs
import Fl4ProofsA64.P1.S1aNonUser
import Fl4ProofsA64.P2.S1bLay

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **`EntryInvA` with the narrowed VSpace typing** (module docstring). -/
structure EntryInvA3 (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop where
  heap : HeapOK H
  bxi : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  os : OSOK H.tcbs H.omega H.frame OS
  user : Fl4ProofsA64.P1.UserOK st H.tcbs Cs H.omega H U s
  vs : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s
  ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64

/-- The installed pools and the tables reachable from them. -/
def utVsPtA (Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Set U64 :=
  PoolSet st Pp s ∪ VsRt st (PoolSet st Pp s) ∅ Tb Lv s

/-- **The reachable VSpace words are placed** (module docstring). -/
def UtVsOkA (H : Heap) (OS V Pp Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop :=
  VrOK H.omega H.frame H.scs H.scBits OS V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s)

/-- **`hsal`** (module docstring). -/
def UtBufAlA (T : Set U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ T, ∀ y, σ.kheap (specPtr t) = some (.tcb y) → y.tcbIpcBuffer.toNat % 1024 = 0

variable {st}
variable {H : Heap} {OS V Pp Tb : Set U64} {Lv : U64 → Nat} {s s' : S}

/-- **`hvs`** from the placement clause. -/
theorem utHvs_ofA (h : UtVsOkA st H OS V Pp Tb Lv s) {x : U64} (hx : x ∈ OS) (hfit : x.val + 32 ≤ 2 ^ 64) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ x ∧ b ≠ wa x 8#u64 := by
  intro b hb
  have e8 : (wa x 8#u64).val = x.val + 8 := by
    rw [wa_valP, show (8#u64 : U64).val = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h.al b hb, fun e => h.os b hb ?_, fun e => h.os b hb ?_⟩
  · exact ⟨x, hx, by rw [e], by rw [e]; omega⟩
  · exact ⟨x, hx, by rw [e, e8]; omega, by rw [e, e8]; omega⟩

/-- **The narrowed typing is kept** by a step that keeps or zeroes every reachable VSpace word and keeps the ASID
table. -/
theorem utVsTyR_keepA (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (hk : L.ksb s' = L.ksb s)
    (k : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s s') (hps : PoolSet st Pp s' = PoolSet st Pp s) :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := by
  rw [hk, hps]
  have hP : PoolSet st Pp s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_left
  have hT : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_right
  exact (h.sub.keepZ hP hT k).toRsub VsRt_sub (hr_rt (Set.empty_subset _))

end

end Fl4ProofsA64.P3
