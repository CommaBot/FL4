-- GENERATED from Fl4Proofs/P2/InvVs.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 14): a stale mapped frame cap's `unmap_page` writes nothing

`InvMapJ` (gen 13) is false at P3 states: deleting a VSpace root clears the ASID pool entry while mapped frame caps
keep their `mapped` / `asid` / `vaddr` fields (l4v's stale mapped caps), so `small_page_entry` can be `none` for a
mapped frame with a non-zero ASID. `plan_with` then takes no PTE lock, and the decode's `finalise_cap` runs
`unmap_page`, which re-walks the same ASID table / page tables. This module shows that this re-walk finds nothing
and writes nothing, given that the walk reads only gate-owned kernel words (`VsW`), unchanged between the plan and
the decode:

* `VsW K a` (aligned, `region K a = .none`, not a user word); `VsW.ioRS` (such a word is in `IoRS`), `IoPre.vs_notPreW`,
  `IoPre.vs_notIoTW` (the prefix and the caller's register / `STATE` writes miss it);
* `rdG`, `readT`: a read the store guarded to `V` answered is answered alike by any store agreeing on `V`;
* transfer of the walk from `guard st V W` at `s` to any `m'` at `x'` agreeing on `V`: `obj.ks_get.trV`,
  `vspace.asid_table.trV`, `vspace.find_asid.trV`, `vspace.find_vspace_for_asid.trV`, `vspace.entry.trV`,
  `vspace.lookup_pdpt_slot.trV`, `vspace.lookup_pd_slot.trV`, `vspace.lookup_pt_slot.trV`;
* [J] `VsRd` (the walk at `s` reads only `VsW` words: it runs alike on `guard st (VsW K) ⊥`), [J] **`InvVsJ`** (for a
  mapped small RAM frame cap with a non-zero ASID in a capability slot: `vaddr ≤ USER_TOP`, `small_page_entry` is not
  `some 0`, and `VsRd`) — replaces `InvMapJ`;
* **`unmap_nop`**: from `small_page_entry st s asid va = ok none`, `va ≤ USER_TOP` and `VsRd`, `unmap_page` on any
  store agreeing with `st` at `s` on `VsW` words returns its state and arch state unchanged;
* `FrNo m ar x mp asid va fp` (the frame finalisation makes no access: unmapped, ASID 0, or `unmap_page` a no-op).

No existing statement changes.

AArch64 copy (P2-A64I gen 3, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` marks a declaration left out (the chain-state
members); the prefix writes `NEXT_IP - 4`; other deltas are marked `-- a64:`.
The AArch64 walk (`unmap_root`, `lookup_pt_slot_loop`) is `P2/InvVsW.lean`'s.
-/
import Fl4ProofsA64.P2.InvAcc
import Fl4ProofsA64.P2.FootTimerDecPre  -- a64: `tr_bind` (x86_64 via AccessCSpace)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField)

section vs
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A gate-owned kernel word outside every typed region: what the ASID / page-table walk reads. -/
def VsW (K : KLayout) (a : U64) : Prop := Aligned a ∧ region K a = .none ∧ a ∉ K.user

variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
variable {Locks : S → U64 → Prop}

theorem VsW.ioRS {a : U64} (h : VsW K a) : IoRS (st := st) K Locks s a :=
  ⟨h.1, h.2.2, Or.inr (own_none h.2.1)⟩

theorem IoPre.vs_notPreW (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {a : U64} (h : VsW K a) :
    ¬ PreW (L := L) s (L.curW s) a := by
  rintro (⟨k, hk, e⟩ | e | e)
  · have ht := P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)
    unfold fld at ht
    rw [← e, h.2.1] at ht
    cases ht
  · have hn := P.lay.node _ _ (P.inNode layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]))
    have hn' : region K a = OwnMap.Region.node (L.cpu s) := by rw [e]; exact hn
    rw [h.2.1] at hn'; cases hn'
  · have hn := P.lay.node _ _ (P.inNode layout.node.CONSUMED (by simp [layout.node.CONSUMED]))
    have hn' : region K a = OwnMap.Region.node (L.cpu s) := by rw [e]; exact hn
    rw [h.2.1] at hn'; cases hn'

theorem IoPre.vs_notIoTW (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {a : U64} (h : VsW K a) :
    ¬ IoTW (L.curW s) a := by
  rintro (⟨r, hr, e⟩ | e)
  · obtain ⟨k, hk, ek⟩ := regA_eq P.tA hr
    have ht := P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)
    unfold fld at ht
    rw [← ek, ← e, h.2.1] at ht
    cases ht
  · have ht := P.lay.tcbw _ (P.hT _ P.cT) layout.tcb.STATE (by rw [st_val]; omega) (by rw [st_val]; omega)
    unfold fld at ht
    have ht' : region K a = OwnMap.Region.tcb (L.curW s) := by rw [e]; exact ht
    rw [h.2.1] at ht'; cases ht'

end vs

section tr
variable {S : Type} {st : machine.Store S} {V W : U64 → Prop} {m' : machine.Store S} {x' s : S}

theorem rdG {a v : U64} (h : (PathObl.guard st V W).read s a = ok v) : V a ∧ st.read s a = ok v := by
  by_cases hV : V a
  · exact ⟨hV, by rw [guard_read hV] at h; exact h⟩
  · exfalso
    have e : (PathObl.guard st V W).read s a = fail .panic := by
      simp only [PathObl.guard, hV, ↓reduceIte]
    rw [e] at h
    simp at h

variable (hr : ∀ a, V a → m'.read x' a = st.read s a) (hk : m'.ks_base x' = st.ks_base s)
include hr

theorem readT {a v : U64} (h : (PathObl.guard st V W).read s a = ok v) : m'.read x' a = ok v := by
  obtain ⟨hV, e⟩ := rdG h
  rw [hr a hV, e]

-- a64: not ported vspace.entry.trV

include hk

theorem obj.ks_get.trV {o r : U64} (h : obj.ks_get (PathObl.guard st V W) s o = ok r) : obj.ks_get m' x' o = ok r := by
  unfold obj.ks_get at h ⊢
  revert h
  refine tr_bind (fun v hv _ => by rw [hk]; exact hv) (fun v _ => ?_)
  simp only [lift, bind_ok]
  exact readT hr

-- a64: not ported vspace.asid_table.trV

-- a64: not ported vspace.find_asid.trV

-- a64: not ported vspace.find_vspace_for_asid.trV

-- a64: not ported vspace.lookup_pdpt_slot.trV

-- a64: not ported vspace.lookup_pd_slot.trV

-- a64: not ported vspace.lookup_pt_slot.trV

end tr

section nop
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported VsRd

-- a64: not ported InvVsJ

/-- The frame finalisation makes no access: the cap is unmapped, has ASID 0, or its `unmap_page` is a no-op. -/
def FrNo (m : machine.Store S) {A : Type} (ar : machine.Arch A) (x : S) (mp : Bool) (asid va fp : U64) : Prop :=
  mp = false ∨ asid = 0#u64 ∨ ∀ a : A, vspace.unmap_page m ar x a .Small asid va fp = ok (x, a)

-- a64: not ported unmap_nop

-- a64: not ported frNo_of

end nop

end Fl4ProofsA64.P2.PathObl
