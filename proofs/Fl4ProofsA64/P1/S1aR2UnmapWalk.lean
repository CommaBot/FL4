/-
P1 (aarch64): exact executable steps of the PageTable Unmap walks.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}

/-- A non-leaf Stage-1 descriptor with both type bits set is followed. -/
theorem vspace.is_table.ofTag {word shift : U64} (level : 12 < shift.val)
    (tag : word &&& 3#u64 = 3#u64) : vspace.is_table word shift = ok true := by
  have depth : shift > vspace.PAGE_BITS := by unfold vspace.PAGE_BITS; exact level
  unfold vspace.is_table
  rw [ite_eq_left depth, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec,
    eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok, show (1#u64 ||| 2#u64) = 3#u64 by decide, tag]
  rfl

/-- A non-leaf Stage-2 descriptor with both type bits set is followed. -/
theorem ept.is_table.ofTag {word shift : U64} (level : 12 < shift.val)
    (tag : word &&& 3#u64 = 3#u64) : ept.is_table word shift = ok true := by
  have depth : shift > ept.PAGE_BITS := by unfold ept.PAGE_BITS; exact level
  unfold ept.is_table
  rw [ite_eq_left depth, eq_of_spec_fd P0.Consts.ept.D_VALID.spec,
    eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok, show (1#u64 ||| 2#u64) = 3#u64 by decide, tag]
  rfl

/-- A Stage-1 Unmap step selects its parent slot or advances one table. -/
theorem vspace.unmap_page_table_loop.routeStep {va ptr table sh level slot nextLevel : U64}
    (live : level < 3#u64) (nonLeaf : 12 < sh.val)
    (entry : vspace.entry_addr table va sh = ok slot)
    (valid : L.mem s slot &&& 3#u64 = 3#u64) (advance : level + 1#u64 = ok nextLevel) :
    let next := wa (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE
    vspace.unmap_page_table_loop st s va ptr table sh level =
      if next = ptr then ok (some slot)
      else vspace.unmap_page_table_loop st s va ptr next (ws sh 9#u64) nextLevel := by
  dsimp only
  let next := wa (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE
  have one : vspace.unmap_page_table_loop.body st s va ptr table sh level =
      if next = ptr then ok (.done (some slot)) else ok (.cont (next, ws sh 9#u64, nextLevel)) := by
    unfold vspace.unmap_page_table_loop.body
    simp only [ite_eq_left live, entry, L.read_eq, vspace.is_table.ofTag nonLeaf valid, lift,
      bind_ok, vspace.table_of, layout.pptr, ite_true, advance]
    by_cases h : next = ptr <;> simp only [next] at h <;> simp [h, next]
  unfold vspace.unmap_page_table_loop
  conv_lhs =>
    rw [loop]
    dsimp only
    rw [one]
  split <;> simp_all only [ite_true, ite_false, bind_ok] <;> rfl

/-- A Stage-2 Unmap step selects its parent slot or advances one table. -/
theorem ept.unmap_table_loop.routeStep {ipa ptr table sh mask rem slot nextRem : U64}
    (live : rem > 0#u64) (nonLeaf : 12 < sh.val)
    (entry : ept.entry_addr table ipa sh mask = ok slot)
    (valid : L.mem s slot &&& 3#u64 = 3#u64) (advance : rem - 1#u64 = ok nextRem) :
    let next := wa (L.mem s slot &&& ept.ADDR_MASK) layout.PPTR_BASE
    ept.unmap_table_loop st s ipa ptr table sh mask rem =
      if next = ptr then ok (some slot)
      else ept.unmap_table_loop st s ipa ptr next (ws sh 9#u64) 511#u64 nextRem := by
  dsimp only
  let next := wa (L.mem s slot &&& ept.ADDR_MASK) layout.PPTR_BASE
  have one : ept.unmap_table_loop.body st s ipa ptr table sh mask rem =
      if next = ptr then ok (.done (some slot)) else ok (.cont (next, ws sh 9#u64, 511#u64, nextRem)) := by
    unfold ept.unmap_table_loop.body
    simp only [ite_eq_left live, entry, L.read_eq, ept.is_table.ofTag nonLeaf valid, lift,
      bind_ok, ept.table_of, layout.pptr, ite_true, advance]
    by_cases h : next = ptr <;> simp only [next] at h <;> simp [h, next]
  unfold ept.unmap_table_loop
  conv_lhs =>
    rw [loop]
    dsimp only
    rw [one]
  split <;> simp_all only [ite_true, ite_false, bind_ok] <;> rfl

end Fl4ProofsA64.P1.W7.R.ST
