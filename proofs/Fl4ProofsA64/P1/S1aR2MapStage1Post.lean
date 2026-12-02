/-
P1 (aarch64): the Stage-1 PageTable Map publication.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapHigh
import Fl4ProofsA64.P1.S1aR2MapReference
import Fl4ProofsA64.P1.S1aR2MapRoots
import Fl4ProofsA64.P1.S1aR2MapStage2Post
import Fl4ProofsA64.P1.S1aR2MapWrite
import Fl4ProofsA64.P1.S1aR2MapNative

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Cs Vc Ub U Ac : Set U64} {Lv Re bits : U64 → Nat}
  {n tag : U64} {s : S} {cap : capability.Cap} {slot ptr : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

private theorem highCanonical (v : U64) (lo : 2 ^ 64 - 2 ^ 47 ≤ v.val) :
    CapRt.Canonical v := by
  apply Or.inr
  have vLt := v.bv.isLt
  have small : (~~~v.bv).toNat < 2 ^ 47 := by
    rw [BitVec.toNat_not]
    change 2 ^ 64 - 1 - v.val < 2 ^ 47
    omega
  intro j hj ge
  have zero := CapRt.high_bits_false small j hj ge
  simpa using zero

/-- A successful table publication uses the aligned base of the chosen user slot. -/
structure S1aTableMap (st : machine.Store S) [L : LawfulStore st]
    (OS Pt Pp : Set U64) (n tag : U64) (s q : S) (slot ptr : U64) : Prop where
  edit : ∃ asid va saved addr word : U64, ∃ level : Nat,
    S1aSlotAt st Pp n s tag asid va.val level addr ∧ 12 < level ∧
    L.mem s addr &&& 1#u64 = 0#u64 ∧
    (word &&& 3#u64) = 3#u64 ∧ DescTo word ptr ∧
    s1aCapAddress tag n saved = va.val / 2 ^ level * 2 ^ level ∧
    S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved)

private theorem mapStage1Cap {asid va shift addr scale : U64}
    (kind : tag = 0#u64 ∨ tag = 2#u64)
    (atSlot : S1aSlotAt st Pp n s tag asid va.val shift.val addr)
    (ptrCanon : CapRt.Canonical ptr) (scaled : scale.val = 2 ^ shift.val) :
    let saved := va &&& ~~~(ws scale 1#u64)
    let mapped := capability.Cap.PageTable ptr true asid saved
    saved.val = va.val / 2 ^ shift.val * 2 ^ shift.val ∧
      CapRt.decodeF (CapRt.encodeF mapped).1 (CapRt.encodeF mapped).2 = mapped := by
  dsimp only
  let saved := va &&& ~~~(ws scale 1#u64)
  have valEq := s1aMapBase va scale atSlot.levels scaled
  obtain ⟨_, _, _, path, _, _, _, base, range⟩ := atSlot.alignedAddress
  have savedAt : saved.val = _ := valEq.trans base
  have canon : CapRt.Canonical saved := by
    rw [← savedAt] at range
    rcases kind with rfl | rfl
    · have low : saved.val < 2 ^ 47 := by
        simp only [s1aUserRange, ite_eq_left rfl, ite_true,
          P0.Consts.fl4_abi.consts.USER_TOP.val_eq] at range
        have pos : 0 < 2 ^ shift.val := by positivity
        rw [savedAt] at range ⊢
        omega
      exact Or.inl (CapRt.high_bits_false low)
    · simp only [s1aUserRange, show (2#u64 : U64) ≠ 0#u64 by decide, ite_false, ite_eq_left rfl,
        ite_true, P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq] at range
      exact highCanonical saved (le_trans (by decide) range.1)
  exact ⟨valEq, CapRt.rt_PageTable ptr true asid saved ⟨ptrCanon, path.asidFits, canon⟩⟩

set_option hygiene false in
/-- Shared publication after a Stage-1 walk has selected its parent slot. -/
local macro "stage1TableTail" "[" stage:term "," stageTag:term "]" : tactic => `(tactic| (
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun old => ?_)
  have invalid : L.mem s lu.slot &&& 1#u64 = 0#u64 := by
    simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using old
  have levels := found.levels
  have shiftLt : lu.shift.val < 64 := by rcases levels with e | e | e | e <;> omega
  have nonSmall : lu.shift.val ≠ 12 := by
    intro small
    apply nonLeaf
    exact UScalar.eq_of_val_eq (small.trans P0.Consts.vspace.PAGE_BITS.val_eq.symm)
  have above : 12 < lu.shift.val := by rcases levels with e | e | e | e <;> omega
  refine WP.spec_bind (shl1_val shiftLt) fun scale scaled => ?_
  obtain ⟨saved, capEq⟩ := mapStage1Cap $stage found ptrCanon scaled
  try simp only [lift, bind_ok]
  refine WP.spec_bind (sched.set_thread_state.mapCap vr os hx d) fun q hcap => ?_
  refine WP.spec_bind (hcap _ _ capEq) fun m ⟨ks, same, written, other⟩ => ?_
  refine WP.spec_bind (paddr_spec ptr) fun pa eq => ?_
  subst pa
  have physical := paddr_ok ptrCanon ptrAligned
  refine WP.spec_bind (s1tab_v _ physical.1 physical.2) fun word ⟨valid, target⟩ => ?_
  obtain ⟨_, _, _, path, width, al, position, _, _⟩ := found.entry
  have address : PtW Pt lu.slot := position ▸ h.pathWord path width al
  have aw := vr.al _ (Or.inl address)
  refine WP.spec_bind (LawfulStore.write_spec m lu.slot word) fun out eq => ?_
  subst out
  have publication : S1aTableMap st OS Pt Pp n $stageTag s (L.wr m lu.slot word) slot ptr :=
    ⟨asid, va, _, lu.slot, word, lu.shift.val, found, above, invalid, valid, descTo_of target,
      by simpa only [s1aCapAddress, ite_eq_right (by decide : $stageTag ≠ 1#u64)] using saved,
      S1aMapWrite.ofTail vr os hx ks same written other address (writesIn_wr aw) (L.mem_wr_same aw)⟩
  first
  | exact (WP.spec_ok _).2 (Or.inr publication)
  | exact (WP.spec_ok _).2 (Or.inr ⟨$stageTag, publication⟩)))

set_option maxHeartbeats 2600000 in
/-- HighVSpace PageTable Map publishes a typed descriptor and the saved private-walk address. -/
theorem vspace.map_high_page_table.exactEffect
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (hx : slot ∈ OS)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (ptrCanon : CapRt.Canonical ptr) (ptrAligned : ptr.val % 4096 = 0)
    {x : U64} (live : x ∈ OS) {vcap : capability.Cap} (rootCap : capA st s x = vcap) (va : U64) :
    vspace.map_high_page_table st s slot ptr vcap va ⦃ r =>
      r.2 = s ∨ S1aTableMap st OS Pt Pp n 2#u64 s r.2 slot ptr ⦄ := by
  unfold vspace.map_high_page_table
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (vspace.check_high_vspace.path h vcap 1#u64) fun r selected => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact (WP.spec_ok _).2 (Or.inl rfl)
  obtain ⟨capEq, route⟩ := selected root asid rfl
  have rootAt := rootCap.trans capEq
  have liveRoot : root ∈ Hr := by rw [h.highRoots]; exact ⟨x, live, true, asid, rootAt⟩
  have header := h.highHeaders x live root true asid rootAt
  rw [← h.highLink root liveRoot] at route
  simp only [irq_branch_ok, bind_ok, lift]
  refine spec_ite (fun _ => by simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 (Or.inl rfl)) (fun lo => ?_)
  refine spec_ite (fun _ => by simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 (Or.inl rfl)) (fun hi => ?_)
  have low : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ va.val := Nat.le_of_not_gt lo
  have high : va.val < fl4_abi.consts.HIGH_VSPACE_TOP.val := Nat.lt_of_not_ge hi
  refine WP.spec_bind (vspace.lookup_pt_slot.highPath root va header route low high) fun lu found => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun nonLeaf => ?_)
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun _ => ?_)
  stage1TableTail [Or.inr rfl, 2#u64]

set_option hygiene false in
local macro "tableMapError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl rfl)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.truncated, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 (Or.inl rfl)))

set_option maxHeartbeats 3600000 in
/-- PageTable Map reports the exact publication for each accepted root kind. -/
theorem vspace.decode_page_table.mapExactEffect {A : Type _} {ar : machine.Arch A}
    {Rp Nt : Set U64} {ad oldVa : U64}
    (hPl : ArchPlat ar) (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr false ad oldVa) extra)
    (ptrCanon : CapRt.Canonical ptr) (ptrAligned : ptr.val % 4096 = 0)
    (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr false ad oldVa) buf extra ⦃ r => r.2.1 = s ∨
        ∃ tag, S1aTableMap st OS Pt Pp hPl.ipa tag s r.2.1 slot ptr ⦄ := by
  have hne : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := lbl_ne_of_val
    (by simp [fl4_abi.label.ARMPageTableMap, fl4_abi.label.ARMPageTableUnmap])
  let n := hPl.ipa
  have os := P.os
  have hx := P.src
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  have hsame : (fl4_abi.label.ARMPageTableMap != fl4_abi.label.ARMPageTableMap) = false := by simp
  simp only [hne, hsame, Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun x read => ?_
  rcases x with _ | x
  · tableMapError
  have live := P.ext x (read x rfl).1 (read x rfl).2
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by tableMapError)
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun va _ => ?_
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun high _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (vspace.map_high_page_table.exactEffect h vr os hx d ptrCanon ptrAligned live rfl va) ?_
    rintro ⟨r, q⟩ (eq | effect)
    · exact (WP.spec_ok _).2 (Or.inl eq)
    · exact (WP.spec_ok _).2 (Or.inr ⟨2#u64, effect⟩)
  refine WP.spec_bind (P0.vspace.is_valid_vtable_root.p0 (capA st s x)) fun valid _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by tableMapError)
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun stage2 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (ept.root.path h _ 1#u64) fun r selected => ?_
    rcases r with ⟨root, asid⟩ | e
    swap
    · tableMapError
    simp only [irq_branch_ok, bind_ok]
    refine WP.spec_mono (ept.map_table.exactEffect hPl h vr os hx d (selected _ rfl) ptrCanon ptrAligned a) ?_
    rintro ⟨r, q, b⟩ (eq | ⟨lu, word, saved, found, nonLeaf, invalid, valid, target, aligned, write⟩)
    · exact Or.inl eq
    have above : 12 < lu.shift.val := by
      have nonSmall : lu.shift.val ≠ 12 := by
        intro small
        apply nonLeaf
        exact UScalar.eq_of_val_eq (small.trans P0.Consts.ept.PAGE_BITS.val_eq.symm)
      rcases found.levels with e | e | e | e <;> omega
    exact Or.inr ⟨1#u64, ⟨asid, va, saved, lu.slot, word, lu.shift.val,
      found, above, invalid, valid, target, aligned, write⟩⟩
  refine spec_ite (fun _ => by tableMapError) (fun bounded => ?_)
  have lower : va.val < 2 ^ 47 := by
    have notAbove : ¬ fl4_abi.consts.USER_TOP.val < va.val := bounded
    rw [P0.Consts.fl4_abi.consts.USER_TOP.val_eq] at notAbove
    omega
  refine WP.spec_bind (vspace.check_vspace.path h _ 1#u64) fun r selected => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · tableMapError
  simp only [irq_branch_ok, bind_ok]
  have route := (selected root asid rfl).2
  refine WP.spec_bind (vspace.lookup_pt_slot.nativePath root va route lower) fun lu found => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun nonLeaf => ?_)
  stage1TableTail [Or.inl rfl, 0#u64]

end Fl4ProofsA64.P1.W7.R.ST
