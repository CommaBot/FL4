/-
P1 (aarch64): exact historical state for a Stage-2 table map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapReference
import Fl4ProofsA64.P1.S1aR2MapWrite
import Fl4ProofsA64.P1.S1aR2Transport

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Cs Vc Ub U Ac : Set U64} {Lv Re bits : U64 → Nat}
  {s : S} {cap : capability.Cap} {slot ptr root asid ipa : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

set_option maxHeartbeats 3000000 in
/-- Stage-2 PageTable Map returns the selected active slot, the table descriptor,
and the exact cap written after the caller restart. -/
theorem ept.map_table.exactEffect (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (hx : slot ∈ OS)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (route : S1aPath st Pp hPl.ipa s 1#u64 asid (s1aTopShift 1#u64 hPl.ipa) 0 root)
    (canonical : CapRt.Canonical ptr) (aligned : ptr.val % 4096 = 0) (a : A) :
    ept.map_table st ar s a root asid ipa ptr slot ⦃ _ out _ => out = s ∨
      ∃ lu : ept.S2Slot, ∃ word saved : U64,
        S1aSlotAt st Pp hPl.ipa s 1#u64 asid ipa.val lu.shift.val lu.slot ∧
        lu.shift ≠ ept.PAGE_BITS ∧ L.mem s lu.slot &&& 1#u64 = 0#u64 ∧
        (word &&& 3#u64) = 3#u64 ∧ DescTo word ptr ∧
        s1aCapAddress 1#u64 hPl.ipa saved = ipa.val / 2 ^ lu.shift.val * 2 ^ lu.shift.val ∧
        S1aMapWrite st OS Pt s out slot lu.slot word (.PageTable ptr true asid saved) ⦄ := by
  unfold ept.map_table
  rw [hPl.ipa_eq a, bind_ok]
  refine WP.spec_bind (ept.ipa_limit.exact _) fun max limit => ?_
  refine spec_ite (fun _ => by simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 (Or.inl rfl))
    (fun bounded => ?_)
  have ipaLt : ipa.val < 2 ^ s1aIpaWidth hPl.ipa := by
    have below : ¬ max.val < ipa.val := bounded
    omega
  refine WP.spec_bind (ept.lookup_slot.exactPath root ipa route) fun lu found => ?_
  have atIpa : S1aSlotAt st Pp hPl.ipa s 1#u64 asid ipa.val lu.shift.val lu.slot := by
    simpa only [s1aCapAddress, ite_eq_left rfl, ite_true, Nat.mod_eq_of_lt ipaLt] using found
  have levels := atIpa.levels
  have shiftLt : lu.shift.val < 64 := by rcases levels with e | e | e | e <;> omega
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun nonLeaf => ?_)
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.ept.D_VALID.spec, bind_ok]
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun old => ?_)
  have invalid : L.mem s lu.slot &&& 1#u64 = 0#u64 := by
    simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using old
  refine WP.spec_bind (shl1_val shiftLt) fun scale scaled => ?_
  let base := ipa &&& ~~~(core.num.U64.wrapping_sub scale 1#u64)
  have baseValue : base.val = ipa.val / 2 ^ lu.shift.val * 2 ^ lu.shift.val :=
    s1aMapBase ipa scale levels scaled
  have baseBound : base.val < 2 ^ s1aIpaWidth hPl.ipa :=
    lt_of_le_of_lt (baseValue.symm ▸ Nat.div_mul_le_self ipa.val _) ipaLt
  obtain ⟨saved, decode, savedValue⟩ := s1aPageTableEncodeS2 ptr asid base hPl.ipa canonical route.asidFits baseBound
  try simp only [lift, bind_ok]
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (sched.set_thread_state.mapCap vr os hx d) fun q hcap => ?_
  refine WP.spec_bind (hcap _ _ decode) fun m ⟨ks, same, written, other⟩ => ?_
  refine WP.spec_bind (paddr_spec ptr) fun pa eq => ?_
  subst pa
  have addr := paddr_ok canonical aligned
  refine WP.spec_bind (s2tab_v _ addr.1 addr.2) fun word ⟨valid, target⟩ => ?_
  obtain ⟨t, b, o, path, width, al, position, _, _⟩ := found.entry
  have address : PtW Pt lu.slot := position ▸ h.pathWord path width al
  have aw := vr.al _ (Or.inl address)
  refine WP.spec_bind (LawfulStore.write_spec m lu.slot word) fun out eq => ?_
  subst out
  exact (WP.spec_ok _).2 (Or.inr ⟨lu, word, saved, atIpa, nonLeaf, invalid, valid, descTo_ofE target,
    savedValue.trans baseValue, S1aMapWrite.ofTail vr os hx ks same written other address (writesIn_wr aw) (L.mem_wr_same aw)⟩)

end Fl4ProofsA64.P1.W7.R.ST
