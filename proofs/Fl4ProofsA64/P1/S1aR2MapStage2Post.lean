/-
P1 (aarch64): exact historical state for a Stage-2 table map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapStage2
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
      ∃ lu : ept.S2Slot, ∃ scale word : U64,
        S1aSlotAt st Pp hPl.ipa s 1#u64 asid (s1aCapAddress 1#u64 hPl.ipa ipa) lu.shift.val lu.slot ∧
        lu.shift ≠ ept.PAGE_BITS ∧ (word &&& 3#u64) = 3#u64 ∧ DescTo word ptr ∧
        let mapped := capability.Cap.PageTable ptr true asid (ipa &&& ~~~(core.num.U64.wrapping_sub scale 1#u64))
        S1aMapWrite st OS Pt s out slot lu.slot word
          (CapRt.decodeF (CapRt.encodeF mapped).1 (CapRt.encodeF mapped).2) ⦄ := by
  unfold ept.map_table
  rw [hPl.ipa_eq a, bind_ok]
  refine WP.spec_bind (P0.ept.ipa_limit.p0 _) fun _ _ => ?_
  refine spec_ite (fun _ => by simp only [error.invalid_arg, bind_ok]; exact (WP.spec_ok _).2 (Or.inl rfl))
    (fun _ => ?_)
  refine WP.spec_bind (ept.lookup_slot.exactPath root ipa route) fun lu found => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun nonLeaf => ?_)
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun _ _ => ?_
  refine WP.spec_bind P0.ept.D_VALID.p0 fun _ _ => ?_
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun _ => ?_)
  refine WP.spec_bind (shl_and63u _) fun scale _ => ?_
  try simp only [lift, bind_ok]
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (sched.set_thread_state.mapCap vr os hx d) fun q hcap => ?_
  refine WP.spec_bind (hcap _ _ rfl) fun m ⟨base, same, written, other⟩ => ?_
  refine WP.spec_bind (paddr_spec ptr) fun pa eq => ?_
  subst pa
  have addr := paddr_ok canonical aligned
  refine WP.spec_bind (s2tab_v _ addr.1 addr.2) fun word ⟨valid, target⟩ => ?_
  obtain ⟨t, b, o, path, width, al, position, _, _⟩ := found.entry
  have address : PtW Pt lu.slot := position ▸ h.pathWord path width al
  have aw := vr.al _ (Or.inl address)
  refine WP.spec_bind (LawfulStore.write_spec m lu.slot word) fun out eq => ?_
  subst out
  exact (WP.spec_ok _).2 (Or.inr ⟨lu, scale, word, found, nonLeaf, valid, descTo_ofE target,
    S1aMapWrite.ofTail vr os hx base same written other address (writesIn_wr aw) (L.mem_wr_same aw)⟩)

end Fl4ProofsA64.P1.W7.R.ST
