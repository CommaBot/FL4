/-
P1 (aarch64): exact Stage-2 Frame Map, including a rights-denied clear.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapWrite
import Fl4ProofsA64.P1.S1aR2MapStage2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub Cs U Ac : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n tag slot : U64} {c : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}

set_option hygiene false in
local macro "exactFrameError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl rfl)
  | (simp only [error.invalid_cap, error.invalid_arg, bind_ok]
     exact (WP.spec_ok _).2 (Or.inl rfl)))

set_option hygiene false in
local macro "exactFrameFinish" : tactic => `(tactic|
  (
    refine WP.spec_bind (ept.lookup_slot.exactStop root ipa path) fun lu ⟨found, stop⟩ => ?_
    refine spec_ite (fun _ => by exactFrameError) (fun wrongSize => ?_)
    have luShift : lu.shift = shift := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using wrongSize
    have atShift : S1aSlotAt st Pp n s 1#u64 asid (s1aCapAddress 1#u64 n ipa) shift.val lu.slot :=
      luShift ▸ found
    have noEdge : 12 < shift.val → L.mem s lu.slot &&& 3#u64 ≠ 3#u64 := luShift ▸ stop
    obtain ⟨_, _, _, walk, width, aligned, position, _, _, _⟩ := atShift.entry
    have inside : PtW Pt lu.slot := position.symm ▸ h.pathWord walk width aligned
    refine WP.spec_bind (P0.vspace.rights_readable.p0 f.rights) fun read _ => ?_
    rw [show layout.paddr f.ptr = ok (ws f.ptr layout.PPTR_BASE) by rfl, bind_ok]
    refine WP.spec_bind (ept.make_s2_leaf.exactLeaf vm read attr canon szLow szHigh (alignment shift size))
      fun word effect => ?_
    rw [cur_thread_ok, bind_ok]
    let mapped := if word = 0#u64 then .Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64
        else capability.Cap.Frame f.ptr f.size f.rights f.is_device true true asid ipa
    have enc : CapRt.EncWf mapped := by
      dsimp only [mapped]
      split
      · exact ⟨canon, right, by decide, by
          exact Or.inl fun j hj _ => by simp⟩
      · exact ⟨canon, right, idBound, ipaFits⟩
    have frame : ∃ sz r m e id va, mapped = .Frame f.ptr sz r f.is_device m e id va := by
      dsimp only [mapped]
      split <;> exact ⟨_, _, _, _, _, _, rfl⟩
    refine WP.spec_bind (sched.set_thread_state.frameMapTail2 vr os member d inside hA a
      root asid ipa f.ptr attr word f.is_device mapped enc frame) fun r write => ?_
    have finish (q : S × A) (hw : S1aMapWrite st OS Pt s q.1 slot lu.slot word mapped) :
        S1aFrameMap st OS Pt Pp n 1#u64 s q.1 slot f := by
      refine ⟨asid, ipa, lu.slot, word, shift, size, atShift, normAl, noEdge, remap, ?_, hw⟩
      exact effect.imp (fun zero => ⟨zero, rfl⟩) id
    by_cases zero : word = 0#u64
    · have cmp : (word != 0#u64) = false := by simp [zero]
      simp only [cmp, Bool.false_eq_true, ↓reduceIte]
      have tail := write
      simp only [mapped, if_pos zero] at tail
      refine WP.spec_bind tail fun m eq => ?_
      refine WP.spec_bind eq ?_
      rintro ⟨q, out⟩ hw
      exact (WP.spec_ok _).2 (Or.inr (finish (q, out) (by simpa only [mapped, if_pos zero] using hw)))
    · have cmp : (word != 0#u64) = true := bne_iff_ne.2 zero
      simp only [cmp, ↓reduceIte]
      have tail := write
      simp only [mapped, if_neg zero] at tail
      refine WP.spec_bind tail fun m eq => ?_
      refine WP.spec_bind eq ?_
      rintro ⟨q, out⟩ hw
      exact (WP.spec_ok _).2 (Or.inr (finish (q, out) (by simpa only [mapped, if_neg zero] using hw)))))

set_option maxHeartbeats 3800000 in
/-- The Stage-2 fresh and remap branches select a leaf slot, retain the exact
cap address and ASID, and report the actual final word and cap. -/
theorem ept.map_frame.exactEffect (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (member : slot ∈ OS) (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (f : vspace.FrameCap) (canon : CapRt.Canonical f.ptr) (right : f.rights.val < 4)
    (alignment : ∀ sh, f.size.bits = ok sh → f.ptr.val % 2 ^ sh.val = 0)
    (saved : f.asid ≠ 0#u64 → f.is_ept = true ∧ f.vaddr.val < 2 ^ 48)
    {root asid : U64} (path : S1aPath st Pp hPl.ipa s 1#u64 asid (s1aTopShift 1#u64 hPl.ipa) 0 root)
    (a : A) (ipa vm attr : U64) :
    ept.map_frame st ar s a root asid ipa vm attr f.ptr f.size f.rights f.is_device f.asid f.vaddr slot ⦃ r =>
      r.2.1 = s ∨ S1aFrameMap st OS Pt Pp hPl.ipa 1#u64 s r.2.1 slot f ⦄ := by
  let n := hPl.ipa
  unfold ept.map_frame
  refine WP.spec_bind (capability.FrameSize.bits.exact f.size) fun shift size => ?_
  have sizes := s1aFrameShift size
  have szLow : 12 ≤ shift.val := by omega
  have szHigh : shift.val ≤ 30 := by omega
  rw [hPl.ipa_eq a, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (s1aFrameScale size) fun scale scaleEq => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by exactFrameError) (fun notMisaligned => ?_)
  have mask : ipa &&& ws scale 1#u64 = 0#u64 := by
    simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using notMisaligned
  have vaAl := s1aFrameVAAligned mask scaleEq
  have normAl := s1aFrameNormalized (va := ipa) (tag := 1#u64) (n := n) szHigh vaAl
  have idBound := path.asidFits
  refine spec_ite (fun nonzero => ?_) (fun zero => ?_)
  · refine spec_ite (fun _ => by exactFrameError) (fun changedAsid => ?_)
    refine spec_ite (fun _ => by exactFrameError) (fun changedVa => ?_)
    have remap : f.asid ≠ 0#u64 → f.is_ept = (1#u64 == 1#u64) ∧ f.asid = asid ∧ f.vaddr = ipa := by
      intro h
      exact ⟨(saved h).1, by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedAsid,
        by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedVa⟩
    have ipaFits : ipa.val < 2 ^ 48 := by
      rw [← (remap (bne_iff_ne.1 nonzero)).2.2]
      exact (saved (bne_iff_ne.1 nonzero)).2
    exactFrameFinish
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (s1aFrameScale size) fun upperScale _ => ?_
    try simp only [lift, bind_ok]
    refine WP.spec_bind (ept.ipa_limit.exact n) fun max maxEq => ?_
    refine spec_ite (fun _ => by exactFrameError) (fun lastBound => ?_)
    refine spec_ite (fun _ => by exactFrameError) (fun noWrap => ?_)
    have remap : f.asid ≠ 0#u64 → f.is_ept = (1#u64 == 1#u64) ∧ f.asid = asid ∧ f.vaddr = ipa :=
      fun h => (zero (bne_iff_ne.2 h)).elim
    have ipaFits : ipa.val < 2 ^ 48 := by
      have lo : ipa.val ≤ (wa ipa (ws upperScale 1#u64)).val := Nat.le_of_not_gt noWrap
      have hi : (wa ipa (ws upperScale 1#u64)).val ≤ max.val := Nat.le_of_not_gt lastBound
      have width : (2 : Nat) ^ s1aIpaWidth n ≤ 2 ^ 48 :=
        Nat.pow_le_pow_right (by decide) (s1aIpaWidthBounds n).2
      omega
    exactFrameFinish

end Fl4ProofsA64.P1.W7.R.ST
