/-
P1 (aarch64): capability and leaf effects of the Frame Map tail.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameWord
import Fl4ProofsA64.P1.S1aR2FramePaths
import Fl4ProofsA64.P1.S1aR2MapReference

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "ws" => core.num.U64.wrapping_sub

section words

/-- The executable granule shift is the requested frame size. -/
theorem capability.FrameSize.bits.exact (size : capability.FrameSize) :
    size.bits ⦃ sh => size.bits = ok sh ⦄ := by
  cases size <;> exact (WP.spec_ok _).2 rfl

theorem vspace.page_shift.exact (size : capability.FrameSize) :
    vspace.page_shift size ⦃ sh => size.bits = ok sh ⦄ := by
  unfold vspace.page_shift
  exact capability.FrameSize.bits.exact size

theorem s1aFrameScale {sz : capability.FrameSize} {shift : U64} (size : sz.bits = ok shift) :
    (1#u64 <<< (shift &&& 63#u64) : Result U64) ⦃ scale => scale.val = 2 ^ shift.val ⦄ := by
  have levels := s1aFrameShift size
  have mask : shift &&& 63#u64 = shift := UScalar.eq_of_val_eq (by
    rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : shift.val < 64)])
  rw [mask]
  refine WP.spec_mono (U64.ShiftLeft_spec 1#u64 shift (by omega)) fun out eq => ?_
  rw [eq.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft, U64.size_def, U64.numBits]
  change 2 ^ shift.val % 2 ^ 64 = 2 ^ shift.val
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem s1aFrameVAAligned {va scale : U64} {level : Nat}
    (h : va &&& ws scale 1#u64 = 0#u64) (scaleEq : scale.val = 2 ^ level) :
    va.val % 2 ^ level = 0 := by
  have positive : 0 < scale.val := by rw [scaleEq]; positivity
  have eq := congrArg UScalar.val h
  rw [UScalar.val_and, wsub1_le (by omega), scaleEq, Nat.and_two_pow_sub_one_eq_mod] at eq
  exact eq

theorem s1aFrameAligned4K {ptr : U64} {level : Nat}
    (aligned : ptr.val % 2 ^ level = 0) (levelBound : 12 ≤ level) :
    ptr.val % 4096 = 0 := by
  have divides : (2 : Nat) ^ 12 ∣ 2 ^ level := Nat.pow_dvd_pow 2 levelBound
  exact Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_of_mod_eq_zero aligned))

theorem s1aIpaWidthBounds (n : U64) : 40 ≤ s1aIpaWidth n ∧ s1aIpaWidth n ≤ 48 := by
  unfold s1aIpaWidth
  split <;> (first | split | skip) <;> omega

theorem s1aFrameNormalized {va tag n : U64} {level : Nat} (small : level ≤ 30)
    (aligned : va.val % 2 ^ level = 0) : s1aCapAddress tag n va % 2 ^ level = 0 := by
  unfold s1aCapAddress
  split
  · have divides : (2 : Nat) ^ level ∣ 2 ^ s1aIpaWidth n :=
      Nat.pow_dvd_pow 2 (by have := (s1aIpaWidthBounds n).1; omega)
    rwa [Nat.mod_mod_of_dvd _ divides]
  · exact aligned

theorem vspace.make_user_page.exactLeaf {p : U64} {level : U64} (vm : U64) (read : Bool) (attr : U64)
    (canon : CapRt.Canonical p) (lo : 12 ≤ level.val) (hi : level.val ≤ 30)
    (aligned : p.val % 2 ^ level.val = 0) :
    vspace.make_user_page (ws p layout.PPTR_BASE) vm read attr level ⦃ word =>
      s1aLeafValid word level.val ∧ s1aLeafTarget word level.val = p ⦄ :=
  WP.spec_mono (WP.spec_and (vspace.make_user_page.leafValid _ vm read attr level)
    (s1page_desc canon (s1aFrameAligned4K aligned lo) vm read attr level)) fun _ ⟨valid, desc⟩ =>
      ⟨valid, s1aLeafTarget.ofDescTo desc (by omega) aligned⟩

theorem ept.make_s2_leaf.exactLeaf {p : U64} {level : U64} (vm : U64) (read : Bool) (attr : U64)
    (canon : CapRt.Canonical p) (lo : 12 ≤ level.val) (hi : level.val ≤ 30)
    (aligned : p.val % 2 ^ level.val = 0) :
    ept.make_s2_leaf (ws p layout.PPTR_BASE) vm read attr level ⦃ word =>
      word = 0#u64 ∨ (s1aLeafValid word level.val ∧ s1aLeafTarget word level.val = p) ⦄ := by
  refine WP.spec_mono (WP.spec_and (ept.make_s2_leaf.leafValid _ vm read attr level)
    (s2leaf_desc canon (s1aFrameAligned4K aligned lo) vm read attr level)) ?_
  rintro word ⟨zero | valid, zero' | desc⟩
  · exact Or.inl zero
  · exact Or.inl zero
  · exact Or.inl zero'
  · exact Or.inr ⟨valid, s1aLeafTarget.ofDescTo desc (by omega) aligned⟩

end words

section stores

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Vc Ub Cs U Ac : Set U64} {s : S} {slot : U64} {source : capability.Cap}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- Exact successful Frame Map effect at the active slot and capability. -/
structure S1aFrameMap (st : machine.Store S) [L : LawfulStore st]
    (OS Pt Pp : Set U64) (n tag : U64) (s q : S) (slot : U64) (f : vspace.FrameCap) : Prop where
  edit : ∃ asid va addr word shift : U64,
    f.size.bits = ok shift ∧ S1aSlotAt st Pp n s tag asid (s1aCapAddress tag n va) shift.val addr ∧
    s1aCapAddress tag n va % 2 ^ shift.val = 0 ∧
    (12 < shift.val → L.mem s addr &&& 3#u64 ≠ 3#u64) ∧
    (f.asid ≠ 0#u64 → f.is_ept = (tag == 1#u64) ∧ f.asid = asid ∧ f.vaddr = va) ∧
    ((word = 0#u64 ∧ tag = 1#u64) ∨ (s1aLeafValid word shift.val ∧ s1aLeafTarget word shift.val = f.ptr)) ∧
    S1aMapWrite st OS Pt s q slot addr word
      (if word = 0#u64 then .Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64
       else .Frame f.ptr f.size f.rights f.is_device true (tag == 1#u64) asid va)

theorem sched.set_thread_state.frameMapTail1
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (member : slot ∈ OS) (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s source extra)
    {lu : vspace.PtSlot} (inside : PtW Pt lu.slot) (hA : P0.ArchTotal ar) (a : A)
    (f : vspace.FrameCap) (root asid va attr word : U64) (high : Bool)
    (encoded : CapRt.EncWf (.Frame f.ptr f.size f.rights f.is_device true false asid va)) :
    let mapped := capability.Cap.Frame f.ptr f.size f.rights f.is_device true false asid va
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ r =>
      obj.Slot.set_cap st slot r mapped ⦃ m =>
        vspace.install_page st ar m a lu word root asid va f attr high ⦃ q =>
          S1aMapWrite st OS Pt s q.1 slot lu.slot word mapped ⦄ ⦄ ⦄ := by
  dsimp only
  have rt := CapRt.rt_Frame f.ptr f.size f.rights f.is_device true false asid va encoded
  refine WP.spec_mono (sched.set_thread_state.mapCap vr os member d) fun r restart => ?_
  refine WP.spec_mono (restart _ _ rt) fun m ⟨base, mem, cap, others⟩ => ?_
  refine WP.spec_mono (vspace.install_page.slotE hA (vr.al _ (Or.inl inside)) m a word root asid va f attr high)
    fun q ⟨writes, stored⟩ => ?_
  exact S1aMapWrite.ofTail vr os member base mem cap others inside writes stored

theorem sched.set_thread_state.frameMapTail2
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (member : slot ∈ OS) (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s source extra)
    {lu : ept.S2Slot} (inside : PtW Pt lu.slot) (hA : P0.ArchTotal ar) (a : A)
    (root asid ipa ptr attr word : U64) (dev : Bool) (mapped : capability.Cap) (encoded : CapRt.EncWf mapped)
    (isFrame : ∃ sz r m e id va, mapped = .Frame ptr sz r dev m e id va) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ r =>
      obj.Slot.set_cap st slot r mapped ⦃ m =>
        ept.install_s2_leaf st ar m a lu word root asid ipa ptr dev attr ⦃ q =>
          S1aMapWrite st OS Pt s q.1 slot lu.slot word mapped ⦄ ⦄ ⦄ := by
  obtain ⟨sz, r, m, e, id, va, rfl⟩ := isFrame
  have rt := CapRt.rt_Frame ptr sz r dev m e id va encoded
  refine WP.spec_mono (sched.set_thread_state.mapCap vr os member d) fun r restart => ?_
  refine WP.spec_mono (restart _ _ rt) fun m ⟨base, mem, cap, others⟩ => ?_
  refine WP.spec_mono (ept.install_s2_leaf.exactWord hA (vr.al _ (Or.inl inside)) m a word root asid ipa ptr dev attr)
    fun q ⟨writes, stored⟩ => ?_
  exact S1aMapWrite.ofTail vr os member base mem cap others inside writes stored

end stores

end Fl4ProofsA64.P1.W7.R.ST
