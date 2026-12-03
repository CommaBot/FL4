/-
P1 (aarch64): exact Native and HighVSpace Frame Map publication.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapWrite
import Fl4ProofsA64.P1.S1aR2MapRoots

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub Cs U Ac : Set U64} {Lv Re bits : U64 → Nat}
  {s : S} {n slot tag root asid va vm attr shift : U64} {c : capability.Cap}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {f : vspace.FrameCap}

/-- The accepted Stage-1 walk leads to the exact leaf edit, including the
updated cap's unchanged pointer, size, type, and rights. -/
theorem vspace.frameMapFinish1 (hA : P0.ArchTotal ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (member : slot ∈ OS) (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (canon : CapRt.Canonical f.ptr) (right : f.rights.val < 4) (uCanonical : CapRt.Canonical va)
    (size : f.size.bits = ok shift) (alignment : f.ptr.val % 2 ^ shift.val = 0)
    (vaAligned : va.val % 2 ^ shift.val = 0) (stage : tag ≠ 1#u64)
    (remap : f.asid ≠ 0#u64 → f.is_ept = false ∧ f.asid = asid ∧ f.vaddr = va)
    (walk : vspace.lookup_pt_slot st s root va ⦃ lu =>
      S1aSlotAt st Pp n s tag asid va.val lu.shift.val lu.slot ∧
        (12 < lu.shift.val → L.mem s lu.slot &&& 3#u64 ≠ 3#u64) ⦄)
    (installedRoot : U64) (a : A) (high : Bool) :
    (do
      let lu ← vspace.lookup_pt_slot st s root va
      if lu.shift != shift then
        ok (core.result.Result.Err (error.Exc.Sys
          (error.SysError.FailedLookup false (error.LookupFault.MissingCapability lu.shift))), s, a)
      else
        let r ← vspace.rights_readable f.rights
        let pa ← layout.paddr f.ptr
        let word ← vspace.make_user_page pa vm r attr shift
        let r ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let m ← obj.Slot.set_cap st slot r (.Frame f.ptr f.size f.rights f.is_device true false asid va)
        let (out, h') ← vspace.install_page st ar m a lu word installedRoot asid va f attr high
        ok (core.result.Result.Ok (), out, h')) ⦃ r =>
      r.2.1 = s ∨ S1aFrameMap st OS Pt Pp n tag s r.2.1 slot f ⦄ := by
  have sizes := s1aFrameShift size
  have szLow : 12 ≤ shift.val := by omega
  have szHigh : shift.val ≤ 30 := by omega
  have tagValue : (tag == 1#u64) = false := by simpa using stage
  refine WP.spec_bind walk fun lu ⟨found, stop⟩ => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 (Or.inl rfl)) (fun wrongSize => ?_)
  have resShift : lu.shift = shift := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using wrongSize
  have atShift : S1aSlotAt st Pp n s tag asid va.val shift.val lu.slot := resShift ▸ found
  have noEdge : 12 < shift.val → L.mem s lu.slot &&& 3#u64 ≠ 3#u64 := resShift ▸ stop
  obtain ⟨_, _, _, route, width, aligned, position, _, _, _⟩ := atShift.entry
  have inside : PtW Pt lu.slot := position.symm ▸ h.pathWord route width aligned
  refine WP.spec_bind (P0.vspace.rights_readable.p0 f.rights) fun read _ => ?_
  rw [show layout.paddr f.ptr = ok (ws f.ptr layout.PPTR_BASE) by rfl, bind_ok]
  refine WP.spec_bind (vspace.make_user_page.exactLeaf vm read attr canon szLow szHigh alignment)
    fun word ⟨valid, target⟩ => ?_
  refine WP.spec_bind (sched.set_thread_state.frameMapTail1 vr os member d inside hA a f
    installedRoot asid va attr word high ⟨canon, right, route.asidFits, uCanonical⟩) fun q write => ?_
  refine WP.spec_bind write fun m tail => ?_
  refine WP.spec_bind tail ?_
  rintro ⟨out, h'⟩ edit
  have nonzero : word ≠ 0#u64 := by
    rintro rfl
    rcases valid with ⟨_, page⟩ | ⟨_, block⟩
    · exact (by decide : (0#u64 &&& 3#u64) ≠ 3#u64) page
    · exact (by decide : (0#u64 &&& 3#u64) ≠ 1#u64) block
  have path' : S1aSlotAt st Pp n s tag asid (s1aCapAddress tag n va) shift.val lu.slot := by
    simpa only [s1aCapAddress, if_neg stage] using atShift
  have addrAligned : s1aCapAddress tag n va % 2 ^ shift.val = 0 := by
    simpa only [s1aCapAddress, if_neg stage] using vaAligned
  exact (WP.spec_ok _).2 (Or.inr ⟨asid, va, lu.slot, word, shift, size, path', addrAligned, noEdge,
    by simpa only [tagValue] using remap, Or.inr ⟨valid, target⟩,
    by simpa only [if_neg nonzero, tagValue] using edit⟩)

/-- A canonical upper-half address selects a reserved Native L0 word. -/
theorem s1aNativeHighIndex (va : U64) (upper : 2 ^ 64 - 2 ^ 47 ≤ va.val) :
    256 ≤ (va.val >>> 39) &&& 511 := by
  have fits := va.bv.isLt
  change va.val < 2 ^ 64 at fits
  rw [Nat.shiftRight_eq_div_pow, show 511 = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  norm_num at upper fits ⊢
  omega

set_option hygiene false in
local macro "frameMapError1" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl rfl)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 (Or.inl rfl)))

set_option hygiene false in
local macro "frameHighBounds" : tactic => `(tactic|
  (try simp only [lift, bind_ok]
   refine WP.spec_bind (s1aFrameScale size) fun scale' _ => ?_
   try simp only [lift, bind_ok]
   refine spec_ite (fun _ => by frameMapError1) (fun below => ?_)
   refine spec_ite (fun _ => by frameMapError1) (fun above => ?_)
   refine spec_ite (fun _ => by frameMapError1) (fun noWrap => ?_)
   have lower : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ va.val := Nat.le_of_not_gt below
   have monotone : va.val ≤ (wa va (ws scale' 1#u64)).val := Nat.le_of_not_gt noWrap
   have window : (wa va (ws scale' 1#u64)).val < fl4_abi.consts.HIGH_VSPACE_TOP.val := Nat.lt_of_not_ge above
   have upper := lt_of_le_of_lt monotone window
   have canonVa : CapRt.Canonical va := canon_of_lt (Or.inr (by
     rw [P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq] at lower
     omega))
   exact vspace.frameMapFinish1 hA h vr os member d canon right canonVa size
     (alignment shift size) vaAligned (by decide) remap
     (vspace.lookup_pt_slot.highStop root va header path lower upper) 0#u64 a true))

set_option maxHeartbeats 3000000 in
/-- Both HighVSpace map branches use the private walk and retain the saved
reference. Errors return the prior state. -/
theorem vspace.decode_high_page_map.exactEffect (hA : P0.ArchTotal ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (os : OSOK H.tcbs H.omega H.frame OS)
    (member : slot ∈ OS) (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s c extra)
    (f : vspace.FrameCap) (canon : CapRt.Canonical f.ptr) (right : f.rights.val < 4)
    (alignment : ∀ sh, f.size.bits = ok sh → f.ptr.val % 2 ^ sh.val = 0)
    (saved : f.asid ≠ 0#u64 → f.is_ept = false)
    {x : U64} (live : x ∈ OS) (extraCap : capability.Cap) (rootCap : capA st s x = extraCap)
    (a : A) (va vm attr : U64) :
    vspace.decode_high_page_map st ar s a slot f extraCap va vm attr ⦃ r =>
      r.2.1 = s ∨ S1aFrameMap st OS Pt Pp n 2#u64 s r.2.1 slot f ⦄ := by
  unfold vspace.decode_high_page_map
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (vspace.check_high_vspace.path h extraCap 1#u64) fun r selected => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · frameMapError1
  have eq := rootCap.trans (selected root asid rfl).1
  have path := (selected root asid rfl).2
  have liveRoot : root ∈ Hr := by rw [h.highRoots]; exact ⟨x, live, true, asid, eq⟩
  have header := h.highHeaders x live root true asid eq
  rw [← h.highLink root liveRoot] at path
  simp only [irq_branch_ok, bind_ok, lift]
  refine WP.spec_bind (vspace.page_shift.exact f.size) fun shift size => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (s1aFrameScale size) fun scale scaleEq => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by frameMapError1) (fun notMisaligned => ?_)
  have mask : va &&& ws scale 1#u64 = 0#u64 := by
    simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using notMisaligned
  have vaAligned := s1aFrameVAAligned mask scaleEq
  refine spec_ite (fun _ => ?_) (fun zero => ?_)
  · refine spec_ite (fun _ => by frameMapError1) (fun changedAsid => ?_)
    refine spec_ite (fun _ => by frameMapError1) (fun changedVa => ?_)
    have remap : f.asid ≠ 0#u64 → f.is_ept = false ∧ f.asid = asid ∧ f.vaddr = va := by
      intro h
      exact ⟨saved h, by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedAsid,
        by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedVa⟩
    frameHighBounds
  · have remap : f.asid ≠ 0#u64 → f.is_ept = false ∧ f.asid = asid ∧ f.vaddr = va :=
      fun h => (zero (bne_iff_ne.2 h)).elim
    frameHighBounds

end Fl4ProofsA64.P1.W7.R.ST
