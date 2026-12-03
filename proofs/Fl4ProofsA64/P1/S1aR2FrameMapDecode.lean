/-
P1 (aarch64): exact Frame Map at the syscall decoder.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapStage1
import Fl4ProofsA64.P1.S1aR2FrameMapStage2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub Cs U Ac Rp Nt : Set U64} {Lv Re bits : U64 → Nat} {s : S}
  {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}

set_option hygiene false in
local macro "frameDecodeError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (Or.inl rfl)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.truncated, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 (Or.inl rfl)))

set_option hygiene false in
local macro "nativeFrameFinish" : tactic => `(tactic|
  (
    by_cases lower : va.val < 2 ^ 47
    · refine WP.spec_mono (vspace.frameMapFinish1 (tag := 0#u64) hA h vr P.os P.src d
        canon right vaCanon size (alignment shift size) vaAligned (by decide) remap
        (vspace.lookup_pt_slot.nativeStop root va path lower) root a false) ?_
      exact fun _ result => result.imp id (fun effect => ⟨0#u64, effect⟩)
    · have upper := (canon_lt vaCanon).resolve_left lower
      have empty := h.rootSlots.native x live root true asid rootAt
      refine WP.spec_bind (vspace.lookup_pt_slot.nativeUpper root va empty (s1aNativeHighIndex va upper)) fun lu top => ?_
      refine spec_ite (fun _ => by frameDecodeError) (fun contradiction => ?_)
      have eq : lu.shift = shift := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using contradiction
      have sz := s1aFrameShift size
      have same := congrArg UScalar.val eq
      omega
  ))

set_option hygiene false in
local macro "nativeFrameDecode" : tactic => `(tactic|
  (
    refine WP.spec_bind (vspace.check_vspace.path h (capA st s x) 1#u64) fun r selected => ?_
    rcases r with ⟨root, asid⟩ | ex
    swap
    · frameDecodeError
    obtain ⟨rootAt, path⟩ := selected root asid rfl
    simp only [irq_branch_ok, bind_ok, lift]
    refine WP.spec_bind (vspace.page_shift.exact f.size) fun shift size => ?_
    try simp only [lift, bind_ok]
    refine WP.spec_bind (s1aFrameScale size) fun scale scaleEq => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by frameDecodeError) (fun notMisaligned => ?_)
    have mask : va &&& ws scale 1#u64 = 0#u64 := by
      simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using notMisaligned
    have vaAligned := s1aFrameVAAligned mask scaleEq
    refine spec_ite (fun nonzero => ?_) (fun zero => ?_)
    · refine spec_ite (fun _ => by frameDecodeError) (fun changedAsid => ?_)
      refine spec_ite (fun _ => by frameDecodeError) (fun changedVa => ?_)
      have remap : f.asid ≠ 0#u64 → f.is_ept = false ∧ f.asid = asid ∧ f.vaddr = va := by
        intro h
        exact ⟨saved h, by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedAsid,
          by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedVa⟩
      have equal : f.vaddr = va := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using changedVa
      have vaCanon : CapRt.Canonical va := equal ▸ savedCanon (bne_iff_ne.1 nonzero)
      nativeFrameFinish
    · refine WP.spec_bind (s1aFrameScale size) fun scale' _ => ?_
      try simp only [lift, bind_ok]
      refine spec_ite (fun _ => by frameDecodeError) (fun lastBound => ?_)
      refine spec_ite (fun _ => by frameDecodeError) (fun noWrap => ?_)
      have remap : f.asid ≠ 0#u64 → f.is_ept = false ∧ f.asid = asid ∧ f.vaddr = va :=
        fun h => (zero (bne_iff_ne.2 h)).elim
      have lo : va.val ≤ (wa va (ws scale' 1#u64)).val := Nat.le_of_not_gt noWrap
      have hi : (wa va (ws scale' 1#u64)).val ≤ fl4_abi.consts.USER_TOP.val := Nat.le_of_not_gt lastBound
      rw [P0.Consts.fl4_abi.consts.USER_TOP.val_eq] at hi
      have vaCanon : CapRt.Canonical va := canon_of_lt (Or.inl (by omega))
      nativeFrameFinish
  ))

set_option hygiene false in
local macro "stage1FrameDecode" : tactic => `(tactic|
  (
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun high _ => ?_
    refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · refine WP.spec_mono (vspace.decode_high_page_map.exactEffect hA h vr P.os P.src d f canon right
        alignment saved live _ rfl a va vm attr) ?_
      exact fun _ result => result.imp id (fun effect => ⟨2#u64, effect⟩)
    nativeFrameDecode
  ))

set_option maxHeartbeats 4000000 in
/-- Page Map either leaves the state unchanged or reports the concrete edit
for the root kind reached by the decoder. -/
theorem vspace.decode_page_map.exactEffect (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (f : vspace.FrameCap)
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) extra)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (alignment : ∀ sh, f.size.bits = ok sh → f.ptr.val % 2 ^ sh.val = 0)
    (a : A) (len buf : U64) :
    vspace.decode_page_map st ar s a len slot f buf extra ⦃ r =>
      r.2.1 = s ∨ ∃ tag, S1aFrameMap st OS Pt Pp hPl.ipa tag s r.2.1 slot f ⦄ := by
  have wf := CapRt.decodeF_encWf (L.mem s slot).bv (L.mem s (wa slot 8#u64)).bv
  change CapRt.EncWf (capA st s slot) at wf
  rw [old] at wf
  have common : CapRt.Canonical f.ptr ∧ f.rights.val < 4 := by
    cases e : f.is_ept <;> simp only [e, CapRt.EncWf] at wf <;> exact ⟨wf.1, wf.2.1⟩
  obtain ⟨canon, right⟩ := common
  have savedStage1 : f.is_ept = false → CapRt.Canonical f.vaddr := fun e => by
    simp only [e, CapRt.EncWf] at wf
    exact wf.2.2.2
  have savedStage2 : f.is_ept = true → f.vaddr.val < 2 ^ 48 := fun e => by
    simp only [e, CapRt.EncWf] at wf
    exact wf.2.2.2
  unfold vspace.decode_page_map
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (vspace.extra.memA extra 0#usize) fun o read => ?_
  rcases o with _ | x
  · frameDecodeError
  have live := P.ext x (read x rfl).1 (read x rfl).2
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by frameDecodeError)
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun va _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun _ _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun attr _ => ?_
  refine WP.spec_bind (P0.capability.Rights.from_word.p0 _) fun _ _ => ?_
  refine WP.spec_bind (P0.capability.mask_vm_rights.p0 _ _) fun vm _ => ?_
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun b _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (ept.root.path h _ 1#u64) fun r selected => ?_
    rcases r with ⟨root, asid⟩ | ex
    swap
    · frameDecodeError
    have path := selected (root, asid) rfl
    simp only [irq_branch_ok, bind_ok]
    have finish (saved : f.asid ≠ 0#u64 → f.is_ept = true ∧ f.vaddr.val < 2 ^ 48) :=
      WP.spec_mono (ept.map_frame.exactEffect hA hPl h vr P.os P.src d f canon right alignment saved path a va vm attr)
        fun r result =>
          show r.2.1 = s ∨ ∃ tag, S1aFrameMap st OS Pt Pp hPl.ipa tag s r.2.1 slot f from
            result.imp id (fun effect => ⟨1#u64, effect⟩)
    refine spec_ite (fun _ => ?_) (fun zero => ?_)
    · refine spec_ite (fun isEpt => ?_) (fun _ => by frameDecodeError)
      exact finish fun _ => ⟨isEpt, savedStage2 isEpt⟩
    · exact finish fun ne => (zero (bne_iff_ne.mpr ne)).elim
  refine spec_ite (fun _ => ?_) (fun zero => ?_)
  · refine spec_ite (fun _ => by frameDecodeError) (fun notEpt => ?_)
    have stored : f.is_ept = false := Bool.eq_false_of_not_eq_true notEpt
    have saved : f.asid ≠ 0#u64 → f.is_ept = false := fun _ => stored
    have savedCanon : f.asid ≠ 0#u64 → CapRt.Canonical f.vaddr := fun _ => savedStage1 stored
    stage1FrameDecode
  · have saved : f.asid ≠ 0#u64 → f.is_ept = false := fun ne => (zero (bne_iff_ne.mpr ne)).elim
    have savedCanon : f.asid ≠ 0#u64 → CapRt.Canonical f.vaddr := fun ne => (zero (bne_iff_ne.mpr ne)).elim
    stage1FrameDecode

/-- The concrete ARMPageMap syscall returns the exact decoder edit for all three
root kinds, using size alignment from the source cap and kernel heap. -/
theorem syscall.decode_invocation.frameMapExactEffect (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
    (ram : FrameOK st H OS s) (dev : DevFrAl st OS s)
    {ptr rights oldAsid oldVa : U64} {sz : capability.FrameSize} {device mapped oldStage : Bool}
    (cap : obj.Slot.cap st slot s = ok (.Frame ptr sz rights device mapped oldStage oldAsid oldVa))
    (d : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) extra)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageMap len slot
      (.Frame ptr sz rights device mapped oldStage oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      q = s ∨ ∃ tag, S1aFrameMap st OS Pt Pp hPl.ipa tag s q slot
        ⟨ptr, sz, rights, device, mapped, oldStage, oldAsid, oldVa⟩ ⦄ := by
  have old := okinj ((capA_eq s slot).symm.trans cap)
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  rw [cur_thread_ok, bind_ok, ite_true]
  exact vspace.decode_page_map.exactEffect hA hPl h vr P
    ⟨ptr, sz, rights, device, mapped, oldStage, oldAsid, oldVa⟩ d old
    (fun _ size => s1aFrameAligned P.heap ram dev P.src old size) a len buf

end Fl4ProofsA64.P1.W7.R.ST
