/-
P1 (aarch64, A64-S1A gen 41): frame and table maps preserve the
HighVSpace root's reserved word. Leaf walks select a lower Stage-1
level or a Stage-2 object. Table maps require an invalid slot.
-/
import Fl4ProofsA64.P1.S1aHiVsW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {s : S}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Ac U : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap} {slot : U64}

theorem HiDelTy.restartCap (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ q => ∀ c,
      obj.Slot.set_cap st slot q c ⦃ q' => HrW st Hr s q' ⦄ ⦄ :=
  WP.spec_mono (sched.set_thread_state.unmMid I D) fun _ h c =>
    WP.spec_mono (W.keepSlot I hx c) fun _ keep R hR => (keep R hR).trans (W.keepWord h.2 R hR)

set_option hygiene false in
local macro "hiError" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (fun _ _ => rfl)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, lift,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg, vspace.failed_lookup]
     first | exact (WP.spec_ok _).2 (fun _ _ => rfl) | exact fun _ _ => rfl))

set_option hygiene false in
local macro "restartMap" : tactic => `(tactic| (
  refine WP.spec_bind (W.restartCap I D hx) fun q hq => ?_
  refine WP.spec_bind (hq _) fun q' keep => ?_))

set_option hygiene false in
local macro "tableWrite" : tactic => `(tactic| (
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  restartMap
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun pa _ => ?_
  refine WP.spec_bind (by first | exact P0.vspace.make_user_table.p0 pa | exact P0.ept.make_s2_table.p0 pa)
    fun desc _ => ?_
  refine WP.spec_bind (LawfulStore.write_spec q' lu.slot desc) fun q'' e => ?_
  subst e
  have hword : Aligned lu.slot := I.del.vr.al _ (Or.inl hslot)
  have keep' := W.keepWrite I (writesIn_wr (s := q') (v := desc) hword) (fun R hR e => hoff R hR e.symm)
  exact (WP.spec_ok _).2 fun R hR => (keep' R hR).trans (keep R hR)))

set_option maxHeartbeats 2000000 in
theorem ept.map_table.keepHr {hPl : ArchPlat ar}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) {root : U64} (hroot : root ∈ Te) (hdepth : Re root + 1 = s2lv hPl.ipa)
    (hspan : s2rb hPl.ipa ≤ bits root) (a : A) (asid ipa ptr : U64) :
    ept.map_table st ar s a root asid ipa ptr slot ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold ept.map_table
  rw [hPl.ipa_eq a, bind_ok]
  refine WP.spec_bind (P0.ept.ipa_limit.p0 _) fun limit _ => ?_
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine WP.spec_bind (ept.lookup_slot.ty W.ty.2 W.stage2 hroot hdepth hspan ipa) fun lu hlu => ?_
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun e _ => ?_
  refine WP.spec_bind P0.ept.D_VALID.p0 fun valid _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  rw [cur_thread_ok]
  have hslot := ptw_mono W.granules (ptwb_gran W.stage2.sz hlu)
  have hoff := W.stage2.hr _ hlu
  tableWrite

set_option hygiene false in
local macro "s1Table" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.lookup_pt_slot.ty W.ty.1 hrT hr0 _) fun lu hlu => ?_
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by hiError) (fun invalid => ?_)
  have hslot := ptw_mono W.tables hlu
  have hoff := W.keepInvalid (b := lu.slot) (UScalar.eq_of_val_eq (by simpa using invalid))
  tableWrite))

set_option maxHeartbeats 2000000 in
theorem vspace.map_high_page_table.keepHr
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) (ptr : U64) (vcap : capability.Cap) (vaddr : U64) :
    vspace.map_high_page_table st s slot ptr vcap vaddr ⦃ r => HrW st Hr s r.2 ⦄ := by
  unfold vspace.map_high_page_table
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (vspace.check_high_vspace.ty W.ty.1 rfl vcap 1#u64) fun r found => ?_
  rcases r with ⟨root, asid⟩ | e
  · obtain ⟨hrT, hr0⟩ := found _ rfl
    simp only [irq_branch_ok, bind_ok, lift]
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine WP.spec_bind (vspace.lookup_pt_slot.ty W.ty.1 hrT hr0 _) fun lu hlu => ?_
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by hiError) (fun invalid => ?_)
    have hslot := ptw_mono W.tables hlu
    have hoff := W.keepInvalid (b := lu.slot) (UScalar.eq_of_val_eq (by simpa using invalid))
    tableWrite
  · hiError

set_option maxHeartbeats 4000000 in
theorem vspace.decode_page_table.mapHr {hPl : ArchPlat ar}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) (a : A) (len buf ptr ad va : U64) (mapped : Bool) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr mapped ad va) buf extra ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  have hne : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := lbl_ne_of_val
    (by simp [fl4_abi.label.ARMPageTableMap, fl4_abi.label.ARMPageTableUnmap])
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  have hsame : (fl4_abi.label.ARMPageTableMap != fl4_abi.label.ARMPageTableMap) = false := by simp
  simp only [hne, hsame, Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (P0.vspace.extra.p0 extra 0#usize) fun x _ => ?_
  rcases x with _ | x
  · hiError
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => by hiError)
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun vaddr _ => ?_
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st x s L.total) fun vcap _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun high _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (vspace.map_high_page_table.keepHr W I D hx ptr vcap vaddr) ?_
    rintro ⟨r, q⟩ keep
    exact (WP.spec_ok _).2 keep
  refine WP.spec_bind (P0.vspace.is_valid_vtable_root.p0 vcap) fun valid _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by hiError)
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun stage2 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (ept.root.ty W.ty.1 W.ty.2 rfl vcap 1#u64) fun r found => ?_
    rcases r with ⟨root, asid⟩ | e
    · obtain ⟨hr, hd, hs⟩ := found _ rfl
      simp only [irq_branch_ok, bind_ok]
      exact ept.map_table.keepHr W I D hx hr hd hs a asid vaddr ptr
    · hiError
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine WP.spec_bind (vspace.check_vspace.ty W.ty.1 rfl vcap 1#u64) fun r found => ?_
  rcases r with ⟨root, asid⟩ | e
  · obtain ⟨hrT, hr0⟩ := found _ rfl
    simp only [irq_branch_ok, bind_ok]
    s1Table
  · hiError

set_option hygiene false in
local macro "s1Leaf" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.lookup_pt_slot.lv W.ty.1 hrT hr0 _) fun lu ⟨p, hp, o, ho, h8, he, hlev⟩ => ?_
  refine spec_ite (fun _ => by hiError) (fun hshift => ?_)
  have heq : lu.shift = shift := UScalar.eq_of_val_eq (by simpa using hshift)
  have hlo : 0 < Lv p := by rw [heq] at hlev; omega
  have hoff : ∀ R ∈ Hr, lu.slot ≠ wa R 4088#u64 := he ▸ W.keepStage1Leaf hp ho h8 hlo
  have hal := I.del.vr.al _ (Or.inl (ptw_mono W.tables ⟨p, hp, o, ho, h8, he⟩))
  refine WP.spec_bind (P0.vspace.rights_readable.p0 _) fun cr _ => ?_
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun pa _ => ?_
  refine WP.spec_bind (P0.vspace.make_user_page.p0 pa _ cr _ shift) fun e _ => ?_
  restartMap
  refine WP.spec_bind (vspace.install_page.slotE hA hal q' a e _ _ _ _ _ _) ?_
  rintro ⟨q'', a'⟩ h
  have keep' := W.keepWrite I h.1 (fun R hR e => hoff R hR e.symm)
  exact (WP.spec_ok _).2 fun R hR => (keep' R hR).trans (keep R hR)))

set_option hygiene false in
local macro "leafChecks" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.page_shift.v _) fun shift hs => ?_
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)))

set_option maxHeartbeats 3000000 in
theorem vspace.decode_high_page_map.keepHr (hA : P0.ArchTotal ar)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) (a : A) (f : vspace.FrameCap) (vcap : capability.Cap) (vaddr vm attr : U64) :
    vspace.decode_high_page_map st ar s a slot f vcap vaddr vm attr ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold vspace.decode_high_page_map
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (vspace.check_high_vspace.ty W.ty.1 rfl vcap 1#u64) fun r found => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · hiError
  obtain ⟨hrT, hr0⟩ := found _ rfl
  simp only [irq_branch_ok, bind_ok, lift]
  leafChecks
  all_goals
    try (
      refine spec_ite (fun _ => by hiError) (fun _ => ?_)
      refine spec_ite (fun _ => by hiError) (fun _ => ?_))
    refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    s1Leaf

set_option maxHeartbeats 4000000 in
theorem ept.map_frame.keepHr (hA : P0.ArchTotal ar) {hPl : ArchPlat ar}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) {root : U64} (hr : root ∈ Te) (hd : Re root + 1 = s2lv hPl.ipa)
    (hs : s2rb hPl.ipa ≤ bits root) (a : A) (asid ipa vm attr ptr : U64)
    (size : capability.FrameSize) (rights : U64) (dev : Bool) (masid mva : U64) :
    ept.map_frame st ar s a root asid ipa vm attr ptr size rights dev masid mva slot ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold ept.map_frame
  refine WP.spec_bind (P0.capability.FrameSize.bits.p0 size) fun shift _ => ?_
  rw [hPl.ipa_eq a, bind_ok]
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by hiError) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  all_goals
    repeat' (first
      | (refine spec_ite (fun _ => by hiError) (fun _ => ?_))
      | (refine WP.spec_bind (shl_and63u _) fun _ _ => ?_)
      | (refine WP.spec_bind (P0.ept.ipa_limit.p0 _) fun _ _ => ?_)
      | (simp only [lift, bind_ok]))
    refine WP.spec_bind (ept.lookup_slot.ty W.ty.2 W.stage2 hr hd hs ipa) fun lu hlu => ?_
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine WP.spec_bind (P0.vspace.rights_readable.p0 rights) fun cr _ => ?_
    refine WP.spec_bind (P0.layout.paddr.p0 ptr) fun pa _ => ?_
    refine WP.spec_bind (P0.ept.make_s2_leaf.p0 pa vm cr attr shift) fun e _ => ?_
    rw [cur_thread_ok, bind_ok]
    refine WP.spec_bind (W.restartCap I D hx) fun q hq => ?_
    repeat' (refine spec_ite (fun _ => ?_) (fun _ => ?_))
    all_goals
      refine WP.spec_bind (hq _) fun q' keep => ?_
      have hal := I.del.vr.al _ (Or.inl (ptw_mono W.granules (ptwb_gran W.stage2.sz hlu)))
      refine WP.spec_bind (ept.install_s2_leaf.slotE hA hal q' a e root asid ipa ptr dev attr) ?_
      rintro ⟨q'', a'⟩ h
      have keep' := W.keepWrite I h.1 (fun R hR e => W.stage2.hr _ hlu R hR e.symm)
      exact (WP.spec_ok _).2 fun R hR => (keep' R hR).trans (keep R hR)

set_option hygiene false in
local macro "s1Page" : tactic => `(tactic| (
  refine WP.spec_bind (vspace.check_vspace.ty W.ty.1 rfl vcap 1#u64) fun r found => ?_
  rcases r with ⟨root, asid⟩ | e
  swap
  · hiError
  obtain ⟨hrT, hr0⟩ := found _ rfl
  simp only [irq_branch_ok, bind_ok, lift]
  leafChecks
  · refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    s1Leaf
  · refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    refine spec_ite (fun _ => by hiError) (fun _ => ?_)
    s1Leaf))

set_option maxHeartbeats 4000000 in
theorem vspace.decode_page_map.keepHr (hA : P0.ArchTotal ar) {hPl : ArchPlat ar}
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hx : slot ∈ OS) (a : A) (len buf : U64) (f : vspace.FrameCap) :
    vspace.decode_page_map st ar s a len slot f buf extra ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold vspace.decode_page_map
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (P0.vspace.extra.p0 extra 0#usize) fun x _ => ?_
  rcases x with _ | x
  · hiError
  refine spec_ite (fun _ => ?_) (fun _ => by hiError)
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun vaddr _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun mask _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ L.total) fun attr _ => ?_
  refine WP.spec_bind (P0.capability.Rights.from_word.p0 mask) fun rights _ => ?_
  refine WP.spec_bind (P0.capability.mask_vm_rights.p0 f.rights rights) fun vm _ => ?_
  refine WP.spec_bind (P0.obj.Slot.cap.p0 st x s L.total) fun vcap _ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun stage2 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (ept.root.ty W.ty.1 W.ty.2 rfl vcap 1#u64) fun r found => ?_
    rcases r with ⟨root, asid⟩ | e
    · obtain ⟨hr, hd, hs⟩ := found _ rfl
      simp only [irq_branch_ok, bind_ok]
      try dsimp only
      have tail := ept.map_frame.keepHr hA W I D hx hr hd hs a asid vaddr vm attr f.ptr f.size f.rights f.is_device
        f.asid f.vaddr
      refine spec_ite (fun _ => ?_) (fun _ => tail)
      refine spec_ite (fun _ => tail) (fun _ => by hiError)
    · hiError
  · refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · refine spec_ite (fun _ => by hiError) (fun _ => ?_)
      refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun high _ => ?_
      refine spec_ite (fun _ => ?_) (fun _ => ?_)
      · exact vspace.decode_high_page_map.keepHr hA W I D hx a f vcap vaddr vm attr
      s1Page
    · refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> exact (WP.spec_ok _).2 trivial) fun high _ => ?_
      refine spec_ite (fun _ => ?_) (fun _ => ?_)
      · exact vspace.decode_high_page_map.keepHr hA W I D hx a f vcap vaddr vm attr
      s1Page

end Fl4ProofsA64.P1.W7.R.ST
