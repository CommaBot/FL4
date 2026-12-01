/-
# P2 (AArch64, line P2-A64I gen 7): the AArch64 PageMap decode on two stores and its outcomes on `st`

AArch64 only (hand-written), the counterpart of x86_64's `P2/InvPmBlkA.lean` (`dpm_congr`), `P2/InvPmBlkB.lean`
(`DpmOut`, `dpm_run`) and `P2/InvPmDecG.lean` (`write_mapping.guard`). AArch64's `decode_page_map`
(`crates/fl4-core/src/arch/aarch64/vspace.rs` l. 731-781) differs from x86_64's in its order and its tail: for a
small non-device non-EPT frame cap and a mapped `Pml4` cap at `extra[0]` (the plan's arm: `localinv::plan_with`
accepts only `Cap::Pml4 { mapped: true, .. }`, so the EPT and `HighVSpace` branches are not taken), it reads the
current thread, the three message arguments, `extra[0]`'s cap, then `check_vspace` (the ASID's root), checks the
alignment and the frame cap's ASID / address (or the range for an unmapped frame), walks `lookup_pt_slot` and
requires the leaf's shift, builds the entry (`make_user_page`, pure), restarts the caller, writes the invoked slot's
cap and installs the entry (`install_page`, l. 854-868: a read of the leaf, an optional break-before-make write of `0`
and `invalidate_mapping`, the write of the new entry; `cache_op` only for a non-cacheable map, an `Arch` operation
that writes no store word).

* **`dpm_congrA`**: the whole run is the same on `m1` and `m2` when those accesses answer alike (closed-term
  rewriting: every outcome, error arms included);
* **`vspace.install_page.guardA`** (it reads and writes only the leaf `lu.slot`), **`ip_st`** (its state is one
  write of the entry or a write of `0` then of the entry, on the same word);
* `DpmOutA`, **`dpm_runA`**: on `st` the decode returns a `Sys` error with the state and the Arch state unchanged,
  or `Ok ()` after `set_thread_state RESTART`, one `set_cap` of the invoked slot and one `install_page` at `lu`.
* (gen 8, x86_64 pte gen 16's `P2/InvPmRoA.lean`) `PmNoLk`, `DpmOutA2`, `dpmOut_ofA2`, **`dpm_runA2`**: the same run with
  the error named: no error is a lookup failure when the leaf is a page's (`check_vspace` and the walk answer `Ok` at
  the accepted run's state; AArch64 answers another shift with `FailedLookup`), `shift_leafA`;
  `dpm_runA` is now its corollary (statement unchanged).
* (P2-A64X gen 32) `DpmOutA3`, `dpmOut_ofA3`, **`dpm_runA3`**: the same run with the slot's new cap named a `Frame`
  cap (what P1's in-place `set_cap` lemmas need); `dpm_runA2` is now its corollary (statement unchanged).

No named premise. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.InvPmWalkA
import Fl4ProofsA64.P1.QueueDecUt  -- `shl_and63u`
import Fl4ProofsA64.P1.QueueDecTcb  -- `spec_ite`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl

noncomputable section

section congr
variable {S : Type} {A : Type} (ar : machine.Arch A)

/-- **`decode_page_map` on two stores answering its accesses alike** (module docstring). -/
theorem dpm_congrA (m1 m2 : machine.Store S) {x : S} {a : A} {length buf : U64} {slot : obj.Slot}
    {ex : Array obj.Slot 3#usize} {fp rt asid va : U64} {mp : Bool} {t x0 root rasid v0 v1 v2 : U64}
    {lu : vspace.PtSlot}
    (hc1 : sched.cur_thread m1 x = ok t) (hc2 : sched.cur_thread m2 x = ok t)
    (hx0 : vspace.extra ex 0#usize = ok (some x0))
    (ha0 : msg.syscall_arg m1 x t buf 0#u64 = ok v0) (hb0 : msg.syscall_arg m2 x t buf 0#u64 = ok v0)
    (ha1 : msg.syscall_arg m1 x t buf 1#u64 = ok v1) (hb1 : msg.syscall_arg m2 x t buf 1#u64 = ok v1)
    (ha2 : msg.syscall_arg m1 x t buf 2#u64 = ok v2) (hb2 : msg.syscall_arg m2 x t buf 2#u64 = ok v2)
    (hk1 : obj.Slot.cap m1 x0 x = ok (.Pml4 root true rasid)) (hk2 : obj.Slot.cap m2 x0 x = ok (.Pml4 root true rasid))
    (hcv1 : vspace.check_vspace m1 x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hcv2 : vspace.check_vspace m2 x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hl1 : vspace.lookup_pt_slot m1 x root v0 = ok lu) (hl2 : vspace.lookup_pt_slot m2 x root v0 = ok lu)
    (hst : sched.set_thread_state m1 x t sched.TS_RESTART = sched.set_thread_state m2 x t sched.TS_RESTART)
    (hsc : ∀ y c, obj.Slot.set_cap m1 slot y c = obj.Slot.set_cap m2 slot y c)
    (hip : ∀ y a' e' as' va' f' at', vspace.install_page m1 ar y a' lu e' root as' va' f' at' false =
      vspace.install_page m2 ar y a' lu e' root as' va' f' at' false) :
    vspace.decode_page_map m1 ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex =
      vspace.decode_page_map m2 ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex := by
  unfold vspace.decode_page_map
  simp only [hc1, hc2, hx0, ha0, hb0, ha1, hb1, ha2, hb2, hk1, hk2, hcv1, hcv2, hl1, hl2, hst, hsc, hip,
    bind_ok, Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]

end congr

section guard
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop} {gS : machine.Store S}
variable {A : Type} (ar : machine.Arch A)

/-- **`install_page` reads and writes only the leaf** (`invalidate_mapping` / `cache_op` touch no store word). -/
theorem vspace.install_page.guardA [GRd gS st R] [GWr gS st W] (x : S) (a : A) (lu : vspace.PtSlot)
    (e root asid va : U64) (f : vspace.FrameCap) (attr : U64) (high : Bool) (hr : R lu.slot) (hw : W lu.slot) :
    vspace.install_page gS ar x a lu e root asid va f attr high =
      vspace.install_page st ar x a lu e root asid va f attr high := by
  unfold vspace.install_page
  simp only [gst_read hr, gst_write hw]

/-- **`install_page`'s state is one write of the entry, or a write of `0` then of the entry** (break-before-make),
both at the leaf. -/
theorem ip_st (hA : P0.ArchTotal ar) (y : S) (a : A) (lu : vspace.PtSlot) (e root asid va : U64)
    (f : vspace.FrameCap) (attr : U64) (high : Bool) :
    vspace.install_page st ar y a lu e root asid va f attr high ⦃ r => ∃ a',
      r = (L.wr y lu.slot e, a') ∨ r = (L.wr (L.wr y lu.slot 0#u64) lu.slot e, a') ⦄ := by
  have hc : ∀ (b : Bool) (a1 : A), (if b = true then ok a1 else
      if attr &&& fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE = 0#u64 then do
        let i5 ← 1#u64 <<< (lu.shift &&& 63#u64)
        let i6 ← layout.paddr f.ptr
        ar.cache_op a1 vspace.CACHE_CLEAN_INVALIDATE root asid va i5 i6
      else ok a1) ⦃ _ => True ⦄ := by
    intro b a1
    refine spec_ite (fun _ => (WP.spec_ok _).2 trivial) (fun _ => ?_)
    refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 trivial)
    refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    refine WP.spec_bind (P0.layout.paddr.p0 _) fun _ _ => ?_
    exact hA.cache_op _ _ _ _ _ _ _
  unfold vspace.install_page
  refine WP.spec_bind (LawfulStore.read_spec y lu.slot) fun old _ => ?_
  refine WP.spec_bind (P0.vspace.is_page.p0 _ _) fun b _ => ?_
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine WP.spec_bind (P0.vspace.BBM_MASK.p0) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => ?_) (fun _ => ?_)
    · refine WP.spec_bind (LawfulStore.write_spec y lu.slot e) fun s1 e1 => ?_
      subst e1
      refine WP.spec_bind (P0.vspace.invalidate_mapping.p0 ar a _ _ _ hA) fun _ _ => ?_
      exact (WP.spec_ok _).2 ⟨_, Or.inl rfl⟩
    · refine WP.spec_bind (LawfulStore.write_spec y lu.slot 0#u64) fun s1 e1 => ?_
      subst e1
      refine WP.spec_bind (P0.vspace.invalidate_mapping.p0 ar a _ _ _ hA) fun a1 _ => ?_
      refine WP.spec_bind (hc f.is_device a1) fun _ _ => ?_
      refine WP.spec_bind (LawfulStore.write_spec _ lu.slot e) fun s2 e2 => ?_
      subst e2
      exact (WP.spec_ok _).2 ⟨_, Or.inr rfl⟩
  · refine WP.spec_bind (hc f.is_device a) fun _ _ => ?_
    refine WP.spec_bind (LawfulStore.write_spec y lu.slot e) fun s1 e1 => ?_
    subst e1
    exact (WP.spec_ok _).2 ⟨_, Or.inl rfl⟩

end guard

/-- A total computation's result is the one it returns. -/
theorem spec_selfA {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : m ⦃ v => m = ok v ⦄ := by
  obtain ⟨v, hv, -⟩ := spec_ex_fd h
  rw [hv]
  exact (WP.spec_ok _).2 rfl

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

variable (st) in
/-- The outcomes of the AArch64 PageMap decode (module docstring). -/
def DpmOutA (x : S) (a : A) (t slot : U64) (lu : vspace.PtSlot) (y : (core.result.Result Unit error.Exc) × S × A) :
    Prop :=
  (y.2.1 = x ∧ y.2.2 = a ∧ ∃ se, y.1 = .Err (.Sys se)) ∨
  (y.1 = .Ok () ∧ ∃ s1 s2 c e' r' as' va' f' at', sched.set_thread_state st x t sched.TS_RESTART = ok s1 ∧
    obj.Slot.set_cap st slot s1 c = ok s2 ∧
    vspace.install_page st ar s2 a lu e' r' as' va' f' at' false = ok (y.2.1, y.2.2))

/-- (gen 8) A `SysError` that is not a lookup failure (x86_64 `PmNoLk`, `P2/InvPmRoA.lean`). -/
def PmNoLk (e : error.SysError) : Prop := ∀ b lf, e ≠ .FailedLookup b lf

variable (st) in
/-- (gen 8) `DpmOutA` with the error arm's `SysError` not a lookup failure when the leaf is a page's (x86_64 `DpmOut2`;
AArch64's decode answers a leaf of another shift with `FailedLookup`). -/
def DpmOutA2 (x : S) (a : A) (t slot : U64) (lu : vspace.PtSlot) (y : (core.result.Result Unit error.Exc) × S × A) :
    Prop :=
  (y.2.1 = x ∧ y.2.2 = a ∧ ∃ se, y.1 = .Err (.Sys se) ∧ (lu.shift = vspace.PAGE_BITS → PmNoLk se)) ∨
  (y.1 = .Ok () ∧ ∃ s1 s2 c e' r' as' va' f' at', sched.set_thread_state st x t sched.TS_RESTART = ok s1 ∧
    obj.Slot.set_cap st slot s1 c = ok s2 ∧
    vspace.install_page st ar s2 a lu e' r' as' va' f' at' false = ok (y.2.1, y.2.2))

variable (st) in
/-- (P2-A64X gen 32) `DpmOutA2` with the slot's new cap a `Frame` cap (the decode writes
`Frame f.ptr f.size f.rights f.is_device true false asid vaddr`). -/
def DpmOutA3 (x : S) (a : A) (t slot : U64) (lu : vspace.PtSlot) (y : (core.result.Result Unit error.Exc) × S × A) :
    Prop :=
  (y.2.1 = x ∧ y.2.2 = a ∧ ∃ se, y.1 = .Err (.Sys se) ∧ (lu.shift = vspace.PAGE_BITS → PmNoLk se)) ∨
  (y.1 = .Ok () ∧ ∃ s1 s2 fp fz fr fd fm fe fa fv e' r' as' va' f' at',
    sched.set_thread_state st x t sched.TS_RESTART = ok s1 ∧
    obj.Slot.set_cap st slot s1 (.Frame fp fz fr fd fm fe fa fv) = ok s2 ∧
    vspace.install_page st ar s2 a lu e' r' as' va' f' at' false = ok (y.2.1, y.2.2))

/-- (P2-A64X gen 32) The `Frame`-cap outcomes are named-error outcomes. -/
theorem dpmOut_ofA3 {x : S} {a : A} {t slot : U64} {lu : vspace.PtSlot}
    {y : (core.result.Result Unit error.Exc) × S × A} (h : DpmOutA3 st ar x a t slot lu y) :
    DpmOutA2 st ar x a t slot lu y := by
  rcases h with h | ⟨h0, s1, s2, fp, fz, fr, fd, fm, fe, fa, fv, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, s1, s2, _, h⟩

/-- (gen 8) The named-error outcomes are outcomes (x86_64 `dpmOut_of2`). -/
theorem dpmOut_ofA2 {x : S} {a : A} {t slot : U64} {lu : vspace.PtSlot}
    {y : (core.result.Result Unit error.Exc) × S × A} (h : DpmOutA2 st ar x a t slot lu y) :
    DpmOutA st ar x a t slot lu y := by
  rcases h with ⟨h1, h2, se, h3, -⟩ | h
  · exact Or.inl ⟨h1, h2, se, h3⟩
  · exact Or.inr h

/-- (gen 8) A page leaf passes the decode's shift test. -/
theorem shift_leafA {lu : vspace.PtSlot} {sh : U64} (h0 : vspace.page_shift .Small = ok sh)
    (hne : (lu.shift != sh) = true) (hs : lu.shift = vspace.PAGE_BITS) : False := by
  unfold vspace.page_shift capability.FrameSize.bits at h0
  have e := ok_inj_ff h0
  subst e
  rw [hs] at hne
  revert hne
  simp [vspace.PAGE_BITS]

set_option hygiene false in
/-- An error leaf of the decode (gen 8: with its error named, `PmNoLk`). -/
local macro "pmleafA" : tactic => `(tactic| (
  try simp only [error.illegal, error.truncated, error.invalid_cap, error.invalid_arg, bind_ok]
  exact (WP.spec_ok _).2 (Or.inl ⟨rfl, rfl, _, rfl, fun _ _ _ h => by cases h⟩)))

set_option hygiene false in
/-- The decode's tail after the walk: the shift test, the entry, the restart, the cap's update, `install_page`. -/
local macro "pmtailA" : tactic => `(tactic| (
  refine spec_ite (fun hne => (WP.spec_ok _).2 (Or.inl ⟨rfl, rfl, _, rfl, fun hs => (shift_leafA hsh0 hne hs).elim⟩))
    (fun _ => ?_)
  refine WP.spec_bind (P0.vspace.rights_readable.p0 _) fun _ _ => ?_
  refine WP.spec_bind (P0.layout.paddr.p0 _) fun _ _ => ?_
  refine WP.spec_bind (P0.vspace.make_user_page.p0 _ _ _ _ _) fun _ _ => ?_
  refine WP.spec_bind (spec_selfA (P0.sched.set_thread_state.p0 st x t _ hS)) fun _ h1 => ?_
  refine WP.spec_bind (spec_selfA (P0.obj.Slot.set_cap.p0 st slot _ _ hS)) fun _ h2 => ?_
  refine WP.spec_bind (spec_selfA (P0.vspace.install_page.p0 st ar _ a _ _ _ _ _ _ _ _ hS hA)) ?_
  rintro ⟨s3, a3⟩ h3
  exact (WP.spec_ok _).2 (Or.inr ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩)))

set_option hygiene false in
/-- After `check_vspace`: the shift, the alignment, the frame cap's ASID / address or the range, then `pmtailA`. -/
local macro "pmbodyA" : tactic => `(tactic| (
  refine WP.spec_bind (spec_selfA (P0.vspace.page_shift.p0 _)) fun _ hsh0 => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine spec_ite (fun _ => by pmleafA) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · refine spec_ite (fun _ => by pmleafA) (fun _ => ?_)
    refine spec_ite (fun _ => by pmleafA) (fun _ => ?_)
    try simp only [hl, bind_ok]
    pmtailA
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (shl_and63u _) fun _ _ => ?_
    try simp only [lift, bind_ok]
    refine spec_ite (fun _ => by pmleafA) (fun _ => ?_)
    refine spec_ite (fun _ => by pmleafA) (fun _ => ?_)
    try simp only [hl, bind_ok]
    pmtailA))

/-- (P2-A64X gen 32; gen 8's `dpm_runA2` proof) **The outcomes of the AArch64 PageMap decode on `st`, no error a
lookup failure, the slot's new cap a `Frame` cap** (x86_64 `dpm_run2`): at the accepted run's state `check_vspace` and
the walk answer `Ok` with a page leaf, so every error is a pure check's. -/
theorem dpm_runA3 (hA : P0.ArchTotal ar) {x : S} {a : A} {length buf : U64} {slot : obj.Slot}
    {ex : Array obj.Slot 3#usize} {fp rt asid va : U64} {mp : Bool} {t x0 root rasid v0 v1 v2 : U64}
    {lu : vspace.PtSlot}
    (hc : sched.cur_thread st x = ok t) (hx0 : vspace.extra ex 0#usize = ok (some x0))
    (ha0 : msg.syscall_arg st x t buf 0#u64 = ok v0) (ha1 : msg.syscall_arg st x t buf 1#u64 = ok v1)
    (ha2 : msg.syscall_arg st x t buf 2#u64 = ok v2)
    (hk : obj.Slot.cap st x0 x = ok (.Pml4 root true rasid))
    (hcv : vspace.check_vspace st x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hl : vspace.lookup_pt_slot st x root v0 = ok lu) :
    vspace.decode_page_map st ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex ⦃ y => DpmOutA3 st ar x a t slot lu y ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vspace.decode_page_map
  simp only [hc, hx0, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => by pmleafA)
  simp only [ha0, ha1, ha2, bind_ok]
  refine WP.spec_bind (P0.capability.Rights.from_word.p0 _) fun _ _ => ?_
  refine WP.spec_bind (P0.capability.mask_vm_rights.p0 _ _) fun _ _ => ?_
  simp only [hk, bind_ok, Bool.false_eq_true, ↓reduceIte, hcv, core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair]
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · pmbodyA
  · pmbodyA

/-- (gen 8) **The outcomes of the AArch64 PageMap decode on `st`, no error a lookup failure** (x86_64 `dpm_run2`;
P2-A64X gen 32: `dpm_runA3` with the cap forgotten, statement unchanged). -/
theorem dpm_runA2 (hA : P0.ArchTotal ar) {x : S} {a : A} {length buf : U64} {slot : obj.Slot}
    {ex : Array obj.Slot 3#usize} {fp rt asid va : U64} {mp : Bool} {t x0 root rasid v0 v1 v2 : U64}
    {lu : vspace.PtSlot}
    (hc : sched.cur_thread st x = ok t) (hx0 : vspace.extra ex 0#usize = ok (some x0))
    (ha0 : msg.syscall_arg st x t buf 0#u64 = ok v0) (ha1 : msg.syscall_arg st x t buf 1#u64 = ok v1)
    (ha2 : msg.syscall_arg st x t buf 2#u64 = ok v2)
    (hk : obj.Slot.cap st x0 x = ok (.Pml4 root true rasid))
    (hcv : vspace.check_vspace st x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hl : vspace.lookup_pt_slot st x root v0 = ok lu) :
    vspace.decode_page_map st ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex ⦃ y => DpmOutA2 st ar x a t slot lu y ⦄ :=
  WP.spec_mono (dpm_runA3 ar hA hc hx0 ha0 ha1 ha2 hk hcv hl) fun _ h => dpmOut_ofA3 ar h

/-- **The outcomes of the AArch64 PageMap decode on `st`** (module docstring). -/
theorem dpm_runA (hA : P0.ArchTotal ar) {x : S} {a : A} {length buf : U64} {slot : obj.Slot}
    {ex : Array obj.Slot 3#usize} {fp rt asid va : U64} {mp : Bool} {t x0 root rasid v0 v1 v2 : U64}
    {lu : vspace.PtSlot}
    (hc : sched.cur_thread st x = ok t) (hx0 : vspace.extra ex 0#usize = ok (some x0))
    (ha0 : msg.syscall_arg st x t buf 0#u64 = ok v0) (ha1 : msg.syscall_arg st x t buf 1#u64 = ok v1)
    (ha2 : msg.syscall_arg st x t buf 2#u64 = ok v2)
    (hk : obj.Slot.cap st x0 x = ok (.Pml4 root true rasid))
    (hcv : vspace.check_vspace st x (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)))
    (hl : vspace.lookup_pt_slot st x root v0 = ok lu) :
    vspace.decode_page_map st ar x a length slot
        { ptr := fp, size := .Small, rights := rt, is_device := false, mapped := mp, is_ept := false, asid,
          vaddr := va } buf ex ⦃ y => DpmOutA st ar x a t slot lu y ⦄ :=
  WP.spec_mono (dpm_runA2 ar hA hc hx0 ha0 ha1 ha2 hk hcv hl) fun _ h => dpmOut_ofA2 ar h

end run

end
end Fl4ProofsA64.P2.E2EP
