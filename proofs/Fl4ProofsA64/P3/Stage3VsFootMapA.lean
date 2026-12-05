/-
P3 (AArch64, merge line, D8 step 4 (a), rest): **write footprints of the frame / page-table map and unmap arms** of
`decode_page_table`, `decode_page_map`, `decode_high_page_map` and `decode_frame`. Pure program facts, as in
`P3/Stage3VsFootA`. The looked-up entry is a **`MapLookA`** word (a result of `lookup_pt_slot` / `ept.lookup_slot` in
the pre-state); its alignment is a lemma hypothesis. New module; no existing statement changed. No named premise.
-/
import Fl4ProofsA64.P3.Stage3VsFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- An entry word that a Stage-1 or Stage-2 lookup in `s` returns. -/
def MapLookA (s : S) (x : U64) : Prop :=
  (∃ root va lu, vspace.lookup_pt_slot st s root va = ok lu ∧ lu.slot = x) ∨
    ∃ root va bits lu, ept.lookup_slot st s root va bits = ok lu ∧ lu.slot = x

variable (st) in
/-- The footprint of an accepted map arm: the caller's Restart, then the invoked slot and one looked-up entry. -/
def MapFootA (s : S) (slot : U64) (s' : S) : Prop :=
  ∃ s1 x, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧ MapLookA st s x ∧
    WritesIn st s1 s' (fun b => SlotWordA slot b ∨ b = x)

theorem residual_neA {residual : core.result.Result Never error.Exc} :
    ∀ x, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame error.Exc) residual = ok x → x ≠ .Ok () := by
  intro x h e
  rcases residual with v | er
  · cases v
  · unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨f, -, hf⟩ := bind_eq_ok h
    rw [← ok_inj_ff hf] at e; cases e

/-- A returned error: the outcome is not `Ok`. -/
theorem retErr_footA {α : Type} {er : error.Exc} {s : S} {a : α} {r : core.result.Result Unit error.Exc × S × α}
    (h : (ok (core.result.Result.Err er, s, a) : Result _) = ok r) (hr : r.1 = .Ok ()) : False := by
  rw [← ok_inj_ff h] at hr; cases hr

/-- **`vspace.install_page`**: only the looked-up entry. -/
theorem install_page_footA {ar : machine.Arch A} {s : S} {a : A} {lu : vspace.PtSlot} {e root asid vaddr attr : U64}
    {f : vspace.FrameCap} {high : Bool} (hal : Aligned lu.slot) {r : S × A}
    (h : vspace.install_page st ar s a lu e root asid vaddr f attr high = ok r) :
    WritesIn st s r.1 (fun b => b = lu.slot) := by
  have two : ∀ s1 s2 : S, ∀ v w : U64, st.write s lu.slot v = ok s1 → st.write s1 lu.slot w = ok s2 →
      WritesIn st s s2 (fun b => b = lu.slot) := fun s1 s2 v w h1 h2 =>
    ((writesIn_writeA hal h1).trans (writesIn_writeA hal h2)).mono (fun _ hb => hb.elim id id)
  unfold vspace.install_page at h
  obtain ⟨old, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact writesIn_writeA hal hs1
    · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨a1, -, h⟩ := bind_eq_ok h
      obtain ⟨a2, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
      rw [← ok_inj_ff h]
      exact two _ _ _ _ hs1 hs2
  · obtain ⟨a1, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rw [← ok_inj_ff h]
    exact writesIn_writeA hal hs1

/-- The shared block of the Stage-1 and high map arms, from the lookup on. -/
theorem pageMap_block_footA {ar : machine.Arch A} {s : S} {a : A} {slot root vaddr shift vm attr rt asid ct : U64}
    {f : vspace.FrameCap} {c : capability.Cap} {high : Bool}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    (hct : sched.cur_thread st s = ok ct) {r : core.result.Result Unit error.Exc × S × A}
    (h : (do
      let lu ← vspace.lookup_pt_slot st s root vaddr
      if lu.shift != shift
      then
        ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
          (error.LookupFault.MissingCapability lu.shift))), s, a)
      else
        let cap_read ← vspace.rights_readable f.rights
        let i7 ← layout.paddr f.ptr
        let e ← vspace.make_user_page i7 vm cap_read attr shift
        let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
        let s2 ← obj.Slot.set_cap st slot s1 c
        let (s3, a1) ← vspace.install_page st ar s2 a lu e rt asid vaddr f attr high
        ok (core.result.Result.Ok (), s3, a1)) = ok r)
    (hr : r.1 = .Ok ()) : MapFootA st s slot r.2.1 := by
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  split at h
  · exact (retErr_footA h hr).elim
  obtain ⟨cr, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨⟨s3, a1⟩, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at hs1
  have look : MapLookA st s lu.slot := Or.inl ⟨_, _, lu, hlu, rfl⟩
  exact ⟨s1, lu.slot, hs1, look,
    (writesIn_setCapA hx hx8 hs2).trans (install_page_footA (hal _ look) hs3)⟩

/-- **`vspace.decode_high_page_map`**. -/
theorem high_page_map_footA {ar : machine.Arch A} {s : S} {a : A} {slot vaddr vm attr : U64}
    {f : vspace.FrameCap} {vcap : capability.Cap}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_high_page_map st ar s a slot f vcap vaddr vm attr = ok r) :
    r.1 = .Ok () → MapFootA st s slot r.2.1 := by
  intro hr
  unfold vspace.decode_high_page_map at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  obtain ⟨rc, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  rcases cf with ⟨root, asid⟩ | residual
  swap
  · exact (errStep_footA residual_neA h hr).elim
  dsimp only at h
  obtain ⟨shift, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · exact (retErr_footA h hr).elim
  split at h
  · split at h
    · exact (errStep_footA invCap_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨i6, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    exact pageMap_block_footA hx hx8 hal hct h hr
  · obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨i6, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    exact pageMap_block_footA hx hx8 hal hct h hr

/-- `ept.map_frame` as a `MapFootA`. -/
theorem eptMapFrame_mapFootA {ar : machine.Arch A} {s : S} {a : A} {root asid ipa vm attr ptr rights masid mva slot : U64}
    {size : capability.FrameSize} {dev : Bool}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : ept.map_frame st ar s a root asid ipa vm attr ptr size rights dev masid mva slot = ok r)
    (hr : r.1 = .Ok ()) : MapFootA st s slot r.2.1 := by
  obtain ⟨bits, lu, s1, hlu, hs1, w⟩ := ept_map_frame_footA hx hx8
    (fun bits lu e => hal _ (Or.inr ⟨_, _, _, lu, e, rfl⟩)) h hr
  exact ⟨s1, lu.slot, hs1, Or.inr ⟨_, _, _, lu, hlu, rfl⟩, w⟩

/-- The Stage-1 arm of `decode_page_map` after `check_vspace`. -/
theorem pageMap_s1_footA {ar : machine.Arch A} {s : S} {a : A} {slot vaddr vm attr ct : U64}
    {f : vspace.FrameCap} {vcap : capability.Cap}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    (hct : sched.cur_thread st s = ok ct) {r : core.result.Result Unit error.Exc × S × A}
    (h : (do
      let r1 ← vspace.check_vspace st s vcap 1#u64
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (root, asid) := val
        let shift ← vspace.page_shift f.size
        let i ← lift (shift &&& 63#u64)
        let i1 ← 1#u64 <<< i
        let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
        let i3 ← lift (vaddr &&& i2)
        if i3 != 0#u64
        then
          ok (core.result.Result.Err (error.Exc.Sys error.SysError.AlignmentError), s, a)
        else
          if f.asid != 0#u64
          then
            if f.asid != asid
            then let r2 ← error.invalid_cap Unit 1#u64
                 ok (r2, s, a)
            else
              if f.vaddr != vaddr
              then let r2 ← error.invalid_arg Unit 0#u64
                   ok (r2, s, a)
              else
                let lu ← vspace.lookup_pt_slot st s root vaddr
                if lu.shift != shift
                then
                  ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
                    (error.LookupFault.MissingCapability lu.shift))), s, a)
                else
                  let cap_read ← vspace.rights_readable f.rights
                  let i4 ← layout.paddr f.ptr
                  let e ← vspace.make_user_page i4 vm cap_read attr shift
                  let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
                  let s2 ← obj.Slot.set_cap st slot s1
                    (capability.Cap.Frame f.ptr f.size f.rights f.is_device true false asid vaddr)
                  let (s3, a1) ← vspace.install_page st ar s2 a lu e root asid vaddr f attr false
                  ok (core.result.Result.Ok (), s3, a1)
          else
            let i4 ← lift (shift &&& 63#u64)
            let i5 ← 1#u64 <<< i4
            let i6 ← lift (core.num.U64.wrapping_sub i5 1#u64)
            let last ← lift (core.num.U64.wrapping_add vaddr i6)
            if last > fl4_abi.consts.USER_TOP
            then let r2 ← error.invalid_arg Unit 0#u64
                 ok (r2, s, a)
            else
              if last < vaddr
              then let r2 ← error.invalid_arg Unit 0#u64
                   ok (r2, s, a)
              else
                let lu ← vspace.lookup_pt_slot st s root vaddr
                if lu.shift != shift
                then
                  ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
                    (error.LookupFault.MissingCapability lu.shift))), s, a)
                else
                  let cap_read ← vspace.rights_readable f.rights
                  let i7 ← layout.paddr f.ptr
                  let e ← vspace.make_user_page i7 vm cap_read attr shift
                  let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
                  let s2 ← obj.Slot.set_cap st slot s1
                    (capability.Cap.Frame f.ptr f.size f.rights f.is_device true false asid vaddr)
                  let (s3, a1) ← vspace.install_page st ar s2 a lu e root asid vaddr f attr false
                  ok (core.result.Result.Ok (), s3, a1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Exc) residual
        ok (r2, s, a)) = ok r)
    (hr : r.1 = .Ok ()) : MapFootA st s slot r.2.1 := by
  obtain ⟨rc, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  rcases cf with ⟨root, asid⟩ | residual
  swap
  · exact (errStep_footA residual_neA h hr).elim
  dsimp only at h
  obtain ⟨shift, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · exact (retErr_footA h hr).elim
  split at h
  · split at h
    · exact (errStep_footA invCap_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    exact pageMap_block_footA hx hx8 hal hct h hr
  · obtain ⟨i4, -, h⟩ := bind_eq_ok h
    obtain ⟨i5, -, h⟩ := bind_eq_ok h
    obtain ⟨i6, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    split at h
    · exact (errStep_footA invArg_neA h hr).elim
    exact pageMap_block_footA hx hx8 hal hct h hr

/-- **`decode_page_map`** (Stage-2, high and Stage-1 targets). -/
theorem page_map_footA {ar : machine.Arch A} {s : S} {a : A} {length slot buf : U64} {f : vspace.FrameCap}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_page_map st ar s a length slot f buf ex = ok r) :
    r.1 = .Ok () → MapFootA st s slot r.2.1 := by
  intro hr
  unfold vspace.decode_page_map at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  rcases o with _ | x
  · exact (errStep_footA trunc_neA h hr).elim
  dsimp only at h
  by_cases hl : length >= 3#u64
  swap
  · rw [if_neg hl] at h; exact (errStep_footA trunc_neA h hr).elim
  rw [if_pos hl] at h
  obtain ⟨vaddr, -, h⟩ := bind_eq_ok h
  obtain ⟨rm, -, h⟩ := bind_eq_ok h
  obtain ⟨attr, -, h⟩ := bind_eq_ok h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  obtain ⟨vm, -, h⟩ := bind_eq_ok h
  obtain ⟨vcap, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    obtain ⟨cf, -, h⟩ := bind_eq_ok h
    rcases cf with ⟨root, asid⟩ | residual
    swap
    · exact (errStep_footA residual_neA h hr).elim
    change (if (f.asid != 0#u64) = true then
        if f.is_ept = true then
          ept.map_frame st ar s a root asid vaddr vm attr f.ptr f.size f.rights f.is_device f.asid f.vaddr slot
        else do
          let r2 ← error.invalid_cap Unit 1#u64
          ok (r2, s, a)
      else
        ept.map_frame st ar s a root asid vaddr vm attr f.ptr f.size f.rights f.is_device f.asid f.vaddr slot) = ok r at h
    by_cases ha : (f.asid != 0#u64) = true
    · rw [if_pos ha] at h
      by_cases he : f.is_ept = true
      · rw [if_pos he] at h; exact eptMapFrame_mapFootA hx hx8 hal h hr
      · rw [if_neg he] at h; exact (errStep_footA invCap_neA h hr).elim
    · rw [if_neg ha] at h; exact eptMapFrame_mapFootA hx hx8 hal h hr
  rw [if_neg hb] at h
  by_cases ha : (f.asid != 0#u64) = true
  · rw [if_pos ha] at h
    by_cases he : f.is_ept = true
    · rw [if_pos he] at h; exact (errStep_footA invCap_neA h hr).elim
    rw [if_neg he] at h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    by_cases h1 : b1 = true
    · rw [if_pos h1] at h; exact high_page_map_footA hx hx8 hal h hr
    · rw [if_neg h1] at h; exact pageMap_s1_footA hx hx8 hal hct h hr
  · rw [if_neg ha] at h
    obtain ⟨b1, -, h⟩ := bind_eq_ok h
    by_cases h1 : b1 = true
    · rw [if_pos h1] at h; exact high_page_map_footA hx hx8 hal h hr
    · rw [if_neg h1] at h; exact pageMap_s1_footA hx hx8 hal hct h hr

/-- **The `ARMPageTableMap` arm of `decode_page_table`** (Stage-2, high and Stage-1 targets). -/
theorem pt_map_footA {ar : machine.Arch A} {s : S} {a : A} {length slot buf ptr asid vaddr : U64} {mapped : Bool}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64)) (hal : ∀ x, MapLookA st s x → Aligned x)
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length slot
      (.PageTable ptr mapped asid vaddr) buf ex = ok r) :
    r.1 = .Ok () → MapFootA st s slot r.2.1 := by
  intro hr
  unfold vspace.decode_page_table at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  dsimp only at h
  have ne : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  rw [if_neg ne, if_neg (by simp)] at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  rcases o with _ | x
  · exact (errStep_footA trunc_neA h hr).elim
  dsimp only at h
  by_cases hl : length >= 2#u64
  swap
  · rw [if_neg hl] at h; exact (errStep_footA trunc_neA h hr).elim
  rw [if_pos hl] at h
  split at h
  · exact (errStep_footA invCap_neA h hr).elim
  obtain ⟨va, -, h⟩ := bind_eq_ok h
  obtain ⟨vcap, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    obtain ⟨⟨r1, s1⟩, hm, h⟩ := bind_eq_ok h
    rw [← ok_inj_ff h] at hr ⊢
    obtain ⟨root, lu, s2, hlu, hs2, w⟩ := map_high_pt_footA hx hx8
      (fun _ lu e => hal _ (Or.inl ⟨_, _, lu, e, rfl⟩)) hm hr
    exact ⟨s2, lu.slot, hs2, Or.inl ⟨_, _, lu, hlu, rfl⟩, w⟩
  rw [if_neg hb] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  by_cases h1 : b1 = true
  swap
  · rw [if_neg h1] at h; exact (errStep_footA invCap_neA h hr).elim
  rw [if_pos h1] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  by_cases h2 : b2 = true
  · rw [if_pos h2] at h
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    obtain ⟨cf, -, h⟩ := bind_eq_ok h
    rcases cf with ⟨root, asid1⟩ | residual
    swap
    · exact (errStep_footA residual_neA h hr).elim
    dsimp only at h
    obtain ⟨bits, lu, s1, -, hlu, hs1, w⟩ := ept_map_table_footA hx hx8
      (fun bits lu _ e => hal _ (Or.inr ⟨_, _, _, lu, e, rfl⟩)) h hr
    exact ⟨s1, lu.slot, hs1, Or.inr ⟨_, _, _, lu, hlu, rfl⟩, w⟩
  rw [if_neg h2] at h
  split at h
  · exact (errStep_footA invArg_neA h hr).elim
  obtain ⟨r1, -, h⟩ := bind_eq_ok h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  rcases cf with ⟨root, asid1⟩ | residual
  swap
  · exact (errStep_footA residual_neA h hr).elim
  dsimp only at h
  obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
  split at h
  · exact (retErr_footA h hr).elim
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  split at h
  · exact (retErr_footA h hr).elim
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  obtain ⟨base, -, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨i7, -, h⟩ := bind_eq_ok h
  obtain ⟨i8, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at hs1
  have look : MapLookA st s lu.slot := Or.inl ⟨_, _, lu, hlu, rfl⟩
  exact ⟨s1, lu.slot, hs1, look, (writesIn_setCapA hx hx8 hs2).trans (writesIn_writeA (hal _ look) hs3)⟩

/-- **The `ARMPageUnmap` arm of `decode_frame`**: after the Restart, the entry an unmap walk found, then the invoked
slot. The unmap's own footprint is `ept_unmap_footA` / `unmap_page_footA`. -/
theorem frame_unmap_shapeA {ar : machine.Arch A} {s : S} {a : A} {length slot buf : U64} {cap : capability.Cap}
    {f : vspace.FrameCap} {call : Bool} {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hf : vspace.as_frame cap = ok (some f)) (hx : Aligned slot) (hx8 : Aligned (wa slot 8#u64))
    {r : core.result.Result Unit error.Exc × S × A}
    (h : vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot cap call buf ex = ok r) :
    r.1 = .Ok () → ∃ s1 s2 : S, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      (s2 = s1 ∨
        (∃ i a1, capability.FrameSize.bits f.size = ok i ∧
          ept.unmap st ar s1 a f.asid f.vaddr f.ptr i false = ok (s2, a1)) ∨
        ∃ a1, vspace.unmap_page st ar s1 a f.size f.asid f.vaddr f.ptr = ok (s2, a1)) ∧
      WritesIn st s2 r.2.1 (SlotWordA slot) := by
  intro hr
  unfold vspace.decode_frame at h
  rw [hf] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff ho] at h
  try dsimp only at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  have ne : fl4_abi.label.ARMPageUnmap ≠ fl4_abi.label.ARMPageMap := by
    unfold fl4_abi.label.ARMPageUnmap fl4_abi.label.ARMPageMap; decide
  rw [if_neg ne, if_pos rfl] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  rw [← ok_inj_ff hct] at hs1
  obtain ⟨⟨s2, a1⟩, hs2, h⟩ := bind_eq_ok h
  try dsimp only at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
  rw [← ok_inj_ff h]
  refine ⟨s1, s2, hs1, ?_, writesIn_setCapA hx hx8 hs3⟩
  have same : (ok (s1, a) : Result (S × A)) = ok (s2, a1) → s2 = s1 := fun e => by
    have := ok_inj_ff e
    simp only [Prod.mk.injEq] at this
    exact this.1.symm
  split at hs2
  · split at hs2
    · split at hs2
      · obtain ⟨i, hi, hs2⟩ := bind_eq_ok hs2
        exact Or.inr (Or.inl ⟨i, a1, hi, hs2⟩)
      · exact Or.inr (Or.inr ⟨a1, hs2⟩)
    · exact Or.inl (same hs2)
  · exact Or.inl (same hs2)

end

end

end Fl4ProofsA64.P3
