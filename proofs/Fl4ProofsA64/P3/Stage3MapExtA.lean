/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **shared facts for the Ext (Stage-2 / high-window)
`ARMPageMap` arm**.

* `ept_map_invA` / `hi_map_invA`: what a successful FL4 `ept::map_frame` / `decode_high_page_map` did (the lookup, the
  descriptor, the restart, the cap write, the install), by inverting the code.
* `s2At_memA` / `hiMap_memA`: the shape of the spec decode's successful outcome.
* `extWrite_vsA`: **any** Ext slot write is a `VsSpecA` step that keeps data pages (`P3/Stage3UnmapExtSpecA` shows
  this for invalid entries only).
* `vsTyR_frameMapA`: the record's Stage-1 typing across P1's exact frame map (every root kind).
* `UnmPtSpecA.ofFootWrA`: **J9 across one *valid* write into a footprint word** (a Stage-2 page or a window page).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmFrMapA
import Fl4ProofsA64.P3.Stage3ArmFrUnmXA
import Fl4ProofsA64.P3.ExtMapFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

private theorem err_ne_okA {r1 : core.result.Result Unit error.Exc} {x : error.Exc} {s s3 : S} {a a3 : A}
    (h1 : r1 = core.result.Result.Err x)
    (h : (ok (r1, s, a) : Result _) = ok (core.result.Result.Ok (), s3, a3)) : False := by
  have := ok_inj_ff h
  rw [h1] at this
  simp at this

/-- **A successful `ept::map_frame`** (module docstring). -/
theorem ept_map_invA {ar : machine.Arch A} {s s3 : S} {a a3 : A} {root asid ipa vm attr fp rt asid0 va0 : U64}
    {sz : capability.FrameSize} {dev : Bool} {sl : U64}
    (h : ept.map_frame st ar s a root asid ipa vm attr fp sz rt dev asid0 va0 sl =
      ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (shift ipaB : U64) (lu : ept.S2Slot) (cr : Bool) (pa ew : U64) (s1 s2 : S),
      sz.bits = ok shift ∧ ar.s2_ipa_bits a = ok ipaB ∧ ept.lookup_slot st s root ipa ipaB = ok lu ∧
      lu.shift = shift ∧ vspace.rights_readable rt = ok cr ∧ layout.paddr fp = ok pa ∧
      ept.make_s2_leaf pa vm cr attr shift = ok ew ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64)
        (if ew = 0#u64 then 0#u64 else asid) (if ew = 0#u64 then 0#u64 else ipa)) = ok s2 ∧
      ept.install_s2_leaf st ar s2 a lu ew root asid ipa fp dev attr = ok (s3, a3) := by
  unfold ept.map_frame at h
  obtain ⟨shift, hsh, h⟩ := bind_eq_ok h
  obtain ⟨ipaB, hib, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · exact (err_ne_okA rfl h).elim
  have tail : ∀ (X : Result (core.result.Result Unit error.Exc × S × A)),
      X = (do
        let lu ← ept.lookup_slot st s root ipa ipaB
        if lu.shift != shift then
          ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
            (error.LookupFault.MissingCapability lu.shift))), s, a)
        else do
          let cap_read ← vspace.rights_readable rt
          let i4 ← layout.paddr fp
          let e ← ept.make_s2_leaf i4 vm cap_read attr shift
          let ct ← sched.cur_thread st s
          let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
          if e != 0#u64 then
            if e != 0#u64 then do
              let s2 ← obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (e != 0#u64) (e != 0#u64) asid ipa)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
            else do
              let s2 ← obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (e != 0#u64) (e != 0#u64) asid 0#u64)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
          else
            if e != 0#u64 then do
              let s2 ← obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (e != 0#u64) (e != 0#u64) 0#u64 ipa)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
            else do
              let s2 ← obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (e != 0#u64) (e != 0#u64) 0#u64 0#u64)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu e root asid ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)) →
      X = ok (core.result.Result.Ok (), s3, a3) →
      ∃ (shift' ipaB' : U64) (lu : ept.S2Slot) (cr : Bool) (pa ew : U64) (s1 s2 : S),
        sz.bits = ok shift' ∧ ar.s2_ipa_bits a = ok ipaB' ∧ ept.lookup_slot st s root ipa ipaB' = ok lu ∧
        lu.shift = shift' ∧ vspace.rights_readable rt = ok cr ∧ layout.paddr fp = ok pa ∧
        ept.make_s2_leaf pa vm cr attr shift' = ok ew ∧
        sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
        obj.Slot.set_cap st sl s1 (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64)
          (if ew = 0#u64 then 0#u64 else asid) (if ew = 0#u64 then 0#u64 else ipa)) = ok s2 ∧
        ept.install_s2_leaf st ar s2 a lu ew root asid ipa fp dev attr = ok (s3, a3) := by
    intro X hX h
    rw [hX] at h
    obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
    split at h
    · exact (err_ne_okA rfl h).elim
    rename_i hne
    have hls : lu.shift = shift := UScalar.eq_of_val_eq (by simpa using hne)
    obtain ⟨cr, hcr, h⟩ := bind_eq_ok h
    obtain ⟨pa, hpa, h⟩ := bind_eq_ok h
    obtain ⟨ew, hew, h⟩ := bind_eq_ok h
    obtain ⟨ct, hct, h⟩ := bind_eq_ok h
    rw [cur_thread_ok] at hct
    obtain rfl := ok_inj_ff hct
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    refine ⟨shift, ipaB, lu, cr, pa, ew, s1, ?_⟩
    have fin : ∀ (c : capability.Cap), (do
          let s2 ← obj.Slot.set_cap st sl s1 c
          let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid ipa fp dev attr
          ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a1)) =
            ok (core.result.Result.Ok (), s3, a3) →
        ∃ s2, obj.Slot.set_cap st sl s1 c = ok s2 ∧
          ept.install_s2_leaf st ar s2 a lu ew root asid ipa fp dev attr = ok (s3, a3) := by
      intro c h
      obtain ⟨s2, h2, h⟩ := bind_eq_ok h
      obtain ⟨⟨t3, b3⟩, h3, h⟩ := bind_eq_ok h
      have := ok_inj_ff h
      simp only [Prod.mk.injEq, true_and] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨s2, h2, h3⟩
    by_cases hz : ew = 0#u64
    · have hb : (ew != 0#u64) = false := by simp [hz]
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s2, h2, h3⟩ := fin _ h
      exact ⟨s2, hsh, hib, hlu, hls, hcr, hpa, hew, hs1, by simp only [hb, if_pos hz]; exact h2, h3⟩
    · have hb : (ew != 0#u64) = true := bne_iff_ne.2 hz
      simp only [hb, ↓reduceIte] at h
      obtain ⟨s2, h2, h3⟩ := fin _ h
      exact ⟨s2, hsh, hib, hlu, hls, hcr, hpa, hew, hs1, by simp only [hb, if_neg hz]; exact h2, h3⟩
  split at h
  · split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    exact tail _ rfl h
  · obtain ⟨x1, -, h⟩ := bind_eq_ok h
    obtain ⟨x2, -, h⟩ := bind_eq_ok h
    obtain ⟨x3, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    obtain ⟨lim, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    exact tail _ rfl h


/-- **A successful `decode_high_page_map`** (module docstring). -/
theorem hi_map_invA {ar : machine.Arch A} {s s3 : S} {a a3 : A} {vaddr vm attr : U64} {sl : U64}
    {f : vspace.FrameCap} {vcap : capability.Cap}
    (h : vspace.decode_high_page_map st ar s a sl f vcap vaddr vm attr = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (root asid shift : U64) (lu : vspace.PtSlot) (cr : Bool) (pa ew : U64) (s1 s2 : S),
      vspace.check_high_vspace st s vcap 1#u64 = ok (core.result.Result.Ok (root, asid)) ∧
      vspace.page_shift f.size = ok shift ∧ vspace.lookup_pt_slot st s root vaddr = ok lu ∧ lu.shift = shift ∧
      vspace.rights_readable f.rights = ok cr ∧ layout.paddr f.ptr = ok pa ∧
      vspace.make_user_page pa vm cr attr shift = ok ew ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      obj.Slot.set_cap st sl s1 (.Frame f.ptr f.size f.rights f.is_device true false asid vaddr) = ok s2 ∧
      vspace.install_page st ar s2 a lu ew 0#u64 asid vaddr f attr true = ok (s3, a3) := by
  unfold vspace.decode_high_page_map at h
  obtain ⟨ct, hct, h⟩ := bind_eq_ok h
  rw [cur_thread_ok] at hct
  obtain rfl := ok_inj_ff hct
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with ⟨root, asid⟩ | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := ok_inj_ff hcf
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h
    first
      | exact (err_ne_okA rfl h).elim
      | (obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
         first
           | exact (err_ne_okA (ok_inj_ff hr1).symm h).elim
           | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at hr1
              exact (err_ne_okA (ok_inj_ff hr1).symm h).elim))
      | (have := ok_inj_ff h
         simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at this)
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  obtain rfl := ok_inj_ff hcf
  simp only at h
  obtain ⟨shift, hsh, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · exact (err_ne_okA rfl h).elim
  have tail : ∀ (X : Result (core.result.Result Unit error.Exc × S × A)),
      X = (do
        let lu ← vspace.lookup_pt_slot st s root vaddr
        if lu.shift != shift then
          ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false
            (error.LookupFault.MissingCapability lu.shift))), s, a)
        else do
          let cap_read ← vspace.rights_readable f.rights
          let i7 ← layout.paddr f.ptr
          let e ← vspace.make_user_page i7 vm cap_read attr shift
          let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s2 ← obj.Slot.set_cap st sl s1 (.Frame f.ptr f.size f.rights f.is_device true false asid vaddr)
          let (s3, a1) ← vspace.install_page st ar s2 a lu e 0#u64 asid vaddr f attr true
          ok (core.result.Result.Ok (), s3, a1)) →
      X = ok (core.result.Result.Ok (), s3, a3) →
      ∃ (root' asid' shift' : U64) (lu : vspace.PtSlot) (cr : Bool) (pa ew : U64) (s1 s2 : S),
        vspace.check_high_vspace st s vcap 1#u64 = ok (core.result.Result.Ok (root', asid')) ∧
        vspace.page_shift f.size = ok shift' ∧ vspace.lookup_pt_slot st s root' vaddr = ok lu ∧ lu.shift = shift' ∧
        vspace.rights_readable f.rights = ok cr ∧ layout.paddr f.ptr = ok pa ∧
        vspace.make_user_page pa vm cr attr shift' = ok ew ∧
        sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
        obj.Slot.set_cap st sl s1 (.Frame f.ptr f.size f.rights f.is_device true false asid' vaddr) = ok s2 ∧
        vspace.install_page st ar s2 a lu ew 0#u64 asid' vaddr f attr true = ok (s3, a3) := by
    intro X hX h
    rw [hX] at h
    obtain ⟨lu, hlu, h⟩ := bind_eq_ok h
    split at h
    · exact (err_ne_okA rfl h).elim
    rename_i hne
    have hls : lu.shift = shift := UScalar.eq_of_val_eq (by simpa using hne)
    obtain ⟨cr, hcr, h⟩ := bind_eq_ok h
    obtain ⟨pa, hpa, h⟩ := bind_eq_ok h
    obtain ⟨ew, hew, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨s2, h2, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, b3⟩, h3, h⟩ := bind_eq_ok h
    have := ok_inj_ff h
    simp only [Prod.mk.injEq, true_and] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨root, asid, shift, lu, cr, pa, ew, s1, s2, hr, hsh, hlu, hls, hcr, hpa, hew, hs1, h2, h3⟩
  split at h
  · split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    obtain ⟨x1, -, h⟩ := bind_eq_ok h
    obtain ⟨x2, -, h⟩ := bind_eq_ok h
    obtain ⟨x3, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    exact tail _ rfl h
  · obtain ⟨x1, -, h⟩ := bind_eq_ok h
    obtain ⟨x2, -, h⟩ := bind_eq_ok h
    obtain ⟨x3, -, h⟩ := bind_eq_ok h
    obtain ⟨last, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    split at h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      exact (err_ne_okA (ok_inj_ff hr).symm h).elim
    exact tail _ rfl h

end

/-! ## The spec side -/

section
variable {α β σt εt : Type}

/-- A successful outcome of a bind comes through a successful outcome of the first computation. -/
theorem mem_bind_invD {m : NonDetE σt εt α} {f : α → NonDetE σt εt β} {s s' : σt} {b : β}
    (h : (Except.ok b, s') ∈ ((m >>= f).run s).1) :
    ∃ a s1, (Except.ok a, s1) ∈ (m.run s).1 ∧ (Except.ok b, s') ∈ ((f a).run s1).1 := by
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := h
  rcases r with e | a
  · have := Set.mem_singleton_iff.1 h2
    simp at this
  · exact ⟨a, s1, h1, h2⟩

/-- A throwing `whenE` / `unlessE` keeps the state when it succeeds. -/
theorem mem_when_invD {P : Prop} [Decidable P] {e : εt} {s s' : σt} {u : Unit}
    (h : (Except.ok u, s') ∈ ((NonDetE.whenE P (NonDetE.throwError e)).run s).1) : s' = s := by
  unfold NonDetE.whenE at h
  split at h
  · have := Set.mem_singleton_iff.1 h
    simp at this
  · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2

theorem mem_unless_invD {P : Prop} [Decidable P] {e : εt} {s s' : σt} {u : Unit}
    (h : (Except.ok u, s') ∈ ((NonDetE.unlessE P (NonDetE.throwError e)).run s).1) : s' = s := by
  unfold NonDetE.unlessE at h
  split at h
  · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
  · have := Set.mem_singleton_iff.1 h
    simp at this

theorem mem_gets_invD {g : σt → α} {s s' : σt} {x : α}
    (h : (Except.ok x, s') ∈ ((NonDetE.liftE (ε := εt) (NonDet.gets g)).run s).1) : s' = s ∧ x = g s := by
  rw [liftE_runA (m := NonDet.gets g) (a := g s) (s := s) (s' := s) rfl] at h
  have := Prod.mk.inj (Set.mem_singleton_iff.1 h)
  exact ⟨this.2, Except.ok.inj this.1⟩

end

theorem checkAlign_keepA {sz : VMPageSize} {va : Fl4SpecA64.VSpaceRef} {s s' : State Unit} {u : Unit}
    (h : (Except.ok u, s') ∈ ((checkVpAlignment (Z := Unit) sz va).run s).1) : s' = s := by
  unfold checkVpAlignment at h
  first
    | exact mem_unless_invD h
    | exact mem_when_invD h

private theorem s2Tail_memA {cte : CslotPtr} {p : Fl4SpecA64.ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool}
    {r : Fl4SpecA64.ObjRef} {asid : Asid} {va rm attr : Data} {σ σ' : State Unit} {iv : ExtVSpaceInvocation}
    (h : (Except.ok iv, σ') ∈ (((do
        let pos ← NonDetE.liftE <| NonDet.gets fun s : State Unit => extLookupSlot s s2Geom r va
        NonDetE.unlessE (pos.shift = pageBitsForSize sz) <|
          NonDetE.throwError (.failedLookup false (.missingCapability pos.shift))
        let vm := maskVmRights R (dataToRights rm)
        if vm = ∅ then
          NonDetE.returnOk <| .map (.frameCap p R sz dev none) cte .invalidPTE pos.slot
        else
          NonDetE.returnOk <| .map (.ext (.stage2FrameCap p R sz dev (some (asid, va)))) cte
            (makeUserPte (addrFromPPtr p) (attribsFromWord attr) vm R sz) pos.slot) :
          SEMonad Unit ExtVSpaceInvocation).run σ).1) :
    (maskVmRights R (dataToRights rm) = ∅ ∧
        iv = .map (.frameCap p R sz dev none) cte .invalidPTE (extLookupSlot σ s2Geom r va).slot) ∨
      (maskVmRights R (dataToRights rm) ≠ ∅ ∧
        iv = .map (.ext (.stage2FrameCap p R sz dev (some (asid, va)))) cte
          (makeUserPte (addrFromPPtr p) (attribsFromWord attr) (maskVmRights R (dataToRights rm)) R sz)
          (extLookupSlot σ s2Geom r va).slot) := by
  obtain ⟨pos, s2, h1, h⟩ := mem_bind_invD h
  obtain ⟨e2, rfl⟩ := mem_gets_invD h1
  subst e2
  obtain ⟨u3, s3, h3, h⟩ := mem_bind_invD h
  obtain rfl := mem_unless_invD h3
  dsimp only at h
  split at h
  · rename_i hv
    exact Or.inl ⟨hv, Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1⟩
  · rename_i hv
    exact Or.inr ⟨hv, Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1⟩

/-- **The successful outcome of `decodeS2PageMapAt`**: a `map` of the looked-up slot. -/
theorem s2At_memA {cte : CslotPtr} {p : Fl4SpecA64.ObjRef} {R : CapRights} {sz : VMPageSize} {dev : Bool}
    {mapped : Option (Asid × Fl4SpecA64.VSpaceRef)} {r : Fl4SpecA64.ObjRef} {asid : Asid} {va rm attr : Data}
    {σ σ' : State Unit} {iv : ExtVSpaceInvocation}
    (h : (Except.ok iv, σ') ∈ ((decodeS2PageMapAt (Z := Unit) cte p R sz dev mapped r asid va rm attr).run σ).1) :
    (maskVmRights R (dataToRights rm) = ∅ ∧
        iv = .map (.frameCap p R sz dev none) cte .invalidPTE (extLookupSlot σ s2Geom r va).slot) ∨
      (maskVmRights R (dataToRights rm) ≠ ∅ ∧
        iv = .map (.ext (.stage2FrameCap p R sz dev (some (asid, va)))) cte
          (makeUserPte (addrFromPPtr p) (attribsFromWord attr) (maskVmRights R (dataToRights rm)) R sz)
          (extLookupSlot σ s2Geom r va).slot) := by
  unfold decodeS2PageMapAt at h
  obtain ⟨u0, s0, h0, g⟩ := mem_bind_invD h
  clear h
  obtain rfl := checkAlign_keepA h0
  cases mapped with
  | some w =>
    obtain ⟨asid', va'⟩ := w
    dsimp only at g
    obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
    obtain rfl := mem_when_invD h1
    obtain ⟨u2, s2, h2, g2⟩ := mem_bind_invD g1
    obtain rfl := mem_when_invD h2
    exact s2Tail_memA g2
  | none =>
    dsimp only at g
    obtain ⟨u1, s1, h1, g1⟩ := mem_bind_invD g
    obtain rfl := mem_when_invD h1
    exact s2Tail_memA g1

/-! ## Any Ext slot write is a `VsSpecA` step -/

/-- **Any Ext table-slot write** changes only a table / root object, to one of the same kind: a `VsSpecA` step that
keeps data pages. -/
theorem extWrite_vsA (σ : State Unit) (sl : ExtSlot) (pte : PTE) :
    VsSpecA σ (extSlotWriteX σ sl pte) ∧
      ∀ q dv pg, σ.kheap q = some (.archObj (.dataPage dv pg)) →
        (extSlotWriteX σ sl pte).kheap q = some (.archObj (.dataPage dv pg)) := by
  have kh : ∀ q, (extSlotWriteX σ sl pte).kheap q = σ.kheap q ∨ ∃ o o', σ.kheap q = some (.archObj o) ∧
      (extSlotWriteX σ sl pte).kheap q = some (.archObj o') ∧ (∀ v, o ≠ .vcpu v) ∧ (∀ v, o' ≠ .vcpu v) ∧
      (∀ dv pg, o ≠ .dataPage dv pg) := fun q => by
    show extSlotKhX σ sl pte q = σ.kheap q ∨ ∃ o o', σ.kheap q = some (.archObj o) ∧
      extSlotKhX σ sl pte q = some (.archObj o') ∧ (∀ v, o ≠ .vcpu v) ∧ (∀ v, o' ≠ .vcpu v) ∧
      (∀ dv pg, o ≠ .dataPage dv pg)
    cases sl with
    | root r i =>
      cases ho : extObjAt σ r with
      | none => exact Or.inl (by simp only [extSlotKhX, ho])
      | some o =>
        have e : extSlotKhX σ (.root r i) pte =
            Function.update σ.kheap r (some (.archObj (.ext (o.setEntry i pte)))) := by
          simp only [extSlotKhX, ho]
        rw [e]
        by_cases hq : q = r
        · subst hq
          have hk : σ.kheap q = some (.archObj (.ext o)) := extObjAt_someX.1 ho
          exact Or.inr ⟨_, .ext (o.setEntry i pte), hk, Function.update_self _ _ _,
            fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact Or.inl (Function.update_of_ne hq _ _)
    | pt p =>
      cases hk : σ.kheap (tableBase .normalPtT p) with
      | none => exact Or.inl (by simp only [extSlotKhX, hk])
      | some ko =>
        cases ko with
        | archObj ao =>
          cases ao with
          | pageTable t =>
            have e : extSlotKhX σ (.pt p) pte = Function.update σ.kheap (tableBase .normalPtT p)
                (some (.archObj (.pageTable (ptUpd t (tableIndex .normalPtT p) pte)))) := by
              simp only [extSlotKhX, hk]
            rw [e]
            by_cases hq : q = tableBase .normalPtT p
            · subst hq
              exact Or.inr ⟨_, .pageTable (ptUpd t (tableIndex .normalPtT p) pte), hk, Function.update_self _ _ _,
                fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
            · exact Or.inl (Function.update_of_ne hq _ _)
          | _ => exact Or.inl (by simp only [extSlotKhX, hk])
        | _ => exact Or.inl (by simp only [extSlotKhX, hk])
  refine ⟨VsSpecA.of_qvA (vmA_refl _) (fun q => (kh q).imp_right fun ⟨o, o', a, b, c, d, _⟩ => ⟨o, o', a, b, c, d⟩)
    rfl, fun q dv pg h => ?_⟩
  rcases kh q with e | ⟨o, o', a, -, -, -, n⟩
  · exact e.trans h
  · rw [h] at a
    have := Option.some.inj a
    injection this with h4
    exact absurd h4.symm (n _ _)

/-! ## The record's typing across an exact frame map, and J9 across a valid footprint write -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The record's narrowed Stage-1 typing across P1's exact frame map** (`S1aFrameMap`, any root kind): the written
descriptor is no table descriptor of a reachable table (`S1aR2.mapStage1Source`, through the J7 witness's reach). -/
theorem vsTyR_frameMapA {H : Heap} {OS Pt Pp PpJ Tb TbJ Hr Te Kt : Set U64} {Lv LvJ Re bits : U64 → Nat}
    {n tag slot : U64} {s q : S} {f : vspace.FrameCap}
    (h : S1aR2 st H OS Pt PpJ TbJ Hr Te Kt LvJ Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (hJ : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (hpools : PoolSet st Pp s ⊆ PoolSet st PpJ s) (ev : S1aFrameMap st OS Pt PpJ n tag s q slot f) :
    L.ksb q = L.ksb s ∧ VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ Tb Lv q ∧
      utVsPtA st Pp Tb Lv q ⊆ utVsPtA st Pp Tb Lv s := by
  obtain ⟨asid, va, addr, word, sh, _, selected, _, _, _, leaf, write⟩ := ev.edit
  obtain ⟨tab, pools⟩ := write.keepAsid h heap kinds ptKs selected
  have shape : word = 0#u64 ∨ s1aLeafValid word sh.val := leaf.imp And.left And.left
  have toff : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem q (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) := fun o o1 o2 o3 => by
    have := tab.off o1 o2 o3
    rwa [write.base] at this
  have kAs : ∀ b, AsW (L.ksb s) b → L.mem q b = L.mem s b := fun b ⟨o, o1, o2, o3, e⟩ => by
    rw [e]; exact toff o o1 o2 o3
  have ep : PoolSet st Pp q = PoolSet st Pp s := PoolSet.keepAsA write.base kAs
  have kP : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = L.mem s (wa p o) :=
    fun p hp o o1 o2 => pools p (hpools hp) o o1 o2
  have br : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p →
      VsReach st (PoolSet st PpJ s) ∅ LvJ s p ∧ p ∈ Tb ∧ p ∈ TbJ ∧ LvJ p = Lv p :=
    fun p r => vsReach_bridgeA hJ h.core.stage1 hpools r
  have edge : ∀ p, VsReach st (PoolSet st Pp s) ∅ Lv s p → Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (L.mem q (wa p o) &&& 3#u64) = 3#u64 → L.mem q (wa p o) = L.mem s (wa p o) := by
    intro p r hl o o1 o2 valid
    obtain ⟨r7, -, m7, el⟩ := br p r
    have different : wa p o ≠ addr := fun e => by
      have levelEq := (h.mapStage1Source heap kinds selected r7 o1 e).2
      rw [e, write.descriptor] at valid
      exact s1aLeafNotTable shape (by omega) valid
    exact write.memory _ (Or.inl ⟨p, h.place.tables m7, o, o1, o2, rfl⟩) different
  have back : ∀ p, VsReach st (PoolSet st Pp q) ∅ Lv q p → VsReach st (PoolSet st Pp s) ∅ Lv s p := by
    intro p hr
    rw [ep] at hr
    induction hr with
    | hr h0 => exact absurd h0 (Set.notMem_empty _)
    | @root0 p o hp o1 o2 hne h0 =>
      rw [kP p hp o o1 o2] at hne h0 ⊢; exact VsReach.root0 hp o1 o2 hne h0
    | @root2 p o hp o1 o2 h2 =>
      rw [kP p hp o o1 o2] at h2 ⊢; exact VsReach.root2 hp o1 o2 h2
    | @step p o _ hl o1 o2 h3 ih =>
      have e := edge p ih hl o o1 o2 h3
      rw [e] at h3 ⊢; exact VsReach.step ih hl o1 o2 h3
  refine ⟨write.base, ⟨fun o o1 o2 o3 hne => ?_, fun p hp o o1 o2 hne => ?_, fun p hp hr hl o o1 o2 h3 => ?_⟩, ?_⟩
  · rw [write.base] at hne ⊢
    rw [toff o o1 o2 o3] at hne ⊢
    rw [ep]; exact hJ.tbl o o1 o2 o3 hne
  · rw [ep] at hp
    rw [kP p hp o o1 o2] at hne ⊢
    exact hJ.pool p hp o o1 o2 hne
  · have r0 := back p hr
    have e := edge p r0 hl o o1 o2 h3
    rw [e] at h3 ⊢
    exact hJ.desc p hp r0 hl o o1 o2 h3
  · intro p hp
    unfold utVsPtA at hp ⊢
    rw [ep] at hp
    rcases hp with hp | ⟨ht, hr⟩
    · exact Or.inl hp
    · exact Or.inr ⟨ht, back p (by rw [ep]; exact hr)⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **J9 across one write into a footprint word** (module docstring). -/
theorem UnmPtSpecA.ofFootWrA {Z : XSetsA} {OS : Set U64} {s s' : S} {σ σ' : State Unit} {m : McState}
    {Pt : Set U64} {b : U64} {o : Fl4SpecA64.ObjRef}
    (hfoot : FootA (L := L) { Z with S1 := ∅ } s b) (hobj : RelPA { Z with S1 := ∅ } m o)
    (hbk : ∀ u ∈ OS, ∀ c, capA st s' u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
      capA st s u = c)
    (hword : ∀ q ∈ Pt, ∀ j : U64, j.val < 512 → peAF q j ≠ b → L.mem s' (peAF q j) = L.mem s (peAF q j))
    (link : ∀ q, SchedPageA st Z OS s q → q ∈ Pt) (hk : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hset : ∀ q ao, q ≠ o → σ.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    (hs2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v →
      (∀ j : U64, j.val < 512 → peAF p j ≠ b ∧ peAF (wa p 4096#u64) j ≠ b) ∧ specPtr p ≠ o)
    (hhv : ∀ u ∈ OS, ∀ p a, capA st s u = .HighVSpace p false a →
      (∀ j : U64, j.val < 512 → peAF (wa p 4096#u64) j ≠ b) ∧ specPtr p ≠ o)
    (h : UnmPtSpecA st Z m OS s σ) : UnmPtSpecA st Z m OS s' σ' := by
  have tab : ∀ ty q, q ∈ Pt → UnmTabA st Z m s σ ty q → UnmTabA st Z m s' σ' ty q := fun ty q hq h => by
    obtain ⟨t, k1, k2, k3⟩ := h.spec
    refine ⟨fun j hj => ?_, ⟨t, hset _ _ (h.off.obj o hobj).symm k1, k2, k3⟩, h.off.of_ksA hk hcpu⟩
    rw [hword q hq j hj (fun e => h.off.mem j hj (e ▸ hfoot))]
    exact h.inv j hj
  refine ⟨fun u hu q asid va hc => ?_, fun u hu q asid hc => ?_, fun u hu q asid va hc => ?_,
    fun u hu q asid hc => ?_⟩
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inl ⟨_, _, _, old⟩⟩)))))))) (h.pt u hu q asid va old)
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    exact tab _ _ (link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inl ⟨_, _, old⟩)⟩)))))))) (h.vs u hu q asid old)
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    obtain ⟨nw, no⟩ := hs2 u hu q asid va old
    have l0 : q ∈ Pt := link q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨_, _, old⟩))⟩)))))))
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨q, _, _, old, rfl⟩)))⟩)))))))
    have h0 := h.s2 u hu q asid va old
    obtain ⟨es, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, es, hset _ _ no k1, k2⟩
    by_cases hlo : j.val < 512
    · rw [hword q l0 j hlo (nw j hlo).1]; exact h0.inv j hj
    · obtain ⟨j', hj', ej⟩ := peAF_hiA q j (by omega) hj
      have := h0.inv j hj
      rw [ej] at this ⊢
      rw [hword _ l1 j' hj' (nw j' hj').2]; exact this
  · have old := hbk u hu _ hc (fun _ _ _ _ _ _ _ _ f => by cases f)
    obtain ⟨nw, no⟩ := hhv u hu q asid old
    have l1 : wa q 4096#u64 ∈ Pt := link _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, _, old, rfl⟩)))⟩)))))))
    have h0 := h.hv u hu q asid old
    obtain ⟨l, k1, k2⟩ := h0.spec
    refine ⟨fun j hj => ?_, l, hset _ _ no k1, k2⟩
    rw [hword _ l1 j hj (nw j hj)]; exact h0.inv j hj

end

end

end Fl4ProofsA64.P3
