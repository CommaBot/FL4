/-
P1 (aarch64): frame removal clears the leaves witnessed by the saved cap.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameClear
import Fl4ProofsA64.P1.S1aR2FrameMapPost

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n : U64} {f : vspace.FrameCap}
  {A : Type _} {ar : machine.Arch A}

/-- Every active leaf identified by this cap's mapped fields has been cleared. -/
def S1aFrameCleared (st : machine.Store S) [L : LawfulStore st] (Pp : Set U64)
    (n : U64) (s q : S) (f : vspace.FrameCap) : Prop :=
  ∀ tag shift addr : U64, f.mapped = true → f.is_ept = (tag == 1#u64) →
    f.size.bits = ok shift →
    S1aSlotAt st Pp n s tag f.asid (s1aCapAddress tag n f.vaddr) shift.val addr →
    s1aLeafValid (L.mem s addr) shift.val →
    s1aLeafTarget (L.mem s addr) shift.val = f.ptr → L.mem q addr = 0#u64

private theorem S1aPath.frameStage {tag asid t : U64} {sh base : Nat}
    (path : S1aPath st Pp n s tag asid sh base t) : tag = 0#u64 ∨ tag = 2#u64 ∨ tag = 1#u64 := by
  induction path with
  | native => exact Or.inl rfl
  | high => exact Or.inr (Or.inl rfl)
  | stage2 => exact Or.inr (Or.inr rfl)
  | child _ _ _ _ _ _ ih => exact ih

private theorem S1aSlotAt.frameStage {tag asid addr : U64} {address sh : Nat}
    (slot : S1aSlotAt st Pp n s tag asid address sh addr) : tag = 0#u64 ∨ tag = 2#u64 ∨ tag = 1#u64 := by
  obtain ⟨_, _, _, path, _⟩ := slot.entry
  exact path.frameStage

private theorem S1aR2.alignedSlot (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (aligned : ∀ b, PtW Pt b → Aligned b) {tag asid addr : U64} {address sh : Nat}
    (slot : S1aSlotAt st Pp n s tag asid address sh addr) : Aligned addr := by
  obtain ⟨_, _, _, path, width, al, rfl, _⟩ := slot.entry
  exact aligned _ (h.pathWord path width al)

private theorem S1aR2.noFrameLeaf (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (absent : f.mapped ≠ true ∨ f.asid = 0#u64) : S1aFrameCleared st Pp n s s f := by
  intro tag shift addr mapped _ _ slot _ _
  rcases absent with unmapped | zero
  · exact (unmapped mapped).elim
  · obtain ⟨_, _, _, path, _⟩ := slot.entry
    obtain ⟨raw, root, _⟩ := path.rootEntry
    rw [zero] at root
    exact (h.poolCaps.noZero raw root).elim

private theorem vspace.unmap_page.clearsFrame (hA : P0.ArchTotal ar) (a : A) (stage : f.is_ept = false)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (aligned : ∀ b, PtW Pt b → Aligned b) :
    vspace.unmap_page st ar s a f.size f.asid f.vaddr f.ptr ⦃ r => S1aFrameCleared st Pp n s r.1 f ⦄ := by
  obtain ⟨r, result⟩ := DPF.spec_tot
    (P0.vspace.unmap_page.p0 st ar s a f.size f.asid f.vaddr f.ptr L.total hA)
  rw [result, WP.spec_ok]
  intro tag shift addr _ rootKind size slot valid target
  have nonEpt : tag ≠ 1#u64 := by
    rintro rfl
    rw [stage] at rootKind
    simp at rootKind
  have kind : tag = 0#u64 ∨ tag = 2#u64 :=
    slot.frameStage.imp_right (fun e => e.resolve_right nonEpt)
  rw [s1aCapAddress, ite_eq_right nonEpt] at slot
  have clear := vspace.unmap_page.clearsActiveLeaf hA a h kind slot size valid target (h.alignedSlot aligned slot)
  rwa [result, WP.spec_ok] at clear

private theorem ept.unmap.clearsFrame (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    (stage : f.is_ept = true) {sh : U64} (size : f.size.bits = ok sh)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (aligned : ∀ b, PtW Pt b → Aligned b) :
    ept.unmap st ar s a f.asid f.vaddr f.ptr sh false ⦃ r => S1aFrameCleared st Pp hPl.ipa s r.1 f ⦄ := by
  obtain ⟨r, result⟩ := DPF.spec_tot
    (P0.ept.unmap.p0 st ar s a f.asid f.vaddr f.ptr sh false L.total hA)
  rw [result, WP.spec_ok]
  intro tag shift addr _ rootKind size' slot valid target
  rw [stage] at rootKind
  have kind : tag = 1#u64 := by simpa using rootKind.symm
  subst tag
  have eq := okinj (size'.symm.trans size)
  subst shift
  have clear := ept.unmap.clearsActiveLeaf hA hPl a slot size valid target (h.alignedSlot aligned slot)
  rwa [result, WP.spec_ok] at clear

private theorem vspace.unmap_page.frameFootprint (hA : P0.ArchTotal ar) (a : A)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    vspace.unmap_page st ar s a f.size f.asid f.vaddr f.ptr ⦃ r => Wr0 st (TbO Tb Hr) s r.1 ⦄ := by
  let tables := VsRt st (PoolSet st Pp s) ∅ Tb Lv s
  have place : HrOK (L.ksb s) (PoolSet st Pp s) tables Lv (Hr ∩ tables) :=
    ⟨fun _ hp => hp.2, fun p hp => h.place.high.lv p hp.1,
      fun t ht o ho al r hr => h.place.high.tb t ht.1 o ho al r hr.1,
      fun p hp o ho al r hr => h.place.high.pp p hp o ho al r hr.1,
      fun r hr => h.place.high.asw r hr.1⟩
  exact WP.spec_mono (vspace.unmap_page.hr hA place h.core.stage1.sub rfl a f.size f.asid f.vaddr f.ptr)
    fun _ writes => writes.mono (show TbO tables (Hr ∩ tables) ⊆ TbO Tb Hr from
      fun _ ht => ⟨ht.1.1, fun hr => ht.2 ⟨hr, ht.1⟩⟩)

private theorem s1aFrameRemove (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (a : A)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (aligned : ∀ b, PtW Pt b → Aligned b) :
    (if f.mapped then
      if f.asid != 0#u64 then
        if f.is_ept then do
          let sh ← f.size.bits
          ept.unmap st ar s a f.asid f.vaddr f.ptr sh false
        else vspace.unmap_page st ar s a f.size f.asid f.vaddr f.ptr
      else ok (s, a)
    else ok (s, a)) ⦃ r => Wr0 st (TbO Tb Hr ∪ Gran Te bits) s r.1 ∧
      S1aFrameCleared st Pp hPl.ipa s r.1 f ⦄ := by
  refine spec_ite (fun _ => ?_) (fun unmapped => (WP.spec_ok _).2 ⟨Wr0.refl _, h.noFrameLeaf (Or.inl unmapped)⟩)
  refine spec_ite (fun _ => ?_) (fun zero => ?_)
  · refine spec_ite (fun stage => ?_) (fun stage => ?_)
    · refine WP.spec_bind (vspace.page_shift.exact f.size) fun sh size => ?_
      refine WP.spec_and ?_ (ept.unmap.clearsFrame hA hPl a stage size h aligned)
      exact WP.spec_mono (ept.unmap.z hA hPl h.core.stage1.sub h.core.stage2.sub
        (S2OK.sub h.place.stage2 S2Rt_sub) rfl a f.asid f.vaddr f.ptr sh false)
        fun _ writes => writes.mono ((gran_mono S2Rt_sub).trans Set.subset_union_right)
    · refine WP.spec_and ?_ (vspace.unmap_page.clearsFrame hA a (Bool.eq_false_of_not_eq_true stage) h aligned)
      exact WP.spec_mono (vspace.unmap_page.frameFootprint (f := f) hA a h)
        fun _ writes => writes.mono Set.subset_union_left
  · have z : f.asid = 0#u64 := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using zero
    exact (WP.spec_ok _).2 ⟨Wr0.refl _, h.noFrameLeaf (Or.inr z)⟩

/-- The memory and capability effects of a frame unmap, measured after caller restart. -/
structure S1aFrameUnmap (st : machine.Store S) [L : LawfulStore st]
    (OS Pt Pp Hr : Set U64) (n : U64) (s q : S) (slot : U64) (f : vspace.FrameCap) : Prop where
  table : TabKeep st s q
  memory : VsZ st (L.ksb s) Pt s q
  headers : HrW st Hr s q
  clear : S1aFrameCleared st Pp n s q f
  cap : capA st q slot = .Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64
  other : ∀ x ∈ OS, x ≠ slot → capA st q x = capA st s x

private theorem obj.Slot.set_cap.frameUnmapTail {Vc Ub : Set U64} {slot : U64} {mid : S}
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (member : slot ∈ OS)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (zero : Wr0 st (TbO Tb Hr ∪ Gran Te bits) s mid) (clear : S1aFrameCleared st Pp n s mid f) :
    obj.Slot.set_cap st slot mid (.Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64) ⦃ q =>
      S1aFrameUnmap st OS Pt Pp Hr n s q slot f ⦄ := by
  have sub : TbO Tb Hr ∪ Gran Te bits ⊆ Pt :=
    Set.union_subset (tbo_sub.trans h.place.tables) h.place.granules
  have aligned b (hb : PtW Pt b) := vr.al b (Or.inl hb)
  have writes := (zero.mono sub).w aligned
  have keep := TabKeep.ofW vr writes ptKs
  have hiWord R (hR : R ∈ Hr) : PtW Pt (wa R 4088#u64) :=
    ⟨R, h.place.tables (h.place.high.sub hR), 4088#u64, by decide, by decide, rfl⟩
  have headers := zero.hrw (fun b hb => aligned b (ptw_mono sub hb))
    (fun R hR => aligned _ (hiWord R hR)) (fun _ hb => s2_ne h.place.high h.place.stage2 hb)
  have inMid : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb mid) Pt := by
    rw [keep.1]; exact vr
  have wf : CapRt.EncWf (capA st s slot) := CapRt.decodeF_encWf _ _
  rw [old] at wf
  have wf' : CapRt.EncWf (.Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64) := by
    cases stage : f.is_ept <;> simp only [stage, CapRt.EncWf] at wf <;>
      exact ⟨wf.1, wf.2.1, by simp, canon0⟩
  refine WP.spec_mono (obj.Slot.set_cap.exactMap inMid os member (CapRt.rt_Frame _ _ _ _ _ _ _ _ wf'))
    fun q ⟨base, words, cap, other⟩ => ?_
  have tail : TabKeep st mid q := ⟨base, fun i => by rw [base]; exact words _ (Or.inr (asW_at _ i))⟩
  rw [keep.1] at words
  have z := (zero.mono sub).vsz (kb := L.ksb s) vr.al
  refine ⟨keep.trans tail, z.trans (fun b hb => Or.inl (words b hb)), ?_, ?_, cap, ?_⟩
  · exact fun R hR => (words _ (Or.inl (hiWord R hR))).trans (headers R hR)
  · intro tag sh addr mapped stage size slot leaf target
    have loc : PtW Pt addr := by
      obtain ⟨_, _, _, path, width, al, rfl, _⟩ := slot.entry
      exact h.pathWord path width al
    exact (words addr (Or.inl loc)).trans (clear tag sh addr mapped stage size slot leaf target)
  · intro x hx ne
    have preserves := capk_vsr vr os (writes.mono fun _ hb => Or.inl hb) x hx
    rw [capA_eq, capA_eq] at preserves
    exact (other x hx ne).trans (okinj preserves)

set_option maxHeartbeats 3400000 in
/-- Concrete ARMPageUnmap clears any active leaf backed by the invoked
capability and resets that capability in place. -/
theorem vspace.decode_frame.unmapExactEffect
    {Cs Vc Ub U Ac : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (f : vspace.FrameCap)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) extra)
    (member : slot ∈ OS)
    (old : capA st s slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (a : A) (len buf : U64) (call : Bool) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr) call buf extra ⦃ r =>
      ∃ start, S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa start ∧
        S1aFrameUnmap st OS Pt Pp Hr hPl.ipa start r.2.1 slot f ∧
        capA st start slot = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr ∧
        (∀ x ∈ OS, capA st start x = capA st s x) ∧ L.ksb start = L.ksb s ⦄ := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok, cur_thread_ok]
  have ne : fl4_abi.label.ARMPageUnmap ≠ fl4_abi.label.ARMPageMap :=
    lbl_ne_of_val (by simp [fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap])
  try dsimp only
  rw [if_neg ne]
  simp only [ite_true]
  have restart := WP.spec_and (sched.set_thread_state.restartR2 h.core place I D)
    (sched.set_thread_state.unmMid I D)
  refine WP.spec_bind restart fun start ⟨core, mid, keep⟩ => ?_
  have caps : ∀ x ∈ OS, capA st start x = capA st s x := fun _ hx => mid.k.capA hx
  have before := h.keep core mid.tz.1 keep caps
  have vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb start) Pt := by
    rw [mid.tz.1]; exact I.del.vr
  have old' := (caps slot member).trans old
  have unchanged b (hb : PtW Pt b) : ¬ AsW (L.ksb start) b := by rw [mid.tz.1]; exact ptKs b hb
  refine WP.spec_bind (s1aFrameRemove (f := f) hA hPl a before (fun b hb => vr.al b (Or.inl hb))) ?_
  rintro ⟨out, arch⟩ ⟨zero, clear⟩
  simp only [uncurry_apply_pair, vspace.unmapped_frame, bind_ok]
  refine WP.spec_bind (obj.Slot.set_cap.frameUnmapTail before vr I.del.os member old' unchanged zero clear)
    fun q effect => ?_
  exact (WP.spec_ok _).2 ⟨start, before, effect, old', caps, mid.tz.1⟩

end Fl4ProofsA64.P1.W7.R.ST
