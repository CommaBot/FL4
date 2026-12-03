/-
P1 (aarch64, A64-S1A gen 41): TestAndClearAccessed reaches a leaf
below level zero. Neither the atomic edit nor the reply reaches entry 511.
-/
import Fl4ProofsA64.P1.S1aHiVsW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {s : S}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Ac U : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- A successful mapped-entry lookup returns a leaf word of a non-root table. -/
theorem vspace.mapped_entry.leafSlot {kb root : U64} (ht : VsTy st kb Pp Tb Lv s)
    (hroot : root ∈ Tb) (h0 : Lv root = 0) (f : vspace.FrameCap) :
    vspace.mapped_entry st s f root ⦃ o => ∀ lu, o = some lu → ∃ p ∈ Tb, ∃ off : U64,
      off.val < 4096 ∧ off.val % 8 = 0 ∧ lu.slot = wa p off ∧ 0 < Lv p ⦄ := by
  unfold vspace.mapped_entry
  refine WP.spec_bind (vspace.lookup_pt_slot.lv ht hroot h0 f.vaddr) fun lu ⟨p, hp, off, ho, h8, he, hlev⟩ => ?_
  refine WP.spec_bind (LawfulStore.read_spec s lu.slot) fun e _ => ?_
  refine WP.spec_bind (vspace.page_shift.v f.size) fun shift hs => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 fun _ e => by cases e) (fun hshift => ?_)
  have heq : lu.shift = shift := UScalar.eq_of_val_eq (by simpa using hshift)
  have hlo : 0 < Lv p := by rw [heq] at hlev; omega
  repeat' (first
    | exact (WP.spec_ok _).2 fun x hx => by cases hx; exact ⟨p, hp, off, ho, h8, he, hlo⟩
    | exact (WP.spec_ok _).2 fun x hx => by cases hx
    | (refine WP.spec_bind (P0.vspace.is_page.p0 _ _) fun _ _ => ?_)
    | (refine WP.spec_bind (P0.vspace.page_base.p0 _ _) fun _ _ => ?_)
    | (refine WP.spec_bind (P0.layout.paddr.p0 _) fun _ _ => ?_)
    | split)

set_option hygiene false in
local macro "hiLeaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (fun _ _ => rfl)
  | (simp only [bind_ok, error.illegal, error.invalid_cap]
     exact (WP.spec_ok _).2 (fun _ _ => rfl)))

set_option maxHeartbeats 3000000 in
theorem vspace.decode_test_and_clear_accessed.keepHr (hA : P0.ArchTotal ar)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (a : A) (f : vspace.FrameCap) (call : Bool) :
    vspace.decode_test_and_clear_accessed st ar s a f call ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold vspace.decode_test_and_clear_accessed
  refine spec_ite (fun _ => by hiLeaf) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun _ => True) (by cases f.size <;> exact (WP.spec_ok _).2 trivial) ?_
  rintro ⟨fs, bh⟩ _
  simp only [uncurry_apply_pair]
  refine spec_ite (fun _ => by hiLeaf) (fun _ => ?_)
  refine spec_ite (fun _ => ?_) (fun _ => by hiLeaf)
  refine spec_ite (fun _ => by hiLeaf) (fun _ => ?_)
  refine WP.spec_bind (hA.hw_access_flag a) fun b1 _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => by hiLeaf)
  refine WP.spec_bind (vspace.frame_root.ty W.ty.1 rfl f.asid) fun r hr => ?_
  rcases r with ⟨root, _⟩ | e
  swap
  · hiLeaf
  obtain ⟨hrT, hr0⟩ := hr _ rfl
  try dsimp only
  refine WP.spec_bind (vspace.mapped_entry.leafSlot W.ty.1 hrT hr0 _) fun o ho => ?_
  rcases o with _ | x
  · hiLeaf
  obtain ⟨p, hp, off, ho, h8, he, hlev⟩ := ho x rfl
  have hpt : PtW Pt x.slot := ptw_mono W.tables ⟨p, hp, off, ho, h8, he⟩
  have hoff : ∀ R ∈ Hr, x.slot ≠ wa R 4088#u64 := he ▸ W.keepStage1Leaf hp ho h8 hlev
  have hal := I.del.vr.al _ (Or.inl hpt)
  rw [cur_thread_ok]
  try simp only [bind_ok]
  refine WP.spec_bind P0.vspace.D_AF.p0 fun i _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (LawfulStore.fetch_and_spec s x.slot _) ?_
  rintro ⟨old, q⟩ e
  try simp only [uncurry_apply_pair]
  obtain ⟨hold, hq⟩ := Prod.mk.inj e
  rw [← hold] at hq
  subst q
  have hct := D.bxi.1.choose_spec.choose_spec.curT
  have hmem : W7.CapW H.tcbs H.omega H.frame x.slot :=
    Or.inr ⟨I.del.vr.om x.slot (Or.inl hpt), I.del.vr.sg x.slot (Or.inl hpt)⟩
  have b1 := blk_capw_wr (v := old &&& ~~~i) D.bxi.blk hal hmem
  have hw := writesIn_wr (st := st) (s := s) (v := old &&& ~~~i) hal
  have hs : L.mem (L.wr s x.slot (old &&& ~~~i)) (stA (L.curW s)) = L.mem s (stA (L.curW s)) :=
    (capw_cur D.bxi.blk hw (fun _ e => e ▸ hmem) _ hct).2.2
  have runnable : ¬ BlockedR (L.mem (L.wr s x.slot (old &&& ~~~i)) (stA (L.curW s))) := by
    rw [hs]
    exact nbr_runnable D.run
  have tail (v : U64) : vspace.reply1 st (L.wr s x.slot (old &&& ~~~i)) (L.curW s) call v
      ⦃ s' => HrW st Hr s s' ⦄ := by
    rw [vspace.reply1_eq]
    refine WP.spec_mono (vcpu.reply1.dfKn (Ko := ∅) b1 hct runnable call v) fun q h R hR => ?_
    obtain ⟨Q, Rq, q1⟩ := b1.1
    have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub
        (L.ksb (L.wr s x.slot (old &&& ~~~i))) Pt := by rw [L.ksb_wr]; exact I.del.vr
    have hplace : PtW Pt (wa R 4088#u64) := ⟨R, W.tables (W.high.sub hR), 4088#u64, by simp, by simp, rfl⟩
    exact (h.1.w.mem_eq (W.aligned I hR) fun hd => DfW.notPtW q1 hvr hd hplace).trans
      (W.keepWrite I hw (fun R hR e => hoff R hR e.symm) R hR)
  split
  · exact WP.spec_bind (tail 1#u64) fun _ h => (WP.spec_ok _).2 h
  · exact WP.spec_bind (tail 0#u64) fun _ h => (WP.spec_ok _).2 h

end Fl4ProofsA64.P1.W7.R.ST
