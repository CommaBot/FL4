/-
P1 (aarch64, A64-S1A gen 41): VSpace unmap operations preserve HighVSpace entry 511.
Use the concrete Stage-1 and Stage-2 walks and the kind separation of the live MDB.
-/
import Fl4ProofsA64.P1.S1aHiVsW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {s : S}
  {Cs OS Vc Ub Pt Pp Tb Hr Te Ac U : Set U64} {Lv Re bits : U64 → Nat}
  {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {hPl : ArchPlat ar}
  {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {cap : capability.Cap} {slot : U64}

/-- A live PageTable and a live HighVSpace cannot have the same base. At 4 KiB alignment
the PageTable's zero range consequently misses the HighVSpace's reserved entry. -/
theorem HiDelTy.keepTableZero (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (B : SysL st H Cs OS ia ie s)
    (hx : slot ∈ OS) {ptr a v : U64} {m : Bool} (hc : capA st s slot = .PageTable ptr m a v)
    (hpt : PtHG H Pt) (hp : ptr ∈ Pt) {q : S} :
    HrW st Hr s q → ∀ R ∈ HvRt st OS s,
      L.mem (L.zr q ptr 4096#u64) (wa R 4088#u64) = L.mem s (wa R 4088#u64) := by
  intro keep R hR
  have hRH := W.roots hR
  have hRR := W.tables (W.high.sub hRH)
  obtain ⟨pal, p0, pz, ph, -, pfit⟩ := hpt ptr hp
  obtain ⟨ral, r0, rz, rh, -, rfit⟩ := hpt R hRR
  have hpfit := le_trans pfit (I.del.heap.fits p0 _ ph)
  have hrfit := le_trans rfit (I.del.heap.fits r0 _ rh)
  obtain ⟨y, hy, mm, aa, e⟩ := hR
  obtain ⟨_, _, _, hKind, _, _⟩ := B.sys.stz.1.1.mdbS
  have hne : ptr ≠ R := fun he => by
    have hk := hKind.kind slot hx y hy (hc ▸ RngKeyA.pt ptr m a v) (e ▸ RngKeyA.hv R mm aa)
      (by rw [hc, e, ptrA_pt, ptrA_hv, he])
    rw [hc, e] at hk
    exact (by decide : (14 : Nat) ≠ 25) hk
  have hnat : ptr.val ≠ R.val := fun ev => hne (UScalar.eq_of_val_eq ev)
  have h88 : (4088#u64 : U64).val = 4088 := rfl
  have hval : (wa R 4088#u64).val = R.val + 4088 := by rw [wadd_val (by rw [h88]; omega), h88]
  have hpal : Aligned ptr := by unfold Aligned; omega
  have h4 : (4096#u64 : U64).val = 4096 := rfl
  have hfit : ptr.val + (4096#u64 : U64).val ≤ 2 ^ 64 := by rwa [h4]
  exact ((writesIn_zrV (s := q) hpal (by decide) hfit).mem_eq (W.aligned I hRH)
    (by rintro ⟨lo, hi⟩; rw [hval] at lo hi; rw [h4] at hi; omega)).trans (keep R hRH)

set_option maxHeartbeats 2000000 in
/-- The initial restart and the final cap write keep the reserved words. The unmap walk
zeroes at most one word of a non-root Stage-1 table or a Stage-2 object. -/
theorem vspace.decode_frame.unmapHr (hA : P0.ArchTotal ar)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (hx : slot ∈ OS) (a : A) (len buf : U64) (call : Bool)
    (fp : U64) (sz : capability.FrameSize) (rights : U64) (dev mapped stage2 : Bool) (asid va : U64) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap len slot
      (.Frame fp sz rights dev mapped stage2 asid va) call buf extra ⦃ r => HrW st Hr s r.2.1 ⦄ := by
  unfold vspace.decode_frame
  simp only [vspace.as_frame, bind_ok]
  have hne : fl4_abi.label.ARMPageUnmap ≠ fl4_abi.label.ARMPageMap := lbl_ne_of_val
    (by simp [fl4_abi.label.ARMPageMap, fl4_abi.label.ARMPageUnmap])
  rw [cur_thread_ok, bind_ok]
  try dsimp only
  rw [if_neg hne]
  simp only [ite_true]
  refine WP.spec_bind (sched.set_thread_state.unmMid I D) fun s1 ⟨M1, vk⟩ => ?_
  have hi1 := W.keepWord vk
  refine WP.spec_bind (Pₘ := fun r : S × A => HrW st Hr s r.1) ?_ ?_
  · have h1 := W.ty.1.keepZ W.pools W.tables vk.vsz
    have h2 := W.ty.2.keep W.pools W.granules W.stage2 vk.vsz hi1
    split <;> try exact (WP.spec_ok _).2 hi1
    split <;> try exact (WP.spec_ok _).2 hi1
    split
    · refine WP.spec_bind (P0.capability.FrameSize.bits.p0 sz) fun i _ => ?_
      exact WP.spec_mono (ept.unmap.z hA hPl h1 h2 W.stage2 M1.tz.1 a asid va fp i false)
        fun _ h R hR => (W.keepWr0 I (h.mono fun _ ht => Or.inr ht) R hR).trans (hi1 R hR)
    · exact WP.spec_mono (vspace.unmap_page.hr hA W.high h1 M1.tz.1 a sz asid va fp)
        fun _ h R hR => (W.keepWr0 I (h.mono fun _ ht => Or.inl ht) R hR).trans (hi1 R hR)
  · rintro ⟨s2, a2⟩ hi2
    dsimp only at hi2
    simp only [uncurry_apply_pair, vspace.unmapped_frame, bind_ok]
    refine WP.spec_bind (W.keepSlot I hx _) fun s3 hi3 => ?_
    exact (WP.spec_ok _).2 fun R hR => (hi3 R hR).trans (hi2 R hR)

set_option maxHeartbeats 2000000 in
/-- The table unmap preserves the live roots' reserved entry through its walk and its
explicit four-KiB zero. -/
theorem vspace.decode_page_table.unmapHv (hA : P0.ArchTotal ar)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s) (B : SysL st H Cs OS ia ie s)
    (hx : slot ∈ OS) {ptr ad va : U64} {m : Bool} (hc : capA st s slot = .PageTable ptr m ad va)
    (hpt : PtHG H Pt) (hp : ptr ∈ Pt) (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot
      (.PageTable ptr m ad va) buf extra ⦃ r => HrW st (HvRt st OS s) s r.2.1 ⦄ := by
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  rw [if_pos rfl]
  refine WP.spec_bind (P0.cdt.is_final_capability.p0 st s slot L.total) fun b _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 fun _ _ => rfl)
  refine WP.spec_bind (sched.set_thread_state.unmMid I D) fun s1 ⟨M1, vk⟩ => ?_
  have hi1 := W.keepWord vk
  refine WP.spec_bind (Pₘ := fun r : S × A => HrW st (HvRt st OS s) s r.1) ?_ ?_
  · split
    · have h1 := W.ty.1.keepZ W.pools W.tables vk.vsz
      have h2 := W.ty.2.keep W.pools W.granules W.stage2 vk.vsz hi1
      refine WP.spec_bind (vspace.unmap_page_table.s2 hA hPl W.high W.stage2 h1 h2 M1.tz.1 a ad va ptr) ?_
      rintro ⟨s3, a3⟩ h3
      simp only [uncurry_apply_pair]
      refine WP.spec_bind (LawfulStore.zero_spec s3 ptr 4096#u64) fun s4 e => ?_
      subst e
      exact (WP.spec_ok _).2 (W.keepTableZero I B hx hc hpt hp
        (fun R hR => (W.keepWr0 I h3 R hR).trans (hi1 R hR)))
    · exact (WP.spec_ok _).2 fun R hR => hi1 R (W.roots hR)
  · rintro ⟨s2, a2⟩ hi2
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (W.keepSlot I hx (.PageTable ptr false 0#u64 0#u64)) fun s3 hi3 => ?_
    exact (WP.spec_ok _).2 fun R hR => (hi3 R (W.roots hR)).trans (hi2 R hR)

end Fl4ProofsA64.P1.W7.R.ST
