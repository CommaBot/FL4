/-
P1 (aarch64, A64-S1A): R2 through PageTableUnmap's unmapped-cap branch.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Shrink

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s s' : S}

/-- The ASID and virtual address fields of an unmapped PageTable cap are
irrelevant to R2. Keeping memory and resetting only those fields preserves R2. -/
theorem S1aR2Core.resetUnmappedPageTable {slot ptr oldAsid oldVa : U64}
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (ks : L.ksb s' = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s s')
    (unmapped : UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s)
    (old : capA st s slot = .PageTable ptr false oldAsid oldVa)
    (new : capA st s' slot = .PageTable ptr false 0#u64 0#u64)
    (keep : ∀ x ∈ OS, x ≠ slot → capA st s' x = capA st s x) :
    S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s' := by
  have poolMem q (hq : q ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
      L.mem s' (wa q o) = L.mem s (wa q o) :=
    mem _ (Or.inl ⟨q, place.pools hq.1, o, ho, h8, rfl⟩)
  have table : TabKeep st s s' := ⟨ks, fun i => by rw [ks]; exact mem _ (Or.inr (asW_at _ i))⟩
  have tab := table.toDel
  have zero := mem.vsz
  have desc1 p (reach : VsReach st (PoolSet st Pp s') ∅ Lv s' p) :=
    reach.activeZero h.stage1 place.pools place.tables tab zero
  have desc2 p (reach : S2Reach st (PoolSet st Pp s') Re bits s' p) :=
    reach.activeZero h.stage2 place.pools place.granules place.stage2 tab zero
  have mapped x (hx : x ∈ OS) p : MapV (capA st s' x) p ↔ MapV (capA st s x) p := by
    by_cases e : x = slot
    · subst x; simp [new, old, MapV]
    · rw [keep x hx e]
  have named x (hx : x ∈ OS) p : NamesV (capA st s' x) p ↔ NamesV (capA st s x) p := by
    by_cases e : x = slot
    · subst x; simp [new, old, NamesV]
    · rw [keep x hx e]
  have unm x (hx : x ∈ OS) p sz : UnmCap (capA st s' x) p sz ↔ UnmCap (capA st s x) p sz := by
    by_cases e : x = slot
    · subst x; simp [new, old, UnmCap]
    · rw [keep x hx e]
  have root x (hx : x ∈ OS) p a tag :
      MappedAsidRoot (capA st s' x) p a tag ↔ MappedAsidRoot (capA st s x) p a tag := by
    by_cases e : x = slot
    · subst x; simp [new, old, MappedAsidRoot]
    · rw [keep x hx e]
  have header : HrW st Hr s s' := fun r hr =>
    mem _ (Or.inl ⟨r, place.tables (place.high.sub hr), 4088#u64, by simp, by simp, rfl⟩)
  refine ⟨?_, ?_, ?_, h.stage1.activeZero place.pools place.tables tab zero,
    h.stage2.activeZero place.pools place.granules place.stage2 tab zero header, h.heap⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p reach ht hk
      obtain ⟨x, hx, hxmap⟩ := h.lookup.bk1 p (desc1 p reach) ht hk
      exact ⟨x, hx, (mapped x hx p).2 hxmap⟩
    · intro p reach ht
      obtain ⟨x, hx, hxmap⟩ := h.lookup.bk2 p (desc2 p reach) ht
      exact ⟨x, hx, (mapped x hx p).2 hxmap⟩
    · intro p hp x hx capNamed
      exact h.lookup.kt p hp x hx ((named x hx p).1 capNamed)
    · intro x hx y hy p sz u m
      exact h.lookup.ex x hx y hy p sz ((unm x hx p sz).1 u) ((mapped y hy p).1 m)
    · intro x hx p sz u o ho h8
      have oldUnm := (unm x hx p sz).1 u
      obtain ⟨word, _, empty⟩ := unmapped.words (kb := L.ksb s) hx oldUnm.toSlot ho h8
      exact (mem _ word).trans empty
    · refine ⟨fun x hx p sz u => h.lookup.vh.1 x hx p sz ((unm x hx p sz).1 u), ?_,
        fun p reach hp => h.lookup.vh.2.2 p (desc2 p reach) hp⟩
      intro p reach hp hk
      rcases h.lookup.vh.2.1 p (desc1 p reach) hp hk with hheap | ⟨r, hr, granule, x, hx, a, cap⟩
      · exact Or.inl hheap
      · have ne : x ≠ slot := by rintro rfl; rw [old] at cap; cases cap
        exact Or.inr ⟨r, hr, granule, x, hx, a, (keep x hx ne).trans cap⟩
  · intro x hx p a va cap
    have ne : x ≠ slot := by rintro rfl; rw [new] at cap; cases cap
    rw [keep x hx ne] at cap
    rw [table.poolSet_eq (Pp := Pp)]
    have pools : PoolSet st Pp s ⊆ Pt := fun _ hp => place.pools hp.1
    have high : HrOK (L.ksb s) (PoolSet st Pp s) Tb Lv Hr :=
      { place.high with pp := fun q hq => place.high.pp q hq.1 }
    exact (h.walk x hx p a va cap).vkSeed (by simp) pools place.tables place.granules
      place.stage2 high h.stage1 h.stage2 rfl ks mem
  · refine ⟨?_, ?_⟩
    · intro a raw entry
      obtain ⟨x, hx, cap⟩ := h.root.backed a raw (entry.back tab (fun q hq o ho h8 =>
        Or.inl (poolMem q hq o ho h8)))
      exact ⟨x, hx, (root x hx _ _ _).2 cap⟩
    · intro x hx y hy p a b tag tag' cx cy
      exact h.root.agree x hx y hy p a b tag tag' ((root x hx p a tag).1 cx) ((root y hy p b tag').1 cy)

section decode
variable {A : Type _} {ar : machine.Arch A} {Cs Vc Ub U Ac Rp Nt : Set U64}
  {K : capability.Cap → Prop} {Ty : S → Prop} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {slot ptr asid va : U64}

variable
  (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
  (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
  (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
  (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
    (.PageTable ptr false asid va) extra)
  (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot)
  (cap : obj.Slot.cap st slot s = ok (.PageTable ptr false asid va))
  (pt : PtCap st Pt OS s) (ept : EptPlaced st H OS Pt s)
include h place I D P cap pt ept

/-- PageTableUnmap on an already unmapped cap preserves the complete R2 witness. -/
theorem vspace.decode_page_table.unmapUnmappedR2 (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false asid va)
      buf extra ⦃ _ q _ => S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n q ⦄ := by
  have queues := D.bxi.1.choose_spec.choose_spec
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  rw [if_pos rfl]
  refine WP.spec_bind (P0.cdt.is_final_capability.p0 st s slot L.total) fun final _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 h)
  refine WP.spec_bind (stt_vk I.del.vr queues queues.curT) fun q ⟨w, frame⟩ => ?_
  simp only [Bool.false_eq_true, if_false, bind_ok, uncurry_apply_pair]
  refine WP.spec_bind (set_cap_ptu I.del.vr P.os P.src (canon_pt cap) q) fun out ⟨same, kept, written, base⟩ => ?_
  have oldCap := okinj ((capA_eq s slot).symm.trans cap)
  have newCap := okinj ((capA_eq out slot).symm.trans written)
  have others : ∀ x ∈ OS, x ≠ slot → capA st out x = capA st s x := by
    intro x hx ne
    have keep := (kept x hx ne).trans (stt_capk P.os queues queues.curT w x hx)
    rw [capA_eq, capA_eq] at keep
    exact okinj keep
  exact (WP.spec_ok _).2 (h.resetUnmappedPageTable place (base.trans w.1) (frame.trans same)
    (ept.unmZ h P.heap pt) oldCap newCap others)

/-- The unmapped PageTableUnmap case reaches the R2 post at syscall dispatch. -/
theorem syscall.decode_invocation.unmapUnmappedR2 (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false asid va)
      blk call don fp buf extra ⦃ _ q _ => S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  exact vspace.decode_page_table.unmapUnmappedR2 h place I D P cap pt ept a len buf

end decode

end Fl4ProofsA64.P1.W7.R.ST
