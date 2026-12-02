/-
P1 (aarch64, A64-S1A): lookup and concrete effects of PageTableUnmap.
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

omit h place pt ept in
/-- An already unmapped PageTable decoder keeps VSpace memory and rewrites
only the invoked capability when it restarts the caller. -/
theorem vspace.decode_page_table.unmapUnmappedInvariant {Inv : S → Prop}
    (entry : Inv s)
    (reset : ∀ q, L.ksb q = L.ksb s → VsKeep st (L.ksb s) Pt s q →
      capA st q slot = .PageTable ptr false 0#u64 0#u64 →
      (∀ x ∈ OS, x ≠ slot → capA st q x = capA st s x) → Inv q)
    (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false asid va)
      buf extra ⦃ _ q _ => Inv q ⦄ := by
  have queues := D.bxi.1.choose_spec.choose_spec
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  rw [if_pos rfl]
  refine WP.spec_bind (P0.cdt.is_final_capability.p0 st s slot L.total) fun final _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 entry)
  refine WP.spec_bind (stt_vk I.del.vr queues queues.curT) fun q ⟨w, frame⟩ => ?_
  simp only [Bool.false_eq_true, if_false, bind_ok, uncurry_apply_pair]
  refine WP.spec_bind (set_cap_ptu I.del.vr P.os P.src (canon_pt cap) q) fun out ⟨same, kept, written, base⟩ => ?_
  have newCap := okinj ((capA_eq out slot).symm.trans written)
  have others : ∀ x ∈ OS, x ≠ slot → capA st out x = capA st s x := by
    intro x hx ne
    have keep := (kept x hx ne).trans (stt_capk P.os queues queues.curT w x hx)
    rw [capA_eq, capA_eq] at keep
    exact okinj keep
  exact (WP.spec_ok _).2 (reset out (base.trans w.1) (frame.trans same) newCap others)

/-- PageTableUnmap on an already unmapped cap preserves the lookup and typing core of R2. -/
theorem vspace.decode_page_table.unmapUnmappedR2 (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr false asid va)
      buf extra ⦃ _ q _ => S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n q ⦄ := by
  have oldCap := okinj ((capA_eq s slot).symm.trans cap)
  exact vspace.decode_page_table.unmapUnmappedInvariant I D P cap h
    (fun _ base mem newCap others => h.resetUnmappedPageTable place base mem
      (ept.unmZ h P.heap pt) oldCap newCap others) a len buf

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

section mapped

/-- Finality excludes the other PageTable caps. Object kind and heap separation
exclude every other way a mapped cap could name the same table. -/
theorem MapV.notOfFinalPageTable {slot ptr asid va : U64}
    (heap : HeapOK H) (high : HvObjects st H OS s) (kinds : KindA st OS s)
    (member : slot ∈ OS) (cap : capA st s slot = .PageTable ptr true asid va)
    (object : H ptr = some (.other 12))
    (uniqueCap : ∀ y ∈ OS, y ≠ slot → ¬ NmC st y ptr s) :
    ∀ y ∈ OS, y ≠ slot → ¬ MapV (capA st s y) ptr := by
  intro y hy different mapped
  have otherKind : RngKeyA (capA st s y) → ptrA (capA st s y) = ptr →
      kindA (capA st s y) ≠ 14 → False := by
    intro key base kind
    have same := kinds.kind y hy slot member key (by rw [cap]; exact RngKeyA.pt _ _ _ _)
      (by rw [base, cap, ptrA_pt])
    rw [cap] at same
    exact kind same
  rcases mapped with ⟨a, v, eq⟩ | ⟨a, eq⟩ | ⟨a, eq⟩ | ⟨r, a, eq, addr⟩ | ⟨level, a, v, eq⟩
  · exact uniqueCap y hy different (NmC_iff.mpr (Or.inl ⟨true, a, v, eq⟩))
  · have phys := physA_eq (.Pml4 ptr true a)
    have base := ptrA_eq (.Pml4 ptr true a)
    simp only [objects.cap_is_physical] at phys
    simp only [capability.Cap.ptr] at base
    apply otherKind <;> rw [eq]
    · exact ⟨(okinj phys).symm, rfl, rfl⟩
    · exact (okinj base).symm
    · simp [kindA]
  · apply otherKind <;> rw [eq]
    · exact RngKeyA.hv _ _ _
    · exact ptrA_hv _ _ _
    · simp [kindA]
  · exact high.second_ne heap hy eq object addr.symm
  · exact uniqueCap y hy different (NmC_iff.mpr (Or.inr ⟨level, true, a, v, eq⟩))

/-- Once both active walks exclude the target, the exact four-KiB clear and
the cap rewrite preserve lookup, heap backing, and unmapped-object zeroes. -/
theorem S1aR2Core.clearMappedPageTable {slot ptr asid va : U64}
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (tab : TabKeepOrZero st s s') (z : VsZ st (L.ksb s) Pt s s')
    (unmapped : UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s)
    (absent1 : ¬ VsReach st (PoolSet st Pp s') ∅ Lv s' ptr)
    (absent2 : ¬ S2Reach st (PoolSet st Pp s') Re bits s' ptr)
    (object : H ptr = some (.other 12))
    (old : capA st s slot = .PageTable ptr true asid va)
    (new : capA st s' slot = .PageTable ptr false 0#u64 0#u64)
    (other : ∀ x ∈ OS, x ≠ slot → capA st s' x = capA st s x)
    (noAlias : ∀ y ∈ OS, y ≠ slot → ¬ MapV (capA st s y) ptr)
    (zero : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa ptr o) = 0#u64) :
    VsLk st H OS Pp Tb Te Kt Lv Re bits s' := by
  have desc1 t (reach : VsReach st (PoolSet st Pp s') ∅ Lv s' t) :=
    reach.activeZero h.stage1 place.pools place.tables tab z
  have desc2 t (reach : S2Reach st (PoolSet st Pp s') Re bits s' t) :=
    reach.activeZero h.stage2 place.pools place.granules place.stage2 tab z
  have preName t (mapped : MapV (capA st s slot) t) : ptr = t := by
    simpa [MapV, old] using mapped
  have postUnmapped p size (cap : UnmCap (capA st s' slot) p size) : ptr = p ∧ size = 4096 := by
    simpa [UnmCap, new, and_comm] using cap
  have carry t (distinct : ptr ≠ t) (backed : ∃ x ∈ OS, MapV (capA st s x) t) :
      ∃ x ∈ OS, MapV (capA st s' x) t := by
    obtain ⟨x, hx, hxmap⟩ := backed
    have different : x ≠ slot := by
      rintro rfl
      exact distinct (preName _ hxmap)
    exact ⟨x, hx, (other x hx different).symm ▸ hxmap⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p reach ht hk
    exact carry p (fun eq => absent1 (eq.symm ▸ reach)) (h.lookup.bk1 p (desc1 p reach) ht hk)
  · intro p reach ht
    exact carry p (fun eq => absent2 (eq.symm ▸ reach)) (h.lookup.bk2 p (desc2 p reach) ht)
  · intro p hp x hx named
    apply h.lookup.kt p hp x hx
    by_cases he : x = slot
    · subst x
      simpa [NamesV, old] using (show ptr = p by simpa [NamesV, new] using named)
    · rwa [other x hx he] at named
  · intro x hx y hy p size hu hm
    by_cases ey : y = slot
    · subst y
      simp [MapV, new] at hm
    rw [other y hy ey] at hm
    by_cases ex : x = slot
    · subst x
      obtain ⟨rfl, _⟩ := postUnmapped p size hu
      exact noAlias y hy ey hm
    rw [other x hx ex] at hu
    exact h.lookup.ex x hx y hy p size hu hm
  · intro x hx p size hu o ho h8
    by_cases ex : x = slot
    · subst x
      obtain ⟨rfl, rfl⟩ := postUnmapped p size hu
      exact zero o ho h8
    rw [other x hx ex] at hu
    obtain ⟨word, _, empty⟩ := unmapped.words (kb := L.ksb s) hx hu.toSlot ho h8
    exact (z _ word).elim (·.trans empty) id
  · refine ⟨?_, ?_, fun p reach hp => h.lookup.vh.2.2 p (desc2 p reach) hp⟩
    · intro x hx p size hu
      by_cases ex : x = slot
      · subst x
        obtain ⟨rfl, rfl⟩ := postUnmapped p size hu
        exact ⟨12, by decide, object⟩
      rw [other x hx ex] at hu
      exact h.lookup.vh.1 x hx p size hu
    · intro p reach hp hk
      rcases h.lookup.vh.2.1 p (desc1 p reach) hp hk with obj | ⟨r, obj, granule, x, hx, a, cap⟩
      · exact Or.inl obj
      · have different : x ≠ slot := by rintro rfl; rw [old] at cap; cases cap
        exact Or.inr ⟨r, obj, granule, x, hx, a, (other x hx different).trans cap⟩

/-- The exact post of a final mapped PageTable unmap. -/
structure S1aPageTableClear (st : machine.Store S) [L : LawfulStore st]
    (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits : U64 → Nat)
    (s out : S) (slot ptr : U64) : Prop where
  lookup : VsLk st H OS Pp Tb Te Kt Lv Re bits out
  table : TabKeep st s out
  headers : HrW st Hr s out
  finality : ∀ y ∈ OS, y ≠ slot → ¬ NmC st y ptr s
  memory : VsZ st (L.ksb s) Pt s out
  cap : capA st out slot = .PageTable ptr false 0#u64 0#u64
  other : ∀ x ∈ OS, x ≠ slot → capA st out x = capA st s x
  absent1 : ¬ VsReach st (PoolSet st Pp out) ∅ Lv out ptr
  absent2 : ¬ S2Reach st (PoolSet st Pp out) Re bits out ptr
  empty : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem out (wa ptr o) = 0#u64

set_option maxHeartbeats 3000000 in
/-- The mapped unmap decoder preserves lookup and the unmapped-object facts
through caller restart, the active walk, the explicit object zero, and the cap write. -/
theorem vspace.decode_page_table.unmapMappedEffect {A : Type _} {ar : machine.Arch A}
    {Cs Vc Ub U Ac Rp Nt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot ptr asid va : U64}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (h : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr true asid va) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr true asid va))
    (pt : PtCap st Pt OS s) (ept : EptPlaced st H OS Pt s)
    (objects : PtObjects st H OS s) (high : HvObjects st H OS s)
    (headerObjects : ∀ r ∈ Hr, H r = some (.other 13))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap len slot (.PageTable ptr true asid va)
      buf extra ⦃ _ q _ => q = s ∨ S1aPageTableClear st H OS Pt Pp Tb Hr Te Kt Lv Re bits s q slot ptr ⦄ := by
  have vr := I.del.vr
  have queues := D.bxi.1.choose_spec.choose_spec
  have oldCap := okinj ((capA_eq s slot).symm.trans cap)
  have pageObject : H ptr = some (.other 12) := objects slot P.src ptr true asid va oldCap
  have ptrPlaced := pt slot P.src ptr true asid va oldCap
  have ptrAligned : Aligned ptr := by
    apply vr.al
    exact Or.inl ⟨ptr, ptrPlaced, 0#u64, by simp, by simp, (SFF.wadd0' ptr).symm⟩
  have fits : ptr.val + 4096 ≤ 2 ^ 64 := P.heap.fits ptr _ pageObject
  have unmapped := ept.unmZ h P.heap pt
  obtain ⟨_, linked, ranges, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  rw [if_pos rfl]
  by_cases uniqueCap : ∀ y ∈ OS, y ≠ slot → ¬ NmC st y ptr s
  swap
  · simp only [not_forall, not_not] at uniqueCap
    obtain ⟨y, hy, different, named⟩ := uniqueCap
    rw [is_final.false_nmO P.os linked ranges kinds P.src cap hy different named, bind_ok]
    exact spec_ite (fun e => absurd e (by decide)) (fun _ => (WP.spec_ok _).2 (Or.inl rfl))
  refine WP.spec_bind (P0.cdt.is_final_capability.p0 st s slot L.total) fun final _ => ?_
  refine spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 (Or.inl rfl))
  refine WP.spec_bind (stt_vk vr queues queues.curT) fun q ⟨restart, frame⟩ => ?_
  have caps1 x (hx : x ∈ OS) : capA st q x = capA st s x := by
    have kept := stt_capk P.os queues queues.curT restart x hx
    rw [capA_eq, capA_eq] at kept
    exact okinj kept
  have r2q := h.keep place.pools place.tables place.granules place.stage2 place.high restart.1 frame caps1
    (fun x hx _ _ hu _ ho al => frame _ (unmapped.words (kb := L.ksb s) hx hu.toSlot ho al).1)
  have placeq : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb q) := by rw [restart.1]; exact place
  have vrq : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb q) Pt := by rw [restart.1]; exact vr
  have found := r2q.walk slot P.src ptr asid va ((caps1 slot P.src).trans oldCap)
  simp only [ite_true, ite_eq_left rfl, Std.bind_assoc, uncurry_apply_pair]
  refine WP.spec_bind (vspace.unmap_page_table.activeUnr hA hPl a r2q placeq vrq.al found) ?_
  rintro ⟨m, a'⟩ ⟨cleared, highKeep, parent2, parent1, write⟩
  simp only [Std.bind_assoc, uncurry_apply_pair]
  have writesM := Wr0.w (fun b hb => vrq.al b (Or.inl hb)) write
  have tabM : TabKeepOrZero st q m := ⟨writesM.1, fun j => by
    rw [writesM.1]
    exact cleared _ (Or.inr (asW_at (L.ksb q) j))⟩
  have rootM := found.root.activeZero place.pools tabM cleared
  have notReach1 : ¬ VsReach st (PoolSet st Pp m) ∅ Lv m ptr := by
    apply VsReach.falseOfNoParent rootM
    rintro ⟨b, p, o, reach, level, width, al, addr, tag, target⟩
    exact parent1 ⟨b, p, o, reach.poolMono tabM.poolSet, level, width, al, addr, tag, target⟩
  have notReach2 : ¬ S2Reach st (PoolSet st Pp m) Re bits m ptr := by
    apply S2Reach.falseOfNoParent rootM
    rintro ⟨b, p, o, reach, level, width, al, addr, tag, target⟩
    exact parent2 ⟨b, p, o, reach.poolMono tabM.poolSet, level, width, al, addr, tag, target⟩
  have mid1 := r2q.stage1.activeZero place.pools place.tables tabM cleared
  have mid2 := r2q.stage2.activeZero place.pools place.granules place.stage2 tabM cleared highKeep
  have baseM := writesM.1.trans restart.1
  have beforeZero : ∀ x ∈ OS, obj.Slot.cap st x m = obj.Slot.cap st x s :=
    fun x hx => (capk_vsr vrq P.os (writesM.mono fun _ hw => Or.inl hw) x hx).trans
      (stt_capk P.os queues queues.curT restart x hx)
  refine WP.spec_bind (LawfulStore.zero_spec m ptr 4096#u64) fun qz ze => ?_
  subst qz
  simp only [bind_ok, uncurry_apply_pair]
  refine WP.spec_bind (set_cap_ptu vr P.os P.src (canon_pt cap) _) fun out ⟨keep, others, written, kout⟩ => ?_
  have zeroWrites : WritesIn st m (L.zr m ptr 4096#u64) (PtW Pt) :=
    ⟨L.ksb_zr _ _ _, L.cpu_zr _ _ _, fun b hb hn => zr_ptw ptrAligned fits hb
      (fun ⟨o, ho, al, addr⟩ => hn ⟨ptr, ptrPlaced, o, ho, al, addr⟩)⟩
  have baseOut := kout.trans ((L.ksb_zr _ _ _).trans baseM)
  have after : VsZ st (L.ksb s) Pt m out := (zr_vsz vr.al ptrAligned fits).trans keep.vsz
  have afterM : VsZ st (L.ksb m) Pt m out := by rw [baseM]; exact after
  have post : VsZ st (L.ksb s) Pt s out := by
    have cleared' : VsZ st (L.ksb s) Pt q m := by rw [← restart.1]; exact cleared
    exact frame.vsz.trans (cleared'.trans after)
  have tabOut : TabKeepOrZero st m out := ⟨baseOut.trans baseM.symm, fun j => by
    rw [baseOut, baseM]
    exact after _ (Or.inr (asW_at (L.ksb s) j))⟩
  have tab : TabKeepOrZero st s out := ⟨baseOut, fun j => by
    rw [baseOut]
    exact post _ (Or.inr (asW_at (L.ksb s) j))⟩
  have keptCaps : ∀ x ∈ OS, x ≠ slot → capA st out x = capA st s x := by
    intro x hx different
    have eq := (others x hx different).trans ((capk_vsr vr P.os (zeroWrites.mono fun _ hw => Or.inl hw) x hx).trans (beforeZero x hx))
    rw [capA_eq, capA_eq] at eq
    exact okinj eq
  have newCap := okinj ((capA_eq out slot).symm.trans written)
  have absent1 : ¬ VsReach st (PoolSet st Pp out) ∅ Lv out ptr :=
    fun reach => notReach1 (reach.activeZero mid1 place.pools place.tables tabOut afterM)
  have absent2 : ¬ S2Reach st (PoolSet st Pp out) Re bits out ptr :=
    fun reach => notReach2 (reach.activeZero mid2 place.pools place.granules place.stage2 tabOut afterM)
  have empty (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) : L.mem out (wa ptr o) = 0#u64 := by
    rw [keep _ (Or.inl ⟨ptr, ptrPlaced, o, ho, al, rfl⟩)]
    exact zr_ptw0 ptrAligned fits ho al
  have lookup := h.clearMappedPageTable place tab post unmapped absent1 absent2
    pageObject oldCap newCap keptCaps (MapV.notOfFinalPageTable P.heap high kinds P.src oldCap pageObject uniqueCap) empty
  have asids : TabKeep st s out := ⟨baseOut, fun i => by
    rw [baseOut]
    have wi := asW_at (L.ksb s) i
    have ow := vr.al _ (Or.inr wi)
    exact (keep _ (Or.inr wi)).trans
      ((zeroWrites.mem_eq ow (fun p => ptKs _ p wi)).trans
        ((writesM.mem_eq ow (fun p => ptKs _ p wi)).trans (frame _ (Or.inr wi))))⟩
  have headers : HrW st Hr s out := by
    intro r hr
    have placeWord : PtW Pt (wa r 4088#u64) :=
      ⟨r, place.tables (place.high.sub hr), 4088#u64, by decide, by decide, rfl⟩
    have obj := headerObjects r hr
    have distinct : r ≠ ptr := by rintro rfl; rw [pageObject] at obj; cases obj
    have outside : ¬ ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ wa r 4088#u64 = wa ptr o := by
      rintro ⟨o, ho, _, eq⟩
      exact tableWordsNe P.heap obj pageObject distinct (by decide) ho eq
    exact (keep _ (Or.inl placeWord)).trans
      ((zr_ptw ptrAligned fits (vr.al _ (Or.inl placeWord)) outside).trans
        ((highKeep r hr).trans (frame _ (Or.inl placeWord))))
  exact (WP.spec_ok _).2 (Or.inr ⟨lookup, asids, headers, uniqueCap, post, newCap, keptCaps, absent1, absent2, empty⟩)


end mapped

end Fl4ProofsA64.P1.W7.R.ST
