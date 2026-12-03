/-
P3 (aarch64, A64-P3 Untyped W2): **the dead-object drop for the VSpace relations** (Design 1A), the parts of
`UtDropA` that waited for `vsrel-1a`.

* `utVsPath_dropA`, `utS2Reach_dropA`: reachability over the retained sets is reachability over the old ones.
* **`utDrop_vsRelA`**, **`utDrop_extVsRelA`**: `VsRelA` / `ExtVsRelA` at the filtered sets and `detype D σ`, FL4's
  memory unchanged.
* **`utDrop_setsInHA`**: `SetsInHA` at the dropped heap.

Each takes only **`UtVsClosA`**, "nothing reachable from the ASID table refers into `D`" (Design 1A asks nothing of
entries in unreachable pools and tables), and for `SetsInHA` that `D` does not cut an object of the heap. Their
producers (A64 P1 / S1A reachability) are not part of this module. No named premise.
-/
import Fl4ProofsA64.P3.UtDropA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

local notation "wa" => core.num.U64.wrapping_add

variable {D : Set Fl4SpecA64.ObjRef}

theorem utDropSet_memA {X : Set U64} {p : U64} : p ∈ dropSetA D X ↔ p ∈ X ∧ specPtr p ∉ D := Iff.rfl

theorem utDropSet_subA (X : Set U64) : dropSetA D X ⊆ X := fun _ h => h.1

/-- **[closure]** Nothing reachable from the ASID table refers into `D`: the table's pools, the roots held by an
active pool, and the targets of the table descriptors of every reachable Stage-1 / high-window and Stage-2 table. -/
structure UtVsClosA (D : Set Fl4SpecA64.ObjRef) (Pp Tb Y X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64)
    (ksb : U64) (σ : Fl4SpecA64.State Unit) : Prop where
  tpool : ∀ hi : U64, hi.val < 128 → mem (atAF ksb hi) ≠ 0#u64 → specPtr (mem (atAF ksb hi)) ∉ D
  ent : ∀ p ∈ Pp, specPtr p ∉ D → ActivePoolA mem ksb p → ∀ lo : U64, lo.val < 512 → mem (peAF p lo) ≠ 0#u64 →
    specPtr (untagA (mem (peAF p lo))) ∉ D
  tab : ∀ tag sh q, (tag = 0#u64 ∨ tag = 2#u64) → VsPathA Pp Tb Y mem ksb tag sh q → 12 < sh →
    (q ∈ Tb ∨ ∃ y ∈ Y, q = wa y 4096#u64) → ∀ i : U64, i.val < 512 → dBitA (mem (peAF q i)) 0 = true →
    dBitA (mem (peAF q i)) 1 = true → dTabA (mem (peAF q i)) ∈ Tb → specPtr (dTabA (mem (peAF q i))) ∉ D
  s2root : ∀ r, ActiveS2RootA Pp X σ r → specPtr r ∉ D → ∀ i : U64, i.val < 1024 →
    i.val < Fl4SpecA64.s2Geom.topMask + 1 →
    dBitA (mem (peAF r i)) 0 = true → dBitA (mem (peAF r i)) 1 = true → dTabA (mem (peAF r i)) ∈ T2 →
    specPtr (dTabA (mem (peAF r i))) ∉ D
  s2pt : ∀ t, S2ReachA Pp X T2 Sh2 mem σ t → t ∈ T2 → 12 < Sh2 t → ∀ i : U64, i.val < 512 → dBitA (mem (peAF t i)) 0 = true →
    dBitA (mem (peAF t i)) 1 = true → dTabA (mem (peAF t i)) ∈ T2 → specPtr (dTabA (mem (peAF t i))) ∉ D

variable {Pp Tb Y X T2 : Set U64} {Sh2 Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

theorem utActiveAsid_dropA {asid raw : U64} (h : ActiveAsidRootA mem ksb (dropSetA D Pp) asid raw) :
    ActiveAsidRootA mem ksb Pp asid raw := by
  obtain ⟨hi, lo, h1, h2, h3, pool, hp, rest⟩ := h
  exact ⟨hi, lo, h1, h2, h3, pool, hp.1, rest⟩

theorem utVsPath_dropA {tag : U64} {sh : Nat} {q : U64}
    (h : VsPathA (dropSetA D Pp) (dropSetA D Tb) (dropSetA D Y) mem ksb tag sh q) :
    VsPathA Pp Tb Y mem ksb tag sh q := by
  induction h with
  | native ha ht hm => exact .native (utActiveAsid_dropA ha) ht hm.1
  | high ha ht hm => exact .high (utActiveAsid_dropA ha) ht hm.1
  | child _ hm h12 hi h3 ih =>
    exact .child ih (hm.imp And.left fun ⟨y, hy, e⟩ => ⟨y, hy.1, e⟩) h12 hi h3

theorem utVsReach_dropA {q : U64} (h : VsReachA (dropSetA D Pp) (dropSetA D Tb) (dropSetA D Y) mem ksb q) :
    VsReachA Pp Tb Y mem ksb q := by
  obtain ⟨tag, sh, ht, hp⟩ := h
  exact ⟨tag, sh, ht, utVsPath_dropA hp⟩

/-- A descriptor relation over `Tb` is one over the retained tables when its table target is retained. -/
theorem utPteRel_dropA {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (h : PteRelA Tb Lv k w pte)
    (hk : k < 3 → dBitA w 0 = true → dBitA w 1 = true → dTabA w ∈ Tb → specPtr (dTabA w) ∉ D) :
    PteRelA (dropSetA D Tb) Lv k w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, ⟨h6, hk h1 h2 h3 h6⟩, h7⟩
  | pagePTE _ _ _ _ => exact h

theorem utDrop_vsRelA (h : VsRelA Pp Tb Lv X Y mem ksb σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ) :
    VsRelA (dropSetA D Pp) (dropSetA D Tb) Lv (dropSetA D X) (dropSetA D Y) mem ksb (Fl4SpecA64.detype D σ) := by
  refine
    { table := fun hi hh => h.table hi hh
      tmem := fun hi hh hn => ⟨h.tmem hi hh hn, C.tpool hi hh hn⟩
      pool := fun p hp => ?_
      kind := fun p hp ha lo hl => ?_
      asid0 := h.asid0
      pt := fun p hp => ?_
      high := fun y hy => ?_
      lv := fun p hp => h.lv p hp.1
      al := fun p hp => h.al p hp.1
      pal := fun p hp => h.pal p hp.1
      yal := fun y hy => h.yal y hy.1
      ytb := fun y hy m => h.ytb y hy.1 m.1 }
  · obtain ⟨f, hk, hf⟩ := h.pool p hp.1
    exact ⟨f, (detype_keptA σ hp.2).trans hk, hf⟩
  · have k := h.kind p hp.1 ha lo hl
    have e := C.ent p hp.1 hp.2 ha lo hl
    by_cases h0 : mem (peAF p lo) = 0#u64
    · exact Or.inl h0
    rcases k with k | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨a, ⟨b, e h0⟩, c⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, e h0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, e h0⟩))
  · obtain ⟨t, hk, ht, he⟩ := h.pt p hp.1
    refine ⟨t, (detype_keptA σ hp.2).trans hk, ht, fun hr i hi => ?_⟩
    have hr' := utVsReach_dropA hr
    refine utPteRel_dropA (he hr' i hi) fun hk3 b0 b1 m => ?_
    obtain ⟨tag, sh, htag, path⟩ := hr'
    rcases (h.path_props path).2 with ⟨-, -, hsh⟩ | ⟨-, hsh, -⟩
    · exact C.tab tag sh p htag path (by omega) (Or.inl hp.1) i hi b0 b1 m
    · exact C.tab tag sh p htag path (by omega) (Or.inl hp.1) i hi b0 b1 m
  · obtain ⟨l1, hk, he⟩ := h.high y hy.1
    refine ⟨l1, (detype_keptA σ hy.2).trans hk, fun ha i hi => ?_⟩
    obtain ⟨asid, raw, h1, h2, h3⟩ := ha
    have h1' := utActiveAsid_dropA h1
    have hr : VsPathA Pp Tb Y mem ksb 2#u64 30 (wa y 4096#u64) := by
      have p : VsPathA Pp Tb Y mem ksb 2#u64 30 (wa (untagA raw) 4096#u64) :=
        .high h1' h2 (by rw [h3]; exact hy.1)
      rw [h3] at p
      exact p
    exact utPteRel_dropA (he ⟨asid, raw, h1', h2, h3⟩ i hi) fun _ b0 b1 m =>
      C.tab _ _ _ (Or.inr rfl) hr (by decide) (Or.inr ⟨y, hy.1, rfl⟩) i hi b0 b1 m

theorem utActiveS2_dropA {r : U64}
    (h : ActiveS2RootA (dropSetA D Pp) (dropSetA D X) (Fl4SpecA64.detype D σ) r) : ActiveS2RootA Pp X σ r := by
  obtain ⟨hr, asid, p, f, ha, hp, htab, hk, hf⟩ := h
  exact ⟨hr.1, asid, p, f, ha, hp.1, htab, (detype_someA.1 hk).2, hf⟩

theorem utS2Reach_dropA {t : U64}
    (h : S2ReachA (dropSetA D Pp) (dropSetA D X) (dropSetA D T2) Sh2 mem (Fl4SpecA64.detype D σ) t) :
    S2ReachA Pp X T2 Sh2 mem σ t := by
  induction h with
  | root ha => exact .root (utActiveS2_dropA ha)
  | stepRoot ha hi h3 hm => exact .stepRoot (utActiveS2_dropA ha) hi h3 hm.1
  | stepPt _ ht h12 hi h3 hm ih => exact .stepPt ih ht.1 h12 hi h3 hm.1

theorem utDrop_extVsRelA (h : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (C : UtVsClosA D Pp Tb Y X T2 Sh2 mem ksb σ) :
    ExtVsRelA (dropSetA D Pp) (dropSetA D Tb) (dropSetA D X) (dropSetA D Y) (dropSetA D T2) Sh2 mem
      (Fl4SpecA64.detype D σ) := by
  have ptSub : ∀ q, q ∈ VsPtA (dropSetA D Pp) (dropSetA D Tb) (dropSetA D Y) → q ∈ VsPtA Pp Tb Y := fun q m => by
    rcases m with m | m | ⟨y, hy, e⟩
    · exact Or.inl m.1
    · exact Or.inr (Or.inl m.1)
    · exact Or.inr (Or.inr ⟨y, hy.1, e⟩)
  refine
    { s2root := fun r hr => ?_
      s2pt := fun t ht => ?_
      tsh := fun t ht => h.tsh t ht.1
      wl0 := fun y hy => h.wl0 y hy.1
      wlo := fun y hy => h.wlo y hy.1
      xal := fun r hr => h.xal r hr.1
      tal := fun t ht => h.tal t ht.1
      pgd := fun q hq => ?_
      t2x := fun t ht r hr => h.t2x t ht.1 r hr.1
      ypg := fun y hy m => h.ypg y hy.1 (ptSub _ m)
      ypp := fun y hy m => h.ypp y hy.1 m.1 }
  · obtain ⟨es, hk, he⟩ := h.s2root r hr.1
    refine ⟨es, (detype_keptA σ hr.2).trans hk, fun ha i hi htop => ?_⟩
    have ha' := utActiveS2_dropA ha
    obtain ⟨d, at'⟩ := he ha' i hi htop
    exact ⟨d.mono fun b0 b1 _ g => ⟨⟨g.1, C.s2root r ha' hr.2 i hi htop b0 b1 g.1⟩, g.2⟩, at'⟩
  · obtain ⟨pt, hk, hty, he⟩ := h.s2pt t ht.1
    refine ⟨pt, (detype_keptA σ ht.2).trans hk, hty, fun hr i hi => ?_⟩
    have hr' := utS2Reach_dropA hr
    obtain ⟨d, at'⟩ := he hr' i hi
    refine ⟨d.mono fun b0 b1 h12 g => ⟨⟨g.1, C.s2pt t hr' ht.1 h12 i hi b0 b1 g.1⟩, g.2⟩, at'⟩
  · have hq' : q ∈ S2PgE X T2 := by
      rcases hq with m | ⟨r, hr, e⟩
      · exact Or.inl m.1
      · exact Or.inr ⟨r, hr.1, e⟩
    obtain ⟨a, b⟩ := h.pgd q hq'
    exact ⟨fun m => a (ptSub _ m), fun m => b m.1⟩

/-- **`SetsInHA` after the drop**, when `D` does not cut a heap object. -/
theorem utDrop_setsInHA {Z : XSetsA} {H : Heap} (h : SetsInHA Z H)
    (whole : ∀ q z, H q = some (.other z) → specPtr q ∈ D → ∀ p : U64, q.val ≤ p.val → p.val < q.val + 2 ^ z →
      specPtr p ∈ D) :
    SetsInHA (dropZA D Z) (dropHA D H) := by
  have keep : ∀ q z (p : U64), H q = some (.other z) → q.val ≤ p.val → p.val < q.val + 2 ^ z → specPtr p ∉ D →
      dropHA D H q = some (.other z) := fun q z p hq h1 h2 hp =>
    dropHA_someA.2 ⟨fun hd => hp (whole q z hq hd p h1 h2), hq⟩
  refine { pages := fun p hp => ?_, roots := fun p hp => ?_ }
  · have hp' : p ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V ∧ specPtr p ∉ D := by
      rcases hp with ((m | m) | m) | m
      · exact ⟨Or.inl (Or.inl (Or.inl m.1)), m.2⟩
      · exact ⟨Or.inl (Or.inl (Or.inr m.1)), m.2⟩
      · exact ⟨Or.inl (Or.inr m.1), m.2⟩
      · exact ⟨Or.inr m.1, m.2⟩
    obtain ⟨q, z, hq, h1, h2⟩ := h.pages p hp'.1
    exact ⟨q, z, keep q z p hq h1 (by omega) hp'.2, h1, h2⟩
  · have hp' : p ∈ Z.X ∪ Z.Y ∧ specPtr p ∉ D := by
      rcases hp with m | m
      · exact ⟨Or.inl m.1, m.2⟩
      · exact ⟨Or.inr m.1, m.2⟩
    obtain ⟨q, z, hq, h1, h2⟩ := h.roots p hp'.1
    exact ⟨q, z, keep q z p hq h1 (by omega) hp'.2, h1, h2⟩

end Fl4ProofsA64.P3
