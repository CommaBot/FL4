/-
P3 (aarch64, A64-P3 Untyped W2): **the dead-object drop for the remaining VSpace-side and J12 fields** of the
unified record: `pp`, `s1`, `ptH`, `tabInj`, `poolOff`, `vsVc`, `SlotApA.vs` / `.ext`, `DeadExtA.asid`,
`UnmPtSpecA`, `tabS1`, `tabExt`, `utIpc`, `origLive`, `nullOrig`.

FL4's memory is unchanged; the record moves to the filtered sets, `dropHA D H`, `detype D σ`, `dropMA D m`. Each lemma
takes only the closure facts it needs, "no retained object refers into `D`"; their producers are not part of this
module. `origLive` uses `nullOrig` and "the removed objects' slots hold the null cap". No named premise.
-/
import Fl4ProofsA64.P3.UtDropVsA
import Fl4ProofsA64.P3.VsTabJA
import Fl4ProofsA64.P3.FinVsXA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {D : Set Fl4SpecA64.ObjRef} {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem utSlotWA_dropA {th : TypedHeapA} {y : U64} (h : SlotWA (dropThA D th) y) : SlotWA th y := by
  rcases h with ⟨p, h⟩ | ⟨p, r, hp, rest⟩
  · refine Or.inl ⟨p, ?_⟩
    rcases h with ⟨r, hr, rest⟩ | ⟨ht, rest⟩
    · exact Or.inl ⟨r, (dropThA_someA.1 hr).2, rest⟩
    · exact Or.inr ⟨(dropThA_someA.1 ht).2, rest⟩
  · exact Or.inr ⟨p, r, (dropThA_someA.1 hp).2, rest⟩

theorem utVsFoot_dropA {Pp Tb Y : Set U64} {ksb b : U64}
    (h : VsFootA (dropSetA D Pp) (dropSetA D Tb) (dropSetA D Y) ksb b) : VsFootA Pp Tb Y ksb b := by
  cases h with
  | asid hi h => exact .asid hi h
  | pool p lo hp h => exact .pool p lo hp.1 h
  | pt p i hp h => exact .pt p i hp.1 h
  | high y i hy h => exact .high y i hy.1 h

theorem utExtFoot_dropA {X Y T2 : Set U64} {b : U64}
    (h : ExtFootE (dropSetA D X) (dropSetA D Y) (dropSetA D T2) b) : ExtFootE X Y T2 b := by
  cases h with
  | s2lo r i hr hi => exact .s2lo r i hr.1 hi
  | s2hi r i hr hi => exact .s2hi r i hr.1 hi
  | s2pt t i ht hi => exact .s2pt t i ht.1 hi
  | wl0 y hy => exact .wl0 y hy.1
  | wlo y i hy hi => exact .wlo y i hy.1 hi

/-- The footprint over the retained sets is part of the old one. -/
theorem utFootA_dropA {Z : XSetsA} {s : S} {w : U64} (h : FootA (L := L) (dropZA D Z) s w) :
    FootA (L := L) Z s w := by
  cases h with
  | slot y w hy hw => exact .slot y w (utSlotWA_dropA hy) hw
  | nslot w h =>
    refine .nslot w ?_
    cases h with
    | node c w hc hw => exact .node c w hc hw
    | cur w hw => exact .cur w hw
    | tcb t w ht hw => exact .tcb t w ht.1 hw
    | sc c hc => exact .sc c hc.1
    | vcpu v w hv hw => exact .vcpu v w hv.1 hw
    | irq i hi => exact .irq i hi
    | cur2 w hw => exact .cur2 w hw
    | glob w hw => exact .glob w hw
    | tcb2 t w ht hw => exact .tcb2 t w ht.1 hw
    | sc2 c hc => exact .sc2 c hc.1
    | vs w hw => exact .vs w (utVsFoot_dropA hw)
    | ext w hw => exact .ext w (utExtFoot_dropA hw)

theorem utRelPA_dropA {Z : XSetsA} {m : Fl4SpecA64.McState} {p : Fl4SpecA64.ObjRef}
    (h : RelPA (dropZA D Z) (dropMA D m) p) : RelPA Z m p := by
  rcases h with ⟨q, h, e⟩ | ⟨t, h, e⟩ | ⟨c, h, e⟩ | ⟨v, h, e⟩ | ⟨r, h, e⟩ | ⟨r, h, e⟩ | ⟨q, h, e⟩ | ⟨q, h, e⟩ |
    ⟨q, h, e⟩
  · refine Or.inl ⟨q, ?_, e⟩
    intro hn
    apply h
    show dropThA D Z.th q = none
    unfold dropThA
    split_ifs
    · rfl
    · exact hn
  · exact Or.inr (Or.inl ⟨t, h.1, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, h.1, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, h.1, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h.1, e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h.1, e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h.1, e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h.1, e⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, h.1, e⟩)))))))

/-- `pp` and `s1`. -/
theorem utDrop_ppS1A {Z : XSetsA} {Pp Tb : Set U64} (hp : Z.Pp = Pp) (hs : Z.S1 ⊆ Tb) :
    (dropZA D Z).Pp = dropSetA D Pp ∧ (dropZA D Z).S1 ⊆ dropSetA D Tb :=
  ⟨by rw [← hp]; rfl, fun _ h => ⟨hs h.1, h.2⟩⟩

theorem utDrop_ptHA {H : Heap} {P : Set U64} (h : PtHA H P)
    (whole : ∀ q z, H q = some (.other z) → specPtr q ∈ D → ∀ p : U64, q.val ≤ p.val → p.val < q.val + 2 ^ z →
      specPtr p ∈ D) : PtHA (dropHA D H) (dropSetA D P) := by
  intro p hp
  obtain ⟨q, z, hq, h1, h2⟩ := h p hp.1
  exact ⟨q, z, dropHA_someA.2 ⟨fun hd => hp.2 (whole q z hq hd p h1 (by omega)), hq⟩, h1, h2⟩

theorem utDrop_tabInjA {σ : Fl4SpecA64.State Unit}
    (h : ∀ i j p, σ.archState.armAsidTable i = some p → σ.archState.armAsidTable j = some p → i = j) :
    ∀ i j p, (Fl4SpecA64.detype D σ).archState.armAsidTable i = some p →
      (Fl4SpecA64.detype D σ).archState.armAsidTable j = some p → i = j := h

/-- `poolOff`. `hw`: the objects holding a live pool's words are retained. -/
theorem utDrop_poolOffA {H : Heap} {Cs OS : Set U64} {s : S} (h : PoolOff st H Cs OS s)
    (hw : ∀ i, vspace.asid_table st s i ⦃ pool => pool ≠ 0#u64 → ∀ asid : U64, ∀ p k, H p = some k →
      InObj p k (wa pool (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) → specPtr p ∉ D ⦄) :
    PoolOff st (dropHA D H) Cs (dropSetA D OS) s := by
  intro i
  refine WP.spec_mono (WP.spec_and (h i) (hw i)) fun pool ⟨a, b⟩ hn asid => ?_
  obtain ⟨al, om, sg, os, ks⟩ := a hn asid
  obtain ⟨-, p, k, hk, hkind, hin⟩ := om
  refine ⟨al, ⟨al, p, k, dropHA_someA.2 ⟨b hn asid p k hk hin, hk⟩, hkind, hin⟩, fun m => sg ?_,
    fun y hy => os y hy.1, ks⟩
  obtain ⟨a', p', k', hk', rest⟩ := m
  exact ⟨a', p', k', (dropHA_someA.1 hk').2, rest⟩

theorem utDrop_vsVcA {Z : XSetsA} {kb : U64} (h : ∀ b, VsFootA Z.Pp Z.S1 Z.Y kb b → ¬ VcW Z.V b) :
    ∀ b, VsFootA (dropZA D Z).Pp (dropZA D Z).S1 (dropZA D Z).Y kb b → ¬ VcW (dropZA D Z).V b := by
  intro b hb hv
  obtain ⟨v, hv, rest⟩ := hv
  exact h b (utVsFoot_dropA hb) ⟨v, hv.1, rest⟩

/-- `SlotApA`'s two VSpace fields. -/
theorem utDrop_slotApVsA {Z : XSetsA} {H : Heap} {OS : Set U64} {kb : U64} (h : SlotApA Z H OS kb) :
    (∀ b, VsFootA (dropZA D Z).Pp (dropZA D Z).S1 (dropZA D Z).Y kb b →
        ¬ InOS (dropSetA D OS) b ∧ ∀ t ∈ (dropHA D H).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) ∧
      ∀ b, ExtFootE (dropZA D Z).X (dropZA D Z).Y (dropZA D Z).T2 b →
        ¬ InOS (dropSetA D OS) b ∧ ∀ t ∈ (dropHA D H).tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  have tc : ∀ t ∈ (dropHA D H).tcbs, t ∈ H.tcbs := fun t ht => by
    rw [dropHA_tcbsA] at ht
    exact ht.1
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨a, c⟩ := h.vs b (utVsFoot_dropA hb)
    exact ⟨fun ⟨y, hy, r⟩ => a ⟨y, hy.1, r⟩, fun t ht => c t (tc t ht)⟩
  · obtain ⟨a, c⟩ := h.ext b (utExtFoot_dropA hb)
    exact ⟨fun ⟨y, hy, r⟩ => a ⟨y, hy.1, r⟩, fun t ht => c t (tc t ht)⟩

/-- `DeadExtA.asid`. `hdead`: a retained object dead after the drop was dead before. -/
theorem utDrop_deadAsidA {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → ¬ DeadA st OS .pool s p)
    (hpool : ∀ i p, σ.archState.armAsidTable i = some (specPtr p) → specPtr p ∉ D)
    (hdead : ∀ k p, specPtr p ∉ D → DeadA st (dropSetA D OS) k s p → DeadA st OS k s p) :
    ∀ i p, (Fl4SpecA64.detype D σ).archState.armAsidTable i = some (specPtr p) →
      ¬ DeadA st (dropSetA D OS) .pool s p :=
  fun i p ht hd => h i p ht (hdead _ p (hpool i p ht) hd)

theorem utDrop_tabOffA {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} {p : U64} (T : TabOffA (L := L) Z m s p) :
    TabOffA (L := L) (dropZA D Z) (dropMA D m) s p := by
  refine ⟨fun i hi h => T.mem i hi ?_, fun q hq => T.obj q ?_⟩
  · have e : ({ dropZA D Z with S1 := ∅ } : XSetsA) = dropZA D { Z with S1 := ∅ } := by
      have : dropSetA D (∅ : Set U64) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
      simp [dropZA, this]
    rw [e] at h
    exact utFootA_dropA h
  · have e : ({ dropZA D Z with S1 := ∅ } : XSetsA) = dropZA D { Z with S1 := ∅ } := by
      have : dropSetA D (∅ : Set U64) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
      simp [dropZA, this]
    rw [e] at hq
    exact utRelPA_dropA hq

theorem utDrop_extTabOffA {Z : XSetsA} {m : Fl4SpecA64.McState} {s : S} (T : ExtTabOffA (L := L) Z m s) :
    ExtTabOffA (L := L) (dropZA D Z) (dropMA D m) s := by
  have e : extZA (dropZA D Z) = dropZA D (extZA Z) := by
    have : dropSetA D (∅ : Set U64) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
    simp [extZA, dropZA, this]
  refine ⟨fun q hq i hi h => ?_, fun p hp h => ?_⟩
  · rw [e] at h
    refine T.mem q ?_ i hi (utFootA_dropA h)
    rcases hq with hq | ⟨y, hy, ey⟩
    · refine Or.inl ?_
      rcases hq with m | ⟨r, hr, er⟩
      · exact Or.inl m.1
      · exact Or.inr ⟨r, hr.1, er⟩
    · exact Or.inr ⟨y, hy.1, ey⟩
  · rw [e] at h
    refine T.obj p ?_ (utRelPA_dropA h)
    exact hp.imp And.left (Or.imp And.left And.left)

/-- `UnmPtSpecA`. `hobj`: the object a retained unmapped cap names is retained. -/
theorem utDrop_unmPtA {Z : XSetsA} {m : Fl4SpecA64.McState} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (h : UnmPtSpecA st Z m OS s σ)
    (hobj : ∀ u ∈ dropSetA D OS, ∀ p,
      (∃ asid va, capA st s u = .PageTable p false asid va) ∨ (∃ asid, capA st s u = .Pml4 p false asid) ∨
        (∃ asid va, capA st s u = .Ept p 0#u64 false asid va) ∨
        (∃ asid, capA st s u = .HighVSpace p false asid) → specPtr p ∉ D) :
    UnmPtSpecA st (dropZA D Z) (dropMA D m) (dropSetA D OS) s (Fl4SpecA64.detype D σ) := by
  have tab : ∀ ty p, specPtr p ∉ D → UnmTabA st Z m s σ ty p →
      UnmTabA st (dropZA D Z) (dropMA D m) s (Fl4SpecA64.detype D σ) ty p := by
    intro ty p hp U
    obtain ⟨t, h1, h2, h3⟩ := U.spec
    exact ⟨U.inv, ⟨t, (detype_keptA σ hp).trans h1, h2, h3⟩, utDrop_tabOffA U.off⟩
  refine ⟨fun u hu p asid va hc => ?_, fun u hu p asid hc => ?_, fun u hu p asid va hc => ?_,
    fun u hu p asid hc => ?_⟩
  · exact tab _ _ (hobj u hu p (Or.inl ⟨_, _, hc⟩)) (h.pt u hu.1 p asid va hc)
  · exact tab _ _ (hobj u hu p (Or.inr (Or.inl ⟨_, hc⟩))) (h.vs u hu.1 p asid hc)
  · have U := h.s2 u hu.1 p asid va hc
    obtain ⟨es, h1, h2⟩ := U.spec
    exact ⟨U.inv, es, (detype_keptA σ (hobj u hu p (Or.inr (Or.inr (Or.inl ⟨_, _, hc⟩))))).trans h1, h2⟩
  · have U := h.hv u hu.1 p asid hc
    obtain ⟨l1, h1, h2⟩ := U.spec
    exact ⟨U.inv, l1, (detype_keptA σ (hobj u hu p (Or.inr (Or.inr (Or.inr ⟨_, hc⟩))))).trans h1, h2⟩

theorem utDrop_utIpcA {H : Heap} {N E Rp : Set U64} (h : UtIpcHeapA H N E Rp) :
    UtIpcHeapA (dropHA D H) (dropSetA D N) (dropSetA D E) (dropSetA D Rp) :=
  ⟨fun n hn => dropHA_someA.2 ⟨hn.2, h.ntfn n hn.1⟩, fun e he => dropHA_someA.2 ⟨he.2, h.ep e he.1⟩,
    fun r hr => dropHA_someA.2 ⟨hr.2, h.reply r hr.1⟩⟩

theorem utSpecCap_dropA {σ : Fl4SpecA64.State Unit} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    (h : specCapAtA (Fl4SpecA64.detype D σ) sl = some c) : sl.1 ∉ D ∧ specCapAtA σ sl = some c := by
  unfold specCapAtA at h ⊢
  by_cases hd : sl.1 ∈ D
  · have e : (Fl4SpecA64.detype D σ).kheap sl.1 = none := by
      show (if sl.1 ∈ D then none else σ.kheap sl.1) = none
      rw [ite_eq_left hd]
    rw [e] at h
    cases h
  · rw [detype_keptA σ hd] at h
    exact ⟨hd, h⟩

theorem utDrop_nullOrigA {σ : Fl4SpecA64.State Unit}
    (h : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false) :
    ∀ sl, specCapAtA (Fl4SpecA64.detype D σ) sl = some .nullCap →
      (Fl4SpecA64.detype D σ).isOriginalCap sl = false :=
  fun sl hs => h sl (utSpecCap_dropA hs).2

/-- `origLive`. `hnull`: the slots of removed objects hold the null cap. -/
theorem utDrop_origLiveA {th : TypedHeapA} {σ : Fl4SpecA64.State Unit}
    (h : ∀ sl, σ.isOriginalCap sl = true → AbsSlotA th sl)
    (hn : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false)
    (hnull : ∀ sl, AbsSlotA th sl → sl.1 ∈ D → specCapAtA σ sl = some .nullCap) :
    ∀ sl, (Fl4SpecA64.detype D σ).isOriginalCap sl = true → AbsSlotA (dropThA D th) sl := by
  intro sl ho
  have ho' : σ.isOriginalCap sl = true := ho
  have a := h sl ho'
  have nd : sl.1 ∉ D := fun hd => by
    rw [hn sl (hnull sl a hd)] at ho'
    cases ho'
  obtain ⟨p, e, k⟩ := a
  have keep : ∀ k', th p = some k' → dropThA D th p = some k' := fun k' hk =>
    dropThA_someA.2 ⟨e ▸ nd, hk⟩
  exact ⟨p, e, k.imp (keep _) fun ⟨ht, rest⟩ => ⟨keep _ ht, rest⟩⟩

end

end Fl4ProofsA64.P3
