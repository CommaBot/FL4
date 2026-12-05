/-
P3 (aarch64, A64-P3 S3 gen 25, ruling 22:14Z item 1 and Q1): **the `JAtZAX` lift of the VSpace finaliser leaves on
their Stage-2 / high-window branch** (`P3/FinVsA`'s `fin_ptVA` / `fin_frameVA` through `ExtUnmapRelE`), completing
`P3/FinVsJA`'s Stage-1 / no-root branch: the leaves **`fin_ptJXA`** / **`fin_frameJXA`** hold for every root kind,
without `hS1`. The x86 counterpart is `JAtZ.finVsJ` (`P3/VsFin`) with `EptCore.finTblF` / `finFrameFG`.

* **`ExtTabOffA Z m s`** — **decode-site hypothesis (ruling Q1, not a named premise)**, the Ext-word twin of
  `TabOffA` (`P3/VsTabJA`): every word of a Stage-2 page (`S2PgE`: the roots' two pages, the Stage-2 tables) and of a
  window's level-1 page is off the footprint at `extZA Z` (`Z` with the Stage-1 tables, Stage-2 roots / tables and
  windows emptied: the slots, nodes, IRQ table, kernel-state globals, TCB / SC / VCPU words, pools and ASID table), and
  no Stage-2 root, window or Stage-2 table is named by a related object of `extZA Z` (CNodes, TCBs, SCs, VCPUs, pools).
  Same kind as `TabOffA` / `NewTabA`: A64 P1's `HeapKsOff` lets `other` objects (where the VSpace objects live) sit in
  the kernel-state block, so it is not derivable from `JEntA`; S1A's placement discharges it.
* **`JAtZAX.of_extPageA`**: `JAtZAX` across a change of the words of one VSpace page `q` (a Stage-2 page, a window's
  level-1 page or a Stage-1 table) and of the heap at one VSpace object (a Stage-2 root, a window, a Stage-2 or Stage-1
  table), with both VSpace relations after — shared with `P3/TabZeroA`'s table zeroing.
* **`JAtZAX.of_extClearA`**: `JAtZAX` across FL4's zero write and the spec's `extSlotWriteX` outcome, given
  `ExtWrE` (gen 25's exposure of the written word and the changed object in `ExtUnmapRelE`), `TabOffA` for every
  Stage-1 table (a window's walk may clear a Stage-1 table's entry) and `ExtTabOffA` — through `P3/VsTabJA`'s
  `JAtZAX.of_sameXA`; the Stage-2 / window records' `back` from the kinds `ExtVsRelA` / `VsRelA` give the changed object.
* **`ExtUnmapRelE.finJA`** (the Ext branch into `P3/FinVsJA`'s `FinJA`), **`fin_ptJXA`**, **`fin_frameJXA`**.

No named premise (`S2IpaE` [P] read by the leaves as in `P3/FinVsA`). Decode-site hypotheses: `TabOffA` (gen 21),
**`ExtTabOffA`** (new). No existing statement changed here (`ExtUnmapRelE`'s strengthening is in `P3/ExtVsUnmapA`).
-/
import Fl4ProofsA64.P3.FinVsJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **The Stage-2 and window objects off the rest of the relation** (decode-site hypothesis, module docstring). -/
structure ExtTabOffA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) : Prop where
  mem : ∀ q, (q ∈ S2PgE Z.X Z.T2 ∨ ∃ y ∈ Z.Y, q = wa y 4096#u64) → ∀ i : U64, i.val < 512 →
    ¬ FootA (L := L) (extZA Z) s (peAF q i)
  obj : ∀ p, (p ∈ Z.X ∨ p ∈ Z.Y ∨ p ∈ Z.T2) → ¬ RelPA (extZA Z) m (specPtr p)

/-- `JAtZAX.of_extPageA` with the VSpace contract record supplied by the caller. -/
theorem JAtZAX.of_extPageVUA (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) {q : U64}
    (hq : q ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, q = wa y 4096#u64) ∨ q ∈ Z.S1) {s' : S}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → (∀ j : U64, j.val < 512 → w ≠ peAF q j) → L.mem s' w = L.mem s w) {p0 : U64}
    (hp0 : p0 ∈ Z.X ∨ p0 ∈ Z.Y ∨ p0 ∈ Z.T2 ∨ p0 ∈ Z.S1) {kh : Fl4SpecA64.KHeap}
    (hkh : ∀ p, p ≠ specPtr p0 → kh p = σ.kheap p)
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') { σ with kheap := kh })
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') { σ with kheap := kh })
    (VU : (∀ b, AsidWordsA Z.Pp (L.ksb s) b → L.mem s' b = L.mem s b) → PoolKeepA Z.Pp σ { σ with kheap := kh } →
      VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') (L.ksb s') { σ with kheap := kh }) :
    JAtZAX (L := L) AR Z s' a { σ with kheap := kh } m := by
  have hoff : ∀ j : U64, j.val < 512 → ¬ FootA (L := L) (extZA Z) s (peAF q j) := fun j hj => by
    rcases hq with h | h | h
    · exact hEO.mem q (Or.inl h) j hj
    · exact hEO.mem q (Or.inr h) j hj
    · exact fun hf => (hTO q h).mem j hj hf.extMonoA
  have H : SameA (L := L) (extZA Z) s s' :=
    ⟨hks, hcpu, fun w hw => hm w (hfa w (FootA.s1_monoA hw.extMonoA)) fun j hj e => hoff j hj (e ▸ hw)⟩
  have hne : ∀ p, RelPA (extZA Z) m p → p ≠ specPtr p0 := fun p hp e => by
    subst e
    rcases hp0 with h | h | h | h
    · exact hEO.obj p0 (Or.inl h) hp
    · exact hEO.obj p0 (Or.inr (Or.inl h)) hp
    · exact hEO.obj p0 (Or.inr (Or.inr h)) hp
    · exact (hTO p0 h).obj _ hp.extMonoA rfl
  -- The changed object is a Stage-2 root of `Z.X`, a window of `Z.Y`, or a table.
  have hobj : ∀ ko, kh (specPtr p0) = some ko → ExtObjA ko →
      (∃ es, ko = .archObj (.ext (.stage2Root es)) ∧ p0 ∈ Z.X) ∨
        (∃ l1, ko = .archObj (.ext (.highVSpace l1)) ∧ p0 ∈ Z.Y) := by
    intro ko e hx
    rcases hp0 with h | h | h | h
    · obtain ⟨es, hk, -⟩ := ER.s2root p0 h
      obtain rfl := (show kh (specPtr p0) = _ from hk).symm.trans e |> Option.some.inj
      exact Or.inl ⟨es, rfl, h⟩
    · obtain ⟨l1, hk, -⟩ := VR.high p0 h
      obtain rfl := (show kh (specPtr p0) = _ from hk).symm.trans e |> Option.some.inj
      exact Or.inr ⟨l1, rfl, h⟩
    · obtain ⟨pt, hk, -⟩ := ER.s2pt p0 h
      obtain rfl := (show kh (specPtr p0) = _ from hk).symm.trans e |> Option.some.inj
      rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · obtain ⟨pt, hk, -⟩ := VR.pt p0 h
      obtain rfl := (show kh (specPtr p0) = _ from hk).symm.trans e |> Option.some.inj
      rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  have hv : ∀ p x, kh p = some (.archObj (.vcpu x)) → σ.kheap p = some (.archObj (.vcpu x)) := fun p x e => by
    by_cases hp : p = specPtr p0
    · subst hp
      rcases hobj _ e (Or.inl ⟨x, rfl⟩) with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
    · rwa [hkh p hp] at e
  have hx : ∀ p es, kh p = some (.archObj (.ext (.stage2Root es))) → ∃ r ∈ Z.X, specPtr r = p := fun p es e => by
    by_cases hp : p = specPtr p0
    · subst hp
      rcases hobj _ e (Or.inr (Or.inl ⟨es, rfl⟩)) with ⟨_, -, h⟩ | ⟨_, h, -⟩
      · exact ⟨p0, h, rfl⟩
      · cases h
    · exact J.2.2.1.back p es (by rwa [hkh p hp] at e)
  have hy : ∀ p l1, kh p = some (.archObj (.ext (.highVSpace l1))) → ∃ r ∈ Z.Y, specPtr r = p := fun p l1 e => by
    by_cases hp : p = specPtr p0
    · subst hp
      rcases hobj _ e (Or.inr (Or.inr ⟨l1, rfl⟩)) with ⟨_, h, -⟩ | ⟨_, -, h⟩
      · cases h
      · exact ⟨p0, h, rfl⟩
    · exact J.2.2.2.back p l1 (by rwa [hkh p hp] at e)
  have hkeepW : ∀ b, AsidWordsA Z.Pp (L.ksb s) b → L.mem s' b = L.mem s b := fun b hb => H.mem b (by
    rcases hb with ⟨hi, hh, rfl⟩ | ⟨p, lo, hp, hl, rfl⟩
    · exact .nslot _ (.vs _ (.asid hi hh))
    · exact .nslot _ (.vs _ (.pool p lo hp hl)))
  have hpool : PoolKeepA Z.Pp σ { σ with kheap := kh } :=
    ⟨rfl, fun p hp => hkh _ (hne _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))))))⟩
  exact J.of_sameXA (σ' := { σ with kheap := kh }) H (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl) (fun p hp => hkh p (hne p hp)) rfl rfl
    hv hx hy (fun _ hq hl => ⟨hq, hl⟩) VR ER (VU hkeepW hpool)

/-- **`JAtZAX` across a change of one VSpace page's words and one VSpace object** (module docstring): FL4's state
changes only words of the page-aligned page `q` (a Stage-2 page, a window's level-1 page or a Stage-1 table), the
spec's only the heap at the object `specPtr p0` (a Stage-2 root, a window, a Stage-2 or a Stage-1 table), with both
VSpace relations after. The core of `JAtZAX.of_extClearA` (one zero write) and of `P3/TabZeroA`'s table zeroing. -/
theorem JAtZAX.of_extPageA (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) {q : U64}
    (hq : q ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, q = wa y 4096#u64) ∨ q ∈ Z.S1) {s' : S}
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → (∀ j : U64, j.val < 512 → w ≠ peAF q j) → L.mem s' w = L.mem s w) {p0 : U64}
    (hp0 : p0 ∈ Z.X ∨ p0 ∈ Z.Y ∨ p0 ∈ Z.T2 ∨ p0 ∈ Z.S1) {kh : Fl4SpecA64.KHeap}
    (hkh : ∀ p, p ≠ specPtr p0 → kh p = σ.kheap p)
    (hshr : ∀ j : U64, j.val < 512 →
      (S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s') { σ with kheap := kh } (peAF q j) ∨
        S1EntryA Z.Pp Z.S1 Z.Y (L.mem s') (L.ksb s) (peAF q j)) →
      L.mem s' (peAF q j) = L.mem s (peAF q j) ∨ NotTabA (L.mem s' (peAF q j)))
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') { σ with kheap := kh })
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') { σ with kheap := kh }) :
    JAtZAX (L := L) AR Z s' a { σ with kheap := kh } m := by
  refine J.of_extPageVUA hfa hTO hEO hq hks hcpu hm hp0 hkh VR ER fun hA hP => ?_
  have hcase : ∀ b, Aligned b →
      (S2EntryA Z.Pp Z.X Z.T2 Z.Sh2 (L.mem s') { σ with kheap := kh } b ∨
        S1EntryA Z.Pp Z.S1 Z.Y (L.mem s') (L.ksb s) b) →
      L.mem s' b = L.mem s b ∨ NotTabA (L.mem s' b) := fun b hb he => by
    by_cases hj : ∃ j : U64, j.val < 512 ∧ b = peAF q j
    · obtain ⟨j, hj, rfl⟩ := hj; exact hshr j hj he
    · exact Or.inl (hm b hb (fun j hj' e => hj ⟨j, hj', e⟩))
  exact J.vsuShrinkA (σ' := { σ with kheap := kh }) hks
    (fun b hb => hcase b (hfa b (.nslot b (.ext b (hb.word.foot J.1.ext.xal)))) (Or.inl hb))
    (fun b hbE => by
      refine hcase b ?_ (Or.inr hbE)
      obtain ⟨tag, sh, t, i, -, ht, -, hi, hb⟩ := hbE
      subst hb
      apply hfa
      rcases ht with ht | ⟨y, hy, rfl⟩
      · exact .nslot _ (.vs _ (.pt t i ht hi))
      · exact .nslot _ (.vs _ (.high y i hy hi)))
    hA hP (PtClosedA.of_cap fun y hy => Or.inl (by
      refine (?_ : capAtA (L.mem s') y = capAtA (L.mem s) y)
      have hoff : ∀ j : U64, j.val < 512 → ¬ FootA (L := L) (extZA Z) s (peAF q j) := fun j hj => by
        rcases hq with h | h | h
        · exact hEO.mem q (Or.inl h) j hj
        · exact hEO.mem q (Or.inr h) j hj
        · exact fun hf => (hTO q h).mem j hj hf.extMonoA
      have H : SameA (L := L) (extZA Z) s s' :=
        ⟨hks, hcpu, fun w hw => hm w (hfa w (FootA.s1_monoA hw.extMonoA)) fun j hj e => hoff j hj (e ▸ hw)⟩
      exact H.cap (Or.inl hy)))

/-- **`JAtZAX` across an Ext unmap's zero write and its spec outcome** (module docstring). -/
theorem JAtZAX.of_extClearA (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) {slot : U64}
    {σ' : Fl4SpecA64.State Unit} (hw : ExtWrE Z.S1 Z.X Z.Y Z.T2 σ slot σ')
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem (L.wr s slot 0#u64)) (L.ksb (L.wr s slot 0#u64)) σ')
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem (L.wr s slot 0#u64)) σ') :
    JAtZAX (L := L) AR Z (L.wr s slot 0#u64) a σ' m := by
  obtain ⟨⟨q, j, hj, rfl, hq4, hq⟩, p0, hp0, kh, rfl, hkh⟩ := hw
  have hal : Aligned (peAF q j) := peAF_alignedA (Nat.mod_eq_zero_of_dvd hq4) hj
  exact J.of_extPageA hfa hTO hEO hq (L.ksb_wr _ _ _) (L.cpu_wr _ _ _) (fun w hw hn => by
    rw [L.mem_wr _ _ _ _ hal hw, if_neg fun e => hn j hj e.symm]) hp0 hkh
    (fun j' hj' _ => wrZero_shrinkA hal (peAF_alignedA (Nat.mod_eq_zero_of_dvd hq4) hj')) VR ER

/-- **The Stage-2 / high branch with `JAtZAX`** (module docstring). -/
theorem ExtUnmapRelE.finJA {fk : S → Result (S × A)} (hk : ArchContE fk) {u : Result (S × A)}
    {σ1 : Fl4SpecA64.State Unit} (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (h : ExtUnmapRelE Z.Pp Z.S1 Z.Lv Z.X Z.Y Z.T2 Z.Sh2 σ st s a fk u ({((), σ1)}, False)) :
    FinJA (L := L) AR Z σ m s a u ({((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ1)}, False) := by
  rcases h with ⟨hu, hW⟩ | ⟨slot, σ', hu, hW, hR, hE, hw⟩
  · have e := congrArg Prod.fst hW
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
    exact Or.inl ⟨hu, by rw [e]⟩
  · have e := congrArg Prod.fst hW
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at e
    subst e
    obtain ⟨fa, hfa'⟩ := hk (L.wr s slot 0#u64)
    refine Or.inr ⟨slot, fa, hu.trans hfa', fun h => h, ⟨_, Set.mem_singleton _⟩, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, J.of_extClearA hfa hTO hEO hw hR hE⟩

/-- **The final mapped page table cap's finaliser leaf with `JAtZAX`, every root kind** (module docstring; x86
`JAtZ.finVsJ`). -/
theorem fin_ptJXA {ar : machine.Arch A} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (va pt : U64) :
    FinJA (L := L) AR Z σ m s a (vspace.unmap_page_table st ar s a asid va pt)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit)
        (.archObjectCap (.pageTableCap (specPtr pt) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv)))) true σ) := by
  rcases unmap_page_tableXGE J.1.vs J.1.ext hK hT J.2.2.1.obj hIpa h16 va pt with
    ⟨hS1, -, -⟩ | ⟨k, fk, -, hk, hF, hU⟩
  · exact fin_ptJA J hfa hTO hK hT h16 hS1 va pt
  · rw [hF]; rw [extUnmapTable_runX] at hU; exact ExtUnmapRelE.finJA hk.cont J hfa hTO hEO hU

/-- **A mapped frame cap's finaliser leaf with `JAtZAX`, every root kind** (module docstring; `hVa` only for a plain
frame; x86 `JAtZ.finVsJ`). -/
theorem fin_frameJXA {ar : machine.Arch A} (J : JAtZAX (L := L) AR Z s a σ m)
    (hfa : ∀ w, FootA (L := L) Z s w → Aligned w) (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q)
    (hEO : ExtTabOffA (L := L) Z m s) (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hIpa : S2IpaE ar a) {asid : U64} (h16 : asid.val < 65536) (sz : capability.FrameSize) (va pptr : U64)
    (isEpt : Bool) (hVa : isEpt = false → VaOkE va) (Rt : Fl4SpecA64.CapRights) (dev final : Bool) :
    FinJA (L := L) AR Z σ m s a
      (if isEpt then (do let i ← capability.FrameSize.bits sz; ept.unmap st ar s a asid va pptr i false)
        else vspace.unmap_page st ar s a sz asid va pptr)
      (Fl4SpecA64.fl4FinaliseCap (Z := Unit) (.archObjectCap (absFrameE isEpt (specPtr pptr) Rt (frameSizeOfA sz)
        dev (some (BitVec.ofNat 16 asid.val, va.bv)))) final σ) := by
  rcases unmap_frameXGE J.1.vs J.1.ext hK hT J.2.2.1.obj hIpa h16 sz va pptr isEpt hVa Rt dev final with
    ⟨rfl, hS1, -, -⟩ | ⟨σ', fk, hk, hF, hU⟩
  · rw [if_neg Bool.false_ne_true]
    exact fin_frameJA J hfa hTO hK hT h16 hS1 sz va pptr Rt dev final
  · rw [hF]; exact ExtUnmapRelE.finJA hk.cont J hfa hTO hEO hU

end

end

end Fl4ProofsA64.P3
