/-
P1 (aarch64, A64-S1A gen 19): **the two VSpace clauses a64 gen 159 bundles with `VsTy` (`VsDecTy.noTag3` /
`.high511`), and `ArmDecHyps.ptKs` from `PtH`** (Architect ruling 15:17Z, items 2 and 3: S1A-side pre-work, no a64
merge; the clause bodies are a64's `VsDecTy` fields on `par/a64-next` 588fa10ae verbatim, so `⟨ty, hN, hH⟩` builds
a `VsDecTy` once merged).

* **`NoTag3 st Pp s`**: no nonzero entry of a pool of `Pp` has tag 3 (`unmap_page_table` would read it as a level-0
  root). **`HighRoot511 st Pp s`**: a tag-2 (`ROOT_HIGH`) entry's root has entry 511 (`+ 4088`) a table
  descriptor (QueuePtTy's `PtTy.high`; `init_high_vspace` writes it).
* **`VsZ` steps**: **`NoTag3.keepZ`** (a `VsZ` step only zeroes pool words). `HighRoot511` is **not** kept by an
  abstract `VsZ` step: **`HighRoot511.keepZ_false`** (a root's word `R + 4088` is a `PtW Pt` word when `R ∈ Tb ⊆ Pt`,
  and zeroing it is a `VsZ` step, `VsZ.wr0`, that breaks the clause); **`HighRoot511.keepZ`** keeps it given that the
  step keeps the `R + 4088` words of the tag-2 roots (QueueHiTy's `HrTy.keep` hypothesis; the VSpace finalisers never
  write entry 511 of a `HighVSpace` root, QueueHiTy's docstring).
* **One write** (ASIDPool `Assign`'s pool word): **`NoTag3.wr`**, **`HighRoot511.wr`**; instances
  **`NoTag3.assign`** (the value's tag is 0, 1 or 2) and **`HighRoot511.assign`** (a tag-2 value's root has entry 511
  a table descriptor and that word is no pool word: the `HighVSpace` cap's root, `init_high_vspace`).
* **MakePool / Retype** (no write into an old pool's words or an `R + 4088` word; a new pool zeroed):
  **`NoTag3.ofW`**, **`HighRoot511.ofW`** (a `WritesIn` footprint missing those words), **`NoTag3.addZ`** /
  **`HighRoot511.addZ`** (a new pool all of whose words are `0`), **`NoTag3.mono`** / **`HighRoot511.mono`** (a reset
  drops pools).
* **Boot**: **`NoTag3.empty`** / **`HighRoot511.empty`** (`Pp = ∅`, `w0`); **`NoTag3.bootG`** /
  **`HighRoot511.bootG`** (S1aBootG's `BootTab`: every boot pool entry has tag 0, `w1`); from QueuePtTy:
  **`VsS1.noTag3`** / **`VsS1.high511`**, **`PtTy.noTag3`** / **`PtTy.high511`**.
* **Item 2, `HeapKsOff.ptAsW`**: from `PtH` (`VcH H Pt`: every table of `Pt` a 4 KiB `other` heap object) and
  `HeapKsOff`, no `PtW Pt` word is an ASID-table word (a64's `ArmDecHyps.ptKs` shape): S1aEpoch's `HeapKsOff.vcTabB`
  argument (4096 > 1024) at `Pt`; **`HeapKsOff.ptAsW_ok`** reads the fit off `HeapOK`. `PtH` is a hypothesis, not an
  S1A invariant field (handoff gen 19).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aEpoch
import Fl4ProofsA64.P1.S1aBootG
import Fl4ProofsA64.P1.QueueS2Inv
import Fl4ProofsA64.P1.QueuePtTy
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## The clauses -/

variable (st) in
/-- **No pool entry with tag 3** (a64's `VsDecTy.noTag3`, verbatim). -/
def NoTag3 (Pp : Set U64) (s : S) : Prop :=
  ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
    (L.mem s (wa p o) &&& 3#u64) ≠ 3#u64

variable (st) in
/-- **A tag-2 root's entry 511 is a table descriptor** (a64's `VsDecTy.high511`, verbatim). -/
def HighRoot511 (Pp : Set U64) (s : S) : Prop :=
  ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
    (L.mem s (wa p o) &&& 3#u64) = 2#u64 →
    (L.mem s (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) &&& 3#u64) = 3#u64

variable {Pp Pt : Set U64} {kb : U64} {s s' : S}

/-! ## `VsZ` steps -/

/-- **`NoTag3` along a `VsZ` step.** -/
theorem NoTag3.keepZ (hPp : Pp ⊆ Pt) (h : NoTag3 st Pp s) (k : VsZ st kb Pt s s') : NoTag3 st Pp s' :=
  fun p hp o ho h8 hne => by
    rcases k _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩)) with e | e
    · rw [e] at hne ⊢; exact h p hp o ho h8 hne
    · exact absurd e hne

/-- **`HighRoot511` along a `VsZ` step keeping the tag-2 roots' `+ 4088` words.** -/
theorem HighRoot511.keepZ (hPp : Pp ⊆ Pt) (h : HighRoot511 st Pp s) (k : VsZ st kb Pt s s')
    (hR : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
      (L.mem s (wa p o) &&& 3#u64) = 2#u64 →
      L.mem s' (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) = L.mem s (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64)) :
    HighRoot511 st Pp s' := fun p hp o ho h8 hne h2 => by
  rcases k _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩)) with e | e
  · rw [e] at hne h2 ⊢
    rw [hR p hp o ho h8 hne h2]
    exact h p hp o ho h8 hne h2
  · exact absurd e hne

/-- **`HighRoot511` is not kept by an abstract `VsZ` step** (module docstring): zeroing a tag-2 root's `+ 4088` word
(any aligned word other than the entry's own) is a `VsZ` step after which the clause fails at that entry. -/
theorem HighRoot511.keepZ_false (hal : ∀ b, VsR kb Pt b → Aligned b) (hPp : Pp ⊆ Pt) {p o : U64} (hp : p ∈ Pp)
    (ho : o.val < 4096) (h8 : o.val % 8 = 0) (hne : L.mem s (wa p o) ≠ 0#u64)
    (h2 : (L.mem s (wa p o) &&& 3#u64) = 2#u64)
    (hRa : Aligned (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64))
    (hRn : wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64 ≠ wa p o) :
    VsZ st kb Pt s (L.wr s (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) 0#u64) ∧
      ¬ HighRoot511 st Pp (L.wr s (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) 0#u64) := by
  refine ⟨VsZ.wr0 hal hRa, fun H => ?_⟩
  have hpa := hal _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩))
  rcases mem_wr_cases (L := L) (s := s) (v := 0#u64) hRa hpa with ⟨e, -⟩ | ⟨-, hm⟩
  · exact hRn e.symm
  · have g := H p hp o ho h8 (by rw [hm]; exact hne) (by rw [hm]; exact h2)
    rw [hm, L.mem_wr_same hRa] at g
    exact absurd g (by decide)

/-! ## One write -/

/-- **`NoTag3` after one aligned write** whose value has no tag 3 at every pool word it is. -/
theorem NoTag3.wr (hal : ∀ b, VsR kb Pt b → Aligned b) (hPp : Pp ⊆ Pt) {b v : U64} (hb : Aligned b)
    (h : NoTag3 st Pp s)
    (hv : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o = b → v ≠ 0#u64 → (v &&& 3#u64) ≠ 3#u64) :
    NoTag3 st Pp (L.wr s b v) := fun p hp o ho h8 hne => by
  rcases mem_wr_cases (L := L) (s := s) (v := v) hb (hal _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩))) with
    ⟨e, hm⟩ | ⟨-, hm⟩
  · rw [hm] at hne ⊢; exact hv p hp o ho h8 e hne
  · rw [hm] at hne ⊢; exact h p hp o ho h8 hne

/-- **`HighRoot511` after one aligned write**: a new tag-2 value meets the clause after the write, and an old tag-2
entry's `+ 4088` word is aligned and not the written word. -/
theorem HighRoot511.wr (hal : ∀ b, VsR kb Pt b → Aligned b) (hPp : Pp ⊆ Pt) {b v : U64} (hb : Aligned b)
    (h : HighRoot511 st Pp s)
    (hnew : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o = b → v ≠ 0#u64 → (v &&& 3#u64) = 2#u64 →
      (L.mem (L.wr s b v) (wa (v &&& ~~~3#u64) 4088#u64) &&& 3#u64) = 3#u64)
    (hold : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o ≠ b → L.mem s (wa p o) ≠ 0#u64 →
      (L.mem s (wa p o) &&& 3#u64) = 2#u64 →
      Aligned (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) ∧ wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64 ≠ b) :
    HighRoot511 st Pp (L.wr s b v) := fun p hp o ho h8 hne h2 => by
  rcases mem_wr_cases (L := L) (s := s) (v := v) hb (hal _ (Or.inl (ptw_mono hPp ⟨p, hp, o, ho, h8, rfl⟩))) with
    ⟨e, hm⟩ | ⟨e, hm⟩
  · rw [hm] at hne h2 ⊢; exact hnew p hp o ho h8 e hne h2
  · rw [hm] at hne h2 ⊢
    obtain ⟨ha, hn⟩ := hold p hp o ho h8 e hne h2
    rcases mem_wr_cases (L := L) (s := s) (v := v) hb ha with ⟨e2, -⟩ | ⟨-, hm2⟩
    · exact absurd e2 hn
    · rw [hm2]; exact h p hp o ho h8 hne h2

/-- **`NoTag3` across Assign's pool write**: its value has tag 0, 1 or 2. -/
theorem NoTag3.assign (hal : ∀ b, VsR kb Pt b → Aligned b) (hPp : Pp ⊆ Pt) {b v : U64} (hb : Aligned b)
    (h : NoTag3 st Pp s) (hv : (v &&& 3#u64) ≠ 3#u64) : NoTag3 st Pp (L.wr s b v) :=
  NoTag3.wr hal hPp hb h fun _ _ _ _ _ _ _ => hv

/-- **`HighRoot511` across Assign's pool write**: a tag-2 value's root has entry 511 a table descriptor, at an
aligned word that is not the pool word (the `HighVSpace` root, `init_high_vspace`), and no old tag-2 root's
`+ 4088` word is the pool word. -/
theorem HighRoot511.assign (hal : ∀ b, VsR kb Pt b → Aligned b) (hPp : Pp ⊆ Pt) {b v : U64} (hb : Aligned b)
    (h : HighRoot511 st Pp s)
    (hv : (v &&& 3#u64) = 2#u64 → Aligned (wa (v &&& ~~~3#u64) 4088#u64) ∧ wa (v &&& ~~~3#u64) 4088#u64 ≠ b ∧
      (L.mem s (wa (v &&& ~~~3#u64) 4088#u64) &&& 3#u64) = 3#u64)
    (hold : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → wa p o ≠ b → L.mem s (wa p o) ≠ 0#u64 →
      (L.mem s (wa p o) &&& 3#u64) = 2#u64 →
      Aligned (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) ∧ wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64 ≠ b) :
    HighRoot511 st Pp (L.wr s b v) := by
  refine HighRoot511.wr hal hPp hb h (fun _ _ _ _ _ _ _ h2 => ?_) hold
  obtain ⟨ha, hn, h3⟩ := hv h2
  rcases mem_wr_cases (L := L) (s := s) (v := v) hb ha with ⟨e2, -⟩ | ⟨-, hm2⟩
  · exact absurd e2 hn
  · rw [hm2]; exact h3

/-! ## MakePool / Retype: footprints, new pools, dropped pools -/

/-- **`NoTag3` across a step writing no pool word.** -/
theorem NoTag3.ofW {F : U64 → Prop} (hal : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa p o))
    (hw : WritesIn st s s' F) (hF : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ F (wa p o))
    (h : NoTag3 st Pp s) : NoTag3 st Pp s' := fun p hp o ho h8 hne => by
  rw [hw.mem_eq (hal p hp o ho h8) (hF p hp o ho h8)] at hne ⊢
  exact h p hp o ho h8 hne

/-- **`HighRoot511` across a step writing no pool word and no tag-2 root's `+ 4088` word.** -/
theorem HighRoot511.ofW {F : U64 → Prop}
    (hal : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa p o))
    (hw : WritesIn st s s' F) (hF : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ F (wa p o))
    (hR : ∀ p ∈ Pp, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
      (L.mem s (wa p o) &&& 3#u64) = 2#u64 →
      Aligned (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64) ∧ ¬ F (wa (L.mem s (wa p o) &&& ~~~3#u64) 4088#u64))
    (h : HighRoot511 st Pp s) : HighRoot511 st Pp s' := fun p hp o ho h8 hne h2 => by
  rw [hw.mem_eq (hal p hp o ho h8) (hF p hp o ho h8)] at hne h2 ⊢
  obtain ⟨ha, hn⟩ := hR p hp o ho h8 hne h2
  rw [hw.mem_eq ha hn]
  exact h p hp o ho h8 hne h2

/-- **A new pool whose words are all `0`** (MakePool's cleared object) keeps `NoTag3`. -/
theorem NoTag3.addZ {q : U64} (h : NoTag3 st Pp s)
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa q o) = 0#u64) : NoTag3 st (insert q Pp) s := by
  rintro p (rfl | hp) o ho h8 hne
  · exact absurd (hz o ho h8) hne
  · exact h p hp o ho h8 hne

/-- **A new pool whose words are all `0`** keeps `HighRoot511`. -/
theorem HighRoot511.addZ {q : U64} (h : HighRoot511 st Pp s)
    (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa q o) = 0#u64) : HighRoot511 st (insert q Pp) s := by
  rintro p (rfl | hp) o ho h8 hne
  · exact absurd (hz o ho h8) hne
  · exact h p hp o ho h8 hne

theorem NoTag3.mono {Pp' : Set U64} (hs : Pp' ⊆ Pp) (h : NoTag3 st Pp s) : NoTag3 st Pp' s :=
  fun p hp => h p (hs hp)

theorem HighRoot511.mono {Pp' : Set U64} (hs : Pp' ⊆ Pp) (h : HighRoot511 st Pp s) : HighRoot511 st Pp' s :=
  fun p hp => h p (hs hp)

/-! ## Boot and the Stage-1 forms -/

theorem NoTag3.empty (s : S) : NoTag3 st ∅ s := fun _ h => h.elim

theorem HighRoot511.empty (s : S) : HighRoot511 st ∅ s := fun _ h => h.elim

/-- Stage-1 pools only (QueuePtTy's `VsS1`): no tag 3. -/
theorem VsS1.noTag3 (h : VsS1 st Pp s) : NoTag3 st Pp s := fun p hp o ho h8 hne => by
  rw [h p hp o ho h8 hne]; decide

/-- Stage-1 pools only: no tag-2 entry. -/
theorem VsS1.high511 (h : VsS1 st Pp s) : HighRoot511 st Pp s := fun p hp o ho h8 hne h2 => by
  rw [h p hp o ho h8 hne] at h2; exact absurd h2 (by decide)

/-- QueuePtTy's `PtTy` has no tag 3. -/
theorem PtTy.noTag3 {Tb : Set U64} {Lv : U64 → Nat} (h : PtTy st kb Pp Tb Lv s) : NoTag3 st Pp s :=
  fun p hp o ho h8 hne => by
    rcases h.tag p hp o ho h8 hne with e | e <;> rw [e] <;> decide

/-- QueuePtTy's `PtTy.high` is `HighRoot511`. -/
theorem PtTy.high511 {Tb : Set U64} {Lv : U64 → Nat} (h : PtTy st kb Pp Tb Lv s) : HighRoot511 st Pp s := h.high

section boot
variable {Cs OS Vc Ub Tb : Set U64} {Lv : U64 → Nat}

/-- **Boot (`w1`): every boot pool entry has tag 0** (S1aBootG's `BootTab`). -/
theorem NoTag3.bootG (hT : BootTab st H Cs OS Vc Ub Tb Lv s) : NoTag3 st (PoolSet st Set.univ s) s :=
  fun p hp o ho h8 hne => by
    obtain ⟨g0, -⟩ := (PoolSet.bootG hT Set.univ p hp).root o ho h8 hne
    rw [g0, rs1]; decide

/-- **Boot (`w1`): no tag-2 entry.** -/
theorem HighRoot511.bootG (hT : BootTab st H Cs OS Vc Ub Tb Lv s) : HighRoot511 st (PoolSet st Set.univ s) s :=
  fun p hp o ho h8 hne h2 => by
    obtain ⟨g0, -⟩ := (PoolSet.bootG hT Set.univ p hp).root o ho h8 hne
    rw [g0, rs1] at h2; exact absurd h2 (by decide)

end boot

/-! ## Item 2: the page tables off the ASID table -/

/-- **No `PtW Pt` word is an ASID-table word** (module docstring; a64's `ArmDecHyps.ptKs` shape). -/
theorem HeapKsOff.ptAsW (hK : HeapKsOff H kb) (hP : VcH H Pt) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hfit : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64) : ∀ b, PtW Pt b → ¬ AsW kb b := by
  rintro b ⟨p, hp, o, ho, -, rfl⟩ ⟨o', h1, h2, -, e⟩
  have g := hfit p hp
  have e1 := wadd_val (x := p) (y := o) (by omega)
  have e2 := wadd_val (x := kb) (y := o') (by omega)
  have e3 := congrArg UScalar.val e
  exact hK.vcTabB hP p hp (wa p o) (by omega) (by omega) ⟨by omega, by omega⟩

/-- **`HeapKsOff.ptAsW` with the fit read off `HeapOK`.** -/
theorem HeapKsOff.ptAsW_ok (hH : HeapOK H) (hK : HeapKsOff H kb) (hP : VcH H Pt) (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    ∀ b, PtW Pt b → ¬ AsW kb b :=
  hK.ptAsW hP hkw fun p hp => by
    have hf := hH.fits p _ (hP p hp)
    simp only [HKind.bits] at hf
    rwa [show (2 : Nat) ^ 12 = 4096 by norm_num] at hf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
