/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **`UserOK` and the slot apartness `ap` after a
creation**, from A64 P1's creation end (`S1aRtIn`) and the record before it.

* `utRt_userA`: no record clause places the ghost user words `U` against the untyped regions (at `w1`, `U` is a
  whole untyped), so the record after a creation takes the words of `U` still off its objects (`utUserA`). `U` has no
  lower bound in the record.
* `utRt_apA`: `sca` from the grown `SlotPlaced` (the creation column of `utRt_j7TopA`), `irqSt` / `vcAl` / `vc`
  from the creation; `vs` and `ext` from a split of
  their words into old ones off the hole and new ones in the window.

`hH1 : H1 = H`: the heap the creation starts from is the record's (no reset, or the record on the dropped heap).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P1.BootScAp
import Fl4ProofsA64.P1.S1aRtCol
import Fl4ProofsA64.P1.S1aTcbN

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The user words that are still off the grown heap's objects. -/
def utUserA (H' : Heap) (U : Set U64) : Set U64 :=
  {b | b ∈ U ∧ (∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 2 ^ 12 ≤ b.val) ∧ b ∉ H'.omega ∧
    ∀ e, (H' e = some .ep ∨ H' e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val}

theorem utRt_userA {H H' : Heap} {Cs U : Set U64} {s s' : S}
    (h : Fl4ProofsA64.P1.UserOK st H.tcbs Cs H.omega H U s) (hk : L.ksb s' = L.ksb s) :
    Fl4ProofsA64.P1.UserOK st H'.tcbs Cs H'.omega H' (utUserA H' U) s' := by
  intro b hb
  have o := (h b hb.1).1.ksb (s' := s') hk
  exact ⟨⟨o.1, hb.2.1, o.2.2⟩, hb.2.2.1, hb.2.2.2⟩

variable {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

/-- A word that is off the old slots, old TCBs and the hole, or a word of a new object that is no TCB and no CNode,
is off the grown slots and TCBs. -/
theorem utRt_wordApA (hH1 : H1 = H) (SP : SlotPlaced H OS) {b : U64}
    (hb : ((¬ InOS OS b ∧ (∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)) ∧
        (dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val))) ∨
      (dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
        nt.val ≠ 1 ∧ nt.val ≠ 4)) :
    ¬ InOS (s1aRtSlots OS1 dev nt us aligned win) b ∧
      ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  have U := E.creation
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  -- every object of the record's heap is off the hole
  have hole : ∀ r k, H r = some k → r.val + 2 ^ k.bits ≤ lo ∨ hi ≤ r.val := fun r k h =>
    U.hole r k (by rw [hH1]; exact h)
  -- a new TCB lies in the window
  have newT : ∀ t, H' t = some .tcb → H t = some .tcb ∨
      (dev = false ∧ nt.val = 1 ∧ aligned.val ≤ t.val ∧
        t.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro t ht
    rcases U.ex t _ ht with old | ⟨hd, j, hj, e, hk⟩
    · exact Or.inl (by rw [← hH1]; exact old)
    · have hbits := newKind_bitsA hk U.A.hn E.kept.us64
      have h1 : nt.val = 1 := newKind_tcb hk
      obtain ⟨hv, hle⟩ := bj_facts hj hfit
      have z12 : 2 ^ (zA nt.val us).val = 4096 := by rw [← hbits]; rfl
      refine Or.inr ⟨hd, h1, ?_, ?_⟩
      · rw [e, hv]; omega
      · rw [e]; rw [z12] at hle ⊢; exact hle
  rcases hb with ⟨⟨nos, ntcb⟩, out⟩ | ⟨hd, b1, b2, n1, n4⟩
  · constructor
    · rintro ⟨y, (hy | hy), y1, y2⟩
      · exact nos ⟨y, U.os y hy, y1, y2⟩
      · obtain ⟨hd, j, hj, i, -, hyv, -, hend, h32⟩ := newSl_in E.kept hfit hy
        exact out hd ⟨by omega, by omega⟩
    · intro t ht
      rcases newT t ht with old | ⟨hd, -, t1, t2⟩
      · exact ntcb t old
      · have := out hd
        omega
  · have w := U.whR hd
    constructor
    · rintro ⟨y, (hy | hy), y1, y2⟩
      · obtain ⟨-, r, k, hr, r1, r2, -, -⟩ := SP y (U.os y hy)
        rcases hole r k hr with g | g <;> omega
      · obtain ⟨-, j, -, i, hi, -⟩ := newSl_in E.kept hfit hy
        rcases hi with ⟨h, -⟩ | ⟨h, -⟩
        · exact n1 h
        · exact n4 h
    · intro t ht
      rcases newT t ht with old | ⟨-, h, -, -⟩
      · have := hole t _ old
        have e : HKind.bits .tcb = 12 := rfl
        rw [e] at this
        omega
      · exact absurd h n1

/-- **`SlotApA` after a creation.** `F`: the set split of `utRt_j7SplitA`; `ram12`: only a RAM untyped makes VCPUs. -/
theorem utRt_apA {Z Z' : XSetsA} (hH1 : H1 = H) (J : SlotApA Z H OS (L.ksb s)) (SP : SlotPlaced H OS)
    (SP' : SlotPlaced H' (s1aRtSlots OS1 dev nt us aligned win)) (hH : HeapOK H) (vh : VcH H Z.V)
    (ptH : PtHA H (Z.Pp ∪ Z.S1)) (sets : SetsInHA Z H) (ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (F : UtJ7SplitA st Z Z' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val)
    (ram12 : nt.val = 12 → 0 < win.val → dev = false) :
    SlotApA Z' H' (s1aRtSlots OS1 dev nt us aligned win) (L.ksb s) := by
  have U := E.creation
  have hH' := E.heapOK
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  have hole : ∀ r k, H r = some k → r.val + 2 ^ k.bits ≤ lo ∨ hi ≤ r.val := fun r k h =>
    U.hole r k (by rw [hH1]; exact h)
  have b12 : HKind.bits (.other 12) = 12 := rfl
  -- a word of an object of the record's heap is off the window
  have objOff : ∀ (r : U64) k, H r = some k → ∀ b : U64, r.val ≤ b.val → b.val < r.val + 2 ^ k.bits →
      dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro r k hr b b1 b2 hd
    have w := U.whR hd
    rcases hole r k hr with g | g <;> omega
  have vsp : ∀ v ∈ Z'.V, v ∈ Z.V ∨ (dev = false ∧ nt.val = 12 ∧ ∃ j < win.val, v = bjA aligned (zA nt.val us) j) := by
    intro v hv
    rcases F.v v hv with ⟨old, -⟩ | ⟨h12, j, hj, e⟩
    · exact Or.inl old
    · exact Or.inr ⟨ram12 h12 (by omega), h12, j, hj, e⟩
  -- a word of a new table page
  have newW : ∀ x ∈ UtSchedNewA nt us aligned win.val, ∀ b : U64, x.val ≤ b.val → b.val < x.val + 4096 →
      dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
        nt.val ≠ 1 ∧ nt.val ≠ 4 := by
    intro x hx b b1 b2
    obtain ⟨hd, a1, a2, -⟩ := utEnd_newPageA E hx
    have ty := (utSchedNew_typeA hx).1
    exact ⟨hd, by omega, by omega, by omega, by omega⟩
  have newX : ∀ x ∈ UtSchedNewA nt us aligned win.val, x.val + 4096 ≤ 2 ^ 64 := fun x hx => by
    obtain ⟨-, -, a2, -⟩ := utEnd_newPageA E hx
    omega
  -- a word of an old 4 KiB page or 8 KiB root
  have pageW : ∀ r : U64, (∃ (q : U64) (z : Nat), H q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z) →
      r.val + 4096 ≤ 2 ^ 64 ∧ ∀ b : U64, r.val ≤ b.val → b.val < r.val + 4096 → dev = false →
        ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    rintro r ⟨o, z, ho, h1, h2⟩
    have f := hH.fits o _ ho
    have e : HKind.bits (.other z) = z := rfl
    rw [e] at f
    exact ⟨by omega, fun b b1 b2 => objOff o _ ho b (by omega) (by rw [e]; omega)⟩
  have rootW : ∀ r ∈ Z.X ∪ Z.Y, r.val + 8192 ≤ 2 ^ 64 ∧ ∀ b : U64, r.val ≤ b.val → b.val < r.val + 8192 →
      dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro r hr
    obtain ⟨o, z, ho, h1, h2⟩ := sets.roots r hr
    have f := hH.fits o _ ho
    have e : HKind.bits (.other z) = z := rfl
    rw [e] at f
    exact ⟨by omega, fun b b1 b2 => objOff o _ ho b (by omega) (by rw [e]; omega)⟩
  have hiV : ∀ r : U64, r.val + 8192 ≤ 2 ^ 64 → (wa r 4096#u64).val = r.val + 4096 := fun r h => by
    rw [wa_val]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have vsW : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s) b →
      (VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b ∧
          (dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val))) ∨
        (dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
          nt.val ≠ 1 ∧ nt.val ≠ 4) := by
    intro b hb
    cases hb with
    | asid i hi =>
      refine Or.inl ⟨.asid i hi, fun hd => ?_⟩
      have v := atAF_valA (kb := L.ksb s) ksw hi
      have ks := utEnd_ksRegionA E hd
      have pa := U.A.pa
      have aw := U.A.aw
      rcases ks with g | g <;> omega
    | pool r l hr hl =>
      have old := (F.pp r hr).1
      obtain ⟨fit, off⟩ := pageW r (ptH r (Or.inl old))
      have v := peAF_valA fit hl
      exact Or.inl ⟨.pool r l old hl, off _ (by omega) (by omega)⟩
    | pt r i hr hi =>
      rcases F.s1 r hr with ⟨old, -⟩ | new
      · obtain ⟨fit, off⟩ := pageW r (ptH r (Or.inr old))
        have v := peAF_valA fit hi
        exact Or.inl ⟨.pt r i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX r new) hi
        exact Or.inr (newW r new _ (by omega) (by omega))
    | high y i hy hi =>
      rcases F.y y hy with ⟨old, -⟩ | ⟨-, new⟩
      · obtain ⟨fit, off⟩ := rootW y (Or.inr old)
        have e := hiV y fit
        have v := peAF_valA (p := wa y 4096#u64) (by omega) hi
        exact Or.inl ⟨.high y i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX _ new) hi
        exact Or.inr (newW _ new _ (by omega) (by omega))
  have exW : ∀ b, ExtFootE Z'.X Z'.Y Z'.T2 b →
      (ExtFootE Z.X Z.Y Z.T2 b ∧
          (dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val))) ∨
        (dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
          nt.val ≠ 1 ∧ nt.val ≠ 4) := by
    intro b hb
    cases hb with
    | s2lo r i hr hi =>
      rcases F.x r hr with ⟨old, -⟩ | ⟨new, -⟩
      · obtain ⟨fit, off⟩ := rootW r (Or.inl old)
        have v := peAF_valA (p := r) (by omega) hi
        exact Or.inl ⟨.s2lo r i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX r new) hi
        exact Or.inr (newW r new _ (by omega) (by omega))
    | s2hi r i hr hi =>
      rcases F.x r hr with ⟨old, -⟩ | ⟨-, new⟩
      · obtain ⟨fit, off⟩ := rootW r (Or.inl old)
        have e := hiV r fit
        have v := peAF_valA (p := wa r 4096#u64) (by omega) hi
        exact Or.inl ⟨.s2hi r i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX _ new) hi
        exact Or.inr (newW _ new _ (by omega) (by omega))
    | s2pt t i ht hi =>
      rcases F.t2 t ht with ⟨old, -⟩ | new
      · obtain ⟨fit, off⟩ := pageW t (sets.pages t (Or.inl (Or.inr old)))
        have v := peAF_valA fit hi
        exact Or.inl ⟨.s2pt t i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX t new) hi
        exact Or.inr (newW t new _ (by omega) (by omega))
    | wl0 y hy =>
      have h511 : (511#u64 : U64).val < 512 := by simp
      have e511 : (511#u64 : U64).val = 511 := rfl
      rcases F.y y hy with ⟨old, -⟩ | ⟨new, -⟩
      · obtain ⟨fit, off⟩ := rootW y (Or.inr old)
        have v := peAF_valA (p := y) (by omega) h511
        exact Or.inl ⟨.wl0 y old, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX y new) h511
        exact Or.inr (newW y new _ (by omega) (by omega))
    | wlo y i hy hi =>
      have hlt : i.val < 512 := by omega
      rcases F.y y hy with ⟨old, -⟩ | ⟨new, -⟩
      · obtain ⟨fit, off⟩ := rootW y (Or.inr old)
        have v := peAF_valA (p := y) (by omega) hlt
        exact Or.inl ⟨.wlo y i old hi, off _ (by omega) (by omega)⟩
      · have v := peAF_valA (newX y new) hlt
        exact Or.inr (newW y new _ (by omega) (by omega))
  -- every VCPU of the grown set is a 4 KiB object of the grown heap
  have obj : ∀ v ∈ Z'.V, H' v = some (.other 12) := by
    intro v hv
    rcases vsp v hv with old | ⟨hd, h12, j, hj, e⟩
    · exact U.grow v _ (by rw [hH1]; exact vh v old)
    · rw [e]
      exact U.hn hd j hj _ (by rw [h12]; rfl)
  have al : ∀ v ∈ Z'.V, v.val % 4096 = 0 ∧ v.val + 4096 ≤ 2 ^ 64 := fun v hv => by
    have a := hH'.align v _ (obj v hv)
    have f := hH'.fits v _ (obj v hv)
    rw [b12] at a f
    exact ⟨a, f⟩
  have word : ∀ v ∈ Z'.V, ∀ b, (b = v ∨ b = wa v 24#u64) →
      ¬ InOS (s1aRtSlots OS1 dev nt us aligned win) b ∧ ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro v hv b hb
    have bv : v.val ≤ b.val ∧ b.val < v.val + 4096 := by
      rcases hb with e | e
      · rw [e]; omega
      · have : b.val = v.val + 24 := by
          rw [e, wa_val]
          exact Nat.mod_eq_of_lt (by have := (al v hv).2; simp; omega)
        omega
    refine utRt_wordApA E hH1 SP ?_
    rcases vsp v hv with old | ⟨hd, h12, j, hj, e⟩
    · refine Or.inl ⟨⟨(J.vc v old b hb).1, fun t ht => ?_⟩,
        objOff v _ (vh v old) b bv.1 (by rw [b12]; exact bv.2)⟩
      · have ne : t ≠ v := fun e => by
          have h : H t = some .tcb := ht
          rw [e, vh v old] at h
          cases h
        have d := hH.disj t _ v _ ht (vh v old) ne
        have e1 : HKind.bits .tcb = 12 := rfl
        rw [e1, b12] at d
        omega
    · obtain ⟨jv, hle⟩ := bj_facts hj hfit
      have hk : newKind nt.val us.val = some (.other 12) := by rw [h12]; rfl
      have z12 : 2 ^ (zA nt.val us).val = 4096 := by
        rw [← newKind_bitsA hk U.A.hn E.kept.us64, b12]; rfl
      rw [← e] at jv hle
      rw [z12] at hle jv
      exact Or.inr ⟨hd, by omega, by rw [z12]; omega, by omega, by omega⟩
  refine
    { sca := ScApart.ofPlaced hH' SP'
      irqSt := fun o o1 o2 y hy => ?irq
      vcAl := fun v hv => by
        have := (al v hv).1
        show v.val % 8 = 0
        omega
      vc := fun v hv b hb => ?vc
      vs := fun b hb => utRt_wordApA E hH1 SP ((vsW b hb).imp (fun g => ⟨J.vs b g.1, g.2⟩) id)
      ext := fun b hb => utRt_wordApA E hH1 SP ((exW b hb).imp (fun g => ⟨J.ext b g.1, g.2⟩) id) }
  case irq =>
    rcases hy with hy | hy
    · exact J.irqSt o o1 o2 y (U.os y hy)
    · obtain ⟨hd, j, hj, i, -, hyv, -, hend, h32⟩ := newSl_in E.kept hfit hy
      have ks := utEnd_ksRegionA E hd
      have pa := U.A.pa
      have aw := U.A.aw
      have ov : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
        rw [wa_val]
        exact Nat.mod_eq_of_lt (by omega)
      rintro ⟨a, c⟩
      rcases ks with g | g <;> omega
  case vc =>
    obtain ⟨h1, h2⟩ := word v hv b hb
    refine ⟨h1, fun ⟨t, ht, K, hK, e⟩ => ?_⟩
    have f := hH'.fits t _ ht
    have e1 : HKind.bits .tcb = 12 := rfl
    rw [e1] at f
    have : b.val = t.val + K.val := by
      rw [e, wa_val]
      exact Nat.mod_eq_of_lt (by omega)
    rcases h2 t ht with g | g <;> omega

end

end Fl4ProofsA64.P3
