/-
P3 (aarch64, A64-P3 Untyped, full-record post, reset path): **the entry-invariant bundle of a RAM creation after a
reset** (no `H1 = H`): the creation starts from the record on the dropped sets, A64 P1's creation top is over the
record at the decode.

* `utRt_wordApRstA`, `utRt_apRstA`: `utRt_apA` over the creation-start heap and slots `H1` / `OS1`.
* **`utRt_sysRstA`**: `UtAsmSys0InA` with the decode-state heap and slots, from A64 P1's creation end, A64 P1's creation
  top (`arm`, `ko`, `j7at`), the creation-start record on the dropped sets and the scheduler bundle there.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmAll0A
import Fl4ProofsA64.P3.UtApSys2A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section ap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
include E

/-- A word that is off the old slots, old TCBs and the hole, or a word of a new object that is no TCB and no CNode,
is off the grown slots and TCBs. -/
theorem utRt_wordApRstA (SP : SlotPlaced H1 OS1) {b : U64}
    (hb : ((¬ InOS OS1 b ∧ (∀ t ∈ H1.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)) ∧
        (dev = false → ¬ (aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val))) ∨
      (dev = false ∧ aligned.val ≤ b.val ∧ b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
        nt.val ≠ 1 ∧ nt.val ≠ 4)) :
    ¬ InOS (s1aRtSlots OS1 dev nt us aligned win) b ∧
      ∀ t ∈ H'.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
  have U := E.creation
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  -- every object of the record's heap is off the hole
  have hole : ∀ r k, H1 r = some k → r.val + 2 ^ k.bits ≤ lo ∨ hi ≤ r.val := fun r k h =>
    U.hole r k h
  -- a new TCB lies in the window
  have newT : ∀ t, H' t = some .tcb → H1 t = some .tcb ∨
      (dev = false ∧ nt.val = 1 ∧ aligned.val ≤ t.val ∧
        t.val + 4096 ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
    intro t ht
    rcases U.ex t _ ht with old | ⟨hd, j, hj, e, hk⟩
    · exact Or.inl old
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
      · exact nos ⟨y, hy, y1, y2⟩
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
      · obtain ⟨-, r, k, hr, r1, r2, -, -⟩ := SP y hy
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
theorem utRt_apRstA {Z Z' : XSetsA} (J : SlotApA Z H1 OS1 (L.ksb s)) (SP : SlotPlaced H1 OS1)
    (SP' : SlotPlaced H' (s1aRtSlots OS1 dev nt us aligned win)) (hH : HeapOK H1) (vh : VcH H1 Z.V)
    (ptH : PtHA H1 (Z.Pp ∪ Z.S1)) (sets : SetsInHA Z H1) (ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (F : UtJ7SplitA st Z Z' (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb nt us aligned win.val)
    (ram12 : nt.val = 12 → 0 < win.val → dev = false) :
    SlotApA Z' H' (s1aRtSlots OS1 dev nt us aligned win) (L.ksb s) := by
  have U := E.creation
  have hH' := E.heapOK
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  have hole : ∀ r k, H1 r = some k → r.val + 2 ^ k.bits ≤ lo ∨ hi ≤ r.val := fun r k h =>
    U.hole r k h
  have b12 : HKind.bits (.other 12) = 12 := rfl
  -- a word of an object of the record's heap is off the window
  have objOff : ∀ (r : U64) k, H1 r = some k → ∀ b : U64, r.val ≤ b.val → b.val < r.val + 2 ^ k.bits →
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
  have pageW : ∀ r : U64, (∃ (q : U64) (z : Nat), H1 q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z) →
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
    · exact U.grow v _ (vh v old)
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
    refine utRt_wordApRstA E SP ?_
    rcases vsp v hv with old | ⟨hd, h12, j, hj, e⟩
    · refine Or.inl ⟨⟨(J.vc v old b hb).1, fun t ht => ?_⟩,
        objOff v _ (vh v old) b bv.1 (by rw [b12]; exact bv.2)⟩
      · have ne : t ≠ v := fun e => by
          have h : H1 t = some .tcb := ht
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
      vs := fun b hb => utRt_wordApRstA E SP ((vsW b hb).imp (fun g => ⟨J.vs b g.1, g.2⟩) id)
      ext := fun b hb => utRt_wordApRstA E SP ((exW b hb).imp (fun g => ⟨J.ext b g.1, g.2⟩) id) }
  case irq =>
    rcases hy with hy | hy
    · exact J.irqSt o o1 o2 y hy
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

end ap

section sys
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z Z0 : XSetsA} {H H1 H' : Heap} {OS OS1 U U0 Ac0 Ud Ac Ac1 Vn Pp Tb Pp0 Tb0 : Set U64}
  {Lv Lv0 : U64 → Nat} {N E0 Rp N1 E1 Rp1 : Set U64} {Bf Bf1 : Set (U64 × Fl4SpecA64.Word)}
  {stack stack1 : U64 → List U64} {κ κ1 : U64 → U64} {n n' : Nat} {nA : U64} {J5 J5' : JSlotA S}
  {s s2 q : S} {a a2 : A} {σ σ2 σ' : Fl4SpecA64.State Unit} {m m2 m' : Fl4SpecA64.McState} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {G' : MdbGhostA}
  {P : ObjRef → Prop} {d : KernelObject}

set_option maxHeartbeats 2000000 in
/-- **The entry-invariant bundle of a RAM creation after a reset** (module docstring). `Z0`, `H1`, `OS1`: the dropped
sets, heap and slots of the creation-start record `J2`. -/
theorem utRt_sysRstA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E0 Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    (E : S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie slot p sb fi false extra H1 H' OS1 s2 q lo hi aligned nt us dest off
      win)
    (hp : 0 < aligned.val)
    -- A64 P1's creation top
    (arm : ArmQIVAt st H Z.Cs OS ia ie s H' (s1aRtSlots OS1 false nt us aligned win) Vn q)
    (ko : HeapKsOff H' (L.ksb s))
    (j7at : ∀ (Z'' : XSetsA) (σ'' : Fl4SpecA64.State Unit) (m'' : Fl4SpecA64.McState),
      UtJ7SplitA st Z Z'' (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H' (s1aRtSlots OS1 false nt us aligned win) q σ'' m'')
    -- the dropped sets, inside the record's
    (cs : Z0.Cs = Z.Cs) (pp : Z0.Pp ⊆ Z.Pp) (s1' : Z0.S1 ⊆ Z.S1) (t2 : Z0.T2 ⊆ Z.T2) (x : Z0.X ⊆ Z.X)
    (y : Z0.Y ⊆ Z.Y) (v : Z0.V ⊆ Z.V)
    (offr : ∀ r, (r ∈ Z0.Pp ∨ r ∈ Z0.S1 ∨ r ∈ Z0.T2 ∨ r ∈ Z0.V) → UtOffRgA st s slot p sb r)
    (offr2 : ∀ r, (r ∈ Z0.X ∨ r ∈ Z0.Y) → UtOffRgA st s slot p sb r ∧ UtOffRgA st s slot p sb (wa r 4096#u64))
    -- no cap at the decode's start names a dropped VCPU (the source had no children)
    (vc0 : VcCap st Z0.V OS s)
    -- the record and the creation at its start, on the dropped sets
    (J2 : JStage3A st AR Z0 H1 OS1 Ud Ac1 Pp0 Tb0 Lv0 ia ie N1 E1 Rp1 Bf1 stack1 κ1 n J5' (J7A st (J7R2A st ar nA)) s2 a2 σ2 m2)
    (hx : slot ∈ OS1) (hc : capA st s2 slot = .Untyped p sb 0#u64 false)
    (h1 : p.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s2 q (UtCrtWA st H1 OS1 s2 nt aligned (zA nt.val us) win.val))
    -- the grown heap
    (hgrow : ∀ q k, H1 q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H1 q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    -- the scheduler bundle at the creation start
    (Sch : UtAsmSchedInA st Z0 (utRtZA Z0 G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) s2 q σ2 σ' m2 m'
      (UtOfTyA 1 nt us aligned win.val) (UtOfTyA 5 nt us aligned win.val) P d n') :
    (UtAsmSys0InA st ar nA Z (utRtZA Z0 G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
        (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) H H' OS
      (s1aRtSlots OS1 false nt us aligned win) Vn (utUserA H' U) Pp0
      (Tb0 ∪ UtSchedNewA nt us aligned win.val) Lv0 ia ie s q σ' m' slot p sb nt us aligned win.val) ∧
    utVsPtA st Pp0 (Tb0 ∪ UtSchedNewA nt us aligned win.val) Lv0 q ⊆ utVsPtA st Pp0 Tb0 Lv0 s2 := by
  have ksq : L.ksb q = L.ksb s := E.ksb
  have ks2 : L.ksb s2 = L.ksb s := E.creation.w1.1
  have ksq2 : L.ksb q = L.ksb s2 := by rw [ksq, ks2]
  have split : UtJ7SplitA st Z (utRtZA Z0 G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val))
      (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val :=
    utRt_j7SplitA E cs pp s1' t2 x y v offr offr2 vc0
      (fun r h => h) (fun e r h => ⟨e, h⟩)
  have kept := utRt_vsCrtKeptA (nt := nt) (us := us) (aligned := aligned) (win := win.val) J2 hx hc
    (by simpa using h1) h2 w
  have vsk : VsZ st (L.ksb s2) (utVsPtA st Pp0 Tb0 Lv0 s2) s2 q := VsZ.of_keep kept
  have hps : PoolSet st Pp0 q = PoolSet st Pp0 s2 := poolSet_keepA ksq2 kept
  have vs : VsTyR st (L.ksb q) (PoolSet st Pp0 q) ∅ (Tb0 ∪ UtSchedNewA nt us aligned win.val) Lv0 q :=
    (utVsTyR_keepA J2.sys.ent.vs ksq2 vsk hps).mono (Set.empty_subset _) Set.subset_union_left
  refine ⟨?_, utVsPtA_retypeA J2.sys.ent.vs ksq2 vsk Set.subset_union_left⟩
  have eT : H'.tcbs = Z0.T ∪ UtOfTyA 1 nt us aligned win.val := utRt_tcbsNewA J2.tcbs hgrow hex hnew
  have eC : H'.scs = Z0.C ∪ UtOfTyA 5 nt us aligned win.val := utRt_scsNewA J2.scs hgrow hex hnew
  have h0 : (0#u64 : U64) ∈ Z0.Cs := by
    obtain ⟨k, hk, -, h⟩ := J2.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have core : SchedCoreA st Z0.T Z0.Cs q Z0.Q Z0.R := utRt_coreKeptA J2.sr Sch.hks Sch.hm Sch.hnode
  have core' : SchedCoreA st H'.tcbs Z0.Cs q Z0.Q Z0.R := by
    rw [eT]
    exact utRt_schedCoreA core h0 Sch.hTd Sch.hTa Sch.hTnode Sch.hTw
  obtain ⟨Pt, Ub, -, -, armc2, -⟩ := J2.j7
  obtain ⟨Pt', Ub', -, -, armc', -⟩ := j7at _ σ' m' split
  have ksw2 := J2.sys.ent.ksw
  have split2 : UtJ7SplitA st Z0 (utRtZA Z0 G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val))
      (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val :=
    utRt_j7SplitA E (Z := Z0) rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl
      offr offr2 vc0 (fun r h => h) (fun e r h => ⟨e, h⟩)
  have A : SlotApA (utRtZA Z0 G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) H'
      (s1aRtSlots OS1 false nt us aligned win) (L.ksb s) := by
    have g := J2.ap
    rw [ks2] at g ksw2
    exact utRt_apRstA E g armc2.case.slot armc'.case.slot J2.sys.ent.heap armc2.vh J2.ptH J2.setsInH ksw2 split2
      (fun _ _ => rfl)
  exact
    { arm := arm
      ko := ko
      j7at := j7at
      split := split
      ksb := ksq
      heapOK := E.heapOK
      os := E.creation.osok E.kept hp
      user := by
        show Fl4ProofsA64.P1.UserOK st H'.tcbs Z0.Cs H'.omega H' (utUserA H' U) q
        rw [cs]; exact utRt_userA J.sys.ent.user ksq
      vs := vs
      cs := cs
      tcbs := eT
      scs := eC
      pp := J2.pp
      s1 := fun r hr => (split2.s1 r hr).elim (fun g => Or.inl (J2.s1 g.1)) Or.inr
      core := core'
      sca := A.sca
      irqSt := by rw [ksq]; exact A.irqSt
      vcAl := A.vcAl
      vc := A.vc
      vsAp := by rw [ksq]; exact A.vs
      ext := A.ext }

end sys

end

end Fl4ProofsA64.P3
