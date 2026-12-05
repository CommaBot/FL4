/-
P3 (aarch64, A64-P3 Stage 5, line witvs, step 3 part 1): **the extension records, `cv` and `pml` at `w1vS`**.

The typed heap `w1vThA` (`w1ThA` and the new `Large` frame), the relation sets `w1vZA` (`w1ZA` with `X`, `Y`, `T2`,
`Sh2` non-empty), and at the state `w1vS` (`P3/A64WitVsStA`):

* **`w1v_extA`**: `VcpuCoreA`, `Stage2CoreA`, `HighVSpaceCoreA` (the last two with an object and a cap each);
* **`w1v_cvA`** (`JAtZA.cv`) and **`w1v_pmlA`** (`JAtZA.pml`).

The VCPU record's per-thread words are taken from `w1` (a TCB word is no new slot, pool word or new-block word).

Hypotheses: `BootLayA`, `BootKsA`, `BootLay1` (as `w1`'s). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitVsStA
import Fl4ProofsA64.P3.JEntW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **The typed heap at `w1v`**: `w1`'s and the `Large` frame. -/
def w1vThA (kb ib : U64) (nc : Nat) : TypedHeapA := fun p =>
  if p = bwv FRn then some (.other (2 ^ 21)) else w1ThA kb ib nc p

/-- **The relation sets at `w1v`**: `w1`'s with the typed heap, the Stage-2 root, the window and the table. -/
def w1vZA (kb ib : U64) (nc : Nat) : XSetsA :=
  { w1ZA kb ib nc with th := w1vThA kb ib nc, X := w1vX, Y := w1vY, T2 := w1vT2, Sh2 := w1vSh2 }

section ext
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

local notation "S1" => w1S kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw
local notation "σV" => w1vSA kb ib nc now mt sl

theorem w1Th_fr : w1ThA kb ib nc (bwv FRn) = none := by
  cases h : w1ThA kb ib nc (bwv FRn) with
  | none => rfl
  | some k =>
    exfalso
    rcases w1ThA_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | hb
    · have := congrArg UScalar.val e; rw [vFR, vRR] at this; omega
    · have := congrArg UScalar.val e; rw [vFR, vRT] at this; omega
    · rw [vFR] at e; unfold FrPg at e; omega
    · have hkb := P.kbR
      have hib := P.ibR
      rcases bootTh_loc hL hK hb with ⟨c, hc, -, hv, -, -⟩ | ⟨-, i, hi, hv, -, -⟩ <;> rw [vFR] at hv <;> omega

theorem w1vTh_old {p : U64} {k : ObjKindA} (h : w1ThA kb ib nc p = some k) : w1vThA kb ib nc p = some k := by
  unfold w1vThA
  rw [if_neg (fun e => by rw [e, w1Th_fr hL hK P] at h; cases h), h]

/-- A slot of `w1vThA` is a slot of `w1`'s typed heap (the new object holds none). -/
theorem w1v_isSlot {y : U64} (hy : IsSlotA (w1vThA kb ib nc) y) : y ∈ w1OS kb ib nc := by
  have back : ∀ p k, w1vThA kb ib nc p = some k → (∀ z, k ≠ .other z) → w1ThA kb ib nc p = some k := by
    intro p k h hk
    unfold w1vThA at h
    split_ifs at h
    · cases h; exact absurd rfl (hk _)
    · exact h
  rw [← w1OS_eqA hL hK P]
  obtain ⟨p, ⟨n, hn, h⟩ | ⟨ht, h⟩⟩ := hy
  · exact ⟨p, Or.inl ⟨n, back p _ hn (fun _ e => by cases e), h⟩⟩
  · exact ⟨p, Or.inr ⟨back p _ ht (fun _ e => by cases e), h⟩⟩

theorem w1v_capCases {y : U64} (hy : IsSlotA (w1vThA kb ib nc) y) :
    (y ∈ w1OS kb ib nc ∧ capA bst SV y = capA bst S1 y) ∨ ∃ k, k < 5 ∧ capA bst SV y = newC k := by
  have h := w1v_isSlot hL hK P hy
  rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h with e | ⟨k, hk, -, e, -⟩
  · exact Or.inl ⟨h, e⟩
  · exact Or.inr ⟨k, hk, e⟩

/-- **`JAtZA.cv` at `w1v`.** -/
theorem w1v_cvA : ∀ y, IsSlotA (w1vThA kb ib nc) y → CapValidA (w1vThA kb ib nc) (capAtA (bL.mem SV) y) := by
  intro y hy
  show CapValidA _ (capA bst SV y)
  rcases w1v_capCases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P hy with ⟨h, e⟩ | ⟨k, hk, e⟩
  · rw [e]
    have c := w1_cvA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P y
      (by rw [← w1OS_eqA hL hK P] at h; exact h)
    change CapValidA (w1ThA kb ib nc) (capA bst S1 y) at c
    revert c
    cases capA bst S1 y <;> intro c <;> try exact c
    · exact ⟨w1vTh_old hL hK P c.1, c.2⟩
    · exact w1vTh_old hL hK P c
  · rw [e]
    interval_cases k
    all_goals first | exact trivial | exact fun h => absurd h (by decide)

/-- **`JAtZA.pml` at `w1v`.** -/
theorem w1v_pmlA (y : U64) (hy : IsSlotA (w1vThA kb ib nc) y) (p : U64) (mp : Bool) (asid : U64)
    (hc : capAtA (bL.mem SV) y = .Pml4 p mp asid) : p ∈ w1Tb ∧ w1Lv p = 0 := by
  change capA bst SV y = .Pml4 p mp asid at hc
  rcases w1v_capCases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P hy with ⟨h, e⟩ | ⟨k, hk, e⟩
  · rw [e] at hc
    exact w1_pmlA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P y
      (by rw [← w1OS_eqA hL hK P] at h; exact h) p mp asid hc
  · rw [e] at hc
    interval_cases k <;> cases hc

/-- A heap object of `w1v` is a new object, the new pool, or `w1`'s. -/
theorem w1vK_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject}
    (h : w1vKA kb ib nc now mt sl p = some ko) :
    (p = specPtr (bwv S2n) ∧ ko = .archObj (.ext (.stage2Root w1vEsA))) ∨
    (p = specPtr (bwv HWn) ∧ ko = .archObj (.ext (.highVSpace fun _ => .invalidPTE))) ∨
    ko = .archObj (.pageTable w1vPtA) ∨ ko = .archObj (.asidPool w1vPoolA) ∨ w1KA kb ib nc now mt sl p = some ko := by
  have hnm : ∀ n, n < 2 ^ 64 → (fl4Ptr p).val = n → p = specPtr (bwv n) := fun n hn e => by
    rw [← specPtr_fl4Ptr p]
    exact congrArg specPtr (UScalar.eq_of_val_eq (by rw [bwv_val hn]; exact e))
  unfold w1vKA at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact Or.inl ⟨hnm _ (by norm_num) h1, (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨hnm _ (by norm_num) h2, (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl (Option.some.inj h).symm))
  · exact Or.inr (Or.inr (Or.inl (Option.some.inj h).symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Option.some.inj h).symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- A `w1` heap object away from the five new names is `w1v`'s. -/
theorem w1vK_old {q : U64} (h : q.val < S2n) (hp : q.val ≠ PLn) :
    w1vKA kb ib nc now mt sl (specPtr q) = w1KA kb ib nc now mt sl (specPtr q) := by
  unfold w1vKA
  rw [fl4Ptr_specPtr, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hp]

/-- **The extension records at `w1v`.** -/
theorem w1v_extA :
    VcpuCoreA (L := bL) (w1vZA kb ib nc) SV σV ∧ Stage2CoreA (L := bL) (w1vZA kb ib nc) SV σV ∧
      HighVSpaceCoreA (L := bL) (w1vZA kb ib nc) SV σV := by
  obtain ⟨V1, S1', H1'⟩ := w1_extA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  refine ⟨⟨fun _ h => absurd h (Set.notMem_empty _), fun p x h => ?_, fun t ht => ?_, fun y hy p e => ?_⟩,
    ⟨fun q hq => ?_, fun p es h => ?_, fun y hy p l mp asid va e => ?_⟩,
    ⟨fun q hq => ?_, fun p l1 h => ?_, fun y hy p mp asid e => ?_⟩⟩
  · change w1vKA kb ib nc now mt sl p = _ at h
    rcases w1vK_cases hL hK P h with ⟨-, c⟩ | ⟨-, c⟩ | c | c | c
    · cases c
    · cases c
    · cases c
    · cases c
    · exact V1.back p x c
  · -- the TCB records and words are `w1`'s
    have htT : t ∈ (w1H kb ib nc).tcbs := ht
    obtain ⟨x, hx, h1, h2⟩ := V1.tcb t ht
    have hkb := P.kbR
    have hib := P.ibR
    have loc : (t.val + 4096 ≤ RRn) ∨ t.val = 18446604435733233664 := by
      rcases w1T P htT with h | h
      · obtain ⟨c, hc, e⟩ := bootT_of hL h
        have := idleTA_val hL hc
        rw [e]; omega
      · exact Or.inr (by rw [h, vRT])
    have kw : ∀ o : U64, 224 ≤ o.val → o.val < 4096 → bL.mem SV (wa t o) = bL.mem S1 (wa t o) := by
      intro o h1' h2'
      have v : (wa t o).val = t.val + o.val := wadd_val (by omega)
      have h128 := P.w0.nc128
      exact memV_keep (by omega) (by omega) (by omega) (by omega)
    have hnm : w1vKA kb ib nc now mt sl (specPtr t) = w1KA kb ib nc now mt sl (specPtr t) :=
      w1vK_old hL hK P (by omega) (by omega)
    refine ⟨x, hnm.trans hx, ?_, ?_⟩
    · rw [kw 3664#u64 (by decide) (by decide)]; exact h1
    · rw [show runVcpuA t = wa t 3672#u64 from rfl, kw 3672#u64 (by decide) (by decide)]
      exact h2
  · change capA bst SV y = _ at e
    rcases w1v_capCases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P hy with ⟨h, c⟩ | ⟨k, hk, c⟩
    · exact V1.cap y (by rw [← w1OS_eqA hL hK P] at h; exact h) p (c.symm.trans e)
    · rw [c] at e; interval_cases k <;> cases e
  · obtain rfl : q = bwv S2n := hq
    exact ⟨_, w1vK_s2⟩
  · change w1vKA kb ib nc now mt sl p = _ at h
    rcases w1vK_cases hL hK P h with ⟨e, -⟩ | ⟨-, c⟩ | c | c | c
    · exact ⟨bwv S2n, rfl, e.symm⟩
    · cases c
    · cases c
    · cases c
    · obtain ⟨_, hr, -⟩ := S1'.back p es c
      exact absurd hr (Set.notMem_empty _)
  · change capA bst SV y = _ at e
    rcases w1v_capCases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P hy with ⟨h, c⟩ | ⟨k, hk, c⟩
    · exact absurd (c.symm.trans e) ((w1_noExtA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h).1
        p l mp asid va)
    · rw [c] at e
      interval_cases k <;> cases e
      rfl
  · obtain rfl : q = bwv HWn := hq
    exact ⟨_, w1vK_hw⟩
  · change w1vKA kb ib nc now mt sl p = _ at h
    rcases w1vK_cases hL hK P h with ⟨-, c⟩ | ⟨e, -⟩ | c | c | c
    · cases c
    · exact ⟨bwv HWn, rfl, e.symm⟩
    · cases c
    · cases c
    · obtain ⟨_, hr, -⟩ := H1'.back p l1 c
      exact absurd hr (Set.notMem_empty _)
  · change capA bst SV y = _ at e
    rcases w1v_capCases (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P hy with ⟨h, c⟩ | ⟨k, hk, c⟩
    · exact absurd (c.symm.trans e) ((w1_noExtA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P h).2
        p mp asid)
    · rw [c] at e
      interval_cases k <;> cases e
      rfl

end ext

end

end Fl4ProofsA64.P3.Wit
