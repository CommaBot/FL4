/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the VSpace arms' decode-site facts from the record.**

* `JSyscallA.unmPtA`: `UnmPtA` of an unmapped page-table cap at an `OS` slot (`nt` from `VsUniqA.out`).
* `JSyscallA.ptOffRootsA`: such a table is no Stage-2 root page and no high window (`hY`; `hS2` up to `ptr ∉ Z.T2`).
* `JSyscallA.frPlA`: `FrPlA` of a frame cap at an `OS` slot; for a device frame the kernel-window bound is
  `DevWinCapA` (Stage 6 `bk`: formerly the premise `hdev`).
* `JSyscallA.ptMappedA`: a mapped table cap's table is in `Z.S1` at depth ≥ 1, unless it is a Stage-2 table.

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3ScopeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `p - PPTR_BASE` of a pointer of the kernel window. -/
theorem wsub_baseA {p : U64} (h : layout.PPTR_BASE.val ≤ p.val) :
    (core.num.U64.wrapping_sub p layout.PPTR_BASE).val = p.val - layout.PPTR_BASE.val := by
  have e := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  have hp : p.val < 18446744073709551616 := by scalar_tac
  rw [e] at h
  simp [core.num.U64.wrapping_sub_val_eq, e, U64.size_def, U64.numBits]
  omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState} {nA : U64}
variable (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
include J

/-- **A page-table cap's table is a 4 KiB heap object** (module docstring). -/
theorem JSyscallA.ptHeapA {u ptr asid va : U64} {mp : Bool} (hu : u ∈ OS)
    (hcap : capA st s u = .PageTable ptr mp asid va) : H ptr = some (.other 12) := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  exact W.r2.pageObjects u hu ptr mp asid va hcap

/-- **A 4 KiB heap object is no 8 KiB root of `Z.X` / `Z.Y`, nor such a root's upper page.** -/
theorem JSyscallA.ptOffRootsA {ptr : U64} (hH : H ptr = some (.other 12)) :
    ∀ r ∈ Z.X ∪ Z.Y, ptr ≠ r ∧ ptr ≠ wa r 4096#u64 := by
  intro r hr
  have hh := J.sys.ent.heap
  obtain ⟨q, z, hq, h1, h2⟩ := J.setsInH.roots r hr
  have fq : q.val + 2 ^ z ≤ 2 ^ 64 := hh.fits q _ hq
  have fp : ptr.val + 2 ^ 12 ≤ 2 ^ 64 := hh.fits ptr _ hH
  have disj : q ≠ ptr → q.val + 2 ^ z ≤ ptr.val ∨ ptr.val + 2 ^ 12 ≤ q.val := fun h =>
    hh.disj q _ ptr _ hq hH h
  have same : q = ptr → z = 12 := fun h => by
    rw [h, hH] at hq
    simp only [Option.some.injEq, HKind.other.injEq] at hq
    exact hq.symm
  have contra : r.val ≤ ptr.val → ptr.val < r.val + 8192 → (q = ptr → r.val = ptr.val) → False := by
    intro a1 a2 a3
    by_cases e : q = ptr
    · have := same e
      subst this
      have := a3 e
      rw [e] at h2
      omega
    · rcases disj e with h | h <;> omega
  have e4 : (4096#u64 : U64).val = 4096 := rfl
  constructor
  · intro e
    subst e
    exact contra (le_refl _) (by omega) (fun _ => rfl)
  · intro e
    have hr4 : (wa r 4096#u64).val = r.val + 4096 := by
      simp [core.num.U64.wrapping_add_val_eq, e4, U64.size_def, U64.numBits]
      omega
    rw [← e] at hr4
    refine contra (by omega) (by omega) fun h => ?_
    rw [h] at h1
    omega

/-- **`UnmPtA` of an unmapped table** (module docstring); `nt` (`ptr ∉ Z.S1`) is the record's `VsUniqA.out`: the
Stage-1 unmap arms shrink `Z.S1`, so an unmapped cap's table is untracked. -/
theorem JSyscallA.unmPtA {u ptr asid va : U64} (hu : u ∈ OS) (hcap : capA st s u = .PageTable ptr false asid va) :
    UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr := by
  have hsl : IsSlotA Z.th u := by
    by_contra hn
    have h0 := J.j5.2.2 u hu hn
    rw [hcap] at h0
    cases h0
  have hnt : ptr ∉ Z.S1 :=
    (J.j.1.vsu.out u hsl ptr asid va ((capAtA_eq (st := st) _ _).trans hcap)).1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have hH := J.ptHeapA hu hcap
  have hPt : ptr ∈ Pt := W.r2.pageTables u hu ptr false asid va hcap
  have hh := J.sys.ent.heap
  have hal : ptr.val % 2 ^ 12 = 0 := hh.align ptr _ hH
  have hfit : ptr.val + 2 ^ 12 ≤ 2 ^ 64 := hh.fits ptr _ hH
  obtain ⟨w1, w2⟩ := J.heapWin ptr _ hH
  have w2' : ptr.val + 2 ^ 12 ≤ layout.PPTR_BASE.val + 2 ^ 44 := w2
  have U0 := J.unmPt.pt u hu ptr asid va hcap
  have e8 : (8#u64 : U64).val = 8 := rfl
  have hmul : ∀ i : U64, i.val < 512 → (core.num.U64.wrapping_mul i 8#u64).val = i.val * 8 := by
    intro i hi
    simp [core.num.U64.wrapping_mul_val_eq, e8, U64.size_def, U64.numBits]
    omega
  have hpe : ∀ i : U64, i.val < 512 → (peAF ptr i).val = ptr.val + i.val * 8 := by
    intro i hi
    unfold peAF
    simp [core.num.U64.wrapping_add_val_eq, hmul i hi, U64.size_def, U64.numBits]
    omega
  refine
    { nt := hnt
      al := by omega
      ytb := fun y hy e => (J.ptOffRootsA hH y (Or.inr hy)).2 e.symm
      pa := by rw [wsub_baseA w1]; omega
      inv := U0.inv
      os := fun i hi => W.vr.os _ (Or.inl ⟨ptr, hPt, core.num.U64.wrapping_mul i 8#u64, by rw [hmul i hi]; omega,
        by rw [hmul i hi]; omega, rfl⟩)
      tcb := fun i hi t ht => ?_
      spec := U0.spec }
  have htc : H t = some .tcb := ht
  have hne : ptr ≠ t := fun e => by rw [e, htc] at hH; cases hH
  have d : ptr.val + 2 ^ 12 ≤ t.val ∨ t.val + 2 ^ 12 ≤ ptr.val := hh.disj ptr _ t _ hH htc hne
  rw [hpe i hi]
  omega

/-- **`FrPlA` of a frame cap at an `OS` slot** (module docstring). -/
theorem JSyscallA.frPlA {u fp rt asid va : U64} {sz : capability.FrameSize} {dev mp ept : Bool} (hu : u ∈ OS)
    (hcap : capA st s u = .Frame fp sz rt dev mp ept asid va) (hwf : CapWfA (capA st s u))
    :
    FrPlA sz fp mp asid := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have hmz : mp = true ↔ asid ≠ 0#u64 := by
    rw [hcap] at hwf
    obtain ⟨-, -, ⟨-, h1, h2, -⟩, -⟩ := hwf
    cases mp
    · constructor
      · intro h; cases h
      · intro h
        exact absurd (UScalar.eq_of_val_eq (h1 rfl)) h
    · exact ⟨fun _ => h2 rfl, fun _ => rfl⟩
  obtain ⟨b, hb, hbv⟩ : ∃ b : U64, sz.bits = ok b ∧ b.val = (psA sz).val := by
    cases sz <;> exact ⟨_, rfl, rfl⟩
  have hv := psA_valA sz
  cases dev with
  | false =>
    have hf : FrAt H fp b := W.cc.fo u hu fp sz rt mp ept asid va hcap b hb
    have hal : fp.val % 2 ^ b.val = 0 := hf.al J.sys.ent.heap
    obtain ⟨w1, w2⟩ := hf.win J.heapWin
    have w2' : fp.val + 2 ^ b.val ≤ layout.PPTR_BASE.val + 2 ^ 44 := w2
    have e := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    refine ⟨?_, ?_, hmz⟩
    · rw [wsub_baseA w1, ← hbv]
      rw [← hbv] at hv
      rcases hv with h | h | h <;> rw [h] at hal ⊢ <;> rw [e] <;> omega
    · rw [wsub_baseA w1]
      rw [← hbv] at hv
      rcases hv with h | h | h <;> rw [h] at w2' <;> omega
  | true =>
    have hal : fp.val % 2 ^ b.val = 0 := W.df u hu fp sz rt mp ept asid va hcap b hb
    -- a device frame lies in the kernel window: `DevWinCapA` (Stage 6 `bk`; was the premise `hdev`)
    have hpa : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val < 2 ^ 44 := by
      obtain ⟨d1, d2⟩ := (J.devWin u hu).2 fp sz rt mp ept asid va hcap b hb
      rw [wsub_baseA d1]
      have : 0 < 2 ^ b.val := by positivity
      omega
    refine ⟨?_, hpa, hmz⟩
    have e := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
    rw [← hbv] at hv ⊢
    rcases hv with h | h | h <;> rw [h] at hal ⊢ <;>
      simp [core.num.U64.wrapping_sub_val_eq, e, U64.size_def, U64.numBits] <;> omega

/-- **A mapped table cap's table is a tracked Stage-1 table**, unless it is a Stage-2 table (`hT2`). -/
theorem JSyscallA.ptMappedA {sl : CslotPtr} (hab : AbsSlotA Z.th sl) {ptr asid va : U64}
    (hcap : capA st s (cslotAddrA sl) = .PageTable ptr true asid va) (hT2 : ptr ∉ Z.T2) :
    ptr ∈ Z.S1 ∧ 1 ≤ Z.Lv ptr :=
  (J.ptCapIn.hpA J.j.1.place hab hcap).resolve_right hT2

end

end

end Fl4ProofsA64.P3
