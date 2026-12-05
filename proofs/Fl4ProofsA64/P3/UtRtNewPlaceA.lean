/-
P3 (aarch64, A64-P3 Untyped, Stage 4): **the grown typed heap is placed** (discharges the tops' `hnew`).

For a RAM retype of the window `[aligned, aligned + win * 2^z)` inside the untyped (`UtWinZA`; `UtClrA`: no joint object
and not the kernel-state block meets it) the typed heap `utRtThA Z.th false nt us aligned win` is placed (`PlaceA`)
and the new untyped / frame ranges do not wrap under `specPtr` (`SpNoOvA`, from [J] `utWin`: the untyped lies in the
kernel window).

* `spNoOvA_winA`: a kernel-window range within `2^46` does not wrap.
* **`utRt_newPlaceA`**: both facts.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtKeptA
import Fl4ProofsA64.P3.UtApIpcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A kernel-window range within `2^46` does not wrap under `specPtr`. -/
theorem spNoOvA_winA {p : U64} {n : Nat} (h0 : 18446603336221196288 ≤ p.val)
    (h : p.val + 2 ^ n ≤ 18446603336221196288 + 2 ^ 46) : SpNoOvA p n := by
  unfold SpNoOvA
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have hp : (specPtr p).toNat = p.val - 18446603336221196288 + 549755813888 := by
    rw [specPtr_toNat]
    have hb : p.val < 2 ^ 64 := p.bv.isLt
    omega
  have hs : ((1 : BitVec 64) <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e1, one_mul]; exact Nat.mod_eq_of_lt (by omega)
  have ha : (specPtr p + (1 : BitVec 64) <<< n).toNat = p.val - 18446603336221196288 + 549755813888 + 2 ^ n := by
    rw [BitVec.toNat_add, hp, hs]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (specPtr p + (1 : BitVec 64) <<< n - 1).toNat =
      p.val - 18446603336221196288 + 549755813888 + 2 ^ n - 1 := by
    rw [BitVec.toNat_sub, ha, e1]; omega
  rw [BitVec.le_def, hb, hp]; omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned : U64} {win : Nat}

/-- A clear region stays clear on a sub-range. -/
theorem UtClrA.mono {Z0 : XSetsA} {H0 : Heap} {s : S} {lo hi lo' hi' : Nat} (C : UtClrA st Z0 H0 s lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : UtClrA st Z0 H0 s lo' hi' :=
  ⟨fun q b h => (C.obj q b h).imp (fun g => by omega) (fun g => by omega),
    fun c hc => (C.nodes c hc).imp (fun g => by omega) (fun g => by omega),
    C.ks.imp (fun g => by omega) (fun g => by omega)⟩

/-- **The grown typed heap is placed, and no new range wraps** over any record-shaped typed heap `Z0.th` that is
placed, clear of the window (`UtClrA`) and inside the kernel window (module docstring). -/
theorem utRt_newPlaceGenA {Z0 : XSetsA} {H0 : Heap} {s : S} {p sb : U64} {nt us aligned : U64} {win : Nat}
    (hP0 : PlaceA Z0.th (L.ksb s))
    (Cl : UtClrA st Z0 H0 s aligned.val (aligned.val + win * 2 ^ (zA nt.val us).val))
    (hksw0 : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hw0 : layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (W : UtWinZA nt aligned (zA nt.val us) win)
    (h1 : p.val ≤ aligned.val) (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hus : us.val < 64) (hb0 : 0 < aligned.val) :
    PlaceA (utRtThA Z0.th false nt us aligned win) (L.ksb s) ∧
      ∀ j, j < win → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val) := by
  have hP := hP0
  have hksw : (L.ksb s).val + 788736 ≤ 2 ^ 64 := hksw0
  have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  have hbv : ∀ j, j < win → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val :=
    fun j hj => bjA_val (by
      have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := W.fit
      omega)
  -- a new object: its value, size and place in the window
  have newv : ∀ q, UtNewA false nt us aligned win q → ∃ j, j < win ∧ q = bjA aligned (zA nt.val us) j ∧
      (utKindA nt us).size = 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val = q.val ∧
      q.val + 2 ^ (zA nt.val us).val ≤ aligned.val + win * 2 ^ (zA nt.val us).val ∧ aligned.val ≤ q.val := by
    rintro q ⟨-, h0, ⟨h5, h8, h11, h13, h14⟩, j, hj, rfl⟩
    have hsz := utKind_sizeA hn h0 hus
    have e := hbv j hj
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact ⟨j, hj, rfl, hsz, e.symm, by omega, by omega⟩
  have ksz : ksSizeA = 788736 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- align
    intro q k hq
    rcases utRtTh_splitA hq with ⟨-, h⟩ | ⟨hn, rfl⟩
    · exact hP.align q k h
    · obtain ⟨j, hj, -, hsz, e, -, -⟩ := newv q hn
      rw [hsz, ← e, Nat.add_mul_mod_self_right]
      exact W.al
  · -- fit
    intro q k hq
    rcases utRtTh_splitA hq with ⟨-, h⟩ | ⟨hn, rfl⟩
    · exact hP.fit q k h
    · obtain ⟨j, hj, -, hsz, e, hle, -⟩ := newv q hn
      rw [hsz]
      have := W.fit
      omega
  · -- apart
    intro q r kq kr hq hr hqr
    rcases utRtTh_splitA hq with ⟨nq, hq'⟩ | ⟨nq, rfl⟩ <;> rcases utRtTh_splitA hr with ⟨nr, hr'⟩ | ⟨nr, rfl⟩
    · exact hP.apart q r kq kr hq' hr' hqr
    · obtain ⟨j, hj, -, hsz, e, hle, hge⟩ := newv r nr
      have o := Cl.obj q kq.size (Or.inr (Or.inr (Or.inl ⟨kq, hq', rfl⟩)))
      rw [hsz]
      omega
    · obtain ⟨j, hj, -, hsz, e, hle, hge⟩ := newv q nq
      have o := Cl.obj r kr.size (Or.inr (Or.inr (Or.inl ⟨kr, hr', rfl⟩)))
      rw [hsz]
      omega
    · obtain ⟨j, hj, hqj, hsz, e, hle, hge⟩ := newv q nq
      obtain ⟨j', hj', hrj, hsz', e', hle', hge'⟩ := newv r nr
      rw [hsz]
      have hne : j ≠ j' := fun h => hqr (by rw [hqj, hrj, h])
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
  · -- the kernel-state block
    intro q k hq hnI
    rcases utRtTh_splitA hq with ⟨-, h⟩ | ⟨hn, rfl⟩
    · exact hP.ks q k h hnI
    · obtain ⟨j, hj, -, hsz, e, hle, hge⟩ := newv q hn
      have o := Cl.ks
      rw [hsz, ksz]
      omega
  · -- the IRQ-node slots
    intro i hi
    have hnn : ¬ UtNewA false nt us aligned win (Fl4ProofsA64.P1.irqSlotA (L.ksb s) i) := by
      intro hn
      obtain ⟨j, hj, -, hsz, e, hle, hge⟩ := newv _ hn
      have o := Cl.ks
      have hv := irqSlotA_val (kb := L.ksb s) (by rw [ksz]; exact hksw) hi
      omega
    unfold utRtThA
    rw [if_neg hnn]
    exact hP.irq i hi
  · -- nothing at address 0
    intro q k hq
    rcases utRtTh_splitA hq with ⟨-, h⟩ | ⟨hn, rfl⟩
    · exact hP.nz q k h
    · obtain ⟨j, hj, -, hsz, e, hle, hge⟩ := newv q hn
      intro h0
      have : q.val = 0 := by rw [h0]; rfl
      omega
  · -- no new range wraps
    intro j hj hr
    have hbj := hbv j hj
    have e1 := utRt_newValA W hj
    have hzz : (zA nt.val us).val = zOfA nt.val us.val := zA_valA nt us hn hus
    have hw := hw0
    have e44 : (2 : Nat) ^ 44 = 17592186044416 := by norm_num
    have e46 : (2 : Nat) ^ 46 = 70368744177664 := by norm_num
    have ePB : layout.PPTR_BASE.val = 18446603336221196288 := by simp [layout.PPTR_BASE]
    rw [← hzz]
    refine spNoOvA_winA (by omega) ?_
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    omega


/-- **The grown typed heap is placed, and no new range wraps** (module docstring). -/
theorem utRt_newPlaceA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) (W : UtWinZA nt aligned (zA nt.val us) win)
    (h1 : p.val + fi.val ≤ aligned.val) (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hus : us.val < 64) (hb0 : 0 < aligned.val) :
    PlaceA (utRtThA Z.th false nt us aligned win) (L.ksb s) ∧
      ∀ j, j < win → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val) := by
  exact utRt_newPlaceGenA J.j.1.place (utRt_winClrA J hx hc h1 h2) J.sys.ent.ksw (J.utWin x hx p sb fi hc) W
    (by omega) h2 hn hus hb0

end

end

end Fl4ProofsA64.P3
