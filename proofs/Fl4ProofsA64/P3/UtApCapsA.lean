/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the cap-split bundle `UtAsmCapsInA`** of a RAM
creation, from A64 P1's creation end (`S1aRtIn`). Discharged here: the slot split (new CNode / TCB slots are null),
the source's cap before and after, the window's top, the heap growth and the new caps' heap kinds. Left as
hypotheses: the window arithmetic (`W`, `lo`, `hi`, `ne`, `us39`), the old TCBs' VCPU words, the joint objects and
the nodes.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmCapsA
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P1.MdbGrowN

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z Z' : XSetsA} {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi nfi aligned nt us dest off win : U64} {dev : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}

theorem utRt_capsInA
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hH1 : H1 = H) (ram : dev = false) (ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (cap' : capA st q slot = .Untyped p sb nfi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (hlo : p.val + fi.val ≤ aligned.val)
    (hhi : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + nfi.val)
    (ne : 0 < win.val * 2 ^ (zA nt.val us).val) (us39 : nt.val = 0 → us.val ≤ 39)
    (vcpuW : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (obj : ∀ r bytes, JointObjectA Z' H' r bytes → JointObjectA Z H r bytes ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ r.val ∧ r.val + bytes ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (nodes : ∀ lo hi, RegionOffNodes st Z.Cs s lo hi → RegionOffNodes st Z'.Cs q lo hi) :
    UtAsmCapsInA st Z Z' H H' OS (s1aRtSlots OS1 dev nt us aligned win) s q slot p sb fi nfi nt us aligned
      win.val := by
  have U := E.creation
  have kb : L.ksb q = L.ksb s := E.ksb
  have F := U.freshN E.kept (by rw [kb]; exact ksw)
  have hk : ∀ j < win.val, CapKindA H' (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) := by
    intro j hj
    have key : ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k :=
      U.hn ram j hj
    refine utNewCap_kindA (fun h => key _ ?_) (fun h => key _ ?_) (fun h => key _ ?_) (fun h => key _ ?_) <;>
      (rw [h]; rfl)
  refine
    { slots := fun u hu => ?_
      W := W
      src := E.place.src
      cap := by rw [← ram]; exact E.sourceCap
      cap' := cap'
      lo := hlo
      hi := hhi
      top := U.A.aw
      ne := ne
      us39 := us39
      heap := fun r k h => U.grow r k (by rw [hH1]; exact h)
      tcbs := fun t ht => U.grow t _ (by rw [hH1]; exact ht)
      vcpuW := vcpuW
      obj := obj
      nodes := nodes
      newKind := hk }
  rcases hu with hu | hu
  · by_cases es : u = slot
    · exact Or.inr (Or.inl ⟨es, nfi, by rw [es]; exact cap'⟩)
    by_cases ed : ∃ j, j < win.val ∧ u = djA dest off j
    · obtain ⟨j, hj, e⟩ := ed
      refine Or.inr (Or.inr (Or.inl ⟨j, hj, ?_⟩))
      rw [e, U.E.new j hj, ram]
    · refine Or.inl ⟨U.os u hu, ?_⟩
      rw [U.E.keep u hu es (fun j hj e => ed ⟨j, hj, e⟩), U.k1 u hu es]
  · exact Or.inr (Or.inr (Or.inr (F.null u hu)))

/-- **The window arithmetic** of a creation with `reset = false` (decode arguments `UtArgs`). -/
theorem utRt_capsWinA
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hU : UtArgs st s extra slot p sb fi dev false aligned nt us dest off win) (pos : 0 < win.val)
    (sb39 : sb.val ≤ 39) :
    UtWinZA nt aligned (zA nt.val us) win.val ∧ p.val + fi.val ≤ aligned.val ∧
      0 < win.val * 2 ^ (zA nt.val us).val ∧ (nt.val = 0 → us.val ≤ 39) := by
  have R := UtDecP.of_live E.pre E.sys.sys E.place E.source E.sys.ln E.sys.vr E.sys.ly
  have U := E.creation
  obtain ⟨-, -, -, hA0, hAw, -, -, -⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  obtain ⟨hal, h47⟩ := UtArgs.zalA R.ty R.ext R.cap R.utv hU
  have hus : us.val < 64 := E.kept.us64
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
  have hz := zA_valA nt us U.A.hn hus
  have lo : p.val + fi.val ≤ aligned.val := by simpa using hA0
  have ne : 0 < win.val * 2 ^ (zA nt.val us).val := Nat.mul_pos pos (Nat.two_pow_pos _)
  refine ⟨⟨by omega, hfit, hal, fun h => ?_, fun h => ?_⟩, lo, ne, fun h0 => ?_⟩
  · rw [hz]
    unfold zOfA
    rcases h with h | h <;> rw [h] <;> simp
  · rw [hz]
    unfold zOfA
    rcases h with h | h <;> rw [h] <;> simp
  · have e : (zA nt.val us).val = us.val := by
      rw [hz, h0]
      rfl
    have le : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.le_mul_of_pos_left _ pos
    have pa := U.A.pa
    have aw := U.A.aw
    have : 2 ^ us.val ≤ 2 ^ sb.val := by rw [← e]; omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega

end

end Fl4ProofsA64.P3
