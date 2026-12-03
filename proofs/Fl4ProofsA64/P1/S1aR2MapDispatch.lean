/-
P1 (aarch64): full R2 through the PageTable Map syscall decoder.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapPost

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Cs Vc Ub U Ac Rp Nt : Set U64} {Lv Re bits : U64 → Nat}
  {s : S} {slot ptr oldAsid oldVa : U64} {ia ie : Nat}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- A PageTable Map on an already mapped cap is rejected before a state write. -/
theorem vspace.decode_page_table.mapMappedKeeps (a : A) (len buf : U64) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr true oldAsid oldVa) buf extra ⦃ r => r.2.1 = s ⦄ := by
  have different : fl4_abi.label.ARMPageTableMap ≠ fl4_abi.label.ARMPageTableUnmap := lbl_ne_of_val
    (by simp [fl4_abi.label.ARMPageTableMap, fl4_abi.label.ARMPageTableUnmap])
  unfold vspace.decode_page_table
  rw [cur_thread_ok, bind_ok]
  dsimp only
  have same : (fl4_abi.label.ARMPageTableMap != fl4_abi.label.ARMPageTableMap) = false := by simp
  simp only [different, same, Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (P0.vspace.extra.p0 extra 0#usize) fun x _ => ?_
  rcases x with _ | x
  · simp only [error.truncated, bind_ok]
    exact (WP.spec_ok _).2 rfl
  try dsimp only
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · simp only [error.invalid_cap, bind_ok]
    exact (WP.spec_ok _).2 rfl
  · simp only [error.truncated, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- Every PageTable Map branch returns R2 on the same heap, cap slots, and
footprint. On success only the selected stage's table witnesses grow. -/
theorem syscall.decode_invocation.pageTableMapExactR2 (hPl : ArchPlat ar)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    {mapped : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s
      (.PageTable ptr mapped oldAsid oldVa) extra)
    (cap : obj.Slot.cap st slot s = ok (.PageTable ptr mapped oldAsid oldVa))
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMPageTableMap len slot
      (.PageTable ptr mapped oldAsid oldVa) blk call don fp buf extra ⦃ _ q _ =>
      ∃ Tb' Te' Lv' Re' bits', S1aR2 st H OS Pt Pp Tb' Hr Te' Kt Lv' Re' bits' hPl.ipa q ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  unfold vspace.decode
  rw [cur_thread_ok, bind_ok]
  cases mapped
  · have old := okinj ((capA_eq s slot).symm.trans cap)
    have al := (h.footprint ptr (h.pageTables slot P.src ptr false oldAsid oldVa old)).1
    obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
    refine WP.spec_mono (vspace.decode_page_table.mapExactEffect hPl h vr P D (canon_pt cap) al a len buf) ?_
    rintro ⟨_, q, _⟩ (eq | ⟨tag, event⟩)
    · change q = s at eq
      subst q
      exact ⟨Tb, Te, Lv, Re, bits, h⟩
    · exact h.ofTableMap P.heap kinds ptKs P.src old event
  · refine WP.spec_mono (vspace.decode_page_table.mapMappedKeeps (st := st) (ar := ar)
      (s := s) (slot := slot) (ptr := ptr) (oldAsid := oldAsid) (oldVa := oldVa) (extra := extra) a len buf) ?_
    rintro ⟨_, q, _⟩ eq
    change q = s at eq
    subst q
    exact ⟨Tb, Te, Lv, Re, bits, h⟩

end Fl4ProofsA64.P1.W7.R.ST
