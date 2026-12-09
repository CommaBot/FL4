/-
P3 (AArch64, Stage 6 `dev`, D2): **FL4's device creation at the record**: the sharp write frame (slot words of `OS`
only) and the caps' split from A64 P1's `UtEnd`.

* `utRetype_frameDevA`: a non-reset device `untyped::retype` writes slot words of `OS` only (`create_object` is
  pure for a device Untyped / frame; `insert_new_cap` writes slot words, `utInsert_inOSA`).
* `utDevCaps_fromA`: the caps of the end state are, slot by slot, derived from or fresh against those of the start
  state (`CapsFromDevA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.UtRtEndA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The write frame of a non-reset device creation** (module docstring). -/
theorem utRetype_frameDevA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 true aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win true ⦃ r =>
      WritesIn st s1 r.2.1 (InOS OS1) ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨n1, n12, n14⟩ := hdev rfl
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hM := hT.lk
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hs0 : capA st s1 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsn : ∀ j, j < win.val → slot ≠ djA dest off j := fun j hj e => hs0 (by rw [e]; exact C.dn j hj)
  set z := zA nt.val us with hzdef
  have hfit : aligned.val + win.val * 2 ^ z.val ≤ 2 ^ 64 := by omega
  have hwf : ∀ j, j < win.val → CapRt.EncWf (newCapA nt.val (bjA aligned z j) us true) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) C.hus
  have hdn1 : ∀ s', RtSrc st s1 slot p sb true aligned.val (aligned.val + win.val * 2 ^ z.val) s' →
      ∀ j, j < win.val → capA st s' (djA dest off j) = .Null := fun s' h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts C.os C.src
    rw [hc1 _ (C.dO j hj) (fun e => hsn j hj e.symm)]; exact C.dn j hj
  refine WP.spec_mono (untyped.retype.genJK ar a1 C.cap nt us dest off win aligned true C.hn C.hz hfit
    (J := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned z j) us true) s'' i ∧ WritesIn st s1 s'' (InOS OS1))
    (K := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned z j) us true) s'' i ∧ WritesIn st s1 s'' (InOS OS1))
    (fun _ _ s' a' j hj h => ?_) (fun s' h1 s'' i hi h => ?_) (fun s' h1 => ?_)) ?_
  · rw [create_object.pureA ar s' a' nt _ us true C.hn n1 n12 n14, WP.spec_ok]
    exact ⟨rfl, h⟩
  · have hnx : NxA st s'' slot ≠ 0#u64 → NxA st s'' slot ∈ OS1 := (MdbLk.nxG C.os h.1.1 h.1.2.2.1).2
    refine WP.spec_mono (WP.spec_and
      (UtLoopA.step C.os hi h.1 C.dO (hdn1 s' h1) C.dc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (utInsert_inOSA C.os C.src (C.dO i hi) hnx)) ?_
    rintro r ⟨hl, hw⟩
    exact ⟨hl, h.2.trans1 (hw.mono fun _ g => g)⟩
  · obtain ⟨-, -, -, -, -, hW⟩ := h1.facts C.os C.src
    have L0 := h1.lk C.os C.src hM hs0
    have hsG : slot ∈ G.flatten := (hM.members slot).2 ⟨C.src, hs0⟩
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩, hW.mono fun b hb => ?_⟩
    · rw [utPA_zero]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
    have f := C.os.fit slot C.src
    refine ⟨slot, C.src, ?_, ?_⟩ <;> rcases hb with e | e
    · rw [e]
    · rw [e, wv f (by simp)]; simp
    · rw [e]; omega
    · rw [e, wv f (by simp)]; simp
  rintro r ⟨-, s', -, -, hw⟩
  exact hw

end

end

end Fl4ProofsA64.P3
