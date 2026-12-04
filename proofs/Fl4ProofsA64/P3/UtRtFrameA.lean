/-
P3 (aarch64, A64-P3 Untyped W5): **a sharp write frame of FL4's creation**.

A64 P1's frame of a creation (`RFw`) allows every cap-slot-eligible word, which covers old page tables, pools and IPC
buffers. The creation writes less: slot words of `OS` (the untyped's free index and `insert_new_cap`'s links), the new
window (TCB, VCPU and HighVSpace objects), the debug-list head and an old TCB's debug link.

* `utInsert_inOSA`: `insert_new_cap` writes slot words of `OS` only (P1's `capwG` at the slot words).
* **`utRetype_frameA`**: the frame of a non-reset RAM `untyped::retype`.

Hypotheses: A64 P1's creation start `CrtP` and the tree. No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtDecSiteA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {T Ω Sg OS : Set U64}

/-- The slot set read as a typed heap whose only words are the slots'. -/
theorem utOSOK_inOSA (hO : OSOK T Ω Sg OS) : OSOK ∅ {b | InOS OS b} ∅ OS := by
  refine ⟨fun x hx => ⟨(hO.slot x hx).1, fun o ho _ => Or.inr ⟨?_, id⟩⟩, hO.fit, hO.disj, hO.nz⟩
  have hv : (wa x o).val = x.val + o.val := wv (hO.fit x hx) ho
  exact ⟨x, hx, by omega, by omega⟩

/-- **`insert_new_cap` writes slot words of `OS` only.** -/
theorem utInsert_inOSA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.insert_new_cap st s src dest nc ⦃ s' => WritesIn st s s' (InOS OS) ⦄ := by
  refine WP.spec_mono (cdt.insert_new_cap.capwG (utOSOK_inOSA hO) hsrc hd hnN) fun _ w => w.mono fun b hb => ?_
  rcases hb with ⟨t, ht, -⟩ | ⟨h, -⟩
  · exact ht.elim
  · exact h

/-- The words a RAM creation may write. -/
def UtCrtWA (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s0 : S) (nt base z : U64)
    (len : Nat) (b : U64) : Prop :=
  InOS OS b ∨ (WKA nt ∧ base.val ≤ b.val ∧ b.val < base.val + len * 2 ^ z.val) ∨ b = nwA st s0 ∨
    ∃ t, H t = some .tcb ∧ b = dpA t

set_option maxHeartbeats 2000000 in
/-- **The write frame of a non-reset RAM creation** (module docstring). -/
theorem utRetype_frameA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      WritesIn st s1 r.2.1 (UtCrtWA st H1 OS1 s1 nt aligned (zA nt.val us) win.val) ⦄ := by
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hM := hT.lk
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hsb : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (capA_ut_b C.cap)
  have hs0 : capA st s1 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsn : ∀ j, j < win.val → slot ≠ djA dest off j := fun j hj e => hs0 (by rw [e]; exact C.dn j hj)
  set z := zA nt.val us with hzdef
  have hfit : aligned.val + win.val * 2 ^ z.val ≤ 2 ^ 64 := by omega
  have hwf : ∀ j, j < win.val → CapRt.EncWf (newCapA nt.val (bjA aligned z j) us false) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) C.hus
  have hdn1 : ∀ s', RtSrc st s1 slot p sb false aligned.val (aligned.val + win.val * 2 ^ z.val) s' →
      ∀ j, j < win.val → capA st s' (djA dest off j) = .Null := fun s' h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts C.os C.src
    rw [hc1 _ (C.dO j hj) (fun e => hsn j hj e.symm)]; exact C.dn j hj
  refine WP.spec_mono (untyped.retype.genJK ar a1 C.cap nt us dest off win aligned false C.hn C.hz hfit
    (J := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned z j) us false) s'' i ∧
      ZTc st H1 s1 aligned z win.val s'' i ∧ WritesIn st s1 s'' (UtCrtWA st H1 OS1 s1 nt aligned z win.val))
    (K := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned z j) us false) s'' i ∧
      ZTc st H1 s1 aligned z win.val s'' (i + 1) ∧ WritesIn st s1 s'' (UtCrtWA st H1 OS1 s1 nt aligned z win.val))
    (fun _ _ s' a' j hj h => ?_) (fun s' h1 s'' i hi h => ?_) (fun s' h1 => ?_)) ?_
  · -- one object
    refine WP.spec_mono (WP.spec_and
      (create_object.hCOZ hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn (fun h => by cases h) hal hA0
        hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj h.2.1)
      (create_object.frZ hA C.heap (s0 := s1) (p := p) (sb := sb) (fi := fi1) nt us win aligned false C.hn hal hA0
        hAw hpf hnA (hnF slot C.src p sb fi1 C.cap) s' a' j hj h.2.1)) ?_
    rintro r ⟨⟨hc, hk, hz⟩, hw⟩
    refine ⟨hc, h.1.keep C.os (fun l hl => C.dO l (by omega)) hk, hz, h.2.2.trans1 (hw.mono fun b hb => ?_)⟩
    rcases hb with ⟨w, g1, g2⟩ | g | g
    · have h1 := Nat.mul_le_mul_right (2 ^ z.val) (show j + 1 ≤ win.val from hj)
      refine Or.inr (Or.inl ⟨w, g1, lt_of_lt_of_le g2 (Nat.add_le_add_left ?_ _)⟩)
      exact h1
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr g))
  · -- one insert
    have hnx : NxA st s'' slot ≠ 0#u64 → NxA st s'' slot ∈ OS1 := (MdbLk.nxG C.os h.1.1 h.1.2.2.1).2
    refine WP.spec_mono (WP.spec_and
      (UtLoopA.step C.os hi h.1 C.dO (hdn1 s' h1) C.dc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (WP.spec_and
        (cdt.insert_new_cap.zqW (Zq := fun s j => ZTc st H1 s1 aligned z win.val s j) C.os
          (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
          (C.dO i hi) (MdbLk.nxG C.os h.1.1 h.1.2.2.1) h.2.1)
        (utInsert_inOSA C.os C.src (C.dO i hi) hnx))) ?_
    rintro r ⟨hl, hz, hw⟩
    exact ⟨hl, hz, h.2.2.trans1 (hw.mono fun _ g => Or.inl g)⟩
  · -- the source rewritten
    obtain ⟨-, -, -, -, -, hW⟩ := h1.facts C.os C.src
    have L0 := h1.lk C.os C.src hM hs0
    have hsG : slot ∈ G.flatten := (hM.members slot).2 ⟨C.src, hs0⟩
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd hW, hW.mono fun b hb => ?_⟩
    · rw [utPA_zero]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
    have f := C.os.fit slot C.src
    refine Or.inl ⟨slot, C.src, ?_, ?_⟩ <;> rcases hb with e | e
    · rw [e]
    · rw [e, wv f (by simp)]; simp
    · rw [e]; omega
    · rw [e, wv f (by simp)]; simp
  rintro r ⟨-, s', -, -, -, hw⟩
  exact hw

end

end

end Fl4ProofsA64.P3
