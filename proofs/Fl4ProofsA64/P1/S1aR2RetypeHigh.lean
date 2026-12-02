/-
P1 (aarch64): every HighVSpace root that Retype creates is initialized at the decode's end.
Named premises: none. KTab is the existing architecture premise.
-/
import Fl4ProofsA64.P1.S1aR2RootInit
import Fl4ProofsA64.P1.S1aHiRetype

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {A : Type _} {ar : machine.Arch A} {Kt : Set U64} {KLv : U64 → Nat}
  {OS Cs Rp Nt Sg : Set U64} {ia ie : Nat}

/-- A slot of `O` that was null and now holds a HighVSpace cap names an initialized root. -/
def S1aNewHigh (st : machine.Store S) [L : LawfulStore st] (Kt O : Set U64) (s s' : S) : Prop :=
  ∀ x ∈ O, capA st s x = .Null → ∀ q m asid, capA st s' x = .HighVSpace q m asid → S1aHighInit st Kt s' q

/-- A RAM creation initializes every HighVSpace root it names. -/
theorem untyped.retype.newHighInit (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv)
    {H1 : Heap} {OS1 : Set U64} {s : S} {slot p sb fi base nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s slot p sb fi false base nt us dest off win) (positive : 0 < base.val)
    (full : base.val % 2 ^ (zA nt.val us).val = 0) (a : A) :
    untyped.retype st ar s a slot false base nt us dest off win false ⦃ r =>
      S1aNewHigh st Kt OS1 s r.2.1 ⦄ := by
  have finish {q : S} (E : CrtE st H1 Sg OS1 s q slot p sb false base nt us dest off win)
      (batch : nt.val = 14 → S1aHighBatch st Kt q base (zA nt.val us) win.val) :
      S1aNewHigh st Kt OS1 s q := by
    intro x hx empty t m asid cap
    have other : x ≠ slot := by
      rintro rfl
      rw [C.cap] at empty
      cases empty
    by_cases new : ∃ j, j < win.val ∧ x = djA dest off j
    · obtain ⟨j, hj, rfl⟩ := new
      rw [E.new j hj] at cap
      obtain ⟨high, rfl⟩ := newCapA_hv C.hn cap
      exact batch high j hj
    · rw [E.keep x hx other (fun j hj eq => new ⟨j, hj, eq⟩), empty] at cap
      cases cap
  by_cases high : nt.val = 14
  · exact WP.spec_mono (WP.spec_and (untyped.retype.liveR hA C positive a)
      (untyped.retype.highRootSlots hA K C high full a)) fun _ ⟨⟨E, _⟩, batch⟩ => finish E fun _ => batch
  · exact WP.spec_mono (untyped.retype.liveR hA C positive a) fun _ ⟨E, _⟩ => finish E fun h => (high h).elim

set_option maxHeartbeats 4000000 in
/-- At the decode's end each newly named HighVSpace root is initialized. A RAM reset drops the
slots of its region, so the claim is about slots outside it. -/
theorem untyped.decode.newHighInit (hA : P0.ArchTotal ar) (K : KTab ar Kt KLv) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ x ∈ OS, capA st s x = .Null →
        (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
        ∀ q m asid, capA st s' x = .HighVSpace q m asid → S1aHighInit st Kt s' q ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  let Goal : S → Prop := fun s' => ∀ x ∈ OS, capA st s x = .Null →
    (cdt.ensure_no_children st s slot = ok (.Ok ()) → x.val + 32 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ x.val) →
    ∀ t m asid, capA st s' x = .HighVSpace t m asid → S1aHighInit st Kt s' t
  have decoded : untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ => Goal s' ⦄ := by
    refine untyped.decode.decG (P := fun _ s' => Goal s') hA a lbl len slot buf p sb fi dev ?_
      (fun h => (mask.noShare h).elim) ?_
    · intro _ x _ empty _ t m asid held
      rw [empty] at held
      cases held
    intro s2 reset aligned nt us dest off win e args
    have keep := (restart_frame (OS := OS) R.os q e).1
    have arith := UtArgs.arithA R.ty R.ext R.cap R.utv args
    have full := (UtArgs.zalA R.ty R.ext R.cap R.utv args).1
    have positive (hd : dev = false) : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi (hd ▸ R.cap)) (CrtA.of_args R args).pa
    have device (hd : dev = true) {s1 s' : S} {OS1 : Set U64} {H1 : Heap}
        (E : CrtE st H1 H.frame OS1 s1 s' slot p sb true aligned nt us dest off win)
        {x : U64} (hx : x ∈ OS1) (other : x ≠ slot) (empty : capA st s1 x = .Null)
        {t asid : U64} {m : Bool} (held : capA st s' x = .HighVSpace t m asid) : False := by
      by_cases new : ∃ j, j < win.val ∧ x = djA dest off j
      · obtain ⟨j, hj, rfl⟩ := new
        rw [E.new j hj] at held
        exact (arith.1 hd).2.2 (newCapA_hv (CrtA.of_args R args).hn held).1
      · rw [E.keep x hx other (fun j hj eq => new ⟨j, hj, eq⟩), empty] at held
        cases held
    have source {x : U64} (empty : capA st s x = .Null) : x ≠ slot := by
      rintro rfl
      rw [R.cap] at empty
      cases empty
    cases reset
    · have C := CrtP.of0 R e args
      cases dev
      · refine WP.spec_mono (untyped.retype.newHighInit hA K C (positive rfl) full a) ?_
        intro _ new x hx empty _
        exact new x hx ((keep.capA hx).trans empty)
      · refine WP.spec_mono (untyped.retype.liveD C a) fun _ ⟨E, _⟩ x hx empty _ t m asid held => ?_
        exact (device rfl E hx (source empty) ((keep.capA hx).trans empty) held).elim
    have childless : cdt.ensure_no_children st s slot = ok (.Ok ()) := by
      have resetArgs := args
      obtain ⟨_, _, _, _, _, _, _, _, _, _, resetEq, _⟩ := resetArgs
      obtain ⟨v, nc⟩ := resetEq.1 rfl
      cases v
      exact nc
    cases dev
    · refine WP.spec_mono (untyped.retype.stZFCRUG hA R e a args
        (fun _ O s' => O = OffR p.val (p.val + 2 ^ sb.val) OS ∧ S1aNewHigh st Kt O s s') ?_ ?_) ?_
      · intro s1 _ _ _ same
        refine ⟨rfl, fun x hx empty t m asid held => ?_⟩
        rw [same x hx (source empty), empty] at held
        cases held
      · intro s1 a1 _ same C H' _ _ _ _
        refine WP.spec_mono (untyped.retype.newHighInit hA K C (positive rfl) full a1) ?_
        intro _ new
        exact ⟨rfl, fun x hx empty => new x hx ((same x hx (source empty)).trans empty)⟩
      · rintro _ ⟨_, _, _, _, _, _, rfl, new⟩ x hx empty off
        exact new x ⟨hx, off childless⟩ empty
    · refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a args
        (fun _ O s' => O = OS ∧ S1aNewHigh st Kt O s s') ?_) ?_
      · intro s1 a1 _ same C H' _ _ _ _
        refine WP.spec_mono (untyped.retype.liveD C a1) fun _ ⟨E, _⟩ => ⟨rfl, fun x hx empty t m asid held => ?_⟩
        exact (device rfl E hx (source empty) ((same x hx (source empty)).trans empty) held).elim
      · rintro _ ⟨_, _, _, _, _, _, rfl, new⟩ x hx empty _
        exact new x hx empty
  exact WP.spec_mono decoded fun _ h => h

end Fl4ProofsA64.P1.W7.R.ST
