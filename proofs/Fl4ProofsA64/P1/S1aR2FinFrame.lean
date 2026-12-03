/-
P1 (aarch64): finalising a frame capability leaves R2 over the other slots (A64-S1A gen 41).

The finalisation unmaps the leaf the capability recorded; it does not rewrite the capability. R2 over
the other slots is read off the state in which it is also reset: that write touches only the slot.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Field
import Fl4ProofsA64.P1.S1aR2Zeroed
import Fl4ProofsA64.P1.S1aR2FrameUnmapPost

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub : Set U64} {Lv Re bits : U64 → Nat} {x : U64} {s : S}

/-- Finalising a frame capability: `(Null, Null)`, and R2 over the other slots. -/
theorem S1aFin.frame (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (os : OSOK H.tcbs H.omega H.frame OS) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (high : HvRt st OS s ⊆ Hr)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa s) (kinds : KindA st OS s) (hx : x ∈ OS)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b) (f : vspace.FrameCap)
    (cap : capA st s x = .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
    (fin : Bool) (a : A) :
    objects.finalise_cap st ar s a (.Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr)
      fin false ⦃ r => r.1.1 = .Null ∧ S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.2.1 x ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits hPl.ipa s := M
  have aligned b (hb : PtW Pt b) : Aligned b := vr.al b (Or.inl hb)
  have here : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s) := place.monoHigh high
  rw [fin_cap_eq_obj (by simp)]
  unfold objects.finalise_cap_object
  dsimp only
  refine WP.spec_bind (s1aFrameRemove (f := f) hA hPl a R aligned) ?_
  rintro ⟨mid, a1⟩ ⟨zero, clear⟩
  simp only at zero clear
  have pending : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa mid x := by
    have wf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
    rw [cap] at wf
    have wf' : CapRt.EncWf (.Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64) := by
      cases stage : f.is_ept <;> simp only [stage, CapRt.EncWf] at wf <;>
        exact ⟨wf.1, wf.2.1, by simp, canon0⟩
    have sub : TbO Tb (HvRt st OS s) ∪ Gran Te bits ⊆ Pt :=
      Set.union_subset (tbo_sub.trans here.tables) here.granules
    have keep := TabKeep.ofW vr ((zero.mono sub).w aligned) ptKs
    have inMid : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb mid) Pt := by
      rw [keep.1]; exact vr
    have both := WP.spec_and
      (obj.Slot.set_cap.frameUnmapTail R vr os hx cap ptKs zero clear)
      (obj.Slot.set_cap.exactMap inMid os hx (CapRt.rt_Frame _ _ _ _ _ _ _ _ wf'))
    obtain ⟨q, written⟩ := DPF.spec_tot (P0.obj.Slot.set_cap.p0 st x mid
      (.Frame f.ptr f.size f.rights f.is_device false false 0#u64 0#u64) hS)
    rw [written, WP.spec_ok] at both
    obtain ⟨effect, base, words, reset, other⟩ := both
    have post := S1aR2.ofFrameUnmap R here heap kinds cap effect
    have dropped : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa q x :=
      post.toDelM.drop (by rw [reset]; exact fun h => by cases h)
    refine S1aDelM.keep dropped base.symm (fun b hb => ?_) (fun y hy => Or.inl (other y hy.1 hy.2).symm)
    rw [base] at hb
    exact (words b hb).symm
  split
  · split
    · refine WP.spec_bind (P0.objects.retire_dma_frame.p0 st ar mid a1 f.ptr f.size hS hA) fun a2 _ => ?_
      exact (WP.spec_ok _).2 ⟨rfl, pending⟩
    · exact (WP.spec_ok _).2 ⟨rfl, pending⟩
  · exact (WP.spec_ok _).2 ⟨rfl, pending⟩

end Fl4ProofsA64.P1.W7.R.ST
