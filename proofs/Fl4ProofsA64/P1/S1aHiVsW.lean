/-
P1 (aarch64, A64-S1A gen 41): the concrete VSpace writes preserve the reserved HighVSpace root word.
The typing and placement are the same witness used by the S1A deletion arms.
-/
import Fl4ProofsA64.P1.S1aHiDel
import Fl4ProofsA64.P1.MdbEptMapQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Pt Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s s' : S} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

theorem HiDelTy.word (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s) {R : U64} (hR : R ∈ Hr) :
    VsR (L.ksb s) Pt (wa R 4088#u64) :=
  hr_vsr W.tables W.high hR

theorem HiDelTy.aligned (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) {R : U64} (hR : R ∈ Hr) :
    Aligned (wa R 4088#u64) :=
  I.del.vr.al _ (W.word hR)

theorem HiDelTy.keepWord (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (h : VsKeep st (L.ksb s) Pt s s') : HrW st Hr s s' :=
  fun _ hR => h _ (W.word hR)

theorem HiDelTy.keepWrite (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) {q q' : S} {F : U64 → Prop}
    (h : WritesIn st q q' F) (off : ∀ R ∈ Hr, ¬ F (wa R 4088#u64)) : HrW st Hr q q' :=
  fun R hR => h.mem_eq (W.aligned I hR) (off R hR)

theorem HiDelTy.keepWr0 (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) {q q' : S}
    (h : Wr0 st (TbO Tb Hr ∪ Gran Te bits) q q') : HrW st Hr q q' :=
  W.keepWrite I (h.w fun _ hb => I.del.vr.al _ (Or.inl (ptw_mono
    (Set.union_subset (tbo_sub.trans W.tables) W.granules) hb)))
    fun R hR hb => s2_ne W.high W.stage2 hb R hR rfl

theorem HiDelTy.keepSlot (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) {q : S} {slot : U64} (hx : slot ∈ OS) (c : capability.Cap) :
    obj.Slot.set_cap st slot q c ⦃ q' => HrW st Hr q q' ⦄ :=
  WP.spec_mono (obj.Slot.set_cap.capw (st := st) (s := q) (c := c) ((OSOK.inOS I.del.os).slot slot hx))
    fun _ h => W.keepWrite I h (by
      rintro R hR (⟨t, ht, -⟩ | ⟨hb, -⟩)
      · exact Set.notMem_empty _ ht
      · exact I.del.vr.os _ (W.word hR) hb)

theorem HiDelTy.keepStage1Leaf (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    {p o : U64} (hp : p ∈ Tb) (ho : o.val < 4096) (h8 : o.val % 8 = 0) (hl : 0 < Lv p) :
    ∀ R ∈ Hr, wa p o ≠ wa R 4088#u64 :=
  W.high.tbo ⟨p, ⟨hp, fun hR => (Nat.ne_of_gt hl) (W.high.lv p hR)⟩, o, ho, h8, rfl⟩

theorem HiDelTy.keepInvalid (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits n s)
    {b : U64} (h : L.mem s b &&& 1#u64 = 0#u64) : ∀ R ∈ Hr, b ≠ wa R 4088#u64 := by
  intro R hR e
  rw [e] at h
  have hh := congrArg (fun x : U64 => x &&& 1#u64) (W.ty.2.hi R hR)
  have ht : (L.mem s (wa R 4088#u64) &&& 3#u64) &&& 1#u64 =
      L.mem s (wa R 4088#u64) &&& 1#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, Nat.and_assoc]
    have eq : (3#u64 : U64).val &&& (1#u64 : U64).val = (1#u64 : U64).val := rfl
    rw [eq]
  rw [ht, h] at hh
  exact (by decide : (0#u64 : U64) ≠ 3#u64 &&& 1#u64) hh

end Fl4ProofsA64.P1.W7.R.ST
