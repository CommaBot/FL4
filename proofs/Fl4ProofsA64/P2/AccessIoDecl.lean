-- GENERATED from Fl4Proofs/P2/AccessIoDecl.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.dec_alt` of the I/O port path (line p2io)

* `io_alt_not_acc`: a run that declines at the entry `s` is not accepted at any
  alternative state;
* `ioTail_dec`, `handle_dec`: a declined run on another store instance with the same reads
  and prefix writes;
* `io_dec_guard` (writes `IoDS` only), `io_dec_mguard` (every write `StepOK`);
* `io_dec_alt`: **`PathObl.dec_alt`**.

Premises: those of `IoPre`; `RegionOK`, `IoLayA` [J].

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoAlt
import Fl4ProofsA64.P2.AccessIoOwn  -- a64: `IoPre` (x86_64 via AccessIoAlt)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region tcbOwner TcbSlot NullOrFrame slotOwner RegionOK
  GateField TimerField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}

/-- At an alternative state, a slot's CNode or I/O port cap was there at `s`. -/
theorem slot_back (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {sl : U64} (hsl : sl ∈ K.slots) {c : capability.Cap} (hc : obj.Slot.cap st sl s' = ok c)
    (h : (∃ p' r' gs' g', c = .CNode p' r' gs' g') ∨ ∃ f l z, c = .IoPort f l z) :
    obj.Slot.cap st sl s = ok c := by
  have hn' := cap_not_nof hc h
  have h8 := P.lay.slot8 sl hsl
  have hf := P.lay.slotf sl hsl  -- a64: `VmLayA` splits x86_64 `slot8`
  have hr : region K sl = .slot sl := P.lay.slotw sl hsl sl ⟨le_refl _, by omega⟩
  have hg : TcbSlot K sl ∨ ¬ NullOrFrame (L.mem s sl) := by
    by_cases hT : TcbSlot K sl
    · exact Or.inl hT
    refine Or.inr fun hn => ?_
    by_cases hR : IoRS (st := st) K Locks s sl
    · rw [Al.read sl hR] at hn'; exact hn' hn
    · have hk : OwnMap.ko K m0 sl = .gate := by
        unfold OwnMap.ko; simp only [hr]; rw [if_pos ⟨rfl, hT⟩]
      have hu : sl ∉ K.user := P.region_kernel (Or.inl (by rw [hr]; simp))
      have e := Al.clsEq sl hR hu (Or.inl hk)
      unfold OwnMap.cls at e
      simp only [hr] at e
      rw [if_neg (fun h => hn' h.2.2), if_pos ⟨rfl, hT, hn⟩] at e
      exact hn' (by rw [e]; left; rfl)
  obtain ⟨r0, r8⟩ := P.slot (Locks := Locks) hsl hg
  unfold obj.Slot.cap at hc ⊢
  rw [L.read_pair_eq] at hc ⊢
  rw [Al.read _ r0, Al.read _ r8] at hc
  exact hc

/-- The three prefix words are no slot words. -/
theorem prefix_slot (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {sl b : U64} (hsl : sl ∈ K.slots) (hb : InW sl 32 b) :
    b ≠ regA (L.curW s) layout.reg.FAULT_IP ∧ b ≠ ctA (L := L) s ∧ b ≠ cnA (L := L) s := by
  have hr := P.lay.slotw sl hsl b hb
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk, e⟩ := regA_eq P.tA (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hf : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]  -- a64: 17->34
    have h2 := P.lay.tcbw _ (P.hT _ P.cT) k (by omega) (by omega)
    unfold fld at h2
    rw [← e, hr] at h2; cases h2
  · rintro rfl
    rw [P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME]))] at hr; cases hr
  · rintro rfl
    rw [P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED]))] at hr; cases hr

-- a64: not ported cap_wr

-- a64: not ported io_alt_not_acc

end

end Fl4ProofsA64.P2.PathObl
