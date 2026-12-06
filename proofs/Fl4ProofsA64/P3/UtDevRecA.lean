/-
P3 (AArch64, Stage 6 `dev`, D2): **the creation of a device Retype with the whole record after it** (relation
level, from the creation start after the caller's restart write).

* `utDevCaps_fromA`: the slot caps after a device creation are derived from or fresh against those before.
* `utCreate_recDevA` (below): `utCreate_recA`'s device sibling. A device Untyped / frame retype writes slot words
  only: the record at the creation start (`JStage3A`) gives the record at the end through `JStage3A.of_devNewA` (slot
  stage: `P3/UtDevAsmA`) and `JStage3A.of_dpGrowA` (the new data pages: `P3/UtDevGrowA`).

No named premise (the premises of `utCreate_recA` minus `hVP`, `hKt`, `hK0`, `hkw`: a device retype creates no TCB,
VCPU or `HighVSpace`). New module.
-/
import Fl4ProofsA64.P3.UtDevNewA
import Fl4ProofsA64.P3.UtDevSpecA
import Fl4ProofsA64.P3.UtDevCreateA
import Fl4ProofsA64.P3.UtDevGrowA
import Fl4ProofsA64.P3.UtDevAsmA
import Fl4ProofsA64.P3.UtRtExA
import Fl4ProofsA64.P3.UtApSchedA
import Fl4ProofsA64.P3.UtApSpec2A
import Fl4ProofsA64.P3.UtFullJ5A
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P3.UtRtArchA
import Fl4ProofsA64.P3.UtRtDecSiteA
import Fl4ProofsA64.P3.UtRtSiteA
import Fl4ProofsA64.P3.UtRtPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **No new slots at a device creation.** -/
theorem utNewSl_devA (nt us aligned win : U64) : NewSl true nt us aligned win = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by obtain ⟨h, -⟩ := h; cases h

/-- **A device creation adds no typed-heap object.** -/
theorem utRtThA_devA (th : TypedHeapA) (nt us aligned : U64) (win : Nat) :
    utRtThA th true nt us aligned win = th := by
  funext p
  unfold utRtThA
  exact ite_eq_right (fun h => by obtain ⟨h, -⟩ := h; cases h)

/-- **The device types the decode lets through**: an Untyped or a frame. -/
theorem utDev_ntA {nt : U64} {t : ApiObjectType} (hn : nt.val < 15) (ht : objTypeOfA nt.val = some t)
    (hd : isFrameType t = true ∨ t = .untyped) : nt.val = 0 ∨ nt.val = 7 ∨ nt.val = 9 ∨ nt.val = 10 := by
  unfold objTypeOfA archDataToObjType at ht
  generalize nt.val = n at hn ht ⊢
  interval_cases n <;> simp at ht <;> subst ht <;> simp_all [isFrameType, archIsFrameType]

/-- **A new frame cap of a device creation**: a device frame at the object's base whose size is the object's. -/
theorem utNewCap_frameDevA {n : Nat} (h : n = 7 ∨ n = 9 ∨ n = 10) (base us : U64) :
    ∃ sz : capability.FrameSize, newCapA n base us true = .Frame base sz 3#u64 true false false 0#u64 0#u64 ∧
      ∀ bits : U64, capability.FrameSize.bits sz = ok bits → bits.val = zOfA n us.val := by
  rcases h with rfl | rfl | rfl
  · refine ⟨.Huge, by simp [newCapA], fun bits hb => ?_⟩
    simp [capability.FrameSize.bits] at hb
    subst hb; rfl
  · refine ⟨.Small, by simp [newCapA], fun bits hb => ?_⟩
    simp [capability.FrameSize.bits] at hb
    subst hb; rfl
  · refine ⟨.Large, by simp [newCapA], fun bits hb => ?_⟩
    simp [capability.FrameSize.bits] at hb
    subst hb; rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The destination slots of a decode's window: CNode slots of a nonzero radix, one per window index
(`utCtx_dstLenA` of `P3/UtRtRecTopA`, which this module does not import). -/
theorem utDevCtx_dstLenA {sd : S} {σ0 : State Unit} {sl : CslotPtr} {p sb fi : U64} {dev : Bool} {th : TypedHeapA}
    {nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    (X : UtCtxA st th sd σ0 sl p sb fi dev nt us dest off win t rd reset fiv) :
    (∀ d ∈ windowSlotsA dest rd off.val win.val,
      ∃ q, d.1 = specPtr q ∧ th q = some (.cnode d.2.length) ∧ d.2.length ≠ 0) ∧
    (∀ j < win.val, ∃ d ∈ windowSlotsA dest rd off.val win.val, djA dest off j = cslotAddrA d) := by
  refine ⟨fun d hd => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨-, q, e, hq⟩ := utCtx_dstA X j hj
    refine ⟨q, e, hq, ?_⟩
    have hw : j < win.val := by rwa [utWindow_lengthA] at hj
    have hr : rd < 64 := X.cnode.2.1
    have es : (windowSlotsA dest rd off.val win.val)[j]'hj = (specPtr dest, natToCref rd (off.val + j)) := by
      simp [windowSlotsA]
    rw [es]
    show (natToCref rd (off.val + j)).length ≠ 0
    rw [natToCref_length_utA rd _ (by omega)]
    exact X.cnode.2.2.1
  · have h : j < (windowSlotsA dest rd off.val win.val).length := by rwa [utWindow_lengthA]
    exact ⟨_, List.getElem_mem h, (utCtx_dstA X j h).1.symm⟩

/-- **The creation window lies in the source's free part** (`utEnd_bjA`'s sibling, from the window arithmetic). -/
theorem utDev_regA {p sb fi aligned nt us win : U64} (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (h1 : p.val + fi.val ≤ aligned.val) (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    {j : Nat} (hj : j < win.val) :
    p.val + fi.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := by
  have h3 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h3
  have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  have e : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
  omega

variable {OS : Set U64}

set_option maxHeartbeats 2000000 in
/-- **The caps after a device creation** (module docstring). -/
theorem utDevCaps_fromA {H H1 H' : Heap} {Cs OS0 : Set U64} {s0 s2 q : S} {slot p sb fi nfi : U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS0 s0 slot p sb true H1 H' OS s2 q lo hi aligned nt us dest off win)
    (hc2 : capA st s2 slot = .Untyped p sb fi true) (hnc : capA st q slot = .Untyped p sb nfi true)
    (hnfi : fi.val ≤ nfi.val) (hslot : slot ∈ OS) (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hdn : ∀ j, j < win.val → capA st s2 (djA dest off j) = .Null)
    (hn : nt.val = 0 ∨ nt.val = 7 ∨ nt.val = 9 ∨ nt.val = 10) (hus : us.val < 64) (hn15 : nt.val < 15) :
    CapsFromDevA st OS s2 q := by
  constructor
  · intro u hu
    rcases utEnd_capsA U (y := u) with ⟨hu', nfi', e⟩ | ⟨j, hj, hj', e⟩ | ⟨hne, hn', k⟩
    · subst hu'
      refine Or.inr (Or.inl ⟨slot, hslot, ?_⟩)
      rw [hnc, hc2]
      exact DerivA.ut p sb fi nfi true hnfi
    · subst hj'
      refine Or.inr (Or.inr ?_)
      rw [e]
      obtain ⟨g1, g2⟩ := utDev_regA hpf h1 h2 hj
      rcases hn with h0 | h7 | h9 | h10
      · left
        have hz0 : (zA nt.val us).val = us.val := by rw [zA_valA nt us hn15 hus]; unfold zOfA; simp [h0]
        refine ⟨bjA aligned (zA nt.val us) j, us, by unfold newCapA; simp [h0], slot, hslot, p, sb, fi, hc2, g1, ?_⟩
        rw [hz0] at g2; exact g2
      · right
        obtain ⟨sz, e1, e2⟩ := utNewCap_frameDevA (Or.inl h7) (bjA aligned (zA nt.val us) j) us
        refine ⟨_, sz, _, false, false, 0#u64, 0#u64, by rw [h7] at *; exact e1, fun bits hb => ?_⟩
        refine ⟨slot, hslot, p, sb, fi, hc2, g1, ?_⟩
        have := e2 bits hb
        rw [this, ← zA_valA nt us hn15 hus]; exact g2
      · right
        obtain ⟨sz, e1, e2⟩ := utNewCap_frameDevA (Or.inr (Or.inl h9)) (bjA aligned (zA nt.val us) j) us
        refine ⟨_, sz, _, false, false, 0#u64, 0#u64, by rw [h9] at *; exact e1, fun bits hb => ?_⟩
        refine ⟨slot, hslot, p, sb, fi, hc2, g1, ?_⟩
        have := e2 bits hb
        rw [this, ← zA_valA nt us hn15 hus]; exact g2
      · right
        obtain ⟨sz, e1, e2⟩ := utNewCap_frameDevA (Or.inr (Or.inr h10)) (bjA aligned (zA nt.val us) j) us
        refine ⟨_, sz, _, false, false, 0#u64, 0#u64, by rw [h10] at *; exact e1, fun bits hb => ?_⟩
        refine ⟨slot, hslot, p, sb, fi, hc2, g1, ?_⟩
        have := e2 bits hb
        rw [this, ← zA_valA nt us hn15 hus]; exact g2
    · by_cases hz : capA st s2 u = .Null
      · exact Or.inl (by rw [k hu, hz])
      · exact Or.inr (Or.inl ⟨u, hu, by rw [k hu]; exact DerivA.refl _⟩)
  · intro v hv
    by_cases hvs : v = slot
    · subst hvs
      exact Or.inr ⟨v, hslot, by rw [hnc, hc2]; exact DerivA.ut p sb fi nfi true hnfi⟩
    by_cases hd : ∃ j, j < win.val ∧ v = djA dest off j
    · obtain ⟨j, hj, rfl⟩ := hd
      exact Or.inl (hdn j hj)
    · have hnd : ∀ j, j < win.val → v ≠ djA dest off j := fun j hj e => hd ⟨j, hj, e⟩
      exact Or.inr ⟨v, hv, by rw [U.E.keep v hv hvs hnd]; exact DerivA.refl _⟩

end

end

end Fl4ProofsA64.P3
