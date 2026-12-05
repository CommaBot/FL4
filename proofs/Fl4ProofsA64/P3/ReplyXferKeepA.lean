/-
P3 (AArch64): the words a reply removal leaves alone.

From the footprint `ReplyFootW` of `reply_remove_footA` (and the MCS footprint of the refill
test), every CNode and TCB slot word and the TCB words the IPC-buffer lookup reads are unchanged.
The one exception is the 5,376 IRQ-node slots, which lie inside the scheduler write block.

[J] `IrqSlotsKeepA` (TEMPORARY, ruled 17:49Z): the removal leaves every word of
`[ksb + IRQ_NODE, ksb + IRQ_NODE + 5376*32)` unchanged. It is a concrete fact of the
scheduler leaves (they write the cores' node words `>= ksb + 223488`, the TCB/SC words and
`CUR_DOMAIN..WORK_UNITS <= ksb + 48`; `fl4-core/src/layout.rs:137-170`). It must be discharged
as a concrete lemma at the Stage-3 merge and must not survive as a top-level premise.
-/
import Fl4ProofsA64.P3.ReplyRemoveAllFootA
import Fl4ProofsA64.P3.ReplyUnblockFrameA
import Fl4ProofsA64.P3.BufNativeFrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- [J] (temporary) The step leaves the IRQ-node slot region unchanged. -/
def IrqSlotsKeepA (s s1 : S) : Prop :=
  ∀ b : U64, Aligned b → (L.ksb s).val + 43232 ≤ b.val → b.val < (L.ksb s).val + 215264 →
    L.mem s1 b = L.mem s b

/-- A word inside a placed CNode or TCB object that is not an IRQ node is off the footprint. -/
theorem objWordOffW {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {q b : U64} {k : ObjKindA} (hk : Z.th q = some k) (hko : ∀ n, k ≠ .other n)
    (hlo : q.val ≤ b.val) (hhi : b.val < q.val + k.size)
    (hoffk : k = .tcb → ∀ K : Nat, (K = 3464 ∨ K = 3480 ∨ K = 3488 ∨ K = 3592) → b.val - q.val ≠ K)
    (hE : ¬ EWrite Z.T E R Bf b) (hnI : ¬ IrqNodeA (L.ksb s) q) :
    ¬ ReplyFootW (st := st) Z m σ s E R Bf b := by
  have hK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
    have h := H.place.ks q k hk hnI
    omega
  have hS : ¬ ScFootA Z.C m σ b := by
    intro h
    have hd := H.scp.th_out h hk
    omega
  have hT : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 →
      (K.val = 3464 ∨ K.val = 3480 ∨ K.val = 3488 ∨ K.val = 3592) → b ≠ wa u K := by
    intro u hu K hKl hKc e
    have hv := Notif.tfield_val (H.core.tcbs u hu) hKl
    have hty := (H.thT u).2 hu
    have ev := congrArg UScalar.val e
    rw [hv] at ev
    by_cases huq : u = q
    · subst huq
      rw [hk] at hty
      cases hty
      exact hoffk rfl K.val hKc (by omega)
    · have h := H.place.apart q u k .tcb hk hty (Ne.symm huq)
      have h' : q.val + k.size ≤ u.val ∨ u.val + 4096 ≤ q.val := h
      omega
  rintro (h | h | ⟨r', hr', h | h⟩)
  · exact hE h
  · exact (not_mwrA (st := st) (Z := Z) (m := m) (σ := σ) (s := s) hS
      (fun u hu => ⟨hT u hu 3464#u64 (by decide) (by decide), hT u hu 3480#u64 (by decide) (by decide),
        hT u hu 3488#u64 (by decide) (by decide), hT u hu 3592#u64 (by decide) (by decide)⟩) hK) h
  · obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr'
    have hthr := P.reply r' hr'
    have hne : q ≠ r' := by
      intro e
      subst e
      rw [hk] at hthr
      exact hko 32 (Option.some.inj hthr)
    have ap := H.place.apart q r' k (.other 32) hk hthr hne
    have ap' : q.val + k.size ≤ r'.val ∨ r'.val + 32 ≤ q.val := ap
    have ev := congrArg UScalar.val h
    rw [nv] at ev
    omega
  · obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr'
    have hthr := P.reply r' hr'
    have hne : q ≠ r' := by
      intro e
      subst e
      rw [hk] at hthr
      exact hko 32 (Option.some.inj hthr)
    have ap := H.place.apart q r' k (.other 32) hk hthr hne
    have ap' : q.val + k.size ≤ r'.val ∨ r'.val + 32 ≤ q.val := ap
    have ev := congrArg UScalar.val h
    rw [pv] at ev
    omega

/-- Every slot word the transfer's relations read is unchanged by the removal. -/
theorem slotWordsKeepA {s s1 : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (w : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) (hirq : IrqSlotsKeepA (st := st) s s1) :
    ∀ y, IsSlotA Z.th y → L.mem s1 y = L.mem s y ∧ L.mem s1 (wa y 8#u64) = L.mem s (wa y 8#u64) := by
  intro y hy0
  have hal := IsSlotA.al32 H.place hy0
  have hyA : Aligned y := by unfold Aligned; omega
  have hy8A : Aligned (wa y 8#u64) := wa_al hyA (by simp)
  have hE := hoff y hy0
  have hfit := H.ksFit
  -- the object of the slot
  have obj : ∃ (q : U64) (k : ObjKindA) (j : Nat), Z.th q = some k ∧ (∀ n, k ≠ .other n) ∧ 32 * (j + 1) ≤ k.size ∧
      y.val = q.val + 32 * j ∧ (k = .tcb → j < tcbSlotsA) := by
    rcases hy0 with ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of H.place hr (j := i) (by rw [cnode_size]; omega)
      rw [hr] at hk
      cases hk
      refine ⟨p, .cnode r, i, hr, ?_, hs, hv, ?_⟩
      · intro n h; cases h
      · intro h; cases h
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV H.place ht hi
      rw [ht] at hk
      cases hk
      refine ⟨p, .tcb, i, ht, ?_, hs, hv, fun _ => hi⟩
      intro n h; cases h
  obtain ⟨q, k, j, hk, hko, hs, hv, hj⟩ := obj
  have hf := H.place.fit q k hk
  have hy8v : (wa y 8#u64).val = y.val + 8 := by
    rw [wa_valm]
    have : (8#u64 : U64).val = 8 := by decide
    omega
  have key (b : U64) (hbA : Aligned b) (d : Nat) (hd : d = 0 ∨ d = 8) (hbv : b.val = y.val + d)
      (hEb : ¬ EWrite Z.T E R Bf b) : L.mem s1 b = L.mem s b := by
    by_cases hirqObj : IrqNodeA (L.ksb s) q
    · obtain ⟨ii, hii, hq⟩ := hirqObj
      have hqv : q.val = (L.ksb s).val + 43232 + 32 * ii.val := by
        rw [hq]
        exact irqSlotA_val hfit hii
      have hsz : k.size = 32 := by
        have := H.place.irq ii hii
        rw [← hq, hk] at this
        cases Option.some.inj this
        rfl
      apply hirq b hbA <;> omega
    · refine w.mem_eq hbA (objWordOffW H PE P hk hko (by omega) (by omega) ?_ hEb hirqObj)
      intro ht K hK
      have := hj ht
      unfold tcbSlotsA at this
      rcases hd with rfl | rfl <;> rcases hK with rfl | rfl | rfl | rfl <;> omega
  exact ⟨key y hyA 0 (Or.inl rfl) (by omega) hE.1, key _ hy8A 8 (Or.inr rfl) hy8v hE.2⟩

end Store
end
end Fl4ProofsA64.P3.Endp
