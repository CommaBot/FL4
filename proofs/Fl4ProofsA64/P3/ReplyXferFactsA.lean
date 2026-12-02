/-
P3 (AArch64): the transfer facts after a reply removal.

`replyXferFactsA` derives the typed-heap, slot, IPC-buffer and native-frame facts that
`do_ipc_transfer_anyA` needs at the post-removal state from the pre-state facts, the concrete
footprint `ReplyFootW` and the spec frame `RemKeepA`. The IRQ-node region is carried by the
temporary [J] `IrqSlotsKeepA` of `ReplyXferKeepA`.
-/
import Fl4ProofsA64.P3.ReplyXferKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The words the IPC-buffer lookup reads are unchanged by the removal. -/
theorem ibKeepA {s s1 : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (w : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) {t : U64} (ht : t ∈ Z.T) :
    IbSame (L := L) s s1 t := by
  have hta := PE.tcb t ht
  have hk := (H.thT t).2 ht
  have hnI : ¬ IrqNodeA (L.ksb s) t := fun h => by
    have := H.place.irqK hk h
    cases this
  have off (K : U64) (hKl : K.val < 4096) (hK : K.val = 3512 ∨ K.val = 64 ∨ K.val = 72)
      (hE : ¬ EWrite Z.T E R Bf (wa t K)) (hal : Aligned (wa t K)) :
      L.mem s1 (wa t K) = L.mem s (wa t K) := by
    have hsz : ObjKindA.tcb.size = 4096 := rfl
    refine w.mem_eq hal (objWordOffW H PE P hk (by intro n h; cases h) (by rw [tw_val hta hKl]; omega)
      (by rw [tw_val hta hKl, hsz]; omega) (fun _ K' hK' => by rw [tw_val hta hKl]; omega) hE hnI)
  refine ⟨off 3512#u64 (by decide) (by decide)
      (not_ew_offA PE ht (K := 3512#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
      (field_aligned hta (by simp) (by simp)), ?_, ?_⟩
  · rw [sbWordA_eq]
    exact off 64#u64 (by decide) (by decide)
      (not_ew_offA PE ht (K := 64#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
      (field_aligned hta (by simp) (by simp))
  · rw [sbWordA8_eq]
    exact off 72#u64 (by decide) (by decide)
      (not_ew_offA PE ht (K := 72#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
      (field_aligned hta (by simp) (by simp))

/-- `StateRelA` across a removal that keeps the slot words and changes TCBs only in state and SC. -/
theorem stateRelKeepA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) {mem mem' : U64 → U64}
    {σ σ1 : State Unit} (h : StateRelA th mem σ)
    (hslot : ∀ y, IsSlotA th y → mem' y = mem y ∧ mem' (wa y 8#u64) = mem (wa y 8#u64))
    (keep : RemKeepA σ σ1) : StateRelA th mem' σ1 where
  cnode p r hp := by
    obtain ⟨cs, h1, h2, h3⟩ := h.cnode p r hp
    refine ⟨cs, keep.2.1 _ _ h1 (fun y n e => by cases e) (fun x e => by cases e) (fun x e => by cases e),
      h2, fun idx hl => ?_⟩
    have hv := cn_slotV hPl hp hl
    have hsl : IsSlotA th (slotAddrA (specPtr p) (ofBl idx)) :=
      ⟨p, Or.inl ⟨r, hp, blvA idx, hv.2.1, hv.1⟩⟩
    obtain ⟨ac, e, hr⟩ := h3 idx hl
    have hs := hslot _ hsl
    refine ⟨ac, e, ?_⟩
    unfold capAtA
    rw [hs.1, hs.2]
    exact hr
  tcb t ht := by
    obtain ⟨x, h1, h2⟩ := h.tcb t ht
    obtain ⟨y, st', sc', hy, rfl⟩ := keep.2.2 _ x h1
    refine ⟨_, hy, fun i hi => ?_⟩
    obtain ⟨ac, e, hr⟩ := h2 i hi
    have hs := hslot _ (⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩ : IsSlotA th (slotAddrA (specPtr t) (BitVec.ofNat 64 i)))
    refine ⟨ac, e, ?_⟩
    unfold capAtA
    rw [hs.1, hs.2]
    exact hr

/-- `BufCover` across a removal. -/
theorem bufCoverKeepA {s s1 : S} {σ σ1 : State Unit} {T : Set U64} {Bf' : Set (U64 × Word)}
    (hC : BufCover st T Bf' s σ) (ib : ∀ t ∈ T, IbSame (L := L) s s1 t)
    (hTcb : ∀ t ∈ T, ∃ x0, σ.kheap (specPtr t) = some (.tcb x0)) (keep : RemKeepA σ σ1) :
    BufCover st T Bf' s1 σ1 := by
  intro t ht x b sb w hx hb hl
  obtain ⟨x0, h0⟩ := hTcb t ht
  obtain ⟨y, st', sc', hy, ey⟩ := keep.2.2 _ x0 h0
  have exy : x = y := KernelObject.tcb.inj (Option.some.inj (hx.symm.trans hy))
  subst exy
  rw [lookup_ipc_buffer_sameA (ib t ht) b] at hl
  rw [ey] at hb
  exact hC t ht x0 b sb w h0 hb hl

/-- **The transfer facts at the post-removal state.** -/
theorem replyXferFactsA {s s1 : S} {σ σ1 : State Unit} {kb : U64}
    (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (w : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) (keep : RemKeepA σ σ1)
    (hirq : IrqSlotsKeepA (st := st) s s1)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hTcb : ∀ t ∈ Z.T, ∃ x0, σ.kheap (specPtr t) = some (.tcb x0)) :
    StateRelA Z.th (L.mem s1) σ1 ∧ SlotsValidA Z.th (L.mem s1) ∧ BufCover st Z.T Bf s1 σ1 ∧
      BufNativeA Z.T (L.mem s1) := by
  have hslot := slotWordsKeepA H PE P hoff w hirq
  have ib := fun t (ht : t ∈ Z.T) => ibKeepA H PE P w ht
  refine ⟨stateRelKeepA H.place hSt hslot keep, slotsValid_xferA hV hslot,
    bufCoverKeepA hC ib hTcb keep, hNative.frame fun t ht => ⟨(ib t ht).2.1, (ib t ht).2.2⟩⟩

end Store
end
end Fl4ProofsA64.P3.Endp
