/-
P3 (aarch64, A64-P3-MCS gen 9, gen 10): **the FL4 write set and the spec frame of the MCS tail operations** (ruling 01:09Z
gen-9 item 2: explicit `WritesIn` + pure spec-frame facts, so that the IPC join glue `P3/IpcScGlueA` only has to show
IPC's footprints off the write set and read `KView` off `SKeepA`).

* **`MWrA (st := st) Z m σ s`** — every word an MCS tail writes: the SC objects of `Z.C` (`ScFootA`), the kernel-state block
  (`[ksb, ksb + ksSizeA)`: the per-core node words, the queues' heads and bitmaps, `REPROGRAM`, the action word), and
  the scheduler words of the TCBs of `Z.T` (`SC`, the scheduler-queue links, `IN_QUEUES`). IPC's `NFoot` / `EFoot`
  words (notification / endpoint / reply objects, a TCB's state, block, badge register, priority, IPC-queue links,
  fault) are off it: **`SchedSRN.not_mwr`** reduces that to "off the SC footprint, off every TCB of `Z.T` up to the
  scheduler words, off the block" (the placement IPC's `NPlaced` / `EPlaced` and `JAtZA`'s `PlaceA` give).
* Gen 10: `MWrA`, `SchedSRN.node_in` moved to `P3/ScSWrA` (with `SKeepA`, `SSzA` and the bundle `MFrA`),
  `SchedSRN.mwr_don` / `mwr_two` to `P3/ScWakeDonA`. Here: **`mwr_scObj`** (one SC object) and the frame versions of
  the gen-9 contracts, **`update_consumed_frameA`** (`MFrA`) and **`maybe_return_frameA`** (`WritesIn … MWrA`,
  `SKeepA`, `SSzA` of the whole operation, the final `reschedule_required` included). The end-to-end frames of
  `wakeTail` / `restartTail` / `recvTail` / `completeTail` are `wake_tail_frameA` (`P3/ScGlueA`),
  `restart_tail_frameA` (`P3/ScTailA`), `recv_tail_frameA` / `complete_tail_frameA` (`P3/ScRecvA`).

No named premise.
-/
import Fl4ProofsA64.P3.ScRecvA
import Fl4ProofsA64.P3.ScConsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A word off the SC footprint, the scheduler words of the TCBs and the block is off `MWrA`.** -/
theorem not_mwrA {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S} {b : U64}
    (hnS : ¬ ScFootA Z.C m σ b)
    (hnT : ∀ u ∈ Z.T, b ≠ scA u ∧ b ≠ nextA .Sched u ∧ b ≠ prevA .Sched u ∧ b ≠ inqA u)
    (hnK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val) : ¬ MWrA (st := st) Z m σ s b := by
  rintro (h | h | ⟨u, hu, e | e | e | e⟩)
  · exact hnS h
  · have := h.ks; omega
  · exact (hnT u hu).1 e
  · exact (hnT u hu).2.1 e
  · exact (hnT u hu).2.2.1 e
  · exact (hnT u hu).2.2.2 e

/-- **A word off every TCB of `Z.T` (the whole 4 KiB object), the block and the SC footprint is off `MWrA`**
(the shape the IPC objects' placement gives). -/
theorem SchedSRN.not_mwr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b : U64} (hnS : ¬ ScFootA Z.C m σ b)
    (hnT : ∀ u ∈ Z.T, b.val < u.val ∨ u.val + 4096 ≤ b.val)
    (hnK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val) : ¬ MWrA (st := st) Z m σ s b := by
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → b ≠ wa u K := by
    intro u hu K hK e
    have hT := H.core.tcbs u hu
    have hfit := hT.fits
    have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; omega
    have := hnT u hu
    rw [e, hv] at this; omega
  exact not_mwrA hnS (fun u hu => ⟨tw u hu 3464#u64 (by simp), tw u hu 3480#u64 (by simp),
    tw u hu 3488#u64 (by simp), tw u hu 3592#u64 (by simp)⟩) hnK

/-- One related SC object is in `MWrA`. -/
theorem mwr_scObj {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S} {sc b : U64}
    (hsc : sc ∈ Z.C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (hb : ScObjA sc n b) : MWrA (st := st) Z m σ s b :=
  Or.inl ⟨sc, hsc, x, n, hk, hb⟩

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`update_consumed` with its frame** (module docstring; gen 10: the bundle `MFrA`). -/
theorem update_consumed_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (hmax : Fl4SpecA64.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.ticksToUs v.bv ⦄) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ σ',
      Fl4SpecA64.schedContextUpdateConsumed (Z := Unit) (scNameA m sc) σ = ({(r.1.bv, σ')}, False) ∧
      SchedSRA st Z m κ r.2 σ' ∧ MFrA (st := st) Z m s r.2 σ σ' ∧ σ' = { σ with kheap := σ'.kheap } ⦄ := by
  refine WP.spec_mono (update_consumed_refinesA H a hc hmax htu) ?_
  rintro r ⟨x, n, v, hk, hsp, -, hw, H'⟩
  refine ⟨_, hsp, H', MFrA.ofParts (hw.mono fun b hb => mwr_scObj hc hk hb) (SKeepA.of_obj fun q o hq ho => ?_) (SSzA.of_upd hk rfl), rfl⟩
  have hne : q ≠ scNameA m sc := fun e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  simp [updKSc, hne, hq]

/-- **`maybe_return_sched_context` with its frame** (module docstring; gen 10: the whole operation, the final
`reschedule_required` included, from `maybe_return_localA`'s bundle `MFrA`). -/
theorem maybe_return_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t n : U64}
    (ht : t ∈ Z.T) (hN : NtfnScEqA m n (L.mem s) σ)
    (hnr : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = false) :
    notification.maybe_return_sched_context st s n t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ WritesIn st s s' (MWrA (st := st) Z m σ s) ∧ SKeepA σ σ' ∧
      SSzA σ σ' ⦄ :=
  WP.spec_mono (maybe_return_localA H hst ht hN hnr) fun _ ⟨σ', Q', h1, h2, F⟩ => ⟨σ', Q', h1, h2, F.wr, F.keep, F.sz⟩

end

end

end Fl4ProofsA64.P3.Sched
