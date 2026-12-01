/-
P3 (aarch64, A64-P3-MCS gen 9): **the FL4 write set and the spec frame of the MCS tail operations** (ruling 01:09Z
gen-9 item 2: explicit `WritesIn` + pure spec-frame facts, so that the IPC join glue `P3/IpcScGlueA` only has to show
IPC's footprints off the write set and read `KView` off `SKeepA`).

* **`MWrA (st := st) Z m σ s`** — every word an MCS tail writes: the SC objects of `Z.C` (`ScFootA`), the kernel-state block
  (`[ksb, ksb + ksSizeA)`: the per-core node words, the queues' heads and bitmaps, `REPROGRAM`, the action word), and
  the scheduler words of the TCBs of `Z.T` (`SC`, the scheduler-queue links, `IN_QUEUES`). IPC's `NFoot` / `EFoot`
  words (notification / endpoint / reply objects, a TCB's state, block, badge register, priority, IPC-queue links,
  fault) are off it: **`SchedSRN.not_mwr`** reduces that to "off the SC footprint, off every TCB of `Z.T` up to the
  scheduler words, off the block" (the placement IPC's `NPlaced` / `EPlaced` and `JAtZA`'s `PlaceA` give).
* Embeddings: **`SchedSRN.mwr_don`** (the donation + resume set of `maybe_donate_localA`), **`mwr_scObj`** (one SC
  object), **`SchedSRN.mwr_two`** (the unbinding's two words).
* Frame versions of the gen-9 contracts: **`update_consumed_frameA`** (`WritesIn … MWrA`, `SKeepA`) and
  **`maybe_return_frameA`** (`WritesIn … MWrA` up to the final `reschedule_required`, `SKeepA`).

No named premise. Open (gen 10): the `MWrA` write set of `reschedule_required` / `possible_switch_to` / the sporadic
unblock (so of `wakeTail` / `restartTail` / `recvTail` / `completeTail` end to end).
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

/-- **The MCS write set** (module docstring). -/
def MWrA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  ScFootA Z.C m σ b ∨ ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + ksSizeA) ∨
    ∃ u ∈ Z.T, b = scA u ∨ b = nextA .Sched u ∨ b = prevA .Sched u ∨ b = inqA u

/-- **A word off the SC footprint, the scheduler words of the TCBs and the block is off `MWrA`.** -/
theorem not_mwrA {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S} {b : U64}
    (hnS : ¬ ScFootA Z.C m σ b)
    (hnT : ∀ u ∈ Z.T, b ≠ scA u ∧ b ≠ nextA .Sched u ∧ b ≠ prevA .Sched u ∧ b ≠ inqA u)
    (hnK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val) : ¬ MWrA (st := st) Z m σ s b := by
  rintro (h | h | ⟨u, hu, e | e | e | e⟩)
  · exact hnS h
  · omega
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

/-- The kernel-state block holds every node word of the cores of `Z.Cs`. -/
theorem SchedSRN.node_in {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {c o : U64} (hc : c ∈ Z.Cs) (ho : o.val < 4288) :
    (L.ksb s).val ≤ (L.nodeAt s c o).val ∧ (L.nodeAt s c o).val < (L.ksb s).val + ksSizeA := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : c.val < 128 := by have := (hcs c).1 hc; omega
  have hv := nodeAt_valSc (s := s) H.ksFit hcl ho
  unfold ksSizeA; rw [hv]; omega

/-- **The donation + resume write set is in `MWrA`** (module docstring). -/
theorem SchedSRN.mwr_don {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hb : b = scTcbA sc ∨ b = scA t ∨ L.QFoot s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨
        b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) : MWrA (st := st) Z m σ s b := by
  have hW : ∀ w ∈ t :: Z.R (L.cpu s), w ∈ Z.T := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact (H.relAct w hw).1
  rcases hb with e | e | (⟨w, hw, e | e⟩ | ⟨o, -, ho, -, e⟩ | e | ⟨o, -, ho, -, e⟩) | e
  · obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hsc
    have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
    exact Or.inl (by rw [e, scTcbA_eqSc]; exact ⟨sc, hsc, x, n, hk, hx.in_obj h24.2⟩)
  · exact Or.inr (Or.inr ⟨t, ht, Or.inl e⟩)
  · exact Or.inr (Or.inr ⟨w, hW w hw, Or.inr (Or.inl e)⟩)
  · exact Or.inr (Or.inr ⟨w, hW w hw, Or.inr (Or.inr (Or.inl e))⟩)
  · rw [e]; exact Or.inr (Or.inl (H.node_in H.sch.cpuCs ho))
  · exact Or.inr (Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr e))⟩)
  · rw [e]; exact Or.inr (Or.inl (H.node_in H.sch.cpuCs ho))
  · rw [e]; exact Or.inr (Or.inl (H.node_in H.sch.cpuCs (by simp [layout.node.REPROGRAM])))

/-- The unbinding's two words are in `MWrA`. -/
theorem SchedSRN.mwr_two {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {b sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hb : b = scTcbA sc ∨ b = scA t) : MWrA (st := st) Z m σ s b :=
  H.mwr_don hsc ht (hb.elim Or.inl (fun e => Or.inr (Or.inl e)))

/-- One related SC object is in `MWrA`. -/
theorem mwr_scObj {Z : XSetsA} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {s : S} {sc b : U64}
    (hsc : sc ∈ Z.C) {x : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (hb : ScObjA sc n b) : MWrA (st := st) Z m σ s b :=
  Or.inl ⟨sc, hsc, x, n, hk, hb⟩

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`update_consumed` with its frame** (module docstring). -/
theorem update_consumed_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (hmax : Fl4SpecA64.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.ticksToUs v.bv ⦄) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ σ',
      Fl4SpecA64.schedContextUpdateConsumed (Z := Unit) (scNameA m sc) σ = ({(r.1.bv, σ')}, False) ∧
      SchedSRA st Z m κ r.2 σ' ∧ WritesIn st s r.2 (MWrA (st := st) Z m σ s) ∧ SKeepA σ σ' ∧
      σ' = { σ with kheap := σ'.kheap } ⦄ := by
  refine WP.spec_mono (update_consumed_refinesA H a hc hmax htu) ?_
  rintro r ⟨x, n, v, hk, hsp, -, hw, H'⟩
  refine ⟨_, hsp, H', hw.mono fun b hb => mwr_scObj hc hk hb, SKeepA.of_obj fun q o hq ho => ?_, rfl⟩
  have hne : q ≠ scNameA m sc := fun e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  simp [updKSc, hne, hq]

/-- **`maybe_return_sched_context` with its frame** (module docstring). -/
theorem maybe_return_frameA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {t n : U64}
    (ht : t ∈ Z.T) (hN : NtfnScEqA m n (L.mem s) σ)
    (hnr : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = false) :
    notification.maybe_return_sched_context st s n t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.maybeReturnSc (Z := Unit) (specPtr n) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ SKeepA σ σ' ∧
      (s' = s ∨ ∃ s2, WritesIn st s s2 (MWrA (st := st) Z m σ s) ∧ (s' = s2 ∨ sched.reschedule_required st s2 = ok s')) ⦄ := by
  refine WP.spec_mono (maybe_return_localA H hst ht hN hnr) ?_
  rintro s' ⟨σ', Q', h1, h2, h3, h4 | ⟨s2, hC, hw, h5⟩⟩
  · exact ⟨σ', Q', h1, h2, h3, Or.inl h4⟩
  exact ⟨σ', Q', h1, h2, h3, Or.inr ⟨s2, hw.mono fun b hb => H.toSchedSRN.mwr_two hC ht hb, h5⟩⟩

end

end

end Fl4ProofsA64.P3.Sched
