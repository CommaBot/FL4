/-
P3 (aarch64, A64-P3 Stage 3, record edit B2, item 6 `ipiZero`): **the IPI pair is kept by a step off the scheduler's
read words, and by a scheduler step** (the frames that carry `JStage3A.ipiZero`).

* **`SilentScheduleIpiA.keepW`**: the pair's two words unchanged (read at the earlier state) keep `SilentScheduleIpiA`.
* **`SchedSRN.ipiKeepR`**: a step writing only words outside `SReadA` (every node word of every core of `Z.Cs` is in
  `SReadA`) keeps the pair: the hypothesis is the one `SchedSRA.stable` takes.
* **`SchedSRN.ipiKeepW`**: a step writing inside the scheduler words `SWrA` keeps the pair: the narrowed `SKsA` (record
  edit B2) leaves offsets 120 and 128 of every node out, and the TCB link / SC / flag words are off the nodes.

No named premise.
-/
import Fl4ProofsA64.P3.ScSWrA
import Fl4ProofsA64.P3.ScStableA
import Fl4ProofsA64.P3.ScScheduleTimerA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The pair's two words of the current core are unchanged. -/
theorem SilentScheduleIpiA.keepW {s s' : S} (H : SilentScheduleIpiA (st := st) s) (hk : L.ksb s' = L.ksb s)
    (hc : L.cpu s' = L.cpu s)
    (hw : ∀ o : U64, (o.val = 120 ∨ o.val = 128) →
      L.mem s' (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o)) :
    SilentScheduleIpiA (st := st) s' :=
  ⟨by rw [nodeAt_of_ksb hk, hc]; exact (hw _ (Or.inl (by simp [layout.node.IPI_PENDING]))).trans H.1,
    by rw [nodeAt_of_ksb hk, hc]; exact (hw _ (Or.inr (by simp [layout.node.IPI_PENDING_HI]))).trans H.2⟩

/-- **A write off `SReadA` keeps the IPI pair.** -/
theorem SchedSRN.ipiKeepR {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hW : ∀ a, W a → ¬ SReadA st Z m s σ a) (Hz : SilentScheduleIpiA (st := st) s) :
    SilentScheduleIpiA (st := st) s' :=
  Hz.keepW hw.1 hw.2.1 fun o ho =>
    hw.mem_eq (nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by omega) (by omega))
      (fun h => hW _ h (Or.inl ⟨L.cpu s, H.sch.cpuCs, o, by omega, rfl⟩))

/-- The IPI pair's words are node words of a kernel core: their addresses. -/
theorem SchedSRN.ipi_val {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {o : U64} (ho : o.val = 120 ∨ o.val = 128) :
    (L.nodeAt s (L.cpu s) o).val = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + o.val ∧
      (L.cpu s).val < 128 := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : (L.cpu s).val < 128 := by have := (hcs _).1 H.sch.cpuCs; omega
  exact ⟨nodeAt_valSc (s := s) H.ksFit hcl (by omega), hcl⟩

/-- **The IPI pair's words are off the scheduler words `SWrA`.** -/
theorem SchedSRN.ipi_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {o : U64} (ho : o.val = 120 ∨ o.val = 128) :
    ¬ SWrA (st := st) Z s (L.nodeAt s (L.cpu s) o) := by
  intro h
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : (L.cpu s).val < 128 := by have := (hcs _).1 H.sch.cpuCs; omega
  have hN := H.core.nodes _ H.sch.cpuCs
  have hT := H.core.tcbs
  have ho' : o.val < 4288 := by omega
  rcases h with h | ⟨u, hu, e⟩
  · have hv := nodeAt_valSc (s := s) H.ksFit hcl ho'
    unfold SKsA at h
    rw [hv] at h
    omega
  · rcases e with e | e | e | e
    · rw [scA_eq] at e
      have h1 := congrArg UScalar.val e
      rw [field_val (hT u hu) (K := 3464#u64) (by simp)] at h1
      have := nodeAt_out hN ho' hu
      simp at h1; omega
    · exact nodeAt_ne_nextA hN ho' hu (hT u hu) _ e
    · exact nodeAt_ne_prevA hN ho' hu (hT u hu) _ e
    · exact inqA_ne_nodeAt hN ho' hu (hT u hu) e.symm

/-- **A write inside `SWrA` keeps the IPI pair.** -/
theorem SchedSRN.ipiKeepW {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (hw : WritesIn st s s' (SWrA (st := st) Z s))
    (Hz : SilentScheduleIpiA (st := st) s) : SilentScheduleIpiA (st := st) s' :=
  Hz.keepW hw.1 hw.2.1 fun o ho =>
    hw.mem_eq (nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by omega) (by omega)) (H.ipi_swr ho)

/-- **The IPI pair's words are off the MCS write set `MWrA`** (the SC footprint is off the state block). -/
theorem SchedSRN.ipi_mwr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {o : U64} (ho : o.val = 120 ∨ o.val = 128) :
    ¬ MWrA (st := st) Z m σ s (L.nodeAt s (L.cpu s) o) := by
  intro h
  rcases h with hs | hw
  · obtain ⟨hv, hcl⟩ := H.ipi_val ho
    have := H.scp.ks_out hs
    unfold ksSizeA at this
    omega
  · exact H.ipi_swr ho hw

/-- **A scheduler step with the MCS frame `MFrA` keeps the IPI pair** (the frame of `schedule`'s switch and
release-walk steps). -/
theorem SchedSRN.ipiKeepM {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (F : MFrA (st := st) Z m s s' σ σ')
    (Hz : SilentScheduleIpiA (st := st) s) : SilentScheduleIpiA (st := st) s' :=
  Hz.keepW F.wr.1 F.wr.2.1 fun o ho =>
    F.wr.mem_eq (nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by omega) (by omega)) (H.ipi_mwr ho)

/-- **The same across the frame `MFrDA` that includes the domain-schedule words** (`next_domain`; the selection). -/
theorem SchedSRN.ipiKeepMD {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (F : MFrDA (st := st) Z m s s' σ σ')
    (Hz : SilentScheduleIpiA (st := st) s) : SilentScheduleIpiA (st := st) s' :=
  Hz.keepW F.wr.1 F.wr.2.1 fun o ho =>
    F.wr.mem_eq (nodeAt_aligned (H.core.nodes _ H.sch.cpuCs) (by omega) (by omega)) (fun h => by
      rcases h with h | h
      · exact H.ipi_mwr ho h
      · obtain ⟨hv, hcl⟩ := H.ipi_val ho
        unfold DomW at h
        omega)

end

end

end Fl4ProofsA64.P3.Sched
