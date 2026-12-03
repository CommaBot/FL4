/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect 23:50Z `stage3-schedpres-contract.md` §5): **`JStage3A` across the
scheduler steps**.

* **G1, narrowed write set.** `SWrA` (hence `MWrA` and `MFrA`; `P3/ScSWrA`) now covers the kernel-state *global*
  words `[0, 224)` and the 128 *node blocks* `[223488, 772352)`, not the whole kernel-state block. It is strictly off
  the IRQ-node slots `[43232, 215264)`, `OS`, VSpace and frames. `SchedWrA := MWrA` below is the contract's name for
  that set; the ratified MCS-19 statements keep their text and now export the narrower footprint.
* **`IrqSlotsKeepA.of_swr`**: a step writing only in `SWrA` keeps the IRQ-node slot region. This discharges the
  temporary [J] `IrqSlotsKeepA` (`hirqR` / `hirqU`) at every scheduler-word step.

No named premise.
-/
import Fl4ProofsA64.P3.ReplyXferFactsA
import Fl4ProofsA64.P3.ReplyPopFootA
import Fl4ProofsA64.P3.Stage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The contract's `SchedWrA`**: the narrowed scheduler write set (`MWrA`, module docstring). -/
abbrev SchedWrA (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S) (b : U64) : Prop :=
  MWrA (st := st) Z m σ s b

/-- A scheduler word of a TCB of `Z.T` lies inside the TCB object. -/
theorem SchedSRN.swr_tcb_in {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {u b : U64} (hu : u ∈ Z.T)
    (h : b = scA u ∨ b = nextA .Sched u ∨ b = prevA .Sched u ∨ b = inqA u) :
    u.val ≤ b.val ∧ b.val < u.val + 4096 := by
  have hfit := (H.core.tcbs u hu).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := by
    intro K hK; rw [wa_valm]; omega
  rcases h with e | e | e | e
  · change b = wa u 3464#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3480#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3488#u64 at e
    rw [e, hv _ (by simp)]; simp
  · change b = wa u 3592#u64 at e
    rw [e, hv _ (by simp)]; simp

/-- **The scheduler words are off the IRQ-node slot region.** -/
theorem SchedSRN.swr_off_irq {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {b : U64} (h : SWrA (st := st) Z s b) :
    b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
  rcases h with h | ⟨u, hu, e⟩
  · unfold SKsA at h; omega
  · have hin := H.swr_tcb_in hu e
    rcases H.tcb_ks hu with h | h
    · omega
    · unfold ksSizeA at h; omega

/-- **`IrqSlotsKeepA` from the scheduler write set** (module docstring). -/
theorem IrqSlotsKeepA.of_swr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (w : WritesIn st s s' (SWrA (st := st) Z s)) :
    IrqSlotsKeepA (st := st) s s' := by
  intro b hb hlo hhi
  refine w.mem_eq hb fun h => ?_
  have := H.swr_off_irq h
  omega

/-- The same from the bundle `MFrA`, through the scheduler-word part (the SC footprint is off the kernel-state
block). -/
theorem IrqSlotsKeepA.of_mwr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ' : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (F : MFrA (st := st) Z m s s' σ σ') :
    IrqSlotsKeepA (st := st) s s' := by
  intro b hb hlo hhi
  refine F.wr.mem_eq hb fun h => ?_
  rcases h with hs | hs
  · have := H.scp.ks_out hs
    have hk : ksSizeA = 788736 := rfl
    omega
  · have := H.swr_off_irq hs
    omega

section ipcfoot
variable {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- **The IPC objects' words are off the IRQ-node slot region**: endpoint, reply, TCB and buffer words
(`EWrite`) and the reply link words (`RLinkW`). -/
theorem SchedSRN.ewrite_off_irq {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) {b : U64} (h : EWrite Z.T E R Bf b ∨ RLinkW R b) :
    b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
  have typed : ∀ p z, Z.th p = some (.other z) → p.val ≤ b.val → b.val < p.val + z →
      b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
    intro p z hp hlo hhi
    have hk := H.place.ks p (.other z) hp (fun irq => by have := H.place.irqK hp irq; cases this)
    change p.val + z ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ p.val at hk
    have hks : ksSizeA = 788736 := rfl
    omega
  have tcbOff : ∀ t ∈ Z.T, t.val ≤ b.val → b.val < t.val + 4096 →
      b.val < (L.ksb s).val + 43232 ∨ (L.ksb s).val + 215264 ≤ b.val := by
    intro t ht hlo hhi
    rcases H.tcb_ks ht with h | h
    · omega
    · unfold ksSizeA at h; omega
  rcases h with (⟨e, he, h | h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h) | ⟨r, hr, h | h⟩
  · exact typed e 16 (P.endpoint e he) (by omega) (by omega)
  · exact typed e 16 (P.endpoint e he) (by omega) (by omega)
  · exact typed r 32 (P.reply r hr) (by omega) (by omega)
  · obtain ⟨h1, h2⟩ := h
    exact tcbOff t ht h1 (by unfold TWOffN at h2; omega)
  · exact tcbOff t ht (by unfold TL at h; omega) (by unfold TL at h; omega)
  · obtain ⟨p, len, hp, h1, h2⟩ := P.buffer b h
    exact typed p len hp h1 h2
  · obtain ⟨-, v⟩ := replyNextPlaceA (Z := Z) PE hr
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact typed r 32 (P.reply r hr) (by omega) (by omega)
  · obtain ⟨-, v⟩ := replyPrevPlaceA (Z := Z) PE hr
    have ev := congrArg UScalar.val h
    rw [v] at ev
    exact typed r 32 (P.reply r hr) (by omega) (by omega)

/-- **`IrqSlotsKeepA` from the reply-removal footprint `ReplyFootW`** (discharges `hirqR` / `hirqU`). -/
theorem IrqSlotsKeepA.of_replyFoot {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s1 : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) (w : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf)) :
    IrqSlotsKeepA (st := st) s s1 := by
  intro b hb hlo hhi
  refine w.mem_eq hb fun h => ?_
  rcases h with h | h | h
  · have := H.ewrite_off_irq PE P (Or.inl h); omega
  · rcases h with hs | hs
    · have := H.scp.ks_out hs
      have hk : ksSizeA = 788736 := rfl
      omega
    · have := H.swr_off_irq hs; omega
  · have := H.ewrite_off_irq PE P (Or.inr h); omega

end ipcfoot

end

end

end Fl4ProofsA64.P3.Sched
