/-
# P2 (AArch64 integration, P2-A64X gen 23): **starting the nine slots of `serializable_fl4_localVP`**

The glue's `Fl4StepPA.start` [P] (`P2/E2EPA.lean`) asks, at a core's start state, a slot of `fl4LocPB`
(`P2/E2EPTopA.lean`) with a `StartAtEP (EpochAP st)` start: its entry condition given the epoch data `GateEpPA` at
that state. Here each slot's start is reduced to its gen-14 form (the `ownV` top's: the path's `Pre`, with `VQ` on
the route-C slots, core, locks, memory link); the rule-9 parts of the entry condition come from the epoch by the
gen-22 carry lemmas, so a start asserts nothing new:

* `TabNoEA` at the entry: **`tabNoEA_carry`**, the entry's kernel base being the layout's (`LayWbAt.ksb` of the
  record's `vc.ent` on the route-C slots, `VBase.kb` on the `vq` ones);
* `KsNoEAt` at the entry (SetTimer, the timer interrupt): **`ksNoEAt_carry`**, likewise;
* `KsNoEA` (every slot's lifted entry condition): **`gateEpPA_ks`**;
* the VM-timer path's `GateEpPA (EpochAP st)` (Architect 06:27Z): the start's own epoch data.

Generic: `SlotCPG.startAtEP` (a route-C slot, entry condition given the epoch data), `SlotVqP.lift_pos`,
`SlotVqP.startAtEP` (a `vq` slot, its `Pre` and `KsNoEA` given the epoch data). Per slot, at its index of
`fl4LocPB`: `vmFSlotP_startAt`, `rrSlotP_startAt`, `stSlotP_startAt`, `irqSlotP_startAt`, `slSlotP_startAt`,
`nbwSlotP_startAt` (each from the path's `Pre` and `VQ`), `vxSlotP_startAt` (`VxPreV`), `vtSlotP_startAt` (`VtEntB`,
as `vtSlotVB_startAt`), `vreSlotP_startAt` (`VBase`).

No new premise: no [J], [P] or [W]. New module; no existing statement changes.

Gen 24: `pmSlotP_startAt` / `delSlotP_startAt` (the PageMap and Delete-with-PTE slots): a start asserts what the epoch
does not give of A64I's `PmPreG` / `PrePA` (`InvJA`, `PmQF` or `InvQFP`, `PmEx` / `PmRoot`, and A64I's [P]
`CurUnbound`); `GateEp`, `PmVs`, `VcKsA`, `VcTabA` come from `GateEpPA (EpochAP st)` (`pmPreG_of_gateEpPA`,
`prePA_of_gateEpPA`). `vreSlotP_startAt`'s index is re-indexed (`(.inr (.inr j))` → `(.inr (.inr (.inl j)))`), the
new slots following it in `LocIdxP`; nothing else changes.

Gen 26: the two start lemmas' statements are unchanged; their proofs name the slots' new `huf` (`pm_hufPA` /
`del_hufPA` from the records' `rd`, `cs` and `ep`, `P2/E2EPTopA.lean`).

Gen 27 (Architect 13:04Z, option (b)): **`cdtAt_of_mdb`**: the entry's CDT links `CdtAt` (the new last conjunct of
A64I's `PrePA`) from P1's `MdbLk ∧ NullLk` at the layout's slot set (`P1/MdbA64.lean`, `P1/MdbNull.lean`; parts of
P1's `MdbST`, which Boot proves at w0 / w1). **Changed statement (flagged): `delSlotP_startAt`** gains the start facts
`hM : MdbLk st K.slots G σ` and `hN : NullLk st K.slots σ` (as it takes `InvJA` / `InvQFP`), in place of the record's
removed [J] `hcdt` (which asked `InvCdtJ` at every `PrePA` state).

Gen 28 (Architect 13:39Z): **`PmPremP.hbuf` / `DelPremP.hbuf` discharged** (A64I's `PmPreG` / `PrePA` carry the entry's
`InvBufJ8`, last; `invBufJ8_pmPreG`, `invBufJ8_prePA`, `P2/E2EPTopA.lean`). **Changed statements (flagged):
`pmSlotP_startAt` and `delSlotP_startAt`** gain the start fact **`hB : BufU st K.heap.tcbs K.user σ`**, the [J]
**`bufU`** (A64-S1A: every thread's IPC buffer lies in the user words), from which the entry's `InvBufJ8` follows
(`invBufJ8_of_bufU`: the caller is a thread of the layout, `IoPre.cT`; user words are aligned, `UserLayA.usr`), in
place of the records' removed ∀-state [J] `hbuf`. `delSlotP_startAt`'s `hM` / `hN` (gen 27) are [J] start facts.
-/
import Fl4ProofsA64.P2.E2EPTopA
import Fl4ProofsA64.P1.MdbNull
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.OwnMap (KLayout region fld own)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP UserOKP ownP ownP_off ko_pte)
open Fl4ProofsA64.P2.E2EPA (GateEpPA ROKP PathsPA StartAtEP SlotCPG CutOKG AvoidE AvoidP)
open Fl4ProofsA64.P2.E2EP (PmQF PmEx PmRoot pm_localPathA inv_localPathPA CdtAt invCdtJ_prePA invBufJ8_prePA)

noncomputable section
open Classical

/-! ## Generic starts under the epoch data -/

/-- **Starting a route-C slot under the epoch data**: where its premises hold, a state of the slot's path in `Pre`
whose entry condition `Qe` follows from the epoch data `GateEpPA Q` there (core, locks, memory link) starts the
lifted slot under `Q`. -/
theorem _root_.Fl4ProofsA64.P2.E2EPA.SlotCPG.startAtEP {ι : Type} (D : DfltA) (Y : SlotCPG ι)
    (Q : KLayoutP → (U64 → U64) → Prop) {i : ι} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K}
    (h : Y.X.Prem i K.toKLayoutV m) {c : U64} {hs : U64 → Prop} {μ : U64 → U64}
    (σ : (Y.X.path i K.toKLayoutV m hK.v h).S) (a : (Y.X.path i K.toKLayoutV m hK.v h).A)
    (hP : (Y.X.path i K.toKLayoutV m hK.v h).Pre σ)
    (hQ : @GateEpPA _ (Y.X.path i K.toKLayoutV m hK.v h).st (Y.X.path i K.toKLayoutV m hK.v h).L Q K σ →
      Y.Qe i K m hK h σ)
    (hc : (Y.X.path i K.toKLayoutV m hK.v h).L.cpu σ = c) (hl : (Y.X.path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → (Y.X.path i K.toKLayoutV m hK.v h).L.mem σ x = μ x) :
    ∃ q, StartAtEP Q (Y.lift D i K m hK) c hs μ q := by
  rw [Y.lift_pos D h]
  exact ⟨_, σ, a, fun G => ⟨hP, hQ G⟩, hc, hl, hμ, rfl⟩

theorem SlotVqP.lift_pos {ν : Type} (D : DfltA) (Y : SlotVqP ν) {j : ν} {K : KLayoutP} {m : U64 → U64}
    {hK : ROKP K} (h : Y.Prem j K.toKLayoutV m) :
    Y.lift D j K m hK = E2EPA.LocalPath.cutLiftP hK.1 hK.2 (fun x hx => ko_pte hK.1 hx m)
      ((Y.path j K m hK h).restrictC (KsNoEA (· ∈ K.ptes) K.toKLayout)) (AvoidE.restrictC (Y.av j K m hK h)) :=
  dif_pos h

/-- **Starting a `vq` slot under the epoch data**: where its premises hold, a state at which the epoch data
`GateEpPA Q` gives the path's `Pre` and `KsNoEA` (core, locks, memory link) starts the lifted slot under `Q`. -/
theorem SlotVqP.startAtEP {ν : Type} (D : DfltA) (Y : SlotVqP ν) (Q : KLayoutP → (U64 → U64) → Prop) {j : ν}
    {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} (h : Y.Prem j K.toKLayoutV m) {c : U64} {hs : U64 → Prop}
    {μ : U64 → U64} (σ : (Y.path j K m hK h).S) (a : (Y.path j K m hK h).A)
    (hP : @GateEpPA _ (Y.path j K m hK h).st (Y.path j K m hK h).L Q K σ → (Y.path j K m hK h).Pre σ)
    (hC : @GateEpPA _ (Y.path j K m hK h).st (Y.path j K m hK h).L Q K σ → KsNoEA (· ∈ K.ptes) K.toKLayout)
    (hc : (Y.path j K m hK h).L.cpu σ = c) (hl : (Y.path j K m hK h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → (Y.path j K m hK h).L.mem σ x = μ x) :
    ∃ q, StartAtEP Q (Y.lift D j K m hK) c hs μ q := by
  rw [Y.lift_pos D h]
  exact ⟨_, σ, a, fun G => ⟨hP G, hC G⟩, hc, hl, hμ, rfl⟩

/-! ## The nine slots of `fl4LocPB` -/

section slots
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {hA : P0.ArchTotal ar} {hm : E2E.MasksWr st}
variable {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64}

/-- **Starting the VM-fault slot of `fl4LocPB`** (module docstring): from the path's `Pre` and `VQ`. -/
theorem vmFSlotP_startAt {i : VmFArgA S} (h : VmFPremVB st ar vmapV i K.toKLayoutV m)
    (σ : ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((vmFXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inl i) K m hK) c hs μ q :=
  (vmFSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => ⟨⟨hV, tabNoEA_carry (st := st) G (h.vc.ent σ hP).ksb⟩, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the VM ReplyRecv slot of `fl4LocPB`**: from the path's `Pre` and `VQ`. -/
theorem rrSlotP_startAt {i : RrArgA S} (h : RrPremVB st ar vmapV i K.toKLayoutV m)
    (σ : ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((rrXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inr (.inl i)) K m hK) c hs μ q :=
  (rrSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => ⟨⟨hV, tabNoEA_carry (st := st) G (h.vc.ent σ hP).ksb⟩, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the `TCB_SetTimer` slot of `fl4LocPB`**: from the path's `Pre` and `VQ` (`KsNoEAt` by
`ksNoEAt_carry`). -/
theorem stSlotP_startAt {i : StArgA S} (h : StPremVB st vmapV i K.toKLayoutV m)
    (σ : ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((stXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inr (.inr (.inl i))) K m hK) c hs μ q :=
  (stSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => ⟨⟨hV, ksNoEAt_carry (st := st) G (h.vc.ent σ hP).ksb⟩, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the timer-interrupt slot of `fl4LocPB`**: from the path's `Pre` and `VQ` (`TabNoEA`, `KsNoEAt` by the
carry). -/
theorem irqSlotP_startAt {i : IrqArgA S} (h : IrqPremVB st vmapV i K.toKLayoutV m)
    (σ : ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((irqXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inl i)))) K m hK) c hs μ q :=
  (irqSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => have kb := (h.vc.ent σ hP).ksb
      ⟨⟨⟨hV, tabNoEA_carry (st := st) G kb⟩, ksNoEAt_carry (st := st) G kb⟩, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the syscall_local slot of `fl4LocPB`**: from the path's `Pre` and `VQ`. -/
theorem slSlotP_startAt {i : SlArgA S A} (h : SlPremVB st ar vmapV i K.toKLayoutV m)
    (σ : ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((slXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inl i))))) K m hK) c hs μ q :=
  (slSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => ⟨⟨hV, tabNoEA_carry (st := st) G (h.vc.ent σ hP).ksb⟩, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the NBWait slot of `fl4LocPB`**: from the path's `Pre` and `VQ`. -/
theorem nbwSlotP_startAt {i : NbwArgA S} (h : NbwPremVB st vmapV i K.toKLayoutV m)
    (σ : ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h).S)
    (a : ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h).A)
    (hP : ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h).Pre σ)
    (hV : VQ K.toKLayout K.vcpus K.vcpuOf ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h) σ)
    (hc : L.cpu σ = c) (hl : ((nbwXB st ar hA hm).path i K.toKLayoutV m hK.v h).Locks σ = hs)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inl i)))))) K m hK) c hs μ q :=
  (nbwSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) h σ a hP
    (fun G => ⟨hV, gateEpPA_ks (st := st) G⟩) hc hl hμ

/-- **Starting the `ARMVCPURun` exit slot of `fl4LocPB`**: at a `VxPreV` state (as `vxSlotVA_startAt`; `TabNoEA` by
`tabNoEA_carry` at `VBase.kb`). -/
theorem vxSlotP_startAt {i : VxArgA S} (h : VxPremVB st ar i K.toKLayoutV m) (σ : S) (a : A)
    (hP : VxPreV st K.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc i.Vc i.Ub σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) K m hK) c hs μ q :=
  (vqSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) (j := .inl i) h σ a
    (fun G => ⟨hP, tabNoEA_carry (st := st) G hP.kb⟩) (fun G => gateEpPA_ks (st := st) G) hc hl hμ

/-- **Starting the VM-timer slot of `fl4LocPB`**: a start asserts `VtEntB` (as `vtSlotVB_startAt`); the path's
`GateEpPA (EpochAP st)` is the start's epoch data (Architect 06:27Z), `TabNoEA` by `tabNoEA_carry` at `VBase.kb`. -/
theorem vtSlotP_startAt {j : VtArgA S} (h : VtPremVB st j K.toKLayoutV m) (σ : S) (a : A)
    (hP : VtEntB st K.toKLayoutV j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac j.irq σ)
    (hc : L.cpu σ = c) (hl : j.x.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) K m hK) c hs μ q :=
  (vqSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) (j := .inr (.inl j)) h σ a
    (fun G => ⟨hP, G, tabNoEA_carry (st := st) G hP.kb⟩) (fun G => gateEpPA_ks (st := st) G) hc hl hμ

/-- **Starting the `arm_vm_entry_ready` slot of `fl4LocPB`**: at a `VBase` state. -/
theorem vreSlotP_startAt {j : VreArgA S} (h : VrePremVB st j K.toKLayoutV m) (σ : S) (a : A)
    (hP : VBase st K.toKLayoutV j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac σ)
    (hc : L.cpu σ = c) (hl : j.x.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) K m hK) c hs μ q :=
  (vqSlotP st ar hA hm).startAtEP (fl4DfltA st ar hm) (EpochAP st) (j := .inr (.inr j)) h σ a
    (fun _ => hP) (fun G => gateEpPA_ks (st := st) G) hc hl hμ

/-- **Starting the PageMap slot of `fl4LocPB`** (gen 24): a start asserts the parts of A64I's `PmPreG` the epoch does
not give (`InvJA`, `PmQF`, `PmEx`, `PmRoot`, and [P] `CurUnbound`, A64I's `GateEp.ub`); `GateEp`, `PmVs`, `VcKsA` and
`VcTabA` come from the epoch data (`pmPreG_of_gateEpPA`). Gen 28 (changed statement): and the [J] start fact
`hB : BufU` (`bufU`), which gives the entry's `InvBufJ8` (`invBufJ8_of_bufU`). -/
theorem pmSlotP_startAt {i : InvArgP S} (h : PmPremP st i K m) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : PmQF st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hEx : PmEx st i.p σ) (hRt : PmRoot st i.p σ)
    (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK)
      c hs μ q := by
  have e : pmSlotP st ar hA hm i K m hK = pm_localPathA ar hA hK.1 hK.2 i.number i.p hm
      (invBufJ8_pmPreG (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac) (Locks := i.Locks))
      (pm_hufPA h.ul hK.1 hK.2 h.cs (kd_of_kernelReadsU h.ul h.rd)) := dif_pos h
  show ∃ q, StartAtEP (EpochAP st) (pmSlotP st ar hA hm i K m hK) c hs μ q
  rw [e]
  exact ⟨_, σ, a, fun G => pmPreG_of_gateEpPA G hJ hQ hub hEx hRt
    (invBufJ8_of_bufU h.ul hQ.1.1.1.kb.symm hQ.1.1.1.cT hB), hc, hl, hμ, rfl⟩

/-- (gen 27) **The entry's CDT links from P1's MDB facts** at the layout's slot set: by `MdbLk` a non-null slot is
a chain member, whose `PREV` word is the previous member (`0` at the head) and whose `NEXT` pointer is the next member
(`0` at the end); by `NullLk` a null slot's links are zero. -/
theorem cdtAt_of_mdb {K : KLayout} {s : S} {G : List (List U64)} (hM : W7.R.ST.MdbLk st K.slots G s)
    (hN : W7.R.ST.NullLk st K.slots s) : CdtAt st K s := by
  intro sl hsl
  have hP : core.num.U64.wrapping_add sl layout.cte.PREV = core.num.U64.wrapping_add sl 16#u64 := by
    simp only [layout.cte.PREV]
  have hnx : ∀ nx, obj.Slot.next st sl s = ok nx → nx = W7.R.ST.NxA st s sl := fun nx e =>
    (ok_inj_ff ((W7.R.ST.next_eq (st := st) s sl).symm.trans e)).symm
  rw [hP]
  by_cases hc : W7.R.ST.capA st s sl = .Null
  · obtain ⟨h16, h24⟩ := hN sl hsl hc
    exact ⟨fun h => absurd h16 h, fun nx e hne => absurd ((hnx nx e).trans h24) hne⟩
  · obtain ⟨ch, hch, hsc⟩ := List.mem_flatten.1 ((hM.members sl).2 ⟨hsl, hc⟩)
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hsc
    have hK : ∀ j a, ch[j]? = some a → a ∈ K.slots := fun j a e =>
      ((hM.members a).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩)).1
    have hsi : ch[i]? = some sl := by rw [List.getElem?_eq_getElem hi, hgi]
    refine ⟨fun h => ?_, fun nx e hne => ?_⟩
    · cases i with
      | zero => exact absurd (hM.head ch hch sl (by rw [List.head?_eq_getElem?]; exact hsi)) h
      | succ j =>
        have hj : j < ch.length := by omega
        rw [(hM.chain ch hch j ch[j] sl (List.getElem?_eq_getElem hj) hsi).2]
        exact hK j _ (List.getElem?_eq_getElem hj)
    · obtain rfl := hnx nx e
      by_cases hl : i + 1 < ch.length
      · rw [(hM.chain ch hch i sl ch[i + 1] hsi (List.getElem?_eq_getElem hl)).1]
        exact hK (i + 1) _ (List.getElem?_eq_getElem hl)
      · have hlast : ch.getLast? = some sl := by
          rw [List.getLast?_eq_getElem?, show ch.length - 1 = i by omega]; exact hsi
        exact absurd (hM.last ch hch sl hlast) hne

/-- **Starting the Delete-with-PTE slot of `fl4LocPB`** (gen 24): a start asserts `InvJA`, `InvQFP` and [P]
`CurUnbound`; the rest of A64I's `PrePA` comes from the epoch data (`prePA_of_gateEpPA`). Gen 27 (changed
statement): and P1's `MdbLk` / `NullLk` at the slot set, which give the entry's `CdtAt` (`cdtAt_of_mdb`): **`hM` /
`hN` are [J] start facts** (P1 `MdbST` at the start state; Boot proves them at w0 / w1, their preservation along the
local paths is the glue's). Gen 28 (changed statement): and the [J] start fact `hB : BufU` (`bufU`), which gives the
entry's `InvBufJ8` (`invBufJ8_of_bufU`). -/
theorem delSlotP_startAt {i : InvArgP S} (h : DelPremP st i K m) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) {G : List (List U64)} (hM : W7.R.ST.MdbLk st K.toKLayout.slots G σ)
    (hN : W7.R.ST.NullLk st K.toKLayout.slots σ) (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K m hK)
      c hs μ q := by
  have e : delSlotP st ar hA hm i K m hK = inv_localPathPA ar hA i.number i.p hm K m hK.1 hK.2 invCdtJ_prePA
      (invBufJ8_prePA (Cs := i.Cs) (Ω := i.Ω) (Sg := i.Sg) (Ac := i.Ac) (Locks := i.Locks))
      (del_hufPA h.ul h.cs (kd_of_kernelReadsU h.ul h.rd)) :=
    dif_pos h
  show ∃ q, StartAtEP (EpochAP st) (delSlotP st ar hA hm i K m hK) c hs μ q
  rw [e]
  exact ⟨_, σ, a, fun G => prePA_of_gateEpPA G hJ hQ hub (cdtAt_of_mdb hM hN)
    (invBufJ8_of_bufU h.ul hQ.1.1.1.kb.symm hQ.1.1.1.cT hB), hc, hl, hμ, rfl⟩

end slots

end

end Fl4ProofsA64.P2.E2EVA
