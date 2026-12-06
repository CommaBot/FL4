/-
P4 (DESIGN.md §9), S0, x86_64: **the Rust-level bridge** (twin of `Fl4ProofsA64/P4/AcBridge`). `VEAnyX.outerS3`
(`P3/VmEntryS3Outer`, the nine concrete kernel entries) relates every Rust result of an entry `e` to a spec outcome `σ'`
(`S3Ev.Out`) in `VEAnyX`; `VEAnyX.outerS3_integrity` composes it with spec-level `Integrity` (`P4/AcIntegrity`) by
`WP.spec_mono`: every such `σ'` also carries `Integrity aag ioAbs σ σ'`. Sound because the P3 relation is a forward
simulation with an existential spec outcome and integrity is a safety property over all spec outcomes.

The one new premise is **`EntryIntegrityX`** [W]: the spec-level integrity theorem of the entry, which S1-S5 prove per event
from `PasRefined` and the spec invariants. S0 states it and proves the composition; it does not prove it. Every other
premise is `outerS3`'s, unchanged, so the bridge adds no hypothesis about Rust.
-/
import Fl4Proofs.P3.VmEntryS3Outer
import Fl4Proofs.P4.AcTrans

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop} {Lb : Type}

/-- **[W] spec-level integrity of the entry** `e` at `σ`: every spec outcome the P3 relation `S3Ev.Out` allows is
integrity-related to `σ`. S1-S5 prove it from `PasRefined` and the spec invariants. -/
def EntryIntegrityX (aag : PASX Lb) (ioAbs : Fl4Spec.IoPort → Lb) (e : S3Ev A) (s : S) (σ : Fl4Spec.State Unit) : Prop :=
  ∀ σ', S3Ev.Out st e s σ σ' → Integrity aag ioAbs σ σ'

set_option maxHeartbeats 4000000 in
/-- **Rust-level integrity of the kernel entries** (module docstring). -/
theorem VEAnyX.outerS3_integrity [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hStore : P1.StoreExt st)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (h : VEAnyX (L := L) arI AR s a σ)
    (e : S3Ev A) (hE : S3Pre (L := L) st arI AR MR e s a σ)
    (aag : PASX Lb) (ioAbs : Fl4Spec.IoPort → Lb) (hI : EntryIntegrityX (st := st) aag ioAbs e s σ) :
    e.run st arI s a ⦃ r => ∃ σ', S3Ev.Out st e s σ σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ∧
      Integrity aag ioAbs σ σ' ⦄ :=
  WP.spec_mono
    (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag hfan hrcb hT hRef hDL
      hFpu hFW hStore h e hE)
    fun _ ⟨σ', ho, hv⟩ => ⟨σ', ho, hv, hI σ' ho⟩

end

end Fl4Proofs.P4
