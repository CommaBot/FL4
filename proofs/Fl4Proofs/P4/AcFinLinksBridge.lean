/-
P4 (DESIGN.md §9), S2f, x86: **`[J-x86-bridge]` for the finalise-side invariants `Links` and `FinK`** (the x86 twin of the A64
`Links.ofEntry` / `FinK.ofEntry`, which read `JStage3EntryA`). `BridgeL` lists, per field, the x86 P3 source it comes from; the
fields no x86 P3 record states are labelled **`[J-x86-bridge?]`** for L2's bridge line (`AcInvBridgeX*`) to take.

| `Links` / `FinK` field | x86 P3 source |
|---|---|
| `AcInvQcapA` | `AcInvQcapA.ofBridgeQ` (`AcInvBridgeXQ`) |
| `FrameNoWrapA` | `FrameNoWrapA.ofBridgeX` (`AcInvBridgeX`) |
| `Links.ntfnSc` (notification names SC ⇒ SC names it back) | `SInvL.NtfnScB` (`P3/SpecInvSlNK`) — no cap condition needed |
| `YL.yFwd` (SC's yielder yields to it) | `SchedValid.scYieldFrom` (`P3/SchedValid`) |
| `Links.scNtfn` (SC's notification names the SC back) | **[J-x86-bridge?]** `SchedValid.scNtfn` is existence only; the back link is the reverse of `NtfnScB`; Rust side `ScRelW`'s `scNtfn` word with the notification's `ntfnSc` word |
| `YL.yBwd` (thread's yield target names it) | **[J-x86-bridge?]** `Sched.YieldRel.toSc` (`P3/ScYield`, entry level: needs the typed-heap sets `T`, `C` and memory) |
| `Links.noIdleSc` (no available cap names `idleScPtr`) | **[J-x86-bridge?]** `SInvAV.idleSc : IdleScOutV` is about IRQ handlers; the cap form is `SIdleA.f6` on A64, not located on x86 P3 |
| `RootAlignedA` | **[J-x86-bridge?]** an ASID pool's PML4 root is `2^pml4Bits`-aligned: the typed-heap object alignment (`UtWf`, as `AcInvBridgeX`'s `utOk`) applied to PML4 objects |
No premises beyond those named here.
-/
import Fl4Proofs.P4.AcFinLinks
import Fl4Proofs.P4.AcVsRootAl
import Fl4Proofs.P3.SchedValid
import Fl4Proofs.P3.SpecInvSlNK

namespace Fl4Proofs.P4

open Fl4Spec

noncomputable section

/-- The x86 P3 facts `Links` comes from, and the **[J-x86-bridge?]** ones still open. -/
structure BridgeL (σ : State Unit) : Prop where
  /-- x86 P3: `SchedValid` (`JAtZ.sv`). -/
  sv : Fl4Proofs.P3.Sched.SchedValid σ
  /-- x86 P3: `SInvL.NtfnScB` (`SInvAV.sl`'s). -/
  ntfnScB : Fl4Proofs.P3.SInvL.NtfnScB σ
  /-- **[J-x86-bridge?]** the reverse of `ntfnScB`: an SC's notification names the SC back (off `idleScPtr`). -/
  scNtfnBack : ∀ sc y k n, σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some n →
    ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc
  /-- **[J-x86-bridge?]** a thread's yield target names the thread as its yielder (`YieldRel.toSc`). -/
  yBwd : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbYieldTo = some sc →
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scYieldFrom = some t
  /-- **[J-x86-bridge?]** no available cap names `idleScPtr`. -/
  noIdleSc : ∀ sc n, Avail σ (.schedContextCap sc n) → sc ≠ idleScPtr

variable {σ : State Unit}

theorem Links.ofBridgeL (X : BridgeL σ) : Links σ where
  scNtfn := X.scNtfnBack
  ntfnSc p _ z sc y k h1 h2 h3 := by
    obtain ⟨y', k', h3', e⟩ := X.ntfnScB p z sc h1 h2
    rw [h3] at h3'
    cases h3'
    exact e
  noIdleSc := X.noIdleSc
  yl := ⟨fun sc y k t h1 h2 => X.sv.scYieldFrom sc y k t h1 h2, X.yBwd⟩

end

end Fl4Proofs.P4
