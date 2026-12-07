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
| `YL.yBwd` (thread's yield target names it) | `JAtZ.yld` (`Sched.YieldRel`, `P3/ScYield`) and `Z.T` covering the spec TCBs (`JAtZ.tcbs_eq`): derived |
| `Links.noIdleSc` (no available cap names `idleScPtr`) | `SInvAV.idleSc : IdleScOutV` (`P3/SpecInvViH`: no cap's `covR` contains `σ.idleSc`) plus **[J-x86-bridge?]** `σ.idleSc = idleScPtr` (P3 proves it only at boot, `σ1_idleSc`; no x86 record carries it) |
| `RootAlignedA` | **[J-x86-bridge?]** an ASID pool's PML4 root is `2^pml4Bits`-aligned: the typed-heap object alignment (`UtWf`, as `AcInvBridgeX`'s `utOk`) applied to PML4 objects |
No premises beyond those named here.
-/
import Fl4Proofs.P4.AcFinLinks
import Fl4Proofs.P4.AcVsRootAl
import Fl4Proofs.P3.SchedValid
import Fl4Proofs.P3.SpecInvSlNK
import Fl4Proofs.P3.ScYield
import Fl4Proofs.P3.SpecInvUtN8
import Fl4Proofs.P3.SpecInvViH

open Aeneas Aeneas.Std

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
  /-- x86 P3: `JAtZ.yld` (`Sched.YieldRel`) with the TCB set `Z.T` covering the spec heap's TCBs (`JAtZ.tcbs_eq`). -/
  yld : ∃ (T C : Set U64) (m : U64 → U64), Fl4Proofs.P3.Sched.YieldRel T C m σ ∧
    ∀ t x, σ.kheap t = some (.tcb x) → ∃ tt ∈ T, tt.bv = t
  /-- x86 P3: `SInvAV.idleSc` (`IdleScOutV`: no cap's range covers `σ.idleSc`). -/
  idleOut : Fl4Proofs.P3.SInvI.IdleScOutV σ
  /-- **[J-x86-bridge?]** the idle SC pointer is the constant `idleScPtr`. P3 states it only at boot (`σ1_idleSc`); the kernel never writes
  `idleSc`, but no x86 P3 record carries it as an invariant. -/
  hidle : σ.idleSc = idleScPtr

variable {σ : State Unit}

theorem Links.ofBridgeL (X : BridgeL σ) : Links σ where
  scNtfn := X.scNtfnBack
  ntfnSc p _ z sc y k h1 h2 h3 := by
    obtain ⟨y', k', h3', e⟩ := X.ntfnScB p z sc h1 h2
    rw [h3] at h3'
    cases h3'
    exact e
  noIdleSc sc n := by
    rintro ⟨sl, hh, hc⟩ hsc
    have hs : sc = σ.idleSc := hsc.trans X.hidle.symm
    subst hs
    refine X.idleOut (default : Irq) sl (.schedContextCap σ.idleSc n) ?_ ?_
    · have h : Fl4Proofs.P3.SInvU.capAt σ sl = some (.schedContextCap σ.idleSc n) := by
        unfold Fl4Proofs.P3.SInvU.capAt
        unfold capsOfState at hc
        rcases hh with ⟨t, ht⟩ | ⟨r, cs, hk, hwf⟩
        · rw [ht] at hc ⊢
          simpa [Fl4Proofs.P3.SInvU.capView, capOf] using hc
        · rw [hk] at hc ⊢
          simpa [Fl4Proofs.P3.SInvU.capView, capOf, hwf] using hc
      exact h
    · simp [Fl4Proofs.P3.SInvU.covR, Fl4Proofs.P3.SInvU.capRng, objRefs]
  yl := ⟨fun sc y k t h1 h2 => X.sv.scYieldFrom sc y k t h1 h2, by
    obtain ⟨T, C, m, hY, hT⟩ := X.yld
    intro t x sc hk hs
    obtain ⟨tt, htt, rfl⟩ := hT t x hk
    obtain ⟨x0, hk0, hx0⟩ := hY.tcb tt htt
    rw [hk] at hk0
    cases hk0
    have hne : m (Fl4Proofs.P1.yieldA tt) ≠ 0#u64 := by
      intro h0
      rw [hs] at hx0
      simp [Fl4Proofs.P3.Notif.optRef, h0] at hx0
    obtain ⟨-, y, n, hy, hf⟩ := hY.toSc tt htt hne
    have hv : (m (Fl4Proofs.P1.yieldA tt)).bv = sc := by
      rw [hs] at hx0
      simp [Fl4Proofs.P3.Notif.optRef, hne] at hx0
      exact hx0.symm
    exact ⟨y, n, hv ▸ hy, hf⟩⟩

end

end Fl4Proofs.P4
