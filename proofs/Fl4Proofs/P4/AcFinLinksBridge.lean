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
| `Links.noIdleSc` (no available cap names `idleScPtr`) | `SInvAV.idleSc : IdleScOutV` (`P3/SpecInvViH`: no cap's `covR` contains `σ.idleSc`) plus **[B] boot-invariant** `σ.idleSc = idleScPtr` (boot: `σ1_idleSc`; kept by `SInvL.idleP_kentry` / `idleP_kcall`) |
| `RootAlignedA` | `Vs.VsRel` + `Vs.PoolsIn` (pool entries ∈ `L4`) + `Vs.PtPlaced` (`Vs.TopPlaced.pt`, `P3/VsTop`; defs in `P3/VsRel`, `P3/VsPt`): `RootAlignedA.ofVs` |
No premises beyond those named here.
-/
import Fl4Proofs.P4.AcFinLinks
import Fl4Proofs.P4.AcVsRootAl
import Fl4Proofs.P3.SchedValid
import Fl4Proofs.P3.SpecInvSlNK
import Fl4Proofs.P3.ScYield
import Fl4Proofs.P3.SpecInvUtN8
import Fl4Proofs.P3.SpecInvViH
import Fl4Proofs.P3.VsRel
import Fl4Proofs.P3.SpecInvSlC
import Fl4Proofs.P3.VsPt

open Aeneas Aeneas.Std

namespace Fl4Proofs.P4

open Fl4Spec

noncomputable section

/-- **`RootAlignedA` from the VSpace relation** (x86 P3 `Vs`): an ASID pool's native entry is a PML4 of `L4` (`PoolsIn`), and the tables
are 4 KiB aligned (`PtPlaced`, part of `Vs.TopPlaced`). -/
theorem RootAlignedA.ofVs {σ : State Unit} {P L4 L3 L2 L1 : Set U64} {m : U64 → U64} {ksb : U64}
    (hR : Fl4Proofs.P3.Vs.VsRel P m ksb σ) (hPI : Fl4Proofs.P3.Vs.PoolsIn P L4 m)
    (hPl : Fl4Proofs.P3.Vs.PtPlaced L4 L3 L2 L1) : RootAlignedA σ := by
  intro hi pl ko r htab hk hpe
  obtain ⟨hi', hlt, hhi⟩ : ∃ hi' : U64, hi'.val < 2048 ∧ Fl4Spec.ucast 11 hi'.bv = hi := by
    refine ⟨⟨BitVec.setWidth 64 hi⟩, ?_, ?_⟩
    · show (BitVec.setWidth 64 hi).toNat < 2048
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le hi.isLt (by decide))]
      exact hi.isLt
    · unfold Fl4Spec.ucast
      simp
  have h1 := hR.table hi' hlt
  rw [hhi, htab] at h1
  have hw0 : m (Fl4Proofs.P3.Vs.atA ksb hi') ≠ 0#u64 := by
    intro h0
    simp [Fl4Proofs.P3.Notif.optRef, h0] at h1
  have hwpl : (m (Fl4Proofs.P3.Vs.atA ksb hi')).bv = pl := by
    simp [Fl4Proofs.P3.Notif.optRef, hw0] at h1
    exact h1.symm
  have hP := hR.tmem hi' hlt hw0
  obtain ⟨f, hkf, hf⟩ := hR.pool _ hP
  rw [hwpl, hk] at hkf
  cases hkf
  obtain ⟨lo, hlo⟩ := hpe
  obtain ⟨lo', hlt', hlo'⟩ : ∃ lo' : U64, lo'.val < 512 ∧ Fl4Spec.ucast 9 lo'.bv = lo := by
    refine ⟨⟨BitVec.setWidth 64 lo⟩, ?_, ?_⟩
    · show (BitVec.setWidth 64 lo).toNat < 512
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le lo.isLt (by decide))]
      exact lo.isLt
    · unfold Fl4Spec.ucast
      simp
  have h2 := hf lo' hlt'
  rw [hlo'] at h2
  rw [h2] at hlo
  have he0 : m (Fl4Proofs.P3.Vs.peA (m (Fl4Proofs.P3.Vs.atA ksb hi')) lo') ≠ 0#u64 := by
    intro h0
    simp [Fl4Proofs.P3.Notif.optRef, h0, Fl4Spec.nativeAsidRoot] at hlo
  simp only [Fl4Proofs.P3.Notif.optRef, he0, if_false, Fl4Spec.nativeAsidRoot] at hlo
  have hnat : m (Fl4Proofs.P3.Vs.peA (m (Fl4Proofs.P3.Vs.atA ksb hi')) lo') &&& 1#u64 = 0#u64 := by
    by_cases hb : (m (Fl4Proofs.P3.Vs.peA (m (Fl4Proofs.P3.Vs.atA ksb hi')) lo')).bv &&& 1 = 0
    · exact UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat hb)
    · rw [if_neg hb] at hlo; cases hlo
  have hb : (m (Fl4Proofs.P3.Vs.peA (m (Fl4Proofs.P3.Vs.atA ksb hi')) lo')).bv &&& 1 = 0 := by
    by_contra hb
    rw [if_neg hb] at hlo; cases hlo
  rw [if_pos hb] at hlo
  have hr := Option.some.inj hlo
  have hin := hPI _ hP lo' hlt' he0 hnat
  have hal := hPl _ (Or.inl hin)
  rw [← hr]
  unfold isAligned pml4Bits tableSize
  exact Nat.dvd_of_mod_eq_zero hal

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
  /-- x86 P3: `JAtZ.xtop`'s VSpace parts: `VsRel`, `PoolsIn` and `PtPlaced` (of `Vs.TopPlaced`) over the ghost sets `P`, `L4`..`L1`. -/
  vs : ∃ (P L4 L3 L2 L1 : Set U64) (m : U64 → U64) (ksb : U64), Fl4Proofs.P3.Vs.VsRel P m ksb σ ∧
    Fl4Proofs.P3.Vs.PoolsIn P L4 m ∧ Fl4Proofs.P3.Vs.PtPlaced L4 L3 L2 L1
  /-- **[B] boot-invariant**: the idle SC pointer is the constant `idleScPtr`. Holds at boot (`σ1_idleSc`, `P3/JBoot1St`) and is kept by every
  top-level kernel step, which never writes `idleSc` (`SInvL.idleP_kentry`, `SInvL.idleP_kcall`, `P3/SpecInvSlC`: `idleP y.2 = idleP σ`), so it
  is a boot premise carried by the top-level theorem, not an entry fact. -/
  hidle : σ.idleSc = idleScPtr

/-! ### `idleSc_preserved`: the frame lemma behind the `[B] boot-invariant` `hidle`

Every top-level kernel step keeps `σ.idleSc` (`SInvL.idleP_kentry` / `idleP_kcall`, from P3's `isk_fl4KernelEntrySyscall` /
`isk_fl4CallKernel`), so `σ.idleSc = idleScPtr`, true at boot (`σ1_idleSc`), holds at every kernel entry. A witness discharges `hidle`
with `σ1_idleSc` (and these) rather than assuming it. -/

theorem idleSc_preserved_kentry {rep : Bool} {c : Syscall} {σ : State Unit} {y : Unit × State Unit}
    (hy : y ∈ ((fl4KernelEntrySyscall (Z := Unit) rep c) σ).1) : y.2.idleSc = σ.idleSc :=
  congrArg Prod.snd (Fl4Proofs.P3.SInvL.idleP_kentry hy)

theorem idleSc_preserved_kcall {rep : Bool} {ev : Event} {σ : State Unit} {y : Unit × State Unit}
    (hy : y ∈ ((fl4CallKernel (Z := Unit) rep ev) σ).1) : y.2.idleSc = σ.idleSc :=
  congrArg Prod.snd (Fl4Proofs.P3.SInvL.idleP_kcall hy)

/-- `hidle` after a top-level step: the `[B]` invariant is inductive. -/
theorem hidle_kentry {rep : Bool} {c : Syscall} {σ : State Unit} {y : Unit × State Unit} (h : σ.idleSc = idleScPtr)
    (hy : y ∈ ((fl4KernelEntrySyscall (Z := Unit) rep c) σ).1) : y.2.idleSc = idleScPtr :=
  (idleSc_preserved_kentry hy).trans h

theorem hidle_kcall {rep : Bool} {ev : Event} {σ : State Unit} {y : Unit × State Unit} (h : σ.idleSc = idleScPtr)
    (hy : y ∈ ((fl4CallKernel (Z := Unit) rep ev) σ).1) : y.2.idleSc = idleScPtr :=
  (idleSc_preserved_kcall hy).trans h

variable {σ : State Unit}

theorem RootAlignedA.ofBridgeL (X : BridgeL σ) : RootAlignedA σ := by
  obtain ⟨P, L4, L3, L2, L1, m, ksb, h1, h2, h3⟩ := X.vs
  exact RootAlignedA.ofVs h1 h2 h3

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
