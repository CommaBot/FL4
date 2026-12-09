/-
P1 (aarch64, Wave 19 slot 2, layer B base): **the deletion-passing arm post `ArmInPost` and its closure into `S1aKX`**.

The arms that install a capability (`install_tcb_cap`: delete the old cap, insert the new one) do not satisfy `OSKeep`, so S1aChain's
`ofKeep` / `ofXfer2` / `ofImage` (and `S1aChainD.ofArm{N,V,T,Cn,VC}K`) do not apply. Their R2 only exists at other witnesses
(`S1aDelKt.ex`: `S1aR2Ex`, `HvRt` may shrink), which `S1aKX` (S1aKXD) quantifies.

* **`ArmInPost Ty s q`**: `ArmQIAt ∧ TabKeepOrZero ∧ VsZ` (the walk's `ArmQIAt` / `ArmVsZ` pieces), `BlkOK` at the run's `Ac`, `FrUb`, `IrqN`, `Ty q`,
  `VcTy` carried, the separation `S1aKtUt`, and `S1aR2Ex` (R2 at some witnesses, `Pt Kt n` fixed).
* **`S1aChain.ofDel`**: the chain at those witnesses (`ofKeep`'s proof with `EdgeKeepOn.ofVsZ` for `VsKeep`, R2 and the separation given);
  **`DelIn.ofArmIn`**: `DelIn` at `q` (`ofCarryTy`'s with the post's `FrUb` / `IrqN` / `Ty q` / `VcTy`); **`S1aChainD.ofArmInX`**: both, into `S1aKX`.
Named premises: none. No [J]/[W]/[S]; no `∀ σ` hook. New file only.

W20 arm notes (status at Wave 21: `SetTimeoutEndpoint` is done, S1aCArmIT's `tmo_armIn`; `SetSchedParams` is not: `VcTy` across its scheduling tail
needs the `OWNER_CPU`-only footprint, S1aCArmIT's docstring. The instances build `ArmInPost` through a `Φ`-carrying
`ssp_phi` / `tcbInstall_phi` walk with `Φ := S1aDelKt ∧ VsZ ∧ DelR`):
* `FinKZ` is not needed at the chain's `(K, Ty)`: `ssp_ktZ` / `tcbInstall_ktZ` derive the `S2Q`-class `finKZ` from `HiDelTyR.ofR2` (after `R.activePools`);
  `Ty q`, `FrUb`, `IrqN`, `VcCap` come from `install_tcb_cap.delR` (MdbInsJ, no `hKZ` / `hPI`).
* `PoolIdx st OS s` is not an [S]: `D.ch.r2.poolCaps.toIdx` (S1aR2Assign `S1aPoolCaps.toIdx`). `cs` (`scA (curW s) ≠ 0`) likely follows from
  `D.bxi.2.1.resume D.act` as S1aCTcbPmV's `prio_armT`; `mcp` is `SnMcp`. The only fact left for SetSchedParams is `fh` (old fault-handler slot `NullOrEp`).
* The R2 half of `ArmInPost` needs the [P] premise `hPl : ArchPlat ar` and `n = hPl.ipa` (`S1aDelKt` is stated at `hPl.ipa`).
-/
import Fl4ProofsA64.P1.S1aKXD
import Fl4ProofsA64.P1.S1aStepR2
import Fl4ProofsA64.P1.S1aKtLvCol
import Fl4ProofsA64.P1.S1aCTcbSusV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **The post of an arm that deletes and installs capabilities** (module docstring). -/
def ArmInPost (Ty : S → Prop) (H : Heap) (Cs OS Vc Uq Pt Kt : Set U64) (n : U64) (ia ie : Nat) (Ac : Set U64)
    (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ VsZ st (L.ksb s) Pt s q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ FrUb st Uq OS q ∧
    IrqN st (L.ksb q) q ∧ Ty q ∧
    (VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s → VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq q) ∧
    S1aKtUt st OS Kt q ∧ S1aR2Ex st H OS Pt Kt n q

/-- **An `ArmInPost` keeps the kernel block base** (the `TabKeepOrZero` clause). -/
theorem ArmInPost.ksb {s q : S} (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q) : L.ksb q = L.ksb s :=
  P.1.2.1.1

/-- **An `ArmInPost` keeps the chain, at the witnesses of its R2** (`S1aChain.ofKeep` with `VsZ` for `VsKeep`). -/
theorem S1aChain.ofDel {s q : S}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q) :
    ∃ (Pp' Tb' Hr' Te' : Set U64) (Lv' Re' bits' : U64 → Nat) (Ub' : Set U64), Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp' Tb' Hr' Te' Kt Lv' Re' bits' KLv n ia ie Ac q := by
  obtain ⟨⟨arm, tab, vz⟩, blk, fu, -, -, -, kt, Pp', Tb', Hr', Te', Lv', Re', bits', R'⟩ := P
  obtain ⟨Ub', hsub, hC, hK⟩ := S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col)
  exact ⟨Pp', Tb', Hr', Te', Lv', Re', bits', Ub', hsub,
    { del := by rw [tab.1]; exact C.del
      fu := fu
      vcc := arm.2.2.2.1 C.vcc
      sys := arm.1
      sym := arm.2.1
      blk := blk
      hc0 := C.hc0
      ts := C.ts
      hks := by rw [tab.1]; exact C.hks
      col := hC
      kc := hK
      df := arm.devFr C.df
      r2 := R'
      sep := kt
      hik := C.hik.keep ⟨EdgeKeepOn.ofVsZ C.r2 vz, arm.hiRoots C.r2.highHeaders⟩ }⟩

/-- **An `ArmInPost` keeps `DelIn`** (`DelIn.ofCarryTy` with the post's own `FrUb` / `IrqN` / `Ty q` / `VcTy`). -/
theorem DelIn.ofArmIn {s q : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q) : DelIn st ar H Cs OS Vc Uq Pt K Ty q := by
  obtain ⟨⟨arm, tab, -⟩, -, fu, irq, ty, vt, -⟩ := P
  exact
    { del := by rw [tab.1]; exact I.del
      fin := by rw [tab.1]; exact I.fin
      tyk := by rw [tab.1]; exact I.tyk
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := vt I.vty
      ty := ty
      irq := irq
      vcc := arm.2.2.2.1 I.vcc
      fu := fu }

/-- **An `ArmInPost` closes the chain with `DelIn` and the kernel base kept, into `S1aKX`.** -/
theorem S1aChainD.ofArmInX {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmInPost st Ty H Cs OS Vc Uq Pt Kt n ia ie Ac s q) :
    S1aKX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s q := by
  obtain ⟨Pp', Tb', Hr', Te', Lv', Re', bits', Ub', hs, c⟩ := D.ch.ofDel P
  exact ⟨Pp', Tb', Hr', Te', Lv', Re', bits', Ub', hs, ⟨c, DelIn.ofArmIn D.I P⟩, P.ksb⟩

end Fl4ProofsA64.P1.W7.R.ST
