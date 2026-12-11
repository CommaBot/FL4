import Fl4ProofsA64.P1.S1aCSendV
import Fl4ProofsA64.P1.S1aCurRunEnt
import Fl4ProofsA64.P1.S1aRvEnt

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **a user step keeps the chain** (`WritesIn st s s' (· ∈ U)` under `UserOK U`), field by field.

A *user step* writes only words of `U` (`UserOK`: outside the TCBs and nodes, off `Ω`, off every endpoint and notification). Which
of the entry-chain facts survive it, as proved here (`ArmNPost.ofUser` builds the `ArmNPost` bundle that `S1aChainD.ofArmN`
turns into `S1aChain ∧ DelIn`):

* **`RvSt.ofUser`**: every thread's `STATE` / `RUN_VCPU` word kept, hence [J] `RunVcpuInv` for any `WritesIn U` step (`RunVcpuInv.userWr` is one word).
* **`OSKeep.ofUser`**: every `OS` slot word kept (a `CapW` word is a TCB low word or an `Ω` word).
* **`VsKeep.ofUser`**, **`TabKeepOrZero.ofUser`**, **`ArmVsK.ofUser`**: the `VsR` words (page-table words and the ASID table) are `Ω` words
  (`VrOK.om`), so kept.
* **`VKeep.ofUser`**: the words `VcTy` reads are kept (VCPU words are `Ω` words, the TCB link words and the buffer slot's cap words are TCB fields).
* **`BlkOK`** by `bufw_xfer` (`UserOK.usrW`), `IrqN` by `IrqN.ofK`, `XC` / `XV` by `XC.keep` / `XV.keep`, `CurRun` by `CurRun.user`.
* **`ArmNPost.ofUser`** / **`S1aChainD.ofUser`**: all of the above, plus the one residual premise.
* **`S1aUserStep.entry`**: `S1aChainD`, `UserOK`, `CurRun`, `idle ≠ cur`, `RunVcpuInv` at the state after the user step.

**Not proved: `SysL ∧ SymL` at the post state ([S] `hSY`, the only residual premise).** Every `SysL`-after-a-write lemma
(`SysL.df`, `SysL.dfB`, `SysL.dfT(X)`, `SysL.dfMDU`) takes a footprint inside `DfW ∨ Bw`, and `Bw` is forced into `Ω \ frame` or an `IPC_BUFFER`
word (`dfT`'s `hBw`), or into the run frame `FrBw` (`RunW`); a `UserOK` word is off `Ω`, so no existing lemma covers it. A user-word variant of
`SysL.dfTX` (a third `hBw` disjunct "off `Ω`, outside the objects", the proof of the other fields unchanged) is the missing piece; it
is an edit of `MdbLiveX` (Track B), not a leaf.

**Named premises**: [S] `hSY` (`SysL ∧ SymL` after the step). Everything else from the chain `D`, `UserOK` and [J] `RunVcpuInv`. `SysPlace`
(`extra`, `slot`) is the next entry's per-run argument; it is not produced here.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A user step keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem RvSt.ofUser {T Cs Ω : Set U64} {s s' : S} (hTp : TcbPlaced T) (hU : UserOK st T Cs Ω H U s)
    (w : WritesIn st s s' (fun b => b ∈ U)) : RvSt st T s s' := fun y hy =>
  ⟨by rw [stA_eq]
      exact w.mem_eq (field_aligned (K := 3328#u64) (hTp y hy) (by simp) (by simp))
        (fun hb => out_ne_field (hU _ hb).1 hy (hTp y hy) (K := 3328#u64) (by simp) rfl),
    w.mem_eq (field_aligned (K := 3672#u64) (hTp y hy) (by simp) (by simp))
      (fun hb => out_ne_field (hU _ hb).1 hy (hTp y hy) (K := 3672#u64) (by simp) rfl)⟩

/-- **[J] `RunVcpuInv` along a user step.** -/
theorem RunVcpuInv.ofUser {T Cs Ω : Set U64} {s s' : S} (hRV : RunVcpuInv st T s) (hTp : TcbPlaced T)
    (hU : UserOK st T Cs Ω H U s) (w : WritesIn st s s' (fun b => b ∈ U)) : RunVcpuInv st T s' :=
  hRV.rvSt (RvSt.ofUser hTp hU w)

/-- **A user step keeps every `OS` slot word.** -/
theorem OSKeep.ofUser {T Cs Ω Sg : Set U64} {s s' : S} (hO : OSOK T Ω Sg OS) (hTp : TcbPlaced T)
    (hU : UserOK st T Cs Ω H U s) (w : WritesIn st s s' (fun b => b ∈ U)) : OSKeep st OS s s' :=
  OSKeep.of_writes hO w fun b hb hbU => by
    rcases hb with ⟨t, ht, K, hK, e⟩ | ⟨hΩ, -⟩
    · exact out_ne_field (hU _ hbU).1 ht (hTp t ht) (K := K) (by omega) (congrArg UScalar.val e).symm
    · exact (hU _ hbU).2.1 hΩ

/-- **A user step keeps the `VsR` words** (they are `Ω` words, `VrOK.om`). -/
theorem VsKeep.ofUser {T Cs Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub' Pt' : Set U64} {kb : U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc Ub' kb Pt') (hU : UserOK st T Cs Ω H U s)
    (w : WritesIn st s s' (fun b => b ∈ U)) : VsKeep st kb Pt' s s' := fun b hb =>
  w.mem_eq (hvr.al b hb) (fun hbU => (hU _ hbU).2.1 (hvr.om b hb))

/-- **A user step keeps the ASID-table words** (`TabKeepOrZero`, `VrOK.om` through `AsW`). -/
theorem TabKeepOrZero.ofUser {T Cs Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub' Pt' : Set U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc Ub' (L.ksb s) Pt') (hU : UserOK st T Cs Ω H U s)
    (w : WritesIn st s s' (fun b => b ∈ U)) : TabKeepOrZero st s s' :=
  ⟨w.1, fun j => Or.inl (by
    rw [w.1]
    exact w.mem_eq (hvr.al _ (Or.inr ⟨AtOff j, (AtOff.v j).1, (AtOff.v j).2.1, (AtOff.v j).2.2, rfl⟩))
      (fun hbU => (hU _ hbU).2.1 (hvr.om _ (Or.inr ⟨AtOff j, (AtOff.v j).1, (AtOff.v j).2.1, (AtOff.v j).2.2, rfl⟩))))⟩

/-- **A user step keeps the words `VcTy` reads.** -/
theorem VKeep.ofUser {T Cs Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub' : Set U64} {s s' : S}
    (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub' s) (hTp : TcbPlaced T) (hU : UserOK st T Cs Ω H U s)
    (w : WritesIn st s s' (fun b => b ∈ U)) : VKeep st T Vc s s' := by
  have kT : ∀ t ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K k1 k2 => w.mem_eq (field_aligned (hTp t ht) k1 k2)
      (fun hb => out_ne_field (hU _ hb).1 ht (hTp t ht) k1 rfl)
  refine { ksb := w.1
           vc := (fun b hb => w.mem_eq (hTy.w hb).1 (fun hbU => (hU _ hbU).2.1 (hTy.w hb).2.1))
           bnd := (fun t ht => kT t ht _ (by simp) (by simp))
           run := (fun t ht => kT t ht 3672#u64 (by simp) (by simp))
           cap := (fun t ht => Or.inl ?_) }
  have e0 : L.mem s' (sbWordA t) = L.mem s (sbWordA t) := by
    rw [sbWordA_eq]; exact kT t ht 64#u64 (by simp) (by simp)
  have e8 : L.mem s' (wa (sbWordA t) 8#u64) = L.mem s (wa (sbWordA t) 8#u64) := by
    rw [sbWordA8_eq]; exact kT t ht 72#u64 (by simp) (by simp)
  rw [DPF.slot_cap_dec, DPF.slot_cap_dec, e0, e8]

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The `ArmNPost` of a user step** (module docstring; [S] `hSY`). -/
theorem ArmNPost.ofUser {s s' : S} (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (w : WritesIn st s s' (fun b => b ∈ U))
    (hSY : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') :
    ArmNPost st H Cs OS Vc ia ie Ac s s' := by
  have h := D.ch.blk
  obtain ⟨Q, Rq, q⟩ := h.1
  have hTp : TcbPlaced H.tcbs := q.tcbs
  have hUs := UserOK.usrW hU h
  have hb' : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' :=
    (bufw_xfer (U := U) h hUs (w.mono fun x hx => Or.inr hx)).1
  have k : OSKeep st OS s s' := OSKeep.ofUser D.I.del.os hTp hU w
  have tk : TabKeepOrZero st s s' := TabKeepOrZero.ofUser D.I.del.vr hU w
  have vs : ArmVsK st H OS Vc s s' := ⟨w.1, fun _ _ hvr _ => VsKeep.ofUser hvr hU w⟩
  have xc : XC st OS Vc s s' := ⟨ApMap.keep k, ⟨fun v => v.keepO k, CapSrc.ofOSK k⟩, tk⟩
  have xv : XV st H OS Vc s s' := XV.keep vs k
  have Q' := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) hSY ⟨Ac, hb'⟩ xc vs.toVs
  exact ⟨⟨Q'.1, Q'.2, vs, k⟩, hb', xc, xv, VKeep.ofUser D.I.vty hTp hU w, IrqN.ofK D.I rfl w.1 D.I.irq k⟩

/-- **The chain with `DelIn` after a user step** (module docstring; [S] `hSY`). -/
theorem S1aChainD.ofUser {s s' : S} (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (w : WritesIn st s s' (fun b => b ∈ U))
    (hSY : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') :
    ∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s' :=
  S1aChainD.ofArmN D (ArmNPost.ofUser D hU w hSY)

/-- **The entry facts after a user step**: the chain with `DelIn`, `UserOK`, `CurRun`, `idle ≠ cur` and [J] `RunVcpuInv`
(`SysPlace` is the next entry's per-run argument). -/
theorem S1aUserStep.entry {s s' : S} (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s)
    (w : WritesIn st s s' (fun b => b ∈ U))
    (hSY : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s') :
    (∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s') ∧ UserOK st H.tcbs Cs H.omega H U s' ∧ CurRun st s' ∧
      L.idleW s' ≠ L.curW s' ∧ RunVcpuInv st H.tcbs s' := by
  obtain ⟨Q, Rq, q⟩ := D.ch.blk.1
  have k := CurKeep.ofUser q hU w
  refine ⟨S1aChainD.ofUser D hU w hSY, hU.ksb w.1, CurRun.user D.ch.blk hU w hC, ?_,
    RunVcpuInv.ofUser hRV q.tcbs hU w⟩
  rw [k.1, k.2.1]; exact ni

end Fl4ProofsA64.P1.W7.R.ST
