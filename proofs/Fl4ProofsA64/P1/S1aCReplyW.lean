/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 4): **the Reply walk's bundle**.

* **`RpW s0 s`**: `SysL ∧ SymL ∧ BlkOK` at `s` and MdbXferQ's carry `XC ∧ XV` and slot fact `XferSlots` from `s0`.
* **`RpW.dmdK`**: a `DMD p` step (`p` named at `s` off the idle area) with `BlkOK` at its end keeps `RpW` (S1aCReplyRm's
  `SysL.dfMDOr`, MdbXferQ's `FootD.oskTabV`).
* **`SysPlace.ofXfer`**: the decode's placement at a later state whose slots are a transfer's (S1aCXferTy's
  `SlotTy.ofXfer`), the kernel base kept.

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCXferTy

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The Reply walk's bundle** (module docstring). -/
structure RpW (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s0 s : S) : Prop where
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  xc : XC st OS Vc s0 s
  xv : XV st H OS Vc s0 s
  xs : XferSlots st OS s0 s

theorem RpW.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s) :
    RpW st H Cs OS Vc ia ie Ac s s :=
  ⟨B, Y, h, XC.refl s, XV.refl s, XferSlots.refl s⟩

theorem RpW.ksb {s0 s : S} (R : RpW st H Cs OS Vc ia ie Ac s0 s) : L.ksb s = L.ksb s0 := R.xv.1.1

/-- **A `DMD p` step keeps the bundle** (module docstring). -/
theorem RpW.dmdK {Vc' Ub Pt : Set U64} {p : U64} {s0 s s' : S} (R : RpW st H Cs OS Vc ia ie Ac s0 s)
    (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hc0 : 0#u64 ∈ Cs)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt) (hks : HeapKsOff H (L.ksb s0))
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : RpW st H Cs OS Vc ia ie Ac s0 s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := R.blk.1
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt := by rw [R.ksb]; exact hvr
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  obtain ⟨k, t, v⟩ := FootD.oskTabV (Vc := Vc) hH hO hSA hvr' hks' R.sys.ly.ksw hc0 q R.blk.2.2.2.2.sub
    (fun e he => he) d.w
  obtain ⟨S', Y'⟩ := SysL.dfMDOr (Xq := ∅) hH hO R.blk hSA hp R.sys d
  exact ⟨⟨S', Y', b, R.xc.trans (XC.keep k t), R.xv.trans (XV.keep v k), R.xs.keep fun z hz => k.capA hz⟩, k⟩

/-- **The decode's placement after a transfer** (module docstring). -/
theorem SysPlace.ofXfer {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s s' : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hm : MdbS st OS s') (X : XferSlots st OS s s')
    (hk : L.ksb s' = L.ksb s) : SysPlace st H Cs H.frame Rp Nt OS s' extra slot :=
  ⟨P.heap, P.os, P.win, SlotTy.ofXfer P.os P.ty hm X, P.core0, P.ext, P.src, P.slotw, by rw [hk]; exact P.wu⟩

end Fl4ProofsA64.P1.W7.R.ST
