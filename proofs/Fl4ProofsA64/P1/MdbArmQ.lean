/-
P1 (aarch64, gen 132): **the entry record's arm facts on the MakePool and Assign posts** (Architect ruling of gen 132,
item 1).

* MdbPoolA's **`ArmQ`** (`SysL ∧ SymL ∧ BlkOK` over some heap `H'`, slot set `OS'` and active SCs, carrying the decode
  state's `VcCap`, `PoolOff` and `PoolNamed`) is the post of MakePool's widened lemmas (MdbPoolA's `finWE` / `finE` /
  `vspace.decode.makePoolLE` / `syscall.decode_invocation.makePoolLE`; the old `finW` / `makePoolLP` are projections).
* ASIDPool Assign: MdbAsidA's `AsgPost` (the state block's base, the ASID-table words at a `VrOK` placement, every `OS`
  cap kept or a VSpace root cap before and after) from the widened `vspace.decode.assignLW` /
  `syscall.decode_invocation.assignLW` (the old `assignL` / `assign_sysL` are projections); here **`AsgPost.vcCap`**,
  **`AsgPost.poolOff`**, **`AsgPost.poolNamed`** and the arm **`syscall.decode_invocation.assignQ`** (to `ArmQ` at
  the decode's own heap and slots; `hvr` is the entry record's `DelIn.del.vr`).

Named premises: none. Case facts: none new (`PoolOff`, `PoolNamed` as ruled).
-/
import Fl4ProofsA64.P1.MdbPoolA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- `VcCap` after Assign: a cap is kept or a VSpace root cap (no VCPU cap). -/
theorem AsgPost.vcCap {s s' : S} (Ap : AsgPost st H OS s s') (V : VcCap st Vc OS s) : VcCap st Vc OS s' := by
  intro y hy
  rcases Ap.cap y hy with e | ⟨-, hK⟩
  · rw [e]; exact V y hy
  · rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> exact fun _ h' => by cases h'

/-- `PoolOff` after Assign: the table words and the state block's base are kept. -/
theorem AsgPost.poolOff {s s' : S} (Ap : AsgPost st H OS s s')
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hPO : PoolOff st H Cs OS s) :
    PoolOff st H Cs OS s' := by
  intro j
  have h0 := hPO j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [Ap.ksb, Ap.tab hvr j]
  refine (WP.spec_ok _).2 fun hne asid => ?_
  have w := (WP.spec_ok _).1 h0 hne asid
  exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb Ap.ksb w.ks⟩

/-- `PoolNamed` after Assign: the table words are kept, and an `AsidPool` cap is no VSpace root cap. -/
theorem AsgPost.poolNamed {s s' : S} (Ap : AsgPost st H OS s s')
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hPN : PoolNamed st OS s) :
    PoolNamed st OS s' := by
  intro j
  have h0 := hPN j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [Ap.ksb, Ap.tab hvr j]
  refine (WP.spec_ok _).2 fun hne => ?_
  obtain ⟨y, hy, b, hc⟩ := (WP.spec_ok _).1 h0 hne
  refine ⟨y, hy, b, ?_⟩
  rcases Ap.cap y hy with e | ⟨hK, -⟩
  · rw [e, hc]
  · rw [hc] at hK
    rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- **The `AsidPool` arm of `decode_invocation` at ASIDPool Assign to `ArmQ`** (module docstring). -/
theorem syscall.decode_invocation.assignQ {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool pptr abase) blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.assignLW D P B Y hPO a hl len blk call don fp buf) fun _ h =>
    ⟨H, OS, h.1.1, h.1.2, ⟨Ac, h.2.1⟩, h.2.2.vcCap, fun _ => h.2.2.poolOff hvr hPO, h.2.2.poolNamed hvr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
