/-
P1 (aarch64, gen 103): **MdbScP's `VcCap Vc` (every VCPU cap names a VCPU of the ghost set `Vc`), flat beside
`SysL`** (Architect ruling of 2026-11-29 04:36Z, item 1 case 2 and item 2): its producers.

* **The CNode ops**: **`syscall.decode_invocation.cnode_vcc`** (MdbCapI's `cnode.decode.cnode_ciA` at
  `VcCapP.al`: a copied / minted / moved VCPU cap is a range key alike its source, so the same VCPU).
* **Retype**: **`UtEnd.vc`** — at the creation's end `VcCap` holds over `Vc ∪ NewVc` (**`NewVc`**: the creation bases
  of a type-12 retype, `ArmVcpu`, objects.rs `create_object`); the source keeps an untyped, the other kept slots their
  caps. The kept VCPUs are named by `Vc` itself; the ruling's reset form `Vc \ RegionD` (a kept VCPU cap's base is off
  the reset region, MdbBufH's `reset_base_off`) is not stated here (handoff §107, owed).
* **The deletion**: **`VcCap.of_domQ`** — a `DomQ` state whose finaliser class `K` has no VCPU cap outside `Vc`, whose
  IRQ-node slots hold notifications or `Null` (`IrqN`) and whose domain holds every other `OS` slot, has `VcCap`
  (`ZS`'s VCPU clause); **`cdt.revoke.vcCap`** (the revoke's `DelQ` post, `cdt.revoke.delQ`).

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbLiveY
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}

/-! ## The CNode ops -/

section cn
variable {A : Type _} {ar : machine.Arch A}

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation` keep `VcCap`** (module docstring). -/
theorem syscall.decode_invocation.cnode_vcc {U Ac : Set U64} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hV : VcCap st Vc OS s)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => VcCap st Vc OS s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  exact syscall.decode_invocation.cnodeG hV a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_ciA (fun ha hf h => VcCapP.al ha hf h) P.os P.win q P.ty B.sys.stz.1.1 hV a hl cap hc P.ext)

end cn

/-! ## Retype -/

/-- The creation bases of a type-12 (`ArmVcpu`) retype. -/
def NewVc (nt aligned us win : U64) : Set U64 :=
  {v | nt.val = 12 ∧ ∃ j, j < win.val ∧ v = bjA aligned (zA nt.val us) j}

/-- **`VcCap` at the creation's end over `Vc ∪ NewVc`** (module docstring). -/
theorem UtEnd.vc {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (C0 : VcCap st Vc OS s0)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    VcCap st (Vc ∪ NewVc nt aligned us win) OS1 s' := by
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact VcCapP.ut _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro v hc
    obtain ⟨h12, rfl⟩ := newCapA_vcpu U.A.hn hc
    exact Or.inr ⟨h12, j, hj, rfl⟩
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact VcCapP.mono Set.subset_union_left (C0 x (U.os x hx))

/-! ## The deletion -/

variable {D : Set U64} {K : capability.Cap → Prop}

/-- A `ZQ` cap names a VCPU of `Vc` when `K` does. -/
theorem zq_vcCapP {T : Set U64} {I Is y : U64} {c : capability.Cap} (hKV : ∀ c, K c → VcCapP Vc c)
    (h : ZQ K Vc D Scs T I Is y c) : VcCapP Vc c := by
  rintro v rfl
  rcases h with ⟨hz, -⟩ | hk
  · simp [ZS, ZT, ZN, ZL, TrivK, EpNtRp] at hz
    exact hz
  · exact hKV _ hk v rfl

/-- **`VcCap` from the domain class** (module docstring). -/
theorem VcCap.of_domQ {T : Set U64} {I Is kb : U64} {s : S} (h : DomQ st K Vc D Scs T I Is s)
    (hKV : ∀ c, K c → VcCapP Vc c) (hN : IrqN st kb s) (hD : ∀ y ∈ OS, ¬ IslN kb y → y ∈ D) : VcCap st Vc OS s := by
  intro y hy
  have hc := capA_eq (st := st) s y
  by_cases hI : IslN kb y
  · obtain ⟨i, hi, rfl⟩ := hI
    rintro v e
    rcases hN i hi _ hc with ⟨n, b0, b1, b2, h'⟩ | h' <;> rw [h'] at e <;> cases e
  · exact zq_vcCapP hKV (h y (hD y hy hI) _ hc)

section rv
variable {A : Type _} {ar : machine.Arch A} {Pt : Set U64} {Ty : S → Prop}

/-- **`cdt.revoke` from a `DelQ` state ends with `VcCap`** (`cdt.revoke.delQ`'s post, `VcCap.of_domQ`). -/
theorem cdt.revoke.vcCap {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hKV : ∀ c, K c → VcCapP Vc c) (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ VcCap st Vc OS r.2.1 ⦄ :=
  WP.spec_mono (cdt.revoke.delQ E hK hTy hKL hDall Q hx) fun _ h =>
    ⟨h.1.sys, VcCap.of_domQ h.1.dom hKV h.1.irq hDall⟩

end rv

end ST
end R
end W7

end

end Fl4ProofsA64.P1
