/-
P1 (aarch64, gen 70): **a cap-local invariant through the deletion tops and the CNode decode; `UtRV` there**
(Architect ruling of 2026-11-28 11:32Z, item 2: deletion is monotone for `UtRV`, the heap `H` fixed).

* **`LoopMZ.frS2ZC`**: MdbCovZD's loop field (`LoopMZ.covZ` over MdbFrK's `LoopMZ.frS2`) with MdbCapI's `CapInv P`
  added below `CoverZ` (`LoopMZ.ciM`), for any `P` holding of `Null` and every `Zombie`.
  At `P := UtCP H` (MdbUtV: `UtCP.null`, `UtCP.zombie`) it carries `UtRV H` (the heap is the deletion's `H`; MdbSysZ's
  `LoopMZ.frS2ZCF`). (Gen 94, Rule-3 cleanup: the six `…VFZC` tops and `cdt.delete.zqIGTmdbSTVFZU` removed —
  superseded by the `SysZ` / `SysL` deletion tops, no users.)
* CNode Copy / Mint / Move / Mutate / Rotate: **`cnode.decode.cnode_ur`** (MdbCapI's `cnode.decode.cnode_ci` at
  `UtCP.fe`: the decode keeps every untyped's `(p, sb, dev)`).

With MdbUtV (boot `UtRV.empty`, retype `untyped.retype.ur` / `urU`, the reset in MdbUtR's `stZFCRU` / `stZFCRdU`) and
MdbUtR's `untyped.decode.stZFCRU`, `UtRV` holds across boot, retype, the reset, the CNode operations and deletion.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbCovZD
import Fl4ProofsA64.P1.MdbUtV
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

section fld
variable {D : Set U64} {Pt : Set U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **MdbCovZD's loop field with `CapInv P`** (module docstring). -/
theorem LoopMZ.frS2ZC {Ty : S → Prop} {K : capability.Cap → Prop} {P : capability.Cap → Prop} (hP0 : P .Null)
    (hPz : ∀ p t n, P (.Zombie p t n)) (hP : P0.ArchTotal ar)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame Rp H.scs Nt H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0))
      (fun s x p t n => (ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) (EmC st OS)
      (fun s' => (((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ CapInv st P OS s') ∧
        CoverZ st OS s') :=
  LoopMZ.covZ hP hO hA hV hDO hDC hR hK hTy hW hIO hap
    (LoopMZ.ciM hP0 hPz hP hO hA hV hDO hDC hR hK hTy hW hIO hap
      (LoopMZ.frS2 hP hO hA hV hDO hDC hR hK hTy hW hIO hap s) fun _ m => m.1.1.1.1.mdbS)
    fun _ m => m.1.1.1.1.1

end fld

section cn

/-- **`cnode.decode` at CNode Copy / Mint / Move / Mutate / Rotate keeps `UtRV`** (module docstring). -/
theorem cnode.decode.cnode_ur {A : Type _} {ar : machine.Arch A} {Hu : Heap}
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s)
    (hm : MdbST st OS s) (hR : UtRV st Hu OS s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (c : capability.Cap) (hc : RootOK OS c) (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    cnode.decode st ar s a lbl len c buf extra ⦃ r s' _ => UtRV st Hu OS s' ⦄ :=
  cnode.decode.cnode_ci (P := UtCP Hu) (fun e h => UtCP.fe e h) hO hW q hT hm hR a hl c hc hx

end cn

end ST
end R
end W7

end

end Fl4ProofsA64.P1
