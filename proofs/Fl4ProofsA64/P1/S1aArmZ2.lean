/-
P1 (aarch64, A64-S1A gen 11): **the S1a column at ONE `(H, OS)` over every `DecArmQZ2` arm** (Architect ruling for
gen 11, item 2; a64 gen 147's same-heap export `ArmQIAt` and its dispatcher `syscall.decode_invocation.armQZ2At`,
MdbArmQZ2).

`ArmQIAt` fixes the end's heap and slots to the decode's own `H`, `OS`, so the gen-10 `S1aDelU` (`S1aColU` at some
`SysL` witnesses) collapses to `S1aColU … H OS` (S1aArmDelU's ruled option (b), `∃ Ub' ⊆ Ub`).

* **`S1aZ2 … kk s s'`** (def, the post): `ArmQIAt ∧ TabKeepOrZero`, the column across the step at the fixed `Ub`
  together with `S1aColU … H OS` at the end (the deletion family's `∃ Ub'` shape), and, on the arms named by `kk`,
  the cap-reading facts `S1aCapCol … H OS Ub` across the step at the fixed `Ub` (the non-deleting arms).
* One generic lifter in two forms: **`S1aZ2.ofZ`** (from `ArmQIAt ∧ TabKeepOrZero`, `kk` false) and **`S1aZ2.ofK`**
  (from `ArmQIAt ∧ TabKeep ∧ OSKeep`, any `kk`); both by S1aArmDel's `S1aArmCol.ofTZ` / S1aArmCol's `ofTab`, S1aArmDelU's
  `S1aColU.of` at the step's own `SysL` and S1aArmTop's `S1aCapCol.ofOSK`.
* **`DecArmKK`**: the `DecArmKQ2` arms other than CNode Copy / Mint / Move / Mutate / Rotate (those move caps; no
  `OSKeep`). **`syscall.decode_invocation.armKKAt`**: every `DecArmKK` arm to `ArmQIAt ∧ TabKeep ∧ OSKeep`, each case
  a64's `…_armQIKAt` top (the rejected caps by `rej_eq`).
* **The dispatcher-level top `syscall.decode_invocation.armQZ2_s1a`**: over a64's `armQZ2At` (its hypotheses
  verbatim), post `S1aZ2 … (DecArmKK cap lbl) s s'`; on `DecArmKK` arms `armKKAt` is used instead.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `armKKAt` also posts the a64 tops' exported `ArmVsK` (last conjunct;
S1aHiK's `HiCap511` frame).

Named premises: none. Case facts: none new (a64's `armQZ2At` reads `DelIn`, `FinKZ`, `PoolIdx`, `hks`, `hIq`, `hSC`).
-/
import Fl4ProofsA64.P1.S1aArmDelU
import Fl4ProofsA64.P1.MdbArmQZ2
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vq Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

variable (st) in
/-- **The S1a post of one `DecArmQZ2` step at the decode's own `(H, OS)`** (module docstring). -/
def S1aZ2 (H : Heap) (Cs OS Vq Vc Ub : Set U64) (ia ie : Nat) (kk : Prop) (s s' : S) : Prop :=
  ArmQIAt st H Cs OS Vq ia ie s s' ∧ TabKeepOrZero st s s' ∧
    (S1aArmCol st H Cs OS Vc Ub s → S1aArmCol st H Cs OS Vc Ub s' ∧ S1aColU st H Cs OS Vc Ub H OS s') ∧
    (kk → S1aCapCol st H OS Ub s → S1aCapCol st H OS Ub s')

/-- **The lifter, deletion form** (`kk` false). -/
theorem S1aZ2.ofZ {kk : Prop} {s s' : S} (d : ArmQIAt st H Cs OS Vq ia ie s s' ∧ TabKeepOrZero st s s')
    (hk : ¬ kk) : S1aZ2 st H Cs OS Vq Vc Ub ia ie kk s s' :=
  ⟨d.1, d.2, fun C => have C' := S1aArmCol.ofTZ d.2 C; ⟨C', S1aColU.of d.1.1 C'⟩, fun h => absurd h hk⟩

/-- **The lifter, `OSKeep` form** (any `kk`). -/
theorem S1aZ2.ofK {kk : Prop} {s s' : S}
    (d : ArmQIAt st H Cs OS Vq ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s') :
    S1aZ2 st H Cs OS Vq Vc Ub ia ie kk s s' :=
  ⟨d.1, d.2.1.toDel, fun C => have C' := S1aArmCol.ofTab d.2.1 C; ⟨C', S1aColU.of d.1.1 C'⟩,
    fun _ => S1aCapCol.ofOSK d.2.2⟩

/-- **The non-deleting arms that keep the `OS` words** (module docstring). -/
def DecArmKK (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKQ2 cap lbl ∧ ¬ (capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
    lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate))

variable {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **Every `DecArmKK` arm to `ArmQIAt ∧ TabKeep ∧ OSKeep`** (module docstring; a64's per-arm tops). -/
theorem syscall.decode_invocation.armKKAt (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmKK cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  have hvr := I.del.vr
  have hSA := I.del.sca
  obtain ⟨hc, hn⟩ := hc
  rcases hc with (rfl | ⟨irq, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨v, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ | ⟨hf, hl⟩ | hr) | ⟨t, rfl, hl⟩
  · exact syscall.decode_invocation.domain_armQIKAt hA D P B Y hvr a lbl len blk call don fp buf
  · exact syscall.decode_invocation.irqAck_armQIKAt hA D P B Y hvr a hl len blk call don fp buf
  · exact syscall.decode_invocation.tls_armQIKAt hA D P B Y hvr a hl len blk call don fp buf
  · exact syscall.decode_invocation.pac_armQIKAt hA D P B Y hvr a hl len blk call don fp buf
  · exact syscall.decode_invocation.flags_armQIKAt hA D P B Y hvr a hl len blk call don fp buf
  · exact syscall.decode_invocation.vcRead_armQIKAt hA D P B Y hvr a hl len blk call don fp buf
  · exact syscall.decode_invocation.readFpu_armQIKAt hA D P B Y hvr hks a hl len blk call don fp buf
  · exact syscall.decode_invocation.unbindN_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf
  · exact syscall.decode_invocation.scUnbind_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf
  · exact syscall.decode_invocation.scConsumed_armQIKAt hA D P B Y hvr hks hSA hcap a hl len blk call don fp buf
  · exact absurd ⟨hf, hl⟩ hn
  · exact WP.spec_mono (syscall.decode_invocation.rej_eq hr a lbl len blk call don fp buf)
      fun ⟨_, s', _⟩ e => by
        subst e
        exact ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl _, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
          ArmVsK.refl _⟩
  · exact syscall.decode_invocation.mcp_armQIKAt hA D P B Y hvr a hl len blk call don fp buf

/-- **The dispatcher-level S1a top over a64's `armQZ2At`** (module docstring): one `(H, OS)` across the step. -/
theorem syscall.decode_invocation.armQZ2_s1a (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ub' : Set U64}
    (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQZ2 cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aZ2 st H Cs OS Vq Vc Ub ia ie (DecArmKK cap lbl) s s' ⦄ := by
  by_cases hk : DecArmKK cap lbl
  · exact WP.spec_mono (syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a hk len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofK ⟨d.1, d.2.1, d.2.2.1⟩
  · exact WP.spec_mono
      (syscall.decode_invocation.armQZ2At hA I hKZ hPI D P B Y hcap hks a hc hIq hSC len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofZ d hk

end ST
end R
end W7

end

end Fl4ProofsA64.P1
