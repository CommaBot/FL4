/-
P1 (aarch64, A64-S1A gen 14): **the S1a entry-hypothesis record `S1aDecHyps` and the one evolving S1a step top
`s1aStepH`** over a64's `ArmDecHyps` / `DecArmQH` / `armQHAt` (MdbArmQH / MdbArmQHD, a64 gen 149; Architect hygiene
note 10:17Z: no numbered ladder; this top replaced S1aStep3's transitional `s1aStep3`, retired in gen 15).
Gen 16 (Architect 11:01Z / 11:30Z): a64 gen 150's arch hypothesis `hM : MaxSpi ar` of `armQHAt` is threaded into
`armQH_s1a` / `s1aStepH`; a64's new `DecArmQH` arms (IRQ control, Notification send, Endpoint send) reach both tops
through `armQHAt` + `S1aZ2.ofZ` (they post `ArmQIAt`, not `OSKeep`, so `DecArmKK3` does not grow); `DecArmKK3` was
folded in here from S1aStep3, which is gone.
Gen 17 (Architect 12:29Z): after a64 gens 151 / 152 (`DecArmQZ3` / `armQZ3At` retired; TCB Suspend and
ReadRegisters added to `DecArmQH`, `armQHAt`'s statement unchanged) nothing changes here: the new arms post
`ArmQIAt`, not `OSKeep`, so they take `armQH_s1a`'s `armQHAt` + `S1aZ2.ofZ` case; `DecArmKK3` does not grow.
Gen 18 (Architect 14:12Z): after a64 gens 153–156 (VCPU Run / AckVPPI / WriteReg / InjectIRQ / ReadState /
WriteState / SetTCB and the read-only page-table arms VSpace / Page flushes, PageDirectory / Pdpt added to `DecArmQH`;
`armQHAt` / `armQH` / `ArmDecHyps` statements unchanged) nothing changes here either: all post `ArmQIAt ∧
TabKeepOrZero`, so they take the same `armQHAt` + `S1aZ2.ofZ` case.
Gen 20 (Architect 16:13Z, merge of a64 gens 157–160): `ArmDecHyps` gained the binder `Pt` and the fields `vs`
(`VsDecTy`), `ptCap` (with the no-wrap bound) and `ptKs`; `DecArmQH` became `DecArmQH st s cap lbl extra` (the
page-map / page-table arms read the decode state and the extra caps). Threaded here: `S1aDecHyps st H Pt s cap`
(`Pt` the one passed to `DelIn`), `DecArmS1aH st s cap lbl extra`, the `hc` binders of `armQH_s1a` / `s1aStepH`; no
proof body changed. The producer of the three new fields from S1A's invariants is S1aPtCol's `S1aDecHyps.of`.

Gen 22 (Architect 17:45Z, merge of a64 gens 161–163): `ArmDecHyps st H Pt n s cap` gained the IPA-width binder `n`
(`vs` is now `VsDecS2 st Pt n s`) and `armQHAt` the [P] record `hPl : ArchPlat ar` (QueueS2Ty) with `n := hPl.ipa`;
`DecArmQH` is now `DecArmQH cap lbl`. Threaded here: `S1aDecHyps st H Pt n s cap`, `hPl` on `armQH_s1a` /
`s1aStepH` (after `hM`), `Hy` at `hPl.ipa`, and `DecArmS1aH cap lbl` (its now unused binders `st`, `s`, `extra`
dropped as a64 did for `DecArmQH`).

Gen 21 (Architect 16:30Z): S1aStep's `S1aStep` post carries `PtCap ∧ PtHG`; `S1aZ2.toStep` and `s1aStepH` take
`Cp : PtCap st Pt OS s ∧ PtHG H Pt` (the `DecArmQH` arms keep it by a64's `ArmQIAt.ptCap`, same `H`).

* **`DecArmKK3`** := S1aArmZ2's `DecArmKK ∨ TCB SetPriority` (the non-deleting arms that keep the `OS` words; the
  `kk` of `armQH_s1a`'s post).

* **`S1aDecHyps st H s cap`** (flat record `extends ArmDecHyps`): the decode hypotheses of the S1a tops that the entry
  layer discharges from existing [P] facts. Its fields are exactly a64's: `mcp` ([P] `TcbPlace.mcp`), `cs`
  ([P] `TcbPlace.curSc`), `fh` ([P] `SspHyps.fh` at `s1 := s`). The S1a arms (Untyped, ASIDPool Assign, MakePool)
  need no further decode hypothesis, so no S1a-specific field is added; later ones go in as new fields here.
* **Dispatcher top `syscall.decode_invocation.armQH_s1a`**: `armQHAt`'s hypotheses with `Hy : S1aDecHyps`, post
  S1aArmZ2's `S1aZ2 … (DecArmKK3 cap lbl) s s'` (`DecArmKK3` above: TCB SetSchedParams
  deletes the old fault-handler cap, so it is not an `OSKeep` arm). Cases: `DecArmKK` by S1aArmZ2's `armKKAt` +
  `S1aZ2.ofK`; SetPriority by a64's `prio_armQIKAt` + `S1aZ2.ofK`; every other `DecArmQH` arm (SetSchedParams
  included, and IRQ control / Notification send / Endpoint send / TCB Suspend / TCB ReadRegisters / the VCPU
  arms / the read-only page-table arms) by `armQHAt` (with `hM`) + `S1aZ2.ofZ`.
* **`S1aZ2.toStep`**: an `S1aZ2` post with the column at the start is S1aStep's common `S1aStep` (at `H`, `OS`,
  `Vc`, the `S1aColU` witness `Ub'`).
* **`DecArmS1aH`** := `DecArmQH ∨ DecArmS1a`; top **`syscall.decode_invocation.s1aStepH`**: S1aStep's `s1aStep`
  hypotheses plus `Hy : S1aDecHyps`, post `S1aStep` (`DecArmQH` by `armQH_s1a` + `S1aZ2.toStep`; the rest by
  `s1aStep`). Extended in place for new arms. `s1aStep` (hypothesis-free) is unchanged.

Gen 39 (Architect ruling L1): `S1aZ2.toStep` and `s1aStepH` take `Hv : HvPt st Pt OS s` after `Df` (S1aStep's post
carries S1aHvPt's `HvPt`; `DecArmQH` by `ArmQIAt.hvPt`).

Named premises: none. Case facts: none new (the record's fields are a64's ruled `ArmDecHyps` hypotheses, discharged at
the entry layer from QueueDecTcb's [P] `TcbPlace` / `SspHyps`).
-/
import Fl4ProofsA64.P1.S1aStep
import Fl4ProofsA64.P1.MdbArmQHD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vq Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **The S1a decode hypotheses discharged at the entry layer** (module docstring; a64's `ArmDecHyps`, no S1a-specific
field so far). -/
structure S1aDecHyps (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Pt : Set U64) (n : U64) (s : S)
    (cap : capability.Cap) : Prop extends ArmDecHyps st H Pt n s cap

variable {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The dispatcher-level S1a top over a64's `armQHAt`** (module docstring). -/
theorem syscall.decode_invocation.armQH_s1a (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ub' : Set U64}
    (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : S1aDecHyps st H Pt hPl.ipa s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aZ2 st H Cs OS Vq Vc Ub ia ie (DecArmKK3 cap lbl) s s' ⦄ := by
  by_cases hk : DecArmKK cap lbl
  · exact WP.spec_mono (syscall.decode_invocation.armKKAt hA I D P B Y hcap hks a hk len blk call don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofK ⟨d.1, d.2.1, d.2.2.1⟩
  by_cases hp : ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority
  · obtain ⟨t, rfl, hl⟩ := hp
    exact WP.spec_mono (syscall.decode_invocation.prio_armQIKAt hA D P B Y I.del.vr hks I.del.sca hcap Hy.mcp Hy.cs
      a hl len blk call don fp buf) fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofK ⟨d.1, d.2.1, d.2.2.1⟩
  · exact WP.spec_mono
      (syscall.decode_invocation.armQHAt hA hM hPl I hKZ hPI D P B Y hcap hks a hc hIq hSC Hy.toArmDecHyps len blk call
        don fp buf)
      fun r d => by
        obtain ⟨_, _, _⟩ := r
        exact S1aZ2.ofZ d fun h => h.elim hk hp

/-- **An `S1aZ2` post is the common S1a step post** (at `H`, `OS`, `Vc` and the `S1aColU` witness). -/
theorem S1aZ2.toStep {kk : Prop} {s s' : S} (d : S1aZ2 st H Cs OS Vc Vc Ub ia ie kk s s')
    (hv : VcCap st Vc OS s) (C : S1aArmCol st H Cs OS Vc Ub s) (Cp : PtCap st Pt OS s ∧ PtHG H Pt)
    (Df : DevFrAl st OS s) (Hv : HvPt st Pt OS s) (Hi : HiCap511 st OS s')
    (Ep : EptPlaced st H OS Pt s) (objects : PtObjects st H OS s) (highObjects : HvObjects st H OS s) : S1aStep st Cs Ub ia ie s' :=
  have ⟨Ub', hsub, hC, hK⟩ := (d.2.2.1 C).2
  ⟨H, OS, Vc, Ub', Pt, d.1.1, d.1.2.1, hsub, d.1.2.2.2.1 hv, hC, hK, ArmQIAt.ptCap d.1 Cp.1, d.1.hvPt Hv, Cp.2,
    d.1.devFr Df, Hi, d.1.eptPlaced Ep, d.1.ptCap objects, d.1.hvObjects highObjects⟩

/-- **The arms of the evolving S1a step top** (module docstring; extended in place; gen 22: the binders `st`, `s`,
`extra` dropped with a64's `DecArmQH cap lbl`). -/
def DecArmS1aH (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmQH cap lbl ∨ DecArmS1a cap lbl

variable {Uq : Set U64}

/-- **The evolving S1a step top over the entry-hypothesis record** (module docstring). -/
theorem syscall.decode_invocation.s1aStepH {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (Cp : PtCap st Pt OS s ∧ PtHG H Pt) (Df : DevFrAl st OS s) (Hv : HvPt st Pt OS s) (Hi : HiCap511 st OS s)
    (Ep : EptPlaced st H OS Pt s) (objects : PtObjects st H OS s) (highObjects : HvObjects st H OS s) (a : A) {lbl : U64}
    (hc : DecArmS1aH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (Hy : S1aDecHyps st H Pt hPl.ipa s cap)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aStep st Cs Ub ia ie s' ⦄ := by
  rcases hc with hc | hc
  · exact WP.spec_mono (WP.spec_and
      (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl I hKZ hPI D P B Y hcap hks
        a hc hIq hSC Hy len blk call don fp buf)
      (syscall.decode_invocation.armQH_hi hA hM hPl I W Hv Cp.2 hPI D P B Y hcap hks Hy.toArmDecHyps a hc hIq hSC
        len blk call don fp buf)) fun _ ⟨d, hi⟩ => d.toStep I.vcc C Cp Df Hv (hi Hi) Ep objects highObjects
  · exact syscall.decode_invocation.s1aStep hA hPl I W hKZ hPI D P B Y hcap hks hfm hPN C Kc hal Cp Df Hv Hi Ep objects highObjects a hc hIq
      hSC len blk call don fp buf

end ST
end R
end W7

end

end Fl4ProofsA64.P1
