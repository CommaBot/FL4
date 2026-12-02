/-
P1 (aarch64, A64-S1A gen 20): **the page-table column `S1aPtCol` and the producer of a64's new `ArmDecHyps`
fields** (Architect ruling 16:13Z, items 2 and 3, after the merge of a64 gens 157–160).

* **`PtHG H Pt`** (the generalised `PtH`): every table of `Pt` is 4 KiB aligned (gen 34) and lies inside one `other`
  heap object, `p % 4096 = 0 ∧ ∃ q z, H q = some (.other z) ∧ q ≤ p ∧ p + 4096 ≤ q + 2 ^ z`. **`PtHG.ofVcH`** (S1aVcH's `VcH H Pt`, the gen-19
  `PtH`, is the case `q = p`, `z = 12`), **`PtHG.mono`**, **`PtHG.fit`** (no table wraps, from `HeapOK.fits`).
* **`HiCap511 st OS s`**: every `HighVSpace p …` cap of an `OS` slot has a table descriptor at its root's entry 511
  (`mem (p + 4088) & 3 = 3`; `init_high_vspace` writes it; handoff gen 19, item 3: what ASIDPool Assign's tag-2 entry
  needs for `HighRoot511.assign`). **`HiCap511.invoked`**, **`HiCap511.keep`** (caps and those words kept),
  **`HiCap511.ofNoHv`** (no `HighVSpace` cap, e.g. null boot slots).
* **`S1aPtCol st H OS Pt s`** (beside S1aArmCol's `S1aArmCol`): `cap : PtCap st Pt OS s` (a64's MdbPtCapA),
  `ph : PtHG H Pt`, `hi : HiCap511 st OS s`. **`S1aPtCol.ofArmQIAt`**: an `ArmQIAt` step (same `H`, `OS`) keeps
  `cap` by a64's **`ArmQIAt.ptCap`** and `ph` trivially; `hi` at the end is a hypothesis (no `ArmQIAt` clause speaks
  of the `+ 4088` words). **`S1aPtCol.ofOSK`** (an `OSKeep` step keeping the roots' `+ 4088` words).
  **`S1aZ2.ptCap`**: `PtCap` across every `armQH_s1a` arm (S1aArmZ2's `S1aZ2` starts with `ArmQIAt`).
* **The three new `ArmDecHyps` fields from S1A's facts**: `ptCap` by **`S1aPtCol.ptCapB`** (`PtCap.invoked` at the
  invoked slot + `PtHG.fit`); `ptKs` by **`S1aPtCol.ptKs`** over **`HeapKsOff.ptAsWG`** (S1aVsDec's `ptAsW` at
  `PtHG`: a table inside an `other` object of size `≥ 4096` is off the 1 KiB ASID table, since `HeapKsOff` puts that
  object below the block, above it, inside the globals or inside the table, and the last is too small); `vs` by
  **`VsDecTy.ofS1a`** (`⟨VsTy, NoTag3, HighRoot511⟩`, S1aVsDec's clauses are a64's fields verbatim).
  **`S1aDecHyps.of`** builds S1aStepH's record from QueueDecTcb's three [P] facts (`mcp`, `cs`, `fh`), the
  `VsTy ∧ NoTag3 ∧ HighRoot511` witness over pools / tables inside `Pt`, the column, and the decode's `SysPlace` /
  `SysL` / `HeapKsOff`.
* (gen 21) Top **`syscall.decode_invocation.s1aStepPt`**: S1aStepH's `s1aStepH` over the column (its `Cp` the
  column's `cap` / `ph`, its record by `S1aDecHyps.of`), post S1aStep's `S1aStep` (which carries `PtCap ∧ PtHG`).
* Top **`syscall.decode_invocation.armQH_s1aPt`**: `armQH_s1a` with its `S1aDecHyps` built by `S1aDecHyps.of`, post
  `S1aZ2 … ∧ (HiCap511 st OS s' → S1aPtCol st H OS Pt s')`.

Gen 21: `PtHG`, `HiCap511`, `S1aPtCol` and `PtHG.ofVcH` / `.mono` / `.fit`, `HiCap511.invoked` / `.keep` /
`.ofNoHv` moved (statements unchanged) to S1aPtStep, upstream of S1aStep, whose `S1aStep` post now carries
`PtCap ∧ PtHG` across Retype, MakePool and Assign. Not here: `HiCap511` across the `ArmQIAt` arms and the S1a arms
(deferred, Architect 16:30Z); the `vs` witness across MakePool / Retype / Assign (deferred as ruled).

Gen 22 (Architect 17:45Z, merge of a64 gens 161–163): `ArmDecHyps.vs` is a64's `VsDecS2 st Pt n s` (Stage-1 `VsDecTy`
plus the Stage-2 granule typing `S2DecTy` at the IPA width `n`); `S1aDecHyps.of` takes `n` and its `hvs` witness adds
`Te ⊆ Pt` and `S2DecTy st Pp Te Re n s` (an explicit per-step input, as ruled); `armQH_s1aPt` / `s1aStepPt` take the
[P] record `hPl : ArchPlat ar` (QueueS2Ty) with `n := hPl.ipa`. S1aS2Dec's `S2DecTy.ofS2Ty` gives the Stage-2 part
from QueueS2Ty's `S2Ty` + `S2OK` under two further facts (stop-first, not wired).

Gen 39: `s1aStepPt` takes `Hv : HvPt st Pt OS s` after `hdf` (passed to `s1aStepH`).

Named premises: none new (`mcp`, `cs`, `fh` are QueueDecTcb's [P] `TcbPlace.mcp` / `TcbPlace.curSc` / `SspHyps.fh`,
a64's ruled `ArmDecHyps` fields). Case facts: none new (`HeapKsOff`, S1aPlace).
-/
import Fl4ProofsA64.P1.S1aStepH
import Fl4ProofsA64.P1.S1aPtCap
import Fl4ProofsA64.P1.S1aVsDec
import Fl4ProofsA64.P1.S1aR2Frame
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Pt : Set U64} {kb : U64}

/-! ## The clauses: S1aPtStep (`PtHG`, `HiCap511`, `S1aPtCol` and their basic lemmas, moved there in gen 21) -/

/-- **No `PtW Pt` word is an ASID-table word** (module docstring; S1aVsDec's `HeapKsOff.ptAsW` at `PtHG`). -/
theorem HeapKsOff.ptAsWG (hK : HeapKsOff H kb) (hP : PtHG H Pt) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hfit : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64) : ∀ b, PtW Pt b → ¬ AsW kb b := by
  rintro b ⟨p, hp, o, ho, -, rfl⟩ ⟨o', h1, h2, -, e⟩
  have g := hfit p hp
  have e1 := wadd_val (x := p) (y := o) (by omega)
  have e2 := wadd_val (x := kb) (y := o') (by omega)
  have e3 := congrArg UScalar.val e
  obtain ⟨-, q, z, hq, g1, g2⟩ := hP p hp
  have hk := hK.2 q z hq
  generalize (2 : Nat) ^ z = Z at hk g2
  rcases hk with hk | hk | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;> omega

/-! ## The column across the a64 arms -/

section arms
variable {Vq Vc Ub : Set U64} {ia ie : Nat}

/-- **An `ArmQIAt` step keeps the column**, given `HiCap511` at the end (module docstring). -/
theorem S1aPtCol.ofArmQIAt {s s' : S} (h : ArmQIAt st H Cs OS Vq ia ie s s') (C : S1aPtCol st H OS Pt s)
    (hi : HiCap511 st OS s') : S1aPtCol st H OS Pt s' :=
  ⟨ArmQIAt.ptCap h C.cap, C.ph, hi⟩

/-- **An `OSKeep` step keeping the `HighVSpace` roots' `+ 4088` words keeps the column.** -/
theorem S1aPtCol.ofOSK {s s' : S} (k : OSKeep st OS s s') (C : S1aPtCol st H OS Pt s)
    (hm : ∀ y ∈ OS, ∀ p m a, capA st s y = .HighVSpace p m a → L.mem s' (wa p 4088#u64) = L.mem s (wa p 4088#u64)) :
    S1aPtCol st H OS Pt s' :=
  ⟨PtCap.ofOSK k C.cap, C.ph, C.hi.keep (fun _ hy => k.capA hy) hm⟩

/-- **`PtCap` across every `armQH_s1a` arm** (`S1aZ2` starts with `ArmQIAt`). -/
theorem S1aZ2.ptCap {kk : Prop} {s s' : S} (d : S1aZ2 st H Cs OS Vq Vc Ub ia ie kk s s') (hP : PtCap st Pt OS s) :
    PtCap st Pt OS s' :=
  ArmQIAt.ptCap d.1 hP

end arms

/-! ## The three new `ArmDecHyps` fields -/

/-- **`ArmDecHyps.ptCap` from the column** (`PtCap.invoked` + `PtHG.fit`). -/
theorem S1aPtCol.ptCapB {s : S} (C : S1aPtCol st H OS Pt s) (hH : HeapOK H) {slot : U64} (hx : slot ∈ OS)
    {cap : capability.Cap} (hcap : obj.Slot.cap st slot s = ok cap) :
    ∀ p m a v, cap = .PageTable p m a v → p ∈ Pt ∧ p.val + 4096 ≤ 2 ^ 64 := fun p m a v e =>
  have hp := C.cap.invoked hx hcap p m a v e
  ⟨hp, C.ph.fit hH p hp⟩

/-- **`ArmDecHyps.ptKs` from the column** (`HeapKsOff.ptAsWG`). -/
theorem S1aPtCol.ptKs {s : S} (C : S1aPtCol st H OS Pt s) (hH : HeapOK H) (hK : HeapKsOff H kb)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) : ∀ b, PtW Pt b → ¬ AsW kb b :=
  hK.ptAsWG C.ph hkw (C.ph.fit hH)

/-- **`VsDecTy` from S1A's three clauses** (`NoTag3` / `HighRoot511` are a64's fields verbatim). -/
theorem VsDecTy.ofS1a {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} (ty : VsTy st kb Pp Tb Lv s)
    (hN : NoTag3 st Pp s) (hH : HighRoot511 st Pp s) : VsDecTy st kb Pp Tb Lv s :=
  ⟨ty, hN, hH⟩

section dec
variable {Rp Nt : Set U64} {ia ie : Nat}

/-- **The S1a decode-hypothesis record from S1A's facts** (module docstring). -/
theorem S1aDecHyps.of {n : U64} {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hvs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (Te : Set U64) (Re : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧
      Te ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s ∧ NoTag3 st Pp s ∧ HighRoot511 st Pp s ∧
      S2DecTy st Pp Te Re n s)
    (C : S1aPtCol st H OS Pt s) (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap) (hdf : DevFrAl st OS s) :
    S1aDecHyps st H Pt n s cap where
  mcp := mcp
  cs := cs
  fh := fh
  vs := let ⟨Pp, Tb, Lv, Te, Re, h1, h2, h3, ty, hN, hH, h2t⟩ := hvs
    ⟨Pp, Tb, Lv, Te, Re, h1, h2, h3, VsDecTy.ofS1a ty hN hH, h2t⟩
  ptCap := fun p m a v e => let h := C.ptCapB P.heap P.src hcap p m a v e; ⟨h.1, h.2, (C.ph p h.1).1⟩
  ptKs := C.ptKs P.heap hks B.ly.ksw
  frAl := fun _ _ _ _ _ _ _ h => (hdf.invoked P.src hcap).aligned4K h

end dec

/-! ## The wired dispatcher top -/

section top
variable {Vq Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop}
  {Ty : S → Prop}

/-- **`armQH_s1a` with its decode-hypothesis record built from S1A's facts** (module docstring). -/
theorem syscall.decode_invocation.armQH_s1aPt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ub' : Set U64}
    (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hvs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (Te : Set U64) (Re : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧
      Te ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s ∧ NoTag3 st Pp s ∧ HighRoot511 st Pp s ∧
      S2DecTy st Pp Te Re hPl.ipa s)
    (C : S1aPtCol st H OS Pt s) (hdf : DevFrAl st OS s) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aZ2 st H Cs OS Vq Vc Ub ia ie (DecArmKK3 cap lbl) s s' ∧
        (HiCap511 st OS s' → S1aPtCol st H OS Pt s') ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM hPl I hKZ hPI D P B Y hcap hks a hc hIq
    hSC (S1aDecHyps.of mcp cs fh hvs C P B hks hcap hdf) len blk call don fp buf)
    fun _ d => ⟨d, S1aPtCol.ofArmQIAt d.1 C⟩

variable {Uq : Set U64}

/-- Build the common step's decode inputs from the active R2 witness and the placement column. -/
theorem syscall.decode_invocation.s1aStepPt {Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (W : HiDelTy st Pt OS Pp Tb Hr Te Lv Re bits hPl.ipa s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s))
    (hfm : A64FrameMasks st s) (hPN : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (a : A)
    {lbl : U64} (hc : DecArmS1aH cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (R2 : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits hPl.ipa s)
    (Cq : S1aPtCol st H OS Pt s) (hdf : DevFrAl st OS s) (Hv : HvPt st Pt OS s)
    (Ep : EptPlaced st H OS Pt s) (objects : PtObjects st H OS s)
    (highObjects : HvObjects st H OS s) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aStep st Cs Ub ia ie s' ⦄ := by
  obtain ⟨pools, tables, level, _, stage2, depth, width, hp, ht, he, ty, no3, hi, ty2, place2, heap2⟩ :=
    R2.hvs W.pools W.tables W.granules W.stage2
  have dec := S1aDecHyps.of mcp cs fh
    ⟨pools, tables, level, Gran stage2 width, s2gRe stage2 depth, hp, ht, he, ty, no3, hi,
      S2DecTy.ofTeH P.heap ty2 place2 heap2⟩ Cq P B hks hcap hdf
  exact syscall.decode_invocation.s1aStepH hA hM hPl I W hKZ hPI D P B Y hcap hks hfm hPN C Kc hal ⟨Cq.cap, Cq.ph⟩
    hdf Hv Cq.hi Ep objects highObjects a hc hIq hSC dec len blk call don fp buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
