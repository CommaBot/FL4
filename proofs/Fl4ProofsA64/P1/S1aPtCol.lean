/-
P1 (aarch64, A64-S1A gen 20): **the page-table column `S1aPtCol` and the producer of a64's new `ArmDecHyps`
fields** (Architect ruling 16:13Z, items 2 and 3, after the merge of a64 gens 157–160).

* **`PtHG H Pt`** (the generalised `PtH`): every table of `Pt` lies inside one `other` heap object,
  `∃ q z, H q = some (.other z) ∧ q ≤ p ∧ p + 4096 ≤ q + 2 ^ z`. **`PtHG.ofVcH`** (S1aVcH's `VcH H Pt`, the gen-19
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
* Top **`syscall.decode_invocation.armQH_s1aPt`**: `armQH_s1a` with its `S1aDecHyps` built by `S1aDecHyps.of`, post
  `S1aZ2 … ∧ (HiCap511 st OS s' → S1aPtCol st H OS Pt s')`.

Not here (handoff gen 20): `S1aPtCol` across the `s1aStep` arms (retype: S1aPtCap's `UtEnd.ptCapH` at `PtHG`;
MakePool: `PtHG` grows with the heap; Assign: `AsgPost.ptCap`) and in S1aStep's `S1aStep` post; `HiCap511` across
the `ArmQIAt` arms (needs a footprint for the `+ 4088` words, a64-owned); the `vs` witness across MakePool / Retype /
Assign (deferred as ruled).

Named premises: none new (`mcp`, `cs`, `fh` are QueueDecTcb's [P] `TcbPlace.mcp` / `TcbPlace.curSc` / `SspHyps.fh`,
a64's ruled `ArmDecHyps` fields). Case facts: none new (`HeapKsOff`, S1aPlace).
-/
import Fl4ProofsA64.P1.S1aStepH
import Fl4ProofsA64.P1.S1aPtCap
import Fl4ProofsA64.P1.S1aVsDec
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

/-! ## The clauses -/

/-- **Every table of `Pt` lies inside one `other` heap object** (module docstring; the generalised `PtH`). -/
def PtHG (H : Heap) (Pt : Set U64) : Prop :=
  ∀ p ∈ Pt, ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z

variable (st) in
/-- **A `HighVSpace` cap's root has a table descriptor at entry 511** (module docstring). -/
def HiCap511 (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p m a, capA st s y = .HighVSpace p m a → (L.mem s (wa p 4088#u64) &&& 3#u64) = 3#u64

variable (st) in
/-- **The S1a page-table column** (module docstring; beside `S1aArmCol`). -/
structure S1aPtCol (H : Heap) (OS Pt : Set U64) (s : S) : Prop where
  cap : PtCap st Pt OS s
  ph : PtHG H Pt
  hi : HiCap511 st OS s

/-! ## `PtHG` -/

/-- The gen-19 `PtH` (`VcH H Pt`: every table a 4 KiB `other` object) is a `PtHG`. -/
theorem PtHG.ofVcH (h : VcH H Pt) : PtHG H Pt :=
  fun p hp => ⟨p, 12, h p hp, le_refl _, by norm_num⟩

theorem PtHG.mono {Pt' : Set U64} (hs : Pt' ⊆ Pt) (h : PtHG H Pt) : PtHG H Pt' := fun p hp => h p (hs hp)

/-- **No table of `Pt` wraps** (`HeapOK.fits` on the enclosing object). -/
theorem PtHG.fit (hH : HeapOK H) (h : PtHG H Pt) : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64 := fun p hp => by
  obtain ⟨q, z, hq, -, h2⟩ := h p hp
  have hf := hH.fits q _ hq
  simp only [HKind.bits] at hf
  omega

/-- **No `PtW Pt` word is an ASID-table word** (module docstring; S1aVsDec's `HeapKsOff.ptAsW` at `PtHG`). -/
theorem HeapKsOff.ptAsWG (hK : HeapKsOff H kb) (hP : PtHG H Pt) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hfit : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64) : ∀ b, PtW Pt b → ¬ AsW kb b := by
  rintro b ⟨p, hp, o, ho, -, rfl⟩ ⟨o', h1, h2, -, e⟩
  have g := hfit p hp
  have e1 := wadd_val (x := p) (y := o) (by omega)
  have e2 := wadd_val (x := kb) (y := o') (by omega)
  have e3 := congrArg UScalar.val e
  obtain ⟨q, z, hq, g1, g2⟩ := hP p hp
  have hk := hK.2 q z hq
  generalize (2 : Nat) ^ z = Z at hk g2
  rcases hk with hk | hk | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;> omega

/-! ## `HiCap511` -/

/-- The root of an `OS` slot's `HighVSpace` cap has a table descriptor at entry 511. -/
theorem HiCap511.invoked {s : S} (h : HiCap511 st OS s) {slot : U64} (hx : slot ∈ OS) {p : U64} {m : Bool} {a : U64}
    (hcap : obj.Slot.cap st slot s = ok (.HighVSpace p m a)) : (L.mem s (wa p 4088#u64) &&& 3#u64) = 3#u64 :=
  h slot hx p m a (okinj ((capA_eq s slot).symm.trans hcap))

/-- **`HiCap511` along a step keeping the `OS` caps and their `HighVSpace` roots' `+ 4088` words.** -/
theorem HiCap511.keep {s s' : S} (h : HiCap511 st OS s) (hc : ∀ y ∈ OS, capA st s' y = capA st s y)
    (hm : ∀ y ∈ OS, ∀ p m a, capA st s y = .HighVSpace p m a → L.mem s' (wa p 4088#u64) = L.mem s (wa p 4088#u64)) :
    HiCap511 st OS s' := fun y hy p m a e => by
  rw [hc y hy] at e
  rw [hm y hy p m a e]
  exact h y hy p m a e

/-- **No `HighVSpace` cap in `OS`** (null boot slots). -/
theorem HiCap511.ofNoHv {s : S} (h : ∀ y ∈ OS, ∀ p m a, capA st s y ≠ .HighVSpace p m a) : HiCap511 st OS s :=
  fun y hy p m a e => absurd e (h y hy p m a)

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
theorem S1aDecHyps.of {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hvs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s ∧
      NoTag3 st Pp s ∧ HighRoot511 st Pp s)
    (C : S1aPtCol st H OS Pt s) (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap) : S1aDecHyps st H Pt s cap where
  mcp := mcp
  cs := cs
  fh := fh
  vs := let ⟨Pp, Tb, Lv, h1, h2, ty, hN, hH⟩ := hvs; ⟨Pp, Tb, Lv, h1, h2, VsDecTy.ofS1a ty hN hH⟩
  ptCap := C.ptCapB P.heap P.src hcap
  ptKs := C.ptKs P.heap hks B.ly.ksw

end dec

/-! ## The wired dispatcher top -/

section top
variable {Vq Vc Ub : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop}
  {Ty : S → Prop}

/-- **`armQH_s1a` with its decode-hypothesis record built from S1A's facts** (module docstring). -/
theorem syscall.decode_invocation.armQH_s1aPt (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Ub' : Set U64}
    (I : DelIn st ar H Cs OS Vq Ub' Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A)
    {lbl : U64} (hc : DecArmQH st s cap lbl extra)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hvs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s ∧
      NoTag3 st Pp s ∧ HighRoot511 st Pp s)
    (C : S1aPtCol st H OS Pt s) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      S1aZ2 st H Cs OS Vq Vc Ub ia ie (DecArmKK3 cap lbl) s s' ∧
        (HiCap511 st OS s' → S1aPtCol st H OS Pt s') ⦄ :=
  WP.spec_mono (syscall.decode_invocation.armQH_s1a (Vc := Vc) (Ub := Ub) hA hM I hKZ hPI D P B Y hcap hks a hc hIq
    hSC (S1aDecHyps.of mcp cs fh hvs C P B hks hcap) len blk call don fp buf)
    fun _ d => ⟨d, S1aPtCol.ofArmQIAt d.1 C⟩

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
