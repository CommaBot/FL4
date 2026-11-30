/-
P1 (aarch64, A64-S1A gen 19): **the `OS`-wide `PtCap` invariant** (Architect ruling 15:17Z, item 1: S1A-side pre-work
for a64 gen 159's `ArmDecHyps.ptCap`, "an invoked `PageTable p …` cap has `p ∈ Pt`"), mirroring MdbScP's `VcCap` and
S1aEpoch's `UtEnd.vcCapH`.

* **`PtCapP Pt c`** / **`PtCap st Pt OS s`**: a `PageTable p …` cap names a table of the ghost set `Pt`; as a
  cap-local invariant `CapInv (PtCapP Pt)`. It holds of `Null`, every `Zombie`, every untyped (**`PtCapP.null`** /
  **`.zombie`** / **`.ut`**), passes along `AlikeA ∧ FE` (**`PtCapP.al`** by **`al_pt`**: a cap alike a page-table cap
  is a page-table cap of the same table) and grows with `Pt` (**`PtCapP.mono`**).
* **`PtCap.invoked`**: the invoked cap of an `OS` slot satisfies a64's `ArmDecHyps.ptCap` field shape.
* **Arms that keep the `OS` caps** (`OSKeep`, the `DecArmKK3` arms): **`PtCap.ofOSK`**; ASIDPool Assign (a64's
  `AsgPost`: every `OS` cap kept or a VSpace root cap before and after, never a page-table cap): **`AsgPost.ptCap`**;
  grown slot sets (`FreshN`, the retype's new slots): **`PtCap.growN`**.
* **CNode Copy / Mint / Move / Mutate / Rotate**: **`syscall.decode_invocation.cnode_ptc`** (MdbCapI's `cnode_ciA` at
  `PtCapP.al`; MdbVcCap's `cnode_vcc` text at `PtCapP`).
* **Retype / reset** (S1aEpoch's VCPU argument at `PageTable` caps, type 11, a 4 KiB `other` object, QueueRetype's
  `newKind`): **`NewPt`** (the creation bases of a type-11 retype), **`newCapA_pt`**, **`UtArgs.dev11`**,
  **`UtEnd.pt`** (`PtCap` over `Pt ∪ NewPt` at the creation's end), **`PtCap.keptR`** (the reset form `VcKeptR H Pt`),
  **`UtEnd.ptHA`** (the heap side `VcH H' (VcKeptR H Pt lo hi ∪ NewPt …)`), **`UtEnd.ptCapH`** (both over the one set;
  a kept page table is off the region by S1aEpoch's **`UtEnd.keyFresh`** at `RngKeyA.pt`), tops
  **`untyped.decode.vcPtCapH`** / **`syscall.decode_invocation.untyped_vcPtCapH`** (`VcCap ∧ VcH` and `PtCap ∧ PtH`
  jointly across `untyped::decode`).
* **The deletion**: **`cdt.delete.ptCap`** (an exposed deletion of an `OSN` slot keeps `PtCap`: MdbDelIn's
  `cdt.delete.frUb` text over MdbCapI's `LoopME.ciM` at `PtCapP`).
* **Boot**: **`PtCap.ofNull`** (null slots, `w0`), **`BootCaps.ptCap`** (S1aBootG's boot caps whose class gives
  `PtCapP`, `w1`).

`PtH` (`∀ p ∈ Pt, H p = some (.other 12)`, i.e. S1aVcH's `VcH H Pt`) is not an S1A invariant field: it is a
hypothesis here (`UtEnd.ptCapH`), as `VcH` is of `UtEnd.vcCapH`. Not here (handoff gen 19): `PtCap` across the
`ArmQIAt` arms of `armQHAt` (a64's `ArmQIAt` carries `VcCap`, not a page-table clause), `cdt.revoke`, and the
wiring into `s1aStepH`.

Named premises: none. Case facts: none new (the deletion reads MdbDelIn's `DelIn` / `DelR`, retype MdbVcCap's
hypotheses).
-/
import Fl4ProofsA64.P1.S1aEpoch
import Fl4ProofsA64.P1.S1aBootG
import Fl4ProofsA64.P1.MdbDelIn
import Fl4ProofsA64.P1.MdbVcCap
import Fl4ProofsA64.P1.MdbAsidA
import Fl4ProofsA64.P1.MdbGrowN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Pt : Set U64}

/-! ## The invariant -/

/-- **A page-table cap names a table of `Pt`** (module docstring). -/
def PtCapP (Pt : Set U64) (c : capability.Cap) : Prop := ∀ p m a v, c = .PageTable p m a v → p ∈ Pt

/-- **Every `OS` slot's page-table cap names a table of `Pt`** (module docstring; flat, as `VcCap`). -/
def PtCap (st : machine.Store S) [L : LawfulStore st] (Pt OS : Set U64) (s : S) : Prop :=
  CapInv st (PtCapP Pt) OS s

theorem PtCapP.null (Pt : Set U64) : PtCapP Pt .Null := fun _ _ _ _ h => by cases h

theorem PtCapP.zombie (Pt : Set U64) (p t n : U64) : PtCapP Pt (.Zombie p t n) := fun _ _ _ _ h => by cases h

theorem PtCapP.ut (Pt : Set U64) (p b i : U64) (e : Bool) : PtCapP Pt (.Untyped p b i e) := fun _ _ _ _ h => by
  cases h

theorem PtCapP.mono {Pt' : Set U64} (hs : Pt ⊆ Pt') {c : capability.Cap} (h : PtCapP Pt c) : PtCapP Pt' c :=
  fun p m a v e => hs (h p m a v e)

/-- A cap alike a page-table cap is a page-table cap of the same table. -/
theorem al_pt {p : U64} {m : Bool} {a v : U64} {c : capability.Cap} (ha : AlikeA (.PageTable p m a v) c) :
    ∃ m' a' v', c = .PageTable p m' a' v' := by
  obtain ⟨hcl, hkd⟩ := ha.2 (ha.1.1 (RngKeyA.pt p m a v))
  cases c
  all_goals (try (exfalso; simp [kindA] at hkd; done))
  rename_i p' m' a' v'
  have hp := ptrA_of_cls hcl
  rw [ptrA_pt, ptrA_pt] at hp
  exact ⟨m', a', v', by rw [hp]⟩

/-- **`PtCapP` passes along `AlikeA ∧ FE`** (`Null` included). -/
theorem PtCapP.al {d c : capability.Cap} (ha : AlikeA d c ∨ d = .Null) (_hf : FE d c) (h : PtCapP Pt c) :
    PtCapP Pt d := by
  rcases ha with ha | rfl
  · rintro p m a v rfl
    obtain ⟨m', a', v', e⟩ := al_pt ha
    exact h p m' a' v' e
  · exact PtCapP.null Pt

/-- **The invoked cap** of an `OS` slot (a64's `ArmDecHyps.ptCap` shape). -/
theorem PtCap.invoked {s : S} (h : PtCap st Pt OS s) {slot : U64} (hx : slot ∈ OS) {cap : capability.Cap}
    (hcap : obj.Slot.cap st slot s = ok cap) : ∀ p m a v, cap = .PageTable p m a v → p ∈ Pt := by
  have e : capA st s slot = cap := okinj ((capA_eq s slot).symm.trans hcap)
  rw [← e]
  exact h slot hx

/-! ## Steps that keep or grow the slots -/

/-- An `OSKeep` step keeps `PtCap`. -/
theorem PtCap.ofOSK {s s' : S} (k : OSKeep st OS s s') (h : PtCap st Pt OS s) : PtCap st Pt OS s' :=
  fun y hy => by rw [k.capA hy]; exact h y hy

/-- `PtCap` over slots grown by fresh (null) slots. -/
theorem PtCap.growN {N : Set U64} {s : S} (h : PtCap st Pt OS s) (F : FreshN st OS N s) : PtCap st Pt (OS ∪ N) s :=
  CapInv.growN h (PtCapP.null Pt) F

/-- **ASIDPool Assign keeps `PtCap`** (its caps are kept or VSpace root caps). -/
theorem AsgPost.ptCap {s s' : S} (A : AsgPost st H OS s s') (h : PtCap st Pt OS s) : PtCap st Pt OS s' := by
  intro y hy
  rcases A.cap y hy with e | ⟨-, hk⟩
  · rw [e]; exact h y hy
  · intro p m a v e
    rw [e] at hk
    rcases hk with ⟨_, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> cases h1

/-! ## The CNode ops -/

section cn
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

/-- **CNode Copy / Mint / Move / Mutate / Rotate at `decode_invocation` keep `PtCap`** (module docstring). -/
theorem syscall.decode_invocation.cnode_ptc {U Ac : Set U64} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : obj.Slot}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hV : PtCap st Pt OS s)
    (a : A) {lbl : U64} (len : U64) (blk call don fp : Bool) (buf : U64)
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)
    (hf : capFam cap = .cnode) (hcap : obj.Slot.cap st slot s = ok cap) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => PtCap st Pt OS s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  exact syscall.decode_invocation.cnodeG hV a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_ciA (fun ha hf h => PtCapP.al ha hf h) P.os P.win q P.ty B.sys.stz.1.1 hV a hl cap hc P.ext)

end cn

/-! ## Retype / reset -/

/-- The creation bases of a type-11 (`PageTable`) retype. -/
def NewPt (nt aligned us win : U64) : Set U64 :=
  {v | nt.val = 11 ∧ ∃ j, j < win.val ∧ v = bjA aligned (zA nt.val us) j}

/-- **A retype's new page-table cap is type 11's**, at the creation base. -/
theorem newCapA_pt {n : Nat} (hn : n < 15) {base us p : U64} {m : Bool} {a v : U64} {dev : Bool}
    (h : newCapA n base us dev = .PageTable p m a v) : n = 11 ∧ p = base := by
  interval_cases n <;> simp [newCapA] at h ⊢
  obtain ⟨h1, -⟩ := h
  exact h1.symm

theorem UtArgs.dev11 {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h11 : nt.val = 11) : dev = false := by
  cases dev
  · rfl
  · exfalso
    rcases UtArgs.devK hU with h | h | h | h <;> omega

/-- **`PtCap` at the creation's end over `Pt ∪ NewPt`** (MdbVcCap's `UtEnd.vc` at `PtCapP`). -/
theorem UtEnd.pt {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (C0 : PtCap st Pt OS s0)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    PtCap st (Pt ∪ NewPt nt aligned us win) OS1 s' := by
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact PtCapP.ut _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro q m a v hc
    obtain ⟨h11, rfl⟩ := newCapA_pt U.A.hn hc
    exact Or.inr ⟨h11, j, hj, rfl⟩
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact PtCapP.mono Set.subset_union_left (C0 x (U.os x hx))

/-- **`PtCap` at the reset form** `VcKeptR H Pt` when no page-table cap names a table meeting the region. -/
theorem PtCap.keptR {lo hi : Nat} {s : S} (C : PtCap st Pt OS s)
    (hf : ∀ y ∈ OS, ∀ p m a v, capA st s y = .PageTable p m a v → ¬ RegionD H lo hi p) :
    PtCap st (VcKeptR H Pt lo hi) OS s :=
  fun y hy p m a v hc => ⟨C y hy p m a v hc, hf y hy p m a v hc⟩

/-- **`PtH` at a creation's end** over the kept and the new tables (S1aUbRt's `UtEnd.vcHA` at type 11). -/
theorem UtEnd.ptHA {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h : VcH H Pt) : VcH H' (VcKeptR H Pt lo hi ∪ NewPt nt aligned us win) := by
  rintro v (hk | ⟨h11, j, hj, rfl⟩)
  · exact UtEnd.vcKept U X h v hk
  · rcases hW with h0 | ⟨_, hU⟩
    · omega
    · exact U.hn (UtArgs.dev11 hU h11) j hj _ (by rw [h11]; simp [newKind])

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`PtCap ∧ PtH` at a creation's end over one set** (S1aEpoch's `UtEnd.vcCapH` at page tables). -/
theorem UtEnd.ptCapH {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (C : PtCap st Pt OS s0) (hP : VcH H Pt) :
    PtCap st (VcKeptR H Pt lo hi ∪ NewPt nt aligned us win) OS1 s' ∧
      VcH H' (VcKeptR H Pt lo hi ∪ NewPt nt aligned us win) :=
  ⟨UtEnd.pt (C.keptR fun y hy q m a v hc =>
      UtEnd.keyFresh D P B hcap U hR hy hc (RngKeyA.pt q m a v) (ptrA_pt q m a v) (hP q (C y hy q m a v hc))) U,
    UtEnd.ptHA U X hW hP⟩

set_option maxHeartbeats 1000000 in
/-- **`untyped::decode` keeps `SysL` and carries `VcCap ∧ VcH` and `PtCap ∧ PtH`** (module docstring). -/
theorem untyped.decode.vcPtCapH (hA : P0.ArchTotal ar) {U Ac Vc : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) (Cp : PtCap st Pt OS s0) (hP : VcH H Pt) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        (∃ Vc' : Set U64, VcCap st Vc' OS' s' ∧ VcH H' Vc') ∧ ∃ Pt' : Set U64, PtCap st Pt' OS' s' ∧ VcH H' Pt' ⦄ :=
  untyped.decode.sysLZ hA D P B hcap hfm a lbl len buf
    (fun H' OS1 s' => (∃ Vc' : Set U64, VcCap st Vc' OS1 s' ∧ VcH H' Vc') ∧
      ∃ Pt' : Set U64, PtCap st Pt' OS1 s' ∧ VcH H' Pt') ⟨⟨Vc, C, hV⟩, Pt, Cp, hP⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ U X hW hR =>
      ⟨⟨_, UtEnd.vcCapH D P B hcap U X hW hR C hV⟩, _, UtEnd.ptCapH D P B hcap U X hW hR Cp hP⟩

/-- **The untyped arm of `decode_invocation` carries `VcCap ∧ VcH` and `PtCap ∧ PtH`.** -/
theorem syscall.decode_invocation.untyped_vcPtCapH (hA : P0.ArchTotal ar) {U Ac Vc : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) (Cp : PtCap st Pt OS s0) (hP : VcH H Pt) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        (∃ Vc' : Set U64, VcCap st Vc' OS' s' ∧ VcH H' Vc') ∧ ∃ Pt' : Set U64, PtCap st Pt' OS' s' ∧ VcH H' Pt' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.vcPtCapH hA D P B hcap hfm C hV Cp hP a lbl len buf

end top

/-! ## The deletion -/

section del
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {Vc Ub Pq Ac : Set U64} {ia ie : Nat}

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion keeps `PtCap`** (MdbDelIn's `cdt.delete.frUb` text with MdbCapI's `LoopME.ciM` at
`PtCapP`). -/
theorem cdt.delete.ptCap {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pq K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) (hP : PtCap st Pt OS s) :
    cdt.delete st ar s a x true ⦃ r => PtCap st Pt OS r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have E := I.del
  have B := R.sys
  exact WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
    E.irqSt R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl R.irq R.ty
    (LoopME.ciM (PtCapP.null Pt) (PtCapP.zombie Pt) E.arch E.os E.sca E.vc E.dom E.dcan E.vr I.fin I.tyk E.wu E.irq
      E.irqSt (E.fieldI I.fin I.tyk I.kl s _ _) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
      CtOff.ks R.jv.ksb.symm B.ct⟩, FrOff.ks R.jv.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, hP⟩) fun _ h => h.2.2.1.2

end del

/-! ## Boot -/

/-- **Boot (`w0`): null slots.** -/
theorem PtCap.ofNull {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : PtCap st Pt OS s :=
  CapInv.empty (PtCapP.null Pt) h

/-- **Boot (`w1`): S1aBootG's boot caps** whose class gives `PtCapP` (the root task's page-table caps in `Pt`). -/
theorem BootCaps.ptCap {P : capability.Cap → Prop} {s : S} (C : BootCaps st P OS s) (hP : ∀ c, P c → PtCapP Pt c) :
    PtCap st Pt OS s :=
  fun y hy => hP _ (C.ci y hy)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
