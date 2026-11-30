/-
P3 (aarch64, A64-P3 S3 gen 2, S4 step 1): **the entry-level combination `SysInvA ∧ JAtZAX`** (Architect's ruling
08:46Z item 5) and the bridges from A64 P1's facts to the `JAtZA` clauses that mirror them.

* **`SysInvA st H Cs OS U Ac Pp Tb Lv ia ie s`**: A64 P1's invariants at an entry state, unchanged: `ent` (S1b's
  `EntryInvA`, which holds `BXI` as `ent.bxi`, `HeapOK`, `OSOK`, `UserOK`, `VsTy`, `ksw`) and `sysl` (A64 P1's
  syscall-level `SysL`: `SysZ` with the MDB tree, `LiveNamed`, `ValidReplies`, `A64Layout`, …).
* **`JEntA AR Z H OS … s a σ m`** (x86 `JAtZB` with its `zH` / `P1Inv` beside it): `sys : SysInvA` at the
  relation's cores `Z.Cs`, `j : JAtZAX`, and `tcbs : H.tcbs = Z.T` (the P1 heap's TCBs are the relation's).

Bridges (each a `JAtZA` / `FrameA` clause from the P1 fact that mirrors it; x86: `JAtZB.zH`, `JKern.*` from `P1Inv`):
* `bxi_cpuCs`, `bxi_curT`, `bxi_idleT` — `SchedRelA.cpuCs`, `JAtZA.curT` / `idleT` at the current core, from
  `SchedQueuesInv` (`cur`, `curT`, `idleT`);
* `bxi_nodes` — the nodes' words aligned (`FootA.aligned`'s `hN`), from `SchedQueuesInv.nodes` (`NodePlaced`);
* `ent_ksFit` — `JAtZA.ksFit`, from `EntryInvA.ksw`;
* `sysl_tree` — A64 P1's MDB tree at `OS` (`SysL.sys.stz`'s `MdbST`), and **`cdtTree_of`** — `CdtRelA.tree` (A64 P1's
  `TreeA` at the slots of `th`, ruling item 4) from it by `TreeA.sub`, when `th`'s slots are in `OS` and `OS`'s other
  slots are null (the IRQ node's slots, until the IRQ relation names them: S4);
* `place_of` — `PlaceA` from `HeapOK` (alignment, fit, apartness) and S1b's `PlaceA.ks` / an apartness, when every
  object of `th` is an object of `H` of the same size;
* `JEntA.writesIn` — `JAtZAX` across a P1 step writing off the footprint (`JAtZAX.of_writesIn`), the nodes' alignment
  from `BXI`.

No named premise. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.FrameA
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P1.MdbLiveC
import Fl4ProofsA64.P1.MdbRstZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable (st) in
/-- **A64 P1's invariants at an entry state** (module docstring). -/
structure SysInvA (H : Heap) (Cs OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (s : S) : Prop where
  ent : Fl4ProofsA64.P2.S1b.EntryInvA st H Cs OS U Ac Pp Tb Lv s
  sysl : SysL st H Cs OS ia ie s

/-- **The entry-level relation `SysInvA ∧ JAtZAX`** (module docstring). -/
structure JEntA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s
  j : JAtZAX (L := L) AR Z s a σ m
  tcbs : H.tcbs = Z.T

/-! ## Bridges from `BXI` -/

section bxi
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z0 : U64 → Nat} {s : S}

theorem bxi_cpuCs (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) : L.cpu s ∈ Cs := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.cur

theorem bxi_curT (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∈ T := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.curT

theorem bxi_idleT (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD) ∈ T := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h; exact hq.idleT

theorem bxi_nodes (h : BXI st T Cs Ω H Sg Rp Scs Nt Z0 Ac s) :
    ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o) := by
  obtain ⟨⟨Q, R, hq⟩, -⟩ := h
  exact fun c hc o h1 h2 => nodeAt_aligned (hq.nodes c hc) h1 h2

end bxi

/-! ## Bridges from `EntryInvA` and `SysL` -/

section ent
variable {H : Heap} {Cs OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S}

theorem ent_ksFit (h : Fl4ProofsA64.P2.S1b.EntryInvA st H Cs OS U Ac Pp Tb Lv s) :
    (L.ksb s).val + ksSizeA ≤ 2 ^ 64 := h.ksw

/-- A64 P1's MDB tree at `OS` (`SysL`'s `MdbST`). -/
theorem sysl_tree (h : SysL st H Cs OS ia ie s) : ∃ G par, TreeA st OS G par s := by
  obtain ⟨G, par, lk, -, -, -, -, tr, ut⟩ := h.sys.stz.1.1
  exact ⟨G, par, ⟨lk, tr, ut⟩⟩

/-- **`CdtRelA.tree` from A64 P1's tree** (module docstring). -/
theorem cdtTree_of {th : TypedHeapA} {G : List (List U64)} {par : U64 → Option U64} (h : TreeA st OS G par s)
    (hs : ∀ a, IsSlotA th a → a ∈ OS) (hn : ∀ x ∈ OS, ¬ IsSlotA th x → capA st s x = .Null) :
    TreeA st {a | IsSlotA th a} G par s :=
  h.sub (fun a ha => hs a ha) fun x hx hn' => hn x hx hn'

end ent

/-- **`PlaceA` from `HeapOK`** (module docstring): every object of `th` is an object of `H` of the same size, apart
from the kernel-state block (S1b's `PlaceA.ks` gives it for an object of `H` that is not `other`). -/
theorem place_of {th : TypedHeapA} {H : Heap} {kb : U64} (hH : HeapOK H)
    (hth : ∀ p k, th p = some k → ∃ hk, H p = some hk ∧ k.size = 2 ^ hk.bits)
    (hks : ∀ p k, th p = some k → p.val + k.size ≤ kb.val ∨ kb.val + ksSizeA ≤ p.val) : PlaceA th kb where
  align p k hp := by
    obtain ⟨hk, e, hs⟩ := hth p k hp
    rw [hs]; exact hH.align p hk e
  fit p k hp := by
    obtain ⟨hk, e, hs⟩ := hth p k hp
    rw [hs]; exact hH.fits p hk e
  apart p q kp kq hp hq hne := by
    obtain ⟨hk, e, hs⟩ := hth p kp hp
    obtain ⟨hk', e', hs'⟩ := hth q kq hq
    rw [hs, hs']; exact hH.disj p hk q hk' e e' hne
  ks := hks

/-- S1b's `PlaceA.ks` for an object of `th` whose `H` object is not `other`. -/
theorem ks_of_s1b {H : Heap} {OS U Pp : Set U64} {s : S}
    (hP : Fl4ProofsA64.P2.S1b.PlaceA st H OS U Pp s) {p : U64} {k : ObjKindA} {hk : HKind}
    (e : H p = some hk) (hs : k.size = 2 ^ hk.bits) (ho : ∀ z, hk ≠ .other z) :
    p.val + k.size ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ p.val := by
  rw [hs]; exact hP.ks p hk e ho

/-! ## The entry-level frame -/

/-- **`JEntA`'s relation across a P1 step writing off the footprint** (module docstring), the nodes' alignment from
`BXI`. -/
theorem JEntA.writesIn {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ FootA (L := L) Z s b) (hC : ∀ c ∈ Z.C, Aligned c) (hV : ∀ v ∈ Z.V, Aligned v) :
    JAtZAX (L := L) AR Z s' a σ m :=
  J.j.of_writesIn hw hW (FootA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) hC hV)

end

end

end Fl4ProofsA64.P3
