/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecA` split per cap group** and the helpers shared by the per-group
pieces.

* Cap groups: `UtCapA` (Untyped), `CnCapA` (CNode), `SchedCtlCapA` (SchedControl), `VsCapA` (the VSpace / ASID / Frame /
  Stage-2 root / High VSpace kinds of `ArchTopA`, no page tables), `PtCapA` (page tables, in `RestCapA`), `RestCapA`
  (everything else).
* `DecErrSpecA.of_groups`: `DecErrSpecA` from one `DecErrSpecPA` per group (each discharged in its own module).
* `sys_of_vsErrRelA`, `genIff_labelA`: helpers of the pieces.

No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyErrTopA
import Fl4ProofsA64.P3.ArchTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## F-E (Stage 4 `vsx`): the decode-site facts of the VSpace arms, at the slots of the record

`DecErrSpecPA.archVs` / `.pageTable` and the `Err` tops used to take these facts as `∀ cap lbl …` (any cap value, any
address): unsatisfiable (`UnmPtA` of every `ptr`). They are facts about the caps *held in the record's slots*, and the
fresh-table fact only about an **unmapped** cap (a mapped table is in `Z.S1`). -/

section feSites
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **[J] Fresh-table facts of an unmapped page-table cap in a slot** (`ARMPageTableMap`'s decode site). -/
def PtMapSiteA (Z : XSetsA) (H : Heap) (OS : Set U64) (σ : Fl4SpecA64.State Unit) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ (ptr asid va : U64), capA st s u = .PageTable ptr false asid va →
    UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y

/-- **[J] Placement of a frame cap in a slot** (`ARMPageMap`'s decode site). -/
def FrMapSiteA (OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ (fp : U64) (sz : capability.FrameSize) (rt : U64) (dev mp e : Bool) (asid va : U64),
    capA st s u = .Frame fp sz rt dev mp e asid va → FrPlA sz fp mp asid

/-- **[J] Alignment and chain ownership of a large RAM frame cap in a slot** (`ARMPageDeriveSubframe`'s decode
site). -/
def FrSubSiteA (Z : XSetsA) (OS : Set U64) (s : S) : Prop :=
  ∀ (cte : CslotPtr), cslotAddrA cte ∈ OS → ∀ (fp : U64) (sz : capability.FrameSize) (rt : U64) (dev mp e : Bool)
    (asid va : U64), capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va →
    sz = capability.FrameSize.Large → dev = false →
    (fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp) ∧
    ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
      OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s) w)) →
      isFrameA (capAtA (L.mem s) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch

end feSites

/-- The Untyped caps. -/
def UtCapA : capability.Cap → Prop
  | .Untyped .. => True
  | _ => False

/-- The CNode caps. -/
def CnCapA : capability.Cap → Prop
  | .CNode .. => True
  | _ => False

/-- The SchedControl caps. -/
def SchedCtlCapA : capability.Cap → Prop
  | .SchedControl _ => True
  | _ => False

/-- The page-table caps (left open: a mapped Stage-2 page table's spec cap carries the 47-bit-wrapped address, which
`CapEqA` allows and `decInv_arch_jA`'s `absCapA cap` does not match). -/
def PtCapA : capability.Cap → Prop
  | .PageTable .. => True
  | _ => False

/-- The VSpace / ASID / Frame / Stage-2 root / High VSpace caps other than page tables. -/
def VsCapA (c : capability.Cap) : Prop := IsArchVsCapA c ∧ ¬ PtCapA c

/-- The caps no batch-a group covers. -/
def RestCapA (c : capability.Cap) : Prop := ¬ (UtCapA c ∨ CnCapA c ∨ SchedCtlCapA c ∨ VsCapA c)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {th : TypedHeapA}
  {calling blocking donate : Bool} {cptr : U64}

/-- **`DecErrSpecA` from one piece per cap group** (module docstring). -/
theorem DecErrSpecA.of_groups
    (hU : DecErrSpecPA st ar th s a σ calling blocking donate cptr UtCapA)
    (hC : DecErrSpecPA st ar th s a σ calling blocking donate cptr CnCapA)
    (hS : DecErrSpecPA st ar th s a σ calling blocking donate cptr SchedCtlCapA)
    (hV : DecErrSpecPA st ar th s a σ calling blocking donate cptr VsCapA)
    (hR : DecErrSpecPA st ar th s a σ calling blocking donate cptr RestCapA) :
    DecErrSpecA st ar th s a σ calling blocking donate cptr := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args
  by_cases hu : UtCapA (capA st s r1.slot)
  · exact fun h1 h2 h3 h4 hd hne _ => hU info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hu
  by_cases hc : CnCapA (capA st s r1.slot)
  · exact fun h1 h2 h3 h4 hd hne _ => hC info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hc
  by_cases hs : SchedCtlCapA (capA st s r1.slot)
  · exact fun h1 h2 h3 h4 hd hne _ => hS info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hs
  by_cases hv : VsCapA (capA st s r1.slot)
  · exact fun h1 h2 h3 h4 hd hne _ => hV info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne hv
  exact fun h1 h2 h3 h4 hd hne _ => hR info buf r1 e x s' a' mi sl c excaps buffer args h1 h2 h3 h4 hd hne
    (fun h => h.elim hu fun h => h.elim hc fun h => h.elim hs hv)

end

/-! ## Shared helpers of the per-group pieces -/

/-- A related error is a syscall error (`Sys`). -/
theorem sys_of_vsErrRelA {x : error.Exc} {e' : Fl4SpecA64.SyscallError} (h : VsErrRelA x e') :
    ∃ e2, x = .Sys e2 := by
  rcases h with h | ⟨n, rfl, _⟩
  · cases x <;> simp_all [SysErrRelA]
  · exact ⟨_, rfl⟩

/-- `genInvocationType` of the spec label word of FL4 label number `k` (`labNA`) is `g` only there. -/
theorem genIff_labelA (g : Fl4SpecA64.GenInvocationLabels) (hg : g ≠ .invalidInvocation) (k : Nat) (hk : k < 74)
    (h1 : labNA k = .spec (.genInvocationLabel g))
    (h2 : ∀ n, n < 74 → labNA n = .spec (.genInvocationLabel g) → n = k) (lbl : U64) :
    Fl4SpecA64.genInvocationType (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf lbl.bv)) = g ↔ lbl.val = k := by
  have key : ∀ l : Fl4SpecA64.Fl4Label,
      Fl4SpecA64.genInvocationType (Fl4SpecA64.specLabelWord l) = g ↔ l = .spec (.genInvocationLabel g) := by
    intro l
    cases l with
    | spec y =>
      have e : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord (.spec y)) = y := invocationType_fromEnumA y
      unfold Fl4SpecA64.genInvocationType
      rw [e]
      cases y with
      | genInvocationLabel g' => simp
      | archInvocationLabel x => simp [Ne.symm hg]
    | ext x =>
      have h0 : Fl4SpecA64.specLabelWord (.ext x) =
          BitVec.ofNat 64 (Fl4SpecA64.InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
        show (0 : Fl4SpecA64.Data) = _; decide
      unfold Fl4SpecA64.genInvocationType
      rw [h0, invocationType_fromEnumA]
      simp [Ne.symm hg]
  rw [key, fl4LabelOf_bvA]
  by_cases hn : lbl.val < 74
  · exact ⟨fun h => h2 _ hn h, fun h => h ▸ h1⟩
  · rw [labNA_geA (by omega)]
    constructor
    · intro e; cases e; exact absurd rfl hg
    · intro e; omega

end

end Fl4ProofsA64.P3.ReplyErr
