/-
P3 (aarch64, A64-P3 S3 gen 11, ruling 14:30Z item 1): **the CNode Rotate invocation** (FL4 `cnode::decode_rotate`,
`rotate_slots`) against l4v `decode_cnode_invocation` (the `CNodeRotate` branch) followed by `set_thread_state Restart`
and `invoke_cnode` (`cap_swap` when the source is the destination, otherwise two `cap_move`s) — the A64 port of x86's
`P3/CnodeRotate` (`decode_rotate_rel`, `cnode_rotate_refines`), on the A64 leaves after `JEntA.restartA`.

* **`cap_move2_jA`** (the two-move leaf, ruling 14:30Z: at the `JAtZAX` level, not a `JEntA.moveA`): FL4's two
  `move_cap`s (pivot → destination, then source → pivot) against l4v's two `cap_move`s, from `JEntA` before the first
  move. Between the moves only `StateRelA`, `CdtRelA` and A64 P1's tree at `OS` are carried (`cap_move_refinesA`'s
  post, with `cdt.move_cap.lr`'s frame for the null non-relation slots); `JAtZAX` is rebuilt once after both moves
  (`JAtZAX.of_slotWrites` over the union of the two write sets, `WritesIn.trans1`), and `SInvXA` is carried across
  both spec moves (`SInvXA.capMove`, the IRQ node kept by `SpecSlotA`); the ghost after is `rotGA` (`mvGA` twice).
* Spec side: `rotChkSA` / `rotSpecA` / `rotFinA` (the spec's Rotate branch after the target lookup, split at the cap
  reads and at the new caps; x86 `copyTail_rotate`'s text), `copyTail_rotateA`, `copyTail_rotate_shortA`,
  `rotFin_runA`.
* **`rotate_slots_relA`**: FL4's `rotate_slots` against `rotSpecA` with any tail `K` (`RotRelA`: the spec's error,
  state unchanged, or both slots, their lookups' `SlotResRelA`, the distinctness and emptiness checks, non-null caps,
  and the spec run reduced to `K` at the two caps). The ensure-empty branch and the source-is-destination branch
  share one script (`on_goal` / `all_goals`).
* **`decode_rotate_relA`** (x86 `decode_rotate_rel`), **`cnode_rotate_refinesA`** (x86 `cnode_rotate_refines`), and
  **`cnode_decode_refinesA`** (moved here from `CnodeCopyA` and extended in place, ruling 14:30Z item 1: label 28
  added; the extra caps now `ExtraRel2A`, from which the Copy labels' `ExtraRelA` follows, `ExtraRel2A.one`).
* (`noIrq_of_cnRefA`, gen 11 here; gen 12: moved to `CnodeCopyA` and used by `cnode_copy_refinesA` too.)

Case hypotheses (decode-site facts, not premises): those of `decode_copy_relA` (`JEntA.restartA`'s `P`, `Y`, `hrun`,
`hcur`, `hvs`, `hvc`; the tree `hT`, `hsub`, `hnul`; `hargs`), the extra caps (`ExtraRel2A`, x86 `ExtraRel2`), the
label (`hlbl`). No named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeCopyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The two-move leaf -/

/-- The ghost after Rotate's two moves (pivot `sp` → destination `sd`, then source `ss` → pivot). -/
def rotGA (G : MdbGhostA) (ss sp sd : U64) : MdbGhostA := mvGA (mvGA G sp sd) ss sp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **FL4's two `move_cap`s refine l4v's two `cap_move`s with the whole relation** (module docstring; ruling 14:30Z
item 1): the pivot's new cap `np` moves to the empty destination, then the source's new cap `ns` to the pivot. -/
theorem cap_move2_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sp sd : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss) (hAp : AbsSlotA Z.th sp) (hAd : AbsSlotA Z.th sd)
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null) (hpn : capAtA (L.mem s) (cslotAddrA sp) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hpc : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp)) (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {np ns : capability.Cap} {ap an : Fl4SpecA64.Cap}
    (hcp : CapRelA np ap) (hwp : CapRt.EncWf np) (hnp : np ≠ .Null) (halp : UA np (capA st s (cslotAddrA sp)))
    (hop : CapObjOkA Z np)
    (hcs : CapRelA ns an) (hws : CapRt.EncWf ns) (hns : ns ≠ .Null) (hals : UA ns (capA st s (cslotAddrA ss)))
    (hos : CapObjOkA Z ns) (hpp : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) np) (hps : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) ns)
    (hrp : ∀ r, RootKindA r np → np = capAtA (L.mem s) (cslotAddrA sp))
    (hrs : ∀ r, RootKindA r ns → ns = capAtA (L.mem s) (cslotAddrA ss)) :
    cdt.move_cap st s np (cslotAddrA sp) (cslotAddrA sd) ⦃ s1 =>
      cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) ⦃ s2 =>
        ∃ σ1 σ2, ((), σ1) ∈ (Fl4SpecA64.capMove (Z := Unit) ap sp sd σ).1 ∧
          ((), σ2) ∈ (Fl4SpecA64.capMove (Z := Unit) an ss sp σ1).1 ∧
          JAtZAX (L := L) AR { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } s2 a σ2 m ∧
          TreeA st OS (rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd)).chains
            (rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd)).par s2 ∧
          (CapOkA σ.interruptIrqNode sd ap → CapOkA σ.interruptIrqNode sp an →
            ∀ n, SInvXA σ m n → SInvXA σ2 m n) ⦄ ⦄ := by
  have hO := E.sys.ent.os
  have hP := E.j.1.place
  have hsS : IsSlotA Z.th (cslotAddrA ss) := AbsSlotA.isSlot hP hAs
  have hpS : IsSlotA Z.th (cslotAddrA sp) := AbsSlotA.isSlot hP hAp
  have hdS : IsSlotA Z.th (cslotAddrA sd) := AbsSlotA.isSlot hP hAd
  have hpd : cslotAddrA sp ≠ cslotAddrA sd := fun e => hpn (by rw [e]; exact hdn)
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hsn (by rw [e]; exact hdn)
  have hpG : cslotAddrA sp ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hpS, hpn⟩
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hal := FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cap_move_refinesA s σ Z.G E.j.1.st E.j.1.cdt hP hO hT hsub hnul
    hAp hAd hpn hdn hdc hcp hwp hnp halp) (moveCap_osA hO (hsub _ hpS) (hsub _ hdS)
      (fun h => inOS _ (F.pvm _ hpG h)) (fun h => inOS _ (F.nxm _ hpG h))))
    (cdt.move_cap.lr hO (LR.self s) (hsub _ hpS) (hsub _ hdS) hpd hdc hwp (fun h => inOS _ (F.pvm _ hpG h))
      (fun h => inOS _ (F.nxm _ hpG h)))) ?_
  rintro s1 ⟨⟨⟨σ1, hm1, hst1, hcdt1, hT1, hSS1, hcs1⟩, hw1⟩, -, ed1, es1, ek1⟩
  -- between the moves: the source cap and every null non-relation slot kept
  have hsc1 : capA st s1 (cslotAddrA ss) = capA st s (cslotAddrA ss) := ek1 _ (hsub _ hsS) hsp hsd
  have hsn1 : capAtA (L.mem s1) (cslotAddrA ss) ≠ .Null := by rw [capAtA_eq, hsc1]; exact hsn
  have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := fun y hy hn => by
    rw [ek1 y hy (fun e => hn (e ▸ hpS)) (fun e => hn (e ▸ hdS))]; exact hnul y hy hn
  have hsG1 : cslotAddrA ss ∈ (mvGA Z.G (cslotAddrA sp) (cslotAddrA sd)).chains.flatten :=
    (hT1.lk.members _).2 ⟨hsub _ hsS, hsn1⟩
  have F1 := hT1.lk.lkF hO.nz
  have inOS1 : ∀ y ∈ (mvGA Z.G (cslotAddrA sp) (cslotAddrA sd)).chains.flatten, y ∈ OS :=
    fun y hy => ((hT1.lk.members y).1 hy).1
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cap_move_refinesA s1 σ1 _ hst1 hcdt1 hP hO hT1 hsub hnul1 hAs hAp hsn1 es1 hpc
    hcs hws hns (by rw [hsc1]; exact hals)) (moveCap_osA hO (hsub _ hsS) (hsub _ hpS)
      (fun h => inOS1 _ (F1.pvm _ hsG1 h)) (fun h => inOS1 _ (F1.nxm _ hsG1 h))))
    (cdt.move_cap.lr hO (LR.self s1) (hsub _ hsS) (hsub _ hpS) hsp hpc hws
      (fun h => inOS1 _ (F1.pvm _ hsG1 h)) (fun h => inOS1 _ (F1.nxm _ hsG1 h)))) ?_
  rintro s2 ⟨⟨⟨σ2, hm2, hst2, hcdt2, hT2, hSS2, hcs2⟩, hw2⟩, -, ed2, es2, ek2⟩
  -- the root-kind caps: the rotation `sd ← sp ← ss ← Null` of the slots
  have hroot : RootClosedA Z.th (L.mem s) (L.mem s2) := by
    have cd : capAtA (L.mem s2) (cslotAddrA sd) = np := by
      rw [capAtA_eq, ek2 _ (hsub _ hdS) hsd.symm hpd.symm, ed1]
    have cp : capAtA (L.mem s2) (cslotAddrA sp) = ns := by rw [capAtA_eq, ed2]
    have cs : capAtA (L.mem s2) (cslotAddrA ss) = .Null := by rw [capAtA_eq, es2]
    have co : ∀ y, IsSlotA Z.th y → y ≠ cslotAddrA sd → y ≠ cslotAddrA sp → y ≠ cslotAddrA ss →
        capAtA (L.mem s2) y = capAtA (L.mem s) y := fun y hy h1 h2 h3 => by
      rw [capAtA_eq, capAtA_eq, ek2 _ (hsub _ hy) h3 h2, ek1 _ (hsub _ hy) h2 h1]
    have hdsx : cslotAddrA sd ≠ cslotAddrA ss := hsd.symm
    have hdpx : cslotAddrA sd ≠ cslotAddrA sp := hpd.symm
    have hspx : cslotAddrA sp ≠ cslotAddrA ss := hsp.symm
    refine RootClosedA.of_perm
      (π := fun y => Equiv.swap (cslotAddrA sd) (cslotAddrA sp) (Equiv.swap (cslotAddrA sp) (cslotAddrA ss) y))
      (fun y hy => ?_) (fun y z _ _ e => (Equiv.swap _ _).injective ((Equiv.swap _ _).injective e))
    beta_reduce
    by_cases eyd : y = cslotAddrA sd
    · subst eyd
      rw [Equiv.swap_apply_of_ne_of_ne hdpx hdsx, Equiv.swap_apply_left]
      exact ⟨hpS, fun r hk => by rw [cd] at hk ⊢; exact hrp r hk⟩
    by_cases eyp : y = cslotAddrA sp
    · subst eyp
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hsd hsp]
      exact ⟨hsS, fun r hk => by rw [cp] at hk ⊢; exact hrs r hk⟩
    by_cases eys : y = cslotAddrA ss
    · subst eys
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      exact ⟨hdS, fun r hk => by rw [cs] at hk; exact (NoRootKindA.null r hk).elim⟩
    · rw [Equiv.swap_apply_of_ne_of_ne eyp eys, Equiv.swap_apply_of_ne_of_ne eyd eyp]
      exact ⟨hy, fun r hk => co y hy eyd eyp eys⟩
  refine ⟨σ1, σ2, hm1, hm2, E.j.of_slotWrites (hw1.trans1 hw2) (fun b hb' hb => footN_offA E b hb hb') hal _
    (hSS1.trans hSS2) hst2 hcdt2 (fun y hy => ?_) ⟨fun y hy ptr asid va mp h => ?_, hroot⟩, hT2, fun o1 o2 n hI => ?_⟩
  swap
  · rcases hcs2 y hy with e | e | e
    · rw [e] at h; cases h
    · rcases hcs1 y hy with e' | e' | e'
      · rw [e, e'] at h; cases h
      · exact Or.inl ⟨y, hy, by rw [← e']; rw [e] at h; exact h⟩
      · rw [e, e'] at h
        rcases hpp ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
        · exact Or.inl ⟨y0, hy0, hc.trans h⟩
        · exact Or.inr hu
    · rw [e] at h
      rcases hps ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
      · exact Or.inl ⟨y0, hy0, hc.trans h⟩
      · exact Or.inr hu
  · rcases hcs2 y hy with e | e | e <;> rw [e]
    · exact CapObjOkA.null Z
    · rcases hcs1 y hy with e' | e' | e' <;> rw [e']
      · exact CapObjOkA.null Z
      · exact E.j.capObj hy
      · exact hop
    · exact hos
  · have h1 : SInvXA σ1 m n := SInvXA.capMove hI o1 hm1
    exact SInvXA.capMove h1 (by rw [hSS1.irqN]; exact o2) hm2

end

/-! ## The spec's Rotate branch -/

section
open Fl4Spec Fl4SpecA64

/-- The spec's Rotate branch from the source cap read on (`K`: what follows the two cap checks). -/
def rotChkSA (pd sd : Data) (srcSlot pivotSlot : CslotPtr)
    (K : CslotPtr → CslotPtr → Cap → Cap → SEMonad Unit CnodeInvocation) : SEMonad Unit CnodeInvocation := do
  let srcCap ← NonDetE.liftE <| getCap srcSlot
  NonDetE.whenE (srcCap = .nullCap) <|
    NonDetE.throwError <| .failedLookup true <| .missingCapability (dataToNat sd)
  let pivotCap ← NonDetE.liftE <| getCap pivotSlot
  NonDetE.whenE (pivotCap = .nullCap) <|
    NonDetE.throwError <| .failedLookup false <| .missingCapability (dataToNat pd)
  K srcSlot pivotSlot srcCap pivotCap

/-- The spec's Rotate branch after the target lookup, its tail `K` left open. -/
def rotSpecA (e0 e1 : Cap) (a1 a2 a4 a5 : Data) (d : CslotPtr)
    (K : CslotPtr → CslotPtr → Cap → Cap → SEMonad Unit CnodeInvocation) : SEMonad Unit CnodeInvocation := do
  let srcSlot ← lookupSourceSlot e1 (dataToCptr a4) (dataToNat a5)
  let pivotSlot ← lookupPivotSlot e0 (dataToCptr a1) (dataToNat a2)
  NonDetE.whenE (pivotSlot = srcSlot ∨ pivotSlot = d) <| NonDetE.throwError .illegalOperation
  NonDetE.unlessE (srcSlot = d) <| ensureEmpty d
  rotChkSA a2 a5 srcSlot pivotSlot K

/-- The spec's Rotate tail: the new caps, their null checks, the invocation. -/
def rotFinA (pnd snd : Data) (d : CslotPtr) (srcSlot pivotSlot : CslotPtr) (srcCap pivotCap : Cap) :
    SEMonad Unit CnodeInvocation := do
  let newSrcCap ← NonDetE.returnOk <| updateCapData true snd srcCap
  let newPivotCap ← NonDetE.returnOk <| updateCapData true pnd pivotCap
  NonDetE.whenE (newSrcCap = .nullCap) <| NonDetE.throwError .illegalOperation
  NonDetE.whenE (newPivotCap = .nullCap) <| NonDetE.throwError .illegalOperation
  NonDetE.returnOk <| .rotateCall newSrcCap newPivotCap srcSlot pivotSlot d

theorem copyTail_rotateA {label : Data} (hg : genInvocationType label = .cnodeRotate)
    (a0 a1 a2 a3 a4 a5 : Data) (rest : List Data) (e0 e1 : Cap) (erest : List Cap) (d : CslotPtr) :
    copyTailA label (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest) (e0 :: e1 :: erest) d =
      rotSpecA e0 e1 a1 a2 a4 a5 d (rotFinA a0 a3 d) := by
  have hnc : GenInvocationLabels.cnodeRotate ∉ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by decide
  unfold copyTailA rotSpecA rotChkSA rotFinA
  simp [hg, hnc, NonDetE.returnOk, the]

theorem copyTail_rotate_shortA {label : Data} (hg : genInvocationType label = .cnodeRotate)
    (args : List Data) (excaps : List Cap) (d : CslotPtr) (h : ¬ (args.length > 5 ∧ excaps.length > 1)) :
    copyTailA label args excaps d = NonDetE.throwError .truncatedMessage := by
  have hnc : GenInvocationLabels.cnodeRotate ∉ GenInvocationLabels.uptoEnum .cnodeCopy .cnodeMutate := by decide
  unfold copyTailA
  simp only [hg, hnc, and_false, ↓reduceIte, reduceCtorEq, true_and, if_neg h]

theorem rotFin_runA (pnd snd : Data) (d sl pl : CslotPtr) (sC pC : Cap) (σ : State Unit) :
    (rotFinA pnd snd d sl pl sC pC).run σ =
      ({(if updateCapData true snd sC = .nullCap then .error .illegalOperation
        else if updateCapData true pnd pC = .nullCap then .error .illegalOperation
        else .ok (.rotateCall (updateCapData true snd sC) (updateCapData true pnd pC) sl pl d), σ)}, False) := by
  unfold rotFinA
  by_cases h1 : updateCapData true snd sC = .nullCap
  · simp only [NonDetE.returnOk, ndE_pure_bindA, NonDetE.whenE, h1, ↓reduceIte, NonDetE.throwError,
      ndE_throw_bindA]; rfl
  · by_cases h2 : updateCapData true pnd pC = .nullCap
    · simp only [NonDetE.returnOk, ndE_pure_bindA, NonDetE.whenE, h1, h2, ↓reduceIte, NonDetE.throwError,
        ndE_throw_bindA]; rfl
    · simp only [NonDetE.returnOk, ndE_pure_bindA, NonDetE.whenE, h1, h2, ↓reduceIte]; rfl

theorem run_whenE_falseA {σ ε : Type} {P : Prop} [Decidable P] (h : ¬ P) (m : NonDetE σ ε Unit) (s : σ) :
    (NonDetE.whenE P m).run s = ({(.ok (), s)}, False) := by
  simp only [NonDetE.whenE, h, ↓reduceIte]; rfl

theorem run_unlessE_trueA {σ ε : Type} {P : Prop} [Decidable P] (h : P) (m : NonDetE σ ε Unit) (s : σ) :
    (NonDetE.unlessE P m).run s = ({(.ok (), s)}, False) := by
  simp only [NonDetE.unlessE, h, ↓reduceIte]; rfl

end

/-! ## `rotate_slots` -/

theorem slot_eq_eqA (a b : obj.Slot) : obj.Slot.Insts.CoreCmpPartialEqSlot.eq a b = ok (decide (a = b)) := rfl

theorem slot_ne_eqA (a b : obj.Slot) :
    core.cmp.PartialEq.ne.trait_default obj.Slot.Insts.CoreCmpPartialEqSlot a b = ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [obj.Slot.Insts.CoreCmpPartialEqSlot.eq]
  exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

/-- `extra[0]` (the pivot root) and `extra[1]` (the source root) against the spec's extra caps (x86 `ExtraRel2`). -/
def ExtraRel2A (th : TypedHeapA) (mem : U64 → U64) (x0 x1 : U64) (excaps : List Fl4SpecA64.Cap) : Prop :=
  (x0 = 0#u64 ∧ excaps = []) ∨
  (x0 ≠ 0#u64 ∧ IsSlotA th x0 ∧ ∃ a, CapRelA (capAtA mem x0) a ∧
    ((x1 = 0#u64 ∧ excaps = [a]) ∨
     (x1 ≠ 0#u64 ∧ IsSlotA th x1 ∧ ∃ a' rest, CapRelA (capAtA mem x1) a' ∧ excaps = a :: a' :: rest)))

theorem ExtraRel2A.one {th : TypedHeapA} {mem : U64 → U64} {x0 x1 : U64} {excaps : List Fl4SpecA64.Cap}
    (h : ExtraRel2A th mem x0 x1 excaps) : ExtraRelA th mem x0 excaps := by
  rcases h with h | ⟨h1, h2, a, ha, ⟨-, rfl⟩ | ⟨-, -, a', rest, -, rfl⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, a, [], ha, rfl⟩
  · exact Or.inr ⟨h1, h2, a, a' :: rest, ha, rfl⟩

/-- FL4's `rotate_slots` outcome against the spec's `rotSpecA` with tail `K` (module docstring). -/
def RotRelA (th : TypedHeapA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (c0 c1 : capability.Cap)
    (dsl : Fl4SpecA64.CslotPtr) (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation)
    (K : Fl4SpecA64.CslotPtr → Fl4SpecA64.CslotPtr → Fl4SpecA64.Cap → Fl4SpecA64.Cap →
      Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) :
    core.result.Result (obj.Slot × obj.Slot) error.Exc → Prop
  | .Err e => ∃ e', msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e'
  | .Ok (x, y) => ∃ sl pl, SlotResRelA th mem c1 (.Ok x) (.ok sl) ∧ SlotResRelA th mem c0 (.Ok y) (.ok pl) ∧
      pl ≠ sl ∧ pl ≠ dsl ∧ (sl ≠ dsl → capAtA mem (cslotAddrA dsl) = .Null) ∧
      capAtA mem x ≠ .Null ∧ capAtA mem y ≠ .Null ∧
      ∃ srcA pivA, CapEqA (capAtA mem x) srcA ∧ CapEqA (capAtA mem y) pivA ∧
        Fl4SpecA64.getCap (Z := Unit) sl σ = ({(srcA, σ)}, False) ∧
        Fl4SpecA64.getCap (Z := Unit) pl σ = ({(pivA, σ)}, False) ∧
        msp.run σ = (K sl pl srcA pivA).run σ

theorem RotRelA.congr {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} {c0 c1 : capability.Cap}
    {dsl : Fl4SpecA64.CslotPtr} {msp msp' : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation}
    {K : Fl4SpecA64.CslotPtr → Fl4SpecA64.CslotPtr → Fl4SpecA64.Cap → Fl4SpecA64.Cap →
      Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation}
    (h : msp.run σ = msp'.run σ) {prog : Result (core.result.Result (obj.Slot × obj.Slot) error.Exc)}
    (hp : prog ⦃ r => RotRelA th mem σ c0 c1 dsl msp' K r ⦄) :
    prog ⦃ r => RotRelA th mem σ c0 c1 dsl msp K r ⦄ := by
  refine WP.spec_mono hp ?_
  intro r hq
  match r, hq with
  | .Err e, ⟨e', h2, h3⟩ => exact ⟨e', h.trans h2, h3⟩
  | .Ok (x, y), ⟨sl, pl, a1, a2, a3, a4, a5, a6, a7, srcA, pivA, h8, h9, g1, g2, h10⟩ =>
    exact ⟨sl, pl, a1, a2, a3, a4, a5, a6, a7, srcA, pivA, h8, h9, g1, g2, h.trans h10⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`rotate_slots` refines the spec's Rotate branch up to the new caps** (module docstring; x86 `decode_rotate_rel`'s
first half). -/
theorem rotate_slots_relA {th : TypedHeapA} {kb : U64} (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hP : PlaceA th kb)
    (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 x1 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (e0 e1 : Fl4SpecA64.Cap) (hc0 : CapRelA (capA st s x0) e0) (hv0 : CapValidA th (capA st s x0))
    (hc1 : CapRelA (capA st s x1) e1) (hv1 : CapValidA th (capA st s x1))
    (a3 a4 a6 a7 : U64)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok a3) (h4 : msg.syscall_arg st s (L.curW s) buf 4#u64 = ok a4)
    (h6 : msg.syscall_arg st s (L.curW s) buf 6#u64 = ok a6) (h7 : msg.syscall_arg st s (L.curW s) buf 7#u64 = ok a7)
    (dsl : Fl4SpecA64.CslotPtr) (pd : U64) (hpd1 : dsl.1 = (specPtr pd)) (hpd : th pd = some (.cnode dsl.2.length))
    (K : Fl4SpecA64.CslotPtr → Fl4SpecA64.CslotPtr → Fl4SpecA64.Cap → Fl4SpecA64.Cap →
      Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) :
    cnode.rotate_slots st s buf extra (cslotAddrA dsl) ⦃ r =>
      RotRelA th (L.mem s) σ (capA st s x0) (capA st s x1) dsl
        (rotSpecA e0 e1 a3.bv a4.bv a6.bv a7.bv dsl K) K r ⦄ := by
  have hAd : AbsSlotA th dsl := ⟨pd, hpd1, Or.inl hpd⟩
  unfold cnode.rotate_slots
  simp only [cur_thread_ok, h3, h4, h6, h7, hx0, hx1, bind_ok]
  rw [capA_eq s x0, capA_eq s x1]
  simp only [bind_ok]
  -- the source slot
  rw [show cspace.lookup_source_slot st s (capA st s x1) a6 a7 =
    cspace.lookup_slot_for_cnode_op st s true (capA st s x1) a6 a7 from rfl]
  obtain ⟨r1, hr1, ee1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA th s σ hR hV true (capA st s x1) e1 hc1 hv1 a6 a7)
  rw [hr1]; simp only [bind_ok]
  have hls : (Fl4SpecA64.lookupSourceSlot (Z := Unit) e1 (Fl4SpecA64.dataToCptr a6.bv)
      (Fl4SpecA64.dataToNat a7.bv)).run σ = ({(ee1, σ)}, False) := he1
  cases r1 with
  | Err e =>
    cases ee1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact ⟨e', run_bind_errorA hls _, hrel1⟩
  | Ok src =>
    cases ee1 with
    | error _ => exact hrel1.elim
    | ok sl =>
      obtain ⟨rfl, ps, hps1, hps, hcr1⟩ := hrel1
      refine RotRelA.congr (run_bind_okA hls _) ?_
      have hAs : AbsSlotA th sl := ⟨ps, hps1, Or.inl hps⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      -- the pivot slot
      rw [show cspace.lookup_pivot_slot st s (capA st s x0) a3 a4 =
        cspace.lookup_slot_for_cnode_op st s true (capA st s x0) a3 a4 from rfl]
      obtain ⟨r2, hr2, ee2, he2, hrel2⟩ := spec_existsA
        (lookup_slot_for_cnode_op_refinesA th s σ hR hV true (capA st s x0) e0 hc0 hv0 a3 a4)
      rw [hr2]; simp only [bind_ok]
      have hlp : (Fl4SpecA64.lookupPivotSlot (Z := Unit) e0 (Fl4SpecA64.dataToCptr a3.bv)
          (Fl4SpecA64.dataToNat a4.bv)).run σ = ({(ee2, σ)}, False) := he2
      cases r2 with
      | Err e =>
        cases ee2 with
        | ok _ => exact hrel2.elim
        | error e' =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          rw [WP.spec_ok]
          exact ⟨e', run_bind_errorA hlp _, hrel2⟩
      | Ok piv =>
        cases ee2 with
        | error _ => exact hrel2.elim
        | ok pl =>
          obtain ⟨rfl, pp, hpl1, hpl, hcr2⟩ := hrel2
          refine RotRelA.congr (run_bind_okA hlp _) ?_
          have hAp : AbsSlotA th pl := ⟨pp, hpl1, Or.inl hpl⟩
          simp only [bind_ok, slot_eq_eqA]
          by_cases e1 : cslotAddrA pl = cslotAddrA sl
          · simp only [show decide (cslotAddrA pl = cslotAddrA sl) = true from decide_eq_true e1, ↓reduceIte,
              error.illegal]
            rw [WP.spec_ok]
            refine ⟨.illegalOperation, ?_, trivial⟩
            have := cslotAddrA_inj hP hAp hAs e1
            simp only [this, true_or, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError,
              ndE_throw_bindA]; rfl
          have e1' : pl ≠ sl := fun h => e1 (by rw [h])
          by_cases e2 : cslotAddrA pl = cslotAddrA dsl
          · simp only [show decide (cslotAddrA pl = cslotAddrA sl) = false from decide_eq_false e1,
              show decide (cslotAddrA pl = cslotAddrA dsl) = true from decide_eq_true e2, Bool.false_eq_true,
              ↓reduceIte, error.illegal]
            rw [WP.spec_ok]
            refine ⟨.illegalOperation, ?_, trivial⟩
            have := cslotAddrA_inj hP hAp hAd e2
            simp only [this, or_true, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError,
              ndE_throw_bindA]; rfl
          have e2' : pl ≠ dsl := fun h => e2 (by rw [h])
          simp only [show decide (cslotAddrA pl = cslotAddrA sl) = false from decide_eq_false e1,
            show decide (cslotAddrA pl = cslotAddrA dsl) = false from decide_eq_false e2, Bool.false_eq_true,
            ↓reduceIte, slot_ne_eqA, bind_ok]
          refine RotRelA.congr (run_bind_okA (run_whenE_falseA (not_or.2 ⟨e1', e2'⟩) _ σ) _) ?_
          obtain ⟨srcA, hsca, hgs⟩ := hR.slot_capA hps1 hps
          obtain ⟨pivA, hpca, hgp⟩ := hR.slot_capA hpl1 hpl
          by_cases e3 : cslotAddrA sl = cslotAddrA dsl
          on_goal 1 =>
            have e3' : sl = dsl := cslotAddrA_inj hP hAs hAd e3
            simp only [show decide (cslotAddrA sl ≠ cslotAddrA dsl) = false from decide_eq_false (fun h => h e3),
              Bool.false_eq_true, ↓reduceIte]
            refine RotRelA.congr (run_bind_okA (run_unlessE_trueA e3' _ σ) _) ?_
            have hdd : sl ≠ dsl → capAtA (L.mem s) (cslotAddrA dsl) = .Null := fun h => absurd e3' h
          on_goal 2 =>
            have e3' : sl ≠ dsl := fun h => e3 (by rw [h])
            simp only [show decide (cslotAddrA sl ≠ cslotAddrA dsl) = true from decide_eq_true e3, ↓reduceIte]
            unfold cdt.ensure_empty_slot
            rw [capA_eq s (cslotAddrA dsl)]
            simp only [bind_ok]
            obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
            replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
            have hee := ensureEmpty_runA dsl σ hgd
            have hun : (Fl4Spec.NonDetE.unlessE (sl = dsl) (Fl4SpecA64.ensureEmpty dsl) :
                Fl4SpecA64.SEMonad Unit Unit).run σ = (Fl4SpecA64.ensureEmpty (Z := Unit) dsl).run σ := by
              simp only [Fl4Spec.NonDetE.unlessE, e3', ↓reduceIte]
            by_cases hdn : capA st s (cslotAddrA dsl) = .Null
            swap
            · rw [cap_is_null_neA hdn]
              simp only [bind_ok, Bool.false_eq_true, ↓reduceIte,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok]
              rw [WP.spec_ok]
              have : ad ≠ .nullCap := hcad.ne_null hdn
              simp only [this, ↓reduceIte] at hee
              exact ⟨.deleteFirst, run_bind_errorA (hun.trans hee) _, trivial⟩
            have hadn : ad = .nullCap := by have h := hcad.2; rw [hdn] at h; exact h.symm
            simp only [hadn, ↓reduceIte] at hee
            rw [hdn, cap_is_null_nullA]
            simp only [bind_ok, ↓reduceIte]
            refine RotRelA.congr (run_bind_okA (hun.trans hee) _) ?_
            have hdd : sl ≠ dsl → capAtA (L.mem s) (cslotAddrA dsl) = .Null := fun _ => hdn
          all_goals
            unfold rotChkSA
            rw [capA_eq s (cslotAddrA sl)]
            simp only [bind_ok]
            refine RotRelA.congr (run_bind_okA (run_liftEA hgs) _) ?_
            by_cases hsn : capA st s (cslotAddrA sl) = .Null
            · rw [hsn, cap_is_null_nullA]
              have : srcA = .nullCap := by have h := hsca.2; rw [capAtA_eq, hsn] at h; exact h.symm
              simp only [bind_ok, ↓reduceIte, cnode.missing_source]
              rw [WP.spec_ok]
              refine ⟨.failedLookup true (.missingCapability a7.val), ?_, ⟨rfl, rfl⟩⟩
              simp only [this, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
            have hsan : srcA ≠ .nullCap := hsca.ne_null hsn
            rw [cap_is_null_neA hsn]
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            rw [capA_eq s (cslotAddrA pl)]
            simp only [bind_ok]
            refine RotRelA.congr (run_bind_okA (run_whenE_falseA hsan _ σ) _)
              (RotRelA.congr (run_bind_okA (run_liftEA hgp) _) ?_)
            by_cases hpn : capA st s (cslotAddrA pl) = .Null
            · rw [hpn, cap_is_null_nullA]
              have : pivA = .nullCap := by have h := hpca.2; rw [capAtA_eq, hpn] at h; exact h.symm
              simp only [bind_ok, ↓reduceIte, cnode.missing_source]
              rw [WP.spec_ok]
              refine ⟨.failedLookup false (.missingCapability a4.val), ?_, ⟨rfl, rfl⟩⟩
              simp only [this, Fl4Spec.NonDetE.whenE, ↓reduceIte, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]; rfl
            have hpan : pivA ≠ .nullCap := hpca.ne_null hpn
            rw [cap_is_null_neA hpn]
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            refine RotRelA.congr (run_bind_okA (run_whenE_falseA hpan _ σ) _) ?_
            rw [WP.spec_ok]
            exact ⟨sl, pl, ⟨rfl, ps, hps1, hps, hcr1⟩, ⟨rfl, pp, hpl1, hpl, hcr2⟩, e1', e2', hdd, hsn, hpn,
              srcA, pivA, hsca.2, hpca.2, hgs, hgp, rfl⟩

end

/-! ## `decode_rotate` -/

private theorem capEqA_update {c nc : capability.Cap} {a : Fl4SpecA64.Cap} {d : Fl4SpecA64.Data}
    (heq : CapEqA c a) (hupd : absCapA nc = Fl4SpecA64.updateCapData true d (absCapA c)) :
    CapEqA nc (Fl4SpecA64.updateCapData true d a) := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · rw [← heq]; exact CapEqA.of_abs hupd
    · obtain ⟨asid', va', rfl, has, hva⟩ := CapEqA.pt_mapped_iff.mp heq
      have hu1 : Fl4SpecA64.updateCapData true d (.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va')))) =
          .archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va'))) := rfl
      have hu2 : Fl4SpecA64.updateCapData true d (absCapA (.PageTable p true asid va)) =
          .archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va.bv))) := by
        rw [← has]; rfl
      rw [hu1]; rw [hu2] at hupd
      cases nc with
      | PageTable p' m' asid'' va'' =>
        cases m'
        · simp [absCapA, mapDataA] at hupd
        · simp only [absCapA, mapDataA, ↓reduceIte, Fl4SpecA64.Cap.archObjectCap.injEq,
            Fl4SpecA64.ArchCap.pageTableCap.injEq, Option.some.injEq, Prod.mk.injEq, true_and] at hupd
          exact ⟨hupd.1, hupd.2.1, by rw [hupd.2.2]; exact hva⟩
      | Frame _ _ _ _ _ ept _ _ => cases ept <;> simp [absCapA, absFrameE] at hupd
      | _ => simp [absCapA] at hupd
  | _ => rw [← heq]; exact CapEqA.of_abs hupd

private theorem capOk_of_capEqA {nd : Fl4SpecA64.Irq → Fl4SpecA64.ObjRef} {sl : Fl4SpecA64.CslotPtr}
    {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a) (hok : CapOkA nd sl (absCapA c)) :
    CapOkA nd sl a := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · rw [← h]; exact hok
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h
      refine ⟨fun irq hirq hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
      have hi := hok.1 irq hirq hsl; simp [IrqCapA, absCapA] at hi
  | _ => rw [← h]; exact hok

/-- **A root-kind result of `update_cap_data` is the source cap itself** (the rootOnce `copied_cap` fact for Rotate's swap). -/
theorem objects.update_cap_data.rootA (pr : Bool) (data : U64) (c : capability.Cap) :
    objects.update_cap_data pr data c ⦃ m => ∀ r, RootKindA r m → m = c ⦄ := by
  have nr : ∀ {r : U64} {x : capability.Cap}, (∀ r', ¬ RootKindA r' x) → RootKindA r x → False :=
    fun h hk => h _ hk
  cases c
  case Endpoint p b sd rc g gr =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 fun r hk => by rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · split <;> exact (WP.spec_ok _).2 fun r hk => by
        rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  case Notification p b sd rc =>
    simp only [objects.update_cap_data]
    split
    · exact (WP.spec_ok _).2 fun r hk => by rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · split <;> exact (WP.spec_ok _).2 fun r hk => by
        rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  case CNode p rd gs g =>
    simp only [objects.update_cap_data]
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
    split
    · exact (WP.spec_ok _).2 fun r hk => by rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      refine WP.spec_bind (Pₘ := fun _ => True) (by first | p0_auto | p0_split) fun _ _ => ?_
      exact (WP.spec_ok _).2 fun r hk => by rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  all_goals (simp only [objects.update_cap_data]; exact (WP.spec_ok _).2 fun _ _ => rfl)

/-- An untyped cap is kept by `update_cap_data true` (Rotate's and Mutate's preserving update). -/
theorem update_utA {c c' : capability.Cap} {w : Fl4SpecA64.Data} (hu : isUtA c = true)
    (h : absCapA c' = Fl4SpecA64.updateCapData true w (absCapA c)) : absCapA c' = absCapA c := by
  obtain ⟨p, b, i, e, rfl⟩ := isUtA_ut hu
  rw [h]
  simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap,
    Fl4SpecA64.isArchCap]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`decode_rotate` refines the spec's Rotate branch** (after the target slot lookup), then `set_thread_state
Restart` and `invoke_cnode` (`cap_swap_jA`, or `cap_move2_jA`) (x86 `decode_rotate_rel`; module docstring). -/
theorem decode_rotate_relA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (slbl : Fl4SpecA64.Data) (hg : Fl4SpecA64.genInvocationType slbl = .cnodeRotate)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length) (h2 : 2 ≤ args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 x1 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRel2A Z.th (L.mem s) x0 x1 excaps)
    (dsl : Fl4SpecA64.CslotPtr) (pd : U64) (hpd1 : dsl.1 = (specPtr pd)) (hpd : Z.th pd = some (.cnode dsl.2.length))
    (hpdn : ¬ IrqNodeA (L.ksb s) pd) :
    cnode.decode_rotate st s length buf extra (cslotAddrA dsl) ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (copyTailA slbl ((args.map UScalar.bv).drop 2) excaps dsl) s a res ⦄ := by
  have hR := E.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := E.j.1.cv
  have hP := E.j.1.place
  unfold cnode.decode_rotate
  by_cases h8 : length < 8#u64
  · rw [if_pos h8]
    simp only [error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, .truncatedMessage, ?_, trivial⟩
    rw [copyTail_rotate_shortA hg _ _ _ (fun ⟨h, _⟩ => by simp at h; scalar_tac)]; rfl
  rw [if_neg h8]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rest, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 rest, args = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest := by
    match args with
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      exfalso; simp at hlen; scalar_tac
  simp only [List.map_cons, List.drop_succ_cons, List.drop_zero]
  rw [hx0]; simp only [bind_ok, obj.Slot.is_null]
  rcases hex with ⟨rfl, rfl⟩ | ⟨hx0n, hx0s, e0, hca0, hx1r⟩
  · simp only [decide_true, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, .truncatedMessage, ?_, trivial⟩
    rw [copyTail_rotate_shortA hg _ _ _ (fun ⟨_, h⟩ => by simp at h)]; rfl
  simp only [hx0n, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hx1]; simp only [bind_ok]
  rcases hx1r with ⟨rfl, rfl⟩ | ⟨hx1n, hx1s, e1, erest, hca1, rfl⟩
  · simp only [decide_true, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    refine ⟨rfl, .truncatedMessage, ?_, trivial⟩
    rw [copyTail_rotate_shortA hg _ _ _ (fun ⟨_, h⟩ => by simp at h)]; rfl
  simp only [hx1n, decide_false, Bool.false_eq_true, ↓reduceIte]
  simp only [cur_thread_ok, hargs 2#u64 a2 (by simp), hargs 5#u64 a5 (by simp), bind_ok]
  rw [copyTail_rotateA hg]
  obtain ⟨r, hr, hrel⟩ := spec_existsA (rotate_slots_relA s σ hR hV hP buf extra x0 x1 hx0 hx1 e0 e1 hca0
    (hV x0 hx0s) hca1 (hV x1 hx1s) a3 a4 a6 a7 (hargs 3#u64 a3 (by simp)) (hargs 4#u64 a4 (by simp))
    (hargs 6#u64 a6 (by simp)) (hargs 7#u64 a7 (by simp)) dsl pd hpd1 hpd (rotFinA a2.bv a5.bv dsl))
  rw [hr]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err e =>
    obtain ⟨e', h1, h2⟩ := hrel
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    rw [WP.spec_ok]
    exact ⟨rfl, e', h1, h2⟩
  | Ok v =>
    obtain ⟨x, y⟩ := v
    obtain ⟨sl, pl, ⟨rfl, ps, hps1, hps, hcr1⟩, ⟨rfl, pp, hpl1, hpl, hcr2⟩, hne1, hne2, hdd, hsn, hpn,
      srcA, pivA, hsrcEq, hpivEq, -, -, hmsp⟩ := hrel
    simp only [capAtA_eq] at hsn hpn hsrcEq hpivEq hmsp hdd
    refine InvPostA.congr hmsp ?_
    have hAs : AbsSlotA Z.th sl := ⟨ps, hps1, Or.inl hps⟩
    have hAp : AbsSlotA Z.th pl := ⟨pp, hpl1, Or.inl hpl⟩
    have hAd : AbsSlotA Z.th dsl := ⟨pd, hpd1, Or.inl hpd⟩
    obtain ⟨_, hsca, -⟩ := hR.slot_capA hps1 hps
    obtain ⟨_, hpca, -⟩ := hR.slot_capA hpl1 hpl
    obtain ⟨ns, hns, hnsw, hnsa, hnse, hnsv, -, hnssh⟩ :=
      update_relA true a5 (capA st s (cslotAddrA sl)) hsca.1 (CapRt.decodeF_encWf _ _)
    obtain ⟨np, hnp, hnpw, hnpa, hnpe, hnpv, -, hnpsh⟩ :=
      update_relA true a2 (capA st s (cslotAddrA pl)) hpca.1 (CapRt.decodeF_encWf _ _)
    have hrks : ∀ r, RootKindA r ns → ns = capA st s (cslotAddrA sl) := fun r hk => by
      have := objects.update_cap_data.rootA true a5 (capA st s (cslotAddrA sl)); rw [hns] at this
      exact (WP.spec_ok _).1 this r hk
    have hrkp : ∀ r, RootKindA r np → np = capA st s (cslotAddrA pl) := fun r hk => by
      have := objects.update_cap_data.rootA true a2 (capA st s (cslotAddrA pl)); rw [hnp] at this
      exact (WP.spec_ok _).1 this r hk
    set nsA := Fl4SpecA64.updateCapData true a5.bv srcA
    set npA := Fl4SpecA64.updateCapData true a2.bv pivA
    have hnsEq : CapEqA ns nsA := capEqA_update hsrcEq hnsa
    have hnpEq : CapEqA np npA := capEqA_update hpivEq hnpa
    have hfin := rotFin_runA a2.bv a5.bv dsl sl pl srcA pivA σ
    refine InvPostA.congr (hfin.trans (run_ofExceptA _ σ).symm) ?_
    simp only [bind_ok, uncurry_apply_pair, capA_eq, hns, hnp]
    by_cases hnsn : ns = .Null
    · subst hnsn
      have hnsAn : nsA = .nullCap := hnsEq.symm
      rw [cap_is_null_nullA]
      simp only [bind_ok, ↓reduceIte, error.illegal]
      rw [WP.spec_ok]
      exact ⟨rfl, .illegalOperation, by rw [run_ofExceptA]; simp [nsA, hnsAn], trivial⟩
    have hnsan : nsA ≠ .nullCap := CapRelA.ne_null ⟨hnsw, hnsEq⟩ hnsn
    rw [cap_is_null_neA hnsn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hnpn : np = .Null
    · subst hnpn
      have hnpAn : npA = .nullCap := hnpEq.symm
      rw [cap_is_null_nullA]
      simp only [bind_ok, ↓reduceIte, error.illegal]
      rw [WP.spec_ok]
      exact ⟨rfl, .illegalOperation, by rw [run_ofExceptA]; simp [nsA, npA, hnsan, hnpAn], trivial⟩
    have hnpan : npA ≠ .nullCap := CapRelA.ne_null ⟨hnpw, hnpEq⟩ hnpn
    rw [cap_is_null_neA hnpn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hinv : (ofExceptA (if nsA = .nullCap then .error .illegalOperation
        else if npA = .nullCap then .error .illegalOperation
        else .ok (Fl4SpecA64.CnodeInvocation.rotateCall nsA npA sl pl dsl))).run σ =
        ({(.ok (.rotateCall nsA npA sl pl dsl), σ)}, False) := by
      rw [run_ofExceptA]; simp [hnsan, hnpan]
    -- the caller's restart
    obtain ⟨xx, -, heq, hset, E2, -, hOK, -, hSI⟩ := E.restartA P Y hrun hcur hvs hvc
    rw [heq]; simp only [bind_ok, slot_eq_eqA]
    have hsS : IsSlotA Z.th (cslotAddrA sl) := hAs.isSlot hP
    have hpS : IsSlotA Z.th (cslotAddrA pl) := hAp.isSlot hP
    have hsO : cslotAddrA sl ∈ OS := hsub _ hsS
    have hpO : cslotAddrA pl ∈ OS := hsub _ hpS
    have hdO : cslotAddrA dsl ∈ OS := hsub _ (hAd.isSlot hP)
    have hT2 := hT.keepO hOK
    have hnul2 : ∀ y ∈ OS, ¬ IsSlotA Z.th y →
        capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
      fun y hy hn => by rw [hOK.capA hy]; exact hnul y hy hn
    have hsc2 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl) =
        capA st s (cslotAddrA sl) := hOK.capA hsO
    have hpc2 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA pl) =
        capA st s (cslotAddrA pl) := hOK.capA hpO
    have hsn2 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA sl) ≠ .Null := by
      rw [capAtA_eq, hsc2]; exact hsn
    have hpn2 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA pl) ≠ .Null := by
      rw [capAtA_eq, hpc2]; exact hpn
    have hcan : ∀ y ∈ OS, obj.sext48 y = ok y := fun y hy => OSOK.canon E.sys.ent.os P.win hy
    have hshs : shapeA ns = shapeA (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl)) := by
      rw [hsc2]; exact hnssh hnsn
    have hshp : shapeA np = shapeA (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA pl)) := by
      rw [hpc2]; exact hnpsh hnpn
    have hals : UA ns (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sl)) := by
      rw [hsc2]
      exact UA.of_shapeA (hnssh hnsn) (fun hu => ut_of_absA (hnssh hnsn) hu (update_utA hu hnsa))
    have halp : UA np (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA pl)) := by
      rw [hpc2]
      exact UA.of_shapeA (hnpsh hnpn) (fun hu => ut_of_absA (hnpsh hnpn) hu (update_utA hu hnpa))
    have hos : CapObjOkA Z ns := (E2.j.capObj hsS).of_shapeA hshs fun h => hnsv Z.th (by rw [← hsc2]; exact h)
    have hop : CapObjOkA Z np := (E2.j.capObj hpS).of_shapeA hshp fun h => hnpv Z.th (by rw [← hpc2]; exact h)
    have hofs : NodeOffA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) ns :=
      (NodeOffA.of_ctOff (E2.sys.sysl.ct _ hsO)).of_shapeA hshs
    have hofp : NodeOffA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) np :=
      (NodeOffA.of_ctOff (E2.sys.sysl.ct _ hpO)).of_shapeA hshp
    have hirq : ∀ (sl' : Fl4SpecA64.CslotPtr) (p : U64), sl'.1 = (specPtr p) → ¬ IrqNodeA (L.ksb s) p →
        ¬ IrqNodeA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (fl4Ptr sl'.1) :=
      fun sl' p h1 hn => by rw [L.ksb_wr, h1, fl4Ptr_specPtr]; exact hn
    have hsI := hirq sl ps hps1 (noIrq_of_cnRefA hP hV (hV x1 hx1s) hcr1)
    have hpI := hirq pl pp hpl1 (noIrq_of_cnRefA hP hV (hV x0 hx0s) hcr2)
    have hdI := hirq dsl pd hpd1 hpdn
    by_cases e3 : cslotAddrA sl = cslotAddrA dsl
    · -- the source is the destination: `cap_swap`
      have e3' : sl = dsl := cslotAddrA_inj hP hAs hAd e3
      simp only [show decide (cslotAddrA sl = cslotAddrA dsl) = true from decide_eq_true e3, ↓reduceIte]
      obtain ⟨s3, hs3, σ', hm, hJ, hT', hI⟩ := spec_existsA (cap_swap_jA E2 hT2 hsub hnul2 hAs hAp
        (fun h => hne1 h.symm) hsn2 hpn2 (hcan _ hsO) (hcan _ hpO) ⟨hnsw, hnsEq⟩ ⟨hnpw, hnpEq⟩ hnse hnpe hnsn hnpn
        hals halp hos hop (PtSrcA.of_shape hsS hshs) (PtSrcA.of_shape hpS hshp)
        (fun r hk => by rw [capAtA_eq, hsc2]; exact hrks r hk) (fun r hk => by rw [capAtA_eq, hpc2]; exact hrkp r hk))
      rw [hs3]; simp only [bind_ok]
      rw [WP.spec_ok]
      refine ⟨.rotateCall nsA npA sl pl dsl, hinv, _, hset, σ', _, ?_, hJ, hT',
        fun n h => hI (capOk_of_capEqA hnpEq (capOk_insA E2.j.1.irq (Or.inl hsI) hofp))
          (capOk_of_capEqA hnsEq (capOk_insA E2.j.1.irq (Or.inl hpI) hofs)) n (hSI n h)⟩
      dsimp only [Fl4SpecA64.invokeCnode]
      rw [if_pos e3']
      exact liftE_memA hm
    · -- two moves: the pivot to the destination, the source to the pivot
      have e3' : sl ≠ dsl := fun h => e3 (by rw [h])
      simp only [show decide (cslotAddrA sl = cslotAddrA dsl) = false from decide_eq_false e3, Bool.false_eq_true,
        ↓reduceIte]
      have hdn2 : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA dsl) = .Null := by
        rw [capAtA_eq, hOK.capA hdO]; exact hdd e3'
      have hsp : cslotAddrA sl ≠ cslotAddrA pl := fun h => hne1 (cslotAddrA_inj hP hAp hAs h.symm)
      obtain ⟨s4, hs4, L3⟩ := spec_existsA (cap_move2_jA E2 hT2 hsub hnul2 hAs hAp hAd hsp hsn2 hpn2 hdn2
        (hcan _ hpO) (hcan _ hdO) ⟨hnpw, hnpEq⟩ hnpe hnpn halp hop ⟨hnsw, hnsEq⟩ hnse hnsn hals hos (PtSrcA.of_shape hpS hshp) (PtSrcA.of_shape hsS hshs)
        (fun r hk => by rw [capAtA_eq, hpc2]; exact hrkp r hk) (fun r hk => by rw [capAtA_eq, hsc2]; exact hrks r hk))
      obtain ⟨s5, hs5, σ1', σ', hm1, hm2, hJ, hT', hI⟩ := spec_existsA L3
      rw [hs4]; simp only [bind_ok]
      rw [hs5]; simp only [bind_ok]
      rw [WP.spec_ok]
      refine ⟨.rotateCall nsA npA sl pl dsl, hinv, _, hset, σ', _, ?_, hJ, hT',
        fun n h => hI (capOk_of_capEqA hnpEq (capOk_insA E2.j.1.irq (Or.inl hdI) hofp))
          (capOk_of_capEqA hnsEq (capOk_insA E2.j.1.irq (Or.inl hpI) hofs)) n (hSI n h)⟩
      dsimp only [Fl4SpecA64.invokeCnode]
      rw [if_neg e3']
      exact liftE_memA (mem_bindA.2 ⟨((), σ1'), hm1, hm2⟩)

/-- **CNode Rotate**, decode and invoke (x86 `cnode_rotate_refines`): FL4's `cnode::decode` at label 28 against
l4v's `decode_cnode_invocation`, then `set_thread_state Restart` and `invoke_cnode`. -/
theorem cnode_rotate_refinesA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 28) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (x0 x1 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRel2A Z.th (L.mem s) x0 x1 excaps) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  have hg : Fl4SpecA64.genInvocationType slbl = .cnodeRotate := by rw [hlbl]; simp [cnodeLabelOfA, hl]
  have hin : Fl4SpecA64.genInvocationType slbl ∈
      Fl4SpecA64.GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by rw [hg]; decide
  obtain rfl : lbl = fl4_abi.label.CNodeRotate := by rw [u64_eq_iffA]; simp [hl]
  unfold cnode.decode
  have n1 : ¬ fl4_abi.label.CNodeRotate < fl4_abi.label.CNodeRevoke := by
    have := lblA_revoke; have := lblA_rotate; scalar_tac
  have n2 : ¬ fl4_abi.label.CNodeRotate > fl4_abi.label.CNodeRotate := by have := lblA_rotate; scalar_tac
  rw [if_neg n1, if_neg n2]
  by_cases h2 : length < 2#u64
  · rw [if_pos h2]
    simp only [error.truncated, bind_ok]
    rw [WP.spec_ok]
    exact ⟨⟨rfl, .truncatedMessage, decode_shortA _ _ _ σ hin _ (by simp; scalar_tac), trivial⟩, rfl⟩
  rw [if_neg h2]
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, args = y0 :: y1 :: rest := by
    match args with
    | [] => exfalso; simp at hlen; scalar_tac
    | [_] => exfalso; simp at hlen; scalar_tac
    | y0 :: y1 :: rest => exact ⟨y0, y1, rest, rfl⟩
  simp only [cur_thread_ok, hargs 0#u64 y0 (by simp), hargs 1#u64 y1 (by simp), bind_ok]
  simp only [List.map_cons]
  rw [decode_lookupA slbl ac excaps hin y0.bv y1.bv (rest.map UScalar.bv)]
  unfold cspace.lookup_target_slot
  obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ E.j.1.st E.j.1.cv false cap ac hca hcv y0 y1)
  have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac (Fl4SpecA64.dataToCptr y0.bv)
      (Fl4SpecA64.dataToNat y1.bv)).run σ = ({(e1, σ)}, False) := he1
  rw [hr1]; simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err e =>
    cases e1 with
    | ok _ => exact hrel1.elim
    | error e' =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, bind_tc_ok]
      rw [WP.spec_ok]
      exact ⟨⟨rfl, e', run_bind_errorA hlt _, hrel1⟩, rfl⟩
  | Ok dest =>
    cases e1 with
    | error _ => exact hrel1.elim
    | ok dsl =>
      obtain ⟨rfl, pd, hpd1, hpd, hcrd⟩ := hrel1
      have g1 : fl4_abi.label.CNodeRotate ≥ fl4_abi.label.CNodeCopy := by
        have := lblA_copy; have := lblA_rotate; scalar_tac
      have g2 : ¬ fl4_abi.label.CNodeRotate ≤ fl4_abi.label.CNodeMutate := by
        have := lblA_mutate; have := lblA_rotate; scalar_tac
      have k1 : ¬ fl4_abi.label.CNodeRotate = fl4_abi.label.CNodeRevoke := by rw [u64_eq_iffA]; simp
      have k2 : ¬ fl4_abi.label.CNodeRotate = fl4_abi.label.CNodeDelete := by
        rw [u64_eq_iffA]; simp [fl4_abi.label.CNodeDelete]
      have k3 : ¬ fl4_abi.label.CNodeRotate = fl4_abi.label.CNodeCancelBadgedSends := by
        rw [u64_eq_iffA]; simp [fl4_abi.label.CNodeCancelBadgedSends]
      simp only [g1, g2, k1, k2, k3, ↓reduceIte, bind_ok]
      obtain ⟨⟨r2, s2⟩, hdc, hpost⟩ := spec_existsA
        (decode_rotate_relA E P Y hrun hcur hvs hvc hT hsub hnul slbl hg length buf (y0 :: y1 :: rest) hlen
          (by simp) hargs x0 x1 hx0 hx1 excaps hex dsl pd hpd1 hpd (noIrq_of_cnRefA E.j.1.place E.j.1.cv hcv hcrd))
      rw [hdc]; simp only [bind_ok, uncurry_apply_pair]
      rw [WP.spec_ok]
      simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at hpost
      exact ⟨InvPostA.of_run (run_bind_okA hlt _) hpost, rfl⟩

/-- **`cnode::decode` refines l4v's CNode decode** for the labels covered so far (x86 `cnode_decode_refines`,
restricted; gen 11: moved from `CnodeCopyA` and extended in place with Rotate, ruling 14:30Z item 1): Copy, Mint,
Move, Mutate (24..27), Rotate (28) and every label outside 21..28. Revoke, Delete and CancelBadgedSends (21..23) are
held (ruling 14:30Z item 2). The extra caps: `ExtraRel2A` (Copy's `ExtraRelA` by `ExtraRel2A.one`). -/
theorem cnode_decode_refinesA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val < 21 ∨ 28 < lbl.val ∨ (24 ≤ lbl.val ∧ lbl.val ≤ 27) ∨ lbl.val = 28) (length buf : U64)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (x0 x1 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1)
    (excaps : List Fl4SpecA64.Cap) (hex : ExtraRel2A Z.th (L.mem s) x0 x1 excaps) :
    cnode.decode st arI s a lbl length cap buf extra ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) s a
        (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  rcases hl with h | h | h | h
  · exact cnode_illegal_refinesA arI lbl slbl hlbl (Or.inl h) length buf _ cap ac extra excaps
  · exact cnode_illegal_refinesA arI lbl slbl hlbl (Or.inr h) length buf _ cap ac extra excaps
  · exact cnode_copy_refinesA arI E P Y hrun hcur hvs hvc hT hsub hnul lbl slbl hlbl h length buf args hlen hargs
      cap ac hca hcv x0 hx0 excaps hex.one
  · exact cnode_rotate_refinesA arI E P Y hrun hcur hvs hvc hT hsub hnul lbl slbl hlbl h length buf args hlen hargs
      cap ac hca hcv x0 x1 hx0 hx1 excaps hex

end

end

end Fl4ProofsA64.P3
