/-
P4 (DESIGN.md §9), confidentiality **C9: the five architecture decoders under `trunc`** (`State DetExt` → `State Unit`).

`TSX` (`ConfTruncArch`) for `decodeFrameInvocation`, `decodePageTableInvocation`, `decodeVspaceInvocation`,
`decodeAsidControlInvocation` and `decodeAsidPoolInvocation`: every outcome at `DetExt`, truncated, is an outcome at `Unit`.
So the integrity side's decode facts, proved at `Unit`, apply to a `DetExt` decode. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfTruncArch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem TSX.handleE {ε ε' α : Type} {m : NonDetE (State DetExt) ε α} {m' : NonDetE (State Unit) ε α}
    {h : ε → NonDetE (State DetExt) ε' α} {h' : ε → NonDetE (State Unit) ε' α}
    (hm : TSX m m') (hh : ∀ e, TSX (h e) (h' e)) : TSX (NonDetE.handleE m h) (NonDetE.handleE m' h') := by
  unfold TSX NonDetE.handleE
  refine TSR.bind hm fun a b hab => ?_
  subst hab
  cases a with
  | ok x => exact TS.pure _
  | error e => exact hh e

/-- The deterministic choice is one of the choices of the nondeterministic one. -/
theorem tsl_selectExt {D : Type} (f : State DetExt → D) (S : Set D) :
    TS (selectExt f S : SMonad DetExt D) (selectExt f S : SMonad Unit D) := by
  intro s x t h
  unfold selectExt at h ⊢
  obtain ⟨⟨s0, s1⟩, h1, ⟨y, s2⟩, h2, ⟨u, s3⟩, h3, h4⟩ := h
  obtain ⟨hs0, hs1⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h1)
  obtain ⟨hy, hs2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h2)
  obtain ⟨hm, h3'⟩ := h3
  obtain ⟨-, hs3⟩ := Prod.mk.inj h3'
  obtain ⟨hx, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h4)
  have et : t = s := by rw [ht, hs3, hs2, hs1]
  have hS : x ∈ S := by rw [hx]; exact hm
  refine ⟨x, rfl, (trunc s, trunc s), Set.mem_singleton _, (x, trunc s), ⟨hS, rfl⟩, ((), trunc s), ⟨hS, rfl⟩, ?_⟩
  rw [et]; exact Set.mem_singleton _

theorem tsx_resolveAddressBits : ∀ (n : Nat) (c : Cap) (r : CapRef), r.length = n →
    TSX (resolveAddressBits' (c, r) : LFMonad DetExt (CslotPtr × CapRef)) (resolveAddressBits' (c, r)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c r hr
    rw [resolveAddressBits'.eq_def, resolveAddressBits'.eq_def]
    cases c with
    | cnodeCap oref radixBits guard =>
      dsimp only
      split
      · exact TSX.liftE TS.fail
      refine TSX.bind (TSX.whenE _ (TSX.throw _)) fun _ => ?_
      refine TSX.bind (TSX.whenE _ (TSX.throw _)) fun _ => ?_
      refine TSX.bind (TSX.pure _) fun _ => ?_
      split
      · exact TSX.pure _
      rename_i h0 hrest
      refine TSX.bind (TSX.liftE (tsl_getCap _)) fun nc => ?_
      split
      · refine ih _ ?_ _ _ rfl
        have : r.length ≠ 0 := fun h => hrest (List.drop_eq_nil_of_le (by omega))
        simp only [List.length_drop]; omega
      · exact TSX.pure _
    | _ => exact TSX.throw _

theorem tsx_lookupTargetSlot (c : Cap) (r : CapRef) (d : Nat) :
    TSX (lookupTargetSlot c r d : SEMonad DetExt CslotPtr) (lookupTargetSlot c r d) := by
  unfold lookupTargetSlot lookupSlotForCnodeOp lookupErrorOnFailure resolveAddressBits
  split
  · refine TSX.bind (TSX.whenE _ (TSX.throw _)) fun _ => TSX.handleE ?_ fun _ => TSX.throw _
    refine TSX.bind (TSX.pure _) fun _ => TSX.bind (tsx_resolveAddressBits _ _ _ rfl) fun x => ?_
    obtain ⟨slot, rem⟩ := x
    cases rem with
    | nil => exact TSX.pure _
    | cons _ _ => exact TSX.throw _
  · exact TSX.throw _

theorem tsx_findVspace_err (s : Bool) (a : Asid) :
    TSX (lookupErrorOnFailure s (findVspaceForAsid a) : SEMonad DetExt ObjRef) (lookupErrorOnFailure s (findVspaceForAsid a)) := by
  unfold lookupErrorOnFailure
  exact TSX.handleE (tsx_findVspaceForAsid a) fun _ => TSX.throw _

macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsx_findVspace_err _ _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsx_lookupTargetSlot _ _ _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact tsl_selectExt _ _)
macro_rules
  | `(tactic| tsim1) => `(tactic| exact TS.getsThe (fun _ => rfl))

set_option maxHeartbeats 4000000 in
theorem tsx_decodeFrameInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodeFrameInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) (decodeFrameInvocation label args cte cap ex) := by
  simp only [decodeFrameInvocation, decodeFrInvMap, decodeFrInvFlush, checkVspaceRoot]; tsim

set_option maxHeartbeats 4000000 in
theorem tsx_decodePageTableInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodePageTableInvocation label args cte cap ex : SEMonad DetExt ArchInvocation)
      (decodePageTableInvocation label args cte cap ex) := by
  simp only [decodePageTableInvocation, decodePtInvMap, checkVspaceRoot]; tsim

set_option maxHeartbeats 4000000 in
theorem tsx_decodeVspaceInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodeVspaceInvocation label args cte cap ex : SEMonad DetExt ArchInvocation) (decodeVspaceInvocation label args cte cap ex) := by
  simp only [decodeVspaceInvocation, decodeVsInvFlush, checkVspaceRoot]; tsim

set_option maxHeartbeats 4000000 in
theorem tsx_decodeAsidControlInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodeAsidControlInvocation label args cte cap ex : SEMonad DetExt ArchInvocation)
      (decodeAsidControlInvocation label args cte cap ex) := by
  simp only [decodeAsidControlInvocation]; tsim

set_option maxHeartbeats 4000000 in
theorem tsx_decodeAsidPoolInvocation (label : Data) (args : List Data) (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    TSX (decodeAsidPoolInvocation label args cte cap ex : SEMonad DetExt ArchInvocation)
      (decodeAsidPoolInvocation label args cte cap ex) := by
  simp only [decodeAsidPoolInvocation]; tsim

end

end Fl4ProofsA64.P4
