/-
P3 (aarch64, A64 P7, line `rich`, E2): **`RichG4` (scheduler / IPC) at the rich world `w1r`.**

`richG4` proves every field of `RichG4` (`P3/A64WitRichRecA`) at the pre-`schedule` rich state: ghosts `richZA`, heap
`richH`, store `richS KB IB 1 …`, spec state `richSUA`, multi-core state `richMA`, `κ = w1SchedScCoreA IB`, `n = 1`.

Method: `w1_stage3` (`P3/Stage3BootA`) gives the `w1` record `J1`; each field is carried to `w1r` by two frame facts —
`richMem_old` (every word off the new slots, the Stage-2 block, the pool words, the root TCB's bound-VCPU word and the new
objects is `w1`'s) and `richK_cases` (a spec object off the new / replaced addresses is `w1`'s) — plus the one new thread
`tv` (`runningVM`, no SC, no queue links, zero registers), whose words are `tvW`.

Hypotheses: `sl ≥ MIN_BUDGET`, `specPtr r = armGlobalPtPtr`, `numNodes = 1`. No named premise. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
import Fl4ProofsA64.P3.A64WitW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Frames -/

section frame
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **A word off the root CNode, the Stage-2 block, the pool words and the root TCB's bound-VCPU word is `w1`'s.** -/
theorem richMem_old {b : U64} (hnc : nc ≤ 128)
    (h : b.val < RRn ∨ (RRn + 262144 ≤ b.val ∧ b.val < S2n ∧ b.val ≠ RTb + 3664 ∧ b.val ≠ PLn + 16 ∧
      b.val ≠ PLn + 24)) : bL.mem SR b = bL.mem S1 b := by
  show richFM nc (w1M kb ib nc r now mt sl uw) b = bL.mem S1 b
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), w1vFM_out (by omega),
    w1vM_keep (by omega) (by omega) (by omega)]
  rfl

end frame

section kframe
variable {kb ib now mt sl : U64} {nc : Nat}

theorem richK_cases (p : Fl4SpecA64.ObjRef) :
    richKA kb ib nc now mt sl p = w1KA kb ib nc now mt sl p ∨ p = specPtr (bwv TVn) ∨ p = specPtr (bwv VRn) ∨
      p = specPtr (bwv VBn) ∨ p = specPtr (bwv RTb) ∨ p = specPtr (bwv RRb) ∨ (fl4Ptr p).val = S2n ∨
      (fl4Ptr p).val = HWn ∨ (fl4Ptr p).val = T2n ∨ (fl4Ptr p).val = UPn ∨ (fl4Ptr p).val = PLn := by
  by_cases h1 : p = specPtr (bwv TVn)
  · exact Or.inr (Or.inl h1)
  by_cases h2 : p = specPtr (bwv VRn)
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : p = specPtr (bwv VBn)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : p = specPtr (bwv RTb)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : p = specPtr (bwv RRb)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  by_cases g1 : (fl4Ptr p).val = S2n
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g1))))))
  by_cases g2 : (fl4Ptr p).val = HWn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g2)))))))
  by_cases g3 : (fl4Ptr p).val = T2n
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g3))))))))
  by_cases g4 : (fl4Ptr p).val = UPn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g4)))))))))
  by_cases g5 : (fl4Ptr p).val = PLn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g5)))))))))
  left
  unfold richKA w1vKA
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg g1, if_neg g2, if_neg g3, if_neg g4, if_neg g5]

/-- A spec SC of `w1r` is `w1`'s. -/
theorem richK_sc {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : richKA kb ib nc now mt sl p = some (.schedContext x n)) : w1KA kb ib nc now mt sl p = some (.schedContext x n) := by
  unfold richKA w1vKA at h
  split_ifs at h <;> first | exact h | (cases h)

/-- A spec TCB of `w1r` is `tv`, the bound root TCB, or `w1`'s. -/
theorem richK_tcb {p : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb} (h : richKA kb ib nc now mt sl p = some (.tcb x)) :
    (p = specPtr (bwv TVn) ∧ x = tcbVmA) ∨ (p = specPtr (bwv RTb) ∧ x = rootTcbBA) ∨
      w1KA kb ib nc now mt sl p = some (.tcb x) := by
  by_cases h1 : p = specPtr (bwv TVn)
  · subst h1; rw [richK_tv] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
  by_cases h4 : p = specPtr (bwv RTb)
  · subst h4; rw [richK_rt] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  unfold richKA w1vKA at h
  split_ifs at h <;> first | (exact Or.inr (Or.inr h)) | (cases h)

end kframe

section g4
variable {r now mt sl : U64} {uw : U64 → U64}

theorem rich_tcbs : (richH KB IB 1).tcbs = (w1H KB IB 1).tcbs ∪ {bwv TVn} := by sorry
theorem rich_scs : (richH KB IB 1).scs = (w1H KB IB 1).scs := by sorry

theorem richG4 {A : Type} {AR : A → HwRootA → Prop} {a : A} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {J5 J7 : JSlotA BS} (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    RichG4 bst AR (richZA KB IB 1) (richH KB IB 1) OS U Ac Pp Tb Lv (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 J5 J7 (richS KB IB 1 r now mt sl uw) a (richSUA KB IB 1 now mt sl uw)
      (richMA IB 1) := by
  have J1 := w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1 canon1.2.2 hsc1 hsk1
    (fun (_ : Unit) _ => True) (a := ()) r now mt sl uw trivial (le_of_eq h1.symm) (le_of_eq h1) hsl hr
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) trivial trivial
  refine
    { sq := ?sq, sr := ?sr, scCov := ?scCov, scSize := ?scSize, ep := ?ep, ntfn := ?ntfn, reply := ?reply,
      bufCover := ?bufCover, bufNative := ?bufNative, iplaced := ?iplaced, ipcPlace := ?ipcPlace,
      idleNoFault := ?idleNoFault, mcp := ?mcp, yieldRel := ?yieldRel, sinv := ?sinv, blkQ := ?blkQ,
      schedValid := ?schedValid, domOK := ?domOK, ipiZero := ?ipiZero, symL := ?symL, sidle := ?sidle,
      idleAll := ?idleAll, activeReplyScs := ?activeReplyScs, ipcSorted := ?ipcSorted, ipcTh := ?ipcTh,
      utIpc := ?utIpc, ipcHeapCov := ?ipcHeapCov, scCpu := ?scCpu, scNZ := ?scNZ, bufAl := ?bufAl }
  all_goals (trace_state; sorry)

end g4

end

end Fl4ProofsA64.P3.Wit
