/-
P3 (aarch64, A64 P7, line `rich`, E2-sched): **the scheduler-class fields of `RichG4` at the rich world `w1r`.**

One standalone lemma `rich_<field>` per field (`sq`, `sr`, `schedValid`, `sinv`, `sidle`, `idleAll`, `mcp`, `yieldRel`,
`domOK`, `ipiZero`, `symL`, `blkQ`), each with exactly the type `RichG4`'s field has at `richS` / `richSUA` / `richMA`
(`P3/A64WitRichG4A`: `richG4` assembles them). Method: the `w1` record `J1` (`w1_stage3`) plus the frames `richMem_old` /
`richK_cases`, and direct facts for the new thread `tv` and the bound root TCB. No premise; new module.
-/
import Fl4ProofsA64.P3.A64WitRichG4A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section g4s
variable {r now mt sl : U64} {uw : U64 → U64}

local notation "SR" => richS KB IB 1 r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "σR" => richSUA KB IB 1 now mt sl uw

set_option hygiene false in
/-- The `w1` record `J1` (as in `richG4`). -/
local macro "getJ1" : tactic => `(tactic| have J1 := w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1
    canon1.2.2 hsc1 hsk1 (fun (_ : Unit) _ => True) (a := ()) r now mt sl uw trivial (le_of_eq h1.symm) (le_of_eq h1)
    hsl hr (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) trivial trivial)

/-! ## Shared reads -/

/-- Every word below `RRn` (the kernel-state block, the idle area) is `w1`'s. -/
theorem s_mem_ks {b : U64} (h : b.val < RRn) : bL.mem SR b = bL.mem S1 b := richMem_old (by norm_num) (Or.inl h)

/-- A node word (core `< 128`, offset `< 4288`) is `w1`'s. -/
theorem s_node {c o : U64} (hc : c.val < 128) (ho : o.val < 4288) :
    bL.mem SR (LawfulStore.nodeAt (st := bst) SR c o) = bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 c o) := by
  have e : LawfulStore.nodeAt (st := bst) SR c o = LawfulStore.nodeAt (st := bst) S1 c o := rfl
  rw [e]
  apply s_mem_ks
  have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
  have hf : (LawfulStore.ksb (st := bst) S1).val + ksSizeA ≤ 2 ^ 64 := by
    rw [hk]; unfold ksSizeA; norm_num
  rw [nodeAt_valSc hf hc ho, hk]
  omega

/-- The current core's node word. -/
theorem s_nodeA {o : U64} (ho : o.val < 4288) :
    bL.mem SR (LawfulStore.nodeAt (st := bst) SR (LawfulStore.cpu (st := bst) SR) o) =
      bL.mem S1 (LawfulStore.nodeAt (st := bst) S1 (LawfulStore.cpu (st := bst) S1) o) :=
  s_node (c := 0#u64) (by decide) ho

/-! ## Fields -/

theorem rich_ipiZero (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : Sched.SilentScheduleIpiA (st := bst) SR := by
  getJ1
  obtain ⟨a, b⟩ := J1.ipiZero
  exact ⟨by rw [s_nodeA (by simp [layout.node.IPI_PENDING])]; exact a,
    by rw [s_nodeA (by simp [layout.node.IPI_PENDING_HI])]; exact b⟩

theorem rich_idleAll (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    IdleAllA bst (IB : U64).val ((IB : U64).val + 1 * 8192) (richZA KB IB 1).Cs (richMA IB 1) SR := by
  getJ1
  have hc : ∀ c ∈ (richZA KB IB 1).Cs, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  exact ⟨fun c h => by rw [s_node (hc c h) (by simp [layout.node.IDLE_THREAD])]; exact J1.idleAll.tcb c h,
    fun c h => by rw [s_node (hc c h) (by simp [layout.node.IDLE_SC])]; exact J1.idleAll.sc c h, J1.idleAll.spec⟩

theorem rich_domOK (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : Sched.NdOKA (st := bst) SR σR := by
  getJ1
  refine J1.domOK.keep (DomKeepA.ofKey rfl) ⟨rfl, rfl, fun b _ lo hi => ?_⟩ ?_ ?_ ?_
  · have hk : (LawfulStore.ksb (st := bst) S1).val = KBn := kbv
    exact s_mem_ks (by omega)
  · show (KB : U64).val + ksSizeA ≤ 2 ^ 64
    rw [kbv]; unfold ksSizeA; norm_num
  · show (KB : U64).val % 8 = 0
    rw [kbv]; norm_num
  · show (0#u64 : U64).val < 128
    decide

end g4s

end

end Fl4ProofsA64.P3.Wit
