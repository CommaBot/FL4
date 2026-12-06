/-
P3 (AArch64, A64-P3 CNode wave 2): **the slot steps of the deletion without `SysInvA`**.

`empty_slot_jA` (`P3/SlotJA`) and `cap_swap_for_delete_jA` (`P3/SwapA`) ask for a whole entry state `JEntA`, which a
deletion loop cannot rebuild after a step. They read it only through the apartness of the relation's non-slot words
(`footN_offA`) and their alignment, which depend on the state only through its kernel-state base and its CPU: every
slot write keeps both. So **`DelFootA`**, taken once from the entry `JEntA` (**`DelFootA.of_entA`**), serves every
later state of the loop with the same base and CPU (**`SameCoreA`**), and the leaves here (**`empty_slot_dA`**,
**`cap_swap_for_delete_dA`**) take `JAtZAX` instead of `JEntA` and return `SameCoreA` again.

No named premise.
-/
import Fl4ProofsA64.P3.SlotJA
import Fl4ProofsA64.P3.SwapA
import Fl4ProofsA64.P3.CnodeDelHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The kernel-state base and the CPU of `s0`. -/
def SameCoreA (st : machine.Store S) [L : LawfulStore st] (s0 s : S) : Prop :=
  L.ksb s = L.ksb s0 ∧ L.cpu s = L.cpu s0

theorem SameCoreA.refl (s : S) : SameCoreA st s s := ⟨rfl, rfl⟩

theorem SameCoreA.writes {s0 s s' : S} {W : U64 → Prop} (h : SameCoreA st s0 s) (w : WritesIn st s s' W) :
    SameCoreA st s0 s' := ⟨w.1.trans h.1, w.2.1.trans h.2⟩

/-- The relation's non-slot words do not depend on the ghost, and on the state only through `SameCoreA`. -/
theorem footNA_coreA {Z : XSetsA} {G : MdbGhostA} {s0 s : S} (h : SameCoreA st s0 s) {b : U64}
    (hb : FootNA (L := L) { Z with G := G } s b) : FootNA (L := L) Z s0 b := by
  have hn : ∀ c o : U64, L.nodeAt s c o = L.nodeAt s0 c o := fun c o => nodeAt_ksb h.1 c o
  cases hb with
  | node c w hc hw => exact .node c b hc (by simpa only [hn] using hw)
  | cur w hw => exact .cur b (by simpa only [hn, h.2] using hw)
  | tcb t w ht hw => exact .tcb t b ht hw
  | sc c hc => exact .sc c hc
  | vcpu v w hv hw => exact .vcpu v b hv hw
  | irq i hi => rw [h.1]; exact .irq i hi
  | cur2 w hw => exact .cur2 b (by simpa only [hn, h.2] using hw)
  | glob w hw => exact .glob b (by simpa only [h.1] using hw)
  | tcb2 t w ht hw => exact .tcb2 t b ht hw
  | sc2 c hc => exact .sc2 c hc
  | vs w hw => exact .vs b (by simpa only [h.1] using hw)
  | ext w hw => exact .ext b hw

/-- **The static placement facts of a deletion** (module docstring), at the entry state `s0`. -/
structure DelFootA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (T Ω Sg OS : Set U64) (s0 : S) :
    Prop where
  os : OSOK T Ω Sg OS
  off : ∀ b, FootNA (L := L) Z s0 b → ¬ W7.CapW T {b | InOS OS b} ∅ b
  al : ∀ b, FootNA (L := L) Z s0 b → Aligned b

theorem DelFootA.of_entA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) :
    DelFootA st Z H.tcbs H.omega H.frame OS s :=
  ⟨E.sys.ent.os, footN_offA E, FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl⟩

/-- `JAtZAX` across slot writes at a later state of the deletion. -/
theorem DelFootA.slotWrites {A : Type} {AR : A → HwRootA → Prop} {a : A} {Z : XSetsA} {T Ω Sg OS : Set U64}
    {s0 s s' : S} (F : DelFootA st Z T Ω Sg OS s0) (hk : SameCoreA st s0 s) {G G' : MdbGhostA}
    {σ σ' : State Unit} {m : McState} (J : JAtZAX (L := L) AR { Z with G := G } s a σ m)
    (hw : WritesIn st s s' (W7.CapW T {b | InOS OS b} ∅)) (HS : SpecSlotA σ σ') (hst : StateRelA Z.th (L.mem s') σ')
    (hcdt : CdtRelA st Z.th s' σ' G') (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y))
    (hpt : PtClosedA Z.th Z.S1 Z.T2 (L.mem s) (L.mem s')) :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m := by
  have h := J.of_slotWrites hw (fun b hb hf => F.off b (footNA_coreA hk hf) hb)
    (fun b hf => F.al b (footNA_coreA hk hf)) G' HS hst hcdt hcap hpt
  exact h

end

end

end Fl4ProofsA64.P3
