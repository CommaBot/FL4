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
    (hcdt : CdtRelA st Z.th s' σ' G') (hcap : ∀ y, IsSlotA Z.th y → CapObjOkA Z (capAtA (L.mem s') y)) :
    JAtZAX (L := L) AR { Z with G := G' } s' a σ' m := by
  have h := J.of_slotWrites hw (fun b hb hf => F.off b (footNA_coreA hk hf) hb)
    (fun b hf => F.al b (footNA_coreA hk hf)) G' HS hst hcdt hcap
  exact h

/-- **`cdt::empty_slot` with a `Null` cleanup inside a deletion** (`empty_slot_jA` without `JEntA`). -/
theorem empty_slot_dA {A : Type} {AR : A → HwRootA → Prop} {ar : machine.Arch A} {Z : XSetsA}
    {T Ω Sg OS : Set U64} {s0 s : S} {a : A} {σ : State Unit} {m : McState} {G : MdbGhostA}
    (F : DelFootA st Z T Ω Sg OS s0) (hk : SameCoreA st s0 s)
    (J : JAtZAX (L := L) AR { Z with G := G } s a σ m)
    (hT : TreeA st OS G.chains G.par s) (hRO : RngOneA64 st G.chains s) (hK : KindA st OS s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {xs : CslotPtr} (hxs : AbsSlotA Z.th xs) (hcn : capAtA (L.mem s) (cslotAddrA xs) ≠ .Null) :
    cdt.empty_slot st ar s a (cslotAddrA xs) .Null ⦃ q => q.2 = a ∧ SameCoreA st s0 q.1 ∧
      SlotFrameA (st := st) T OS s q.1 ∧
      ∃ σ', ((), σ') ∈ (emptySlot (Z := Unit) xs .nullCap σ).1 ∧
        JAtZAX (L := L) AR { Z with G := remGA G (cslotAddrA xs) } q.1 a σ' m ∧
        TreeA st OS (remGA G (cslotAddrA xs)).chains (remGA G (cslotAddrA xs)).par q.1 ∧
        RngOneA64 st (remGA G (cslotAddrA xs)).chains q.1 ∧ KindA st OS q.1 ⦄ := by
  have hP : PlaceA Z.th (L.ksb s) := J.1.place
  have hxS : IsSlotA Z.th (cslotAddrA xs) := AbsSlotA.isSlot hP hxs
  have hxG : cslotAddrA xs ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hxS, hcn⟩
  have Fl := hT.lk.lkF F.os.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  refine WP.spec_mono (WP.spec_and (empty_slot_refinesA s a σ G J.1.st J.1.cdt hP F.os hT hRO hK
    hsub hnul hxs hcn) (emptySlot_osA F.os a (hsub _ hxS) (fun h => inOS _ (Fl.pvm _ hxG h))
    (fun h => inOS _ (Fl.nxm _ hxG h)))) ?_
  rintro q ⟨⟨har, σ', hm, hst, hcdt, hT', hRO', hK', hSS, hcs⟩, hw⟩
  refine ⟨har, hk.writes hw, hw, σ', hm, F.slotWrites hk J hw hSS hst hcdt fun y hy => ?_, hT', hRO', hK'⟩
  rcases hcs y hy with e | e <;> rw [e]
  · exact CapObjOkA.null Z
  · exact J.capObj hy

/-- **`cdt::cap_swap_for_delete` of two non-null slots inside a deletion** (`cap_swap_for_delete_jA` without
`JEntA`). -/
theorem cap_swap_for_delete_dA {A : Type} {AR : A → HwRootA → Prop} {a : A} {Z : XSetsA}
    {T Ω Sg OS : Set U64} {s0 s : S} {σ : State Unit} {m : McState} {G : MdbGhostA}
    (F : DelFootA st Z T Ω Sg OS s0) (hk : SameCoreA st s0 s)
    (J : JAtZAX (L := L) AR { Z with G := G } s a σ m)
    (hT : TreeA st OS G.chains G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {sa sb : CslotPtr} (hA1 : AbsSlotA Z.th sa) (hA2 : AbsSlotA Z.th sb) (hne : sa ≠ sb)
    (hn1 : capAtA (L.mem s) (cslotAddrA sa) ≠ .Null)
    (hn2 : capAtA (L.mem s) (cslotAddrA sb) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA sa) = ok (cslotAddrA sa))
    (hs2 : obj.sext48 (cslotAddrA sb) = ok (cslotAddrA sb)) :
    cdt.cap_swap_for_delete st s (cslotAddrA sa) (cslotAddrA sb) ⦃ s' => SameCoreA st s0 s' ∧
      SlotFrameA (st := st) T OS s s' ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) sa sb σ).1 ∧
        JAtZAX (L := L) AR { Z with G := swGA G (cslotAddrA sa) (cslotAddrA sb) } s' a σ' m ∧
        TreeA st OS (swGA G (cslotAddrA sa) (cslotAddrA sb)).chains
          (swGA G (cslotAddrA sa) (cslotAddrA sb)).par s' ⦄ := by
  have hP : PlaceA Z.th (L.ksb s) := J.1.place
  have hS1 : IsSlotA Z.th (cslotAddrA sa) := AbsSlotA.isSlot hP hA1
  have hS2 : IsSlotA Z.th (cslotAddrA sb) := AbsSlotA.isSlot hP hA2
  have hG1 : cslotAddrA sa ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS1, hn1⟩
  have hG2 : cslotAddrA sb ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS2, hn2⟩
  have hAne : cslotAddrA sa ≠ cslotAddrA sb := fun h => hne (cslotAddrA_inj hP hA1 hA2 h)
  have Fl := hT.lk.lkF F.os.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · rename_i heq
    exact absurd (by simpa using heq) hAne
  rw [capA_eq, bind_ok, capA_eq, bind_ok]
  obtain ⟨b1, hg1, hcb1⟩ := J.1.st.getAbsA hA1
  obtain ⟨b2, hg2, hcb2⟩ := J.1.st.getAbsA hA2
  have hw1 : CapRt.EncWf (capA st s (cslotAddrA sa)) := CapRt.decodeF_encWf _ _
  have hw2 : CapRt.EncWf (capA st s (cslotAddrA sb)) := CapRt.decodeF_encWf _ _
  have hno1 : CapObjOkA Z (capA st s (cslotAddrA sa)) := J.capObj hS1
  have hno2 : CapObjOkA Z (capA st s (cslotAddrA sb)) := J.capObj hS2
  refine WP.spec_mono (WP.spec_and (cap_swap_refinesA s σ G J.1.st J.1.cdt hP F.os hT hsub hnul
    hA1 hA2 hne hn1 hn2 hs1 hs2 hcb1 hcb2 hw1 hw2 hn1 hn2 (UA.refl _) (UA.refl _))
    (cdt.swap.lrWF (osokA F.os) (LR.self s) (inOS _ hG1) (inOS _ hG2) hAne hs1 hs2 hw1 hw2
      (fun h => inOS _ (Fl.pvm _ hG1 h)) (fun h => inOS _ (Fl.nxm _ hG1 h))
      (fun h => inOS _ (Fl.pvm _ hG2 h)) (fun h => inOS _ (Fl.nxm _ hG2 h)))) ?_
  rintro s' ⟨⟨σ', hm, hst, hcdt, hT', hSS, hcs⟩, hw', -⟩
  have hmem : ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) sa sb σ).1 := by
    unfold Fl4SpecA64.capSwapForDelete NonDet.when
    rw [if_pos hne]
    exact mem_bindA.2 ⟨(b1, σ), hg1, mem_bindA.2 ⟨(b2, σ), hg2, hm⟩⟩
  refine ⟨hk.writes hw', hw', σ', hmem, F.slotWrites hk J hw' hSS hst hcdt fun y hy => ?_, hT'⟩
  rcases hcs y hy with e | e | e <;> rw [e]
  · exact J.capObj hy
  · exact hno1
  · exact hno2

end

end

end Fl4ProofsA64.P3
