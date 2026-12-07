/-
P4 (DESIGN.md §9), FinInv, AArch64: **the loop invariant `K` of finalisation** and its preservation by the cap writes of
the recursion (`FinStable`, `P4/AcFinRec`).

`K` is `FinK`: the cap-reachable queue / link invariant `AcInvQcapA` (`P4/AcInvQA`) and `FrameNoWrapA` (`P4/AcInvFrA`): the facts `unbindMaybeNotification`,
`cancelAllSignals`, `cancelAllIpc` and the reply arm read about the object a cap names. It holds at every kernel entry
(`FinK.ofEntry`, `w1_finK`; no premise added).

`K` reads the heap only through the endpoint, notification and Reply objects and each TCB's state and bound
notification (`ObjKeep`), and the caps of TCB and well-formed CNode slots only through which queue-naming caps exist
(`CapKeep`): `FinK.keep` is the one preservation rule. No premises.
-/
import Fl4ProofsA64.P4.AcFinArms
import Fl4ProofsA64.P4.AcInvQA
import Fl4ProofsA64.P4.AcInvQBridgeA
import Fl4ProofsA64.P4.AcInvFrA
import Fl4ProofsA64.P4.AcVsBridge

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-! ## The two views `K` reads -/

/-- The cap names an object whose queue or link `K` speaks of. -/
def NamesQ (c : Cap) : Prop :=
  (∃ p b r, c = .endpointCap p b r) ∨ (∃ p b r, c = .notificationCap p b r) ∨ (∃ r rr, c = .replyCap r rr) ∨
    ∃ p R sz dev md, c = .archObjectCap (.frameCap p R sz dev md)

theorem ZombieOrNull.not_namesQ {c : Cap} (h : ZombieOrNull c) : ¬ NamesQ c := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;>
    rintro (⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, e⟩) <;> cases e

/-- The cap is in a slot of a TCB or a well-formed CNode. -/
def Avail (σ : State Z) (c : Cap) : Prop := ∃ sl : CslotPtr, HolderOkA σ sl.1 ∧ capsOfState σ sl = some c

/-- Every queue-naming cap of `σ'` is one of `σ`. -/
def CapKeep (σ σ' : State Z) : Prop := ∀ c, NamesQ c → Avail σ' c → Avail σ c

/-- The objects `K` reads are unchanged. -/
structure ObjKeep (σ σ' : State Z) : Prop where
  ep : ∀ p y, σ'.kheap p = some (.endpoint y) ↔ σ.kheap p = some (.endpoint y)
  ntfn : ∀ p y, σ'.kheap p = some (.notification y) ↔ σ.kheap p = some (.notification y)
  reply : ∀ p y, σ'.kheap p = some (.reply y) ↔ σ.kheap p = some (.reply y)
  tcb : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧ x'.tcbState = x.tcbState ∧
    x'.tcbBoundNotification = x.tcbBoundNotification
  /-- the ASID roots stay aligned (`FinK.rootAligned`) -/
  ra : RootAlignedA σ → RootAlignedA σ'

theorem ObjKeep.of_kheap {σ σ' : State Z} (h : σ'.kheap = σ.kheap)
    (a : σ'.archState.armAsidTable = σ.archState.armAsidTable) : ObjKeep σ σ' where
  ra := RootAlignedA.of_diff (fun x => Or.inl (by rw [h])) a
  ep _ _ := by rw [h]
  ntfn _ _ := by rw [h]
  reply _ _ := by rw [h]
  tcb _ x hx := ⟨x, by rw [h]; exact hx, rfl, rfl⟩

theorem CapKeep.of_kheap {σ σ' : State Z} (h : σ'.kheap = σ.kheap) : CapKeep σ σ' := by
  rintro c - ⟨sl, h1, h2⟩
  refine ⟨sl, ?_, ?_⟩
  · unfold HolderOkA at h1 ⊢; rwa [h] at h1
  · unfold capsOfState at h2 ⊢; rwa [h] at h2

/-- **`K`**: the cap-reachable queue / link invariant, and no frame cap in a slot wraps (`vcpuArm_fin`'s `hW`). -/
structure FinK (σ : State Unit) : Prop extends AcInvQcapA σ where
  frame : FrameNoWrapA σ
  rootAligned : RootAlignedA σ

theorem frameNoWrap_keep {σ σ' : State Unit} (h : FrameNoWrapA σ) (c : CapKeep σ σ') : FrameNoWrapA σ' := by
  intro sl p R sz dev md hh hc
  obtain ⟨sl0, h0, c0⟩ := c _ (Or.inr (Or.inr (Or.inr ⟨p, R, sz, dev, md, rfl⟩))) ⟨sl, hh, hc⟩
  exact h sl0 p R sz dev md h0 c0

/-- **The preservation rule of `K`.** -/
theorem FinK.keep {σ σ' : State Unit} (h : FinK σ) (o : ObjKeep σ σ') (c : CapKeep σ σ') :
    FinK σ' where
  frame := frameNoWrap_keep h.frame c
  rootAligned := o.ra h.rootAligned
  epCap sl p b r hh hc := by
    obtain ⟨sl0, h0, c0⟩ := c _ (Or.inl ⟨p, b, r, rfl⟩) ⟨sl, hh, hc⟩
    obtain ⟨y, hy, hq⟩ := h.epCap sl0 p b r h0 c0
    refine ⟨y, (o.ep p y).2 hy, fun u hu => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq u hu
    obtain ⟨x', hx', es, -⟩ := o.tcb u x hx
    exact ⟨x', hx', es ▸ hs⟩
  ntfnCap sl p b r hh hc := by
    obtain ⟨sl0, h0, c0⟩ := c _ (Or.inr (Or.inl ⟨p, b, r, rfl⟩)) ⟨sl, hh, hc⟩
    obtain ⟨y, hy, hq, hb⟩ := h.ntfnCap sl0 p b r h0 c0
    refine ⟨y, (o.ntfn p y).2 hy, fun q hq' u hu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hs⟩ := hq q hq' u hu
      obtain ⟨x', hx', es, -⟩ := o.tcb u x hx
      exact ⟨x', hx', es.trans hs⟩
    · obtain ⟨x, hx, hs⟩ := hb t ht
      obtain ⟨x', hx', -, eb⟩ := o.tcb t x hx
      exact ⟨x', hx', eb.trans hs⟩
  replyCap sl r rr hh hc := by
    obtain ⟨sl0, h0, c0⟩ := c _ (Or.inr (Or.inr (Or.inl ⟨r, rr, rfl⟩))) ⟨sl, hh, hc⟩
    obtain ⟨z, hz, hq⟩ := h.replyCap sl0 r rr h0 c0
    refine ⟨z, (o.reply r z).2 hz, fun t ht => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq t ht
    obtain ⟨x', hx', es, -⟩ := o.tcb t x hx
    exact ⟨x', hx', es ▸ hs⟩

theorem FinK.of_kheap {σ σ' : State Unit} (h : FinK σ) (e : σ'.kheap = σ.kheap)
    (a : σ'.archState.armAsidTable = σ.archState.armAsidTable) : FinK σ' :=
  h.keep (ObjKeep.of_kheap e a) (CapKeep.of_kheap e)

/-- The heap and the ASID table of `σ'` are those of `σ`. -/
abbrev HeapSame (σ σ' : State Z) : Prop := σ'.kheap = σ.kheap ∧ σ'.archState.armAsidTable = σ.archState.armAsidTable

theorem HeapSame.refl (σ : State Z) : HeapSame σ σ := ⟨rfl, rfl⟩

theorem HeapSame.trans {σ σ' σ'' : State Z} (h1 : HeapSame σ σ') (h2 : HeapSame σ' σ'') : HeapSame σ σ'' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- A write of one non-VSpace object by another keeps the ASID roots aligned. -/
theorem RootAlignedA.upd {Z : Type} {σ : State Z} {p : ObjRef} {old new : KernelObject} (h : σ.kheap p = some old)
    (n1 : ¬ IsVsObj old) (n2 : ¬ IsVsObj new) : RootAlignedA σ → RootAlignedA (updHeap σ p new) :=
  RootAlignedA.of_diff (fun x => by
    by_cases hx : x = p
    · subst hx; exact Or.inr ⟨old, new, h, by simp [updHeap], n1, n2⟩
    · exact Or.inl (by simp [updHeap, Function.update_of_ne hx])) rfl

/-! ## `setCap` -/

/-- A cap-slot update keeps the objects and the holders, and adds at most the cap written. -/
theorem setCap_keep {σ : State Z} {c : Cap} {slot : CslotPtr} {x : Unit × State Z}
    (h : x ∈ ((setCap c slot : SMonad Z Unit) σ).1) :
    ObjKeep σ x.2 ∧ ∀ c', Avail x.2 c' → c' = c ∨ Avail σ c' := by
  obtain ⟨p, cref⟩ := slot
  have hwf : ∀ sz cn, σ.kheap p = some (.cnode sz cn) → ∀ cn', x.2.kheap p = some (.cnode sz cn') →
      wellFormedCnodeN sz cn' → wellFormedCnodeN sz cn := by
    intro sz cn hk cn' hk' hw
    obtain ⟨ko, ko', h1, hup, rfl⟩ := setCap_mem h
    rw [hk] at h1; cases h1
    simp only [updHeap, Function.update_self, Option.some.injEq] at hk'
    subst hk'
    simp only [CapSlotUpd] at hup
    obtain ⟨-, rfl, hd⟩ := hup
    have e : dom (Function.update cn cref (some c)) = dom cn := by
      ext i
      by_cases hi : i = cref
      · subst hi
        exact ⟨fun _ => hd, fun _ => by simp [dom]⟩
      · simp [dom, Function.update_of_ne hi]
    unfold wellFormedCnodeN at hw ⊢
    rwa [e] at hw
  obtain ⟨ko, ko', hk, hup, rfl⟩ := setCap_mem h
  have ne : ∀ q (o : KernelObject), (∀ sz cn, o ≠ .cnode sz cn) → (∀ t, o ≠ .tcb t) →
      ((updHeap σ p ko').kheap q = some o ↔ σ.kheap q = some o) := by
    intro q o hc ht
    by_cases hq : q = p
    · subst hq
      simp only [updHeap, Function.update_self, hk, Option.some.injEq]
      constructor
      · intro e
        rcases hup.other with ⟨sz, cn, e'⟩ | ⟨t, e'⟩
        · exact absurd (e.symm.trans e') (hc sz cn)
        · exact absurd (e.symm.trans e') (ht t)
      · intro e
        subst e
        cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hup
        · exact absurd rfl (hc _ _)
        · exact absurd rfl (ht _)
    · simp [updHeap, Function.update_of_ne hq]
  have nvs : ¬ IsVsObj ko ∧ ¬ IsVsObj ko' := by
    cases ko <;> cases ko' <;> simp only [CapSlotUpd] at hup <;> simp [IsVsObj]
  have hra : RootAlignedA σ → RootAlignedA (updHeap σ p ko') :=
    RootAlignedA.upd hk nvs.1 nvs.2
  refine ⟨{ ra := hra, ep := fun q y => ne q _ (by simp) (by simp), ntfn := fun q y => ne q _ (by simp) (by simp)
            reply := fun q y => ne q _ (by simp) (by simp), tcb := fun t y hy => ?_ }, fun c' hav => ?_⟩
  · by_cases ht : t = p
    · subst ht
      rw [hy] at hk; cases hk
      cases ko' <;> simp only [CapSlotUpd] at hup
      case tcb t' =>
        obtain ⟨i, hi, -, rfl⟩ := hup
        have s := tcbSetField_same y c hi
        exact ⟨_, by simp [updHeap], s.state, s.bound⟩
    · exact ⟨y, by simpa [updHeap, Function.update_of_ne ht] using hy, rfl, rfl⟩
  · obtain ⟨⟨q, idx⟩, hh, hc'⟩ := hav
    by_cases hq : q = p
    · subst hq
      have hcap : capOf ko' idx = some c' := by
        simpa [capsOfState, updHeap] using hc'
      rcases hup.capOf_cases hcap with ⟨-, e⟩ | hold
      · exact Or.inl e
      refine Or.inr ⟨(q, idx), ?_, by simp [capsOfState, hk, hold]⟩
      rcases hh with ⟨t', ht'⟩ | ⟨sz, cn', hk', hw⟩
      · simp only [updHeap, Function.update_self, Option.some.injEq] at ht'
        subst ht'
        obtain ⟨t0, e, -⟩ := hup.tcb
        exact Or.inl ⟨t0, e ▸ hk⟩
      · have hk'' := hk'
        simp only [updHeap, Function.update_self, Option.some.injEq] at hk''
        subst hk''
        obtain ⟨cn, e⟩ := hup.cnode_of
        subst e
        exact Or.inr ⟨sz, cn, hk, hwf sz cn hk cn' hk' hw⟩
    · refine Or.inr ⟨(q, idx), ?_, by simpa [capsOfState, updHeap, Function.update_of_ne hq] using hc'⟩
      simpa [HolderOkA, updHeap, Function.update_of_ne hq] using hh

theorem FinK.setCap {σ : State Unit} (h : FinK σ) {c : Cap} {slot : CslotPtr} {x : Unit × State Unit}
    (hc : NamesQ c → Avail σ c) (hx : x ∈ ((Fl4SpecA64.setCap c slot : SMonad Unit Unit) σ).1) : FinK x.2 := by
  obtain ⟨o, a⟩ := setCap_keep hx
  refine h.keep o fun c' hn hav => ?_
  rcases a c' hav with rfl | h'
  · exact hc hn
  · exact h'

/-- A successful `getCap` read a slot of a TCB or a well-formed CNode. -/
theorem getCap_avail {σ : State Z} {slot : CslotPtr} {y : Cap × State Z} (h : y ∈ ((getCap slot : SMonad Z Cap) σ).1) :
    Avail σ y.1 := by
  refine ⟨slot, ?_, (getCap_memC h).1⟩
  obtain ⟨oref, cref⟩ := slot
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    have hw : wellFormedCnodeN sz cn := by
      first
      | (obtain ⟨y2, hy2, -⟩ := bind_mem h1
         obtain ⟨y3, hy3, -⟩ := bind_mem hy2
         exact hy3.1)
      | (obtain ⟨y2, hy2, -⟩ := bind_mem h1
         exact hy2.1)
    exact Or.inr ⟨sz, cn, hk, hw⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, _⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-! ## The recursion's writes -/

theorem FinK.capSwap {σ : State Unit} (h : FinK σ) {c1 c2 : Cap} {s1 s2 : CslotPtr}
    {x : Unit × State Unit} (h1 : Avail σ c1) (h2 : Avail σ c2)
    (hx : x ∈ ((Fl4SpecA64.capSwap c1 s1 c2 s2 : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold Fl4SpecA64.capSwap at hx
  obtain ⟨⟨u1, t1⟩, w1, g1⟩ := bind_mem hx
  obtain ⟨⟨u2, t2⟩, w2, g2⟩ := bind_mem g1
  obtain ⟨o1, a1⟩ := setCap_keep w1
  obtain ⟨o2, a2⟩ := setCap_keep w2
  have K2 : FinK t2 := by
    have K12 : ObjKeep σ t2 :=
      { ra := fun h => o2.ra (o1.ra h), ep := fun p y => (o2.ep p y).trans (o1.ep p y), ntfn := fun p y => (o2.ntfn p y).trans (o1.ntfn p y)
        reply := fun p y => (o2.reply p y).trans (o1.reply p y)
        tcb := fun t y hy => by
          obtain ⟨y1, hy1, e1, b1⟩ := o1.tcb t y hy
          obtain ⟨y2, hy2, e2, b2⟩ := o2.tcb t y1 hy1
          exact ⟨y2, hy2, e2.trans e1, b2.trans b1⟩ }
    refine h.keep K12 fun c _ hav => ?_
    rcases a2 c hav with rfl | h'
    · exact h1
    rcases a1 c h' with rfl | h''
    · exact h2
    · exact h''
  suffices hs : HeapSame t2 x.2 from K2.of_kheap hs.1 hs.2
  obtain ⟨y3, w3, g3⟩ := bind_mem g2
  have e3 : y3 = (t2.cdt s1, t2) := w3
  subst e3
  obtain ⟨y4, w4, g4⟩ := bind_mem g3
  have e4 : y4 = (t2.cdt s2, t2) := w4
  subst e4
  obtain ⟨y5, w5, g5⟩ := bind_mem g4
  have e5 : y5 = (t2.cdt, t2) := w5
  subst e5
  obtain ⟨y6, w6, g6⟩ := bind_mem g5
  have e6 := pure_mem w6
  subst e6
  obtain ⟨⟨u7, t7⟩, w7, g7⟩ := bind_mem g6
  have e7 := setCdt_mem w7
  cases e7
  obtain ⟨⟨u8, t8⟩, w8, g8⟩ := bind_mem g7
  obtain ⟨e, e8⟩ := doExtendedOp_mem w8
  cases e8
  obtain ⟨y9, w9, g9⟩ := bind_mem g8
  have e9 : y9 = (_, _) := w9
  subst e9
  obtain ⟨⟨u10, t10⟩, w10, g10⟩ := bind_mem g9
  have e10 := setOriginal_mem w10
  cases e10
  have e11 := setOriginal_mem g10
  rw [e11]; exact ⟨rfl, rfl⟩

theorem FinK.capSwapForDelete {σ : State Unit} (h : FinK σ) {s1 s2 : CslotPtr} {x : Unit × State Unit}
    (hx : x ∈ ((Fl4SpecA64.capSwapForDelete s1 s2 : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold Fl4SpecA64.capSwapForDelete NonDet.when at hx
  by_cases hne : s1 ≠ s2
  · rw [if_pos hne] at hx
    obtain ⟨⟨c1, t1⟩, w1, g1⟩ := bind_mem hx
    have a1 := getCap_avail w1
    obtain ⟨-, e1⟩ := getCap_memC w1
    dsimp only at e1 g1 a1
    subst e1
    obtain ⟨⟨c2, t2⟩, w2, g2⟩ := bind_mem g1
    have a2 := getCap_avail w2
    obtain ⟨-, e2⟩ := getCap_memC w2
    dsimp only at e2 g2 a2
    subst e2
    exact h.capSwap a1 a2 g2
  · rw [if_neg hne] at hx
    have e : x = ((), σ) := hx
    subst e
    exact h

theorem postCapDeletion_kheap {σ : State Z} {cl : Cap} {x : Unit × State Z}
    (h : x ∈ ((postCapDeletion cl : SMonad Z Unit) σ).1) : x.2.kheap = σ.kheap ∧
      x.2.archState.armAsidTable = σ.archState.armAsidTable := by
  have triv : x = ((), σ) → x.2.kheap = σ.kheap ∧ x.2.archState.armAsidTable = σ.archState.armAsidTable := by
    rintro rfl; exact ⟨rfl, rfl⟩
  cases cl
  case irqHandlerCap i =>
    change x ∈ ((setIrqState .irqInactive i : SMonad Z Unit) σ).1 at h
    unfold setIrqState at h
    obtain ⟨y, hy, h1⟩ := bind_mem h
    have e : y = ((), { σ with interruptStates := Function.update σ.interruptStates i .irqInactive }) := hy
    subst e
    unfold doMachineOp at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.machineState, { σ with interruptStates := Function.update σ.interruptStates i .irqInactive }) := hy2
    subst e2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have e3 : y3.2 = { σ with interruptStates := Function.update σ.interruptStates i .irqInactive } := by
      obtain ⟨-, e⟩ := hy3
      exact e
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have e4 : y4 = ((), { y3.2 with machineState := y3.1.2 }) := hy4
    subst e4
    have e5 := pure_mem h4
    rw [e5, e3]; exact ⟨rfl, rfl⟩
  all_goals exact triv h

theorem FinK.emptySlot {σ : State Unit} (h : FinK σ) {slot : CslotPtr} {cl : Cap} {x : Unit × State Unit}
    (hx : x ∈ ((Fl4SpecA64.emptySlot slot cl : SMonad Unit Unit) σ).1) : FinK x.2 := by
  obtain ⟨p, cref⟩ := slot
  unfold Fl4SpecA64.emptySlot at hx
  obtain ⟨⟨c, s0⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨-, e0⟩ := getCap_memC hy
  dsimp only at e0 h1
  subst e0
  by_cases hc : c = .nullCap
  · rw [if_pos hc] at h1
    have e := pure_mem h1
    subst e
    exact h
  rw [if_neg hc] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := (show y2 = (s0.cdt (p, cref), s0) from hy2)
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s0.cdt, s0) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, t5⟩, hy5, h5⟩ := bind_mem h4
  have e5 := setCdt_mem hy5
  cases e5
  obtain ⟨⟨u6, t6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨e, e6⟩ := doExtendedOp_mem hy6
  cases e6
  obtain ⟨⟨u7, t7⟩, hy7, h7⟩ := bind_mem h6
  have e7 := setOriginal_mem hy7
  cases e7
  obtain ⟨⟨u8, t8⟩, hy8, h8⟩ := bind_mem h7
  refine FinK.of_kheap ?_ (postCapDeletion_kheap h8).1 (postCapDeletion_kheap h8).2
  refine FinK.setCap (h.of_kheap (by rfl) (by rfl)) (fun hn => ?_) hy8
  rcases hn with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, e⟩ <;> cases e

/-! ## The preemption point leaves the heap -/

/-- Every outcome of `m` has the heap and ASID table of its start state. -/
def KH {α : Type} (m : SMonad Z α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, HeapSame σ x.2

/-- The same for the preemptible monad. -/
def KHE {ε α : Type} (m : NonDetE (State Z) ε α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, HeapSame σ x.2

theorem KH.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : KH m) (h2 : ∀ a, KH (f a)) :
    KH (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem KHE.bind {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} (h1 : KHE m)
    (h2 : ∀ a, KHE (f a)) : KHE (m >>= f) := fun σ x hx => by
  rcases bindE_mem hx with ⟨a, s', hy, hx'⟩ | ⟨e, s', hy, rfl⟩
  · exact (h1 σ _ hy).trans (h2 a s' x hx')
  · exact h1 σ _ hy

theorem KHE.liftE {ε α : Type} {m : SMonad Z α} (h : KH m) : KHE (NonDetE.liftE m : NonDetE (State Z) ε α) :=
  fun σ x hx => by
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    exact h σ _ ha

theorem KH.gets {α : Type} (f : State Z → α) : KH (NonDet.gets f : SMonad Z α) := fun σ x hx => by
  have e : x = (f σ, σ) := hx
  rw [e]; exact HeapSame.refl _

theorem KH.modify (f : State Z → State Z) (h : ∀ s, (f s).kheap = s.kheap)
    (a : ∀ s, (f s).archState.armAsidTable = s.archState.armAsidTable := by intro; rfl) : KH (NonDet.modify f : SMonad Z Unit) :=
  fun σ x hx => by
    have e : x = ((), f σ) := hx
    rw [e]; exact ⟨h σ, a σ⟩

theorem KH.pure {α : Type} (a : α) : KH (Pure.pure a : SMonad Z α) := fun σ x hx => by rw [pure_mem hx]; exact HeapSame.refl _

theorem KH.getsThe {α : Type} (f : State Z → Option α) : KH (NonDet.getsThe f : SMonad Z α) := fun σ x hx => by
  unfold NonDet.getsThe at hx
  cases hf : f σ with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact HeapSame.refl _

theorem KH.selectF {α : Type} (s : Set α × Prop) : KH (NonDet.selectF s : SMonad Z α) := fun σ x hx => by
  have : x.2 = σ := by
    unfold NonDet.selectF at hx
    exact hx.2
  rw [this]; exact HeapSame.refl _

theorem KH.ite {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : KH m1) (h2 : KH m2) :
    KH (if c then m1 else m2) := by split <;> assumption

theorem KH.doExtendedOp (eop : DetExtMonad Unit) : KH (Fl4SpecA64.doExtendedOp eop : SMonad Z Unit) :=
  fun σ x hx => by
    obtain ⟨e, e'⟩ := doExtendedOp_mem hx
    rw [e']; exact ⟨rfl, rfl⟩

theorem KH.doMachineOp {α : Type} (mop : NonDet MachineState α) : KH (Fl4SpecA64.doMachineOp mop : SMonad Z α) := by
  unfold Fl4SpecA64.doMachineOp
  refine KH.bind (KH.gets _) fun _ => KH.bind (KH.selectF _) fun p => ?_
  obtain ⟨r, ms'⟩ := p
  exact KH.bind (KH.modify _ fun _ => rfl) fun _ => KH.pure _

theorem KH.updateTimeStamp : KH (Fl4SpecA64.updateTimeStamp : SMonad Z Unit) := by
  unfold Fl4SpecA64.updateTimeStamp
  refine KH.bind (KH.gets _) fun _ => KH.bind (KH.doMachineOp _) fun _ => KH.bind (KH.pure _) fun _ =>
    KH.bind (KH.modify _ fun _ => rfl) fun _ => KH.bind (KH.modify _ fun _ => rfl) fun _ =>
    KH.bind (KH.gets _) fun _ => ?_
  unfold NonDet.when
  exact KH.ite _ (KH.ite _ (KH.modify _ fun _ => rfl) (KH.modify _ fun _ => rfl)) (KH.pure _)

theorem preemptionPoint_khe : KHE (preemptionPoint : PMonad Unit Unit) := by
  unfold preemptionPoint orChoiceE
  have thr : ∀ c : Prop, [Decidable c] → KHE (NonDetE.whenE c (NonDetE.throwError ()) : PMonad Unit Unit) := by
    intro c _ σ x hx
    unfold NonDetE.whenE at hx
    split at hx
    · rw [throwE_mem hx]; exact HeapSame.refl _
    · rw [returnOkE_mem hx]; exact HeapSame.refl _
  refine KHE.bind (KHE.liftE (KH.doExtendedOp _)) fun _ => KHE.bind (KHE.liftE (KH.gets id)) fun ex =>
    KHE.bind (KHE.liftE (KH.selectF _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  show KHE (if rv then _ else _)
  split
  · refine KHE.bind (KHE.liftE (KH.doExtendedOp _)) fun _ => KHE.bind (KHE.liftE KH.updateTimeStamp) fun _ =>
      KHE.bind (KHE.liftE (KH.doMachineOp _)) fun _ => KHE.bind (KHE.liftE (KH.gets _)) fun _ =>
      KHE.bind (KHE.liftE (KH.gets _)) fun _ => KHE.bind (KHE.liftE (KH.gets _)) fun _ =>
      KHE.bind (KHE.liftE ?_) fun _ => KHE.bind (KHE.liftE (KH.gets _)) fun _ => thr _
    unfold getScActive
    exact KH.getsThe _
  · intro σ x hx
    rw [returnOkE_mem hx]; exact HeapSame.refl _

/-- **`K` is stable** under the cap writes of `recDel` and its preemption points. -/
theorem finStable_qcap {L : Type} (aag : PASA L) : FinStable aag FinK where
  setCap σ c slot x _ h hz _ hx := h.setCap (fun hn => absurd hn hz.not_namesQ) hx
  empty σ slot cl x _ h _ hx := h.emptySlot hx
  swap σ s1 s2 x _ h _ _ hx := h.capSwapForDelete hx
  preempt σ y h hy := h.of_kheap (preemptionPoint_khe σ y hy).1 (preemptionPoint_khe σ y hy).2

end

open Aeneas Aeneas.Std Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST fl4_core_a64 in
/-- **`K` holds at every kernel entry** (no premise beyond the entry record). -/
theorem FinK.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : FinK σ :=
  ⟨AcInvQcapA.ofEntry X, frameNoWrap_of_entry X, rootAligned_of_j X⟩

open Aeneas Aeneas.Std Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  fl4_core_a64 in
/-- **`K` at the `w1` boot state** on a one-node platform. -/
theorem w1_finK {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : FinK (w1SUA KB IB 1 now mt sl uw) :=
  ⟨w1_acInvQcap AR ar r now mt sl uw n hAR h1 hsl hr, w1_acInvFr AR ar r now mt sl uw n hAR h1 hsl hr,
    rootAligned_of_j (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr).toJStage3A⟩

end Fl4ProofsA64.P4
