/-
P3 (AArch64, merge line, D8 step 5 `of_capFrame`, part (i)): **`JStage3A` across an in-place single-slot cap write**
(frame map / unmap, page-table map / unmap, ASID assign, frame-cap update).

`JStage3A.of_capFrame` composes `JAtZAX.of_setcapA` (`P3/SetCapJA`: the cap word write at one slot, with the spec's
`setCap`) with `JStage3A.of_slotWA` (`P3/Stage3CapSlotA`) and the generic keep lemmas of `P3/Stage3MapAlikeA`
(`MapAlikeA`: the new cap is the old one up to its mapping data). From the call-site facts of `of_setcapA` and the
cap-kind fact `MapAlikeA c (capA s x)` it proves, for the post state, the record's `sinv`, `objAlloc`, `idleAnchor`,
`deadExt`, `specFree`, `utBlk`, `specZero`, `origLive`, `frBase`, `devFr`, `finCov`, `zombieNoVcpu`, `zombieTcb`,
`zombieBnd`, `devUtOff` and `jx` (the joint relation). What the arm still supplies, as the one bundle
`CapFrameArmA` at the post state (each field is the arm's own fact; P1's `ArmQIAt` / `CapSrc` producers give `j7`
and `sysl`, the page-table words give `unmPt` / `bufOff`):

* `sysl`: A64 P1's `SysL`; `j7`: the modular VSpace slot (reads the mapped flags);
* `unmPt`, `bufOff`: the fields that read the mapped flag (`SchedPageA` grows when a table is unmapped);
* `bufCover`, `bufNative`: the TCB buffer slot may be the written slot.

The MDB slot `J5A` (`J5A.mapA`: `MdbInvA.mapA` by shape and badge, the IRQ facts, the typed slot sets) and
`nullOrig` (`nullOrig_setCapA`) are proved here, not asked of the arm.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3MapAlikeA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.SetCapJA
import Fl4ProofsA64.P3.CnodeDelStepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The caps after a one-slot `set_cap`**: the written slot holds the new cap, every other `OS` slot is kept. -/
theorem capA_setCapA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {x : U64} (hos : x ∈ OS) {c : capability.Cap}
    (hEnc : CapRt.EncWf c) {s s2 : S} (h : obj.Slot.set_cap st x s c = ok s2) :
    capA st s2 x = c ∧ ∀ y ∈ OS, y ≠ x → capA st s2 y = capA st s y := by
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have e := set_cap_eq (st := st) (s := s) (x := x) hen
  rw [e] at h
  have hs2 : L.wr (L.wr s x w0) (wa x 8#u64) w1 = s2 := (okinj h)
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  refine ⟨?_, fun y hy hne => ?_⟩
  · have hcx : capAtA (L.mem s2) x = c := by
      have hd' := hd
      unfold capAtA
      rw [← hs2, L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
      rw [CapRt.decode_eq] at hd'
      exact okinj hd'
    rw [← capAtA_eq]; exact hcx
  · rw [← hs2]; exact capA_wr2_other hO hos hy hne

/-- `FinCovA` across a slot-only spec step that keeps the well-formed CNodes. -/
theorem FinCovA.ofWfA {th : TypedHeapA} {σ σ' : Fl4SpecA64.State Unit} (h : FinCovA th σ) (HS : SpecSlotA σ σ')
    (W : WfKeepA σ σ') : FinCovA th σ' :=
  ⟨fun q r cs hk hw => by
      obtain ⟨cs0, hk0, hw0⟩ := (W q r).1 ⟨cs, hk, hw⟩
      exact h.cnode q r cs0 hk0 hw0,
    fun q x hk => by
      rcases HS.kh q with e | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
      · rw [e] at hk; exact h.tcb q x hk
      · rw [hk] at e2; cases e2
      · exact h.tcb q y e1⟩

/-- **`nullOrig` across a `set_cap` of a non-null cap** (l4v `valid_nullcaps`). -/
theorem nullOrig_setCapA {sc : Fl4SpecA64.Cap} {cte : Fl4SpecA64.CslotPtr} {σ σ2 : Fl4SpecA64.State Unit}
    (h : ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1) (hsc : sc ≠ .nullCap) (HS : SpecSlotA σ σ2) (W : WfKeepA σ σ2)
    (horig : σ2.isOriginalCap = σ.isOriginalCap)
    (hn : ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false) :
    ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := by
  intro sl hs
  rw [horig]
  refine hn sl ?_
  obtain ⟨o, o', hk, hσ, hc, hw⟩ := setCap_memA (p := cte.1) (cref := cte.2) h
  have k2 : σ2.kheap = Function.update σ.kheap cte.1 (some o') := by
    have := congrArg (fun x : Fl4SpecA64.State Unit => x.kheap) hσ
    simpa using this
  by_cases e : sl.1 = cte.1
  swap
  · unfold specCapAtA at hs ⊢; rwa [k2, Function.update_of_ne e] at hs
  have k1 : σ2.kheap sl.1 = some o' := by rw [k2, e, Function.update_self]
  have k0 : σ.kheap sl.1 = some o := by rw [e]; exact hk
  have key : Fl4SpecA64.capOf o' sl.2 = some .nullCap → Fl4SpecA64.capOf o sl.2 = some .nullCap := fun h => by
    rcases hc _ _ h with ⟨-, e⟩ | h
    · exact absurd e.symm hsc
    · exact h
  rcases HS.kh sl.1 with e' | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
  · rw [k1, k0] at e'; cases e'
    unfold specCapAtA at hs ⊢; rw [k1] at hs; rwa [k0]
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA at hs ⊢
    rw [k1] at hs; rw [k0]
    simp only at hs ⊢
    split at hs
    case isFalse => cases hs
    case isTrue hwf =>
      have w2 := (hw r).1 ⟨cs', rfl, hwf⟩
      obtain ⟨cs2, e3, w3⟩ := w2
      cases e3
      rw [if_pos w3]
      exact key hs
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA at hs ⊢
    rw [k1] at hs; rw [k0]
    exact key hs

/-- **`MdbInvA` across an in-place update of the chain members' caps** with the link words kept. -/
theorem MdbInvA.mapA {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64} {s s' : S}
    (hM : MdbLk st OS G s) (hOk : Fl4Proofs.P3.Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    (hMs : ∀ u ∈ OS, MapAlikeA (capA st s' u) (capA st s u))
    (hl : ∀ u ∈ OS, L.mem s' (wa u 16#u64) = L.mem s (wa u 16#u64) ∧ L.mem s' (wa u 24#u64) = L.mem s (wa u 24#u64)) :
    MdbInvA st G par s' := by
  have mem : ∀ x ∈ G.flatten, x ∈ OS := fun x hx => ((hM.members x).1 hx).1
  exact MdbInvA.recap_alike hM hOk hI (fun x hx => (hMs x (mem x hx)).shape) (fun x hx => (hMs x (mem x hx)).badge)
    (fun x hx => by unfold NxA; rw [(hl x (mem x hx)).2])
    (fun x hx => revA_congr (hl x (mem x hx)).2) (fun x hx => fbA_congr (hl x (mem x hx)).2)

/-- **The caps after a `set_cap`**, located: a cap of the new state is the old one of its slot, or it is the written
one at the written slot. -/
theorem specCapAtA_setCapLocA {sc : Fl4SpecA64.Cap} {cte : Fl4SpecA64.CslotPtr} {σ σ2 : Fl4SpecA64.State Unit}
    (h : ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1) (HS : SpecSlotA σ σ2) (W : WfKeepA σ σ2) :
    ∀ sl a, specCapAtA σ2 sl = some a → specCapAtA σ sl = some a ∨ (sl = cte ∧ a = sc) := by
  intro sl a hs
  obtain ⟨o, o', hk, hσ, hc, hw⟩ := setCap_memA (p := cte.1) (cref := cte.2) h
  have k2 : σ2.kheap = Function.update σ.kheap cte.1 (some o') := by
    have := congrArg (fun x : Fl4SpecA64.State Unit => x.kheap) hσ
    simpa using this
  by_cases e : sl.1 = cte.1
  swap
  · left; unfold specCapAtA at hs ⊢; rwa [k2, Function.update_of_ne e] at hs
  have k1 : σ2.kheap sl.1 = some o' := by rw [k2, e, Function.update_self]
  have k0 : σ.kheap sl.1 = some o := by rw [e]; exact hk
  have key : ∀ b, Fl4SpecA64.capOf o' b = some a → (b = cte.2 ∧ a = sc) ∨ Fl4SpecA64.capOf o b = some a := fun b h => by
    rcases hc _ _ h with g | h
    · exact Or.inl g
    · exact Or.inr h
  rcases HS.kh sl.1 with e' | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
  · rw [k1, k0] at e'; cases e'
    unfold specCapAtA at hs ⊢; rw [k1] at hs; left; rwa [k0]
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA at hs ⊢
    rw [k1] at hs; rw [k0]
    simp only at hs ⊢
    split at hs
    case isFalse => cases hs
    case isTrue hwf =>
      have w2 := (hw r).1 ⟨cs', rfl, hwf⟩
      obtain ⟨cs2, e3, w3⟩ := w2
      cases e3
      rw [if_pos w3]
      rcases key _ hs with ⟨e2, ea⟩ | hh
      · exact Or.inr ⟨Prod.ext e e2, ea⟩
      · exact Or.inl hh
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA at hs ⊢
    rw [k1] at hs; rw [k0]
    rcases key _ hs with ⟨e2, ea⟩ | hh
    · exact Or.inr ⟨Prod.ext e e2, ea⟩
    · exact Or.inl hh

/-- **The caps after a `set_cap`**: a cap of the new state is an old one or the written one (generalising
`nullOrig_setCapA`). -/
theorem specCapAtA_setCapA {sc : Fl4SpecA64.Cap} {cte : Fl4SpecA64.CslotPtr} {σ σ2 : Fl4SpecA64.State Unit}
    (h : ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1) (HS : SpecSlotA σ σ2) (W : WfKeepA σ σ2) :
    ∀ sl a, specCapAtA σ2 sl = some a → specCapAtA σ sl = some a ∨ a = sc :=
  fun sl a hs => (specCapAtA_setCapLocA h HS W sl a hs).imp_right And.right

/-- **A related slot with a non-null FL4 cap does not hold the spec null cap.** -/
theorem specCap_nnA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : StateRelA th mem σ)
    {sl : Fl4SpecA64.CslotPtr} (hA : AbsSlotA th sl) (hc : capAtA mem (cslotAddrA sl) ≠ .Null) :
    specCapAtA σ sl ≠ some .nullCap := by
  intro h
  have key : ∀ c, specCapAtA σ sl = some c → CapRelA (capAtA mem (cslotAddrA sl)) c → False := by
    intro c e hr
    rw [h] at e; cases e
    exact CapRelA.ne_null hr hc rfl
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc' | ⟨ht, i, hi, e2⟩⟩ := hA
  · simp only at e1 hc'; subst e1
    obtain ⟨cs, hk2, hwf, hr⟩ := hR.cnode p _ hc'
    obtain ⟨c, hcc, hrel⟩ := hr idx rfl
    exact key c (by unfold specCapAtA; simp only [hk2]; rw [if_pos hwf]; exact hcc) hrel
  · simp only at e1 e2; subst e1 e2
    obtain ⟨y, hk2, hr⟩ := hR.tcb p ht
    obtain ⟨c, hcc, hrel⟩ := hr i hi
    refine key c (by unfold specCapAtA; simp only [hk2]; exact hcc) ?_
    unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel

/-- (record edit #8b) **A step that puts no new non-null cap in slot 1 of an idle thread.** -/
def IdleSlotNewA (σ σ' : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (n : Nat) : Prop :=
  ∀ c < n, ∀ a, specCapAtA σ' (m.idleThreadOf c, Fl4SpecA64.tcbCnodeIndex 1) = some a →
    specCapAtA σ (m.idleThreadOf c, Fl4SpecA64.tcbCnodeIndex 1) = some a ∨ a = .nullCap

/-- An idle thread's slot 1 holds the null cap. -/
theorem SIdleA.idleSlotCapA {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    {c : Nat} (hc : c < n) : specCapAtA σ (m.idleThreadOf c, Fl4SpecA64.tcbCnodeIndex 1) = some .nullCap := by
  obtain ⟨x, hx, -⟩ := h.f3 c hc
  have e := h.idleSlot c hc
  rw [vtCapA_tcbI hx] at e
  unfold specCapAtA
  simp only [hx]
  exact e

/-- (record edit #8b) **A step whose changed slots are CNode slots** puts nothing in an idle thread's slots. -/
theorem IdleSlotNewA.of_cnodeA {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    (hl : ∀ sl a, specCapAtA σ' sl = some a → specCapAtA σ sl = some a ∨ ∃ r cs, σ.kheap sl.1 = some (.cnode r cs)) :
    IdleSlotNewA σ σ' m n := fun c hc a ha => by
  rcases hl _ _ ha with g | ⟨r, cs, g⟩
  · exact Or.inl g
  · obtain ⟨x, hx, -⟩ := h.f3 c hc
    simp only at g
    rw [hx] at g; cases g

/-- (record edit #8b) **A `set_cap` over a slot with a non-null FL4 cap** is not at an idle thread's slot 1. -/
theorem IdleSlotNewA.of_inplaceA {th : TypedHeapA} {mem : U64 → U64} {σ σ2 : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n) (hR : StateRelA th mem σ) {cte : Fl4SpecA64.CslotPtr}
    (hA : AbsSlotA th cte) (hc0 : capAtA mem (cslotAddrA cte) ≠ .Null) {sc : Fl4SpecA64.Cap}
    (hs : ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1) (HS : SpecSlotA σ σ2) (W : WfKeepA σ σ2) :
    IdleSlotNewA σ σ2 m n := fun c hc a ha => by
  rcases specCapAtA_setCapLocA hs HS W _ _ ha with g | ⟨e, -⟩
  · exact Or.inl g
  · exact absurd (e ▸ h.idleSlotCapA hc) (specCap_nnA hR hA hc0)

/-- **F3–F6 across a slot-only spec step** whose new caps are old or non-idle. -/
theorem SIdleA.slotA {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat} (h : SIdleA σ m n)
    (HS : SpecSlotA σ σ')
    (hc : ∀ sl a, specCapAtA σ' sl = some a → specCapAtA σ sl = some a ∨ NoIdleCapV m n a)
    (hv : IdleSlotNewA σ σ' m n) : SIdleA σ' m n where
  f3 := fun c hc' => by
    obtain ⟨x, hx, hs⟩ := h.f3 c hc'
    rcases HS.kh (m.idleThreadOf c) with e | ⟨r, cs, cs', e1, -⟩ | ⟨y, y', e1, e2, g⟩
    · exact ⟨x, by rw [e]; exact hx, hs⟩
    · rw [hx] at e1; cases e1
    · rw [hx] at e1
      have hxy := KernelObject.tcb.inj (Option.some.inj e1)
      subst hxy
      exact ⟨y', e2, (tcbNcA_eq g).1.trans hs⟩
  f4 := fun y k hy => by
    refine h.f4 y k ?_
    rcases HS.kh Fl4SpecA64.idleScPtr with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩
    · rw [← e]; exact hy
    · rw [hy] at e2; cases e2
    · rw [hy] at e2; cases e2
  f5 := fun p y k hy he => by
    have hb : σ.kheap p = some (.schedContext y k) := by
      rcases HS.kh p with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩
      · rw [← e]; exact hy
      · rw [hy] at e2; cases e2
      · rw [hy] at e2; cases e2
    exact h.f5 p y k hb (by rw [← HS.idle]; exact he)
  f6 := h.f6.of_new hc
  f7 := fun y k hy => by
    rw [HS.time]
    refine h.f7 y k ?_
    rcases HS.kh Fl4SpecA64.idleScPtr with e | ⟨r, cs, cs', -, e2⟩ | ⟨x, x', -, e2, -⟩
    · rw [← e]; exact hy
    · rw [hy] at e2; cases e2
    · rw [hy] at e2; cases e2
  idleSlot := fun c hc' => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc'
    obtain ⟨y, hy, -⟩ : ∃ y, σ'.kheap (m.idleThreadOf c) = some (.tcb y) ∧ True := by
      rcases HS.kh (m.idleThreadOf c) with e | ⟨r, cs, cs', e1, -⟩ | ⟨z, z', -, e2, -⟩
      · exact ⟨x, by rw [e]; exact hx, trivial⟩
      · rw [hx] at e1; cases e1
      · exact ⟨z', e2, trivial⟩
    have e1 : specCapAtA σ' (m.idleThreadOf c, Fl4SpecA64.tcbCnodeIndex 1) = some y.tcbVtable := by
      unfold specCapAtA; simp only [hy]; rfl
    rw [vtCapA_tcbI hy]
    rcases hv c hc' _ e1 with g | g
    · rw [h.idleSlotCapA hc'] at g; exact g.symm
    · rw [g]
  idleBound := fun c hc' => by
    obtain ⟨x, hx, -⟩ := h.f3 c hc'
    have b := h.idleBound c hc'
    rcases HS.kh (m.idleThreadOf c) with e | ⟨r, cs, cs', e1, -⟩ | ⟨z, z', e1, e2, g⟩
    · exact (idleVtSameA e (h.idleSlot c hc') b).2
    · rw [hx] at e1; cases e1
    · rw [vcpuOfA_tcbI e2, (tcbNcA_eq g).2.2.2.2.1, ← vcpuOfA_tcbI e1]; exact b

variable (st) in
/-- **What an in-place arm supplies at the post state** (module docstring). -/
structure CapFrameArmA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (Bf : Set (U64 × Fl4SpecA64.Word)) (T : Set U64) (J7 : JSlotA S) (s2 : S)
    (σ2 : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  sysl : SysL st H Z.Cs OS ia ie s2
  symL : SymL st H Z.Cs s2
  unmPt : UnmPtSpecA st Z m OS s2 σ2
  bufOff : BufOffA st Z OS s2 Bf
  bufCover : BufCover st T Bf s2 σ2
  bufNative : BufNativeA T (L.mem s2)
  j7 : J7 Z H OS s2 σ2 m

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across an in-place single-slot cap write** (module docstring). -/
theorem JStage3A.of_capFrame {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {Rj : Set U64 → JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c : capability.Cap} {sc : Fl4SpecA64.Cap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c sc) (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hcn : c ≠ .Null)
    (hc0 : capA st s (cslotAddrA cte) ≠ .Null) (hM : MapAlikeA c (capA st s (cslotAddrA cte)))
    (hok : CapObjOkA Z c) (hirq : CapOkA σ.interruptIrqNode cte sc) (hsci : NoIdleCapV m n sc)
    (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c)
    (hpt : ∀ p a v, c ≠ .PageTable p true a v)
    (arm : ∀ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 → ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 →
      SpecSlotA σ σ2 → WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      JAtZAX (L := L) AR Z s2 a σ2 m → capA st s2 (cslotAddrA cte) = c →
      CapFrameArmA st AR Z H OS U Ac Pp Tb Lv ia ie Bf Z.T (J7A st Rj) s2 σ2 m)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hptw : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 ∧ ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 ∧
      SpecSlotA σ σ2 ∧ WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s2 a σ2 m := by
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  obtain ⟨s2, σ2, hs2, hσ2, HS, w, jx, T2⟩ :=
    J.j.of_setcapA hO hsub hoff hal cte hab hEnc hca hT hnul hcn hc0 hM.ua hok hptc hrt hptw
  have hx : cslotAddrA cte ∈ OS := hsub _ (hab.isSlot J.j.1.place)
  obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
  have hMs : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s u) := fun u hu => by
    by_cases e : u = cslotAddrA cte
    · subst e; rw [hcx]; exact hM
    · rw [hco u hu e]; exact .refl _
  obtain ⟨hcdt, horig, hms⟩ := setCap_keepsA hσ2
  have ar := arm s2 σ2 hs2 hσ2 HS w jx hcx
  have hH := J.sys.ent.heap
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) :=
    ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨blk, -, -, -, -, fld, nod, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have twH : ∀ t ∈ H.tcbs, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    fld t ht 3664#u64 (by simp) (by simp) (by simp)
  have tw : ∀ t ∈ Z.T, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    twH t (by rw [J.tcbs]; exact ht)
  have sinv : SInvXA σ2 m n :=
    J.sinv.of_fr (setCap_ndr sc cte σ ((), σ2) hσ2) (setCap_irq hirq σ rfl J.sinv.irqN ((), σ2) hσ2).2
  have um : σ2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [hms]
  have W := setCap_wfA sc cte σ ((), σ2) hσ2
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  obtain ⟨w0, w1, hen, -⟩ := CapRt.decode_encode _ hEnc
  have es2 : L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1 = s2 :=
    okinj ((set_cap_eq (st := st) (s := s) (x := cslotAddrA cte) hen).symm.trans hs2)
  have hl : ∀ u ∈ OS, L.mem s2 (wa u 16#u64) = L.mem s (wa u 16#u64) ∧ L.mem s2 (wa u 24#u64) = L.mem s (wa u 24#u64) :=
    fun u hu => by rw [← es2]; exact set_cap_links hO hx u hu
  have mem : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hTr.lk.members y).1 hy).1
  have irqC : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s2 y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => ⟨(hMs y (mem y hy)).back_eq (e := .IrqHandler i) trivial,
      (hMs y (mem y hy)).fwd_eq (e := .IrqHandler i) trivial⟩
  have j5 : J5A st { Z with G := Z.G } H OS s2 σ2 m :=
    ⟨⟨MdbInvA.mapA hTr.lk hTr.tree J.j5.1.1 hMs hl, IrqRunA.keepIrq J.j5.1.2.1 irqC,
      HandlersActiveA.keepIrq J.j5.1.2.2 (fun y hy i h => (irqC y hy i).1 h) w.1 (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        rw [eI]
        exact w.mem_eq (hal _ (.irq i hi)) (hoff _ (.irq i hi)))⟩, J.j5.2.1,
      fun y hy hn => by
        have ne : y ≠ cslotAddrA cte := fun e => hn (e ▸ hab.isSlot J.j.1.place)
        rw [hco y hy ne]; exact J.j5.2.2 y hy hn⟩
  have nul : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false :=
    nullOrig_setCapA hσ2 (CapRelA.ne_null hca hcn) HS W horig J.nullOrig
  refine ⟨s2, σ2, hs2, hσ2, HS, w, ?_⟩
  have kfh : ∀ t ∈ Z.T, slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∈ OS := fun t ht =>
    hsub _ (isSlot_fhA ((J.sr.thT t).2 ht))
  have zwf2 : DelInvA st Z.th s2 := fun y hy p zt k h =>
    J.zwf y hy p zt k ((hMs y (hsub y hy)).back_eq (e := .Zombie p zt k) trivial h)
  have fh2 : ∀ t ∈ Z.T, NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := fun t ht => by
    rcases J.fhOK t ht with e | ⟨ep, b0, b1, b2, b3, b4, e, he⟩
    · exact Or.inl ((hMs _ (kfh t ht)).fwd_eq (e := .Null) trivial e)
    · exact Or.inr ⟨ep, b0, b1, b2, b3, b4,
        (hMs _ (kfh t ht)).fwd_eq (e := .Endpoint ep b0 b1 b2 b3 b4) trivial e, he⟩
  have vf2 : VfhA st Z.T s2 := J.vfh.of_fwd (th := Z.th) (OS := OS) (fun t ht => (J.sr.thT t).2 ht) hsub
    fun y hy c hc e => by
      rcases hc with rfl | ⟨ep, b0, b1, b2, b3, b4, rfl⟩
      · exact (hMs y hy).fwd_eq (e := .Null) trivial e
      · exact (hMs y hy).fwd_eq (e := .Endpoint ep b0 b1 b2 b3 b4) trivial e
  have pt2 : PtCapInA Z (L.mem s2) := fun y hy p a v h => by
    change capA st s2 y = _ at h
    by_cases e : y = cslotAddrA cte
    · rw [e, hcx] at h; exact absurd h (hpt p a v)
    · rw [hco y (hsub y hy) e] at h; exact J.ptCapIn y hy p a v h
  exact JStage3A.of_slotWA (symL := ar.symL) (zwf := zwf2) (fhOK := fh2) (vfh := vf2) (ptCapIn := pt2) (G' := Z.G) J w HS hms hoff ar.sysl jx sinv
    (ObjAllocA.mapA hMs (fun _ _ h => h) J.objAlloc) (IdleAnchorOffA.mapA hMs J.idleAnchor)
    ar.bufCover ar.bufNative
    (DeadExtA.mapA (Z := Z) (Z' := { Z with G := Z.G }) hMs HS rfl rfl rfl tw
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl)))) J.deadExt)
    (SpecFreeA.mapA hMs HS hcdt horig J.specFree) (UtBlk39A.mapA hMs J.utBlk) ar.unmPt
    (SpecZeroFreeA.mapA hMs um J.specZero) (fun sl h => J.origLive sl (by rw [← horig]; exact h)) nul
    (FrBaseApartA.mapA hMs (fun u hu => revA_of_wordA (hl u hu).2) J.frBase)
    (DevFrDisjA.mapA hMs (fun p dev pg h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)) J.devFr)
    (FinCovA.ofWfA J.finCov HS W) (ZombieTcbNoVcpuA.mapA hMs J.zombieTcb twH J.zombieNoVcpu)
    (ZombieTcbTA.mapA hMs J.zombieTcb) ar.bufOff (UtZombieA.mapA hMs J.zombieBnd)
    (DevUtOffA.mapA (Z := Z) (Z' := { Z with G := Z.G }) hMs w.1 (fun _ _ h => h)
      rfl J.devUtOff)
    (J.sidle.slotA HS (fun sl a h => (specCapAtA_setCapA hσ2 HS W sl a h).imp_right fun (e : a = sc) => by rw [e]; exact hsci)
      (IdleSlotNewA.of_inplaceA J.sidle J.j.1.st hab hc0 hσ2 HS W))
    (CapTyA.mapA hMs J.capTy)
    (J.vcRun.keepA tw (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (J.vcSym1.keepA J.vcRun tw fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inl rfl))) (hoff _ (.vcpu v _ hv (Or.inl rfl))))
    (J.vcSym2.keepA J.vcRun (fun v hv => w.mem_eq (hal _ (.vcpu v _ hv (Or.inr rfl))) (hoff _ (.vcpu v _ hv (Or.inr rfl))))
      (fun t ht => fld t (by rw [J.tcbs]; exact ht) 3672#u64 (by simp) (by simp) (by simp)))
    (UtWinCapA.mapA hMs J.utWin) (DevWinCapA.mapA hMs J.devWin)
    (UserFrSpecA.mapA hMs (fun p dev pg h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)) J.userFr)
    (FrThA.mapA hMs (fun _ _ e => e) J.frTh)
    j5 ar.j7

end

end

end Fl4ProofsA64.P3
