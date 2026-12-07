/-
P4 (DESIGN.md §9), S3a, AArch64: **a capability transfer writes only CNode slots.** The receive slot is resolved through
CNode caps, whose targets are well-formed CNodes (`CnWfA`, derived from `JStage3EntryA`: `CnWfA.ofEntry`, 0 premises), so
no TCB slot is written. The one other write, `setUntypedCapAsFull` on the source slot, replaces an Untyped cap by an
Untyped cap. `TcbKeepH`: every TCB keeps its timeout handler (up to that). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcGrant
import Fl4ProofsA64.P4.AcInvUtA
import Fl4ProofsA64.P4.AcIpcBuf

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]
variable {σ σ' σ'' : State Z}

/-- A well-formed CNode at `p`. -/
def CnodeAtA (σ : State Z) (p : ObjRef) : Prop := ∃ r cs, σ.kheap p = some (.cnode r cs) ∧ wellFormedCnodeN r cs

/-- A CNode cap names a well-formed CNode of its radix. -/
def CnTargetA (σ : State Z) (c : Cap) : Prop :=
  ∀ o r g, c = .cnodeCap o r g → ∃ cs, σ.kheap o = some (.cnode r cs) ∧ wellFormedCnodeN r cs

/-- Every CNode cap held in a slot names a well-formed CNode. -/
def CnWfA (σ : State Z) : Prop := ∀ sl c, HolderOkA σ sl.1 → capsOfState σ sl = some c → CnTargetA σ c

theorem resolveAddressBits'_cn (hw : CnWfA σ) :
    ∀ (n : Nat) (cap : Cap) (ref : CapRef), ref.length ≤ n →
    (∃ o r g, cap = .cnodeCap o r g) → CnTargetA σ cap →
    ∀ y ∈ ((resolveAddressBits' (cap, ref) : LFMonad Z (CslotPtr × CapRef)) σ).1, ∀ slot rem,
      y.1 = Except.ok (slot, rem) → y.2 = σ ∧ CnodeAtA σ slot.1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cap ref hn ⟨o, r, g, hc⟩ ht y hy slot rem hok
    subst hc
    have ho : CnodeAtA σ o := by
      obtain ⟨cs, a, b⟩ := ht o r g rfl
      exact ⟨r, cs, a, b⟩
    unfold resolveAddressBits' at hy
    simp only at hy
    by_cases h0 : r + g.length = 0
    · rw [dif_pos h0] at hy
      obtain ⟨a, s', ha, _⟩ := liftE_mem hy
      simp [NonDet.fail] at ha
    · rw [dif_neg h0] at hy
      rcases bindE_mem hy with ⟨a1, s1, h1, hy1⟩ | ⟨e, s', _, hy'⟩
      · obtain ⟨-, e1⟩ := whenE_throw_ok h1
        subst e1
        rcases bindE_mem hy1 with ⟨a2, s2, h2, hy2⟩ | ⟨e, s', _, hy'⟩
        · obtain ⟨-, e2⟩ := whenE_throw_ok h2
          subst e2
          rcases bindE_mem hy2 with ⟨a3, s3, h3, hy3⟩ | ⟨e, s', _, hy'⟩
          · have e3 := returnOkE_mem h3
            simp at e3
            obtain ⟨-, e3⟩ := e3
            subst e3
            by_cases hr : ref.drop (r + g.length) = []
            · simp only [hr] at hy3
              simp only [dif_pos] at hy3
              have := returnOkE_mem hy3
              subst this
              simp at hok
              obtain ⟨rfl, rfl⟩ := hok
              exact ⟨rfl, ho⟩
            · simp only [dif_neg hr] at hy3
              rcases bindE_mem hy3 with ⟨nc, s4, h4, hy4⟩ | ⟨e, s', _, hy'⟩
              · obtain ⟨a5, s5, h5, e5⟩ := liftE_mem h4
                obtain ⟨hcaps, e6⟩ := getCap_memC h5
                simp only at hcaps e6
                have e7 : (Except.ok nc, s4) = (Except.ok a5, s5) := e5
                simp at e7
                obtain ⟨rfl, rfl⟩ := e7
                subst e6
                by_cases hcn : isCnodeCap nc = true
                · rw [if_pos hcn] at hy4
                  cases nc <;> simp [isCnodeCap] at hcn
                  rename_i o' r' g'
                  have ht' := hw _ _ (by exact Or.inr ho) hcaps
                  have hlen : (ref.drop (r + g.length)).length < n := by
                    simp only [List.length_drop]
                    have : ref.drop (r + g.length) ≠ [] := hr
                    have h1 : 0 < (ref.drop (r + g.length)).length := List.length_pos_iff.mpr this
                    simp only [List.length_drop] at h1
                    omega
                  exact ih _ hlen _ _ le_rfl ⟨o', r', g', rfl⟩ ht' y hy4 slot rem hok
                · rw [if_neg hcn] at hy4
                  have := returnOkE_mem hy4
                  subst this
                  simp at hok
                  obtain ⟨rfl, rfl⟩ := hok
                  exact ⟨rfl, ho⟩
              · subst hy'
                simp at hok
          · subst hy'; simp at hok
        · subst hy'; simp at hok
      · subst hy'; simp at hok

theorem lookupSlotForThread_cn (hw : CnWfA σ) {t : ObjRef} {ref : CapRef} {slot : CslotPtr} {rem : CapRef}
    {s' : State Z}
    (h1 : (Except.ok (slot, rem), s') ∈ ((lookupSlotForThread t ref : LFMonad Z (CslotPtr × CapRef)) σ).1) :
    CnodeAtA σ slot.1 := by
  unfold lookupSlotForThread resolveAddressBits at h1
  rcases bindE_mem h1 with ⟨tcb, s3, h3, h4⟩ | ⟨e, s3, _, h4⟩
  swap
  · simp at h4
  obtain ⟨tcb', s4, ht, e4⟩ := liftE_mem h3
  have et : tcb = tcb' := by
    have := (Prod.mk.inj e4).1
    simpa using this
  have e3 : s3 = σ := (roLiftE (Z := Z) (ε := LookupFailure) (NonDet.getsThe (getTcb t))).ro σ _ h3
  have hk : getTcb t σ = some tcb := by
    unfold NonDet.getsThe at ht
    cases hg : getTcb (Z := Z) t σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at ht
    | some v =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at ht
      rw [et, ht.1]
  rw [e3] at h4
  have hct : capsOfState σ (t, tcbCnodeIndex 0) = some tcb.tcbCtable := by
    simp only [capsOfState, getTcb_eq.mp hk, capOf]
    exact tcbCnodeMap_ctable tcb
  cases hcc : tcb.tcbCtable with
  | cnodeCap o r g =>
    rw [hcc] at h4 hct
    have ht' := hw (t, tcbCnodeIndex 0) _ (Or.inl ⟨tcb, getTcb_eq.mp hk⟩) hct
    exact (resolveAddressBits'_cn hw _ _ ref le_rfl ⟨o, r, g, rfl⟩ ht' _ h4 slot rem rfl).2
  | _ =>
    rw [hcc] at h4
    unfold resolveAddressBits' at h4
    have := throwE_mem h4
    simp at this

theorem lookupCap_cn (hw : CnWfA σ) {t : ObjRef} {ref : CapRef} {c : Cap} {s' : State Z}
    (h : (Except.ok c, s') ∈ ((lookupCap t ref : LFMonad Z Cap) σ).1) : CnTargetA σ c := by
  unfold lookupCap at h
  rcases bindE_mem h with ⟨p, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  swap
  · simp at h2
  have e1 : s1 = σ := (roLookupSlot (Z := Z) t ref).ro σ _ h1
  rw [e1] at h1 h2
  obtain ⟨slot, rem⟩ := p
  obtain ⟨a, s2, ha, e2⟩ := liftE_mem h2
  obtain ⟨hc, -⟩ := getCap_memC ha
  have ec : c = a := by
    have := (Prod.mk.inj e2).1
    simpa using this
  rw [ec]
  exact hw slot a (Or.inr (lookupSlotForThread_cn hw h1)) hc

theorem lookupSlotForCnodeOp_cn (hw : CnWfA σ) {isSource : Bool} {croot : Cap} {ptr : CapRef}
    {depth : Nat} {slot : CslotPtr} {s' : State Z} (hc : CnTargetA σ croot)
    (h : (Except.ok slot, s') ∈ ((lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) σ).1) :
    s' = σ ∧ CnodeAtA σ slot.1 := by
  cases croot with
  | cnodeCap o r g =>
    unfold lookupSlotForCnodeOp at h
    simp only [isCnodeCap, if_true] at h
    rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
    · obtain ⟨-, e1⟩ := whenE_throw_ok h1
      subst e1
      unfold lookupErrorOnFailure at h2
      rcases handleE_ok_mem h2 with h3 | ⟨e, s0, h3, h4⟩
      · rcases bindE_mem h3 with ⟨pb, s2, h4, h5⟩ | ⟨e, s2, _, h5⟩
        · have e4 := returnOkE_mem h4
          simp at e4
          obtain ⟨rfl, rfl⟩ := e4
          rcases bindE_mem h5 with ⟨⟨sl, rem⟩, s6, h6, h7⟩ | ⟨e, s6, _, h7⟩
          · obtain ⟨hs6, hown⟩ := resolveAddressBits'_cn hw _ (.cnodeCap o r g) _ le_rfl ⟨o, r, g, rfl⟩ hc
              (Except.ok (sl, rem), s6) h6 sl rem rfl
            simp only at hs6 hown
            subst hs6
            dsimp only at h7
            cases rem with
            | nil =>
              have e7 := returnOkE_mem h7
              simp at e7
              obtain ⟨rfl, rfl⟩ := e7
              exact ⟨rfl, hown⟩
            | cons x xs =>
              have := throwE_mem h7
              simp at this
          · simp at h7
        · simp at h5
      · have := throwE_mem h4
        simp at this
    · simp at h2
  | _ =>
    exfalso
    unfold lookupSlotForCnodeOp at h
    simp [isCnodeCap] at h
    have := throwE_mem h
    simp at this

/-- The receive slot is a CNode slot (at most one). -/
theorem getReceiveSlots_cn (hw : CnWfA σ) {t : ObjRef} {buf : Option ObjRef} {x : List CslotPtr × State Z}
    (h : x ∈ ((getReceiveSlots t buf : SMonad Z (List CslotPtr)) σ).1) :
    x.1 = [] ∨ ∃ d, x.1 = [d] ∧ CnodeAtA σ d.1 := by
  cases buf with
  | none =>
    unfold getReceiveSlots at h
    have e : x = ([], σ) := h
    exact Or.inl (by rw [e])
  | some b =>
    unfold getReceiveSlots at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    have e1 := (roCapTransfer (Z := Z) b).ro σ y1 hy1
    rw [e1] at h1
    unfold emptyOnFailure NonDetE.catch at h1
    obtain ⟨⟨r, s1⟩, h2, h3⟩ := bind_mem h1
    cases r with
    | error e =>
      have : x = ([], s1) := h3
      exact Or.inl (by rw [this])
    | ok l =>
      have ex : x = (l, s1) := h3
      rw [ex]
      have unify : ∀ {F α : Type} {m : NonDetE (State Z) F α} {τ τ' : State Z} {a : α},
          (Except.ok a, τ') ∈ ((unifyFailure m : NonDetE (State Z) Unit α) τ).1 → (Except.ok a, τ') ∈ (m τ).1 := by
        intro F α m τ τ' a hu
        unfold unifyFailure NonDetE.handleE at hu
        obtain ⟨⟨r, s2⟩, g1, g2⟩ := bind_mem hu
        cases r with
        | ok v =>
          have g3 : (Except.ok a, τ') = ((Except.ok v : Except Unit α), s2) := g2
          obtain ⟨g4, g5⟩ := Prod.mk.inj g3
          cases g4
          rw [g5]; exact g1
        | error e =>
          have := throwE_mem g2
          simp at this
      rcases bindE_mem h2 with ⟨cnode, s2, h4, h5⟩ | ⟨e, s2, _, h5⟩
      swap
      · simp at h5
      have h4' := unify h4
      have e2 : s2 = σ := (roLookupCap (Z := Z) _ _).ro σ _ h4'
      rw [e2] at h4' h5
      have hcn := lookupCap_cn hw h4'
      rcases bindE_mem h5 with ⟨slot, s3, h6, h7⟩ | ⟨e, s3, _, h7⟩
      swap
      · simp at h7
      have h6' := unify h6
      unfold lookupTargetSlot at h6'
      obtain ⟨e3, hsl⟩ := lookupSlotForCnodeOp_cn hw hcn h6'
      rw [e3] at h7
      rcases bindE_mem h7 with ⟨cap, s4, h8, h9⟩ | ⟨e, s4, _, h9⟩
      swap
      · simp at h9
      rcases bindE_mem h9 with ⟨u, s5, h10, h11⟩ | ⟨e, s5, _, h11⟩
      swap
      · simp at h11
      have e11 := returnOkE_mem h11
      have el : l = [slot] := by
        have := (Prod.mk.inj e11).1
        simpa using this
      exact Or.inr ⟨slot, el, hsl⟩

/-! ### What the writes keep of a TCB -/

/-- Every TCB stays a TCB with its state and IPC buffer address, and with its timeout handler and IPC-buffer frame cap
(an Untyped cap in either slot may only become another Untyped cap). -/
def TcbKeepH (σ σ' : State Z) : Prop :=
  ∀ q t, σ.kheap q = some (.tcb t) → ∃ t', σ'.kheap q = some (.tcb t') ∧
    (t'.tcbTimeoutHandler = t.tcbTimeoutHandler ∨
      (isUntypedCap t.tcbTimeoutHandler = true ∧ isUntypedCap t'.tcbTimeoutHandler = true)) ∧
    t'.tcbState = t.tcbState ∧ t'.tcbIpcBuffer = t.tcbIpcBuffer ∧
    (t'.tcbIpcframe = t.tcbIpcframe ∨
      (isUntypedCap t.tcbIpcframe = true ∧ isUntypedCap t'.tcbIpcframe = true))

theorem TcbKeepH.of_kheap (h : σ'.kheap = σ.kheap) : TcbKeepH σ σ' :=
  fun _ t hq => ⟨t, by rw [h]; exact hq, Or.inl rfl, rfl, rfl, Or.inl rfl⟩

theorem TcbKeepH.trans (h1 : TcbKeepH σ σ') (h2 : TcbKeepH σ' σ'') : TcbKeepH σ σ'' := by
  intro q t hq
  obtain ⟨t1, h1q, a1, s1, ib1, f1⟩ := h1 q t hq
  obtain ⟨t2, h2q, a2, s2, ib2, f2⟩ := h2 q t1 h1q
  refine ⟨t2, h2q, ?_, s2.trans s1, ib2.trans ib1, ?_⟩
  · rcases a1 with a1 | ⟨a1, b1⟩
    · rw [← a1]; exact a2
    · rcases a2 with a2 | ⟨_, b2⟩
      · exact Or.inr ⟨a1, a2 ▸ b1⟩
      · exact Or.inr ⟨a1, b2⟩
  · rcases f1 with f1 | ⟨f1, g1⟩
    · rw [← f1]; exact f2
    · rcases f2 with f2 | ⟨_, g2⟩
      · exact Or.inr ⟨f1, f2 ▸ g1⟩
      · exact Or.inr ⟨f1, g2⟩

theorem TcbKeepH.of_xfer {recv : ObjRef} {B : Set ObjRef} (x : XferA recv B σ σ') : TcbKeepH σ σ' := by
  rcases x.heap with e | ⟨t0, regs, ht0, e⟩
  · exact TcbKeepH.of_kheap e
  intro q t hq
  by_cases h : q = recv
  · rw [h, ht0] at hq
    cases hq
    exact ⟨{ t0 with tcbArch := setRegs t0.tcbArch regs }, by rw [e, h, Function.update_self], Or.inl rfl, rfl, rfl,
      Or.inl rfl⟩
  · exact ⟨t, by rw [e, Function.update_of_ne h]; exact hq, Or.inl rfl, rfl, rfl, Or.inl rfl⟩

theorem setCap_tkh {c : Cap} {slot : CslotPtr} (hs : CnodeAtA σ slot.1) {x : Unit × State Z}
    (h : x ∈ ((setCap c slot : SMonad Z Unit) σ).1) : TcbKeepH σ x.2 := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hu, e⟩ := setCap_mem h
  have ex : x.2 = updHeap σ p ko' := by rw [e]
  intro q t hq
  have : q ≠ p := by
    intro h'
    obtain ⟨r, cs, hc, _⟩ := hs
    rw [h'] at hq
    rw [show σ.kheap p = some (.cnode r cs) from hc] at hq
    cases hq
  exact ⟨t, by rw [ex, updHeap_ne this]; exact hq, Or.inl rfl, rfl, rfl, Or.inl rfl⟩

theorem maxFreeIndexUpdate_untyped {c : Cap} (h : isUntypedCap c = true) : isUntypedCap (maxFreeIndexUpdate c) = true := by
  cases c <;> simp [isUntypedCap] at h
  rfl

/-- The source-slot write of `capInsert`. -/
theorem setUntypedCapAsFull_tkh {srcCap newCap : Cap} {src : CslotPtr} (hsrc : capsOfState σ src = some srcCap)
    {x : Unit × State Z} (h : x ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad Z Unit) σ).1) :
    TcbKeepH σ x.2 := by
  unfold setUntypedCapAsFull at h
  split at h
  swap
  · exact TcbKeepH.of_kheap (by rw [(Prod.mk.inj (pure_mem h)).2])
  rename_i hu
  obtain ⟨p, cref⟩ := src
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem h
  have ex : x.2 = updHeap σ p ko' := by rw [e]
  intro q t hq
  by_cases hqp : q = p
  swap
  · exact ⟨t, by rw [ex, updHeap_ne hqp]; exact hq, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
  rw [hqp, hk] at hq
  cases hq
  cases ko' <;> simp only [CapSlotUpd] at hup
  rename_i t'
  obtain ⟨i, hi, ec, e'⟩ := hup
  refine ⟨t', by rw [ex, hqp, updHeap_eq], ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [e'] <;> refine ⟨?_, rfl, rfl, ?_⟩
  all_goals first
    | exact Or.inl rfl
    | skip
  · -- the IPC-buffer frame cap slot
    have hold : srcCap = t.tcbIpcframe := by
      have h1 : capsOfState σ (p, cref) = some t.tcbIpcframe := by
        unfold capsOfState
        simp only [hk, capOf, ec]
        exact tcbCnodeMap_ipcframe t
      rw [hsrc] at h1
      exact Option.some.inj h1
    refine Or.inr ⟨hold ▸ hu.1, ?_⟩
    exact maxFreeIndexUpdate_untyped hu.1
  · have hold : srcCap = t.tcbTimeoutHandler := by
      have h1 : capsOfState σ (p, cref) = some t.tcbTimeoutHandler := by
        unfold capsOfState
        simp only [hk, capOf, ec]
        unfold tcbCnodeMap
        simp [Function.update_apply, tcbCnodeIndex, tcbHighVSpaceSlot, tcbStage2Slot]
        rw [if_neg (by decide), if_neg (by decide)]
      rw [hsrc] at h1
      exact Option.some.inj h1
    refine Or.inr ⟨hold ▸ hu.1, ?_⟩
    exact maxFreeIndexUpdate_untyped hu.1

theorem capInsert_tkh {newCap : Cap} {src dest : CslotPtr} (hd : CnodeAtA σ dest.1) {x : Unit × State Z}
    (h : x ∈ ((capInsert newCap src dest : SMonad Z Unit) σ).1) : TcbKeepH σ x.2 := by
  unfold capInsert at h
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem h
  have e1 : s1 = σ := (roGetCap (Z := Z) src).ro σ _ hy1
  have hsrc : capsOfState σ src = some srcCap := (getCap_memC hy1).1
  rw [e1] at h1
  obtain ⟨⟨d0, s2⟩, hy2, h2⟩ := bind_mem h1
  have e2 : s2 = σ := (Prod.mk.inj (pure_mem hy2)).2
  rw [e2] at h2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  have e3 : s3 = σ := (roGetCap (Z := Z) dest).ro σ _ hy3
  rw [e3] at h3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  have e4 : s4 = σ := (Prod.mk.inj (show (u4, s4) = ((), σ) from hy4.2)).2
  rw [e4] at h4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  have F5 : TcbKeepH σ s5 := setUntypedCapAsFull_tkh hsrc hy5
  have hd5 : CnodeAtA s5 dest.1 := by
    obtain ⟨r, cs, hc, hwf⟩ := hd
    unfold setUntypedCapAsFull at hy5
    split at hy5
    swap
    · have e : s5 = σ := (Prod.mk.inj (pure_mem hy5)).2
      rw [e]; exact ⟨r, cs, hc, hwf⟩
    obtain ⟨p, cref⟩ := src
    obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hy5
    have es : s5 = updHeap σ p ko' := (Prod.mk.inj e).2
    by_cases hq : dest.1 = p
    swap
    · exact ⟨r, cs, by rw [es, updHeap_ne hq]; exact hc, hwf⟩
    rw [hq, hk] at hc
    cases hc
    cases ko' <;> simp only [CapSlotUpd] at hup
    rename_i r' cs'
    obtain ⟨er, ecs, hdom⟩ := hup
    refine ⟨r', cs', by rw [es, hq, updHeap_eq], ?_⟩
    rw [er, ecs]
    unfold wellFormedCnodeN at hwf ⊢
    rw [← hwf]
    ext i
    by_cases hi : i = cref
    · subst hi
      exact ⟨fun _ => hdom, fun _ => by simp [dom]⟩
    · simp [dom, Function.update_of_ne hi]
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  have F6 : TcbKeepH s5 s6 := setCap_tkh hd5 hy6
  obtain ⟨⟨o, s7⟩, hy7, h7⟩ := bind_mem h6
  have e7 : s7 = s6 := (Prod.mk.inj (show (o, s7) = (s6.isOriginalCap, s6) from hy7)).2
  rw [e7] at h7
  obtain ⟨⟨b8, s8⟩, hy8, h8⟩ := bind_mem h7
  have e8 : s8 = s6 := (Prod.mk.inj (pure_mem hy8)).2
  rw [e8] at h8
  obtain ⟨⟨c9, s9⟩, hy9, h9⟩ := bind_mem h8
  have e9 : s9 = s6 := (Prod.mk.inj (show (c9, s9) = (s6.cdt src, s6) from hy9)).2
  rw [e9] at h9
  obtain ⟨⟨c10, s10⟩, hy10, h10⟩ := bind_mem h9
  have e10 : s10 = s6 := (Prod.mk.inj (show (c10, s10) = (s6.cdt dest, s6) from hy10)).2
  rw [e10] at h10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have F11 : TcbKeepH s6 s11 := TcbKeepH.of_kheap (by rw [show s11 = _ from (Prod.mk.inj (updateCdt_mem hy11)).2])
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  have F12 : TcbKeepH s11 s12 := TcbKeepH.of_kheap (doExtendedOp_kheap hy12)
  have F13 : TcbKeepH s12 x.2 := TcbKeepH.of_kheap (setOriginal_kheap h12)
  exact F5.trans (F6.trans (F11.trans (F12.trans F13)))

theorem transferCapsLoop_tkh (ep : Option ObjRef) (b : ObjRef) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo) (σ : State Z)
      (x : MessageInfo × State Z), (slots = [] ∨ ∃ d, slots = [d] ∧ CnodeAtA σ d.1) →
      x ∈ ((transferCapsLoop ep b n caps slots mi : SMonad Z MessageInfo) σ).1 → TcbKeepH σ x.2 := by
  intro caps
  induction caps with
  | nil =>
    intro n slots mi σ x _ h
    simp only [transferCapsLoop] at h
    have e := pure_mem h
    rw [e]; exact TcbKeepH.of_kheap rfl
  | cons hd tl ih =>
    intro n slots mi σ x hs h
    obtain ⟨cap, slot⟩ := hd
    have ret : ∀ {τ : State Z} {a : MessageInfo} {y : Except SyscallError MessageInfo × State Z},
        y ∈ ((NonDetE.returnOk a : SEMonad Z MessageInfo) τ).1 → y.2 = τ := fun hy => by rw [returnOkE_mem hy]
    simp only [transferCapsLoop] at h
    unfold constOnFailure NonDetE.catch at h
    obtain ⟨⟨r, s1⟩, hb, hx⟩ := bind_mem h
    have ex : x.2 = s1 := by
      cases r with
      | ok a => rw [pure_mem hx]
      | error e => rw [pure_mem hx]
    rw [ex]
    clear hx h ex x
    rcases bindE_mem hb with ⟨rest, s2, h1, hb1⟩ | ⟨e, s2, h1, _⟩
    swap
    · have := returnOkE_mem h1; simp at this
    have e1 := returnOkE_mem h1
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    obtain ⟨erest, e1⟩ := e1
    subst s2 rest
    split at hb1
    · have step : ∀ {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (setExtraBadge b (capEpBadge cap) n) : SEMonad Z Unit) σ).1 → y.2.kheap = σ.kheap := by
        intro y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        unfold setExtraBadge storeWordOffs at ha
        obtain ⟨⟨s0, s3⟩, g1, g2⟩ := bind_mem ha
        have g1' : (s0, s3) = (σ, σ) := g1
        obtain ⟨-, g1'⟩ := Prod.mk.inj g1'
        subst s3
        obtain ⟨y2, hy2, g3⟩ := bind_mem g2
        have g4 : y2 = ((), σ) := hy2.2
        subst g4
        obtain ⟨ms', g5, _⟩ := doMachineOp_mem g3
        have g6 : s' = { σ with machineState := ms' } := g5
        show s'.kheap = σ.kheap
        rw [g6]
      rcases bindE_mem hb1 with ⟨u, s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have es : s1 = s2 := (Prod.mk.inj e').2
        rw [es]; exact TcbKeepH.of_kheap (step h2)
      have K := step h2
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb2
      have es : s1 = s' := (Prod.mk.inj e).2
      rw [es]
      refine (TcbKeepH.of_kheap K).trans (ih (n + 1) slots _ s2 (a, s') ?_ ha)
      rcases hs with h0 | ⟨d, hd1, r0, cs, hc, hwf⟩
      · exact Or.inl h0
      · have K' : s2.kheap = σ.kheap := K
        exact Or.inr ⟨d, hd1, r0, cs, by rw [K']; exact hc, hwf⟩
    · split at hb1
      swap
      · have er := ret hb1
        simp only at er
        rw [er]; exact TcbKeepH.of_kheap rfl
      rename_i hne
      rcases hs with h0 | ⟨d, hd1, hd2⟩
      · exact absurd h0 hne
      subst hd1
      rcases bindE_mem hb1 with ⟨cap', s2, h2, hb2⟩ | ⟨e, s2, h2, e'⟩
      swap
      · have es : s1 = s2 := (Prod.mk.inj e').2
        have e2 : s2 = σ := (roDeriveCap (Z := Z) slot cap).ro σ _ h2
        rw [es, e2]; exact TcbKeepH.of_kheap rfl
      have e2 : s2 = σ := (roDeriveCap (Z := Z) slot cap).ro σ _ h2
      subst s2
      rcases bindE_mem hb2 with ⟨u, s3, h3', hb3⟩ | ⟨e, s3, h3', e'⟩
      swap
      · have es : s1 = s3 := (Prod.mk.inj e').2
        have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
        rw [es, e3]; exact TcbKeepH.of_kheap rfl
      have e3 : s3 = σ := (roWhenE (Z := Z) _ (roThrow _)).ro σ _ h3'
      subst s3
      have ins : ∀ {y : Except SyscallError Unit × State Z},
          y ∈ ((NonDetE.liftE (capInsert cap' slot (the [d].head?)) : SEMonad Z Unit) σ).1 → TcbKeepH σ y.2 := by
        intro y hy
        obtain ⟨a, s', ha, e⟩ := liftE_mem hy
        rw [e]
        have ed : (the [d].head?) = d := rfl
        rw [ed] at ha
        exact capInsert_tkh (x := (a, s')) hd2 ha
      rcases bindE_mem hb3 with ⟨u', s4, h4, hb4⟩ | ⟨e, s4, h4, e'⟩
      swap
      · have es : s1 = s4 := (Prod.mk.inj e').2
        rw [es]; exact ins h4
      obtain ⟨a, s', ha, e⟩ := liftE_mem hb4
      have es : s1 = s' := (Prod.mk.inj e).2
      rw [es]
      exact (ins h4).trans (ih (n + 1) [] _ s4 (a, s') (Or.inl rfl) ha)

theorem transferCaps_tkh (hw : CnWfA σ) {info : MessageInfo} {caps : List (Cap × CslotPtr)} {ep : Option ObjRef}
    {recv : ObjRef} {rbuf : Option ObjRef} {x : MessageInfo × State Z}
    (h : x ∈ ((transferCaps info caps ep recv rbuf : SMonad Z MessageInfo) σ).1) : TcbKeepH σ x.2 := by
  unfold transferCaps at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roReceiveSlots (Z := Z) recv rbuf).ro σ y1 hy1
  have hs := getReceiveSlots_cn hw hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  cases rbuf with
  | none =>
    have e := pure_mem h2
    rw [e]
    show TcbKeepH σ y1.2
    rw [e1]; exact TcbKeepH.of_kheap rfl
  | some b =>
    have h3 : x ∈ ((transferCapsLoop ep b 0 caps y1.1 ⟨info.miLength, 0, 0, info.miLabel⟩ :
        SMonad Z MessageInfo) y1.2).1 := h2
    rw [e1] at h3
    exact transferCapsLoop_tkh ep b _ _ _ _ _ _ hs h3

/-- `CnWfA` only depends on the caps and the CNode objects. -/
theorem CnWfA.of_caps (hw : CnWfA σ) (hc : capsOfState σ' = capsOfState σ)
    (hcn : ∀ q r cs, σ.kheap q = some (.cnode r cs) ↔ σ'.kheap q = some (.cnode r cs)) : CnWfA σ' := by
  intro sl c hh hcap o r g eo
  have hcap0 : capsOfState σ sl = some c := by rw [← hc]; exact hcap
  have hh0 : HolderOkA σ sl.1 := by
    rcases hh with ⟨t, ht⟩ | ⟨r0, cs, hk, hwf⟩
    swap
    · exact Or.inr ⟨r0, cs, (hcn _ _ _).2 hk, hwf⟩
    have h0 := hcap0
    unfold capsOfState at h0
    cases hk : σ.kheap sl.1 with
    | none => rw [hk] at h0; cases h0
    | some ko =>
      rw [hk] at h0
      cases ko with
      | tcb t0 => exact Or.inl ⟨t0, hk⟩
      | cnode r0 cs =>
        rw [(hcn _ _ _).1 hk] at ht
        cases ht
      | _ => cases h0
  obtain ⟨cs, hk, hwf⟩ := hw sl c hh0 hcap0 o r g eo
  exact ⟨cs, (hcn _ _ _).1 hk, hwf⟩

theorem CnWfA.xfer {recv : ObjRef} {B : Set ObjRef} (hw : CnWfA σ) (x : XferA recv B σ σ') : CnWfA σ' := by
  have hcaps : capsOfState σ' = capsOfState σ := by
    rcases x.heap with e | ⟨t, regs, k, e⟩
    · exact capsOfState_of_kheap e
    · exact capsOfState_update_same (new := .tcb { t with tcbArch := setRegs t.tcbArch regs }) k e rfl
  exact hw.of_caps hcaps x.cnode

/-- **The transfer with grant keeps every TCB's timeout handler.** -/
theorem doNormalTransfer_tkh {L : Type} {aag : PASA L} (hp : PasRefined aag σ) (hw : CnWfA σ) {sender recv : ObjRef}
    (hs : aag.objAbs sender = aag.subject) {sbuf ep rbuf : Option ObjRef} {badge : Data}
    {grant : Bool} {B : Set ObjRef}
    (hbuf : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    {x : Unit × State Z} (h : x ∈ ((doNormalTransfer sender sbuf ep badge grant recv rbuf : SMonad Z Unit) σ).1) :
    TcbKeepH σ x.2 := by
  unfold doNormalTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (roGetMessageInfo (Z := Z) sender).ro σ y1 hy1
  obtain ⟨hlen, hextra⟩ := getMessageInfo_length hy1
  rw [e1] at h1
  have split : ∃ y2 : List (Cap × CslotPtr) × State Z, y2.2 = σ ∧
      x ∈ ((do
        let mrs ← copyMrs sender sbuf recv rbuf y1.1.miLength
        let mi' ← transferCaps y1.1 y2.1 ep recv rbuf
        setMessageInfo recv ⟨mrs, mi'.miExtraCaps, mi'.miCapsUnwrapped, y1.1.miLabel⟩
        asUser recv <| setRegister badge_register badge : SMonad Z Unit) y2.2).1 := by
    cases grant with
    | true =>
      dsimp only [letFun] at h1
      simp only [if_true] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      exact ⟨y2, (extraCaps_own hp hs hextra hy2).1, h2⟩
    | false =>
      dsimp only [letFun] at h1
      simp only [Bool.false_eq_true, if_false] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      exact ⟨y2, by rw [pure_mem hy2], h2⟩
  obtain ⟨y2, e2, h2⟩ := split
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have X1 := copyMrs_xfer hbuf hlen hy3
  rw [e2] at X1
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have T := transferCaps_tkh (hw.xfer X1) hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := (setMessageInfo_xfer recv B hy5).trans (asUser_setRegister_xfer recv B h5)
  exact (TcbKeepH.of_xfer X1).trans (T.trans (TcbKeepH.of_xfer X2))

end

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64

theorem cnTarget_of_rel {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (R : StateRelA th mem σ)
    {c : capability.Cap} {cap : Cap} (hr : CapRelA c cap) (hv : CapValidA th c) : CnTargetA σ cap := by
  obtain ⟨-, he⟩ := hr
  intro o r g eo
  rcases CapEqA.eq_or_pt he with rfl | ⟨p', asid', va', rfl⟩
  · cases c <;> simp [absCapA] at eo
    rename_i p rr gs gd
    obtain ⟨rfl, rfl, -⟩ := eo
    obtain ⟨hth, -⟩ := hv
    obtain ⟨cs, hk, hwf, -⟩ := R.cnode p _ hth
    exact ⟨cs, hk, hwf⟩
  · cases eo

/-- **`JStage3EntryA ⇒ CnWfA`**, 0 new premises. -/
theorem CnWfA.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : CnWfA σ := by
  intro sl c hh hc
  obtain ⟨b, hb, hrel⟩ := slotCapRel X.toJStage3A hh hc
  exact cnTarget_of_rel X.j.1.st hrel (X.j.1.cv _ hb)

end Fl4ProofsA64.P4
