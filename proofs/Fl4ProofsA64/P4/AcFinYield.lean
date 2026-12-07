/-
P4 (DESIGN.md §9), S2f, AArch64: **`replyFromKernel` of a short message changes only the registers of the thread it
replies to** (`XfE`: the state is the old state with a new heap, and the heap differs at most at the thread, whose TCB
gets new user registers). The yield completion writes one word (`wordsFromTime`), which fits the message registers, so no
IPC buffer word is written: the memory-clause obligation of `replyFromKernel` for a thread that is not blocked on a
receive does not arise.
-/
import Fl4ProofsA64.P4.AcFinReplyArm
import Fl4ProofsA64.P4.AcIpcMsg
import Fl4ProofsA64.P4.AcIpcBuf
import Fl4ProofsA64.P4.AcScLink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- The heap alone changed, and at most the registers `yieldRegs` of `t`'s TCB. -/
def XfE (t : ObjRef) (σ σ' : State Unit) : Prop :=
  σ' = { σ with kheap := σ'.kheap } ∧ (σ'.kheap = σ.kheap ∨ ∃ tc regs, σ.kheap t = some (.tcb tc) ∧ RegsKeep yieldRegs tc.tcbArch.tcbContext.userRegs regs ∧
    σ'.kheap = Function.update σ.kheap t (some (.tcb { tc with tcbArch := setRegs tc.tcbArch regs })))

theorem XfE.refl (t : ObjRef) (σ : State Unit) : XfE t σ σ := ⟨rfl, Or.inl rfl⟩

theorem XfE.trans {t : ObjRef} {σ σ' σ'' : State Unit} (h1 : XfE t σ σ') (h2 : XfE t σ' σ'') : XfE t σ σ'' := by
  refine ⟨?_, ?_⟩
  · calc σ'' = { σ' with kheap := σ''.kheap } := h2.1
      _ = { σ with kheap := σ''.kheap } := by rw [h1.1]
  · rcases h1.2 with e1 | ⟨t1, r1, k1, w1, e1⟩
    · rcases h2.2 with e2 | ⟨t2, r2, k2, w2, e2⟩
      · exact Or.inl (e2.trans e1)
      · rw [e1] at k2 e2; exact Or.inr ⟨t2, r2, k2, w2, e2⟩
    · rcases h2.2 with e2 | ⟨t2, r2, k2, w2, e2⟩
      · exact Or.inr ⟨t1, r1, k1, w1, e2.trans e1⟩
      · rw [e1, Function.update_self] at k2
        cases k2
        refine Or.inr ⟨t1, r2, k1, fun r hr => (w2 r hr).trans (w1 r hr), ?_⟩
        rw [e2, e1, Function.update_idem]
        rfl

theorem asUser_setReg_xfE {σ : State Unit} {t : ObjRef} {r : Register} {v : Word} {x : Unit × State Unit}
    (hr : r ∈ yieldRegs) (h : x ∈ ((asUser t (setRegister r v) : SMonad Unit Unit) σ).1) : XfE t σ x.2 := by
  obtain ⟨tc, uc', hk, hm, hK, hS⟩ := asUser_memX h
  have e : (x.1, uc') = ((), (⟨tc.tcbArch.tcbContext.userFpuState,
      Function.update tc.tcbArch.tcbContext.userRegs r v⟩ : UserContext)) := hm
  refine ⟨hS, Or.inr ⟨tc, Function.update tc.tcbArch.tcbContext.userRegs r v, hk,
    fun q hq => Function.update_of_ne (fun c : q = r => hq (c ▸ hr)) _ _, ?_⟩⟩
  rw [hK, (Prod.mk.inj e).2]
  rfl

theorem setMrs_xfE {σ : State Unit} {t : ObjRef} {buf : Option ObjRef} {msgs : List Message}
    (hl : msgs.length ≤ 1) {x : LengthType × State Unit}
    (h : x ∈ ((setMrs t buf msgs : SMonad Unit LengthType) σ).1) : XfE t σ x.2 := by
  unfold setMrs at h
  obtain ⟨⟨tcb, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := (inferInstance : IsRO (NonDet.getsThe (getTcb (Z := Unit) t))).ro σ _ h1
  have hk : getTcb t σ = some tcb := by
    unfold NonDet.getsThe at h1
    cases hg : getTcb (Z := Unit) t σ with
    | none => simp [hg, NonDet.assertOpt, NonDet.fail] at h1
    | some a =>
      simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
      rw [h1.1]
  subst s1
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h4⟩ := bind_mem h3
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨⟨u, s4⟩, hy4, h5⟩ := bind_mem h4
  obtain ⟨old, _, e4⟩ := setObject_memC hy4
  have e4' := (Prod.mk.inj e4).2
  have X1 : XfE t σ s4 := by
    rw [e4']
    refine ⟨rfl, Or.inr ⟨tcb, _, getTcb_eq.mp hk, fun q hq => if_neg fun c => hq ?_, rfl⟩⟩
    have c1 : q ∈ msg_registers.take 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with n | n <;> rw [n] at c
      · simp at c
      · exact c
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ c1)
  refine X1.trans ?_
  obtain ⟨y5, hy5, h6⟩ := bind_mem h5
  have e5 := pure_mem hy5
  subst e5
  have hrem : msgs.drop msg_registers.length = [] := List.drop_eq_nil_of_le (le_trans hl (by decide))
  cases buf with
  | none => rw [pure_mem h6]; exact XfE.refl _ _
  | some b =>
    obtain ⟨y7, hy7, h8⟩ := bind_mem h6
    have e7 : y7.2 = s4 := by
      rw [hrem] at hy7
      cases hl' : (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1))) with
      | nil => rw [hl'] at hy7; unfold NonDet.zipWithMx at hy7; rw [show y7 = ((), s4) from hy7]
      | cons a l => rw [hl'] at hy7; unfold NonDet.zipWithMx at hy7; rw [show y7 = ((), s4) from hy7]
    rw [pure_mem h8, e7]
    exact XfE.refl _ _

theorem replyFromKernel_xfE {σ : State Unit} {t : ObjRef} {label : Data} {words : List Data}
    (hl : words.length ≤ 1) {x : Unit × State Unit}
    (h : x ∈ ((replyFromKernel t (label, words) : SMonad Unit Unit) σ).1) : XfE t σ x.2 := by
  unfold replyFromKernel at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨⟨buf, s1⟩, hy2, h2⟩ := bind_mem h1
  have es1 : s1 = σ := (lookupIpcBuffer_ro (Z := Unit) true t).ro σ _ hy2
  subst es1
  obtain ⟨⟨u2, s2⟩, hy3, h3⟩ := bind_mem h2
  have X1 := asUser_setReg_xfE List.mem_cons_self hy3
  obtain ⟨⟨len, s3⟩, hy4, h4⟩ := bind_mem h3
  have X2 := setMrs_xfE hl hy4
  have X3 := asUser_setReg_xfE (List.mem_cons_of_mem _ List.mem_cons_self) (show x ∈ ((asUser t (setRegister msg_info_register _) : SMonad Unit Unit) s3).1 from h4)
  exact (X1.trans X2).trans X3

variable {L : Type} {aag : PASA L}

/-- `schedContextUpdateConsumed`: only the context's `scConsumed` changes. -/
theorem updConsumed_shape {cap : Ticks} {toUs : Ticks → Word64} {σ : State Unit} {sc : ObjRef} {x : Time × State Unit}
    (h : x ∈ ((schedContextUpdateConsumedWith cap toUs sc : SMonad Unit Time) σ).1) :
    ∃ y k v, σ.kheap sc = some (.schedContext y k) ∧
      x.2 = updHeap σ sc (.schedContext { y with scConsumed := v } k) := by
  unfold schedContextUpdateConsumedWith at h
  obtain ⟨⟨y, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨k, hk, e1⟩ := getSchedContext_mem h1
  have es : s1 = σ := e1
  rw [es] at h2
  obtain ⟨y2, hy2, h3⟩ := bind_mem h2
  have e2 := pure_mem hy2
  subst e2
  dsimp only at h3
  by_cases hc : cap ≤ y.scConsumed
  · rw [if_pos hc] at h3
    unfold setScObjRef at h3
    obtain ⟨⟨u, s3⟩, w1, w2⟩ := bind_mem h3
    obtain ⟨y', k', hk', e3⟩ := updateSchedContext_mem w1
    have hyy : y' = y := by
      rw [hk] at hk'
      exact (KernelObject.schedContext.inj (Option.some.inj hk')).1.symm
    subst hyy
    have e4 := pure_mem w2
    have e5 : x = (_, s3) := e4
    exact ⟨y', k', _, hk', by rw [e5]; exact (Prod.mk.inj e3).2⟩
  · rw [if_neg hc] at h3
    unfold setScObjRef at h3
    obtain ⟨⟨u, s3⟩, w1, w2⟩ := bind_mem h3
    obtain ⟨y', k', hk', e3⟩ := updateSchedContext_mem w1
    have hyy : y' = y := by
      rw [hk] at hk'
      exact (KernelObject.schedContext.inj (Option.some.inj hk')).1.symm
    subst hyy
    have e4 := pure_mem w2
    have e5 : x = (_, s3) := e4
    exact ⟨y', k', _, hk', by rw [e5]; exact (Prod.mk.inj e3).2⟩

theorem updHeap_via {a b : State Unit} (h : a = { b with kheap := a.kheap }) (p : ObjRef) (ko : KernelObject) :
    updHeap a p ko = { b with kheap := (updHeap a p ko).kheap } := by
  have h' : updHeap a p ko = updHeap { b with kheap := a.kheap } p ko := congrArg (fun s => updHeap s p ko) h
  rw [h']

/-- One object written, with the state otherwise the same (`σ'` is `σ` with a new heap). -/
theorem Integrity.of_kheapUpd {σ σ' : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (ho : ∀ a, old ≠ .archObj a) (hn : ∀ a, new ≠ .archObj a) (hfpu : ∀ hw, finObjFpu hw old = finObjFpu hw new)
    (hobj : IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some old) (some new))
    (hσ : σ' = { σ with kheap := σ'.kheap }) (hK : σ'.kheap = Function.update σ.kheap p (some new)) :
    Integrity aag σ σ' := by
  have : σ' = updHeap σ p new := by rw [hσ, hK]
  rw [this]
  exact Integrity.of_finObj hold ho hn hfpu hobj

/-- **`completeYieldTo t`** for a context `sc` with `schedBind` to the subject and to the yielder `t`, and `t.tcbYieldTo =
sc` (the yield link): the context's consumed time is read out and its yield link cleared (`scCharge` /  `scSubjectBound`),
the yielder's registers get the consumed time and its yield link is dropped, one net `tcbCompleteYieldTo` step. -/
theorem sc_clear_eq (y : SchedContext) (h : y.scYieldFrom = none) : ({ y with scYieldFrom := none } : SchedContext) = y := by
  cases y; simp_all

theorem sc_charge_id (y : SchedContext) (h : y.scYieldFrom = none) :
    ({ y with scRefills := y.scRefills, scConsumed := y.scConsumed, scRefillMax := y.scRefillMax } : SchedContext) =
      { y with scYieldFrom := none } := by
  cases y; simp_all

/-- The net heap effect of a completed yield-to: one scheduling context rewritten in place, and the yielder's registers and
yield link (the TCB keeps everything else), the architecture state untouched. -/
def YieldStep (σ σ' : State Unit) : Prop :=
  σ'.archState = σ.archState ∧ ∃ t tc sc y y' k tc', σ.kheap t = some (.tcb tc) ∧ σ.kheap sc = some (.schedContext y k) ∧
    σ'.kheap = Function.update (Function.update σ.kheap sc (some (.schedContext y' k))) t (some (.tcb tc')) ∧
    tc' = { tc with tcbArch := tc'.tcbArch, tcbYieldTo := none }

theorem completeYieldToWith_fin (cap : Ticks) (toUs : Ticks → Word64) (hm : aag.mayEditReadyQueues)
    {σ : State Unit} {t sc : ObjRef} {x : Unit × State Unit}
    (hp : PasRefined aag σ)
    (hA : ((aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy ∧
        (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy) ∨
      aag.mayActivate)
    (hw : aag.objAbs sc = aag.subject ∨ aag.mayEditReadyQueues)
    (hY : ∀ tc, σ.kheap t = some (.tcb tc) → tc.tcbYieldTo = some sc)
    (h : x ∈ ((completeYieldToWith cap toUs t : SMonad Unit Unit) σ).1) :
    (Integrity aag σ x.2 ∧ PasRefined aag x.2) ∧
      (∀ q u, x.2.kheap q = some (.tcb u) → ∃ u0, σ.kheap q = some (.tcb u0) ∧ u.tcbState = u0.tcbState) ∧
      (x.2.curThread = σ.curThread ∧ YieldStep σ x.2) := by
  unfold completeYieldToWith getTcbObjRef at h
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := threadGet_memF h1
  have es : s1 = σ := (Prod.mk.inj e).2
  have eo : o = tc.tcbYieldTo := (Prod.mk.inj e).1
  have hy : tc.tcbYieldTo = some sc := hY tc htc
  rw [es, eo, hy] at h2
  obtain ⟨⟨u1, s2⟩, w1, w2⟩ := bind_mem h2
  obtain ⟨⟨c, sa⟩, wa, wb⟩ := bind_mem w1
  obtain ⟨y, k, v, hk, hsa⟩ := updConsumed_shape wa
  have hsa' : sa = updHeap σ sc (.schedContext { y with scConsumed := v } k) := hsa
  have hts : t ≠ sc := by
    rintro rfl
    rw [hk] at htc
    cases htc
  have hsat : sa.kheap t = some (.tcb tc) := by rw [hsa', upd_ne hts]; exact htc
  have hsasc : sa.kheap sc = some (.schedContext { y with scConsumed := v } k) := by rw [hsa']; exact upd_eq
  have X := replyFromKernel_xfE (t := t) (label := 0) (words := wordsFromTime c)
    (by unfold wordsFromTime; simp) wb
  obtain ⟨R, hR, hK2⟩ : ∃ R, RegsKeep yieldRegs tc.tcbArch.tcbContext.userRegs R ∧ s2.kheap = Function.update sa.kheap t
      (some (.tcb { tc with tcbArch := setRegs tc.tcbArch R })) := by
    rcases X.2 with e1 | ⟨tc', R, hk', w, e1⟩
    · refine ⟨tc.tcbArch.tcbContext.userRegs, fun _ _ => rfl, ?_⟩
      funext q
      by_cases hq : q = t
      · rw [hq, e1, Function.update_self, hsat]
        rfl
      · rw [e1, Function.update_of_ne hq]
    · have : tc' = tc := by
        rw [hsat] at hk'
        exact (KernelObject.tcb.inj (Option.some.inj hk')).symm
      subst this
      exact ⟨R, w, e1⟩
  unfold Fl4SpecA64.schedContextCancelYieldTo getTcbObjRef setScObjRef setTcbObjRef at w2
  obtain ⟨⟨o2, s3⟩, g1, g2⟩ := bind_mem w2
  obtain ⟨tc2, htc2, e2⟩ := threadGet_memF g1
  have es3 : s3 = s2 := (Prod.mk.inj e2).2
  have eo2 : o2 = tc2.tcbYieldTo := (Prod.mk.inj e2).1
  have htc2' : tc2 = { tc with tcbArch := setRegs tc.tcbArch R } := by
    rw [hK2, Function.update_self] at htc2
    exact (KernelObject.tcb.inj (Option.some.inj htc2)).symm
  have hy2 : tc2.tcbYieldTo = some sc := by rw [htc2']; exact hy
  rw [es3, eo2, hy2] at g2
  obtain ⟨⟨u3, s4⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨y3, k3, hk3, e3⟩ := updateSchedContext_mem g3
  have hsc2 : s2.kheap sc = some (.schedContext { y with scConsumed := v } k) := by
    rw [hK2, Function.update_of_ne hts.symm]; exact hsasc
  have hyy : y3 = { y with scConsumed := v } ∧ k3 = k := by
    rw [hsc2] at hk3
    have := KernelObject.schedContext.inj (Option.some.inj hk3)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨hy3, hk3'⟩ := hyy
  subst hy3
  subst k3
  have e3' : s4 = updHeap s2 sc (.schedContext (scYieldFromUpdate (fun _ => none) { y with scConsumed := v }) k) :=
    (Prod.mk.inj e3).2
  obtain ⟨tc4, htc4, e4⟩ := threadSet_memF g4
  have htc4' : tc4 = tc2 := by
    rw [e3', upd_ne hts, hK2, Function.update_self] at htc4
    rw [htc2']
    exact (KernelObject.tcb.inj (Option.some.inj htc4)).symm
  subst htc4'
  have e4' : x.2 = updHeap s4 t (.tcb (tcbYieldToUpdate (fun _ => none) tc4)) := (Prod.mk.inj e4).2
  -- the states
  let yA : SchedContext := { y with scConsumed := v }
  let tcN : Tcb := { tc with tcbArch := setRegs tc.tcbArch R, tcbYieldTo := none }
  let σe : State Unit := updHeap sa sc (.schedContext { yA with scYieldFrom := none } k)
  have hσ2 : s2 = { sa with kheap := s2.kheap } := X.1
  have hσ4 : s4 = { sa with kheap := s4.kheap } := by
    rw [e3']; exact updHeap_via hσ2 _ _
  have hσx : x.2 = { sa with kheap := x.2.kheap } := by
    rw [e4']; exact updHeap_via hσ4 _ _
  have htcN : tcbYieldToUpdate (fun _ => none) tc4 = tcN := by
    rw [htc2']; try rfl
  have hKx : x.2.kheap = Function.update σe.kheap t (some (.tcb tcN)) := by
    have K4 : s4.kheap = Function.update s2.kheap sc
        (some (.schedContext { yA with scYieldFrom := none } k)) := by rw [e3']; rfl
    have Kx : x.2.kheap = Function.update s4.kheap t
        (some (.tcb (tcbYieldToUpdate (fun _ => none) tc4))) := by rw [e4']; try rfl
    have hσek : σe.kheap = Function.update sa.kheap sc
        (some (.schedContext { yA with scYieldFrom := none } k)) := rfl
    rw [Kx, K4, hK2, hσek]
    funext q
    by_cases hq : q = t
    · rw [hq]; simp [htcN]
    · by_cases hq2 : q = sc
      · rw [hq2]
        first
          | simp only [Function.update_self, Function.update_of_ne hts.symm]
          | simp [hts, hts.symm]
          | rfl
      · simp [hq, hq2]
  -- stage 1: the consumed time
  have I1 : Integrity aag σ sa := by
    rw [hsa']
    refine Integrity.of_scUpd σ sc y _ k hk ?_
    rcases hw with ho | hm'
    · exact IntegrityAtomic.lrefl _ _ (by rw [ho]; rfl)
    · exact IntegrityAtomic.scCharge y k y.scRefills v y.scRefillMax hm'
  have P1 : PasRefined aag sa := by
    rw [hsa']
    exact hp.of_scPol hk (Or.inl rfl) (fun r h => h) (Or.inl rfl)
  -- stage 2: the context's yield link
  have I2 : Integrity aag sa σe :=
    Integrity.of_scUpd sa sc yA _ k hsasc
      (by
        rcases hA with ⟨hbs, -⟩ | hact
        · exact IntegrityAtomic.scSubjectBound yA k yA.scTcb none yA.scReplies aag.subject rfl hbs (Or.inr rfl)
        · by_cases hf : yA.scYieldFrom = none
          · rw [← sc_charge_id yA hf]
            exact IntegrityAtomic.scCharge yA k yA.scRefills yA.scConsumed yA.scRefillMax hm
          · exact IntegrityAtomic.scYieldClear yA k hact hf)
  have P2 : PasRefined aag σe := P1.of_scPol hsasc (Or.inl rfl) (fun r h => h) (Or.inr rfl)
  -- stage 3: the yielder, one net step
  have hσe : σe.kheap t = some (.tcb tc) := by
    show (updHeap sa sc _).kheap t = _
    rw [upd_ne hts]; exact hsat
  have hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs t) (some (.tcb tc)) (some (.tcb tcN)) :=
    by
      rcases hA with ⟨hbs, hbt⟩ | hact
      · exact IntegrityAtomic.tcbCompleteYieldTo tc R (aag.objAbs sc) (by simp [hy]) ⟨aag.subject, rfl, hbs⟩ hbt hR
      · exact IntegrityAtomic.tcbCompleteYieldToAct tc R hact (by simp [hy]) hR
  have I3 : Integrity aag σe x.2 :=
    Integrity.of_kheapUpd (new := .tcb tcN) hσe (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single hat) hσx hKx
  have P3 : PasRefined aag x.2 := by
    have : x.2 = updHeap σe t (.tcb tcN) := by
      rw [hσx, hKx]
    rw [this]
    exact P2.of_shrink hσe (new := .tcb tcN)
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have hTS : ∀ q u, x.2.kheap q = some (.tcb u) → ∃ u0, σ.kheap q = some (.tcb u0) ∧ u.tcbState = u0.tcbState := by
    intro q u hq
    rw [hKx] at hq
    by_cases hqt : q = t
    · subst hqt
      rw [Function.update_self] at hq
      have := KernelObject.tcb.inj (Option.some.inj hq)
      subst this
      exact ⟨tc, htc, rfl⟩
    · have hσek : σe.kheap = Function.update sa.kheap sc (some (.schedContext { yA with scYieldFrom := none } k)) := rfl
      have hsk : sa.kheap = Function.update σ.kheap sc (some (.schedContext yA k)) := by rw [hsa']
      rw [Function.update_of_ne hqt, hσek] at hq
      by_cases hqs : q = sc
      · subst hqs; rw [Function.update_self] at hq; cases hq
      · rw [Function.update_of_ne hqs, hsk, Function.update_of_ne hqs] at hq
        exact ⟨u, hq, rfl⟩
  have hct : x.2.curThread = σ.curThread := by
    calc x.2.curThread = sa.curThread := by rw [hσx]
      _ = σ.curThread := by rw [hsa']; try rfl
  refine ⟨⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩, hTS, hct, ?_, t, tc, sc, y, { yA with scYieldFrom := none }, k,
    tcN, htc, hk, ?_, rfl⟩
  · rw [hσx, hsa']
  · have hσek : σe.kheap = Function.update sa.kheap sc (some (.schedContext { yA with scYieldFrom := none } k)) := rfl
    have hsk : sa.kheap = Function.update σ.kheap sc (some (.schedContext yA k)) := by rw [hsa']
    rw [hKx, hσek, hsk, Function.update_idem]

/-- **`completeYieldTo t`** (l4v constants), authorised by the two `schedBind` edges. -/
theorem completeYieldTo_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {t sc : ObjRef} {x : Unit × State Unit}
    (hp : PasRefined aag σ) (hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (hbt : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (hw : aag.objAbs sc = aag.subject ∨ aag.mayEditReadyQueues)
    (hY : ∀ tc, σ.kheap t = some (.tcb tc) → tc.tcbYieldTo = some sc)
    (h : x ∈ ((completeYieldTo t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  rw [← completeYieldToWith_eq_l4v] at h
  exact (completeYieldToWith_fin maxTicksToUs ticksToUs hm hp (Or.inl ⟨hbs, hbt⟩) hw hY h).1

end

end Fl4ProofsA64.P4
