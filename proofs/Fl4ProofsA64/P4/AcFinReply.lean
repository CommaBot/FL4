/-
P4 (DESIGN.md §9), S2f, AArch64: **single-write steps of the reply path** (`replyUnlinkSc`, `replyUnlinkTcb`, `replyRemove`):
the write of one Reply object's links and of one scheduling context's reply stack, each as one atomic S0 step.
Authority (S0 delta 2 rows 5, G3, G8 and delta 4): the Reply `r` is in the stack of `sc` (policy edge `scReply`), and the
subject holds `schedBind` from `sc`.
-/
import Fl4ProofsA64.P4.AcFinSc
import Fl4ProofsA64.P4.AcFinIpc
import Fl4ProofsA64.P4.AcScLink
import Fl4ProofsA64.P4.AcScInv
import Fl4ProofsA64.P4.AcWake4

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A Reply object's `replySc` link set to `none` or to `sc`, by a subject with `schedBind` from `sc` to itself and to
the Reply's label (`replySetSc`). -/
theorem replySc_write {σ : State Z} {r sc : ObjRef} {rep : Reply} {v : Option ObjRef} (hp : PasRefined aag σ)
    (hk : σ.kheap r = some (.reply rep)) (hv : v = some sc ∨ v = none)
    (h1 : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h2 : (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy) :
    Integrity aag σ (updHeap σ r (.reply { rep with replySc := v })) ∧
      PasRefined aag (updHeap σ r (.reply { rep with replySc := v })) :=
  ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.replySetSc rep sc v aag.subject rfl h1 h2 hv)),
    hp.of_shrink hk (new := .reply { rep with replySc := v }) (Or.inl rfl)⟩

/-- A Reply object's thread link dropped, by a subject that owns the thread or may `reply` to it (`replyDrop`; the
`replySc` link goes with it). -/
theorem replyDrop_write {σ : State Z} {r t : ObjRef} {rep : Reply} (hp : PasRefined aag σ)
    (hk : σ.kheap r = some (.reply rep)) (ht : rep.replyTcb = some t)
    (ha : aag.objAbs t = aag.subject ∨ (aag.subject, Auth.reply, aag.objAbs t) ∈ aag.policy) :
    Integrity aag σ (updHeap σ r (.reply { replyTcb := none, replySc := none })) ∧
      PasRefined aag (updHeap σ r (.reply { replyTcb := none, replySc := none })) := by
  refine ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl)
      (Relation.ReflTransGen.single (.replyDrop rep t ht ?_)), hp.of_shrink hk (new := .reply _) (Or.inr rfl)⟩
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨aag.subject, rfl, h⟩

/-! ## `PIK`: `Integrity`, `PasRefined` and every thread's state kept -/

/-- `m` keeps `Integrity`, `PasRefined` and every thread's state. -/
def PIK (aag : PASA L) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ, PasRefined aag σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ tcbStates x.2 = tcbStates σ

theorem PIK.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : PIK aag m) (h2 : ∀ a, PIK aag (f a)) :
    PIK aag (m >>= f) := by
  intro σ hp x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨i1, p1, t1⟩ := h1 σ hp y hy
  obtain ⟨i2, p2, t2⟩ := h2 y.1 y.2 p1 x hx'
  exact ⟨Integrity.trans i1 i2, p2, t2.trans t1⟩

/-- A read whose result carries a fact `E` (a policy fact, derived from `PasRefined` at the read). -/
theorem PIK.bind_read {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} {E : α → Prop} (h1 : PIK aag m)
    (hE : ∀ σ, PasRefined aag σ → ∀ y ∈ (m σ).1, E y.1) (h2 : ∀ a, E a → PIK aag (f a)) : PIK aag (m >>= f) := by
  intro σ hp x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨i1, p1, t1⟩ := h1 σ hp y hy
  obtain ⟨i2, p2, t2⟩ := h2 y.1 (hE σ hp y hy) y.2 p1 x hx'
  exact ⟨Integrity.trans i1 i2, p2, t2.trans t1⟩

theorem PIK.pure {α : Type} (a : α) : PIK aag (Pure.pure a : SMonad Z α) := by
  intro σ hp x hx
  rw [pure_mem hx]
  exact ⟨Integrity.refl _ _, hp, rfl⟩

theorem PIK.ro {α : Type} {m : SMonad Z α} (h : ∀ s y, y ∈ (m s).1 → y.2 = s) : PIK aag m := by
  intro s hp y hy
  rw [h s y hy]
  exact ⟨Integrity.refl _ _, hp, rfl⟩

theorem PIK.assert (P : Prop) : PIK aag (NonDet.assert P : SMonad Z Unit) :=
  PIK.ro fun s y hy => by obtain ⟨-, e⟩ := hy; rw [e]

theorem PIK.when (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : c → PIK aag m) : PIK aag (NonDet.when c m) := by
  unfold NonDet.when
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact PIK.pure _

theorem PIK.ite {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : c → PIK aag m1)
    (h2 : ¬ c → PIK aag m2) : PIK aag (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem PIK.assertOpt {α : Type} (o : Option α) : PIK aag (NonDet.assertOpt o : SMonad Z α) := by
  cases o with
  | none => intro σ hp x hx; simp [NonDet.assertOpt, NonDet.fail] at hx
  | some a => exact PIK.pure a

theorem PIK.ofSched {m : SMonad Z Unit} (hm : SchedLeaf aag m) : PIK aag m := fun σ hp x hx =>
  let ⟨I, P, t, _⟩ := hm σ hp x hx
  ⟨I, P, t⟩

theorem tcbStates_upd_nonTcb {σ : State Z} {p : ObjRef} {ko0 ko : KernelObject} (h0 : σ.kheap p = some ko0)
    (h0n : ∀ t, ko0 ≠ .tcb t) (hn : ∀ t, ko ≠ .tcb t) : tcbStates (updHeap σ p ko) = tcbStates σ := by
  funext q
  unfold tcbStates tcbOf
  by_cases hq : q = p
  · subst hq
    have : (updHeap σ q ko).kheap q = some ko := by simp [updHeap]
    rw [this, h0]
    cases ko <;> cases ko0 <;> simp_all
  · simp [updHeap, Function.update_of_ne hq]

theorem tcbStates_upd_tcb {σ : State Z} {p : ObjRef} {t0 t : Tcb} (h0 : σ.kheap p = some (.tcb t0))
    (hs : t.tcbState = t0.tcbState) : tcbStates (updHeap σ p (.tcb t)) = tcbStates σ := by
  funext q
  unfold tcbStates tcbOf
  by_cases hq : q = p
  · subst hq
    simp [updHeap, h0, hs]
  · simp [updHeap, Function.update_of_ne hq]

section Leaves

/-- `setReplyObjRef replyScUpdate`: the Reply object's `replySc` set to `none` or to `sc` (`replySetSc`). -/
theorem setReplySc_pik {sc r' : ObjRef} {v : Option ObjRef} (hv : v = some sc ∨ v = none)
    (h1 : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h2 : (aag.objAbs sc, Auth.schedBind, aag.objAbs r') ∈ aag.policy) :
    PIK aag (setReplyObjRef replyScUpdate r' v : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s1⟩, hz, hs⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es hs
  subst es
  obtain ⟨_, -, e⟩ := setReply_finMem hs
  rw [e]
  obtain ⟨I, P⟩ := replySc_write hp hk hv h1 h2
  exact ⟨I, P, tcbStates_upd_nonTcb hk (fun _ => by simp) (fun _ => by simp)⟩

/-- `setReplyObjRef replyTcbUpdate r none` of the subject's own Reply object. -/
theorem setReplyTcbNone_pik {r : ObjRef} (hown : aag.objAbs r = aag.subject) :
    PIK aag (setReplyObjRef replyTcbUpdate r none : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s1⟩, hz, hs⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es hs
  subst es
  obtain ⟨_, -, e⟩ := setReply_finMem hs
  rw [e]
  exact ⟨Integrity.of_ownedUpd _ r _ hown,
    hp.of_shrink hk (new := .reply (replyTcbUpdate (fun _ => none) rep)) (Or.inr rfl),
    tcbStates_upd_nonTcb hk (fun _ => by simp) (fun _ => by simp)⟩

/-- An update of a context whose label has `schedBind` to the subject: its thread link, reply stack and yield link
(`scSubjectBound`); a new thread link needs its `schedBind` edge, a new stack member too. -/
theorem updateSc_bound_pik {sc : ObjRef} {f : SchedContext → SchedContext}
    (hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (hg : ∀ s, ∃ t' rs y', f s = { s with scTcb := t', scReplies := rs, scYieldFrom := y' } ∧
      (y' = s.scYieldFrom ∨ y' = none))
    (hT : ∀ s t, (f s).scTcb = some t → s.scTcb = some t ∨ (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (hR : ∀ s, ∀ r ∈ (f s).scReplies, r ∈ s.scReplies ∨ (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy) :
    PIK aag (updateSchedContext sc f : SMonad Z Unit) := by
  intro σ hp x hx
  obtain ⟨s, n, hk, rfl⟩ := updateSchedContext_mem hx
  obtain ⟨t', rs, y', hf, hy⟩ := hg s
  have hyy : ∀ t, (f s).scYieldFrom = some t → s.scYieldFrom = some t ∨
      (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy := by
    intro t ht
    rw [hf] at ht
    rcases hy with e | e
    · exact Or.inl (e ▸ ht)
    · rw [e] at ht; cases ht
  refine ⟨Integrity.of_scUpd σ sc s _ n hk ?_, hp.of_scLink hk (hT s) (hR s) hyy,
    tcbStates_upd_nonTcb hk (fun _ => by simp) (fun _ => by simp)⟩
  rw [hf]
  exact IntegrityAtomic.scSubjectBound s n t' y' rs aag.subject rfl hbs hy

/-- `setTcbObjRef tcbSchedContextUpdate t (some sc)` (S0 delta 4b: the caller-side donate). -/
theorem setTcbScSome_pik {sc t : ObjRef} (h1 : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h2 : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy) :
    PIK aag (setTcbObjRef tcbSchedContextUpdate t (some sc) : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setTcbObjRef at hx
  obtain ⟨tc, htc, e⟩ := threadSet_memF hx
  rw [e]
  refine ⟨Integrity.of_finObj htc (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
    (.tcbSc tc (some sc) (Or.inr ⟨sc, rfl, ⟨aag.subject, rfl, h1⟩, h2⟩))),
    hp.of_tcbScSet htc ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_, Or.inl rfl⟩,
    tcbStates_upd_tcb htc rfl⟩
  exact Or.inr (Or.inr ⟨sc, rfl, h2⟩)

/-- `setTcbObjRef tcbSchedContextUpdate t none` (S0 delta 4c: `tcbScReclaim`). -/
theorem setTcbScNone_pik {sc t : ObjRef} (h1 : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (h2 : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy) :
    PIK aag (setTcbObjRef tcbSchedContextUpdate t none : SMonad Z Unit) := by
  intro σ hp x hx
  unfold setTcbObjRef at hx
  obtain ⟨tc, htc, e⟩ := threadSet_memF hx
  rw [e]
  exact ⟨Integrity.of_finObj htc (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
    (.tcbScReclaim tc (aag.objAbs sc) ⟨aag.subject, rfl, h1⟩ h2)),
    hp.of_shrink htc (new := .tcb (tcbSchedContextUpdate (fun _ => none) tc))
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩,
    tcbStates_upd_tcb htc rfl⟩

end Leaves

section Chain

theorem PIK.gets {α : Type} (f : State Z → α) : PIK aag (NonDet.gets f : SMonad Z α) :=
  PIK.ro fun s y hy => by have e : y = (f s, s) := hy; rw [e]

/-- `liftM scReplies (getSchedContext sc)`: the stack read at a context. -/
theorem getScReplies_mem {σ : State Z} {sc : ObjRef} {y : List ObjRef × State Z}
    (h : y ∈ ((NonDet.liftM SchedContext.scReplies (getSchedContext sc) : SMonad Z (List ObjRef)) σ).1) :
    ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ y = (s.scReplies, σ) := by
  unfold NonDet.liftM at h
  obtain ⟨y1, hy1, h1b⟩ := h
  obtain ⟨n, hk, e'⟩ := getSchedContext_mem hy1
  have e1 : y = (SchedContext.scReplies y1.1, y1.2) := h1b
  refine ⟨y1.1, n, hk, ?_⟩
  rw [e1, e']

theorem assertOpt_spec {α : Type} {o : Option α} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((NonDet.assertOpt o : SMonad Z α) σ).1) : o = some y.1 ∧ y.2 = σ := by
  cases o with
  | none => simp [NonDet.assertOpt, NonDet.fail] at h
  | some a =>
    have e : y = (a, σ) := h
    rw [e]; exact ⟨rfl, rfl⟩

/-- **`replyUnlinkSc`** of the subject's Reply `r` from a context `sc` with `schedBind` to the subject. -/
theorem replyUnlinkSc_pik {sc r : ObjRef} (hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (hown : aag.objAbs r = aag.subject) : PIK aag (replyUnlinkSc sc r : SMonad Z Unit) := by
  have hbr : (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy := by rw [hown]; exact hbs
  unfold replyUnlinkSc
  refine PIK.bind_read (E := fun rs => ∀ q ∈ rs, (aag.objAbs sc, Auth.schedBind, aag.objAbs q) ∈ aag.policy)
    (PIK.ro fun s y hy => by obtain ⟨s', n, -, e⟩ := getScReplies_mem hy; rw [e])
    (fun σ hp y hy q hq => ?_) fun rs hE => ?_
  · obtain ⟨s', n, hk, e⟩ := getScReplies_mem hy
    subst e
    exact hp.objs _ _ _ (.scReply sc q ⟨s', n, hk, hq⟩)
  refine PIK.bind (PIK.ro fun s y hy => (getReply_finMem hy).2) fun reply => ?_
  refine PIK.ite _ (fun hhead => ?_) (fun hhead => ?_)
  · refine PIK.bind (PIK.assert _) fun _ => PIK.bind
      (updateSc_bound_pik (f := scRepliesUpdate List.tail) hbs
        (fun s => ⟨s.scTcb, s.scReplies.tail, s.scYieldFrom, by cases s; rfl, Or.inl rfl⟩)
        (fun s t h => Or.inl h) (fun s q hq => Or.inl (List.mem_of_mem_tail hq))) fun _ => ?_
    cases htl : rs.tail with
    | nil => exact setReplySc_pik (Or.inr rfl) hbs hbr
    | cons r' rest =>
      exact PIK.bind (setReplySc_pik (Or.inl rfl) hbs (hE r' (List.mem_of_mem_tail (by rw [htl]; simp))))
        fun _ => setReplySc_pik (Or.inr rfl) hbs hbr
  · refine PIK.bind (PIK.assert _) fun _ =>
      updateSc_bound_pik (f := scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r))) hbs
        (fun s => ⟨s.scTcb, s.scReplies.takeWhile fun r' => decide (r' ≠ r), s.scYieldFrom, by cases s; rfl, Or.inl rfl⟩)
        (fun s t h => Or.inl h) (fun s q hq => Or.inl ((List.takeWhile_prefix _).subset hq))

theorem testReschedule_pik (hm : aag.mayEditReadyQueues) (t : ObjRef) : PIK aag (testReschedule t : SMonad Z Unit) := by
  unfold testReschedule
  exact PIK.bind (PIK.gets _) fun _ => PIK.bind (PIK.gets _) fun _ => PIK.bind (PIK.pure _) fun _ =>
    PIK.when _ fun _ => PIK.ofSched (schedLeaf_of_fc hm _)

/-- **`schedContextDonate`** of a context with `schedBind` to the subject and to the receiving thread. -/
theorem schedContextDonate_pik (hm : aag.mayEditReadyQueues) {sc tp : ObjRef}
    (hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy)
    (hbp : (aag.objAbs sc, Auth.schedBind, aag.objAbs tp) ∈ aag.policy) :
    PIK aag (schedContextDonate sc tp : SMonad Z Unit) := by
  have htp : ∀ (s : SchedContext) (t : ObjRef), (scTcbUpdate (fun _ => some tp) s).scTcb = some t →
      (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy := fun s t h => by
    have : tp = t := by simpa [scTcbUpdate] using h
    rw [← this]; exact hbp
  unfold schedContextDonate
  refine PIK.bind_read (E := fun o => ∀ f, o = some f → (aag.objAbs sc, Auth.schedBind, aag.objAbs f) ∈ aag.policy)
    (PIK.ro fun s y hy => by obtain ⟨s', n, -, e⟩ := getScObjRef_memC hy; rw [e])
    (fun σ hp y hy f hf => ?_) fun fromOpt hE => ?_
  · obtain ⟨s', n, hk, e⟩ := getScObjRef_memC hy
    subst e
    exact hp.objs _ _ _ (.scTcb sc f ⟨s', n, hk, hf⟩)
  refine PIK.bind (PIK.when _ fun _ => ?_) fun _ => PIK.bind
    (updateSc_bound_pik (f := scTcbUpdate (fun _ => some tp)) hbs
      (fun s => ⟨some tp, s.scReplies, s.scYieldFrom, by cases s; rfl, Or.inl rfl⟩)
      (fun s t h => Or.inr (htp s t h))
      (fun s q hq => Or.inl hq)) fun _ => setTcbScSome_pik hbs hbp
  refine PIK.bind_read (E := fun f => fromOpt = some f) (PIK.assertOpt _)
    (fun σ hp y hy => (assertOpt_spec hy).1) fun f hf => ?_
  exact PIK.bind (PIK.ofSched (schedLeaf_of_fc hm _)) fun _ => PIK.bind (PIK.ofSched (schedLeaf_of_fc hm _)) fun _ =>
    PIK.bind (setTcbScNone_pik hbs (hE f hf)) fun _ => testReschedule_pik hm f

theorem tcbReply_eta (t : Tcb) (h : t.tcbFault = none) :
    { t with
        tcbArch := setRegs t.tcbArch t.tcbArch.tcbContext.userRegs
        tcbState := ThreadState.inactive
        tcbFault := none
        tcbSchedContext := t.tcbSchedContext } = { t with tcbState := ThreadState.inactive } := by
  cases t
  simp_all [setRegs]

/-- **`replyUnlinkTcb`** of the subject's Reply `r`: the caller `tp` blocked on it ends `inactive`. A caller of another label
is stopped by `reply` authority (`tcbReply` / `tcbInactiveFault`); an owned thread by `lrefl`. -/
theorem replyUnlinkTcb_fin {σ : State Z} {tp r : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs r = aag.subject) (hrep : (aag.subject, Auth.reply, aag.objAbs tp) ∈ aag.policy)
    (hts : tcbStates σ tp = some (.blockedOnReply r) ∨ aag.objAbs tp = aag.subject)
    (h : x ∈ ((replyUnlinkTcb tp r : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold replyUnlinkTcb at h
  obtain ⟨⟨rep, s1⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es h1
  rw [es] at h1
  obtain ⟨z2, hz2, h2⟩ := bind_mem h1
  have ez2 : z2 = ((), σ) := hz2.2
  rw [ez2] at h2
  obtain ⟨z3, hz3, h3⟩ := bind_mem h2
  unfold getThreadState at hz3
  obtain ⟨tc3, htc3, ez3⟩ := threadGet_memF hz3
  rw [ez3] at h3
  obtain ⟨z4, hz4, h4⟩ := bind_mem h3
  have ez4 : z4 = ((), σ) := hz4.2
  rw [ez4] at h4
  obtain ⟨⟨u5, s5⟩, hz5, h5⟩ := bind_mem h4
  obtain ⟨I1, P1, T1⟩ := setReplyTcbNone_pik hown σ hp _ hz5
  dsimp only at h5
  obtain ⟨tc7, htc7, fr⟩ := setThreadState_out h5
  have hrest : Integrity aag s5 (updHeap s5 tp (.tcb { tc7 with tcbState := .inactive })) →
      PasRefined aag (updHeap s5 tp (.tcb { tc7 with tcbState := .inactive })) →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun I P =>
    ⟨Integrity.trans I1 (Integrity.trans I (Integrity.of_frame fr)), P.of_frameU fr⟩
  have hshr : PasRefined aag (updHeap s5 tp (.tcb { tc7 with tcbState := .inactive })) :=
    P1.of_shrink htc7 (new := .tcb { tc7 with tcbState := .inactive })
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h,
        fun _ _ _ h => by simp at h⟩
  by_cases hot : aag.objAbs tp = aag.subject
  · exact hrest (Integrity.of_ownedUpd _ tp _ hot) hshr
  · have hst : tc7.tcbState = .blockedOnReply r := by
      rcases hts with h' | h'
      · have e1 : tcbStates s5 tp = some tc7.tcbState := by simp [tcbStates, tcbOf, htc7]
        rw [T1, h'] at e1
        exact (Option.some.inj e1).symm
      · exact absurd h' hot
    have hdir : directReply aag {aag.subject} (aag.objAbs tp) tc7 :=
      ⟨Or.inl (by rw [hst]; trivial), ⟨aag.subject, rfl, hrep⟩⟩
    have hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs tp) (some (.tcb tc7))
        (some (.tcb { tc7 with tcbState := .inactive })) := by
      by_cases hf : tc7.tcbFault = none
      · have := IntegrityAtomic.tcbReply (aag := aag) (activate := aag.mayActivate) (subjects := {aag.subject})
          (l := aag.objAbs tp) tc7 tc7.tcbArch.tcbContext.userRegs .inactive tc7.tcbSchedContext
          (Or.inr (Or.inl rfl)) hdir (Or.inl rfl)
        rwa [tcbReply_eta tc7 hf] at this
      · exact IntegrityAtomic.tcbInactiveFault tc7 0 (Or.inr ⟨by rw [hst]; trivial, ⟨aag.subject, rfl, hrep⟩⟩) hf
    exact hrest (Integrity.of_finObj htc7 (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single hat)) hshr

/-- **`replyRemove`** of the subject's Reply `r`: pops its context's stack, returns the context to the caller `tp`, and
leaves `tp` inactive. -/
theorem replyRemove_fin (hm : aag.mayEditReadyQueues) {σ : State Z} {tp r : ObjRef} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs r = aag.subject)
    (hrep : (aag.subject, Auth.reply, aag.objAbs tp) ∈ aag.policy)
    (hts : tcbStates σ tp = some (.blockedOnReply r) ∨ aag.objAbs tp = aag.subject)
    (h : x ∈ ((replyRemove tp r : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold replyRemove at h
  obtain ⟨⟨rep, s1⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es h1
  rw [es] at h1
  obtain ⟨z2, hz2, h2⟩ := bind_mem h1
  have ez2 : z2 = ((), σ) := hz2.2
  rw [ez2] at h2
  obtain ⟨⟨scOpt, s3⟩, h3, h4⟩ := bind_mem h2
  have h3' : (scOpt, s3) = (scWithReply r σ, σ) := h3
  have escOpt : scOpt = scWithReply r σ := (Prod.mk.inj h3').1
  have es3 : s3 = σ := (Prod.mk.inj h3').2
  rw [es3] at h4
  cases scOpt with
  | none => exact replyUnlinkTcb_fin hp hown hrep hts h4
  | some sc =>
    have hw : scWithReply r σ = some sc := escOpt.symm
    have hin : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies := by
      have := partialInv_spec hw
      exact of_decide_eq_true this
    obtain ⟨s, n, hsc, hmem⟩ := hin
    have hbr : (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy :=
      hp.objs _ _ _ (.scReply sc r ⟨s, n, hsc, hmem⟩)
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by rw [hown] at hbr; exact hbr
    have hbp : (aag.objAbs sc, Auth.schedBind, aag.objAbs tp) ∈ aag.policy :=
      hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hrep hbs
    obtain ⟨⟨replies, s4⟩, a1, a2⟩ := bind_mem h4
    obtain ⟨s', n', hk', e'⟩ := getScReplies_mem a1
    have es4 : s4 = σ := (Prod.mk.inj e').2
    rw [es4] at a2
    obtain ⟨⟨callerSc, s5⟩, a3, a4⟩ := bind_mem a2
    obtain ⟨t5, -, e5⟩ := getTcbObjRef_mem a3
    have es5 : s5 = σ := (Prod.mk.inj e5).2
    rw [es5] at a4
    obtain ⟨⟨u6, s6⟩, a5, a6⟩ := bind_mem a4
    obtain ⟨I1, P1, T1⟩ := replyUnlinkSc_pik hbs hown σ hp _ a5
    obtain ⟨⟨u7, s7⟩, a7, a8⟩ := bind_mem a6
    obtain ⟨I2, P2, T2⟩ : Integrity aag s6 s7 ∧ PasRefined aag s7 ∧ tcbStates s7 = tcbStates s6 := by
      rcases when_mem a7 with a7' | e7
      · exact schedContextDonate_pik hm hbs hbp s6 P1 _ a7'
      · have : s7 = s6 := (Prod.mk.inj e7).2
        rw [this]; exact ⟨Integrity.refl _ _, P1, rfl⟩
    have hts' : tcbStates s7 tp = some (.blockedOnReply r) ∨ aag.objAbs tp = aag.subject := by
      rw [T2, T1]; exact hts
    obtain ⟨I3, P3⟩ := replyUnlinkTcb_fin P2 hown hrep hts' a8
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩

end Chain

section Cancel

/-- A write of a thread of the subject that keeps its state (`threadSet`, the fault clear of `cancelIpc`). -/
theorem threadSetOwned_pik {f : Tcb → Tcb} {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    (hf : ∀ x, TcbPolEq x (f x)) : PIK aag (threadSet f t : SMonad Z Unit) := by
  intro σ hp x hx
  obtain ⟨tc, hk, e⟩ := threadSet_memT hx
  rw [e]
  exact ⟨Integrity.of_ownedUpd σ t _ hown, hp.of_tcbPol hk (hf tc).sub, tcbStates_upd_tcb hk (hf tc).state⟩

/-- **`tcbEpDequeue`** under an endpoint right of the subject (`ep`). -/
theorem tcbEpDequeue_pik {t ep : ObjRef} {a : Auth} (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth))
    (hauth : (aag.subject, a, aag.objAbs ep) ∈ aag.policy) : PIK aag (tcbEpDequeue t ep : SMonad Z Unit) := by
  intro σ hp x hx
  unfold tcbEpDequeue at hx
  obtain ⟨⟨y, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getEndpoint_finMem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, -, e1⟩ := setEndpoint_finMem d5
  subst e1
  exact ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
      (.ep y _ a aag.subject ha rfl hauth)), hp.of_shrink hk (new := .endpoint _) True.intro,
    tcbStates_upd_nonTcb hk (fun _ => by simp) (fun _ => by simp)⟩

/-- `setThreadState t .inactive` of a thread of the subject. -/
theorem setInactive_owned_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((setThreadState t .inactive : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, htc, fr⟩ := setThreadState_out h
  exact ⟨Integrity.trans (Integrity.of_ownedUpd σ t _ hown) (Integrity.of_frame fr),
    (hp.of_shrink htc (new := .tcb { tc with tcbState := .inactive })
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h,
        fun _ _ _ h => by simp at h⟩).of_frameU fr⟩

/-- **`cancelIpc`** of a thread of the subject that is receiving with a Reply object reserved (the case the reply arm
reaches when its Reply is reserved by a receiver): the thread and the Reply object are the subject's (G2), the endpoint
write is under the thread's own `receive`. -/
theorem cancelIpcRecv_fin {σ : State Z} {tp ep r : ObjRef} {d : ReceiverPayload} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs tp = aag.subject) (hr : aag.objAbs r = aag.subject)
    (hrep : (aag.subject, Auth.reply, aag.objAbs tp) ∈ aag.policy)
    (hst : tcbStates σ tp = some (.blockedOnReceive ep (some r) d))
    (h : x ∈ ((cancelIpc tp : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelIpc at h
  obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem h
  unfold getThreadState at h1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF h1
  have es : st = tc.tcbState ∧ s1 = σ := ⟨(Prod.mk.inj e1).1, (Prod.mk.inj e1).2⟩
  rw [es.2] at h2
  have hs : tc.tcbState = .blockedOnReceive ep (some r) d := by
    have : tcbStates σ tp = some tc.tcbState := by simp [tcbStates, tcbOf, htc]
    rw [hst] at this
    exact (Option.some.inj this).symm
  rw [es.1, hs] at h2
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨I1, P1, T1⟩ := threadSetOwned_pik (f := fun tcb => { tcb with tcbFault := none }) hown
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) σ hp _ h3
  dsimp only at h4
  -- blockedCancelIpc
  unfold blockedCancelIpc getBlockingObject at h4
  obtain ⟨⟨epp, s3⟩, h5, h6⟩ := bind_mem h4
  have e5 : epp = ep ∧ s3 = s2 := by
    have := assertOpt_spec h5
    simp only [epBlocked] at this
    exact ⟨(Option.some.inj this.1).symm, this.2⟩
  rw [e5.2] at h6
  rw [e5.1] at h6
  have hts2 : tcbStates s2 tp = some (.blockedOnReceive ep (some r) d) := by rw [T1]; exact hst
  have hauth : (aag.subject, Auth.receive, aag.objAbs ep) ∈ aag.policy := by
    have := hp.objs _ _ _ (.threadSt tp ep (.blockedOnReceive ep (some r) d) .receive hst (by simp [tcbStToAuth]))
    rwa [hown] at this
  obtain ⟨⟨u3, s4⟩, h7, h8⟩ := bind_mem h6
  obtain ⟨I2, P2, T2⟩ := tcbEpDequeue_pik (t := tp) (ep := ep) (a := .receive) (by simp) hauth s2 P1 _ h7
  obtain ⟨⟨u4, s5⟩, h9, h10⟩ := bind_mem h8
  have hts4 : tcbStates s4 tp = some (.blockedOnReceive ep (some r) d) := by rw [T2]; exact hts2
  obtain ⟨I3, P3⟩ := replyUnlinkTcb_fin (r := r) P2 hr hrep (Or.inr hown) h9
  obtain ⟨I4, P4⟩ := setInactive_owned_fin P3 hown h10
  exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 I4)), P4⟩

end Cancel

end

end Fl4ProofsA64.P4
