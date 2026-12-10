/-
P4 (DESIGN.md §9), S2c, AArch64: **scheduling-context updates** (row c9, `SchedControl`).

* `PasRefined.of_scPol`: an update of a scheduling context that keeps (or clears) `scTcb` keeps `PasRefined`
  (the only policy edge an SC carries is `schedBind` to its bound thread).
* `Integrity.of_scUpd`: one SC write at `p` that is an atomic integrity step at `p`'s label.
* `PIV.updateSc_owned`: a link-preserving `updateSchedContext` of a subject-owned SC (`lrefl`).
* `PIV.updateSc_charge`: a refill/consumed/`refillMax` `updateSchedContext` of *any* SC under `hmq`
  (`aag.mayEditReadyQueues`, S0 clause `scCharge`).
* `IV.whileLoop`: a `whileLoop` whose body is `PIV` is `PIV`.
No premises beyond `hmq` / `aag.objAbs p = aag.subject`.
-/
import Fl4Proofs.P4.AcTcbSched

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- **An SC update keeping (or clearing) the bound-thread link keeps `PasRefined`.** -/
theorem PasRefined.of_scPol {σ : State Z} (hp : PasRefined aag σ) {p : ObjRef} {s s' : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext s n)) (he : s'.scTcb = s.scTcb ∨ s'.scTcb = none)
    (hrp : ∀ r ∈ s'.scReplies, r ∈ s.scReplies := by intro r h; first | exact h | simp_all)
    (hy : s'.scYieldFrom = s.scYieldFrom ∨ s'.scYieldFrom = none := by first | exact Or.inl rfl | simp_all) :
    PasRefined aag (updHeap σ p (.schedContext s' n)) := by
  have hK : VsKeepA σ (updHeap σ p (.schedContext s' n)) := VsKeepA.of_update hk (by simp [IsVsObj]) (by simp [IsVsObj]) rfl rfl
  have hcaps : capsOfState (updHeap σ p (.schedContext s' n)) = capsOfState σ := by
    funext ptr
    rw [capsOfState_updHeap]
    by_cases h : ptr.1 = p
    · rw [if_pos h]
      unfold capsOfState
      rw [h, hk]
      rfl
    · rw [if_neg h]
  have hot : ∀ q ko, (∀ a b, ko ≠ .schedContext a b) → (updHeap σ p (.schedContext s' n)).kheap q = some ko →
      σ.kheap q = some ko := by
    intro q ko hko h
    by_cases hq : q = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      exact absurd h.symm (hko s' n)
    · simpa [updHeap, Function.update_of_ne hq] using h
  have vcBack : ∀ v w, vcpuAt (updHeap σ p (.schedContext s' n)) v = some w → vcpuAt σ v = some w := by
    intro v w h
    have h' : (updHeap σ p (.schedContext s' n)).kheap v = some (.archObj (.vcpu w)) := by
      unfold vcpuAt at h; split at h <;> simp_all
    simp [vcpuAt, hot v _ (fun _ _ h => by cases h) h']
  have htcb : ∀ q, tcbOf (updHeap σ p (.schedContext s' n)) q = tcbOf σ q := by
    intro q
    by_cases hq : q = p
    · subst hq; simp [tcbOf, updHeap, hk]
    · exact tcbOf_updHeap_ne σ _ hq
  have hts : tcbStates (updHeap σ p (.schedContext s' n)) = tcbStates σ := by
    funext q; simp [tcbStates, htcb]
  refine ⟨hp.wf, fun i => hp.irqMap i, fun q t h => ?_, fun x0 a y h => ?_, fun l a l' h => ?_, fun l a l' h => ?_,
    fun sl r rr h => hp.replyCapLabel sl r rr (by rwa [hcaps] at h),
    fun t x ep r pl h hst => hp.recvReplyLabel t x ep r pl (hot t _ (fun _ _ h => by cases h) h) hst,
    fun sl r rr h hg => hp.replyGrantLabel sl r rr (by rwa [hcaps] at h) hg,
    fun l a l' h => hp.io l a l' (by
      cases h with
      | port ptr f la o q h1 h2 h3 => exact .port ptr f la o q (by rwa [hcaps] at h1) h2 h3
      | ctl ptr q h1 => exact .ctl ptr q (by rwa [hcaps] at h1))⟩
  · exact hp.domMap q t (hot q _ (fun _ _ h => by cases h) h)
  · cases h with
    | caps ptr cap _ _ h1 h2 h3 => exact hp.objs _ _ _ (.caps ptr cap y a (by rwa [hcaps] at h1) h2 h3)
    | untyped ptr cap _ h1 h2 => exact hp.objs _ _ _ (.untyped ptr cap y (by rwa [hcaps] at h1) h2)
    | threadSt _ _ st _ h1 h2 => exact hp.objs _ _ _ (.threadSt x0 y st a (by rwa [hts] at h1) h2)
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      exact hp.objs _ _ _ (.bound x0 y a ⟨t', by rwa [htcb] at ht', hb⟩ h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefTcb x0 y ⟨vc, vcBack y vc hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu x0 y ⟨vc, vcBack x0 vc hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, n0, hs, ht⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rcases he with he | he
        · rw [he] at ht; exact hp.objs _ _ _ (.scTcb x0 y ⟨s, n, hk, ht⟩)
        · rw [he] at ht; simp at ht
      · exact hp.objs _ _ _ (.scTcb x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n0, hs, ht⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rcases hy with hy | hy
        · rw [hy] at ht; exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s, n, hk, ht⟩)
        · rw [hy] at ht; simp at ht
      · exact hp.objs _ _ _ (.scYieldFrom x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨x1, hx1, hv⟩ := h1
      exact hp.objs _ _ _ (.tcbSc y x0 ⟨x1, by rwa [htcb] at hx1, hv⟩)
    | ntfnSc _ _ h1 =>
      obtain ⟨n0, hn, hv⟩ := h1
      exact hp.objs _ _ _ (.ntfnSc x0 y ⟨n0, hot x0 _ (fun _ _ h => by cases h) hn, hv⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, hot _ _ (fun _ _ h => by cases h) hkk, ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha, rep, hkk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyCapTcb ptr r y a ⟨r', by rwa [hcaps] at hcap, ha, rep,
        hot r _ (fun _ _ h => by cases h) hkk, ht⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
    | scReply _ _ h1 =>
      obtain ⟨s0, n0, hs, hr⟩ := h1
      by_cases hq : x0 = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact hp.objs _ _ _ (.scReply x0 y ⟨s, n, hk, hrp y hr⟩)
      · exact hp.objs _ _ _ (.scReply x0 y ⟨s0, n0, by simpa [updHeap, Function.update_of_ne hq] using hs, hr⟩)
  · apply hp.asids
    cases h with
    | asid ptr ac asid h1 h2 => exact .asid ptr ac asid (by rwa [hcaps] at h1) h2
    | pool asid pp h1 h2 => exact .pool asid pp h1 h2
    | lookup asid pp root h1 h2 => exact .lookup_of_keep hK h1 h2
  · apply hp.irqs
    cases h with
    | controlled ptr cap irq h1 h2 => exact .controlled ptr cap irq (by rwa [hcaps] at h1) h2

theorem Integrity.of_scUpd (σ : State Z) (p : ObjRef) (s s' : SchedContext) (n : Nat)
    (hk : σ.kheap p = some (.schedContext s n))
    (hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p) (some (.schedContext s n))
      (some (.schedContext s' n))) : Integrity aag σ (updHeap σ p (.schedContext s' n)) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      refine Relation.ReflTransGen.single ?_
      have hu : (updHeap σ x (.schedContext s' n)).kheap x = some (.schedContext s' n) := by simp [updHeap]
      rw [hu, hk]
      exact hat
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    refine ⟨fun h => absurd rfl h, fun hn pool hy => ?_⟩
    have hx : x ≠ p := by
      intro hx; subst hx; rw [hk] at hy; cases hy
    simp only [updHeap, Function.update_of_ne hx] at *
    exact ⟨⟨pool, hy⟩, fun pool' h hne => by
      rw [hy] at h
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
      exact absurd h hne⟩
  hyp x := fun _ v hv => by
    have hv' : vcpuAt (updHeap σ p (.schedContext s' n)) x = vcpuAt σ x := by
      by_cases hx : x = p
      · subst hx; simp [vcpuAt, updHeap, hk]
      · simp [vcpuAt, updHeap, Function.update_of_ne hx]
    exact Or.inl (by rw [hv']; exact hv)
  fpu x := fun hn => by
    have hto : tcbOf (updHeap σ p (.schedContext s' n)) x = tcbOf σ x := by
      by_cases hx : x = p
      · subst hx; simp [tcbOf, updHeap, hk]
      · simp [tcbOf, updHeap, Function.update_of_ne hx]
    exact fpuOfState_congr (by rw [hto]) rfl rfl
  io q := Or.inl rfl

theorem updateSchedContext_mem {p : ObjRef} {f : SchedContext → SchedContext} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((updateSchedContext p f : SMonad Z Unit) σ).1) :
    ∃ s n, σ.kheap p = some (.schedContext s n) ∧ y = ((), updHeap σ p (.schedContext (f s) n)) := by
  unfold updateSchedContext at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  cases ko with
  | schedContext sc n =>
    obtain ⟨old, hold, e4⟩ := setObject_memC h1
    exact ⟨sc, n, hk, e4⟩
  | _ => simp [NonDet.fail] at h1

/-- A link-preserving update of a subject-owned scheduling context. -/
theorem PIV.updateSc_owned {p : ObjRef} (hown : aag.objAbs p = aag.subject) {f : SchedContext → SchedContext}
    (hf : ∀ s, (f s).scTcb = s.scTcb ∨ (f s).scTcb = none) (hr : ∀ s, (f s).scReplies = s.scReplies)
    (hyf : ∀ s, (f s).scYieldFrom = s.scYieldFrom ∨ (f s).scYieldFrom = none := by intro s; exact Or.inl rfl) :
    PIV aag (updateSchedContext p f : SMonad Z Unit) := by
  intro σ hs y hy
  obtain ⟨s, n, hk, rfl⟩ := updateSchedContext_mem hy
  exact ⟨Integrity.of_scUpd σ p s _ n hk (IntegrityAtomic.lrefl _ _ (by rw [hown]; rfl)),
    hs.of_scPol hk (hf s) (fun r h => by rw [hr s] at h; exact h) (hyf s)⟩

/-- A refill / consumed-time / `refillMax` update of any scheduling context, under `hmq` (S0 clause `scCharge`). -/
theorem PIV.updateSc_charge (hmq : aag.mayEditReadyQueues) {p : ObjRef} {f : SchedContext → SchedContext}
    (hf : ∀ s, ∃ r c m, f s = { s with scRefills := r, scConsumed := c, scRefillMax := m }) :
    PIV aag (updateSchedContext p f : SMonad Z Unit) := by
  intro σ hs y hy
  obtain ⟨s, n, hk, rfl⟩ := updateSchedContext_mem hy
  obtain ⟨r, c, m, hfs⟩ := hf s
  refine ⟨Integrity.of_scUpd σ p s _ n hk ?_, hs.of_scPol hk (Or.inl (by rw [hfs])) (fun r h => by rw [hfs] at h; exact h)
    (Or.inl (by rw [hfs]))⟩
  rw [hfs]
  exact IntegrityAtomic.scCharge s n r c m hmq

/-- Read-only monadic steps. -/
theorem PIV.ro {α : Type} {m : SMonad Z α} (h : ∀ s y, y ∈ (m s).1 → y.2 = s) : PIV aag m := by
  intro s hs y hy
  rw [h s y hy]
  exact ⟨Integrity.refl _ _, hs⟩

theorem PIV.getObject (p : ObjRef) : PIV aag (getObject p : SMonad Z KernelObject) :=
  PIV.ro fun s y hy => by
    obtain ⟨ko, -, e⟩ := getObject_memC hy
    rw [e]

theorem PIV.getSchedContext (p : ObjRef) : PIV aag (getSchedContext p : SMonad Z SchedContext) := by
  unfold Fl4Spec.getSchedContext
  refine PIV.bind (PIV.getObject p) fun ko => ?_
  cases ko with
  | schedContext sc n => exact PIV.pure _
  | _ => exact IV.fail

theorem IV.whileLoop {α : Type} {C : α → State Z → Prop} {B : α → SMonad Z α} (hB : ∀ a, PIV aag (B a)) (a : α) :
    PIV aag (NonDet.whileLoop C B a : SMonad Z α) := by
  intro s hs y hy
  have key : ∀ {r s0 x}, NonDet.WhileResults C B r s0 x → PasRefined aag s0 → Integrity aag s0 x.2 ∧ PasRefined aag x.2 := by
    intro r s0 x hr
    induction hr with
    | done hc => intro hp; exact ⟨Integrity.refl _ _, hp⟩
    | step hc hb _ ih =>
      intro hp
      obtain ⟨i1, p1⟩ := hB _ _ hp _ hb
      obtain ⟨i2, p2⟩ := ih p1
      exact ⟨Integrity.trans i1 i2, p2⟩
  exact key hy hs

end

end Fl4Proofs.P4
