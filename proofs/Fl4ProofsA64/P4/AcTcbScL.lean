/-
P4 (DESIGN.md §9), S2f-follow (`TcbScL`), AArch64: **the thread ↔ scheduling-context link `TL`** (`∀ t`, `TcbScLink t`: the
context of a thread names it back, `AcInvQA.tcbSc`) and its preservation by the steps of finalisation.

* `TL.ofEntry`: it holds at every kernel entry (`AcInvQA.tcbSc`), 0 premises.
* `SK σ σ'` (the link fields of every TCB / SC are kept; `SK.of_frameC`): `TL.of_SK`.
* `IsKT m`: every outcome of `m` keeps `TL`. Leaves: steps that keep the link fields (`IsLK` for every thread, `AcArmRestLink`;
  charge frames), and the three steps that move the link: `schedContextDonate`, `schedContextUnbindTcb`, `maybeReturnSc`
  (`tl_clearBoth`: clear the thread's context, then the context's thread; no thread is left naming the context, since a
  thread naming it is the context's thread by `TL`).
No premise; `FinK''` is not touched. New module.
-/
import Fl4ProofsA64.P4.AcArmRestSched
import Fl4ProofsA64.P4.AcFinKpp

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {σ σ' : State Unit}

/-- **`TL`**: every thread's scheduling context names the thread back. -/
def TL (σ : State Unit) : Prop := ∀ t, TcbScLink t σ

theorem TL.of_inv (I : AcInvQA σ) : TL σ := fun _ => TcbScLink.of_inv I

open Aeneas Aeneas.Std Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST fl4_core_a64 Fl4ProofsA64.P3 in
/-- **`TL` holds at every kernel entry** (`AcInvQA.tcbSc`). -/
theorem TL.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {m : McState}
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : TL σ :=
  TL.of_inv (AcInvQA.ofEntry X)

/-- The link fields of every TCB and context are kept. -/
structure SK (σ σ' : State Unit) : Prop where
  tb : ∀ u x', σ'.kheap u = some (.tcb x') → ∃ x, σ.kheap u = some (.tcb x) ∧ x'.tcbSchedContext = x.tcbSchedContext
  tf : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ'.kheap u = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext
  sb : ∀ s y' k', σ'.kheap s = some (.schedContext y' k') → ∃ y k, σ.kheap s = some (.schedContext y k) ∧ y'.scTcb = y.scTcb
  sf : ∀ s y k, σ.kheap s = some (.schedContext y k) → ∃ y' k', σ'.kheap s = some (.schedContext y' k') ∧ y'.scTcb = y.scTcb

theorem SK.refl (σ : State Unit) : SK σ σ where
  tb _ x h := ⟨x, h, rfl⟩
  tf _ x h := ⟨x, h, rfl⟩
  sb _ y k h := ⟨y, k, h, rfl⟩
  sf _ y k h := ⟨y, k, h, rfl⟩

theorem SK.trans {σ1 σ2 σ3 : State Unit} (a : SK σ1 σ2) (b : SK σ2 σ3) : SK σ1 σ3 where
  tb u x h := by
    obtain ⟨x1, h1, e1⟩ := b.tb u x h
    obtain ⟨x0, h0, e0⟩ := a.tb u x1 h1
    exact ⟨x0, h0, e1.trans e0⟩
  tf u x h := by
    obtain ⟨x1, h1, e1⟩ := a.tf u x h
    obtain ⟨x2, h2, e2⟩ := b.tf u x1 h1
    exact ⟨x2, h2, e2.trans e1⟩
  sb s y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := b.sb s y k h
    obtain ⟨y0, k0, h0, e0⟩ := a.sb s y1 k1 h1
    exact ⟨y0, k0, h0, e1.trans e0⟩
  sf s y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := a.sf s y k h
    obtain ⟨y2, k2, h2, e2⟩ := b.sf s y1 k1 h1
    exact ⟨y2, k2, h2, e2.trans e1⟩

theorem SK.of_frameC (F : FrameC σ σ') : SK σ σ' where
  tb u x' h := by
    rcases F.kheap u with e | ⟨s0, n, s1, a, b, c⟩
    · exact ⟨x', by rw [← e]; exact h, rfl⟩
    · rw [b] at h; cases h
  tf u x h := by
    rcases F.kheap u with e | ⟨s0, n, s1, a, b, c⟩
    · exact ⟨x, by rw [e]; exact h, rfl⟩
    · rw [a] at h; cases h
  sb s y' k' h := by
    rcases F.kheap s with e | ⟨s0, n, s1, a, b, c⟩
    · exact ⟨y', k', by rw [← e]; exact h, rfl⟩
    · rw [b] at h
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      exact ⟨s0, n, a, c.2.2.1⟩
  sf s y k h := by
    rcases F.kheap s with e | ⟨s0, n, s1, a, b, c⟩
    · exact ⟨y, k, by rw [e]; exact h, rfl⟩
    · rw [a] at h
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      exact ⟨s1, n, b, c.2.2.1⟩

theorem TL.of_SK (h : TL σ) (r : SK σ σ') : TL σ' := by
  intro t x' sc hx' hs
  obtain ⟨x, hx, e⟩ := r.tb t x' hx'
  obtain ⟨y, k, hy, hyt⟩ := h t x sc hx (by rw [← e]; exact hs)
  obtain ⟨y', k', hy', e'⟩ := r.sf sc y k hy
  exact ⟨y', k', hy', e'.trans hyt⟩

/-! ## The writes of the link -/

theorem TL.clearTcb (h : TL σ) {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) :
    TL (updHeap σ p (.tcb (tcbSchedContextUpdate (fun _ => none) x))) := by
  intro t x' sc hx' hs
  by_cases ht : t = p
  · subst ht
    simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx'
    subst hx'
    simp [tcbSchedContextUpdate] at hs
  · have hx0 : σ.kheap t = some (.tcb x') := by simpa [updHeap, Function.update_of_ne ht] using hx'
    obtain ⟨y, k, hy, hyt⟩ := h t x' sc hx0 hs
    have hsc : sc ≠ p := fun e => by rw [e] at hy; rw [hk] at hy; cases hy
    exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hsc] using hy, hyt⟩

/-- Rewriting the thread of a context that no thread names. -/
theorem TL.setScTcb (h : TL σ) {sc : ObjRef} {s : SchedContext} {n : Nat} (hk : σ.kheap sc = some (.schedContext s n))
    (v : Option ObjRef) (hfree : ∀ u x', σ.kheap u = some (.tcb x') → x'.tcbSchedContext ≠ some sc) :
    TL (updHeap σ sc (.schedContext (scTcbUpdate (fun _ => v) s) n)) := by
  intro t x' s0 hx' hs
  have ht : t ≠ sc := fun e => by
    subst e
    simp only [updHeap, Function.update_self, Option.some.injEq] at hx'
    cases hx'
  have hx0 : σ.kheap t = some (.tcb x') := by simpa [updHeap, Function.update_of_ne ht] using hx'
  have hne : s0 ≠ sc := fun e => hfree t x' hx0 (by rw [hs, e])
  obtain ⟨y, k, hy, hyt⟩ := h t x' s0 hx0 hs
  exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hne] using hy, hyt⟩

/-- Setting a thread's context to one that names it. -/
theorem TL.setTcbSc (h : TL σ) {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) {sc : ObjRef} {y : SchedContext}
    {k : Nat} (hs : σ.kheap sc = some (.schedContext y k)) (hy : y.scTcb = some p) :
    TL (updHeap σ p (.tcb (tcbSchedContextUpdate (fun _ => some sc) x))) := by
  intro t x' s0 hx' hs0
  by_cases ht : t = p
  · subst ht
    simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx'
    subst hx'
    have e : s0 = sc := by simpa [tcbSchedContextUpdate] using hs0.symm
    subst e
    have hsp : s0 ≠ t := fun e => by rw [e] at hs; rw [hk] at hs; cases hs
    exact ⟨y, k, by simpa [updHeap, Function.update_of_ne hsp] using hs, hy⟩
  · have hx0 : σ.kheap t = some (.tcb x') := by simpa [updHeap, Function.update_of_ne ht] using hx'
    obtain ⟨y1, k1, hy1, hyt⟩ := h t x' s0 hx0 hs0
    have hsp : s0 ≠ p := fun e => by rw [e] at hy1; rw [hk] at hy1; cases hy1
    exact ⟨y1, k1, by simpa [updHeap, Function.update_of_ne hsp] using hy1, hyt⟩

/-- **Unbinding a thread and its context**: clear the thread's context, then the context's thread (`scTcb = some tp`). -/
theorem TL.clearBoth (h : TL σ) {tp : ObjRef} {x : Tcb} (hk : σ.kheap tp = some (.tcb x)) {sc : ObjRef} {s : SchedContext}
    {n : Nat} (hs : σ.kheap sc = some (.schedContext s n)) (hst : s.scTcb = some tp) :
    TL (updHeap (updHeap σ tp (.tcb (tcbSchedContextUpdate (fun _ => none) x))) sc
      (.schedContext (scTcbUpdate (fun _ => none) s) n)) := by
  have h1 := h.clearTcb hk
  have hne : sc ≠ tp := fun e => by rw [e] at hs; rw [hk] at hs; cases hs
  have hs1 : (updHeap σ tp (.tcb (tcbSchedContextUpdate (fun _ => none) x))).kheap sc = some (.schedContext s n) := by
    simpa [updHeap, Function.update_of_ne hne] using hs
  refine h1.setScTcb hs1 none (fun u x' hx' hsc => ?_)
  by_cases hu : u = tp
  · subst hu
    simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hx'
    subst hx'
    simp [tcbSchedContextUpdate] at hsc
  · have hx0 : σ.kheap u = some (.tcb x') := by simpa [updHeap, Function.update_of_ne hu] using hx'
    obtain ⟨y, k, hy, hyt⟩ := h u x' sc hx0 hsc
    rw [hs] at hy
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
    exact hu (Option.some.inj (hyt.symm.trans hst))

/-! ## `IsKT`: steps that keep `TL` -/

/-- Every outcome of `m` keeps `TL`. -/
class IsKT {α : Type} (m : SMonad Unit α) : Prop where
  kt : ∀ τ : State Unit, ∀ x ∈ (m τ).1, TL τ → TL x.2

section
variable {α β : Type}

instance (priority := low) ktOfLK (m : SMonad Unit α) [h : ∀ t, IsLK t m] : IsKT m :=
  ⟨fun τ x hx hl t => (h t).lk τ x hx (hl t)⟩

instance ktBind (m : SMonad Unit α) (f : α → SMonad Unit β) [h1 : IsKT m] [h2 : ∀ a, IsKT (f a)] : IsKT (m >>= f) :=
  ⟨fun τ x hx hl => by
    obtain ⟨y, hy, hx'⟩ := hx
    exact (h2 y.1).kt y.2 x hx' (h1.kt τ y hy hl)⟩

instance ktIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Unit α) [h1 : IsKT m1] [h2 : IsKT m2] :
    IsKT (@ite _ c d m1 m2) := ⟨by
  intro τ x hx hl
  by_cases hc : c
  · rw [if_pos hc] at hx; exact h1.kt τ x hx hl
  · rw [if_neg hc] at hx; exact h2.kt τ x hx hl⟩

instance ktWhen (c : Prop) (d : Decidable c) (m : SMonad Unit Unit) [h : IsKT m] : IsKT (@NonDet.when _ c d m) := by
  unfold NonDet.when; infer_instance

instance ktUnless (c : Prop) (d : Decidable c) (m : SMonad Unit Unit) [h : IsKT m] : IsKT (@NonDet.unless _ c d m) := by
  unfold NonDet.unless; infer_instance

instance ktMaybeM (f : α → SMonad Unit Unit) (o : Option α) [h : ∀ a, IsKT (f a)] : IsKT (NonDet.maybeM f o) := by
  unfold NonDet.maybeM; cases o <;> infer_instance

instance ktMapMx (f : α → SMonad Unit Unit) (l : List α) [h : ∀ c, IsKT (f c)] : IsKT (NonDet.mapMx f l) := by
  induction l with
  | nil => unfold NonDet.mapMx; infer_instance
  | cons a tl ih =>
    unfold NonDet.mapMx
    haveI := ih
    show IsKT ((f a) >>= fun _ => (NonDet.mapMx f tl : SMonad Unit Unit))
    infer_instance
end

/-! ## The steps that move the link -/

theorem tcbSc_clear_mem {τ : State Unit} {p : ObjRef} {y : Unit × State Unit}
    (h : y ∈ ((setTcbObjRef tcbSchedContextUpdate p none : SMonad Unit Unit) τ).1) :
    ∃ x, τ.kheap p = some (.tcb x) ∧ y.2 = updHeap τ p (.tcb (tcbSchedContextUpdate (fun _ => none) x)) := by
  obtain ⟨x, hk, e⟩ := threadSet_memT h
  exact ⟨x, hk, by rw [e]⟩

instance ifcGetNtfnObjRef (f : Notification → Option ObjRef) (p : ObjRef) :
    IsFC (getNtfnObjRef f p : SMonad Unit (Option ObjRef)) := by
  unfold getNtfnObjRef getSkObjRef; infer_instance

/-- **`schedContextUnbindTcb`** keeps `TL`. -/
instance ktUnbindTcb (sc : ObjRef) : IsKT (schedContextUnbindTcb sc : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by
    unfold schedContextUnbindTcb at hx
    obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem hx
    obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
    have e1' : σ1 = τ := e1
    rw [e1'] at h1
    obtain ⟨⟨tptr, σ2⟩, hy2, h2⟩ := bind_mem h1
    obtain ⟨hst, e2⟩ := assertOpt_mem hy2
    have e2' : σ2 = τ := e2
    rw [e2'] at h2
    obtain ⟨⟨c, σ3⟩, hy3, h3⟩ := bind_mem h2
    have e3' : σ3 = τ := (Prod.mk.inj hy3).2
    rw [e3'] at h3
    obtain ⟨⟨u4, σ4⟩, hy4, h4⟩ := bind_mem h3
    obtain ⟨⟨u5, σ5⟩, hy5, h5⟩ := bind_mem h4
    obtain ⟨⟨u6, σ6⟩, hy6, h6⟩ := bind_mem h5
    obtain ⟨⟨u7, σ7⟩, hy7, h7⟩ := bind_mem h6
    have S4 := SK.of_frameC ((inferInstance : IsFC (NonDet.when (tptr = c) rescheduleRequired : SMonad Unit Unit)).fc _ _ hy4)
    have S5 := SK.of_frameC ((inferInstance : IsFC (tcbSchedAction tcbSchedDequeue tptr : SMonad Unit Unit)).fc _ _ hy5)
    have S6 := SK.of_frameC ((inferInstance : IsFC (tcbReleaseRemove tptr : SMonad Unit Unit)).fc _ _ hy6)
    have S : SK τ σ6 := S4.trans (S5.trans S6)
    have hl6 : TL σ6 := hl.of_SK S
    obtain ⟨x0, hk6, e6⟩ := tcbSc_clear_mem hy7
    obtain ⟨y', k', hy', ey⟩ := S.sf sc s0 n0 hk0
    obtain ⟨s7, n7, hk7, e7⟩ := updateSchedContext_mem h7
    have e6' : σ7 = updHeap σ6 tptr (.tcb (tcbSchedContextUpdate (fun _ => none) x0)) := e6
    have hne : sc ≠ tptr := fun e => by rw [e] at hy'; rw [hk6] at hy'; cases hy'
    have hk7' : σ6.kheap sc = some (.schedContext s7 n7) := by
      rw [e6'] at hk7; simpa [updHeap, Function.update_of_ne hne] using hk7
    rw [hy'] at hk7'
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hk7')
    rw [e7, e6']
    exact hl6.clearBoth hk6 hy' (ey.trans hst)⟩

/-- **`schedContextDonate`** keeps `TL`. -/
instance ktDonate (sc t' : ObjRef) : IsKT (schedContextDonate sc t' : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by
    unfold schedContextDonate at hx
    obtain ⟨⟨fo, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨s0, n0, hk0, e1⟩ := getScObjRef_memC h1
    have efo : fo = s0.scTcb := (Prod.mk.inj e1).1
    have es1 : s1 = τ := (Prod.mk.inj e1).2
    rw [es1] at h2
    obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
    have key : TL s2 ∧ ∀ u x', s2.kheap u = some (.tcb x') → x'.tcbSchedContext ≠ some sc := by
      by_cases hc : fo ≠ none
      · unfold NonDet.when at h3
        rw [if_pos hc] at h3
        obtain ⟨⟨fr, sa⟩, g1, g2⟩ := bind_mem h3
        obtain ⟨hfr, ea⟩ := assertOpt_mem g1
        have ea' : sa = τ := ea
        rw [ea'] at g2
        obtain ⟨⟨u3, sb⟩, g3, g4⟩ := bind_mem g2
        obtain ⟨⟨u4, scc⟩, g5, g6⟩ := bind_mem g4
        obtain ⟨⟨u5, sd⟩, g7, g8⟩ := bind_mem g6
        have S1 := SK.of_frameC ((inferInstance : IsFC (tcbSchedAction tcbSchedDequeue fr : SMonad Unit Unit)).fc _ _ g3)
        have S2 := SK.of_frameC ((inferInstance : IsFC (tcbReleaseRemove fr : SMonad Unit Unit)).fc _ _ g5)
        have Sa : SK τ scc := S1.trans S2
        have hlc : TL scc := hl.of_SK Sa
        obtain ⟨xf, hkf, esd⟩ := tcbSc_clear_mem g7
        have esd' : sd = updHeap scc fr (.tcb (tcbSchedContextUpdate (fun _ => none) xf)) := esd
        have hld : TL sd := by rw [esd']; exact hlc.clearTcb hkf
        have S3 := SK.of_frameC ((inferInstance : IsFC (testReschedule fr : SMonad Unit Unit)).fc _ _ g8)
        refine ⟨hld.of_SK S3, fun u x' hx' hsc => ?_⟩
        obtain ⟨xd, hxd, esc⟩ := S3.tb u x' hx'
        by_cases hu : u = fr
        · subst hu
          rw [esd'] at hxd
          simp only [Function.update_self, updHeap, Option.some.injEq, KernelObject.tcb.injEq] at hxd
          subst hxd
          rw [hsc] at esc
          simp [tcbSchedContextUpdate] at esc
        · rw [esd'] at hxd
          have hxd' : scc.kheap u = some (.tcb xd) := by simpa [updHeap, Function.update_of_ne hu] using hxd
          obtain ⟨xs, hxs, es2⟩ := Sa.tb u xd hxd'
          obtain ⟨y, k, hy, hyt⟩ := hl u xs sc hxs (by rw [← es2, ← esc]; exact hsc)
          rw [hk0] at hy
          obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
          have hfr' : s0.scTcb = some fr := efo.symm.trans hfr
          exact hu (Option.some.inj (hyt.symm.trans hfr'))
      · have hn : fo = none := by simpa using hc
        unfold NonDet.when at h3
        rw [if_neg hc] at h3
        have e2 : (u2, s2) = ((), τ) := h3
        have es2 : s2 = τ := (Prod.mk.inj e2).2
        rw [es2]
        refine ⟨hl, fun u x' hx' hsc => ?_⟩
        obtain ⟨y, k, hy, hyt⟩ := hl u x' sc hx' hsc
        rw [hk0] at hy
        obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy)
        rw [efo] at hn
        rw [hn] at hyt; cases hyt
    obtain ⟨⟨u5, s5⟩, h5, h6⟩ := bind_mem h4
    obtain ⟨s', n', hk', e5⟩ := updateSchedContext_mem h5
    have e5' : s5 = updHeap s2 sc (.schedContext (scTcbUpdate (fun _ => some t') s') n') := (Prod.mk.inj e5).2
    have hl5 : TL s5 := by rw [e5']; exact key.1.setScTcb hk' (some t') key.2
    obtain ⟨xt, hkt, e6⟩ := threadSet_memT h6
    have hsc5 : s5.kheap sc = some (.schedContext (scTcbUpdate (fun _ => some t') s') n') := by
      rw [e5']; simp [updHeap]
    rw [e6]
    exact hl5.setTcbSc hkt hsc5 (by simp [scTcbUpdate])⟩

/-- **`maybeReturnSc`** keeps `TL`. -/
instance ktMaybeReturnSc (n p : ObjRef) : IsKT (maybeReturnSc n p : SMonad Unit Unit) :=
  ⟨fun τ x hx hl => by
    unfold maybeReturnSc at hx
    obtain ⟨⟨ns, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨⟨ts, s2⟩, h3, h4⟩ := bind_mem h2
    have S1 := SK.of_frameC ((inferInstance : IsFC (getNtfnObjRef Notification.ntfnSc n : SMonad Unit (Option ObjRef))).fc _ _ h1)
    have hl1 : TL s1 := hl.of_SK S1
    unfold getTcbObjRef at h3
    obtain ⟨tc, hktc, e3⟩ := threadGet_memF h3
    have ets : ts = tc.tcbSchedContext := (Prod.mk.inj e3).1
    have es2 : s2 = s1 := (Prod.mk.inj e3).2
    rw [es2] at h4
    unfold NonDet.when at h4
    by_cases hc : ns = ts ∧ ns ≠ none
    · rw [if_pos hc] at h4
      obtain ⟨⟨sc, sa⟩, g1, g2⟩ := bind_mem h4
      obtain ⟨hsc, ea⟩ := assertOpt_mem g1
      have ea' : sa = s1 := ea
      rw [ea'] at g2
      obtain ⟨⟨u6, sb⟩, g3, g4⟩ := bind_mem g2
      obtain ⟨⟨u7, sd⟩, g5, g6⟩ := bind_mem g4
      obtain ⟨⟨u8, se⟩, g7, g8⟩ := bind_mem g6
      obtain ⟨x0, hk0, e0⟩ := tcbSc_clear_mem g3
      have e0' : sb = updHeap s1 p (.tcb (tcbSchedContextUpdate (fun _ => none) x0)) := e0
      have hts : tc.tcbSchedContext = some sc := by rw [← ets, ← hc.1]; exact hsc
      have hx0 : tc = x0 := by rw [hk0] at hktc; exact (KernelObject.tcb.inj (Option.some.inj hktc)).symm
      rw [hx0] at hts
      obtain ⟨y, k, hy, hyt⟩ := hl1 p x0 sc hk0 hts
      obtain ⟨s7, n7, hk7, e7⟩ := updateSchedContext_mem g5
      have hne : sc ≠ p := fun e => by rw [e] at hy; rw [hk0] at hy; cases hy
      have hk7' : s1.kheap sc = some (.schedContext s7 n7) := by
        rw [e0'] at hk7; simpa [updHeap, Function.update_of_ne hne] using hk7
      rw [hy] at hk7'
      obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hk7')
      have hld : TL sd := by
        have : sd = updHeap sb sc (.schedContext (scTcbUpdate (fun _ => none) y) k) := (Prod.mk.inj e7).2
        rw [this, e0']
        exact hl1.clearBoth hk0 hy hyt
      have S2 := SK.of_frameC ((inferInstance : IsFC (NonDet.gets fun s : State Unit => s.curThread)).fc _ _ g7)
      have S3 := SK.of_frameC ((inferInstance : IsFC (NonDet.when (p = u8) rescheduleRequired : SMonad Unit Unit)).fc _ _ g8)
      exact (hld.of_SK S2).of_SK S3
    · rw [if_neg hc] at h4
      have e5 : x = ((), s1) := h4
      rw [e5]; exact hl1⟩

end

end Fl4ProofsA64.P4
