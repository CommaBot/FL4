/-
P4 (DESIGN.md §9), S3b-A2, AArch64: **the SchedContext `Unbind` arms without the `reset` hook (`hNtfn`)**.

`ScAux.1` asked for `(subject, reset, label n) ∈ policy` for the notification `n` bound to the subject's context. No S0 rule
gives it; the write is covered by the S0 row-3 constructor `ntfnUnbindSc` (the notification's context is the subject's).
So the two arms that unbind a notification (`Unbind`, `UnbindObject` of a notification) are redone with `ScAuxN`: the
notification a context names links back to it (`AcInvQA.scNtfn`) and the head Reply points back. Everything else is the
S2f / S3b code. New module; no existing file is edited.
-/
import Fl4ProofsA64.P4.AcArmRestS3b
import Fl4ProofsA64.P4.AcScYield
import Fl4ProofsA64.P4.AcScInv
import Fl4ProofsA64.P4.AcTcbNtfn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σ' : State Unit}

/-! ## What the steps before the notification write keep -/

/-- `σ'` keeps the reply stack of the context `sc` and the Replies. -/
structure ScKeepR (sc : ObjRef) (σ σ' : State Unit) : Prop where
  obj : ∀ s k, σ'.kheap sc = some (.schedContext s k) →
    ∃ s0, σ.kheap sc = some (.schedContext s0 k) ∧ s.scReplies = s0.scReplies
  reply : ∀ q z, σ'.kheap q = some (.reply z) → σ.kheap q = some (.reply z)

/-- ... and also the notifications and the notification link of `sc`. -/
structure ScKeep (sc : ObjRef) (σ σ' : State Unit) : Prop extends ScKeepR sc σ σ' where
  ntfn : ∀ q x, σ'.kheap q = some (.notification x) → σ.kheap q = some (.notification x)
  link : ∀ s k s0, σ'.kheap sc = some (.schedContext s k) → σ.kheap sc = some (.schedContext s0 k) →
    s.scNtfn = s0.scNtfn

theorem ScKeepR.refl (sc : ObjRef) (σ : State Unit) : ScKeepR sc σ σ := ⟨fun s k h => ⟨s, h, rfl⟩, fun _ _ h => h⟩

theorem ScKeepR.trans {sc : ObjRef} {σ1 σ2 σ3 : State Unit} (h1 : ScKeepR sc σ1 σ2) (h2 : ScKeepR sc σ2 σ3) :
    ScKeepR sc σ1 σ3 :=
  ⟨fun s k h => by
    obtain ⟨s2, hk2, b2⟩ := h2.obj s k h
    obtain ⟨s1, hk1, b1⟩ := h1.obj s2 k hk2
    exact ⟨s1, hk1, b2.trans b1⟩, fun q z h => h1.reply q z (h2.reply q z h)⟩

theorem ScKeep.refl (sc : ObjRef) (σ : State Unit) : ScKeep sc σ σ where
  obj s k h := ⟨s, h, rfl⟩
  reply _ _ h := h
  ntfn _ _ h := h
  link s k s0 h1 h2 := by
    rw [h1] at h2
    obtain rfl := (KernelObject.schedContext.inj (Option.some.inj h2)).1
    rfl

theorem ScKeep.trans {sc : ObjRef} {σ1 σ2 σ3 : State Unit} (h1 : ScKeep sc σ1 σ2) (h2 : ScKeep sc σ2 σ3) :
    ScKeep sc σ1 σ3 :=
  { ScKeepR.trans h1.toScKeepR h2.toScKeepR with
    ntfn := fun q x h => h1.ntfn q x (h2.ntfn q x h)
    link := fun s k s0 h3 h0 => by
      obtain ⟨s2, hk2, -⟩ := h2.obj s k h3
      exact (h2.link s k s2 h3 hk2).trans (h1.link s2 k s0 hk2 h0) }

theorem ScKeep.of_frameC {sc : ObjRef} {σ1 σ2 : State Unit} (F : FrameC σ1 σ2) : ScKeep sc σ1 σ2 where
  ntfn q x hk := by
    rcases F.kheap q with e | ⟨s, n, s'', h1, h2, h3⟩
    · rw [← e]; exact hk
    · rw [h2] at hk; cases hk
  obj s k hk := by
    obtain ⟨s0, hk0, -, -, -, -, -, -, hr', -⟩ := F.sc_back hk
    exact ⟨s0, hk0, hr'⟩
  link s k s0 h1 h0 := by
    obtain ⟨s1, hk1, -, -, -, hn', -, -, -, -⟩ := F.sc_back h1
    rw [hk1] at h0
    obtain rfl := (KernelObject.schedContext.inj (Option.some.inj h0)).1
    exact hn'
  reply q z hk := F.reply_back hk

/-- A write of a TCB. -/
theorem ScKeep.of_updTcb {sc : ObjRef} {σ1 : State Unit} (p : ObjRef) (t : Tcb) :
    ScKeep sc σ1 (updHeap σ1 p (.tcb t)) where
  ntfn q x hk := by
    by_cases hq : q = p
    · subst hq; simp [updHeap] at hk
    · simpa [updHeap, Function.update_of_ne hq] using hk
  obj s k hk := by
    by_cases hq : sc = p
    · subst hq; simp [updHeap] at hk
    · exact ⟨s, by simpa [updHeap, Function.update_of_ne hq] using hk, rfl⟩
  link s k s0 h1 h0 := by
    by_cases hq : sc = p
    · subst hq; simp [updHeap] at h1
    · rw [show (updHeap σ1 p (.tcb t)).kheap sc = σ1.kheap sc by simp [updHeap, Function.update_of_ne hq], h0] at h1
      obtain rfl := (KernelObject.schedContext.inj (Option.some.inj h1)).1
      rfl
  reply q z hk := by
    by_cases hq : q = p
    · subst hq; simp [updHeap] at hk
    · simpa [updHeap, Function.update_of_ne hq] using hk

/-- A write of a context that keeps its reply stack. -/
theorem ScKeepR.of_updSc {sc : ObjRef} {σ1 : State Unit} {p : ObjRef} {s s' : SchedContext} {n : Nat}
    (hk : σ1.kheap p = some (.schedContext s n)) (hr : s'.scReplies = s.scReplies) :
    ScKeepR sc σ1 (updHeap σ1 p (.schedContext s' n)) where
  obj s1 k h1 := by
    by_cases hq : sc = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨s, hk, hr⟩
    · exact ⟨s1, by simpa [updHeap, Function.update_of_ne hq] using h1, rfl⟩
  reply q z h := by
    by_cases hq : q = p
    · subst hq; simp [updHeap] at h
    · simpa [updHeap, Function.update_of_ne hq] using h

/-- A write of a notification. -/
theorem ScKeepR.of_updNtfn {sc : ObjRef} {σ1 : State Unit} (p : ObjRef) (x : Notification) :
    ScKeepR sc σ1 (updHeap σ1 p (.notification x)) where
  obj s k hk := by
    by_cases hq : sc = p
    · subst hq; simp [updHeap] at hk
    · exact ⟨s, by simpa [updHeap, Function.update_of_ne hq] using hk, rfl⟩
  reply q z hk := by
    by_cases hq : q = p
    · subst hq; simp [updHeap] at hk
    · simpa [updHeap, Function.update_of_ne hq] using hk

theorem ScKeep.of_updSc {sc : ObjRef} {σ1 : State Unit} {p : ObjRef} {s s' : SchedContext} {n : Nat}
    (hk : σ1.kheap p = some (.schedContext s n)) (hn : s'.scNtfn = s.scNtfn) (hr : s'.scReplies = s.scReplies) :
    ScKeep sc σ1 (updHeap σ1 p (.schedContext s' n)) :=
  { ScKeepR.of_updSc hk hr with
    ntfn := fun q x h => by
      by_cases hq : q = p
      · subst hq; simp [updHeap] at h
      · simpa [updHeap, Function.update_of_ne hq] using h
    link := fun s1 k s0 h1 h0 => by
      by_cases hq : sc = p
      · subst hq
        simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [hk] at h0
        obtain rfl := (KernelObject.schedContext.inj (Option.some.inj h0)).1
        exact hn
      · rw [show (updHeap σ1 p (.schedContext s' n)).kheap sc = σ1.kheap sc by
          simp [updHeap, Function.update_of_ne hq], h0] at h1
        obtain rfl := (KernelObject.schedContext.inj (Option.some.inj h1)).1
        rfl }

/-- `schedContextUnbindTcb` keeps them. -/
theorem schedContextUnbindTcb_keep {sc : ObjRef} {y : Unit × State Unit}
    (h : y ∈ ((schedContextUnbindTcb sc : SMonad Unit Unit) σ).1) : ScKeep sc σ y.2 := by
  unfold schedContextUnbindTcb at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at hk0 e1
  subst e1
  obtain ⟨⟨tptr, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨ht, e2⟩ := assertOpt_mem hy2
  simp only at ht e2
  subst e2
  obtain ⟨⟨c, σ3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨⟨u4, σ4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨⟨u5, σ5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨u6, σ6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨⟨u7, σ7⟩, hy7, h7⟩ := bind_mem h6
  have K := (((ScKeep.of_frameC (sc := sc) (IsFC.fc _ _ hy3)).trans (ScKeep.of_frameC (IsFC.fc _ _ hy4))).trans
    (ScKeep.of_frameC (IsFC.fc _ _ hy5))).trans (ScKeep.of_frameC (IsFC.fc _ _ hy6))
  unfold setTcbObjRef at hy7
  obtain ⟨x, hkx, e7⟩ := threadSet_memT hy7
  obtain ⟨-, rfl⟩ := Prod.mk.inj e7
  obtain ⟨s, n8, hks, rfl⟩ := updateSchedContext_mem h7
  exact (K.trans (ScKeep.of_updTcb (sc := sc) _ _)).trans (ScKeep.of_updSc hks rfl rfl)

theorem schedContextUnbindAllTcbs_keep {sc : ObjRef} {y : Unit × State Unit}
    (h : y ∈ ((schedContextUnbindAllTcbs sc : SMonad Unit Unit) σ).1) : ScKeep sc σ y.2 := by
  unfold schedContextUnbindAllTcbs at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at e1
  subst e1
  rcases when_cases h1 with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ScKeep.refl _ _
  · exact schedContextUnbindTcb_keep hy

/-! ## `ScAuxN` -/

/-- The notification a context names links back to it, and the head Reply of its stack points back. -/
def ScAuxN (aag : PASA L) (sc : ObjRef) (σ : State Unit) : Prop :=
  (∀ s k n, σ.kheap sc = some (.schedContext s k) → s.scNtfn = some n →
    ∀ x, σ.kheap n = some (.notification x) → x.ntfnSc = some sc) ∧
  (∀ s k r0 rs, σ.kheap sc = some (.schedContext s k) → s.scReplies = r0 :: rs →
    ∀ z : Reply, σ.kheap r0 = some (.reply z) → z.replySc = some sc ∨ z.replySc = none)

theorem ScAuxN.of_keep {sc : ObjRef} (h : ScAuxN aag sc σ) (K : ScKeep sc σ σ') : ScAuxN aag sc σ' :=
  ⟨fun s k n hk hn x hx => by
    obtain ⟨s0, hk0, -⟩ := K.obj s k hk
    exact h.1 s0 k n hk0 ((K.link s k s0 hk hk0) ▸ hn) x (K.ntfn n x hx),
   fun s k r0 rs hk hr z hz => by
    obtain ⟨s0, hk0, hr0⟩ := K.obj s k hk
    exact h.2 s0 k r0 rs hk0 (hr0 ▸ hr) z (K.reply r0 z hz)⟩

/-- `ScAuxN` at the entry state (the context is not the idle context). -/
theorem ScAuxN.of_inv {sc : ObjRef} (hq : AcInvQA σ) (hqr : AcInvQrA σ) (hne : sc ≠ idleScPtr) : ScAuxN aag sc σ :=
  ⟨fun s k n hk hn x hx => by
    obtain ⟨z, hz, hzs⟩ := hq.scNtfn sc s k n hk hne hn
    rw [hx] at hz
    obtain rfl := KernelObject.notification.inj (Option.some.inj hz)
    exact hzs,
   fun s k r0 rs hk hrs z hz => by
    obtain ⟨-, hall⟩ := hqr.scStack sc s k hk
    obtain ⟨z', hz', hrs'⟩ := hall r0 (by rw [hrs]; simp)
    rw [hz] at hz'
    obtain rfl := KernelObject.reply.inj (Option.some.inj hz')
    left; rw [hrs']; simp [hrs]⟩

/-! ## The notification write by `ntfnUnbindSc` -/

/-- A write of one notification through an atomic step of its label (`Integrity.of_ntfnUpd`, any atomic step). -/
theorem Integrity.of_ntfnUpdAt (σ : State Unit) (p : ObjRef) (n n' : Notification)
    (hk : σ.kheap p = some (.notification n))
    (hat : IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p) (some (.notification n))
      (some (.notification n'))) : Integrity aag σ (updHeap σ p (.notification n')) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      refine Relation.ReflTransGen.single ?_
      have hu : (updHeap σ x (.notification n')).kheap x = some (.notification n') := by simp [updHeap]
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
  hyp x := by
    refine ⟨rfl, fun hn => ?_⟩
    have hv : vcpuAt (updHeap σ p (.notification n')) x = vcpuAt σ x := by
      by_cases hx : x = p
      · subst hx; simp [vcpuAt, updHeap, hk]
      · simp [vcpuAt, updHeap, Function.update_of_ne hx]
    rw [hv]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun hn => by
    have hto : tcbOf (updHeap σ p (.notification n')) x = tcbOf σ x := by
      by_cases hx : x = p
      · subst hx; simp [tcbOf, updHeap, hk]
      · simp [tcbOf, updHeap, Function.update_of_ne hx]
    simp [fpuOfState, hto]

/-! ## The notification unbind -/

/-- `doUnbindNtfnSc`, the notification written through `ntfnUnbindSc` (no `reset` edge). -/
theorem doUnbindNtfnSc_stepN {n sc : ObjRef} {y : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (hn : ∀ x, σ.kheap n = some (.notification x) → x.ntfnSc = some sc)
    (h : y ∈ ((doUnbindNtfnSc n sc : SMonad Unit Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ ScKeepR sc σ y.2 ∧
      (∀ s k, y.2.kheap sc = some (.schedContext s k) → s.scNtfn = none) := by
  unfold doUnbindNtfnSc at h
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ntf, hk, e1⟩ := setNtfnSc_mem hy1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  have I1 : Integrity aag σ (updHeap σ n (.notification { ntf with ntfnSc := none })) :=
    Integrity.of_ntfnUpdAt σ n ntf _ hk (IntegrityAtomic.ntfnUnbindSc ntf sc (hn ntf hk) (by rw [hown]; rfl))
  have P1 := hp.of_ntfnScUpd hk (n' := { ntf with ntfnSc := none }) (fun sc' h => by simp at h)
  have I2 := setSc_link_step P1 hown (fun s t' ht' => Or.inl ht') h1
  obtain ⟨s, n0, hks, rfl⟩ := updateSchedContext_mem h1
  refine ⟨Integrity.trans I1 I2.1, I2.2, (ScKeepR.of_updNtfn n _).trans (ScKeepR.of_updSc hks rfl), ?_⟩
  intro s' k hk'
  simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  rfl

/-- `schedContextUnbindNtfn`, without the `reset` hook. -/
theorem schedContextUnbindNtfn_stepN {sc : ObjRef} {y : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (ha : ScAuxN aag sc σ)
    (h : y ∈ ((schedContextUnbindNtfn sc : SMonad Unit Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ ScKeepR sc σ y.2 ∧
      (∀ s k, y.2.kheap sc = some (.schedContext s k) → s.scNtfn = none) := by
  unfold schedContextUnbindNtfn at h
  obtain ⟨⟨o, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨s0, n0, hk0, e1⟩ := getScObjRef_memC hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  rcases maybeM_cases h1 with ⟨ho, rfl⟩ | ⟨n, hno, hy⟩
  · refine ⟨Integrity.refl _ _, hp, ScKeepR.refl _ _, fun s k hk => ?_⟩
    rw [hk0] at hk
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hk)
    exact ho
  · exact doUnbindNtfnSc_stepN hp hown (fun x hx => ha.1 s0 n0 n hk0 hno x hx) hy

/-- `invokeSchedContext` of `Unbind`. -/
theorem invokeSchedContext_unbindN (hmq : aag.mayEditReadyQueues) {sc : ObjRef} {y : List Data × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject) (ha : ScAuxN aag sc σ)
    (h : y ∈ ((invokeSchedContext (.invokeSchedContextUnbind sc) : SMonad Unit (List Data)) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  simp only [invokeSchedContext] at h
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨I1, P1, -⟩ := schedContextUnbindAllTcbs_step hmq hp hown hy1
  have A1 := ha.of_keep (schedContextUnbindAllTcbs_keep hy1)
  obtain ⟨⟨u2, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨I2, P2, K2, N2⟩ := schedContextUnbindNtfn_stepN P1 hown A1 hy2
  obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
  have A2a : ∀ s k n, σ2.kheap sc = some (.schedContext s k) → s.scNtfn = some n → False := fun s k n hk hn => by
    rw [N2 s k hk] at hn; cases hn
  have A2b : ∀ s k r0 rs, σ2.kheap sc = some (.schedContext s k) → s.scReplies = r0 :: rs →
      ∀ z : Reply, σ2.kheap r0 = some (.reply z) → z.replySc = some sc ∨ z.replySc = none := fun s k r0 rs hk hr z hz => by
    obtain ⟨s0, hk0, hr0⟩ := K2.obj s k hk
    exact A1.2 s0 k r0 rs hk0 (hr0 ▸ hr) z (K2.reply r0 z hz)
  have A2 : ScAux aag sc σ2 := ⟨fun s k n hk hn => (A2a s k n hk hn).elim, A2b⟩
  have I3 := schedContextUnbindReply_step hmq P2 hown A2 hy3
  have e := pure_mem h3
  subst e
  exact ⟨Integrity.trans I1 (Integrity.trans I2 I3.1), I3.2⟩

/-- `invokeSchedContext` of `UnbindObject` of a notification. -/
theorem invokeSchedContext_unbindObjN {sc n : ObjRef} {b : Badge} {r : CapRights} {y : List Data × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject) (ha : ScAuxN aag sc σ)
    (h : y ∈ ((invokeSchedContext (.invokeSchedContextUnbindObject sc (.notificationCap n b r)) :
      SMonad Unit (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  simp only [invokeSchedContext] at h
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  have I1 := schedContextUnbindNtfn_stepN hp hown ha hy1
  have e := pure_mem h1
  subst e
  exact ⟨I1.1, I1.2.1⟩

/-! ## The authority of the invocation, with `ScAuxN` -/

/-- `ScInvAuth` with `ScAuxN` in the two arms that unbind a notification. -/
def ScInvAuthB (aag : PASA L) (σ : State Unit) : SchedContextInvocation → Prop
  | .invokeSchedContextUnbindObject sc (.notificationCap _ _ _) => aag.objAbs sc = aag.subject ∧ ScAuxN aag sc σ
  | .invokeSchedContextUnbind sc => aag.objAbs sc = aag.subject ∧ ScAuxN aag sc σ
  | iv => ScInvAuth aag σ iv

theorem ScAuxN.carry {sc : ObjRef} {t0 : ObjRef} {σp : State Unit} (h : ScAuxN aag sc σ) (C : Carry t0 σ σp) :
    ScAuxN aag sc σp :=
  ⟨fun s k n hk hn x hx => by
    obtain ⟨s0, h0, ce⟩ := C.scB sc s k hk
    exact h.1 s0 k n h0 (ce.2.2.2.1 ▸ hn) x ((C.ntfn _ _).1 hx),
   fun s k r0 rs hk hr z hz => by
    obtain ⟨s0, h0, ce⟩ := C.scB sc s k hk
    exact h.2 s0 k r0 rs h0 (ce.2.2.2.2.2.2.1 ▸ hr) z ((C.reply _ _).1 hz)⟩

theorem ScInvAuthB.carry {t0 : ObjRef} {σp : State Unit} {i : SchedContextInvocation} (h : ScInvAuthB aag σ i)
    (C : Carry t0 σ σp) : ScInvAuthB aag σp i := by
  cases i with
  | invokeSchedContextConsumed sc => exact h
  | invokeSchedContextBind sc c => cases c <;> exact h
  | invokeSchedContextUnbindObject sc c =>
    cases c <;> first
      | exact h
      | exact ⟨h.1, ScAuxN.carry h.2 C⟩
  | invokeSchedContextUnbind sc => exact ⟨h.1, ScAuxN.carry h.2 C⟩
  | invokeSchedContextYieldTo sc => exact h

theorem ScInvAuthB.toOld {iv : SchedContextInvocation} (h : ScInvAuthB aag σ iv)
    (h1 : ∀ sc, iv ≠ .invokeSchedContextUnbind sc)
    (h2 : ∀ sc n b r, iv ≠ .invokeSchedContextUnbindObject sc (.notificationCap n b r)) : ScInvAuth aag σ iv := by
  cases iv with
  | invokeSchedContextUnbind sc => exact absurd rfl (h1 sc)
  | invokeSchedContextUnbindObject sc c =>
    cases c <;> first | exact h | exact absurd rfl (h2 _ _ _ _)
  | _ => exact h

theorem invokeSchedContext_fullB (hmq : aag.mayEditReadyQueues) {iv : SchedContextInvocation}
    {y : List Data × State Unit} (hp : PasRefined aag σ) (ha : ScInvAuthB aag σ iv)
    (hcur : aag.objAbs σ.curThread = aag.subject)
    (hpre : ∀ sc, iv = .invokeSchedContextYieldTo sc → YieldPre aag sc σ)
    (hrescur : ∀ sc, iv = .invokeSchedContextYieldTo sc → ∀ σ' (y : Unit × State Unit),
      y ∈ ((schedContextResume sc : SMonad Unit Unit) σ').1 → y.2.curThread = σ'.curThread)
    (h : y ∈ ((invokeSchedContext iv : SMonad Unit (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  by_cases e1 : ∃ sc, iv = .invokeSchedContextUnbind sc
  · obtain ⟨sc, rfl⟩ := e1
    exact invokeSchedContext_unbindN hmq hp ha.1 ha.2 h
  by_cases e2 : ∃ sc n b r, iv = .invokeSchedContextUnbindObject sc (.notificationCap n b r)
  · obtain ⟨sc, n, b, r, rfl⟩ := e2
    exact invokeSchedContext_unbindObjN hp ha.1 ha.2 h
  exact invokeSchedContext_full hmq hp
    (ha.toOld (fun sc e => e1 ⟨sc, e⟩) (fun sc n b r e => e2 ⟨sc, n, b, r, e⟩)) hcur hpre hrescur h

theorem decodeSchedContextBind_authB {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation} {s' : State Unit}
    (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextBind sc ex : SEMonad Unit SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuthB aag σ inv := by
  unfold decodeSchedContextBind at h
  obtain ⟨hne, h⟩ := bindE_when h
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  have hxo := hx c List.mem_cons_self
  cases c
  case threadCap t =>
    dH h; dL h; dW h; dL h; dW h; dL h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hxo.threadCap hp⟩
  case notificationCap p n b =>
    dH h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hxo.ntfn_reset hp, hsb _ _ _ List.mem_cons_self⟩
  all_goals (dH h; dL h; thr h)

theorem decodeSchedContextUnbindObject_authB {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation}
    {s' : State Unit} (hs : aag.objAbs sc = aag.subject) (hAux : ScAuxN aag sc σ)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextUnbindObject sc ex : SEMonad Unit SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuthB aag σ inv := by
  unfold decodeSchedContextUnbindObject at h
  obtain ⟨hne, h⟩ := bindE_when h
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  cases c
  case threadCap t =>
    dH h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  case notificationCap p n b =>
    dH h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hAux⟩
  all_goals (dH h; thr h)

set_option maxHeartbeats 800000 in
theorem decodeSchedContextInvocation_authB {label : Data} {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation}
    {s' : State Unit} (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject) (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hAux : ScAuxN aag sc σ)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex : SEMonad Unit SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuthB aag σ inv := by
  unfold decodeSchedContextInvocation at h
  generalize genInvocationType label = g at h
  by_cases e1 : g = .schedContextConsumed
  · subst e1
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  by_cases e2 : g = .schedContextBind
  · subst e2; exact decodeSchedContextBind_authB hp hs hx hsb h
  by_cases e3 : g = .schedContextUnbindObject
  · subst e3; exact decodeSchedContextUnbindObject_authB hs hAux h
  by_cases e4 : g = .schedContextYieldTo
  · subst e4
    unfold decodeSchedContextYieldTo at h
    dL h; dW h; dL h; dW h; dL h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  by_cases e5 : g = .schedContextUnbind
  · subst e5
    dL h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hAux⟩
  cases g <;> first
    | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3 | exact absurd rfl e4 | exact absurd rfl e5
    | (thr h)

/-- **SchedContext invocation** without `hNtfn`: `perform_schedContext` with `ScAuxN`. -/
theorem perform_schedContextB (hmq : aag.mayEditReadyQueues) {σp : State Unit} {t0 : ObjRef}
    (hp : PasRefined aag σ) (hpp : PasRefined aag σp)
    (C : Carry t0 σ σp) (hcur : aag.objAbs σ.curThread = aag.subject) {label : Data} {sc : ObjRef} {ex : List Cap}
    {inv : SchedContextInvocation} {s' : State Unit} (hs : aag.objAbs sc = aag.subject)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c) (hAux : ScAuxN aag sc σ)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy)
    (hpre : ∀ sc', inv = .invokeSchedContextYieldTo sc' → YieldPre aag sc' σp)
    (hrescur : ∀ sc', inv = .invokeSchedContextYieldTo sc' → ∀ σ' (y : Unit × State Unit),
      y ∈ ((schedContextResume sc' : SMonad Unit Unit) σ').1 → y.2.curThread = σ'.curThread)
    (hdec : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex :
      SEMonad Unit SchedContextInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeSchedContext inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, ha⟩ := decodeSchedContextInvocation_authB hp hs hx hAux hsb hdec
  unfold fl4PerformInvocation at h
  obtain ⟨a, ha'⟩ := arm_lift h
  exact invokeSchedContext_fullB hmq hpp (ha.carry C) (by rw [C.cur]; exact hcur) hpre hrescur ha'

section sc
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s'' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ)
  (h : (r, s'') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hl h

/-- **A SchedContext invocation** through a held SchedContext cap, with no `hNtfn`: the held context is not the idle
one (`hne` **[J, trivial]**: no cap names the idle context), `hYield` as before. -/
theorem decPost_schedContextB (hm : aag.mayEditReadyQueues) {sc : ObjRef} {k : Nat} (hc : cap = .schedContextCap sc k)
    (hne : sc ≠ idleScPtr) (hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp) :
    DecPost aag σ blocking calling donate r s'' := by
  refine decPost_ro F hl h fun oper ho σp C hcd hpp y hy => ?_
  subst hc
  unfold fl4DecodeInvocation at ho
  dsimp only at ho
  split at ho
  · exact absurd ho throw_no
  obtain ⟨inv, eo, hi⟩ := liftME_ok ho
  subst eo
  have hs : aag.objAbs sc = aag.subject :=
    (HeldOwned.of_slot LU.cap.own LU.cap.cap).schedContextCap F.pas
  have hx : ∀ c ∈ ex.map Prod.fst, HeldOwned aag σ c := fun c hcm => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hcm
    exact HeldOwned.of_slot (LU.extra x hx).own (LU.extra x hx).cap
  have hsb : ∀ n b R, Cap.notificationCap n b R ∈ ex.map Prod.fst →
      (aag.objAbs n, Auth.schedBind, aag.objAbs sc) ∈ aag.policy := fun n b R hm' => by
    obtain ⟨x, hx', ex'⟩ := List.mem_map.1 hm'
    have H := LU.extra x hx'
    rw [ex'] at H
    have edge : (aag.subject, Auth.ntfnBind, aag.objAbs n) ∈ aag.policy := by
      rw [← H.own]
      exact F.pas.objs _ _ _ (.caps x.2 _ n .ntfnBind H.cap (by simp [objRefsAc, objRefs])
        (by simp [capAuthConferred, capRightsToAuth]))
    rw [hs]
    exact PolicyWf.ntfnBind_sched F.pas.wf _ _ edge
  exact perform_schedContextB hm F.pas hpp C F.own hs hx (ScAuxN.of_inv F.ipc.q F.ipc.qr hne) hsb
    (fun sc' _ => hYield σp sc')
    (fun sc' _ σ' y hy' => (inferInstance : IsCT (schedContextResume sc' : SMonad Unit Unit)).ct σ' y hy') hi hy

end sc

/-- **`ArmRest`** without `hNtfn`: `armRest_of_facts` with `decPost_schedContextB` (`hne`: no cap names the idle context). -/
theorem armRest_of_factsB (F : ArmFacts aag σ) {blocking calling donate first : Bool} {cptr : CapRef}
    (hm : aag.mayEditReadyQueues) (hFR : FinRest aag FinK) (ha : ArchFinOk aag FinK) (HK : TcbHooks aag)
    (hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (hI0 : Inv0 σ) (hbs : BoundShape (sigSet σ) σ) (hQ : NtfnQueueBlockedA (sigSet σ) σ)
    (hne : ∀ sc : ObjRef, sc ≠ idleScPtr) (hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp)
    (hFl : ∀ (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit),
      x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1 → x.2.curThread = τ.curThread ∧
        ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc))
    (hNV : ∀ (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr))
      (buffer : Option ObjRef) (a : ArchCap), (∀ v, a ≠ ArchCap.vcpuCap v) → cap = .archObjectCap a →
      fl4LabelOf label = archL .armVCPUInjectIRQ →
      IsROE (fl4DecodeInvocation calling first label args cptr slot cap ex buffer : SEMonad Unit Fl4Invocation) ∧
      ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args cptr slot cap ex buffer :
        SEMonad Unit Fl4Invocation) σ).1) :
    ArmRest aag σ blocking calling donate first cptr := by
  intro label args slot cap ex buffer LU hr r s' h
  by_cases hL : fl4LabelOf label = archL .armVCPUInjectIRQ
  · cases cap with
    | archObjectCap a =>
      exact decPost_injArch F LU hL h hFl (fun a' hv hc => hNV label args slot _ ex buffer a' hv hc hL) rfl
    | _ => exact decPost_injNonArch F LU hL h hm (fun a e => by cases e) hI0 hbs hQ
  · rcases hr with ⟨p, b, R, rfl⟩ | ⟨t, rfl⟩ | ⟨sc, k, rfl⟩ | e
    · exact decPost_notification F LU hL h hm hI0 hbs hQ rfl
    · exact decPost_thread F LU hL h hm hFR ha HK rfl (fun c _ => hnw c)
    · exact decPost_schedContextB F LU hL h hm rfl (hne sc) hYield
    · exact absurd e hL

end

end Fl4ProofsA64.P4
