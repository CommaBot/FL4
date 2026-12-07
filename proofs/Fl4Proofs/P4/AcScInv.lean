/-
P4 (DESIGN.md §9), S2c, AArch64 (row c4): **`invokeSchedContext` keeps `Integrity` and `PasRefined`** (l4v
`invoke_sched_context_respects`, `invoke_sched_context_pas_refined`: MCS-new, no l4v counterpart).

Per arm (`P4/AcScLink` has the `PasRefined` / `Integrity` lemmas of one link write):
* `returnConsumed` (`Consumed`): the consumed-time write of the subject's context;
* `schedContextBindTcb` / `schedContextBindNtfn` (`Bind`): both ends written, the context and the thread owned by the
  subject; the new `schedBind` edge between two subject-owned objects is in the policy by `PolicyWf`; a notification is written
  with `reset` authority (`ntfn`, `troa_ntfn`) and the edge `(label ntfn, schedBind, label sc)` is a premise of the policy;
* `schedContextUnbindTcb` / `…Ntfn` / `…Reply` / `…AllTcbs` (`Unbind`, `UnbindObject`): the thread bound to the subject's
  context is written by the S0 clause `tcbSc` (the policy edge `(label sc, schedBind, label t)` that the bound link itself
  gives), the notification by `reset` authority, the head Reply by `replyScUnlink` (S0, `AcInvQrA.scStack`);
* `YieldTo`: see `P4/AcScYield`.
Authority (`ScInvAuth`, l4v `authorised_sched_context_inv`): the context is the subject's (a held context cap confers
`control`, `PolicyWf`'s first clause); a notification written needs `reset` authority from the subject.
No premises beyond `hmq` and `ScInvAuth`.
-/
import Fl4Proofs.P4.AcScLink
import Fl4Proofs.P4.AcInvQA
import Fl4Proofs.P4.AcSchedIV
import Fl4Proofs.P4.AcSignal1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem chainIP {σ σ1 σ2 : State Z} (h1 : Integrity aag σ σ1 ∧ PasRefined aag σ1)
    (h2 : Integrity aag σ1 σ2 ∧ PasRefined aag σ2) : Integrity aag σ σ2 ∧ PasRefined aag σ2 :=
  ⟨Integrity.trans h1.1 h2.1, h2.2⟩

theorem piv_run {α : Type} {m : SMonad Z α} (hm : PIV aag m) {σ : State Z} (hp : PasRefined aag σ) {y : α × State Z}
    (hy : y ∈ (m σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := hm σ hp y hy

theorem when_cases {c : Prop} [Decidable c] {m : SMonad Z Unit} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((NonDet.when c m : SMonad Z Unit) σ).1) : (¬ c ∧ y = ((), σ)) ∨ (c ∧ y ∈ (m σ).1) := by
  unfold NonDet.when at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inr ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inl ⟨hc, h⟩

theorem maybeM_cases {α : Type} {f : α → SMonad Z Unit} {o : Option α} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((NonDet.maybeM f o : SMonad Z Unit) σ).1) : (o = none ∧ y = ((), σ)) ∨ ∃ a, o = some a ∧ y ∈ (f a σ).1 := by
  cases o with
  | none => exact Or.inl ⟨rfl, h⟩
  | some a => exact Or.inr ⟨a, rfl, h⟩

theorem assertOpt_mem {α : Type} {o : Option α} {σ : State Z} {y : α × State Z}
    (h : y ∈ ((NonDet.assertOpt o : SMonad Z α) σ).1) : o = some y.1 ∧ y.2 = σ := by
  cases o with
  | none => simp [NonDet.assertOpt, NonDet.fail] at h
  | some a => simp [NonDet.assertOpt, NonDet.pure] at h; subst h; exact ⟨rfl, rfl⟩

theorem getSchedContext_mem {p : ObjRef} {σ : State Z} {y : SchedContext × State Z}
    (h : y ∈ ((getSchedContext p : SMonad Z SchedContext) σ).1) :
    ∃ n, σ.kheap p = some (.schedContext y.1 n) ∧ y.2 = σ := by
  unfold getSchedContext at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  cases ko with
  | schedContext sc n =>
    have e2 := pure_mem h1
    subst e2
    exact ⟨n, hk, rfl⟩
  | _ => simp [NonDet.fail] at h1

theorem getScObjRef_memC {f : SchedContext → Option ObjRef} {p : ObjRef} {σ : State Z} {y : Option ObjRef × State Z}
    (h : y ∈ ((getScObjRef f p : SMonad Z (Option ObjRef)) σ).1) :
    ∃ s n, σ.kheap p = some (.schedContext s n) ∧ y = (f s, σ) := by
  unfold getScObjRef at h
  obtain ⟨⟨s0, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n, hk, e⟩ := getSchedContext_mem hy1
  simp only at hk e
  subst e
  have e2 := pure_mem h1
  subst e2
  exact ⟨s0, n, hk, rfl⟩

theorem getSimpleKo_reply {p : ObjRef} {σ : State Z} {y : Reply × State Z}
    (h : y ∈ ((getSimpleKo KernelObject.reply p : SMonad Z Reply) σ).1) :
    σ.kheap p = some (.reply y.1) ∧ y.2 = σ := by
  unfold getSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  cases hpi : partialInv KernelObject.reply ko with
  | none => simp [hpi, NonDet.fail] at h2
  | some e =>
    simp only [hpi] at h2
    have : y = (e, s1) := h2
    subst this
    refine ⟨?_, rfl⟩
    rw [hk]
    exact congrArg some (partialInv_spec hpi).symm

theorem setSimpleKo_reply {p : ObjRef} {n' : Reply} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((setSimpleKo KernelObject.reply p n' : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap p = some (.reply n) ∧ y = ((), updHeap σ p (.reply n')) := by
  unfold setSimpleKo at h
  obtain ⟨⟨ko, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨ko', hk, e⟩ := getObject_memC hy1
  have e' : ko = ko' ∧ s1 = σ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hy2' : y2 = ((), s1) := hy2.2
  subst hy2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have hy3' : y3 = ((), s1) := hy3.2
  have hne := hy3.1
  subst hy3'
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨old, hold, e4⟩ := setObject_memC h3
  refine ⟨a, ?_, e4⟩
  rw [hk]
  exact congrArg some (partialInv_spec ha).symm

theorem setReplySc_mem {p : ObjRef} {new : Option ObjRef} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((setReplyObjRef replyScUpdate p new : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap p = some (.reply n) ∧
      y = ((), updHeap σ p (.reply { n with replySc := new })) := by
  unfold setReplyObjRef updateSkObjRef at h
  obtain ⟨⟨n, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk, e⟩ := getSimpleKo_reply hy1
  simp only at hk e
  subst e
  obtain ⟨n0, hk0, e0⟩ := setSimpleKo_reply h1
  refine ⟨n, hk, ?_⟩
  rw [e0]
  rfl


theorem setNtfnSc_mem {p : ObjRef} {new : Option ObjRef} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((setNtfnObjRef ntfnScUpdate p new : SMonad Z Unit) σ).1) :
    ∃ n, σ.kheap p = some (.notification n) ∧
      y = ((), updHeap σ p (.notification { n with ntfnSc := new })) := by
  unfold setNtfnObjRef updateSkObjRef at h
  obtain ⟨⟨n, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hk, e⟩ := getSimpleKo_ntfn hy1
  simp only at hk e
  subst e
  obtain ⟨n0, hk0, e0⟩ := setSimpleKo_ntfn h1
  refine ⟨n, hk, ?_⟩
  rw [e0]
  rfl


/-! ## The write steps -/

/-- `setTcbObjRef tcbSchedContextUpdate`: the thread's own write, or a write with `schedBind` authority to its label (S0 `tcbSc`);
a new context needs its `schedBind` edge in the policy. -/
theorem tcbSc_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {t : ObjRef} {v : Option ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ)
    (hauth : aag.objAbs t = aag.subject ∨ aag.hasAuthToLabel {aag.subject} Auth.schedBind (aag.objAbs t))
    (hv : ∀ sc, v = some sc → (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (h : y ∈ ((setTcbObjRef tcbSchedContextUpdate t v : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold setTcbObjRef at h
  obtain ⟨x, hk, rfl⟩ := threadSet_memT h
  refine ⟨Integrity.of_updAtomic hmq hk trivial trivial (fun hw => rfl) ?_, hp.of_tcbScSet hk ?_⟩
  · refine Relation.ReflTransGen.single ?_
    rcases hauth with ho | ha
    · exact IntegrityAtomic.lrefl _ _ (by rw [ho]; rfl)
    · exact IntegrityAtomic.tcbSc x v (Or.inl ha)
  · refine ⟨rfl, Or.inl rfl, Or.inl rfl, ?_, Or.inl rfl⟩
    cases v with
    | none => exact Or.inr (Or.inl rfl)
    | some sc => exact Or.inr (Or.inr ⟨sc, rfl, hv sc rfl⟩)

/-- An update of a subject-owned scheduling context; a new `scTcb` needs its `schedBind` edge in the policy. -/
theorem updateSc_link_step {σ : State Z} {p : ObjRef} {f : SchedContext → SchedContext} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs p = aag.subject)
    (hf : ∀ s t, (f s).scTcb = some t → s.scTcb = some t ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (h : y ∈ ((updateSchedContext p f : SMonad Z Unit) σ).1)
    (hr : ∀ s, ∀ r ∈ (f s).scReplies, r ∈ s.scReplies ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs r) ∈ aag.policy := by
      intro s r h; exact Or.inl (by first | exact h | simp_all))
    (hy : ∀ s t, (f s).scYieldFrom = some t → s.scYieldFrom = some t ∨
        (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy := by
      intro s t h; exact Or.inl (by first | exact h | simp_all)) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨s, n, hk, rfl⟩ := updateSchedContext_mem h
  exact ⟨Integrity.of_scUpd σ p s _ n hk (IntegrityAtomic.lrefl _ _ (by rw [hown]; rfl)),
    hp.of_scLink hk (hf s) (hr s) (hy s)⟩

/-- `setScObjRef`: the same, for a record-field update. -/
theorem setSc_link_step {α : Type} {f : (α → α) → SchedContext → SchedContext} {σ : State Z} {p : ObjRef} {v : α}
    {y : Unit × State Z} (hp : PasRefined aag σ) (hown : aag.objAbs p = aag.subject)
    (hf : ∀ s t, (f (fun _ => v) s).scTcb = some t → s.scTcb = some t ∨
      (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy)
    (h : y ∈ ((setScObjRef f p v : SMonad Z Unit) σ).1)
    (hr : ∀ s, ∀ r ∈ (f (fun _ => v) s).scReplies, r ∈ s.scReplies ∨ (aag.objAbs p, Auth.schedBind, aag.objAbs r) ∈ aag.policy := by
      intro s r h; exact Or.inl (by first | exact h | simp_all))
    (hy : ∀ s t, (f (fun _ => v) s).scYieldFrom = some t → s.scYieldFrom = some t ∨
        (aag.objAbs p, Auth.schedBind, aag.objAbs t) ∈ aag.policy := by
      intro s t h; exact Or.inl (by first | exact h | simp_all)) : Integrity aag σ y.2 ∧ PasRefined aag y.2 :=
  updateSc_link_step hp hown hf h hr hy

/-- A notification's scheduling-context link written with `reset` authority from the subject; a new link needs its
`schedBind` edge in the policy. -/
theorem ntfnSc_step {σ : State Z} {n : ObjRef} {v : Option ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hres : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hv : ∀ sc, v = some sc → (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (h : y ∈ ((setNtfnObjRef ntfnScUpdate n v : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨ntf, hk, rfl⟩ := setNtfnSc_mem h
  exact ⟨Integrity.of_ntfnUpd σ n ntf _ .reset hk (by simp) hres, hp.of_ntfnScUpd hk fun sc hsc => Or.inr (hv sc hsc)⟩

/-- A Reply's scheduling-context link dropped: nothing to do if it is already `none`, and the S0 clause `replyScUnlink`
for a link to a context of the subject. -/
theorem replySc_none_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {r sc : ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject)
    (hr : ∀ z, σ.kheap r = some (.reply z) → z.replySc = some sc ∨ z.replySc = none)
    (h : y ∈ ((setReplyObjRef replyScUpdate r none : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨z, hk, rfl⟩ := setReplySc_mem h
  refine ⟨?_, hp.of_replyUpd hk rfl⟩
  rcases hr z hk with hz | hz
  · refine Integrity.of_updAtomic hmq hk trivial trivial (fun hw => rfl) (Relation.ReflTransGen.single ?_)
    exact IntegrityAtomic.replyScUnlink z sc hz (by rw [hown]; exact ⟨aag.subject, rfl, hp.wf.2.1 _⟩)
  · have : ({ z with replySc := none } : Reply) = z := by cases z; simp_all
    rw [this]
    have hu : updHeap σ r (.reply z) = σ := by
      simp only [updHeap]; congr; funext x; by_cases hx : x = r
      · subst hx; simp [hk]
      · simp [Function.update_of_ne hx]
    rw [hu]; exact Integrity.refl _ _


theorem piv_fc (hmq : aag.mayEditReadyQueues) {α : Type} (m : SMonad Z α) [h : IsFC m] : PIV aag m :=
  IV.ofFC hmq h.fc

/-- A frame-constant step keeps `Integrity` and `PasRefined`, and gives its `FrameC`. -/
theorem fc_step (hmq : aag.mayEditReadyQueues) {α : Type} {m : SMonad Z α} [h : IsFC m] {σ : State Z} {y : α × State Z}
    (hp : PasRefined aag σ) (hy : y ∈ (m σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ FrameC σ y.2 :=
  ⟨Integrity.of_frameC (h.fc σ y hy) hmq, PasRefined.of_frameC hp (h.fc σ y hy), h.fc σ y hy⟩

/-! ## Facts the multi-step `Unbind` needs in its intermediate states

`ScAux aag sc σ`: the notification bound to `sc` may be written by the subject, and the head Reply of `sc`'s stack points
back at `sc` (or at nothing). It holds at the entry state (`AcInvQrA.scStack` and the invocation's authority) and is kept by
every step before the write that uses it. -/

def ScAux (aag : PASX L) (sc : ObjRef) (σ : State Z) : Prop :=
  (∀ s k n, σ.kheap sc = some (.schedContext s k) → s.scNtfn = some n →
    (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) ∧
  (∀ s k r0 rs, σ.kheap sc = some (.schedContext s k) → s.scReplies = r0 :: rs →
    ∀ z : Reply, σ.kheap r0 = some (.reply z) → z.replySc = some sc ∨ z.replySc = none)

theorem FrameC.sc_back {σ σ' : State Z} (F : FrameC σ σ') {sc : ObjRef} {s' : SchedContext} {k : Nat}
    (hk : σ'.kheap sc = some (.schedContext s' k)) : ∃ s, σ.kheap sc = some (.schedContext s k) ∧ ChargeEq s s' := by
  rcases F.kheap sc with e | ⟨s, n, s'', h1, h2, h3⟩
  · exact ⟨s', by rw [← e]; exact hk, ChargeEq.refl _⟩
  · rw [h2] at hk
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj hk)
    exact ⟨s, h1, h3⟩

theorem FrameC.reply_back {σ σ' : State Z} (F : FrameC σ σ') {r : ObjRef} {z : Reply}
    (hk : σ'.kheap r = some (.reply z)) : σ.kheap r = some (.reply z) := by
  rcases F.kheap r with e | ⟨s, n, s'', h1, h2, h3⟩
  · rw [← e]; exact hk
  · rw [h2] at hk; cases hk

theorem ScAux.of_frameC {sc : ObjRef} {σ σ' : State Z} (h : ScAux aag sc σ) (F : FrameC σ σ') : ScAux aag sc σ' := by
  refine ⟨fun s k n hk hn => ?_, fun s k r0 rs hk hrs z hz => ?_⟩
  · obtain ⟨s0, hk0, -, -, -, hn', -, -, -, -⟩ := F.sc_back hk
    exact h.1 s0 k n hk0 (hn'.symm.trans hn)
  · obtain ⟨s0, hk0, -, -, -, -, -, -, hr', -⟩ := F.sc_back hk
    exact h.2 s0 k r0 rs hk0 (hr'.symm.trans hrs) z (F.reply_back hz)

/-- A write of an object that is neither a scheduling context nor a Reply keeps `ScAux`. -/
theorem ScAux.of_updOther {sc : ObjRef} {σ : State Z} (h : ScAux aag sc σ) {p : ObjRef} {ko : KernelObject}
    (h1 : ∀ s k, ko ≠ .schedContext s k) (h2 : ∀ z, ko ≠ .reply z) : ScAux aag sc (updHeap σ p ko) := by
  have trSc : ∀ q s k, (updHeap σ p ko).kheap q = some (.schedContext s k) → σ.kheap q = some (.schedContext s k) := by
    intro q s k hq
    by_cases hqp : q = p
    · subst hqp
      simp only [updHeap, Function.update_self, Option.some.injEq] at hq
      exact absurd hq (h1 s k)
    · simpa [updHeap, Function.update_of_ne hqp] using hq
  have trR : ∀ q z, (updHeap σ p ko).kheap q = some (.reply z) → σ.kheap q = some (.reply z) := by
    intro q z hq
    by_cases hqp : q = p
    · subst hqp
      simp only [updHeap, Function.update_self, Option.some.injEq] at hq
      exact absurd hq (h2 z)
    · simpa [updHeap, Function.update_of_ne hqp] using hq
  exact ⟨fun s k n hk hn => h.1 s k n (trSc _ _ _ hk) hn,
    fun s k r0 rs hk hrs z hz => h.2 s k r0 rs (trSc _ _ _ hk) hrs z (trR _ _ hz)⟩

/-- A write of a scheduling context that keeps its reply stack and keeps or clears its notification keeps `ScAux`. -/
theorem ScAux.of_updSc {sc : ObjRef} {σ : State Z} (h : ScAux aag sc σ) {p : ObjRef} {s s' : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext s n)) (hr : s'.scReplies = s.scReplies)
    (hn : s'.scNtfn = none ∨ s'.scNtfn = s.scNtfn) : ScAux aag sc (updHeap σ p (.schedContext s' n)) := by
  refine ⟨fun s1 k n1 hk1 hn1 => ?_, fun s1 k r0 rs hk1 hrs z hz => ?_⟩
  · by_cases hq : sc = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hk1
      obtain ⟨rfl, rfl⟩ := hk1
      rcases hn with hn | hn
      · rw [hn] at hn1; cases hn1
      · exact h.1 s n n1 hk (by rwa [hn] at hn1)
    · exact h.1 s1 k n1 (by simpa [updHeap, Function.update_of_ne hq] using hk1) hn1
  · have hr0 : r0 ≠ p := by intro e; subst e; simp [updHeap] at hz
    have hz' : σ.kheap r0 = some (.reply z) := by simpa [updHeap, Function.update_of_ne hr0] using hz
    by_cases hq : sc = p
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hk1
      obtain ⟨rfl, rfl⟩ := hk1
      exact h.2 s n r0 rs hk (by rwa [hr] at hrs) z hz'
    · exact h.2 s1 k r0 rs (by simpa [updHeap, Function.update_of_ne hq] using hk1) hrs z hz'

/-! ## The operations -/

/-- `doUnbindNtfnSc`: the notification written with `reset` authority, then the subject's context. -/
theorem doUnbindNtfnSc_step {σ : State Z} {n sc : ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (hres : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (h : y ∈ ((doUnbindNtfnSc n sc : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ (ScAux aag sc σ → ScAux aag sc y.2) := by
  unfold doUnbindNtfnSc at h
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  have I1 := ntfnSc_step hp hres (fun sc' h => by simp at h) hy1
  have I2 := setSc_link_step I1.2 hown (fun s t' ht' => Or.inl ht') h1
  refine ⟨Integrity.trans I1.1 I2.1, I2.2, fun ha => ?_⟩
  obtain ⟨ntf, hk, e1⟩ := setNtfnSc_mem hy1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  have A1 := ScAux.of_updOther ha (p := n) (ko := .notification { ntf with ntfnSc := none }) (fun _ _ h => by cases h)
    (fun _ h => by cases h)
  obtain ⟨s, n0, hks, rfl⟩ := updateSchedContext_mem h1
  exact ScAux.of_updSc A1 hks rfl (Or.inl rfl)

/-- `schedContextUnbindNtfn`. -/
theorem schedContextUnbindNtfn_step {σ : State Z} {sc : ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (haux : ScAux aag sc σ)
    (h : y ∈ ((schedContextUnbindNtfn sc : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ (ScAux aag sc σ → ScAux aag sc y.2) := by
  unfold schedContextUnbindNtfn at h
  obtain ⟨⟨o, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨s0, n0, hk0, e1⟩ := getScObjRef_memC hy1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  rcases maybeM_cases h1 with ⟨_, rfl⟩ | ⟨n, hno, hy⟩
  · exact ⟨Integrity.refl _ _, hp, id⟩
  · exact doUnbindNtfnSc_step hp hown (haux.1 s0 n0 n hk0 hno) hy

/-- `schedContextBindNtfn`: needs the `schedBind` edge `(label ntfn, label sc)` in the policy and `reset` to the notification. -/
theorem schedContextBindNtfn_step {σ : State Z} {sc n : ObjRef} {y : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (hres : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy)
    (hedge : (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (h : y ∈ ((schedContextBindNtfn sc n : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold schedContextBindNtfn at h
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  have I1 := ntfnSc_step hp hres (fun sc' h => by cases h; exact hedge) hy1
  exact chainIP I1 (setSc_link_step I1.2 hown (fun s t' ht' => Or.inl ht') h1)

/-- `schedContextUnbindTcb`: the bound thread is written through the policy edge its own link gives. -/
theorem schedContextUnbindTcb_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {sc : ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject)
    (h : y ∈ ((schedContextUnbindTcb sc : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ (ScAux aag sc σ → ScAux aag sc y.2) := by
  unfold schedContextUnbindTcb at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at hk0 e1
  subst e1
  obtain ⟨⟨tptr, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨ht, e2⟩ := assertOpt_mem hy2
  simp only at ht e2
  subst e2
  have hedge : (aag.subject, Auth.schedBind, aag.objAbs tptr) ∈ aag.policy := by
    rw [← hown]; exact hp.objs sc .schedBind tptr (StateObjsToPolicy.scTcb sc tptr ⟨s0, n0, hk0, ht⟩)
  have hauth : aag.hasAuthToLabel {aag.subject} Auth.schedBind (aag.objAbs tptr) := ⟨aag.subject, rfl, hedge⟩
  obtain ⟨⟨c, σ3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨I3, P3, F3⟩ := fc_step hmq hp hy3
  obtain ⟨⟨u4, σ4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨I4, P4, F4⟩ := fc_step hmq P3 hy4
  obtain ⟨⟨u5, σ5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, F5⟩ := fc_step hmq P4 hy5
  obtain ⟨⟨u6, σ6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, F6⟩ := fc_step hmq P5 hy6
  obtain ⟨⟨u7, σ7⟩, hy7, h7⟩ := bind_mem h6
  have I7 := tcbSc_step hmq P6 (Or.inr hauth) (fun sc' h => by simp at h) hy7
  have I8 := setSc_link_step I7.2 hown (fun s t' ht' => by simp [scTcbUpdate] at ht') h7
  refine ⟨Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6 (Integrity.trans I7.1 I8.1)))),
    I8.2, fun ha => ?_⟩
  have A6 := (((ha.of_frameC F3).of_frameC F4).of_frameC F5).of_frameC F6
  unfold setTcbObjRef at hy7
  obtain ⟨x, hkx, e7⟩ := threadSet_memT hy7
  obtain ⟨-, rfl⟩ := Prod.mk.inj e7
  have A7 := ScAux.of_updOther A6 (p := tptr) (ko := .tcb (tcbSchedContextUpdate (fun _ => none) x)) (fun _ _ h => by cases h)
    (fun _ h => by cases h)
  obtain ⟨s, n8, hks, rfl⟩ := updateSchedContext_mem h7
  exact ScAux.of_updSc A7 hks rfl (Or.inr rfl)

/-- `schedContextBindTcb`: both ends are the subject's; the new edge between them is in the policy by `PolicyWf`. -/
theorem schedContextBindTcb_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {sc t : ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hsc : aag.objAbs sc = aag.subject) (ht : aag.objAbs t = aag.subject)
    (h : y ∈ ((schedContextBindTcb sc t : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold schedContextBindTcb at h
  have hedge : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy := by rw [hsc, ht]; exact hp.wf.2.1 _
  obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
  have I1 := tcbSc_step hmq hp (Or.inl ht) (fun sc' h => by cases Option.some.inj h; exact hedge) hy1
  obtain ⟨⟨u2, σ2⟩, hy2, h2⟩ := bind_mem h1
  have I2 := chainIP I1 (setSc_link_step I1.2 hsc
    (fun s t' ht' => Or.inr (by cases Option.some.inj ht'; exact hedge)) hy2)
  obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
  have I3 := chainIP I2 (piv_run (piv_fc hmq _) I2.2 hy3)
  obtain ⟨⟨u4, σ4⟩, hy4, h4⟩ := bind_mem h3
  have I4 := chainIP I3 (piv_run (schedContextResume_piv hmq _) I3.2 hy4)
  obtain ⟨⟨u5, σ5⟩, hy5, h5⟩ := bind_mem h4
  have I5 := chainIP I4 (piv_run (PIV.gets _) I4.2 hy5)
  exact chainIP I5 (piv_run (PIV.when _ fun _ => PIV.bind (tcbSchedAction_piv hmq _ _) fun _ =>
    rescheduleRequired_piv hmq) I5.2 h5)

theorem unless_cases {c : Prop} [Decidable c] {m : SMonad Z Unit} {σ : State Z} {y : Unit × State Z}
    (h : y ∈ ((NonDet.«unless» c m : SMonad Z Unit) σ).1) : (c ∧ y = ((), σ)) ∨ (¬ c ∧ y ∈ (m σ).1) := by
  unfold NonDet.«unless» at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact Or.inr ⟨hc, h⟩

/-- `schedContextUnbindReply`: the head Reply's link to the subject's context is dropped (`replyScUnlink`); the stack is
cleared. -/
theorem schedContextUnbindReply_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {sc : ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject) (haux : ScAux aag sc σ)
    (h : y ∈ ((schedContextUnbindReply sc : SMonad Z Unit) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold schedContextUnbindReply NonDet.liftM at h
  obtain ⟨⟨replies, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨⟨s0, σa⟩, hya, ha⟩ := bind_mem hy1
  obtain ⟨n0, hk0, ea⟩ := getSchedContext_mem hya
  simp only at hk0 ea
  subst ea
  have eb := pure_mem ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eb
  rcases unless_cases h1 with ⟨hnil, rfl⟩ | ⟨hne, hy⟩
  · exact ⟨Integrity.refl _ _, hp⟩
  · obtain ⟨⟨u1, σ2⟩, hy2, h2⟩ := bind_mem hy
    cases hrep : s0.scReplies with
    | nil => exact absurd hrep hne
    | cons r0 rs =>
      have I1 := replySc_none_step hmq hp hown (fun z hz => haux.2 s0 n0 r0 rs hk0 hrep z hz)
        (by simpa [the, hrep] using hy2)
      exact chainIP I1 (setSc_link_step I1.2 hown (fun s t' ht' => Or.inl ht') h2
        (fun s r hr' => absurd hr' (by simp [scRepliesUpdate])))

/-- `schedContextUnbindAllTcbs`. -/
theorem schedContextUnbindAllTcbs_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {sc : ObjRef} {y : Unit × State Z}
    (hp : PasRefined aag σ) (hown : aag.objAbs sc = aag.subject)
    (h : y ∈ ((schedContextUnbindAllTcbs sc : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ (ScAux aag sc σ → ScAux aag sc y.2) := by
  unfold schedContextUnbindAllTcbs at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at e1
  subst e1
  obtain ⟨⟨isc, σ2⟩, hy2, h2⟩ := bind_mem h1
  have e2 := (Prod.mk.inj (show (isc, σ2) = (_, _) from hy2)).2
  subst e2
  rcases when_cases h2 with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ⟨Integrity.refl _ _, hp, id⟩
  · exact schedContextUnbindTcb_step hmq hp hown hy

/-- `schedContextUpdateConsumed`: the consumed-time write of the subject's context. -/
theorem schedContextUpdateConsumed_step {σ : State Z} {sc : ObjRef} {y : Time × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject)
    (h : y ∈ ((schedContextUpdateConsumed sc : SMonad Z Time) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold schedContextUpdateConsumed at h
  obtain ⟨⟨s0, σ1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨n0, hk0, e1⟩ := getSchedContext_mem hy1
  simp only at e1
  subst e1
  obtain ⟨⟨c, σ2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_mem hy2)
  by_cases hc : maxTicksToUs ≤ s0.scConsumed
  · rw [if_pos hc] at h2
    obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
    have I3 := setSc_link_step hp hown (fun s t' ht' => Or.inl ht') hy3
    have e3 := pure_mem h3
    subst e3
    exact I3
  · rw [if_neg hc] at h2
    obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
    have I3 := setSc_link_step hp hown (fun s t' ht' => Or.inl ht') hy3
    have e3 := pure_mem h3
    subst e3
    exact I3

theorem returnConsumed_step {σ : State Z} {sc : ObjRef} {y : List Data × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs sc = aag.subject) (h : y ∈ ((returnConsumed sc : SMonad Z (List Data)) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold returnConsumed at h
  obtain ⟨⟨c, σ1⟩, hy1, h1⟩ := bind_mem h
  have I1 := schedContextUpdateConsumed_step hp hown hy1
  have e1 := pure_mem h1
  subst e1
  exact I1

/-! ## The dispatcher -/

/-- `ScAux` at the entry state: the Reply stack facts come from `AcInvQrA.scStack`; the notification authority is the
invocation's. -/
theorem ScAux.of_inv {sc : ObjRef} {σ : State Unit} (hqr : AcInvQrA σ)
    (hn : ∀ s k n, σ.kheap sc = some (.schedContext s k) → s.scNtfn = some n →
      (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy) : ScAux aag sc σ :=
  ⟨hn, fun s k r0 rs hk hrs z hz => by
    obtain ⟨-, hall⟩ := hqr.scStack sc s k hk
    obtain ⟨z', hz', hrs'⟩ := hall r0 (by rw [hrs]; simp)
    rw [hz] at hz'
    obtain rfl := KernelObject.reply.inj (Option.some.inj hz')
    left; rw [hrs']; simp [hrs]⟩

/-- **The authority of a scheduling-context invocation** (l4v `authorised_sched_context_inv`): the context is the subject's
(a held scheduling-context cap confers `control`, so by `PolicyWf` its label is the subject); a bound thread is the
subject's; a notification written needs `reset` from the subject and, for a bind, the `schedBind` edge from its label to the
context; `ScAux` for the multi-step `Unbind` (the notification bound to the context is writable, the head Reply points back). -/
def ScInvAuth (aag : PASX L) (σ : State Z) : SchedContextInvocation → Prop
  | .invokeSchedContextConsumed sc => aag.objAbs sc = aag.subject
  | .invokeSchedContextBind sc (.threadCap t) => aag.objAbs sc = aag.subject ∧ aag.objAbs t = aag.subject
  | .invokeSchedContextBind sc (.notificationCap n _ _) => aag.objAbs sc = aag.subject ∧
      (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy ∧ (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy
  | .invokeSchedContextBind _ _ => False
  | .invokeSchedContextUnbindObject sc (.threadCap _) => aag.objAbs sc = aag.subject
  | .invokeSchedContextUnbindObject sc (.notificationCap _ _ _) => aag.objAbs sc = aag.subject ∧ ScAux aag sc σ
  | .invokeSchedContextUnbindObject _ _ => False
  | .invokeSchedContextUnbind sc => aag.objAbs sc = aag.subject ∧ ScAux aag sc σ
  | .invokeSchedContextYieldTo sc => aag.objAbs sc = aag.subject

/-- **`invokeSchedContext` keeps `Integrity` and `PasRefined`**, given the yield arm (`hyield`: `P4/AcScYield`). -/
theorem invokeSchedContext_step (hmq : aag.mayEditReadyQueues) {σ : State Z} {iv : SchedContextInvocation}
    {y : List Data × State Z} (hp : PasRefined aag σ) (ha : ScInvAuth aag σ iv)
    (hyield : ∀ sc, iv = .invokeSchedContextYieldTo sc → ∀ y, y ∈ ((schedContextYieldTo sc : SMonad Z (List Data)) σ).1 →
      Integrity aag σ y.2 ∧ PasRefined aag y.2)
    (h : y ∈ ((invokeSchedContext iv : SMonad Z (List Data)) σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  cases iv with
  | invokeSchedContextConsumed sc => exact returnConsumed_step hp ha h
  | invokeSchedContextBind sc cap =>
    cases cap with
    | threadCap t =>
      obtain ⟨hsc, ht⟩ := ha
      simp only [invokeSchedContext] at h
      obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
      have I1 := schedContextBindTcb_step hmq hp hsc ht hy1
      have e := pure_mem h1
      subst e
      exact I1
    | notificationCap n b r =>
      obtain ⟨hsc, hres, hedge⟩ := ha
      simp only [invokeSchedContext] at h
      obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
      have I1 := schedContextBindNtfn_step hp hsc hres hedge hy1
      have e := pure_mem h1
      subst e
      exact I1
    | _ => exact ha.elim
  | invokeSchedContextUnbindObject sc cap =>
    cases cap with
    | threadCap t =>
      simp only [invokeSchedContext] at h
      obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
      have I1 := schedContextUnbindTcb_step hmq hp ha hy1
      have e := pure_mem h1
      subst e
      exact ⟨I1.1, I1.2.1⟩
    | notificationCap n b r =>
      obtain ⟨hown, haux⟩ := ha
      simp only [invokeSchedContext] at h
      obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
      have I1 := schedContextUnbindNtfn_step hp hown haux hy1
      have e := pure_mem h1
      subst e
      exact ⟨I1.1, I1.2.1⟩
    | _ => exact ha.elim
  | invokeSchedContextUnbind sc =>
    obtain ⟨hown, haux⟩ := ha
    simp only [invokeSchedContext] at h
    obtain ⟨⟨u1, σ1⟩, hy1, h1⟩ := bind_mem h
    obtain ⟨I1, P1, A1⟩ := schedContextUnbindAllTcbs_step hmq hp hown hy1
    obtain ⟨⟨u2, σ2⟩, hy2, h2⟩ := bind_mem h1
    obtain ⟨I2, P2, A2⟩ := schedContextUnbindNtfn_step P1 hown (A1 haux) hy2
    obtain ⟨⟨u3, σ3⟩, hy3, h3⟩ := bind_mem h2
    have I3 := schedContextUnbindReply_step hmq P2 hown (A2 (A1 haux)) hy3
    have e := pure_mem h3
    subst e
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3.1), I3.2⟩
  | invokeSchedContextYieldTo sc => exact hyield sc rfl y (by simpa [invokeSchedContext] using h)

end

end Fl4Proofs.P4
