/-
P4 (DESIGN.md §9), S1b, AArch64: **the `cancelIpc` of a receive-blocked bound thread, with the thread deferred**
(`NotRecvBound`'s retirement, part (a)). A signal wakes the thread `T` bound to a notification `n` that waits on an
endpoint `e`: `tcbEpDequeue`, `replyUnlinkTcb`, `setThreadState T inactive` (an intermediate TCB no `IntegrityAtomic`
covers, so `T` is the deferred thread of S3a's `SendK`). The endpoint is rewritten by `epUnblock` (the subject may notify
the bound `n`, and `T`'s label receives on `n` and on `e`), the Reply object by `replyUnlinkRecv` with the label of `n`.
No [J]/[P]/[W] premises beyond the policy edges each lemma names.
-/
import Fl4ProofsA64.P4.AcIpcTmo
import Fl4ProofsA64.P4.AcIpcReply

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- **`tcbEpDequeue` of a thread of another label** (`epUnblock`): the endpoint is rewritten, everything else is
kept. -/
theorem SendK.epDequeueUnblock (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {t e n : ObjRef} {tl : L}
    (hnot : aag.hasAuthTo {aag.subject} .notify n) (hn : (tl, .receive, aag.objAbs n) ∈ aag.policy)
    (he : (tl, .receive, aag.objAbs e) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((tcbEpDequeue t e : SMonad Z Unit) σ).1) :
    e ≠ p ∧ (∃ oe, σ.kheap e = some (.endpoint oe)) ∧ SendK aag σ0 p B x.2 ∧ ∃ ep', x.2 = updHeap σ e (.endpoint ep') := by
  unfold tcbEpDequeue at h
  obtain ⟨⟨e0, s1⟩, h1, h2⟩ := bind_mem h
  have g1 := getSimpleKo_val KernelObject.endpoint (show (e0, s1) ∈ ((getSimpleKo KernelObject.endpoint e :
    SMonad Z Endpoint) σ).1 from h1)
  have es1 : s1 = σ := g1.2
  have hep : e ≠ p := fun ee => by
    obtain ⟨t', ht'⟩ := k.tcbp
    have := g1.1
    rw [ee, ht'] at this
    cases this
  rw [es1] at h2
  obtain ⟨⟨q0, s2⟩, h3, h4⟩ := bind_mem h2
  have es2 : s2 = σ := (Prod.mk.inj (pure_mem h3)).2
  rw [es2] at h4
  obtain ⟨⟨u, s3⟩, h5, h6⟩ := bind_mem h4
  have es3 : s3 = σ := (Prod.mk.inj (assert_memS h5).2).2
  rw [es3] at h6
  obtain ⟨⟨q1, s4⟩, h7, h8⟩ := bind_mem h6
  have es4 : s4 = σ := (Prod.mk.inj (pure_mem h7)).2
  rw [es4] at h8
  obtain ⟨⟨ep1, s5⟩, h9, h10⟩ := bind_mem h8
  have es5 : s5 = σ := (Prod.mk.inj (pure_mem h9)).2
  rw [es5] at h10
  change x ∈ ((setSimpleKo KernelObject.endpoint e ep1 : SMonad Z Unit) σ).1 at h10
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint h10
  have ex2 : x.2 = updHeap σ e (.endpoint ep1) := by rw [ex]
  refine ⟨hep, ⟨old, hold⟩, ?_, ep1, ex2⟩
  rw [ex2]
  exact k.write hm hold trivial trivial (fun _ => rfl) rfl (PasRefined.of_epWrite k.pas hold)
    (fun e' => absurd e' hep) (fun _ => IntegrityAtomic.epUnblock old _ tl n hn he hnot)

/-- An object is kept, or (a scheduling context) only its charge fields change. -/
def NE (o o' : Option KernelObject) : Prop := o' = o ∨ ChargeUpd o o'

theorem NE.refl (o : Option KernelObject) : NE o o := Or.inl rfl

theorem NE.trans {a b c : Option KernelObject} (h1 : NE a b) (h2 : NE b c) : NE a c := by
  rcases h1 with e1 | ⟨sc, n, sc', a1, b1, c1⟩
  · rcases h2 with e2 | u2
    · exact Or.inl (e2.trans e1)
    · rw [e1] at u2; exact Or.inr u2
  · rcases h2 with e2 | ⟨sc2, n2, sc3, a2, b2, c2⟩
    · exact Or.inr ⟨sc, n, sc', a1, by rw [e2]; exact b1, c1⟩
    · rw [b1] at a2
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at a2
      obtain ⟨rfl, rfl⟩ := a2
      exact Or.inr ⟨sc, n, sc3, a1, b2, c1.trans c2⟩

/-- An object is kept, or a scheduling context stays a scheduling context. -/
def KK (o o' : Option KernelObject) : Prop :=
  o' = o ∨ ∃ s m s' m', o = some (.schedContext s m) ∧ o' = some (.schedContext s' m')

theorem NE.kk {o o' : Option KernelObject} (h : NE o o') : KK o o' := by
  rcases h with e | ⟨s, m, s', a, b, _⟩
  · exact Or.inl e
  · exact Or.inr ⟨s, m, s', m, a, b⟩

theorem KK.keep {o o' : Option KernelObject} (h : KK o o') (hn : ∀ s m, o ≠ some (.schedContext s m)) : o' = o := by
  rcases h with e | ⟨s, m, s', m', a, _⟩
  · exact e
  · exact absurd a (hn s m)

theorem KK.trans {a b c : Option KernelObject} (h1 : KK a b) (h2 : KK b c) : KK a c := by
  rcases h1 with e1 | ⟨s, m, s', m', a1, b1⟩
  · rcases h2 with e2 | u2
    · exact Or.inl (e2.trans e1)
    · rw [e1] at u2; exact Or.inr u2
  · rcases h2 with e2 | ⟨s2, m2, s3, m3, a2, b2⟩
    · exact Or.inr ⟨s, m, s', m', a1, by rw [e2]; exact b1⟩
    · rw [b1] at a2
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at a2
      obtain ⟨rfl, rfl⟩ := a2
      exact Or.inr ⟨s, m, s3, m3, a1, b2⟩

theorem NE.ofFrame {σ σ' : State Z} (f : FrameC σ σ') (q : ObjRef) : NE (σ.kheap q) (σ'.kheap q) := f.kheap q

/-- **`cancelIpc` of a receive-blocked thread `p` of another label**, woken by a signal on the notification `n` it is bound
to: `p` leaves the endpoint's queue (`epUnblock`), its reserved Reply object is unlinked (`replyUnlinkRecv`, labelled `n`),
and `p` ends `inactive` with no fault (deferred: `p`'s TCB is invisible to `HoldBut`). -/
theorem SendK.cancelBound (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p ∅ σ) {e n : ObjRef} {rr : Option ObjRef}
    {pl : ReceiverPayload} {tc : Tcb} (htc : σ.kheap p = some (.tcb tc))
    (hst : tc.tcbState = .blockedOnReceive e rr pl)
    (hnotS : aag.subject ∈ ({aag.subject} : Set L)) (hnot : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hn : (aag.objAbs p, .receive, aag.objAbs n) ∈ aag.policy)
    (he : (aag.objAbs p, .receive, aag.objAbs e) ∈ aag.policy)
    (hrl : ∀ r, rr = some r → aag.objAbs r = aag.objAbs p)
    {x : Unit × State Z} (h : x ∈ ((cancelIpc p : SMonad Z Unit) σ).1) :
    e ≠ p ∧ (∃ oe, σ.kheap e = some (.endpoint oe)) ∧ SendK aag σ0 p ∅ x.2 ∧ x.2.kheap p = some (.tcb { tc with tcbFault := none, tcbState := .inactive }) ∧
      (∀ q, q ≠ p → q ≠ e → (∀ r, rr = some r → q ≠ r) → NE (σ.kheap q) (x.2.kheap q)) ∧
      (∃ ne, x.2.kheap e = some (.endpoint ne)) ∧
      (∀ r, rr = some r → ∃ ro, σ.kheap r = some (.reply ro) ∧
        x.2.kheap r = some (.reply { ro with replyTcb := none })) := by
  have hnotA : aag.hasAuthTo {aag.subject} .notify n := ⟨aag.subject, rfl, hnot⟩
  unfold cancelIpc at h
  obtain ⟨⟨st, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨t1, ht1, e1⟩ := threadGet_memT g1
  rw [htc] at ht1
  cases ht1
  have est : st = .blockedOnReceive e rr pl := (Prod.mk.inj e1).1.trans hst
  have es0 : s0 = σ := (Prod.mk.inj e1).2
  rw [es0, est] at g2
  obtain ⟨⟨u2, s2⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨t2, ht2, k2, h2t⟩ := k.clearFault hm g3
  rw [htc] at ht2
  cases ht2
  have e2 : s2 = updHeap σ p (.tcb { tc with tcbFault := none }) := by
    obtain ⟨y, hy, e⟩ := threadSet_memT g3
    rw [htc] at hy
    cases hy
    exact (Prod.mk.inj e).2
  have h2o : ∀ q, q ≠ p → s2.kheap q = σ.kheap q := fun q hq => by rw [e2, updHeap_ne hq]
  dsimp only at g4
  unfold blockedCancelIpc at g4
  obtain ⟨⟨b, a1⟩, b1, c1⟩ := bind_mem g4
  have hb : b = e ∧ a1 = s2 := by
    have b1' : (b, a1) = (e, s2) := pure_mem b1
    exact ⟨(Prod.mk.inj b1').1, (Prod.mk.inj b1').2⟩
  rw [hb.1, hb.2] at c1
  obtain ⟨⟨u3, s3⟩, b3, c3⟩ := bind_mem c1
  obtain ⟨hep, ⟨oe, hoe⟩, k3, new, e3⟩ := k2.epDequeueUnblock hm hnotA hn he b3
  have e3 : s3 = updHeap s2 e (.endpoint new) := e3
  have o3 : ∀ q, q ≠ p → q ≠ e → s3.kheap q = σ.kheap q := fun q a b => by
    rw [e3, updHeap_ne b, h2o q a]
  have h3t : s3.kheap p = some (.tcb { tc with tcbFault := none }) := by
    rw [e3, updHeap_ne (Ne.symm hep)]
    exact h2t
  have h3e : s3.kheap e = some (.endpoint new) := by rw [e3, updHeap_eq]
  dsimp only at c3
  -- the common tail: `setThreadState p inactive`
  have tail : ∀ (s4 : State Z) (t5 : Tcb), SendK aag σ0 p ∅ s4 → s4.kheap p = some (.tcb t5) →
      ({ t5 with tcbState := ThreadState.inactive } : Tcb) = { tc with tcbFault := none, tcbState := .inactive } →
      (∀ q, q ≠ p → q ≠ e → (∀ r, rr = some r → q ≠ r) → NE (σ.kheap q) (s4.kheap q)) →
      (∃ ne, s4.kheap e = some (.endpoint ne)) →
      (∀ r, rr = some r → ∃ ro, σ.kheap r = some (.reply ro) ∧ s4.kheap r = some (.reply { ro with replyTcb := none })) →
      x ∈ ((setThreadState p .inactive : SMonad Z Unit) s4).1 →
      SendK aag σ0 p ∅ x.2 ∧ x.2.kheap p = some (.tcb { tc with tcbFault := none, tcbState := .inactive }) ∧
      (∀ q, q ≠ p → q ≠ e → (∀ r, rr = some r → q ≠ r) → NE (σ.kheap q) (x.2.kheap q)) ∧
      (∃ ne, x.2.kheap e = some (.endpoint ne)) ∧
      (∀ r, rr = some r → ∃ ro, σ.kheap r = some (.reply ro) ∧
        x.2.kheap r = some (.reply { ro with replyTcb := none })) := by
    intro s4 t5 k4 h4t h5e hN hE hR hx
    obtain ⟨t6, ht6, k5, f5⟩ := k4.setState hm (st := .inactive) rfl hx (fun e' => absurd rfl e')
    rw [h4t] at ht6
    cases ht6
    have hf := f5.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    rw [h5e] at hf
    refine ⟨k5, hf, fun q a b c => ?_, ?_, fun r hr => ?_⟩
    · have h := f5.kheap q
      rw [updHeap_ne a] at h
      exact (hN q a b c).trans h
    · obtain ⟨ne, hne⟩ := hE
      have hep' : e ≠ p := hep
      exact ⟨ne, f5.keep_obj (q := e) (ko := .endpoint ne) (by rw [updHeap_ne hep']; exact hne) (fun _ _ e => by cases e)⟩
    · obtain ⟨ro, h1, h2⟩ := hR r hr
      have hrp : r ≠ p := by
        intro e'
        rw [e', h4t] at h2
        cases h2
      exact ⟨ro, h1, f5.keep_obj (q := r) (ko := .reply _) (by rw [updHeap_ne hrp]; exact h2) (fun _ _ e => by cases e)⟩
  cases rr with
  | none =>
    have c5 : x ∈ ((setThreadState p .inactive : SMonad Z Unit) s3).1 := c3
    refine ⟨hep, ⟨oe, ((h2o e hep).symm.trans hoe)⟩, tail s3 _ k3 h3t rfl (fun q a b _ => Or.inl (o3 q a b)) ⟨new, h3e⟩ (fun r hr => by cases hr) c5⟩
  | some r =>
    obtain ⟨⟨u5, s4⟩, b5, c5⟩ := bind_mem c3
    have hatR : ∀ y : Reply, IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r) (some (.reply y))
        (some (.reply { y with replyTcb := none })) := fun y =>
      IntegrityAtomic.replyUnlinkRecv y (aag.objAbs n) aag.subject hnotS (Or.inr hnot) (by rw [hrl r rfl]; exact hn)
    obtain ⟨ro, t4, hro, ht4, k4, f⟩ := k3.replyUnlink hm hatR b5
    rw [h3t] at ht4
    cases ht4
    have h4t := f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    have htr : p ≠ r := by
      intro e'
      rw [e', hro] at h3t
      cases h3t
    have her : e ≠ r := by
      intro e'
      rw [← e', h3e] at hro
      cases hro
    have hr4 : s4.kheap r = some (.reply { ro with replyTcb := none }) :=
      f.keep_obj (by rw [updHeap_ne (Ne.symm htr), updHeap_eq]) (fun _ _ e => by cases e)
    refine ⟨hep, ⟨oe, ((h2o e hep).symm.trans hoe)⟩, tail s4 _ k4 h4t rfl (fun q a b c => ?_) ?_ (fun r' hr' => ?_) c5⟩
    · have hq : q ≠ r := c r rfl
      have h := f.kheap q
      rw [updHeap_ne a, updHeap_ne hq] at h
      exact NE.trans (Or.inl (o3 q a b)) h
    · exact ⟨new, f.keep_obj (q := e) (ko := .endpoint new)
        (by simp only [updHeap, Function.update_of_ne hep, Function.update_of_ne her]; exact h3e) (fun _ _ e => by cases e)⟩
    · have e' : r = r' := Option.some.inj hr'
      subst e'
      exact ⟨ro, by rw [← o3 r (Ne.symm htr) (Ne.symm her)]; exact hro, hr4⟩

end

end Fl4ProofsA64.P4
