/-
P4 (DESIGN.md §9), S3a, AArch64: **Reply reuse**: the `cancelIpc` a receive makes of the thread its Reply object still
links. A caller awaiting the reply is left `inactive` (S0 delta 2, G4, `tcbReply`; its Reply leaves the context's stack);
a thread receiving with that Reply has the Reply's label, so it is the subject. `CancelKeep`: what the receive's entry
facts need afterwards. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σ' : State Unit}

/-- After the cancel of `t`, as seen by a receive on `ep`. -/
structure CancelKeep (t ep : ObjRef) (σ σ' : State Unit) : Prop where
  fwd : ∀ q tt, q ≠ t → σ.kheap q = some (.tcb tt) → σ'.kheap q = some (.tcb tt)
  back : ∀ q tt, σ'.kheap q = some (.tcb tt) → (q = t ∧ tt.tcbState = .inactive) ∨ σ.kheap q = some (.tcb tt)
  send : ∀ qs, σ'.kheap ep = some (.endpoint (.sendEP qs)) → σ.kheap ep = some (.endpoint (.sendEP qs))
  don : ∀ sender sc, sender ≠ t → DonOk σ sender sc → DonOk σ' sender sc

theorem donOk_keep {sender sc : ObjRef} (D : DonOk σ sender sc)
    (htcb : ∀ tt, σ.kheap sender = some (.tcb tt) → σ'.kheap sender = some (.tcb tt))
    (hsc : ∀ s n, σ.kheap sc = some (.schedContext s n) → ∃ s', σ'.kheap sc = some (.schedContext s' n) ∧
      s'.scTcb = s.scTcb ∧ ∀ r0 rs, s'.scReplies = r0 :: rs → (∃ rs', s.scReplies = r0 :: rs') ∧
        ∀ ro, σ.kheap r0 = some (.reply ro) → ∃ ro', σ'.kheap r0 = some (.reply ro') ∧ ro'.replySc = ro.replySc) :
    DonOk σ' sender sc := by
  obtain ⟨⟨tt, ht, a⟩, s, n, hk, hh, hhd⟩ := D
  obtain ⟨s', hk', e, H⟩ := hsc s n hk
  refine ⟨⟨tt, htcb tt ht, a⟩, s', n, hk', e.trans hh, fun r0 rs er => ?_⟩
  obtain ⟨⟨rs', e'⟩, R⟩ := H r0 rs er
  obtain ⟨ro, hro, h0⟩ := hhd r0 rs' e'
  obtain ⟨ro', hro', h1⟩ := R ro hro
  exact ⟨ro', hro', h1.trans h0⟩

theorem takeWhile_head {l : List ObjRef} {r r0 : ObjRef} {rs : List ObjRef}
    (h : l.takeWhile (fun q => decide (q ≠ r)) = r0 :: rs) : (∃ rs', l = r0 :: rs') ∧ r0 ≠ r := by
  cases l with
  | nil => cases h
  | cons a l =>
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨⟨l, rfl⟩, of_decide_eq_true hp⟩
    · cases h

/-- **The cancel of a caller awaiting the reply.** -/
theorem cancelCaller_core (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcCoreA σ) {t r ep : ObjRef}
    {tc : Tcb} (htc : σ.kheap t = some (.tcb tc)) (hst : tc.tcbState = .blockedOnReply r)
    (hrown : aag.objAbs r = aag.subject) (hrep : (aag.subject, .reply, aag.objAbs t) ∈ aag.policy)
    {x : Unit × State Unit} (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ capsOfState x.2 = capsOfState σ ∧ CancelKeep t ep σ x.2 := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hrown]; rfl
  have k0 : SendK aag σ t ∅ σ := SendK.start hp htc
  unfold cancelIpc at h
  obtain ⟨⟨st, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨t1, ht1, e1⟩ := threadGet_memT g1
  rw [htc] at ht1
  cases ht1
  have est : st = .blockedOnReply r := (Prod.mk.inj e1).1.trans hst
  have es0 : s0 = σ := (Prod.mk.inj e1).2
  rw [es0, est] at g2
  obtain ⟨⟨u2, s2⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨t2, ht2, k2, h2t⟩ := k0.clearFault hm g3
  rw [htc] at ht2
  cases ht2
  have e2 : s2 = updHeap σ t (.tcb { tc with tcbFault := none }) := by
    obtain ⟨y, hy, e⟩ := threadSet_memT g3
    rw [htc] at hy
    cases hy
    exact (Prod.mk.inj e).2
  dsimp only at g4
  have h2o : ∀ q, q ≠ t → s2.kheap q = σ.kheap q := fun q hq => by rw [e2, updHeap_ne hq]
  unfold replyRemoveTcb at g4
  obtain ⟨⟨ts, a1⟩, b1, c1⟩ := bind_mem g4
  have ea1 : a1 = s2 := (inferInstance : IsRO (threadGet (Z := Unit) Tcb.tcbState t)).ro s2 _ b1
  rw [ea1] at c1
  obtain ⟨⟨u3, a2⟩, b2, c2⟩ := bind_mem c1
  have ea2 : a2 = s2 := (Prod.mk.inj (assert_memS b2).2).2
  rw [ea2] at c2
  obtain ⟨⟨o, a3⟩, b3, c3⟩ := bind_mem c2
  have b3' : (o, a3) = (scWithReply r s2, s2) := b3
  have eo : o = scWithReply r s2 := (Prod.mk.inj b3').1
  have ea3 : a3 = s2 := (Prod.mk.inj b3').2
  rw [ea3] at c3
  -- contexts of `s2` are those of `σ`
  have scσ : ∀ q s n, s2.kheap q = some (.schedContext s n) → σ.kheap q = some (.schedContext s n) := by
    intro q s n hq
    have : q ≠ t := by
      intro e
      rw [e, h2t] at hq
      cases hq
    rw [← h2o q this]
    exact hq
  -- the final unlink, from a state where no stack's head is `r`
  have fin : ∀ s3 : State Unit, SendK aag σ t ∅ s3 → s3.kheap t = some (.tcb { tc with tcbFault := none }) →
      (∀ q, q ≠ t → ∀ tt, (σ.kheap q = some (.tcb tt) → s3.kheap q = some (.tcb tt)) ∧
        (s3.kheap q = some (.tcb tt) → σ.kheap q = some (.tcb tt))) →
      s3.kheap ep = σ.kheap ep ∨ (∀ qs, s3.kheap ep ≠ some (.endpoint (.sendEP qs))) →
      (∀ sc s n, σ.kheap sc = some (.schedContext s n) → ∃ s', s3.kheap sc = some (.schedContext s' n) ∧
        s'.scTcb = s.scTcb ∧ ∀ r0 rs, s'.scReplies = r0 :: rs → (∃ rs', s.scReplies = r0 :: rs') ∧ r0 ≠ r) →
      (∀ q ro, q ≠ r → σ.kheap q = some (.reply ro) → s3.kheap q = some (.reply ro)) →
      ∀ y : Unit × State Unit, y ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) s3).1 →
      Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ capsOfState y.2 = capsOfState σ ∧ CancelKeep t ep σ y.2 := by
    intro s3 k3 h3t htcb hep hsc hrp y hy
    obtain ⟨ro, t4, hro, ht4, k4, f⟩ := k3.replyUnlink hm (fun _ => IntegrityAtomic.lrefl _ _ hsubr) hy
    rw [h3t] at ht4
    cases ht4
    have hf := f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
    have htr : t ≠ r := by
      intro e
      rw [e, hro] at h3t
      cases h3t
    have mid : ∀ q, q ≠ t → q ≠ r →
        (updHeap (updHeap s3 r (.reply { ro with replyTcb := none })) t
          (.tcb { tc with tcbFault := none, tcbState := .inactive })).kheap q = s3.kheap q := fun q a b => by
      rw [updHeap_ne a, updHeap_ne b]
    refine ⟨?_, k4.pas, k4.caps, ?_⟩
    · have hrp' : aag.hasAuthToLabel {aag.subject} .reply (aag.objAbs t) := ⟨aag.subject, rfl, hrep⟩
      have hdir : directReply aag {aag.subject} (aag.objAbs t) tc := ⟨Or.inl (by rw [hst]; trivial), hrp'⟩
      exact k4.hold.close hm htc hf (fun _ => rfl)
        (Relation.ReflTransGen.single (IntegrityAtomic.tcbReply tc tc.tcbArch.tcbContext.userRegs .inactive
          tc.tcbSchedContext (Or.inr (Or.inl rfl)) hdir (Or.inl rfl)))
        (fun a => .orefl (k4.mem a (by simp)).symm)
    have fwd : ∀ q tt, q ≠ t → σ.kheap q = some (.tcb tt) → y.2.kheap q = some (.tcb tt) := by
      intro q tt hq hk
      have h3q := (htcb q hq tt).1 hk
      have hqr : q ≠ r := by
        intro e
        rw [e, hro] at h3q
        cases h3q
      exact f.keep_obj ((mid q hq hqr).trans h3q) (fun _ _ e => by cases e)
    refine ⟨fwd, fun q tt hk => ?_, fun qs hk => ?_, fun sender sc hs D => ?_⟩
    · by_cases hq : q = t
      · rw [hq, hf] at hk
        cases hk
        exact Or.inl ⟨hq, rfl⟩
      have hm' := f.back hk (fun ⟨_, _, e⟩ => by cases e)
      have hqr : q ≠ r := by
        intro e
        rw [e, updHeap_ne (Ne.symm htr), updHeap_eq] at hm'
        cases hm'
      rw [mid q hq hqr] at hm'
      exact Or.inr ((htcb q hq tt).2 hm')
    · have hm' := f.back hk (fun ⟨_, _, e⟩ => by cases e)
      have h1 : ep ≠ t := by
        intro e
        rw [e, updHeap_eq] at hm'
        cases hm'
      have h2 : ep ≠ r := by
        intro e
        rw [e, updHeap_ne (Ne.symm htr), updHeap_eq] at hm'
        cases hm'
      rw [mid ep h1 h2] at hm'
      rcases hep with e | e
      · rw [← e]; exact hm'
      · exact absurd hm' (e qs)
    · refine donOk_keep D (fun tt hk => fwd _ _ hs hk) (fun s n hk => ?_)
      obtain ⟨s', hk', et, H⟩ := hsc sc s n hk
      have h1 : sc ≠ t := by
        intro e
        rw [e, h3t] at hk'
        cases hk'
      have h2 : sc ≠ r := by
        intro e
        rw [e, hro] at hk'
        cases hk'
      obtain ⟨s'', hk'', ce⟩ := f.keep_sc ((mid sc h1 h2).trans hk')
      refine ⟨s'', hk'', ce.2.2.1.trans et, fun r0 rs er => ?_⟩
      rw [ce.2.2.2.2.2.2.1] at er
      obtain ⟨hl, hr0⟩ := H r0 rs er
      refine ⟨hl, fun ro0 hro0 => ⟨ro0, ?_, rfl⟩⟩
      have h3r := hrp r0 ro0 hr0 hro0
      have hr0t : r0 ≠ t := by
        intro e
        rw [e, htc] at hro0
        cases hro0
      exact f.keep_obj ((mid r0 hr0t hr0).trans h3r) (fun _ _ e => by cases e)
  have o2 : ∀ q, q ≠ t → ∀ tt, (σ.kheap q = some (.tcb tt) → s2.kheap q = some (.tcb tt)) ∧
      (s2.kheap q = some (.tcb tt) → σ.kheap q = some (.tcb tt)) := fun q hq tt => by
    rw [h2o q hq]
    exact ⟨id, id⟩
  have ep2 : s2.kheap ep = σ.kheap ep ∨ (∀ qs, s2.kheap ep ≠ some (.endpoint (.sendEP qs))) := by
    by_cases he : ep = t
    · refine Or.inr (fun qs hk => ?_)
      rw [he, h2t] at hk
      cases hk
    · exact Or.inl (h2o ep he)
  have rp2 : ∀ q ro, q ≠ r → σ.kheap q = some (.reply ro) → s2.kheap q = some (.reply ro) := by
    intro q ro _ hq
    have : q ≠ t := by
      intro e
      rw [e, htc] at hq
      cases hq
    rw [h2o q this]
    exact hq
  cases hsco : scWithReply r s2 with
  | none =>
    rw [eo, hsco] at c3
    have c4 : x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) s2).1 := by
      first
        | exact c3
        | (obtain ⟨y, hy, c4⟩ := bind_mem c3
           have e := pure_mem hy
           subst e
           exact c4)
    refine fin s2 k2 h2t o2 ep2 (fun sc s n hk => ?_) rp2 x c4
    have hk2 : s2.kheap sc = some (.schedContext s n) := by
      have : sc ≠ t := by
        intro e
        rw [e, htc] at hk
        cases hk
      rw [h2o sc this]
      exact hk
    refine ⟨s, hk2, rfl, fun r0 rs er => ⟨⟨rs, er⟩, fun e => ?_⟩⟩
    have huniq : ∃! y, (fun p => decide (∃ sc n, s2.kheap p = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) y
        = true := by
      refine ⟨sc, decide_eq_true ⟨s, n, hk2, by rw [er, e]; simp⟩, fun y hy => ?_⟩
      obtain ⟨s', n', hk', hmem'⟩ := of_decide_eq_true hy
      exact I.qr.scStackUniq y s' n' sc s n r (scσ y s' n' hk') hk hmem' (by rw [er, e]; simp)
    unfold scWithReply partialInv at hsco
    rw [if_pos huniq] at hsco
    cases hsco
  | some sc =>
    rw [eo, hsco] at c3
    dsimp only at c3
    have hin : ∃ s n, s2.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies := by
      have := partialInv_spec hsco
      exact of_decide_eq_true this
    obtain ⟨s, n, hsc2, hmem⟩ := hin
    have hsc0 := scσ sc s n hsc2
    have hbr : (aag.objAbs sc, .schedBind, aag.objAbs r) ∈ aag.policy :=
      hp.objs _ _ _ (.scReply sc r ⟨s, n, hsc0, hmem⟩)
    have hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy := by rw [hrown] at hbr; exact hbr
    obtain ⟨⟨replies, a4⟩, b4, c4⟩ := bind_mem c3
    have ea4 : a4 = s2 := by
      unfold NonDet.liftM at b4
      obtain ⟨y, hy, b⟩ := b4
      obtain ⟨_, _, e'⟩ := getSchedContext_mem hy
      have e : (replies, a4) = (SchedContext.scReplies y.1, y.2) := b
      exact (Prod.mk.inj e).2.trans e'
    rw [ea4] at c4
    obtain ⟨⟨rsc, a5⟩, b5, c5⟩ := bind_mem c4
    have ea5 : a5 = s2 := by
      unfold getReplyObjRef getSkObjRef at b5
      obtain ⟨⟨z, d⟩, d1, d2⟩ := bind_mem b5
      exact (Prod.mk.inj (pure_mem d2)).2.trans (getSimpleKo_val KernelObject.reply d1).2
    rw [ea5] at c5
    obtain ⟨⟨u6, a6⟩, b6, c6⟩ := bind_mem c5
    have ea6 : a6 = s2 := (Prod.mk.inj (assert_memS b6).2).2
    rw [ea6] at c6
    obtain ⟨⟨u7, a7⟩, b7, c7⟩ := bind_mem c6
    obtain ⟨s', n', hk', k7, e7⟩ := k2.sc hm b7 (fun _ _ _ t ht => Or.inl ht)
      (fun s' n' hk q hq => by
        rw [hsc2] at hk
        cases hk
        exact Or.inl ((List.takeWhile_prefix _).subset hq))
      (fun y m _ => IntegrityAtomic.scSubjectBound y m y.scTcb y.scYieldFrom
        (y.scReplies.takeWhile fun q => decide (q ≠ r)) aag.subject rfl hbs (Or.inl rfl))
    rw [hsc2] at hk'
    cases hk'
    have e7' : a7 = updHeap s2 sc (.schedContext
        { s with scReplies := s.scReplies.takeWhile fun q => decide (q ≠ r) } n) := e7
    obtain ⟨⟨u8, a8⟩, b8, c8⟩ := bind_mem c7
    obtain ⟨ro8, hro8, k8, e8⟩ := k7.reply hm replyScUpdate b8 (fun _ _ t ht => Or.inl ht)
      (fun z _ => IntegrityAtomic.lrefl _ _ hsubr)
    have e8' : a8 = updHeap a7 r (.reply { ro8 with replySc := none }) := e8
    have hsr : sc ≠ r := by
      intro e
      rw [e7', ← e, updHeap_eq] at hro8
      cases hro8
    have hsct : sc ≠ t := by
      intro e
      rw [e, h2t] at hsc2
      cases hsc2
    have hrt : t ≠ r := by
      intro e
      rw [e7', ← e, updHeap_ne (Ne.symm hsct), h2t] at hro8
      cases hro8
    have o8 : ∀ q, q ≠ sc → q ≠ r → a8.kheap q = s2.kheap q := fun q a b => by
      rw [e8', updHeap_ne b, e7', updHeap_ne a]
    have s8 : a8.kheap sc = some (.schedContext
        { s with scReplies := s.scReplies.takeWhile fun q => decide (q ≠ r) } n) := by
      rw [e8', updHeap_ne hsr, e7', updHeap_eq]
    have r8 : a8.kheap r = some (.reply { ro8 with replySc := none }) := by rw [e8', updHeap_eq]
    refine fin a8 k8 ((o8 t (Ne.symm hsct) hrt).trans h2t) (fun q hq tt => ?_) ?_ (fun sc1 s1 n1 hk => ?_)
      (fun q ro hq hk => ?_) x c8
    · refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have h1 : q ≠ sc := by
          intro e
          rw [e, hsc0] at hk
          cases hk
        have h2 : q ≠ r := by
          intro e
          have h2k := (o2 q hq tt).1 hk
          rw [e] at h2k
          rw [e7', updHeap_ne (Ne.symm hsr), h2k] at hro8
          cases hro8
        rw [o8 q h1 h2]
        exact (o2 q hq tt).1 hk
      · have h1 : q ≠ sc := by
          intro e
          rw [e, s8] at hk
          cases hk
        have h2 : q ≠ r := by
          intro e
          rw [e, r8] at hk
          cases hk
        rw [o8 q h1 h2] at hk
        exact (o2 q hq tt).2 hk
    · by_cases h1 : ep = sc
      · exact Or.inr (fun qs hk => by rw [h1, s8] at hk; cases hk)
      by_cases h2 : ep = r
      · exact Or.inr (fun qs hk => by rw [h2, r8] at hk; cases hk)
      rw [o8 ep h1 h2]
      exact ep2
    · by_cases h1 : sc1 = sc
      · rw [h1, hsc0] at hk
        cases hk
        rw [h1]
        refine ⟨_, s8, rfl, fun r0 rs er => takeWhile_head er⟩
      have h2 : sc1 ≠ r := by
        intro e
        rw [e] at hk
        have h2k := rp2 r
        have : r ≠ t := Ne.symm hrt
        have hk2 : s2.kheap r = some (.schedContext s1 n1) := by rw [h2o r this]; exact hk
        rw [e7', updHeap_ne (Ne.symm hsr), hk2] at hro8
        cases hro8
      have h3 : sc1 ≠ t := by
        intro e
        rw [e, htc] at hk
        cases hk
      refine ⟨s1, by rw [o8 sc1 h1 h2, h2o sc1 h3]; exact hk, rfl, fun r0 rs er => ⟨⟨rs, er⟩, fun e => h1 ?_⟩⟩
      exact I.qr.scStackUniq sc1 s1 n1 sc s n r hk hsc0 (by rw [er, e]; simp) hmem
    · have h2k := rp2 q ro hq hk
      have h1 : q ≠ sc := by
        intro e
        rw [e, hsc0] at hk
        cases hk
      rw [o8 q h1 hq]
      exact h2k

/-- `cancelCaller_core` from `IpcInvA`. -/
theorem cancelCaller (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) {t r ep : ObjRef}
    {tc : Tcb} (htc : σ.kheap t = some (.tcb tc)) (hst : tc.tcbState = .blockedOnReply r)
    (hrown : aag.objAbs r = aag.subject) (hrep : (aag.subject, .reply, aag.objAbs t) ∈ aag.policy)
    {x : Unit × State Unit} (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ capsOfState x.2 = capsOfState σ ∧ CancelKeep t ep σ x.2 :=
  cancelCaller_core hm hp I.core htc hst hrown hrep h

/-- **The cancel of a thread receiving with the Reply** (it is the subject). -/
theorem cancelReceiver_core (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcCoreA σ) {t r ep ep' : ObjRef}
    {tc : Tcb} {d} (htc : σ.kheap t = some (.tcb tc)) (hst : tc.tcbState = .blockedOnReceive ep' (some r) d)
    (hrown : aag.objAbs r = aag.subject)
    (hq : ∀ y, σ.kheap ep = some (.endpoint y) → t ∈ y.epQueue → ∀ qs, y ≠ .sendEP qs)
    {x : Unit × State Unit} (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ capsOfState x.2 = capsOfState σ ∧ CancelKeep t ep σ x.2 := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hrown]; rfl
  have hown : aag.objAbs t = aag.subject := (hp.recvReplyLabel t tc ep' r d htc hst).trans hrown
  have hrecv : (aag.subject, .receive, aag.objAbs ep') ∈ aag.policy := by
    rw [← hown]
    exact hp.objs _ _ _ (.threadSt t ep' tc.tcbState .receive (by unfold tcbStates tcbOf; rw [htc]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have k0 : SendK aag σ t ∅ σ := SendK.start hp htc
  obtain ⟨y0, hy0, hmem0⟩ := I.q.blkEp t tc ep' htc (by rw [hst]; rfl)
  unfold cancelIpc at h
  obtain ⟨⟨st, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨t1, ht1, e1⟩ := threadGet_memT g1
  rw [htc] at ht1
  cases ht1
  have est : st = .blockedOnReceive ep' (some r) d := (Prod.mk.inj e1).1.trans hst
  have es0 : s0 = σ := (Prod.mk.inj e1).2
  rw [es0, est] at g2
  obtain ⟨⟨u2, s2⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨t2, ht2, k2, h2t⟩ := k0.clearFault hm g3
  rw [htc] at ht2
  cases ht2
  have e2 : s2 = updHeap σ t (.tcb { tc with tcbFault := none }) := by
    obtain ⟨y, hy, e⟩ := threadSet_memT g3
    rw [htc] at hy
    cases hy
    exact (Prod.mk.inj e).2
  have h2o : ∀ q, q ≠ t → s2.kheap q = σ.kheap q := fun q hq => by rw [e2, updHeap_ne hq]
  have hept : ep' ≠ t := by
    intro e
    rw [e, htc] at hy0
    cases hy0
  dsimp only at g4
  unfold blockedCancelIpc at g4
  obtain ⟨⟨b, a1⟩, b1, c1⟩ := bind_mem g4
  have hb : b = ep' ∧ a1 = s2 := by
    have b1' : (b, a1) = (ep', s2) := pure_mem b1
    exact ⟨(Prod.mk.inj b1').1, (Prod.mk.inj b1').2⟩
  rw [hb.1, hb.2] at c1
  obtain ⟨⟨u3, s3⟩, b3, c3⟩ := bind_mem c1
  unfold tcbEpDequeue at b3
  obtain ⟨⟨e0, d1⟩, f1, g1⟩ := bind_mem b3
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint f1
  simp only at hk es
  rw [es] at g1
  have ee : e0 = y0 := by
    rw [h2o ep' hept, hy0] at hk
    injection hk with a
    injection a with b
    exact b.symm
  obtain ⟨⟨q0, d2⟩, f2, g2⟩ := bind_mem g1
  have ed2 : d2 = s2 := (Prod.mk.inj (pure_mem f2)).2
  have eq0 : q0 = e0.epQueue := (Prod.mk.inj (pure_mem f2)).1
  rw [ed2] at g2
  obtain ⟨⟨u4, d3⟩, f3, g3'⟩ := bind_mem g2
  have ed3 : d3 = s2 := (Prod.mk.inj (assert_memS f3).2).2
  rw [ed3] at g3'
  obtain ⟨⟨q1, d4⟩, f4, g4'⟩ := bind_mem g3'
  have ed4 : d4 = s2 := (Prod.mk.inj (pure_mem f4)).2
  rw [ed4] at g4'
  obtain ⟨⟨new, d5⟩, f5, g5⟩ := bind_mem g4'
  have ed5 : d5 = s2 := (Prod.mk.inj (pure_mem f5)).2
  have enew := (Prod.mk.inj (pure_mem f5)).1
  rw [ed5] at g5
  change (u3, s3) ∈ ((setSimpleKo KernelObject.endpoint ep' new : SMonad Unit Unit) s2).1 at g5
  have hpas := (IV.setEndpoint_auth (Z := Unit) hm ep' new (a := .receive) (by simp)
    ⟨aag.subject, rfl, hrecv⟩ s2 k2.pas _ g5).2
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint g5
  have e3 : s3 = updHeap s2 ep' (.endpoint new) := (Prod.mk.inj ex).2
  have k3 : SendK aag σ t ∅ s3 := by
    rw [e3]
    exact k2.write hm hold trivial trivial (fun _ => rfl) rfl (e3 ▸ hpas) (fun e => absurd e hept)
      (fun _ => IntegrityAtomic.ep old new .receive aag.subject (by simp) rfl hrecv)
  have o3 : ∀ q, q ≠ t → q ≠ ep' → s3.kheap q = σ.kheap q := fun q a b => by
    rw [e3, updHeap_ne b, h2o q a]
  have h3t : s3.kheap t = some (.tcb { tc with tcbFault := none }) := by
    rw [e3, updHeap_ne (Ne.symm hept)]
    exact h2t
  have h3e : s3.kheap ep' = some (.endpoint new) := by rw [e3, updHeap_eq]
  dsimp only at c3
  obtain ⟨⟨u5, s4⟩, b5, c5⟩ := bind_mem c3
  obtain ⟨ro, t4, hro, ht4, k4, f⟩ := k3.replyUnlink hm (fun _ => IntegrityAtomic.lrefl _ _ hsubr) b5
  rw [h3t] at ht4
  cases ht4
  have h4t := f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
  obtain ⟨t5, ht5, k5, f5'⟩ := k4.setState hm (st := .inactive) rfl c5 (fun e => absurd rfl e)
  rw [h4t] at ht5
  cases ht5
  have hf := f5'.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
  have htr : t ≠ r := by
    intro e
    rw [e, hro] at h3t
    cases h3t
  have her : ep' ≠ r := by
    intro e
    rw [← e, h3e] at hro
    cases hro
  -- every object but `t`, `ep'` and `r`, through both unlink steps
  have keep : ∀ q ko, q ≠ t → q ≠ r → (∀ s n, ko ≠ KernelObject.schedContext s n) → s3.kheap q = some ko →
      x.2.kheap q = some ko := fun q ko a b c hk => by
    have h1 := f.keep_obj (q := q) (ko := ko) (by rw [updHeap_ne a, updHeap_ne b]; exact hk) c
    exact f5'.keep_obj (by rw [updHeap_ne a]; exact h1) c
  have keepSc : ∀ q s n, q ≠ t → q ≠ r → s3.kheap q = some (.schedContext s n) →
      ∃ s', x.2.kheap q = some (.schedContext s' n) ∧ ChargeEq s s' := fun q s n a b hk => by
    obtain ⟨s1, h1, c1⟩ := f.keep_sc (q := q) (s := s) (n := n) (by rw [updHeap_ne a, updHeap_ne b]; exact hk)
    obtain ⟨s2', h2', c2'⟩ := f5'.keep_sc (q := q) (s := s1) (n := n) (by rw [updHeap_ne a]; exact h1)
    exact ⟨s2', h2', c1.trans c2'⟩
  have back : ∀ q ko, q ≠ t → (∀ s n, ko ≠ KernelObject.schedContext s n) → x.2.kheap q = some ko →
      (q = r ∧ ∃ z, ko = .reply z) ∨ s3.kheap q = some ko := fun q ko a c hk => by
    have n : ¬ IsSc ko := fun ⟨s, m, e⟩ => c s m e
    have h1 := f5'.back hk n
    rw [updHeap_ne a] at h1
    have h2 := f.back h1 n
    rw [updHeap_ne a] at h2
    by_cases hq : q = r
    · rw [hq, updHeap_eq] at h2
      cases h2
      exact Or.inl ⟨hq, _, rfl⟩
    · rw [updHeap_ne hq] at h2
      exact Or.inr h2
  have fwd : ∀ q tt, q ≠ t → σ.kheap q = some (.tcb tt) → x.2.kheap q = some (.tcb tt) := by
    intro q tt hq' hk
    have h1 : q ≠ ep' := by
      intro e
      rw [e, hy0] at hk
      cases hk
    have h3q : s3.kheap q = some (.tcb tt) := by rw [o3 q hq' h1]; exact hk
    have h2 : q ≠ r := by
      intro e
      rw [e, hro] at h3q
      cases h3q
    exact keep q _ hq' h2 (fun _ _ e => by cases e) h3q
  refine ⟨k5.close_own hm hown htc hf (fun _ => rfl), k5.pas, k5.caps, fwd, fun q tt hk => ?_, fun qs hk => ?_,
    fun sender sc hs D => ?_⟩
  · by_cases hq' : q = t
    · rw [hq', hf] at hk
      cases hk
      exact Or.inl ⟨hq', rfl⟩
    rcases back q _ hq' (fun _ _ e => by cases e) hk with ⟨_, _, e⟩ | h3q
    · cases e
    have h1 : q ≠ ep' := by
      intro e
      rw [e, h3e] at h3q
      cases h3q
    exact Or.inr (by rw [← o3 q hq' h1]; exact h3q)
  · have h1 : ep ≠ t := by
      intro e
      rw [e, hf] at hk
      cases hk
    rcases back ep _ h1 (fun _ _ e => by cases e) hk with ⟨_, _, e⟩ | h3q
    · cases e
    by_cases h2 : ep = ep'
    · rw [h2, h3e] at h3q
      have en : new = .sendEP qs := by
        injection h3q with a
        injection a
      have h0 : σ.kheap ep = some (.endpoint y0) := h2 ▸ hy0
      have ny := hq y0 h0 hmem0
      rw [enew, ee] at en
      cases y0 with
      | idleEP => simp [Endpoint.epQueue] at hmem0
      | sendEP q' => exact absurd rfl (ny q')
      | recvEP q' =>
        revert en
        split <;> simp [updateEpQueue]
    · rw [← o3 ep h1 h2]
      exact h3q
  · refine donOk_keep D (fun tt hk => fwd _ _ hs hk) (fun s n hk => ?_)
    have h1 : sc ≠ t := by
      intro e
      rw [e, htc] at hk
      cases hk
    have h2 : sc ≠ ep' := by
      intro e
      rw [e, hy0] at hk
      cases hk
    have h3q : s3.kheap sc = some (.schedContext s n) := by rw [o3 sc h1 h2]; exact hk
    have h3 : sc ≠ r := by
      intro e
      rw [e, hro] at h3q
      cases h3q
    obtain ⟨s', hk', ce⟩ := keepSc sc s n h1 h3 h3q
    refine ⟨s', hk', ce.2.2.1, fun r0 rs er => ?_⟩
    rw [ce.2.2.2.2.2.2.1] at er
    refine ⟨⟨rs, er⟩, fun ro0 hro0 => ?_⟩
    have hr0t : r0 ≠ t := by
      intro e
      rw [e, htc] at hro0
      cases hro0
    have hr0e : r0 ≠ ep' := by
      intro e
      rw [e, hy0] at hro0
      cases hro0
    have h3r : s3.kheap r0 = some (.reply ro0) := by rw [o3 r0 hr0t hr0e]; exact hro0
    by_cases hrr : r0 = r
    · rw [hrr, hro] at h3r
      cases h3r
      have a : s4.kheap r = some (.reply { ro with replyTcb := none }) :=
        f.keep_obj (by rw [updHeap_ne (Ne.symm htr), updHeap_eq]) (fun _ _ e => by cases e)
      refine ⟨{ ro with replyTcb := none }, ?_, rfl⟩
      rw [hrr]
      exact f5'.keep_obj (by rw [updHeap_ne (Ne.symm htr)]; exact a) (fun _ _ e => by cases e)
    · exact ⟨ro0, keep r0 _ hr0t hrr (fun _ _ e => by cases e) h3r, rfl⟩

/-- `cancelReceiver_core` from `IpcInvA`. -/
theorem cancelReceiver (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) {t r ep ep' : ObjRef}
    {tc : Tcb} {d} (htc : σ.kheap t = some (.tcb tc)) (hst : tc.tcbState = .blockedOnReceive ep' (some r) d)
    (hrown : aag.objAbs r = aag.subject)
    (hq : ∀ y, σ.kheap ep = some (.endpoint y) → t ∈ y.epQueue → ∀ qs, y ≠ .sendEP qs)
    {x : Unit × State Unit} (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ capsOfState x.2 = capsOfState σ ∧ CancelKeep t ep σ x.2 :=
  cancelReceiver_core hm hp I.core htc hst hrown hq h

end

end Fl4ProofsA64.P4
