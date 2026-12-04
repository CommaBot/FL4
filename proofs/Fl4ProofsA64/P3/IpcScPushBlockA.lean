/-
P3 (AArch64): the concrete reply link and caller block, their write footprint,
and the heap projections and stack frame at the blocked state.
-/
import Fl4ProofsA64.P3.IpcScPushA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

set_option maxHeartbeats 300000 in
private theorem scheduleTcbActionWrite {s : S} (f : U64)
    (ha : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    sched.schedule_tcb st s f ⦃ s' => WritesIn st s s' (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  have noop : (ok s : Result S) ⦃ s' => WritesIn st s s' (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ :=
    (WP.spec_ok _).2 (WritesIn.refl _ _)
  unfold sched.schedule_tcb
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro t _
  refine WP.spec_bind (tcb_eq.blk f t) ?_
  intro b _
  by_cases hf : b = true
  · rw [if_pos hf]
    refine WP.spec_bind (sched.action.spec s) ?_
    intro a _
    by_cases hres : a = sched.ACTION_RESUME_CURRENT
    · rw [if_pos hres]
      refine WP.spec_bind (sched.is_schedulable.spec s f) ?_
      intro can _
      by_cases hc : can = true
      · rw [if_pos hc]; exact noop
      · rw [if_neg hc]
        exact WP.spec_mono (sched.set_action.spec s _) fun s' eq => eq.symm ▸ writesIn_wr ha
    · rw [if_neg hres]; exact noop
  · rw [if_neg hf]; exact noop

set_option maxHeartbeats 300000 in
def pushPrefixProgramA (s : S) (f r : U64) : Result S := do
  let s' ← obj.Reply.set_tcb st r s f
  sched.set_blocked_on_reply st s' f r

set_option maxHeartbeats 300000 in
theorem pushPrefixWrites {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    (PE : EPlaced Z.T E R Bf) {f r : U64} (hf : f ∈ Z.T) (hr : r ∈ R) :
    pushPrefixProgramA (st := st) s f r ⦃ out => WritesIn st s out (fun b =>
      b = rTcbA r ∨ b = stA f ∨ b = tReplyA f ∨
      b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  obtain ⟨n, hn, hnc, hcs⟩ := H.csN
  have hcl : (L.cpu s).val < 128 := by have := (hcs _).1 H.sch.cpuCs; omega
  have hact : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have h := H.toSchedSRN.ksb_al
    unfold Aligned
    rw [nodeAt_valSc H.ksFit hcl (by rw [act_val]; decide), act_val]
    omega
  have hta := PE.tcb f hf
  let linked := L.wr s (Fl4ProofsA64.P1.rTcbA r) f
  let stated := L.wr linked (stA f) sched.TS_BLOCKED_ON_REPLY
  let paired := L.wr stated (Fl4ProofsA64.P1.replyA f) r
  have eAct : L.nodeAt paired (L.cpu paired) layout.node.SCHED_ACTION =
      L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    simp only [paired, stated, linked, LawfulStore.cpu_wr, nodeAt_wr]
  unfold pushPrefixProgramA
  refine WP.spec_bind (Fl4ProofsA64.P1.obj.Reply.set_tcb.spec s r f) ?_
  rintro s1 rfl
  change sched.set_blocked_on_reply st linked f r ⦃ _ ⦄
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec (L := L) linked f _) ?_
  rintro s2 rfl
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr (L := L) stated f r) ?_
  rintro s3 rfl
  change sched.schedule_tcb st paired f ⦃ _ ⦄
  refine WP.spec_mono (scheduleTcbActionWrite (s := paired) f (eAct.symm ▸ hact)) ?_
  intro out h
  have h0 : WritesIn st s linked (· = rTcbA r) :=
    writesIn_wr (st := st) (s := s) (v := f) (a_rtcb PE hr).1
  have h1 : WritesIn st linked stated (· = stA f) :=
    writesIn_wr (st := st) (s := linked) (v := sched.TS_BLOCKED_ON_REPLY) (a_st hta).1
  have h2 : WritesIn st stated paired (· = tReplyA f) :=
    writesIn_wr (st := st) (s := stated) (v := r) (a_reply hta).1
  rw [eAct] at h
  exact h0.trans (h1.trans (h2.trans h))

set_option maxHeartbeats 300000 in
theorem pushPrefixVcpuAndLinks {s s' : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {f r : U64} (hf : f ∈ Z.T) (hr : r ∈ R)
    (hw : WritesIn st s s' (fun b => b = rTcbA r ∨ b = stA f ∨ b = tReplyA f ∨
      b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    (L.mem s' (core.num.U64.wrapping_add f 3664#u64) = L.mem s (core.num.U64.wrapping_add f 3664#u64)) ∧
    (∀ q ∈ R, L.mem s' (rNextA q) = L.mem s (rNextA q) ∧ L.mem s' (rPrevA q) = L.mem s (rPrevA q)) := by
  have hn := H.toSchedSRN.node_in H.sch.cpuCs (o := layout.node.SCHED_ACTION) (by rw [act_val]; decide)
  have hta := PE.tcb f hf
  have hst := val_st hta
  have hfr := val_reply hta
  have hrt := rTcbA_val (r := r)
  refine ⟨hw.mem_eq (field_aligned (K := 3664#u64) hta (by decide) (by decide)) ?_, ?_⟩
  · have hv : (core.num.U64.wrapping_add f 3664#u64).val = f.val + 3664 := tfield_val hta (by decide)
    have hd := PE.rt r hr f hf
    have hks := H.toSchedSRN.tcb_ks hf
    rintro (h | h | h | h) <;> have e := congrArg UScalar.val h <;> omega
  · intro q hq
    have hqks := H.place.ks q (.other 32) (P.reply q hq) (by
      rintro ⟨i, hi, e⟩
      have h := H.place.irq i hi
      rw [← e, P.reply q hq] at h
      cases h)
    have far : ∀ b : U64, q.val < b.val → b.val < q.val + 32 → Aligned b → L.mem s' b = L.mem s b := by
      intro b lo hi ha
      have hd := PE.rt q hq f hf
      apply hw.mem_eq ha
      rintro (h | h | h | h)
      · have he := congrArg UScalar.val h
        by_cases e : q = r
        · subst q; omega
        · have := replyWordsApartA H.toSchedSRN P hq hr e
          omega
      · have he := congrArg UScalar.val h; omega
      · have he := congrArg UScalar.val h; omega
      · have he := congrArg UScalar.val h
        change q.val + 32 ≤ (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ q.val at hqks
        omega
    have v1 := replyNextPlaceA (Z := Z) PE hq
    have v2 := replyPrevPlaceA (Z := Z) PE hq
    exact ⟨far _ (by omega) (by omega) v1.1, far _ (by omega) (by omega) v2.1⟩

set_option maxHeartbeats 300000 in
def pushBlockedStateA (σ : State Unit) (f r : ObjRef) (xf : Tcb) (xr : Reply) : State Unit :=
  stsAct (updK (updK σ r (.reply { xr with replyTcb := some f })) f
    (.tcb { xf with tcbState := .blockedOnReply r })) f

set_option maxHeartbeats 300000 in
theorem pushPrefixRelA (O : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ))
    {s : S} {σ : State Unit} (H : IpcSchedRelA st Z m κ s σ) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {f r : U64} (hf : f ∈ Z.T) (hr : r ∈ R)
    {xf : Tcb} {xr : Reply} (hkf : σ.kheap (specPtr f) = some (.tcb xf)) (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) (hRB : RelIfBound σ (specPtr f))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread) :
    pushPrefixProgramA (st := st) s f r ⦃ out =>
      EpStateRel Z.T E R Bf (L.mem out) (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) ∧
      IpcSchedRelA st Z m κ out (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) ⦄ := by
  let σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr f) })
  have hne : specPtr f ≠ specPtr r := by intro e; rw [e, hkr] at hkf; cases hkf
  have hf1 : σ1.kheap (specPtr f) = some (.tcb xf) := by simp [σ1, hne, hkf]
  have hEp1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue := by
    intro e he z hz
    by_cases h : specPtr e = specPtr r
    · simp [σ1, h] at hz
    · exact hEp e he z (by simpa [σ1, h] using hz)
  have hRB1 : RelIfBound σ1 (specPtr f) :=
    RelIfBound.keep hRB rfl rfl (fun x' hx => by rw [hf1] at hx; cases hx; exact ⟨_, hkf, rfl⟩)
      (fun p y n hy => by
        by_cases e : p = specPtr r
        · simp [σ1, e] at hy
        · simpa [σ1, e] using hy)
  unfold pushPrefixProgramA
  refine WP.spec_bind (linkReplyA O.to0 PE HE H hf hr hkr) ?_
  rintro s1 ⟨E1, H1⟩
  exact blockOnReplyA O PE E1 H1 hf r hf1 hEp1 hQ hRB1 hAct hIdle

set_option maxHeartbeats 300000 in
private theorem pushBlockedOtherA {σ : State Unit} {f r q : ObjRef} {xf : Tcb} {xr : Reply}
    (hqr : q ≠ r) (hqf : q ≠ f) :
    (pushBlockedStateA σ f r xf xr).kheap q = σ.kheap q := by
  unfold pushBlockedStateA
  rw [stsAct_kheap, updK_kheap, Function.update_of_ne hqf, updK_kheap, Function.update_of_ne hqr]

set_option maxHeartbeats 300000 in
private theorem pushBlockedReplyA {σ : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (rf : r ≠ f) :
    (pushBlockedStateA σ f r xf xr).kheap r = some (.reply { xr with replyTcb := some f }) := by
  unfold pushBlockedStateA
  rw [stsAct_kheap, updK_kheap, Function.update_of_ne rf, updK_kheap, Function.update_self]

private theorem pushBlockedTcbA (σ : State Unit) (f r : ObjRef) (xf : Tcb) (xr : Reply) :
    (pushBlockedStateA σ f r xf xr).kheap f = some (.tcb { xf with tcbState := .blockedOnReply r }) := by
  unfold pushBlockedStateA
  rw [stsAct_kheap, updK_kheap, Function.update_self]

private theorem pushBlockedNotQueuedA {σ : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hQ : NotQueued σ f) : NotQueued (pushBlockedStateA σ f r xf xr) f := by
  unfold pushBlockedStateA
  exact ⟨by rw [stsAct_readyQueues]; exact hQ.1, by rw [stsAct_releaseQueue]; exact hQ.2⟩

attribute [local irreducible] pushBlockedStateA stsAct updK

set_option maxHeartbeats 300000 in
private theorem pushBlockedStackScA {σ post : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkr : σ.kheap r = some (.reply xr))
    (keep : ∀ q, q ≠ r → q ≠ f → post.kheap q = σ.kheap q)
    (p : ObjRef) (x : SchedContext) (n : Nat) (h : σ.kheap p = some (.schedContext x n)) :
    ∃ y k, post.kheap p = some (.schedContext y k) ∧ y.scReplies = x.scReplies := by
  have pr : p ≠ r := by
    intro e
    have bad := h.symm.trans ((congrArg σ.kheap e).trans hkr)
    exact nomatch bad
  have pf : p ≠ f := by
    intro e
    have bad := h.symm.trans ((congrArg σ.kheap e).trans hkf)
    exact nomatch bad
  exact ⟨x, n, (keep p pr pf).trans h, rfl⟩

set_option maxHeartbeats 300000 in
private theorem pushBlockedStackReplyA {σ post : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkr : σ.kheap r = some (.reply xr))
    (keep : ∀ q, q ≠ r → q ≠ f → post.kheap q = σ.kheap q)
    (linked : post.kheap r = some (.reply { xr with replyTcb := some f }))
    (q : ObjRef) (y : Reply) (hy : σ.kheap q = some (.reply y))
    (x : Reply) (hx : post.kheap q = some (.reply x)) :
    ∃ z, σ.kheap q = some (.reply z) ∧ x.replySc = z.replySc := by
  by_cases qr : q = r
  · clear hkf keep hy
    have eq := hx.symm.trans ((congrArg post.kheap qr).trans linked)
    have eqReply : x = { xr with replyTcb := some f } :=
      KernelObject.reply.inj (Option.some.inj eq)
    have scEq := congrArg Reply.replySc eqReply
    exact ⟨xr, (congrArg σ.kheap qr).trans hkr, scEq⟩
  · clear linked hkr
    have qf : q ≠ f := by
      intro e
      have bad := hy.symm.trans ((congrArg σ.kheap e).trans hkf)
      exact nomatch bad
    have eq := hx.symm.trans ((keep q qr qf).trans hy)
    exact ⟨y, hy, congrArg Reply.replySc (KernelObject.reply.inj (Option.some.inj eq))⟩

set_option maxHeartbeats 300000 in
private theorem pushBlockedStackA {σ post : State Unit} {C R : Set U64} {m : McState} {stack : U64 → List U64}
    {mem mem' : U64 → U64} (HS : ReplyStackRelA mem R C σ (scNameA m) stack)
    (links : ∀ q ∈ R, mem' (rNextA q) = mem (rNextA q) ∧ mem' (rPrevA q) = mem (rPrevA q))
    (hSc : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      ∃ y k, post.kheap (scNameA m c) = some (.schedContext y k) ∧ y.scReplies = x.scReplies)
    (hRep : ∀ q ∈ R, ∀ x, post.kheap (specPtr q) = some (.reply x) →
      ∃ y, σ.kheap (specPtr q) = some (.reply y) ∧ x.replySc = y.replySc) :
    ReplyStackRelA mem' R C post (scNameA m) stack :=
  ReplyStackRelA.frame HS links hSc hRep

set_option maxHeartbeats 20000 in
private theorem pushHeapReplyNeTcbA {σ : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkr : σ.kheap r = some (.reply xr)) : r ≠ f := by
  intro eq
  have bad : some (KernelObject.reply xr) = some (KernelObject.tcb xf) :=
    hkr.symm.trans ((congrArg σ.kheap eq).trans hkf)
  exact nomatch bad

set_option maxHeartbeats 20000 in
private theorem pushBlockedCalleeA {σ : State Unit} {f d r : ObjRef} {xf xd : Tcb} {xr : Reply}
    (hkd : σ.kheap d = some (.tcb xd)) (hkr : σ.kheap r = some (.reply xr)) (hdf : d ≠ f) :
    (pushBlockedStateA σ f r xf xr).kheap d = some (.tcb xd) :=
  (pushBlockedOtherA (σ := σ) (xf := xf) (xr := xr) (Ne.symm (pushHeapReplyNeTcbA hkd hkr)) hdf).trans hkd

set_option maxHeartbeats 20000 in
theorem pushBlockedHeapFactsA {σ : State Unit} {f d r : U64} {xf xd : Tcb} {xr : Reply}
    (hkf : σ.kheap (specPtr f) = some (.tcb xf))
    (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hfd : f ≠ d) (hQ : NotQueued σ (specPtr f)) :
    let post := pushBlockedStateA σ (specPtr f) (specPtr r) xf xr
    (∀ q : ObjRef, q ≠ specPtr r → q ≠ specPtr f → post.kheap q = σ.kheap q) ∧
      post.kheap (specPtr r) = some (.reply { xr with replyTcb := some (specPtr f) }) ∧
      post.kheap (specPtr f) = some (.tcb { xf with tcbState := .blockedOnReply (specPtr r) }) ∧
      post.kheap (specPtr d) = some (.tcb xd) ∧ NotQueued post (specPtr f) :=
  ⟨fun q qr qf => pushBlockedOtherA (σ := σ) (f := specPtr f) (r := specPtr r) (q := q) (xf := xf) (xr := xr) qr qf,
    pushBlockedReplyA (σ := σ) (xf := xf) (xr := xr) (pushHeapReplyNeTcbA hkf hkr),
    pushBlockedTcbA σ (specPtr f) (specPtr r) xf xr,
    pushBlockedCalleeA (xf := xf) hkd hkr (fun e => hfd (specPtr_inj e.symm)),
    pushBlockedNotQueuedA (r := specPtr r) (xf := xf) (xr := xr) hQ⟩

set_option maxHeartbeats 300000 in
theorem pushAfterBlockScWordsA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {post : State Unit} (H : SchedSRA st Z m κ s post)
    {f d sc : U64} (hf : f ∈ Z.T) (hd : d ∈ Z.T) (h0 : sc ≠ 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {xf xd : Tcb}
    (hkf : post.kheap (specPtr f) = some (.tcb xf)) (hkd : post.kheap (specPtr d) = some (.tcb xd))
    (hSCf : xf.tcbSchedContext = some (scNameA m sc)) (hSCd : xd.tcbSchedContext = none) :
    L.mem s (scA f) = sc ∧ L.mem s (scA d) = 0#u64 := by
  obtain ⟨yf, hyf, ef⟩ := H.sch.tcb f hf
  obtain ⟨yd, hyd, ed⟩ := H.sch.tcb d hd
  have eqf := congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hyf.symm.trans hkf)))
  have eqd := congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hyd.symm.trans hkd)))
  clear H hkf hkd hyf hyd
  have hsc : optScA m sc = some (scNameA m sc) := by rw [optScA, if_neg h0]; rfl
  refine ⟨optScA_eq_of (ef.symm.trans (eqf.trans (hSCf.trans hsc.symm))) ?_, ?_⟩
  · exact fun e => hni.1 (Option.some.inj (hsc.symm.trans e))
  · exact optScA_eq_of (ed.symm.trans (eqd.trans hSCd)) (by
      change (none : Option ObjRef) ≠ some idleScPtr
      exact fun e => nomatch e)

set_option maxHeartbeats 300000 in
theorem pushFrameAfterBlockA {σ post : State Unit} {T C : Set U64} {stack : U64 → List U64}
    {mem mem' : U64 → U64} (HS : ReplyStackRelA mem R C σ (scNameA m) stack)
    (HE : EpStateRel T E R Bf mem σ) {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkr : σ.kheap r = some (.reply xr))
    (keep : ∀ q, q ≠ r → q ≠ f → post.kheap q = σ.kheap q)
    (linked : post.kheap r = some (.reply { xr with replyTcb := some f }))
    (links : ∀ q ∈ R, mem' (rNextA q) = mem (rNextA q) ∧ mem' (rPrevA q) = mem (rPrevA q)) :
    ReplyStackRelA mem' R C post (scNameA m) stack :=
  pushBlockedStackA HS links (fun c _ => pushBlockedStackScA hkf hkr keep (scNameA m c))
    (fun q hq x hx => by
      obtain ⟨y, hy, _⟩ := HE.reply q hq
      exact pushBlockedStackReplyA hkf hkr keep linked (specPtr q) y hy x hx)

set_option maxHeartbeats 300000 in
/-- The caller's SC word after the block, for a caller whose TCB names the SC (the callee not mentioned). -/
theorem pushAfterBlockScWordFA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S}
    {post : State Unit} (H : SchedSRA st Z m κ s post)
    {f sc : U64} (hf : f ∈ Z.T) (h0 : sc ≠ 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {xf : Tcb}
    (hkf : post.kheap (specPtr f) = some (.tcb xf)) (hSCf : xf.tcbSchedContext = some (scNameA m sc)) :
    L.mem s (scA f) = sc := by
  obtain ⟨yf, hyf, ef⟩ := H.sch.tcb f hf
  have eqf := congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hyf.symm.trans hkf)))
  clear H hkf hyf
  have hsc : optScA m sc = some (scNameA m sc) := by rw [optScA, if_neg h0]; rfl
  exact optScA_eq_of (ef.symm.trans (eqf.trans (hSCf.trans hsc.symm))) fun e => hni.1 (Option.some.inj (hsc.symm.trans e))

end
end Fl4ProofsA64.P3.Endp
