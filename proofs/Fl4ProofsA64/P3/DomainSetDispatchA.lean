/-
P3 (AArch64): DomainSetSet dispatch and ordered validation.
[S] The successful local path uses the A64 one-domain configuration.
The remote stall is kept in the extracted program so a caller must
establish its real post before composing the scheduling update.
-/
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.NtfnSpecA
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.ScYieldQueueA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {s : S} {a : A} {len slot buf : U64} {b c d fp : Bool}
variable {extra : Array obj.Slot 3#usize}

theorem decodeDomain_programA {lbl : U64} :
    syscall.decode_invocation st ar s a lbl len slot .Domain b c d fp buf extra =
      if fp then ok (.Err (.Sys (.InvalidCapability 0#u64)), s, a)
      else domain.decode st ar s a lbl len buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

theorem domainSet_emptyA :
    domain.decode st ar s a fl4_abi.label.DomainSetSet 0#u64 buf extra =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  simp [domain.decode, cur_thread_ok, error.truncated, bind_ok]

theorem domainSet_rangeA {dom : U64} (hl : len ≠ 0#u64)
    (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok dom) (hb : dom ≥ layout.NUM_DOMAINS) :
    domain.decode st ar s a fl4_abi.label.DomainSetSet len buf extra =
      ok (.Err (.Sys (.InvalidArgument 0#u64)), s, a) := by
  simp only [domain.decode, cur_thread_ok, bind_ok, if_pos rfl, if_neg hl, hd, if_pos hb, error.invalid_arg, if_true]

theorem domainSet_noExtraA {dom : U64} (hl : len ≠ 0#u64)
    (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok dom) (hb : ¬ dom ≥ layout.NUM_DOMAINS)
    (he : Array.index_usize extra 0#usize = ok (0#u64 : obj.Slot)) :
    domain.decode st ar s a fl4_abi.label.DomainSetSet len buf extra =
      ok (.Err (.Sys .TruncatedMessage), s, a) := by
  rw [domain.decode, cur_thread_ok, bind_ok, if_pos rfl, if_neg hl, hd, bind_ok, if_neg hb, he, bind_ok]
  simp [obj.Slot.is_null, error.truncated, bind_ok]

theorem domainSet_wrongExtraA {dom x0 : U64} {cap : capability.Cap} (hl : len ≠ 0#u64)
    (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok dom) (hb : ¬ dom ≥ layout.NUM_DOMAINS)
    (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
    (hc : obj.Slot.cap st x0 s = ok cap) (hn : ∀ t, cap ≠ .Thread t) :
    domain.decode st ar s a fl4_abi.label.DomainSetSet len buf extra =
      ok (.Err (.Sys (.InvalidArgument 1#u64)), s, a) := by
  rw [domain.decode, cur_thread_ok, bind_ok, if_pos rfl, if_neg hl, hd, bind_ok, if_neg hb, he, bind_ok]
  simp only [obj.Slot.is_null, bind_ok, decide_eq_true_eq, if_neg hx, hc]
  cases cap <;> first | exact (hn _ rfl).elim | simp only [error.invalid_arg, bind_ok]

/-- The accepted branch of the concrete decoder, with the stall, Restart
and scheduling update in their actual order. -/
theorem domainSet_acceptA {dom x0 t : U64} (hl : len ≠ 0#u64)
    (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok dom) (hb : ¬ dom ≥ layout.NUM_DOMAINS)
    (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
    (hc : obj.Slot.cap st x0 s = ok (.Thread t)) :
    domain.decode st ar s a fl4_abi.label.DomainSetSet len buf extra = (do
      let (s1, a1) ← smp.remote_tcb_stall st ar s a t
      let s2 ← sched.set_thread_state st s1 (L.curW s) sched.TS_RESTART
      let s3 ← sched.set_domain st s2 t dom
      ok (.Ok (), s3, a1)) := by
  rw [domain.decode, cur_thread_ok, bind_ok, if_pos rfl, if_neg hl, hd, bind_ok, if_neg hb, he, bind_ok]
  simp [obj.Slot.is_null, hx, hc, bind_ok]

end

section
variable {σ : State Unit}

/-- DomainSet has four distinct outcomes before dispatching to setDomain.
Validation of the domain word precedes inspecting the extra capabilities. -/
theorem domainSet_specA (args : List Data) (caps : List (Cap × CslotPtr)) :
    (decodeDomainSet (Z := Unit) args caps).run σ =
      ({((match args with
        | [] => .error .truncatedMessage
        | dom :: _ =>
          if dom.toNat ≥ numDomains then .error (.invalidArgument 0)
          else match caps with
            | [] => .error .truncatedMessage
            | (.threadCap t, _) :: _ => .ok (.invokeDomainSet t (ucast domainLen dom))
            | _ => .error (.invalidArgument 1)), σ)}, False) := by
  cases args with
  | nil =>
    simp only [decodeDomainSet, Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
    rfl
  | cons dom rest =>
    by_cases h : dom.toNat ≥ numDomains
    · simp only [decodeDomainSet, unat, Fl4Spec.NonDetE.whenE, if_pos h,
        Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
      rfl
    · simp only [decodeDomainSet, unat, Fl4Spec.NonDetE.whenE, if_neg h,
        Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]
      cases caps with
      | nil =>
        simp only [List.length_nil, if_pos rfl, if_true, Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
        rfl
      | cons cap caps =>
        obtain ⟨cap, ptr⟩ := cap
        simp only [List.length_cons, Nat.succ_ne_zero, if_false, ndE_pure_bindD]
        cases cap <;> rfl

/-- [S] The one-domain branch needs no VCPU or FPU domain preparation. -/
theorem invokeDomainSet_sameA {t : ObjRef} {d : Domain} (h : σ.curDomain = d) :
    invokeDomain (Z := Unit) (.invokeDomainSet t d) σ = setDomain t d σ := by
  change (archPrepareSetDomain t d >>= fun _ => setDomain t d) σ = _
  have prep : archPrepareSetDomain (Z := Unit) t d σ = ({((), σ)}, False) := by
    unfold archPrepareSetDomain
    rw [Sched.nd_gets_bindSc]
    simp [h, Fl4Spec.NonDet.when]
    rfl
  rw [Sched.nd_bind_oneSc prep]

end

open Sched in
/-- Rewriting the existing zero domain is invisible to both stores.
The concrete state itself can change, so retain its aligned-word frame. -/
private theorem domainWord_zeroA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ) {t : U64} (ht : t ∈ Z.T) :
    obj.Tcb.set_domain st t s 0#u64 ⦃ s' =>
      threadSetDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ)}, False) ∧
      WritesIn st s s' (fun _ => False) ∧ SchedSRA st Z m κ s' σ ∧ StEqA Z.T (L.mem s') σ ⦄ := by
  obtain ⟨x, hk, hd, hw, -⟩ := H.rest.prio t ht
  have hspec : threadSetDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ)}, False) := by
    unfold threadSetDomain
    rw [Notif.threadSet_eq _ hk]
    have e : Notif.updK σ (specPtr t) (.tcb { x with tcbDomain := 0 }) = σ := by
      rw [← hd]
      unfold Notif.updK
      rw [show ({ x with tcbDomain := x.tcbDomain } : Tcb) = x from rfl, ← hk, Function.update_eq_self]
    rw [e]
  have hal : Aligned (domA t) := field_aligned (H.core.tcbs t ht) (by decide) (by decide)
  have hf : WritesIn st s (L.wr s (domA t) 0#u64) (fun _ => False) := by
    refine ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb _ => ?_⟩
    rw [L.mem_wr _ _ _ _ hal hb]
    split
    · next h => rw [← h, hw]
    · rfl
  unfold obj.Tcb.set_domain
  have off : layout.tcb.DOMAIN = ok 3432#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.DOMAIN.spec
  rw [off]
  simp only [bind_ok, lift, L.write_eq]
  refine (WP.spec_ok _).2 ⟨hspec, hf, ?_, ?_⟩
  · exact H.stableR hf (fun _ h => h.elim)
      ⟨SFixA.refl _, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩,
        fun _ _ _ _ => rfl, fun _ x h => ⟨x, h⟩, fun _ x h => ⟨x, h, rfl⟩⟩ H.run H.rd
  · exact hs.keep (fun u hu => hf.mem_eq (by
        rw [stA_eq]
        exact field_aligned (H.core.tcbs u hu) (by decide) (by decide)) id) (fun _ x h => ⟨x, h, rfl⟩)

open Sched in
private theorem domainQueueStatesA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ)
    (hk : σ'.kheap = σ.kheap) (F : MFrA (st := st) Z m s s' σ σ') :
    StEqA Z.T (L.mem s') σ' :=
  hs.keep (fun t ht => by
    rw [stA_eq]
    exact yieldWordKeepA H.toSchedSRN H.curT (F.wr.mono fun _ h => Or.inl h) ht (Or.inl rfl))
    (fun _ x h => ⟨x, hk ▸ h, rfl⟩)

open Sched in
/-- [S] The target is on this core. Dequeue it, write the single domain,
enqueue if schedulable, and reschedule exactly when it is current. -/
theorem setDomain_localA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ)
    {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) :
    sched.set_domain st s t 0#u64 ⦃ s' => ∃ σ' Q',
      setDomain (Z := Unit) (specPtr t) 0 σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ⦄ := by
  have finish {Q₁ : U64 → U64 → List U64} {s₁ : S} {σ₁ : State Unit}
      (H₁ : SchedSRA st { Z with Q := Q₁ } m κ s₁ σ₁) (hs₁ : StEqA Z.T (L.mem s₁) σ₁) :
      (do
        let ct ← sched.cur_thread st s₁
        let same ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t ct
        if same then sched.reschedule_required st s₁ else ok s₁) ⦃ s' =>
          ∃ σ' Q', Fl4Spec.NonDet.when (specPtr t = σ.curThread)
            (rescheduleRequired (Z := Unit)) σ₁ = ({((), σ')}, False) ∧
            SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ⦄ := by
    have cur : σ.curThread = specPtr (L.curW s₁) := by
      exact H.sch.cur.symm.trans (H₁.sch.cur.trans H₁.sch.curThread)
    simp only [cur_thread_ok, bind_ok, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, decide_eq_true_eq, cur]
    by_cases h : t = L.curW s₁
    · rw [if_pos h]
      rw [Fl4Spec.NonDet.when, if_pos (congrArg specPtr h)]
      refine WP.spec_mono (reschedule_required_refinesA H₁ hs₁) ?_
      rintro s₂ ⟨σ₂, Q₂, he, hk, -, hw, H₂⟩
      have hs₂ := domainQueueStatesA H₁ hs₁ hk (MFrA.of_sw (m := m) hk hw)
      exact ⟨σ₂, Q₂, he, H₂, hs₂⟩
    · rw [if_neg h, Fl4Spec.NonDet.when, if_neg (fun e => h (specPtr_inj e))]
      exact (WP.spec_ok _).2 ⟨σ₁, Q₁, rfl, H₁, hs₁⟩
  unfold sched.set_domain
  refine WP.spec_bind (dequeue_refines_localA H ht hon) ?_
  rintro s1 ⟨σ1, hdeq, hk1, -, -, H1, F1⟩
  have hs1 := domainQueueStatesA H hs hk1 F1
  refine WP.spec_bind (domainWord_zeroA H1 hs1 ht) ?_
  rintro s2 ⟨hword, -, H2, hs2⟩
  have hlocal := yieldAffKeepA H H2 ht ht hon
  rw [is_schedulable_eqA, bind_ok, schedulable_eqA H2.toSchedSRN ht (H2.relOn ht hlocal) hs2]
  have spec : setDomain (Z := Unit) (specPtr t) 0 σ =
      (do
        Fl4Spec.NonDet.when (schedulable (specPtr t) σ1 = true)
          (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t))
        Fl4Spec.NonDet.when (specPtr t = σ.curThread) (rescheduleRequired (Z := Unit))) σ1 := by
    unfold setDomain
    rw [nd_gets_bindSc, nd_bind_oneSc hdeq, nd_bind_oneSc hword, nd_gets_bindSc]
  by_cases h : schedulable (specPtr t) σ1 = true
  · rw [if_pos h, spec]
    obtain ⟨hrun, hnrel⟩ := schedulable_partsA h
    refine WP.spec_bind (enqueue_refines_localA H2 t ht hlocal
      (fun _ => (H2.relOn ht hlocal).2 hnrel) hrun) ?_
    rintro s3 ⟨σ3, henq, hk3, -, -, w3, H3⟩
    have f3 := MFrA.of_sw (m := m) hk3 (w3.mono fun _ h => H2.toSchedSRN.enq_swr ht h)
    have hs3 := domainQueueStatesA H2 hs2 hk3 f3
    refine WP.spec_mono (finish H3 hs3) ?_
    rintro s4 ⟨σ4, Q4, he, hS, hT⟩
    refine ⟨σ4, Q4, ?_, hS, hT⟩
    rw [Fl4Spec.NonDet.when, if_pos h, nd_bind_oneSc henq]
    exact he
  · rw [if_neg h, bind_ok, spec]
    refine WP.spec_mono (finish H2 hs2) ?_
    rintro s4 ⟨σ4, Q4, he, hS, hT⟩
    refine ⟨σ4, Q4, ?_, hS, hT⟩
    rw [Fl4Spec.NonDet.when, if_neg h]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl)]
    exact he

open Sched in
/-- [S] Successful DomainSet on the one-domain configuration, with a
local target and a concrete no-op stall. The stall premise also excludes
a guest target that would require stalling a remote RUN_CALLER. -/
theorem decodeInvocation_domainSet_localA {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
    [L : LawfulStore st] {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {a : A}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hs : StEqA Z.T (L.mem s) σ)
    {len src buf x0 t : U64} {extra : Array obj.Slot 3#usize} {block call donate : Bool}
    (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    {xc : Tcb} (hc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc))
    (hr : runnable xc.tcbState = true)
    (hl : len ≠ 0#u64) (hd : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
    (he : Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
    (hextra : obj.Slot.cap st x0 s = ok (.Thread t)) :
    syscall.decode_invocation st ar s a fl4_abi.label.DomainSetSet len src .Domain block call donate
      false buf extra ⦃ r => r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σ1 σ2 Q',
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeDomain (Z := Unit) (.invokeDomainSet (specPtr t) 0) σ1 = ({((), σ2)}, False) ∧
      SchedSRA st {Z with Q := Q'} m κ r.2.1 σ2 ∧ StEqA Z.T (L.mem r.2.1) σ2 ⦄ := by
  rw [decodeDomain_programA]
  change domain.decode st ar s a fl4_abi.label.DomainSetSet len buf extra ⦃ _ => _ ⦄
  have hb : ¬ (0#u64 : U64) ≥ layout.NUM_DOMAINS := by
    rw [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
    decide
  rw [domainSet_acceptA hl hd hb he hx hextra, hstall, bind_ok]
  have code : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H hs H.curT hc hr (ts := .restart) rfl code) ?_
  rintro s1 ⟨σ1, hR, H1, hs1, -, -⟩
  refine WP.spec_bind (setDomain_localA H1 hs1 ht (yieldAffKeepA H H1 ht ht hon)) ?_
  rintro s2 ⟨σ2, Q', hD, H2, hs2⟩
  exact (WP.spec_ok _).2 ⟨rfl, rfl, σ1, σ2, Q', by simpa only [H.sch.curThread] using hR,
    (invokeDomainSet_sameA H1.rest.curDom.1).trans hD, H2, hs2⟩

end

end Fl4ProofsA64.P3
