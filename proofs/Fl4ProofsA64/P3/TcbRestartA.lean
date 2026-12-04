/-
P3 (AArch64): `sched.restart` refines l4v `fl4TcbRestart` over the merged relation.

Rust order: `is_stopped`; if stopped: `ipc::cancel_ipc`, `set_thread_state Restart`, the sporadic
unblock, `schedcontext::resume`, `is_schedulable`, `possible_switch_to`.

* **`restartOffInqA`**: the cancellation's writes miss every TCB's queue bits.
* **`SchedSRN.notReady_bitA`**: a clear `Q_QUEUED` bit is non-membership of every spec ready queue.
* **`restart_progA`**: Rust's `restart` as test, cancel, write and `restartTailProgA`.
* **`restart_refinesA`**: the composition.

[S] premises: `hon` (`t` on the current core), `hidle` (`t` is no core's idle thread), `tailS`
(at the post-`Restart` state a bound SC of `t` is on the current core; for `restart_refinesA` also active). [P]: the
platform premises of `ipcSchedOpsA` (`hc`, `hmb`, `hmax`, `htu`) and `hmbF`. The other premises
are the cancellation's caller-side tracking facts (`suspendCancelA`). No [J].
-/
import Fl4ProofsA64.P3.TcbRestartFrameA
import Fl4ProofsA64.P3.TcbRestartTailInactA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The cancellation misses the TCBs' queue bits. -/
theorem restartOffInqA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (hP : IPlacedA N Z.T E R Bf) {u K : U64} (hu : u ∈ Z.T)
    (hK : K = 3592#u64) :
    ¬ CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) (wa u K) := by
  have PE := hP.e
  have hua := H.core.tcbs u hu
  have hKv : K.val = 3592 := by
    subst hK; simp
  have hv : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
  have hty := (H.thT u).2 hu
  -- a word of a TCB of `T` at one of these offsets
  have tcb_off : ∀ t ∈ Z.T, ∀ k : Nat, k < 4096 → (wa u K).val = t.val + k → k = K.val := by
    intro t ht k hk e
    rw [hv] at e
    by_cases htu : t = u
    · subst t; omega
    · have h := H.place.apart t u .tcb .tcb ((H.thT t).2 ht) hty htu
      change t.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ t.val at h
      omega
  have hin : u.val ≤ (wa u K).val ∧ (wa u K).val < u.val + 4096 := by omega
  rintro ((h | h | h) | ⟨q, hq, h⟩ | ⟨sc, hc, h⟩)
  · rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h
    · have := PE.et e he u hu; omega
    · have := PE.rt r hr u hu; omega
    · obtain ⟨h1, h2⟩ := h
      have hk := tcb_off t ht ((wa u K).val - t.val) (by unfold TWOffN at h2; omega) (by omega)
      rw [hk] at h2
      unfold TWOffN at h2
      omega
    · rcases h with h | h
      · have := tcb_off t ht 3496 (by omega) h; omega
      · have := tcb_off t ht 3504 (by omega) h; omega
    · have := PE.bt _ h u hu; omega
  · rcases h with ⟨n, hn, h1, h2⟩ | ⟨t, ht, h⟩
    · have hpn : Z.th n = some (.other 64) → False := fun hp => by
        have hne : n ≠ u := by
          rintro rfl
          rw [hty] at hp
          cases hp
        have h := H.place.apart n u (.other 64) .tcb hp hty hne
        change n.val + 64 ≤ u.val ∨ u.val + 4096 ≤ n.val at h
        omega
      have := hP.n.disj n hn u hu; omega
    · have hta := PE.tcb t ht
      have hval : (wa u K).val = t.val + 3328 ∨ (wa u K).val = t.val + 3336 ∨ (wa u K).val = t.val + 256 ∨
          (wa u K).val = t.val + 3496 ∨ (wa u K).val = t.val + 3504 ∨ (wa u K).val = t.val + 3376 := by
        rcases h with h | h | h | h | h | h <;>
          rw [h] <;>
          (try simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.nextEp_eq, Notif.prevEp_eq]) <;>
          rw [Notif.tfield_val hta] <;> simp
      rcases hval with h | h | h | h | h | h <;>
        · have := tcb_off t ht _ (by omega) h; omega
  · have e : wa u K = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := h
    have hK' : (wa u K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa u K).val := by
      have h := H.place.ks u _ hty (fun irq => by
        have := H.place.irqK hty irq
        cases this)
      change u.val + 4096 ≤ (L.ksb s).val ∨ _ at h
      omega
    have hn := H.node_in H.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    rw [e] at hK'
    omega
  · have PEq := replyNextPlaceA (Z := Z) PE hq
    have PEp := replyPrevPlaceA (Z := Z) PE hq
    have := PE.rt q hq u hu
    rcases h with h | h
    · rw [h] at hin; omega
    · rw [h] at hin; omega
  · have hfoot : ScFootA Z.C m σ (wa u K) := by
      obtain ⟨y, k, hk, hx⟩ := H.scr.sc sc hc
      refine ⟨sc, hc, y, k, hk, ?_⟩
      have h32 := hx.hdr (K := 32#u64) (by simp) (by simp)
      have ee : scReplyA sc = scWA sc 32#u64 := by unfold scReplyA scWA layout.sc.REPLY; rfl
      rw [h, ee]
      exact hx.in_obj h32.2
    have hd := H.scp.th_out hfoot hty
    change (wa u K).val < u.val ∨ u.val + 4096 ≤ (wa u K).val at hd
    omega

/-- A clear `Q_QUEUED` bit is non-membership of every spec ready queue. -/
theorem _root_.Fl4ProofsA64.P3.Sched.SchedSRN.notReady_bitA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {t : U64}
    (ht : t ∈ Z.T) (h0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) :
    ∀ d p, specPtr t ∉ σ.readyQueues d p := by
  intro d p
  by_cases hd : d = 0
  · subst d
    let p' : U64 := UScalar.mk (BitVec.ofNat 64 p.toNat)
    have hp' : p'.val = p.toNat := by
      change p.toNat % 2^64 = p.toNat
      exact Nat.mod_eq_of_lt (by have := p.isLt; omega)
    have e : BitVec.ofNat 8 p'.val = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hp']
      exact Nat.mod_eq_of_lt p.isLt
    have hq := H.rest.rq p' (by rw [hp']; exact p.isLt)
    rw [← e, hq, mem_map_specPtrSc]
    exact H.core.notQ ht h0 H.sch.cpuCs (by rw [hp']; exact p.isLt)
  · rw [H.rest.rqDom _ _ hd]
    exact List.not_mem_nil

variable (st ar) in
/-- Rust's `restart` after the inlining of the sporadic unblock (module docstring). -/
theorem restart_progA (s : S) (a : A) (t : U64) :
    sched.restart st ar s a t = (do
      let b ← sched.is_stopped st s t
      if b then
        let r ← ipc.cancel_ipc st ar s a t
        let s2 ← sched.set_thread_state st r.1 t sched.TS_RESTART
        restartTailProgA st ar s2 r.2 t
      else ok (s, a)) := by
  have hsc : ∀ s', obj.Tcb.sc st t s' = ok (L.mem s' (scA t)) :=
    fun s' => eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s' t)
  unfold sched.restart restartTailProgA notification.unblock_sporadic
  simp only [hsc, bind_ok, Std.bind_assoc]
  rfl

/-- `restart_refinesA` with the two spec steps that reach the post-`Restart` state handed to `tailS`. -/
theorem restart_refinesAtA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hReply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
      ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r')
    (hE : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ (specPtr t))
    (hon : L.mem s (affA t) = L.cpu s)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (tailS : ∀ (s2 : S) (σ2 : State Unit) (Q : U64 → U64 → List U64) (RR : U64 → List U64) (σc : State Unit),
      SchedSRB st { Z with Q := Q, R := RR } m κ s2 σ2 (specPtr t) →
      (∃ y, σ2.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) →
      cancelIpc (Z := Unit) (specPtr t) σ = ({((), σc)}, False) →
      setThreadState (Z := Unit) (specPtr t) .restart σc = ({((), σ2)}, False) →
      (L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2)) :
    sched.restart st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      fl4TcbRestart (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      McpRelA Z.T m (L.mem out.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem out.1) σ' ∧
      StEqA Z.T (L.mem out.1) σ' ∧
      (¬runnable x.tcbState = true ∧ ¬idle x.tcbState →
        ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) ⦄ := by
  have ops := ipcSchedOpsA (st := st) (ar := ar) (κ := κ) hP P hc hmb hmax htu
  have hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ) := cancelScheduleA_of_placement P
  have PE := hP.e
  have T0 : StEqA Z.T (L.mem s) σ := fun u hu y hy => (HE.at_tcb hu hy).st
  obtain ⟨b, hb, hbiff⟩ := isStopped_eqA (st := st) (s := s) T0 ht hk
  rw [restart_progA st ar s a t, hb, bind_ok]
  have hspec0 : fl4TcbRestart (Z := Unit) (specPtr t) σ =
      (Fl4Spec.NonDet.when (¬runnable x.tcbState ∧ ¬idle x.tcbState) (do
        cancelIpc (specPtr t)
        setThreadState (specPtr t) .restart
        let sc ← getTcbObjRef Tcb.tcbSchedContext (specPtr t)
        ifSporadicCurScTestRefillUnblockCheck sc
        NonDet.maybeM fl4SchedContextResume sc
        testPossibleSwitchTo (specPtr t)) : SMonad Unit Unit) σ := by
    unfold fl4TcbRestart
    rw [nd_bind_oneSc (Notif.getThreadState_eq hk)]
  cases b with
  | false =>
    rw [if_neg (by simp), WP.spec_ok]
    have hns : ¬(¬runnable x.tcbState = true ∧ ¬idle x.tcbState) := fun h => by
      have := hbiff.2 h
      cases this
    refine ⟨rfl, σ, stack, ?_, RN, H, HE, HS, M, Y, T0, fun h => absurd h hns⟩
    rw [hspec0]
    unfold Fl4Spec.NonDet.when
    rw [if_neg hns]
    rfl
  | true =>
    have hstop := hbiff.1 rfl
    rw [if_pos rfl]
    obtain ⟨Q0, R0, H0⟩ := id H
    -- the thread is in no queue before the cancellation
    have hnqs0 : ∀ d p, specPtr t ∉ σ.readyQueues d p := by
      intro d p hm
      obtain ⟨x', hk', hr⟩ := H0.run.1 d p _ hm
      rw [hk] at hk'
      cases hk'
      exact hstop.1 hr
    have hnrel0 : specPtr t ∉ σ.releaseQueue := by
      intro hm
      obtain ⟨x', hk', hr⟩ := H0.run.2 _ hm
      rw [hk] at hk'
      cases hk'
      exact hstop.1 hr
    have hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := H0.toSchedSRN.qBit0 ht hon hnqs0
    have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 := (H0.toSchedSRN.relOn ht hon).2 hnrel0
    -- cancel_ipc
    refine WP.spec_bind (suspendCancelA ops.1 hSched ops.2.2.1 hP P s a σ H RN HE HS ht hk hReply hE hN hrep hC0) ?_
    rintro r ⟨ha, σ1, stk1, hc1, RN1, H1, HE1, HS1, w1, K1, x1, hk1, hfree⟩
    have hoff : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64) →
        L.mem r.1 (wa u K) = L.mem s (wa u K) := by
      intro u hu K hK
      refine w1.mem_eq (field_aligned (H0.core.tcbs u hu) ?_ ?_) (suspendOffTcbA H0.toSchedSRN hP hu hK)
      · rcases hK with rfl | rfl | rfl <;> simp
      · rcases hK with rfl | rfl | rfl <;> simp
    have hoffF : ∀ u ∈ Z.T, L.mem r.1 (flagsA u) = L.mem s (flagsA u) := fun u hu =>
      w1.mem_eq (field_aligned (H0.core.tcbs u hu) (K := 3456#u64) (by decide) (by decide))
        (suspendOffFlagsA H0.toSchedSRN hP hu)
    have hoffQ : L.mem r.1 (inqA t) = L.mem s (inqA t) :=
      w1.mem_eq (field_aligned (K := 3592#u64) (H0.core.tcbs t ht) (by simp) (by simp))
        (restartOffInqA H0.toSchedSRN hP ht rfl)
    have htcb1 : ∀ u ∈ Z.T, ∀ y, σ.kheap (specPtr u) = some (.tcb y) →
        ∃ y', σ1.kheap (specPtr u) = some (.tcb y') ∧ y'.tcbMcpriority = y.tcbMcpriority ∧
          y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags := by
      intro u _ y hy
      obtain ⟨y1, hy1, e1⟩ := K1.tcb _ _ hy
      exact ⟨y1, hy1, by rw [e1], by rw [e1], by rw [e1]⟩
    have hsc1 : ∀ c ∈ Z.C, ∃ y n y', σ.kheap (scNameA m c) = some (.schedContext y n) ∧
        σ1.kheap (scNameA m c) = some (.schedContext y' n) ∧ y'.scYieldFrom = y.scYieldFrom := by
      intro c hc'
      obtain ⟨y, n, hy, -⟩ := H0.scr.sc c hc'
      obtain ⟨y', hy', e⟩ := K1.sc _ _ _ hy
      exact ⟨y, n, y', hy, hy', by rw [e]⟩
    obtain ⟨M1, Y1⟩ := yieldFrameA (mem' := L.mem r.1) (σ' := σ1) M Y
      (fun u hu => ⟨hoff u hu 3440#u64 (Or.inl rfl), hoffF u hu⟩)
      (fun u hu => hoff u hu 3472#u64 (Or.inr (Or.inl rfl)))
      htcb1 hsc1
    -- set Restart
    obtain ⟨Q1, R1, H1'⟩ := H1
    have T1 : StEqA Z.T (L.mem r.1) σ1 := fun u hu y hy => (HE1.at_tcb hu hy).st
    have hv : sched.TS_RESTART.val = tsCodeA .restart := by unfold sched.TS_RESTART; rfl
    refine WP.spec_bind (WP.spec_and
      (set_thread_state_exAnyA (Z := { Z with Q := Q1, R := R1 }) H1' T1 ht hk1 (ts := .restart) rfl hv)
      (restartStateIpcA (Z := Z) hP P (Q := Q1) (RR := R1) (H1'.toB (specPtr t)) T1 RN1 HE1 HS1 ht hk1 hfree)) ?_
    rintro s2 ⟨⟨σ2, hsts, hkh2, H2, T2, w2⟩, RN2, E2, S2⟩
    have hσ2 : σ2 = stsActA (updKSc σ1 (specPtr t) (.tcb { x1 with tcbState := .restart })) (specPtr t) :=
      congrArg Prod.snd (Set.singleton_eq_singleton_iff.1
        (congrArg Prod.fst (hsts.symm.trans (setThreadState_stsActExA hk1 _))))
    rw [← hσ2] at RN2 E2 S2
    have h2t : σ2.kheap (specPtr t) = some (.tcb { x1 with tcbState := .restart }) := by
      rw [hkh2, updKSc_same]
    have h2far : ∀ q, q ≠ specPtr t → σ2.kheap q = σ1.kheap q := fun q hq => by
      rw [hkh2, updKSc_kheap, Function.update_of_ne hq]
    have off2 : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64 ∨ K = 3592#u64 ∨ K = 3456#u64) →
        L.mem s2 (wa u K) = L.mem r.1 (wa u K) := by
      intro u hu K hK
      have hua := PE.tcb u hu
      have hKv : K.val = 3440 ∨ K.val = 3472 ∨ K.val = 3520 ∨ K.val = 3592 ∨ K.val = 3456 := by
        rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp
      have hv' : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
      refine w2.mem_eq (field_aligned (H1'.core.tcbs u hu) (by omega)
        (by rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp)) (fun h => ?_)
      rcases h with h | h
      · have h' := congrArg UScalar.val h
        rw [hv', val_st (hP.n.tcb t ht)] at h'
        by_cases e : u = t
        · subst u; omega
        · have := tcb_disj PE ht hu e; omega
      · have hty := (H1'.thT u).2 hu
        have hK' : (wa u K).val < (L.ksb r.1).val ∨ (L.ksb r.1).val + ksSizeA ≤ (wa u K).val := by
          have g := H1'.place.ks u _ hty (fun irq => by
            have := H1'.place.irqK hty irq
            cases this)
          change u.val + 4096 ≤ (L.ksb r.1).val ∨ _ at g
          omega
        have hn := H1'.node_in H1'.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
        rw [h] at hK'
        omega
    obtain ⟨M2, Y2⟩ := yieldFrameA (mem' := L.mem s2) (σ' := σ2) M1 Y1
      (fun u hu => ⟨off2 u hu 3440#u64 (Or.inl rfl), off2 u hu 3456#u64 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)
      (fun u hu => off2 u hu 3472#u64 (Or.inr (Or.inl rfl)))
      (fun u _ y hy => by
        by_cases e : specPtr u = specPtr t
        · rw [e, hk1] at hy
          cases hy
          exact ⟨{ x1 with tcbState := .restart }, by rw [e]; exact h2t, rfl, rfl, rfl⟩
        · exact ⟨y, by rw [h2far _ e]; exact hy, rfl, rfl, rfl⟩)
      (fun c hc' => by
        obtain ⟨y, n, hy, -⟩ := H1'.scr.sc c hc'
        exact ⟨y, n, y, hy, by rw [h2far _ (fun h => by rw [h, hk1] at hy; cases hy)]; exact hy, rfl⟩)
    -- the SC tail
    have hon2 : L.mem s2 (affA t) = L.cpu s2 := by
      have e1 : L.mem s2 (affA t) = L.mem s (affA t) :=
        (off2 t ht 3520#u64 (Or.inr (Or.inr (Or.inl rfl)))).trans (hoff t ht 3520#u64 (Or.inr (Or.inr rfl)))
      rw [e1, w2.2.1, w1.2.1]
      exact hon
    have hq2 : L.mem s2 (inqA t) = L.mem s (inqA t) :=
      (off2 t ht 3592#u64 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hoffQ
    have hnqs2 : ∀ d p, specPtr t ∉ σ2.readyQueues d p :=
      H2.toSchedSRN.notReady_bitA ht (by rw [hq2]; exact hq0)
    have hnrel2 : specPtr t ∉ σ2.releaseQueue :=
      (H2.toSchedSRN.relOn ht hon2).1 (by rw [hq2]; exact hr0)
    have hcpu := tailS s2 σ2 Q1 R1 σ1 H2 ⟨_, h2t, rfl⟩ hc1 hsts
    rw [ha]
    refine WP.spec_mono (restartTailAnyA (ar := ar) (a1 := a) H2 T2 ht h2t rfl hon2 (hmbF a) hidle hnqs2 hnrel2
      hcpu) ?_
    rintro out ⟨ho, σ3, Q', R', htail, H3, T3, F⟩
    obtain ⟨RN3, E3, S3, M3, Y3, -⟩ := mcsStepFramesA (Z := { Z with Q := Q1, R := R1 }) hP P
      H2.toSchedSRN F.fr F.mem F.sc RN2 E2 S2 M2 Y2
    refine ⟨ho, σ3, stk1, ?_, RN3, ⟨Q', R', H3⟩, E3, S3, M3, Y3, T3, fun _ => ?_⟩
    · rw [hspec0]
      unfold Fl4Spec.NonDet.when
      rw [if_pos hstop, nd_bind_oneSc hc1, nd_bind_oneSc hsts]
      change (threadGet Tcb.tcbSchedContext (specPtr t) >>= _) σ2 = _
      rw [nd_bind_oneSc (threadGet_eqSc _ h2t)]
      exact htail
    · obtain ⟨y, hy, e⟩ := F.tcb _ h2t
      exact ⟨y, hy, e⟩

/-- **`sched.restart` refines `fl4TcbRestart`** (module docstring). -/
theorem restart_refinesA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hReply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
      ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r')
    (hE : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ (specPtr t))
    (hon : L.mem s (affA t) = L.cpu s)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (tailS : ∀ (s2 : S) (σ2 : State Unit) (Q : U64 → U64 → List U64) (RR : U64 → List U64),
      SchedSRB st { Z with Q := Q, R := RR } m κ s2 σ2 (specPtr t) →
      (∃ y, σ2.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) →
      (∀ sc y n, L.mem s2 (scA t) = sc → sc ≠ 0#u64 →
        σ2.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      (L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2)) :
    sched.restart st ar s a t ⦃ out => out.2 = a ∧ ∃ σ' stack',
      fl4TcbRestart (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      NtfnStateRel N Z.T (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack' ∧
      McpRelA Z.T m (L.mem out.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem out.1) σ' ∧
      StEqA Z.T (L.mem out.1) σ' ∧
      (¬runnable x.tcbState = true ∧ ¬idle x.tcbState →
        ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) ⦄ :=
  restart_refinesAtA (st := st) (ar := ar) (κ := κ) hP P hc hmb hmbF hmax htu s a σ H RN HE HS M Y hC0 ht hk hReply hE hN hrep hon hidle (fun s2 σ2 Q RR _ h h' _ _ => (tailS s2 σ2 Q RR h h').2)

end
end
end Fl4ProofsA64.P3.Endp
