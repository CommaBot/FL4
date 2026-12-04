/-
P3 (AArch64): the Resume (13) and Suspend (12) invocations over the merged relation.

Rust: `tcb.restart_caller` (the caller's `TS_RESTART` write), then `sched.restart` /
`sched.suspend`, answering `Ok`.

* **`restartCaller_mcsA`**: the caller's `Restart` keeps every merged view.
* **`TcbIpcViewsA`**: the merged views a TCB invocation hands on.
* **`tcbResume_localA`**: label 13 against `fl4PerformInvocation` of `invokeTCB (resume t)`.
* **`tcbSuspend_localA`**: label 12 against `fl4PerformInvocation` of `invokeTCB (suspend t)`.

[S] premises: a quiet `remote_tcb_stall` (`hstall`) and the caller-side facts of
`restart_refinesA` / `suspend_refinesA` at the post-`Restart` state (`tgt`). [P]: their platform
premises. No [J].
-/
import Fl4ProofsA64.P3.TcbRestartA
import Fl4ProofsA64.P3.LocalInvokePostA
import Fl4ProofsA64.P3.TcbInvokeDispatchA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The merged views a TCB invocation hands on. -/
structure TcbIpcViewsA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (stack : U64 → List U64) (s : S)
    (σ : State Unit) : Prop where
  rel : IpcSchedRelA st Z m κ s σ
  ntfn : NtfnStateRel N Z.T (L.mem s) σ
  ep : EpStateRel Z.T E R Bf (L.mem s) σ
  stk : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack
  mcp : McpRelA Z.T m (L.mem s) σ
  yld : YieldRelA Z.T Z.C m (L.mem s) σ

/-- **The caller's `Restart` keeps every merged view.** -/
theorem restartCaller_mcsA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ)
    {x : Tcb} (hx : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) (hr : runnable x.tcbState = true) :
    tcb.restart_caller st s ⦃ s1 => ∃ σ1,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      TcbIpcViewsA st Z m κ N E R Bf stack s1 σ1 ⦄ := by
  have PE := hP.e
  obtain ⟨Q0, R0, H0⟩ := id V.rel
  have hc : L.curW s ∈ Z.T := H0.curT
  have T0 : StEqA Z.T (L.mem s) σ := fun u hu y hy => (V.ep.at_tcb hu hy).st
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by unfold sched.TS_RESTART; rfl
  have hfree : IpcFreeA x.tcbState := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> intro e <;> rw [e] at hr <;> cases hr
  have hcur : σ.curThread = specPtr (L.curW s) := H0.sch.curThread
  unfold tcb.restart_caller
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  rintro t1 ht1
  rw [show t1 = L.curW s from ht1]
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (sc_set_runnable_stateA (Z := { Z with Q := Q0, R := R0 }) H0 T0 hc hx hr (ts := .restart) rfl hv)
    (set_thread_state_exAnyA (Z := { Z with Q := Q0, R := R0 }) H0 T0 hc hx (ts := .restart) rfl hv))
    (restartStateIpcA (Z := Z) hP P (Q := Q0) (RR := R0) (H0.toB (specPtr (L.curW s))) T0 V.ntfn V.ep
      V.stk hc hx hfree)) ?_
  rintro s1 ⟨⟨⟨σ1, hsts, H1, T1, hkh, -⟩, ⟨-, -, -, -, -, w⟩⟩, RN1, E1, S1⟩
  have hσ1 : σ1 = stsActA (updKSc σ (specPtr (L.curW s)) (.tcb { x with tcbState := .restart }))
      (specPtr (L.curW s)) :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1
      (congrArg Prod.fst (hsts.symm.trans (setThreadState_stsActExA hx _))))
  rw [← hσ1] at RN1 E1 S1
  have h1t : σ1.kheap (specPtr (L.curW s)) = some (.tcb { x with tcbState := .restart }) := by
    rw [hkh, updKSc_same]
  have h1far : ∀ q, q ≠ specPtr (L.curW s) → σ1.kheap q = σ.kheap q := fun q hq => by
    rw [hkh, updKSc_kheap, Function.update_of_ne hq]
  have off : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64) →
      L.mem s1 (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    have hua := PE.tcb u hu
    have hKv : K.val = 3440 ∨ K.val = 3472 ∨ K.val = 3456 := by rcases hK with rfl | rfl | rfl <;> simp
    have hv' : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
    refine w.mem_eq (field_aligned (H0.core.tcbs u hu) (by omega) (by rcases hK with rfl | rfl | rfl <;> simp))
      (fun h => ?_)
    rcases h with h | h
    · have h' := congrArg UScalar.val h
      rw [hv', val_st (hP.n.tcb _ hc)] at h'
      by_cases e : u = L.curW s
      · subst u; omega
      · have := tcb_disj PE hc hu e; omega
    · have hty := (H0.thT u).2 hu
      have hK' : (wa u K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa u K).val := by
        have g := H0.place.ks u _ hty (fun irq => by
          have := H0.place.irqK hty irq
          cases this)
        change u.val + 4096 ≤ (L.ksb s).val ∨ _ at g
        omega
      have hn := H0.node_in H0.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
      rw [h] at hK'
      omega
  obtain ⟨M1, Y1⟩ := yieldFrameA (mem' := L.mem s1) (σ' := σ1) V.mcp V.yld
    (fun u hu => ⟨off u hu 3440#u64 (Or.inl rfl), off u hu 3456#u64 (Or.inr (Or.inr rfl))⟩)
    (fun u hu => off u hu 3472#u64 (Or.inr (Or.inl rfl)))
    (fun u _ y hy => by
      by_cases e : specPtr u = specPtr (L.curW s)
      · rw [e, hx] at hy
        cases hy
        exact ⟨{ x with tcbState := .restart }, by rw [e]; exact h1t, rfl, rfl, rfl⟩
      · exact ⟨y, by rw [h1far _ e]; exact hy, rfl, rfl, rfl⟩)
    (fun c hc' => by
      obtain ⟨y, n, hy, -⟩ := H0.scr.sc c hc'
      exact ⟨y, n, y, hy, by rw [h1far _ (fun h => by rw [h, hx] at hy; cases hy)]; exact hy, rfl⟩)
  exact ⟨σ1, by rw [hcur]; exact hsts, ⟨⟨Q0, R0, H1⟩, RN1, E1, S1, M1, Y1⟩⟩

/-- **Resume (label 13)** (module docstring). -/
theorem tcbResume_localA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {ctx : tcb.Ctx} {block call donate : Bool}
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    {xc : Tcb} (hxc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc)) (hrc : runnable xc.tcbState = true)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (tgt : ∀ (s1 : S) (σ1 : State Unit),
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      TcbIpcViewsA st Z m κ N E R Bf stack s1 σ1 → ∃ x, σ1.kheap (specPtr t) = some (.tcb x) ∧
      (∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
        ∃ xr, σ1.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ1 r') ∧
      (∀ e', epBlocked x.tcbState = some e' → L.mem s1 (tBlockA t) ∈ E ∧
        ∃ z, σ1.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue) ∧
      (∀ n', x.tcbState = .blockedOnNotification n' → L.mem s1 (tBlockA t) ∈ N ∧
        ∃ z, σ1.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue) ∧
      RepOKA σ1 (specPtr t) ∧ L.mem s1 (affA t) = L.cpu s1 ∧
      (∀ (s2 : S) (σ2 : State Unit) (Q : U64 → U64 → List U64) (RR : U64 → List U64),
        SchedSRB st { Z with Q := Q, R := RR } m κ s2 σ2 (specPtr t) →
        (∃ y, σ2.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) →
        (∀ sc y n, L.mem s2 (scA t) = sc → sc ≠ 0#u64 →
          σ2.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
        (L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2))) :
    tcb.decode st ar s a fl4_abi.label.TCBResume t ctx ⦃ LocalInvokePostA
      (fun s' a' σ' => a' = a ∧ ∃ stack', TcbIpcViewsA st Z m κ N E R Bf stack' s' σ')
      block call donate (.invokeTCB (.resume (specPtr t))) σ ⦄ := by
  rw [tcbResume_programA hstall]
  refine WP.spec_bind (restartCaller_mcsA hP P V hxc hrc) ?_
  rintro s1 ⟨σ1, hsts, V1⟩
  obtain ⟨x, hk, hReply, hE, hN, hrep, hon, tailS⟩ := tgt s1 σ1 hsts V1
  refine WP.spec_bind (restart_refinesA hP P hc hmb hmbF hmax htu s1 a σ1 V1.rel V1.ntfn V1.ep V1.stk
    V1.mcp V1.yld hC0 ht hk hReply hE hN hrep hon hidle tailS) ?_
  rintro ⟨s2, a2⟩ ⟨ha, σ2, stk2, hspec, RN2, H2, E2, S2, M2, Y2, -, -⟩
  refine (WP.spec_ok (core.result.Result.Ok (), s2, a2)).2 ?_
  refine ⟨rfl, σ1, σ2, [], hsts, ?_, ha, stk2, ⟨H2, RN2, E2, S2, M2, Y2⟩⟩
  unfold fl4PerformInvocation fl4InvokeTcb
  apply mem_liftED
  refine mem_bind_ndD (x := ((), σ2)) ?_ rfl
  rw [hspec]
  rfl

/-- **Suspend (label 12)** (module docstring). -/
theorem tcbSuspend_localA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) {ctx : tcb.Ctx} {block call donate : Bool}
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    {xc : Tcb} (hxc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc)) (hrc : runnable xc.tcbState = true)
    (tgt : ∀ (s1 : S) (σ1 : State Unit),
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      TcbIpcViewsA st Z m κ N E R Bf stack s1 σ1 → ∃ x, σ1.kheap (specPtr t) = some (.tcb x) ∧
      (∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
        ∃ xr, σ1.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ1 r') ∧
      (∀ e', epBlocked x.tcbState = some e' → L.mem s1 (tBlockA t) ∈ E ∧
        ∃ z, σ1.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue) ∧
      (∀ n', x.tcbState = .blockedOnNotification n' → L.mem s1 (tBlockA t) ∈ N ∧
        ∃ z, σ1.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue) ∧
      RepOKA σ1 (specPtr t) ∧ L.mem s1 (runVcpuA t) = 0#u64 ∧ x.tcbExt.tcbRunVcpu = none ∧
      L.mem s1 (affA t) = L.cpu s1) :
    tcb.decode st ar s a fl4_abi.label.TCBSuspend t ctx ⦃ LocalInvokePostA
      (fun s' a' σ' => a' = a ∧ ∃ stack', TcbIpcViewsA st Z m κ N E R Bf stack' s' σ')
      block call donate (.invokeTCB (.suspend (specPtr t))) σ ⦄ := by
  rw [tcbSuspend_programA hstall]
  refine WP.spec_bind (restartCaller_mcsA hP P V hxc hrc) ?_
  rintro s1 ⟨σ1, hsts, V1⟩
  obtain ⟨x, hk, hReply, hE, hN, hrep, hrun0, hrunS, hon⟩ := tgt s1 σ1 hsts V1
  refine WP.spec_bind (suspend_refinesA hP P hc hmb hmax htu s1 a σ1 V1.rel V1.ntfn V1.ep V1.stk
    V1.mcp V1.yld hC0 ht hk hReply hE hN hrep hrun0 hrunS hon) ?_
  rintro ⟨s2, a2⟩ ⟨ha, σ2, stk2, hspec, RN2, H2, E2, S2, M2, Y2, -, -⟩
  refine (WP.spec_ok (core.result.Result.Ok (), s2, a2)).2 ?_
  refine ⟨rfl, σ1, σ2, [], hsts, ?_, ha, stk2, ⟨H2, RN2, E2, S2, M2, Y2⟩⟩
  have s0 := fl4CancelRun_quietA hk hrunS
  rw [nd_bind_oneSc s0] at hspec
  unfold fl4PerformInvocation fl4InvokeTcb invokeTcb
  refine mem_bindE_okD (a := ()) (s' := σ1) (mem_liftED (by rw [s0]; rfl)) ?_
  apply mem_liftED
  refine mem_bind_ndD (x := ((), σ2)) ?_ rfl
  rw [hspec]
  rfl

end
end
end Fl4ProofsA64.P3.Endp
