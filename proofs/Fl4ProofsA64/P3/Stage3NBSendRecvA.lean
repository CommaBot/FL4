/-
P3 (aarch64, A64-P3 line RecvPreA): **`NBSendRecv` / `NBSendWait` whose send half finds no receiver**.

Both run inside one kernel-entry body: `handle_invocation` (call = false, block = false) on the destination cap, the
success epilogue, `after_invocation` on `Ok`, then `handle_recv` (`blocking = true`; `can_reply` for `NBSendRecv`
only). With an idle endpoint, or one holding waiting senders, the non-blocking send does nothing
(`JSyscallA.sendNoblockA`); the epilogue takes the caller from `Restart` to `Running`.

* **`JSyscallA.nbSendFirstA`**: the first half ends in `RecvPreA` at the sets of the entry, no switch pending, the
  caller holding the current SC.
* **`JSyscallA.epiBridgeA`**: the general bridge: any operation ending in `JStage3A` and `BodyOKA` with the caller
  `Restart` and unqueued continues to `RecvPreA`.
* **`JSyscallA.nbEpiA`**: the success epilogue of a non-blocking first half that leaves the scheduler alone.
* **`JSyscallA.nbSignalQuietFirstA`**: `NBSendRecv` / `NBSendWait` on a Notification send cap whose signal wakes no
  thread ([S] `QuietSigA`) also ends in `RecvPreA`.
* **`JSyscallA.nbSendRecvA`**: any `HRecvPostA` from that state composes with the first half.

[S] the destination is an Endpoint send cap whose endpoint is idle or holds waiting senders (the caller is in no ready
queue by the record). No named premise (`epiP1A`). Not here: `handle_invocation`'s front end, which the dispatch top
owns; an NBSend that finds a receiver (real IPC, possibly donating). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyRecvA
import Fl4ProofsA64.P3.Stage3SendNoblockA
import Fl4ProofsA64.P3.Stage3SignalIdleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **The bridge from a body-end record to `RecvPreA`**, for the first half of a combined call whatever its operation:
at the state after the operation (`JStage3A` and `BodyOKA`, same current thread), if the caller is still `Restart`, in
no ready or release queue, its SC (if any) is active and the pending switch is not to it ([S] selectors), the success
epilogue ends in `RecvPreA`. `cur ∉ readyQueues` excludes the operations that enqueue the caller itself. -/
theorem JSyscallA.epiBridgeA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {σ2 : State Unit} {s2 : S} {a2 : A} {Z2 : XSetsA} {H2 : Heap} {OS2 U2 Ac2 Pp2 Tb2 : Set U64}
    {Lv2 : U64 → Nat} {ia2 ie2 : Nat} {N2 E2 Rp2 : Set U64} {Bf2 : Set (U64 × Word)} {stack2 : U64 → List U64}
    {κ2 : U64 → U64}
    (J2 : JStage3A st AR Z2 H2 OS2 U2 Ac2 Pp2 Tb2 Lv2 ia2 ie2 N2 E2 Rp2 Bf2 stack2 κ2 n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ2 m)
    (B2 : BodyOKA σ2 m) (thr : σ2.curThread = σ.curThread)
    {x2 : Tcb} (hk2 : σ2.kheap σ2.curThread = some (.tcb x2)) (hst : x2.tcbState = .restart)
    (nq : ∀ d p, σ2.curThread ∉ σ2.readyQueues d p) (nrl : σ2.curThread ∉ σ2.releaseQueue)
    (hsc : ∀ sc, x2.tcbSchedContext = some sc → ScActiveAtA σ2 sc)
    (ns : σ2.schedulerAction ≠ .switchThread σ2.curThread) :
    ∃ σ3 s3, ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a2 (.Ok ()) = ok (true, s3, a2) ∧
      L.curW s3 = L.curW s ∧ σ3.curSc = σ2.curSc ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = x2.tcbSchedContext) ∧
      ∃ Q Rl, RecvPreA st AR { Z2 with Q := Q, R := Rl } H2 OS2 U2 Ac2 Pp2 Tb2 Lv2 ia2 ie2 N2 E2 Rp2 Bf2 stack2 κ2 n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a2 σ3 m := by
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have ct2 : σ2.curThread = specPtr t := thr.trans ct
  have k2t : σ2.kheap (specPtr t) = some (.tcb x2) := ct2 ▸ hk2
  have hcur2 : L.curW s2 = t := curW_keptA J.toJStage3A J2 thr
  have htZ : t ∈ Z2.T := hcur2 ▸ J2.sr.curT
  have hw : L.mem s2 (stA (L.curW s2)) = sched.TS_RESTART := by
    rw [hcur2]
    have c := (J2.ep.at_tcb htZ k2t).st
    rw [hst] at c
    exact UScalar.eq_of_val_eq (by rw [c, ts_vals.2.1]; rfl)
  have V : TcbIpcViewsA st Z2 m κ2 N2 E2 Rp2 Bf2 stack2 s2 σ2 :=
    ⟨⟨_, _, J2.sr⟩, J2.ntfn, J2.ep, J2.reply, J2.mcp, J2.yieldRel⟩
  have e0 : setObjA σ2 (specPtr t) (.tcb { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext } }) =
      σ2 := by
    show { σ2 with kheap := Function.update σ2.kheap (specPtr t) (some (.tcb x2)) } = σ2
    rw [← k2t, Function.update_eq_self]
  have hP1 : ∀ m', EpiP1A st AR ar hPl.ipa n m' false := fun _ => epiP1A hA hPl false
  have fin := fun σX : State Unit =>
    hP1 _ H2 OS2 U2 Ac2 Pp2 Tb2 Lv2 ia2 ie2 N2 E2 Rp2 Bf2 stack2 κ2 s2 a2 σ2 J2 hw s2 rfl σX
  rw [hcur2] at fin
  obtain ⟨eRun, σ3, hset, e3, Q3, R3, J3⟩ := J2.runRestartA (t := t) hcur2 k2t hst x2.tcbArch.tcbContext
    (by rw [e0]; exact V) (WritesIn.refl _ _) fin
  rw [e0] at hset
  have e3' : σ3 = setObjA σ2 σ2.curThread
      (.tcb { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext }, tcbState := .running }) := by
    rw [ct2]; exact e3
  have B3 : BodyOKA σ3 m := Sched.BodyOKA.runA (uc := x2.tcbArch.tcbContext) B2 hk2 hst e3'
  set x3 : Tcb := { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext }, tcbState := .running }
    with hx3
  have hk3 : σ3.kheap (specPtr t) = some (.tcb x3) := by rw [e3]; simp [setObjA]
  have g3 : σ3.curThread = σ2.curThread ∧ σ3.curSc = σ2.curSc ∧ σ3.readyQueues = σ2.readyQueues ∧
      σ3.releaseQueue = σ2.releaseQueue ∧ σ3.schedulerAction = σ2.schedulerAction := by
    rw [e3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g3t, g3c, g3q, g3r, g3a⟩ := g3
  have ct3 : σ3.curThread = specPtr t := g3t.trans ct2
  have hcur3 : L.curW (L.wr s2 (stA t) sched.TS_RUNNING) = t := curW_keptA J.toJStage3A J3 (g3t.trans thr)
  have own3 : ∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = x2.tcbSchedContext := fun x hx => by
    rw [ct3, hk3] at hx
    cases hx
    rfl
  have act3 : ∀ sc, x2.tcbSchedContext = some sc → ScActiveAtA σ3 sc := fun sc hs => by
    obtain ⟨y, k, hy, ha⟩ := hsc sc hs
    have ne : sc ≠ specPtr t := fun e => by rw [e, k2t] at hy; cases hy
    exact ⟨y, k, by rw [e3]; simp only [setObjA, Function.update_of_ne ne]; exact hy, ha⟩
  have P3 : RecvPreA st AR { Z2 with Q := Q3, R := R3 } H2 OS2 U2 Ac2 Pp2 Tb2 Lv2 ia2 ie2 N2 E2 Rp2 Bf2 stack2 κ2 n
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) (L.wr s2 (stA t) sched.TS_RUNNING) a2 σ3 m :=
    { toJStage3A := J3
      body := B3
      running := by
        rw [hcur3]
        refine Or.inl ?_
        have c := (J3.ep.at_tcb htZ hk3).st
        exact UScalar.eq_of_val_eq (by rw [c, ts_vals.1]; rfl)
      noQ := fun dm pr => by rw [g3q, ct3, ← ct2]; exact nq dm pr
      notRel := by rw [g3r, ct3, ← ct2]; exact nrl
      scAct := fun x sc hx hs => act3 sc ((own3 x hx).symm.trans hs)
      noSelf := by rw [g3a, g3t]; exact ns }
  have mem3 : ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 := by
    rw [ct, hset]; exact Set.mem_singleton _
  have hstate : obj.Tcb.state st t s2 = ok sched.TS_RESTART := by
    have e : obj.Tcb.state st t s2 = ok (L.mem s2 (stA t)) := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s2 t)
    rw [e, ← hcur2, hw]
  exact ⟨σ3, _, mem3, hstate, eRun, rfl, hcur3, g3c, own3, Q3, R3, P3⟩

set_option maxHeartbeats 1000000 in
/-- **The success epilogue of a non-blocking first half that leaves the scheduler alone**: from the state after the
operation (caller `Restart`, same current thread and SC, queues and scheduler action), `RUNNING` ends in `RecvPreA`. -/
theorem JSyscallA.nbEpiA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {σ1 : State Unit} {s1 : S} {Q1 : U64 → U64 → List U64} {R1 : U64 → List U64} {xc : Tcb}
    (J1 : JStage3A st AR { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s1 a σ1 m)
    (hkc : σ.kheap σ.curThread = some (.tcb xc))
    (k1t : σ1.kheap (specPtr (L.curW s)) = some (.tcb { xc with tcbState := .restart }))
    (ksc : σ1.kheap σ.curSc = σ.kheap σ.curSc)
    (f1t : σ1.curThread = σ.curThread) (f1c : σ1.curSc = σ.curSc) (f1q : σ1.readyQueues = σ.readyQueues)
    (f1r : σ1.releaseQueue = σ.releaseQueue) (f1a : σ1.schedulerAction = σ.schedulerAction)
    (B1 : BodyOKA σ1 m) :
    ∃ σ3 s3, ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ1).1 ∧
      obj.Tcb.state st (L.curW s) s1 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s1 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧ σ3.curSc = σ.curSc ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xc) := ct ▸ hkc
  have P0' := J.toRecvPreA
  have hxsc : xc.tcbSchedContext = some σ.curSc := by
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    rw [hkc] at hy
    cases hy
    exact e
  have curne : σ.curSc ≠ specPtr (L.curW s) := fun e => by
    obtain ⟨y, k, hy⟩ := J.curInv.sc
    rw [e, hkt] at hy
    cases hy
  have hk1c : σ1.kheap σ1.curThread = some (.tcb { xc with tcbState := .restart }) := by rw [f1t, ct]; exact k1t
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩ :=
    J.epiBridgeA hA hPl J1 B1 f1t hk1c rfl (fun d p => by rw [f1q, f1t]; exact P0'.noQ d p)
      (by rw [f1r, f1t]; exact P0'.notRel)
      (fun sc hs => by
        have e : σ.curSc = sc := Option.some.inj (hxsc.symm.trans hs)
        subst e
        have act : ScActiveAtA σ σ.curSc := P0'.scAct xc _ hkc hxsc
        obtain ⟨y, k, hy, ha⟩ := act
        exact ⟨y, k, by rw [ksc]; exact hy, ha⟩)
      (by rw [f1a]; exact J.noSwitch _)
  refine ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3.trans f1c, fun x hx => ?_, Q3, R3, P3⟩
  rw [own3 x hx, c3, f1c]
  exact hxsc

set_option maxHeartbeats 2000000 in
/-- **The first half of `NBSendRecv` / `NBSendWait` with no receiver ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSendFirstA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {p badge slot lbl len buf : U64} {recv grant grantReply don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ xc σ1 σ3 s1 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendIpc (Z := Unit) false false badge.bv grant grantReply don σ.curThread (specPtr p) σ1 =
        ({((), σ1)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) false false don fp buf extra =
        ok (.Ok (), s1, a) ∧
      obj.Tcb.state st (L.curW s) s1 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s1 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧ σ3.curSc = σ.curSc ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, s1, hkc, hσ1, hsp, hsend, hdec, J1⟩ :=
    J.sendNoblockA (lbl := lbl) (len := len) (buf := buf) (call := false) (don := don) (fp := fp) hslot hcov hcap
      hext hp hk hc
  set t := L.curW s with ht_def
  have htZ : t ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have hkt : σ.kheap (specPtr t) = some (.tcb xc) := ct ▸ hkc
  have P0' := J.toRecvPreA
  have hrunc : xc.tcbState = .running ∨ xc.tcbState = .restart := P0'.state hkt
  set x1 : Tcb := { xc with tcbState := .restart } with hx1
  have k1t : σ1.kheap (specPtr t) = some (.tcb x1) := by
    rw [hσ1, ← ct]; simp [stUpdA, setObjA, hx1]
  have k1 : ∀ q, q ≠ specPtr t → σ1.kheap q = σ.kheap q := fun q h => by
    rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne h]
  have f1 : σ1.curThread = σ.curThread ∧ σ1.curSc = σ.curSc ∧ σ1.curTime = σ.curTime ∧
      σ1.consumedTime = σ.consumedTime ∧ σ1.readyQueues = σ.readyQueues ∧ σ1.releaseQueue = σ.releaseQueue ∧
      σ1.schedulerAction = σ.schedulerAction ∧ σ1.machineState = σ.machineState := by
    rw [hσ1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1t, f1c, f1tm, f1n, f1q, f1r, f1a, f1m⟩ := f1
  have hxsc : xc.tcbSchedContext = some σ.curSc := by
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    rw [hkc] at hy
    cases hy
    exact e
  have curne : σ.curSc ≠ specPtr t := fun e => by
    obtain ⟨y, k, hy⟩ := J.curInv.sc
    rw [e, hkt] at hy
    cases hy
  have sw1 : SwA σ1 := fun u e => absurd (f1a ▸ e) (J.noSwitch u)
  have B1 : BodyOKA σ1 m := by
    refine P0'.body.stepEq sw1 f1tm (by rw [f1m]) f1t f1c f1n f1r (fun y' k h => ?_) (fun _ x hx => ?_)
    · rw [k1 _ curne] at h
      exact ⟨y', h, rfl, rfl, rfl⟩
    · rw [ct, k1t] at hx
      cases hx
      exact Or.inr rfl
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩ :=
    J.nbEpiA hA hPl (σ1 := σ1) (s1 := s1) J1 hkc k1t (k1 _ curne) f1t f1c f1q f1r f1a B1
  exact ⟨xc, σ1, σ3, s1, s3, hkc, hσ1, hsp, hsend, mem3, hdec, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩

set_option maxHeartbeats 2000000 in
/-- **The first half of `NBSendRecv` / `NBSendWait` as a quiet signal ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSignalQuietFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : QuietSigA σ x) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendSignal (Z := Unit) (specPtr p) badge.bv σ1 = ({((), σ2)}, False) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hsig, hdec, ⟨B2, -⟩, Q1, R1, J2⟩ :=
    J.signalQuietA hA hM hPl hfm hc hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call)
      (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk hq
  -- the spec state after the signal
  obtain ⟨b, e2⟩ : ∃ b, σ2 = updK σ1 (specPtr p) (.notification (quietNtfnA x b)) := by
    have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
    have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
    obtain ⟨xc', hkc', -, -, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
      RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
    rw [hkc] at hkc'
    cases hkc'
    rw [← hσ1] at J1
    have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
    have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
      rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
    have hq1 : QuietSigA σ1 x := by
      rcases hq with ⟨hi, hb⟩ | h
      · refine Or.inl ⟨hi, fun t ht => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hb t ht
        by_cases e : t = σ.curThread
        · exact ⟨{ xc with tcbState := .restart }, by rw [hσ1, e]; simp [stUpdA, setObjA], rfl, by simp⟩
        · exact ⟨y, by rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne e]; exact hy, h1, h2⟩
      · exact Or.inr h
    obtain ⟨-, -, -, b, hspec, -⟩ := exists_of_specA (send_signal_quietA (st := st) (ar := ar) J1.iplaced.n
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a σ1 J1.ntfn hp hk1 hq1 badge)
    have hb := congrArg Prod.fst (hsig.symm.trans hspec)
    exact ⟨b, (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 hb)).2⟩
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have hkt : σ.kheap (specPtr t) = some (.tcb xc) := ct ▸ hkc
  have pt : specPtr t ≠ specPtr p := fun e => by rw [← e, hkt] at hk; cases hk
  have psc : σ.curSc ≠ specPtr p := fun e => by
    obtain ⟨y, k, hy⟩ := J.curInv.sc
    rw [e, hk] at hy
    cases hy
  have curne : σ.curSc ≠ specPtr t := fun e => by
    obtain ⟨y, k, hy⟩ := J.curInv.sc
    rw [e, hkt] at hy
    cases hy
  have k2t : σ2.kheap (specPtr t) = some (.tcb { xc with tcbState := .restart }) := by
    rw [e2, updK_kheap, Function.update_of_ne pt, hσ1, ← ct]
    simp [stUpdA, setObjA]
  have ksc : σ2.kheap σ.curSc = σ.kheap σ.curSc := by
    rw [e2, updK_kheap, Function.update_of_ne psc, hσ1, ct]
    simp only [stUpdA, setObjA, Function.update_of_ne curne]
  have f2 : σ2.curThread = σ.curThread ∧ σ2.curSc = σ.curSc ∧ σ2.readyQueues = σ.readyQueues ∧
      σ2.releaseQueue = σ.releaseQueue ∧ σ2.schedulerAction = σ.schedulerAction := by
    rw [e2, hσ1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f2t, f2c, f2q, f2r, f2a⟩ := f2
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, -, own3, Q3, R3, P3⟩ :=
    J.nbEpiA hA hPl (σ1 := σ2) (s1 := s2) J2 hkc k2t ksc f2t f2c f2q f2r f2a B2
  have get2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) :=
    by rw [ct]; exact threadGet_eqA Tcb.tcbState k2t
  exact ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hsig, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩

set_option maxHeartbeats 1000000 in
/-- **`NBSendRecv` / `NBSendWait` with no receiver, followed by any `Recv` arm** (module docstring). The arm is applied
at the `RecvPreA` state; its `HRecvPostA` composes with the first half. -/
theorem JSyscallA.nbSendRecvA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {p badge slot lbl len buf : U64} {recv grant grantReply don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ xc σ1 σ3 s1 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendIpc (Z := Unit) false false badge.bv grant grantReply don σ.curThread (specPtr p) σ1 =
        ({((), σ1)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) false false don fp buf extra =
        ok (.Ok (), s1, a) ∧
      obj.Tcb.state st (L.curW s) s1 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s1 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
        ∀ (blocking canReply : Bool) (Out : State Unit → Prop),
          HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blocking canReply σ3 Out →
          ∃ s4 a4 σ4, syscall.handle_recv st ar s3 a blocking canReply = ok (s4, a4) ∧
            ((), σ4) ∈ (handleRecv (Z := Unit) blocking canReply σ3).1 ∧ Out σ4 ∧
            A64RelS3 st AR ar hPl.ipa n Z.Cs s4 a4 σ4 m ∧ L.curW s4 = L.curW s ∧ BodyOKA σ4 m := by
  obtain ⟨xc, σ1, σ3, s1, s3, hkc, hσ1, hsp, hsend, mem3, hdec, hstate, eRun, haft, hcur3, -, own3, Q, Rl, P⟩ :=
    J.nbSendFirstA (lbl := lbl) (len := len) (buf := buf) (don := don) (fp := fp) hA hPl hslot hcov hcap hext hp hk hc
  refine ⟨xc, σ1, σ3, s1, s3, hkc, hσ1, hsp, hsend, mem3, hdec, hstate, eRun, haft, own3, Q, Rl, P,
    fun blocking canReply Out h => ?_⟩
  obtain ⟨s4, a4, σ4, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s4, a4, σ4, h1, h2, h3, h4, h5.trans hcur3, h6⟩

end

end

end Fl4ProofsA64.P3
