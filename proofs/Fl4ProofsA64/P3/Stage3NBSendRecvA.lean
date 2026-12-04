/-
P3 (aarch64, A64-P3 line RecvPreA): **`NBSendRecv` / `NBSendWait` whose send half finds no receiver**.

Both run inside one kernel-entry body: `handle_invocation` (call = false, block = false) on the destination cap, the
success epilogue, `after_invocation` on `Ok`, then `handle_recv` (`blocking = true`; `can_reply` for `NBSendRecv`
only). With an idle endpoint, or one holding waiting senders, the non-blocking send does nothing
(`JSyscallA.sendNoblockA`); the epilogue takes the caller from `Restart` to `Running`.

* **`JSyscallA.nbSendFirstA`**: the first half ends in `RecvPreA` at the sets of the entry, no switch pending, the
  caller holding the current SC.
* **`JSyscallA.nbSendRecvA`**: any `HRecvPostA` from that state composes with the first half.

[S] the destination is an Endpoint send cap whose endpoint is idle or holds waiting senders (the caller is in no ready
queue by the record). No named premise (`epiP1A`). Not here: `handle_invocation`'s front end, which the dispatch top
owns; an NBSend that finds a receiver (real IPC, possibly donating). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyRecvA
import Fl4ProofsA64.P3.Stage3SendNoblockA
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
  have hcur1 : L.curW s1 = t := curW_keptA J.toJStage3A J1 f1t
  have hw : L.mem s1 (stA (L.curW s1)) = sched.TS_RESTART := by
    rw [hcur1]
    have c := (J1.ep.at_tcb htZ k1t).st
    exact UScalar.eq_of_val_eq (by rw [c, ts_vals.2.1]; rfl)
  have V : TcbIpcViewsA st Z m κ N E Rp Bf stack s1 σ1 :=
    ⟨⟨_, _, J1.sr⟩, J1.ntfn, J1.ep, J1.reply, J1.mcp, J1.yieldRel⟩
  have e0 : setObjA σ1 (specPtr t) (.tcb { x1 with tcbArch := { x1.tcbArch with tcbContext := x1.tcbArch.tcbContext } }) =
      σ1 := by
    show { σ1 with kheap := Function.update σ1.kheap (specPtr t) (some (.tcb x1)) } = σ1
    rw [← k1t, Function.update_eq_self]
  have hP1 : EpiP1A st AR ar hPl.ipa n m false := epiP1A hA hPl false
  have fin := fun σX : State Unit => hP1 _ H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ s1 a σ1 J1 hw s1 rfl σX
  rw [hcur1] at fin
  obtain ⟨eRun, σ3, hset, e3, Q3, R3, J3⟩ := J1.runRestartA (t := t) hcur1 k1t rfl x1.tcbArch.tcbContext
    (by rw [e0]; exact V) (WritesIn.refl _ _) fin
  rw [e0] at hset
  have hk1c : σ1.kheap σ1.curThread = some (.tcb x1) := by rw [f1t, ct]; exact k1t
  have e3' : σ3 = setObjA σ1 σ1.curThread
      (.tcb { x1 with tcbArch := { x1.tcbArch with tcbContext := x1.tcbArch.tcbContext }, tcbState := .running }) := by
    rw [f1t, ct]; exact e3
  have B3 : BodyOKA σ3 m := Sched.BodyOKA.runA (uc := x1.tcbArch.tcbContext) B1 hk1c rfl e3'
  set x3 : Tcb := { x1 with tcbArch := { x1.tcbArch with tcbContext := x1.tcbArch.tcbContext }, tcbState := .running }
    with hx3
  have hk3 : σ3.kheap (specPtr t) = some (.tcb x3) := by rw [e3]; simp [setObjA]
  have g3 : σ3.curThread = σ1.curThread ∧ σ3.curSc = σ1.curSc ∧ σ3.readyQueues = σ1.readyQueues ∧
      σ3.releaseQueue = σ1.releaseQueue ∧ σ3.schedulerAction = σ1.schedulerAction := by
    rw [e3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g3t, g3c, g3q, g3r, g3a⟩ := g3
  have ct3 : σ3.curThread = specPtr t := g3t.trans (f1t.trans ct)
  have c3 : σ3.curSc = σ.curSc := g3c.trans f1c
  have hcur3 : L.curW (L.wr s1 (stA t) sched.TS_RUNNING) = t := curW_keptA J.toJStage3A J3 (g3t.trans f1t)
  have act3 : ScActiveAtA σ3 σ.curSc := by
    obtain ⟨y, k, hy, ha⟩ := P0'.scAct xc _ hkc hxsc
    refine ⟨y, k, ?_, ha⟩
    rw [e3]; simp only [setObjA, Function.update_of_ne curne]
    rw [k1 _ curne]; exact hy
  have own3 : ∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc := fun x hx => by
    rw [ct3, hk3] at hx
    cases hx
    rw [c3]
    exact hxsc
  have P3 : RecvPreA st AR { Z with Q := Q3, R := R3 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) (L.wr s1 (stA t) sched.TS_RUNNING) a σ3 m :=
    { toJStage3A := J3
      body := B3
      running := by
        rw [hcur3]
        refine Or.inl ?_
        have c := (J3.ep.at_tcb htZ hk3).st
        exact UScalar.eq_of_val_eq (by rw [c, ts_vals.1]; rfl)
      noQ := fun dm pr => by rw [g3q, f1q, ct3, ← ct]; exact P0'.noQ dm pr
      notRel := by rw [g3r, f1r, ct3, ← ct]; exact P0'.notRel
      scAct := fun x sc hx hs => by
        have e := own3 x hx
        rw [hs, c3] at e
        cases e
        exact act3
      noSelf := by
        rw [g3a, f1a]
        exact J.noSwitch _ }
  have mem3 : ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ1).1 := by
    rw [ct, hset]; exact Set.mem_singleton _
  have hstate : obj.Tcb.state st t s1 = ok sched.TS_RESTART := by
    have e : obj.Tcb.state st t s1 = ok (L.mem s1 (stA t)) := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s1 t)
    rw [e, ← hcur1, hw]
  exact ⟨xc, σ1, σ3, s1, _, hkc, hσ1, hsp, hsend, mem3, hdec, hstate, eRun, rfl, hcur3, c3, own3, Q3, R3, P3⟩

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
