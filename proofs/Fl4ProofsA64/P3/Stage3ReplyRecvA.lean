/-
P3 (aarch64, A64-P3 line RecvPreA): **`ReplyRecv`: a live Reply followed by any `Recv` arm**.

Both halves run inside one kernel-entry body (`dispatch_syscall`: `handle_invocation`, `after_invocation`,
`handle_recv`). The first half here is `decode_invocation` on the Reply cap, the success epilogue of
`handle_invocation` (the replier goes from `Restart` to `Running`) and `after_invocation` on `Ok`.

* `JSyscallA.replyFirstA`: the first half ends in `RecvPreA` at the sets of the Reply arm, given what the replier's SC
  is after the reply (`o`) and the owner of the current SC staying out of the release queue.
* **`JSyscallA.replyKeepRecvPreA`** / **`replyRecvA`**: the caller has its own SC; the replier keeps its SC.
* **`JSyscallA.replyPassiveRecvPreA`** / **`replyPassiveRecvA`**: the caller has no SC and the reply heads the current
  SC's stack (the passive-server pattern); the replier ends with no SC. The arms that need no SC of the receiver
  compose (`recvBlockA`, `recvBlockRA`, `nbRecvIdleA`, `nbWaitIdleA`, `waitBlockA`).

[S] those of `JSyscallA.replyLiveA`; the woken caller has no endpoint timeout handler (so the SC tail sends no
timeout fault). The P1 invariants after the success epilogue are `epiP1A` (no premise).
Not here: `handle_invocation`'s front end (cap and buffer lookup), which the dispatch top owns. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyArmA
import Fl4ProofsA64.P3.Stage3RecvPreA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3WrapA
import Fl4ProofsA64.P3.Stage3EpiP1A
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

/-- The caller named by a live reply object is a TCB. -/
theorem JSyscallA.callerTcbA {nA : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {r d : U64} (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr))
    (hcl : xr.replyTcb = some (specPtr d)) : ∃ xd, σ.kheap (specPtr d) = some (.tcb xd) := by
  obtain ⟨yr, hyr, her⟩ := J.ep.reply r hr
  rw [hk] at hyr
  cases hyr
  obtain ⟨h0, e⟩ := optRef_some (her.symm.trans hcl)
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨xc, hkc, hrunc⟩ : ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧
      (xc.tcbState = .running ∨ xc.tcbState = .restart) := by
    obtain ⟨xc, hkc, -⟩ := J.ep.tcb (L.curW s) J.sr.curT
    exact ⟨xc, by rw [ct]; exact hkc, J.toRecvPreA.state hkc⟩
  have J1T := J.toTA ⟨fun u h => absurd h (J.noSwitch u), ⟨xc, hkc, hrunc.imp id Or.inl⟩⟩ J.noSwitch
  have hH : H r = some .reply := J.utIpc.reply r hr
  have hd := (J1T.replyCallerA hH h0).1
  rw [specPtr_inj e] at hd
  obtain ⟨xd, h, -⟩ := J.ep.tcb d hd
  exact ⟨xd, h⟩

/-- The caller blocked on the reply is not the current thread. -/
theorem JSyscallA.callerNeCurA {nA : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {r d : U64} (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) : specPtr d ≠ specPtr (L.curW s) := fun e => by
  have h := (hrcv xd hkd).1
  rcases J.toRecvPreA.state (e ▸ hkd) with c | c <;> rw [c] at h <;> cases h

set_option maxHeartbeats 2000000 in
/-- **The first half of `ReplyRecv` ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.replyFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false)
    {o : Option ObjRef} (ho : o = none ∨ o = some σ.curSc)
    (hrep : ∀ (σ1 σ2 σ4 : State Unit) (s2 : S) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (stack' : U64 → List U64) (xc : Tcb),
      σ.kheap σ.curThread = some (.tcb xc) → σ1 = stUpdA σ σ.curThread xc .restart →
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m →
      Sched.ReplyExitA (specPtr d) (specPtr r) σ1 σ4 σ2 → σ2.curSc = σ.curSc → σ2.consumedTime = σ.consumedTime →
      (∀ y ∈ σ2.releaseQueue, y = specPtr d ∨ y ∈ σ.releaseQueue) →
      (∀ x2, σ2.kheap (specPtr (L.curW s)) = some (.tcb x2) → x2.tcbSchedContext = o) ∧
      (∀ y k, σ2.kheap σ.curSc = some (.schedContext y k) → scActive y = true → σ.curSc ≠ idleScPtr →
        σ.consumedTime ≠ 0 → ∀ ow, y.scTcb = some ow → ow ∉ σ2.releaseQueue)) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      σ3.curSc = σ.curSc ∧ (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = o) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hmem, hdec, _, Q, Rl, stack', J2, hex⟩ :=
    J.replyLiveXA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv
      (fun y hy p b rs e => by
        have h := hnt y hy
        rw [e] at h
        cases h)
  obtain ⟨σ4, K4, hk4, -, ns4, X⟩ := hex hnt
  set t := L.curW s with ht_def
  have htZ : t ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have hkt : σ.kheap (specPtr t) = some (.tcb xc) := ct ▸ hkc
  have P0' := J.toRecvPreA
  have hrunc : xc.tcbState = .running ∨ xc.tcbState = .restart := P0'.state hkt
  -- the caller `d`
  obtain ⟨yr, hyr, her⟩ := J.ep.reply r hr
  have hd : d ∈ Z.T := by
    obtain ⟨xd, hxd⟩ : ∃ xd, σ.kheap (specPtr d) = some (.tcb xd) := by
      rw [hk] at hyr
      cases hyr
      obtain ⟨h0, e⟩ := optRef_some (her.symm.trans hcl)
      have J1T := J.toTA ⟨fun u h => absurd h (J.noSwitch u), ⟨xc, hkc, hrunc.imp id Or.inl⟩⟩ J.noSwitch
      have hH : H r = some .reply := J.utIpc.reply r hr
      have hd := (J1T.replyCallerA hH h0).1
      rw [specPtr_inj e] at hd
      obtain ⟨xd, h, -⟩ := J.ep.tcb d hd
      exact ⟨xd, h⟩
    obtain ⟨u, hu, e⟩ : ∃ u ∈ Z.T, specPtr d = specPtr u := by
      rw [hk] at hyr
      cases hyr
      obtain ⟨h0, e⟩ := optRef_some (her.symm.trans hcl)
      have J1T := J.toTA ⟨fun u h => absurd h (J.noSwitch u), ⟨xc, hkc, hrunc.imp id Or.inl⟩⟩ J.noSwitch
      have hH : H r = some .reply := J.utIpc.reply r hr
      exact ⟨_, (J1T.replyCallerA hH h0).1, e.symm⟩
    rw [specPtr_inj e]; exact hu
  obtain ⟨xd, hkd, -⟩ := J.ep.tcb d hd
  have hdt : specPtr d ≠ specPtr t := fun e => by
    rw [e, hkt] at hkd
    cases hkd
    have h := (hrcv xc (e ▸ hkt)).1
    rcases hrunc with c | c <;> rw [c] at h <;> cases h
  have htd : specPtr t ≠ specPtr d := Ne.symm hdt
  -- the state after `Restart`
  have k1 : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p h => by
    rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne h]
  have k1t : σ1.kheap (specPtr t) = some (.tcb { xc with tcbState := .restart }) := by
    rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_self]
  have f1 : σ1.curThread = σ.curThread ∧ σ1.curSc = σ.curSc ∧ σ1.curTime = σ.curTime ∧
      σ1.consumedTime = σ.consumedTime ∧ σ1.readyQueues = σ.readyQueues ∧ σ1.releaseQueue = σ.releaseQueue ∧
      σ1.schedulerAction = σ.schedulerAction ∧ σ1.machineState = σ.machineState := by
    rw [hσ1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1t, f1c, f1tm, f1n, f1q, f1r, f1a, f1m⟩ := f1
  -- the Reply's end state
  have f4 : σ4.curThread = σ1.curThread ∧ σ4.curTime = σ1.curTime ∧ σ4.consumedTime = σ1.consumedTime := by
    rw [K4.frame]; exact ⟨rfl, rfl, rfl⟩
  have f2 : σ2.curThread = σ4.curThread ∧ σ2.curTime = σ4.curTime ∧ σ2.consumedTime = σ4.consumedTime := by
    rw [X.tail.frame]; exact ⟨rfl, rfl, rfl⟩
  have thr2 : σ2.curThread = σ.curThread := f2.1.trans (f4.1.trans f1t)
  have time2 : σ2.curTime = σ.curTime := f2.2.1.trans (f4.2.1.trans f1tm)
  have cons2 : σ2.consumedTime = σ.consumedTime := f2.2.2.trans (f4.2.2.trans f1n)
  have csc2 : σ2.curSc = σ.curSc := X.csc.csc.trans f1c
  have lmt2 : σ2.machineState.lastMachineTime = σ.machineState.lastMachineTime := by rw [X.lmt, f1m]
  have na1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => by rw [f1a]; exact J.noSwitch u
  have rq2 : ∀ dm p, specPtr t ∉ σ2.readyQueues dm p := fun dm p hm => by
    rcases X.tail.rq ns4 dm p _ hm with hm | hm
    · rcases K4.rq dm p _ hm with hm | hm | hm
      · rw [f1q] at hm
        exact P0'.noQ dm p (ct ▸ hm)
      · exact htd hm
      · exact na1 _ hm
    · exact htd hm
  have rl2 : ∀ y ∈ σ2.releaseQueue, y = specPtr d ∨ y ∈ σ.releaseQueue := fun y hy => by
    rcases X.tail.rls y hy with h | h
    · exact Or.inl h
    · exact Or.inr (f1r ▸ K4.rls y h)
  have nrl : specPtr t ∉ σ2.releaseQueue := fun h => by
    rcases rl2 _ h with h | h
    · exact htd h
    · exact P0'.notRel (ct ▸ h)
  have ns2 : σ2.schedulerAction ≠ .switchThread (specPtr t) := by
    have a4 : σ4.schedulerAction ≠ .switchThread (specPtr t) := ns4 _
    rcases X.tail.act with h | h | h <;> rw [h]
    · exact a4
    · intro c; cases c
    · intro c; injection c with c; exact hdt c
  have sw2 : SwA σ2 := X.tail.sw ns4
  -- the replier's SC after the reply
  have hxsc : xc.tcbSchedContext = some σ.curSc := by
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    rw [hkc] at hy
    cases hy
    exact e
  obtain ⟨x2, hk2, hx2st⟩ : ∃ x2, σ2.kheap (specPtr t) = some (.tcb x2) ∧ x2.tcbState = .restart := by
    obtain ⟨y4, hy4, g⟩ := K4.tcbF k1t
    rw [← hk4] at hy4
    exact ⟨y4, hy4, g.st.resolve_right fun c => htd c.1⟩
  have hkc2 : σ2.kheap σ2.curThread = some (.tcb x2) := by rw [thr2, ct]; exact hk2
  have rep := hrep σ1 σ2 σ4 s2 Q Rl stack' xc hkc hσ1 J2 X csc2 cons2 rl2
  have hx2sc : x2.tcbSchedContext = o := rep.1 x2 hk2
  have curne : σ.curSc ≠ specPtr t := fun e => by
    obtain ⟨y, k, hy⟩ := J.curInv.sc
    rw [e, hkt] at hy
    cases hy
  have obj2 : ∀ y' k, σ2.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax := fun y' k hy => by
    obtain ⟨y, h, a, b⟩ := X.csc.sc y' k (by rw [f1c]; exact hy)
    rw [f1c] at h
    rw [k1 _ curne] at h
    exact ⟨y, h, a, b⟩
  have B2 : BodyOKA σ2 m :=
    P0'.body.stepOwn sw2 time2 lmt2 thr2 csc2 cons2 obj2 rep.2 (fun _ x hx => by
      rw [ct, hk2] at hx
      cases hx
      exact Or.inr hx2st) (fun hh => by
      have h4 : σ4.schedulerAction = .resumeCurThread := by
        rcases X.tail.act with e | e | e <;> first | (rw [e] at hh; exact hh) | (rw [e] at hh; cases hh)
      rcases K4.act with e | e | ⟨y, -, e⟩ <;> first | (rw [e, f1a] at h4; exact h4) | (rw [e] at h4; cases h4))
  -- the success epilogue
  have hcur2 : L.curW s2 = t := curW_keptA J.toJStage3A J2 thr2
  have htZ2 : t ∈ Z.T := htZ
  have hw : L.mem s2 (stA (L.curW s2)) = sched.TS_RESTART := by
    rw [hcur2]
    have c := (J2.ep.at_tcb htZ2 hk2).st
    rw [hx2st] at c
    exact UScalar.eq_of_val_eq (by rw [c, ts_vals.2.1]; rfl)
  have V : TcbIpcViewsA st { Z with Q := Q, R := Rl } m κ N E Rp Bf stack' s2 σ2 :=
    ⟨⟨_, _, J2.sr⟩, J2.ntfn, J2.ep, J2.reply, J2.mcp, J2.yieldRel⟩
  have e0 : setObjA σ2 (specPtr t) (.tcb { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext } }) =
      σ2 := by
    show { σ2 with kheap := Function.update σ2.kheap (specPtr t) (some (.tcb x2)) } = σ2
    rw [← hk2, Function.update_eq_self]
  have hP1 : EpiP1A st AR ar hPl.ipa n m false := epiP1A hA hPl false
  have fin := fun σX : State Unit =>
    hP1 _ H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ s2 a σ2 J2 hw s2 rfl σX
  rw [hcur2] at fin
  obtain ⟨eRun, σ3, hset, e3, Q3, R3, J3⟩ := J2.runRestartA (t := t) hcur2 hk2 hx2st x2.tcbArch.tcbContext
    (by rw [e0]; exact V) (WritesIn.refl _ _) fin
  rw [e0] at hset
  have e3' : σ3 = setObjA σ2 σ2.curThread
      (.tcb { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext }, tcbState := .running }) := by
    rw [thr2, ct]; exact e3
  have B3 : BodyOKA σ3 m := Sched.BodyOKA.runA (uc := x2.tcbArch.tcbContext) B2 hkc2 hx2st e3'
  set x3 : Tcb := { x2 with tcbArch := { x2.tcbArch with tcbContext := x2.tcbArch.tcbContext }, tcbState := .running }
    with hx3
  have hk3 : σ3.kheap (specPtr t) = some (.tcb x3) := by rw [e3]; simp [setObjA]
  have g3 : σ3.curThread = σ2.curThread ∧ σ3.curSc = σ2.curSc ∧ σ3.readyQueues = σ2.readyQueues ∧
      σ3.releaseQueue = σ2.releaseQueue ∧ σ3.schedulerAction = σ2.schedulerAction := by
    rw [e3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g3t, g3c, g3q, g3r, g3a⟩ := g3
  have ct3 : σ3.curThread = specPtr t := g3t.trans (thr2.trans ct)
  have hcur3 : L.curW (L.wr s2 (stA t) sched.TS_RUNNING) = t :=
    curW_keptA J.toJStage3A J3 (g3t.trans thr2)
  have far3 : ∀ p, p ≠ specPtr t → σ3.kheap p = σ2.kheap p := fun p h => by
    rw [e3]; simp only [setObjA, Function.update_of_ne h]
  have act3 : ScActiveAtA σ3 σ.curSc := by
    obtain ⟨y2, k, hy2⟩ := J2.sinv.curSc
    rw [csc2] at hy2
    obtain ⟨y, hy, -, em⟩ := obj2 y2 k hy2
    have a : ScActiveAtA σ σ.curSc := P0'.scAct xc _ hkc hxsc
    obtain ⟨z, j, hz, ha⟩ := a
    rw [hy] at hz
    cases hz
    refine ⟨y2, k, by rw [far3 _ curne]; exact hy2, ?_⟩
    unfold scActive at ha ⊢
    rw [em]; exact ha
  have own3 : ∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = o := fun x hx => by
    rw [ct3, hk3] at hx
    cases hx
    exact hx2sc
  have P3 : RecvPreA st AR { Z with Q := Q3, R := R3 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) (L.wr s2 (stA t) sched.TS_RUNNING) a σ3 m :=
    { toJStage3A := J3
      body := B3
      running := by
        rw [hcur3]
        refine Or.inl ?_
        have c := (J3.ep.at_tcb htZ hk3).st
        exact UScalar.eq_of_val_eq (by rw [c, ts_vals.1]; rfl)
      noQ := fun dm p => by rw [g3q, ct3]; exact rq2 dm p
      notRel := by rw [g3r, ct3]; exact nrl
      scAct := fun x sc hx hs => by
        have e := own3 x hx
        rw [hs] at e
        rcases ho with c | c
        · rw [c] at e; cases e
        · rw [c] at e
          cases e
          exact act3
      noSelf := by rw [g3a, ct3]; exact ns2 }
  have mem3 : ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 := by
    rw [ct, hset]; exact Set.mem_singleton _
  have hstate : obj.Tcb.state st t s2 = ok sched.TS_RESTART := by
    have e : obj.Tcb.state st t s2 = ok (L.mem s2 (stA t)) := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s2 t)
    rw [e, ← hcur2, hw]
  have get2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
    rw [ct, ← hx2st]
    exact threadGet_eqA Tcb.tcbState hk2
  exact ⟨xc, σ1, σ2, σ3, s2, _, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, rfl, hcur3, g3c.trans csc2, own3,
    get2, Q3, R3, stack', P3⟩

set_option maxHeartbeats 1000000 in
/-- **The first half of `ReplyRecv` with a caller that has its own SC**: the replier keeps its SC. -/
theorem JSyscallA.replyKeepRecvPreA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨xd, hkd⟩ := J.callerTcbA hr hk hcl
  have hdt : specPtr d ≠ specPtr (L.curW s) := J.callerNeCurA hrcv hkd
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, csc3, own3, rest⟩ :=
    J.replyFirstA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hnt (o := some σ.curSc) (Or.inr rfl)
      (fun σ1 σ2 σ4 s2 Q Rl stack' xc hkc hσ1 J2 X csc2 cons2 rl2 => by
        have k1 : ∀ p, p ≠ specPtr (L.curW s) → σ1.kheap p = σ.kheap p := fun p h => by
          rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne h]
        have k1t : σ1.kheap (specPtr (L.curW s)) = some (.tcb { xc with tcbState := .restart }) := by
          rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_self]
        have hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xc) := ct ▸ hkc
        have hxsc : xc.tcbSchedContext = some σ.curSc := by
          obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
          rw [hkc] at hy
          cases hy
          exact e
        have keep := X.keepSc (fun x hx => by rw [k1 _ hdt, hkd] at hx; cases hx; exact hdsc xd hkd)
        obtain ⟨x2, hk2, e2⟩ := keep _ _ k1t
        have hx2sc : x2.tcbSchedContext = some σ.curSc := e2.trans hxsc
        have back0 : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some (specPtr (L.curW s)) :=
          fun y k hy => by
            obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ xc _ hkt hxsc
            rw [hy] at hz
            cases hz
            exact hzt
        refine ⟨fun x hx => ?_, fun y k hy act hni hcon ow how hm => ?_⟩
        · rw [hk2] at hx; cases hx; exact hx2sc
        · obtain ⟨z, j, hz, hzt⟩ := J2.sr.inv.back _ x2 _ hk2 hx2sc
          rw [hy] at hz
          cases hz
          rw [hzt] at how
          cases how
          rcases rl2 _ hm with h | h
          · exact hdt h.symm
          · exact J.toRecvPreA.notRel (ct ▸ h))
  exact ⟨xc, σ1, σ2, σ3, s2, s3, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
    fun x hx => by rw [csc3]; exact own3 x hx, rest⟩

set_option maxHeartbeats 1000000 in
/-- **The first half of a passive server's `ReplyRecv`**: the caller has no SC and the reply heads the current SC's
stack, so `reply_remove` returns the SC to the caller; the replier ends with no SC. -/
theorem JSyscallA.replyPassiveRecvPreA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
    (hsw : scWithReply (specPtr r) σ = some σ.curSc)
    (hhd : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scReplies.head? = some (specPtr r)) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨xd, hkd⟩ := J.callerTcbA hr hk hcl
  have hdt : specPtr d ≠ specPtr (L.curW s) := J.callerNeCurA hrcv hkd
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, -, own3, rest⟩ :=
    J.replyFirstA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hnt (o := none) (Or.inl rfl)
      (fun σ1 σ2 σ4 s2 Q Rl stack' xc hkc hσ1 J2 X csc2 cons2 rl2 => by
        have k1 : ∀ p, p ≠ specPtr (L.curW s) → σ1.kheap p = σ.kheap p := fun p h => by
          rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne h]
        have k1t : σ1.kheap (specPtr (L.curW s)) = some (.tcb { xc with tcbState := .restart }) := by
          rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_self]
        have hkt : σ.kheap (specPtr (L.curW s)) = some (.tcb xc) := ct ▸ hkc
        have hxsc : xc.tcbSchedContext = some σ.curSc := by
          obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
          rw [hkc] at hy
          cases hy
          exact e
        obtain ⟨ys, ks, hys⟩ := J.curInv.sc
        have curne : σ.curSc ≠ specPtr (L.curW s) := fun e => by rw [e, hkt] at hys; cases hys
        have hys1 : σ1.kheap σ.curSc = some (.schedContext ys ks) := by rw [k1 _ curne]; exact hys
        have hsw1 : scWithReply (specPtr r) σ1 = some σ.curSc := by
          rw [← hsw]
          unfold scWithReply
          congr 1
          funext p
          refine decide_eq_decide.2 ?_
          by_cases e : p = specPtr (L.curW s)
          · rw [e, k1t, hkt]
            constructor <;> rintro ⟨_, _, h, -⟩ <;> cases h
          · rw [k1 p e]
        have hkd1 : σ1.kheap (specPtr d) = some (.tcb xd) := by rw [k1 _ hdt]; exact hkd
        obtain ⟨σr, hrm, hall⟩ := X.afterRm
        obtain ⟨⟨zd, hzd, esd⟩, oth⟩ := Sched.replyRemove_donateScA (i := σ.idleThread) hkd1 (hdsc xd hkd) hsw1 hys1
          (hhd ys ks hys) hrm
        obtain ⟨zt, hzt, est⟩ := oth _ _ hdt.symm k1t
        obtain ⟨yd, hyd, eyd⟩ := hall _ _ hzd
        obtain ⟨yt, hyt, eyt⟩ := hall _ _ hzt
        have hdsc2 : yd.tcbSchedContext = some σ2.curSc := by rw [eyd, esd, csc2]
        obtain ⟨z, j, hz, hzo⟩ := J2.sr.inv.back _ yd _ hyd hdsc2
        have hnone : yt.tcbSchedContext = none := by
          rw [eyt]
          rcases est with e | e
          · exfalso
            have e' : yt.tcbSchedContext = some σ2.curSc := by rw [eyt, e, csc2]; exact hxsc
            obtain ⟨z', j', hz', hzo'⟩ := J2.sr.inv.back _ yt _ hyt e'
            rw [hz] at hz'
            cases hz'
            exact hdt (Option.some.inj (hzo.symm.trans hzo'))
          · exact e
        refine ⟨fun x hx => ?_, fun y k hy _ _ hcon ow how hm => ?_⟩
        · rw [hyt] at hx; cases hx; exact hnone
        · rw [csc2] at hz
          rw [hy] at hz
          cases hz
          rw [hzo] at how
          cases how
          exact hcon (cons2 ▸ J2.sinv.zc _ yd hyd hdsc2 hm))
  exact ⟨xc, σ1, σ2, σ3, s2, s3, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, own3, rest⟩

/-- **`ReplyRecv`: a live Reply in which the replier keeps its SC, followed by any `Recv` arm** (module docstring).
The arm is applied at the `RecvPreA` state; its `HRecvPostA` composes with the first half. -/
theorem JSyscallA.replyRecvA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
        ∀ (blocking canReply : Bool) (Out : State Unit → Prop),
          HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blocking canReply σ3 Out →
          ∃ s4 a4 σ4, syscall.handle_recv st ar s3 a blocking canReply = ok (s4, a4) ∧
            ((), σ4) ∈ (handleRecv (Z := Unit) blocking canReply σ3).1 ∧ Out σ4 ∧
            A64RelS3 st AR ar hPl.ipa n Z.Cs s4 a4 σ4 m ∧ L.curW s4 = L.curW s ∧ BodyOKA σ4 m := by
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, hcur3, own3,
    -, Q, Rl, stack', P⟩ :=
    J.replyKeepRecvPreA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hnt hdsc
  refine ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, own3, Q, Rl, stack', P,
    fun blocking canReply Out h => ?_⟩
  obtain ⟨s4, a4, σ4, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s4, a4, σ4, h1, h2, h3, h4, h5.trans hcur3, h6⟩


set_option maxHeartbeats 1000000 in
/-- **A passive server's `ReplyRecv`**: the SC goes back to the caller, then any `Recv` arm needing no SC. -/
theorem JSyscallA.replyPassiveRecvA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
    (hsw : scWithReply (specPtr r) σ = some σ.curSc)
    (hhd : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scReplies.head? = some (specPtr r))
    (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
        ∀ (blocking canReply : Bool) (Out : State Unit → Prop),
          HRecvPostA st AR ar hPl.ipa n Z.Cs s3 a m blocking canReply σ3 Out →
          ∃ s4 a4 σ4, syscall.handle_recv st ar s3 a blocking canReply = ok (s4, a4) ∧
            ((), σ4) ∈ (handleRecv (Z := Unit) blocking canReply σ3).1 ∧ Out σ4 ∧
            A64RelS3 st AR ar hPl.ipa n Z.Cs s4 a4 σ4 m ∧ L.curW s4 = L.curW s ∧ BodyOKA σ4 m := by
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, hcur3, own3,
    -, Q, Rl, stack', P⟩ :=
    J.replyPassiveRecvPreA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hnt hdsc hsw hhd
  refine ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, own3, Q, Rl, stack', P,
    fun blocking canReply Out h => ?_⟩
  obtain ⟨s4, a4, σ4, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s4, a4, σ4, h1, h2, h3, h4, h5.trans hcur3, h6⟩

end

end

end Fl4ProofsA64.P3
