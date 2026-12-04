/-
P3 (aarch64, A64-P3 line RecvPreA): **`NBSendRecv` / `NBSendWait` whose send half finds a receiver** ends in
`RecvPreA`.

The first phase of a combined call sends with `block = false`, `call = false`, `can_donate = true`.

* **`JSyscallA.nbWakeEpiA`**: from an end record with `WakeEndA`, a caller that is still `Restart`, keeps its SC, is
  in no queue and is not the pending switch, the success epilogue ends in `RecvPreA`.
* **`JSyscallA.nbSendDeliverFirstA`**: the receiver has its own SC (nothing is donated, `send_ipc_recvDonA`).

[S] those of `JSyscallA.sendRecvGA`: a fault-free sender without extra caps to transfer; the receiver has an SC.
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3NBSignalWakeA
import Fl4ProofsA64.P3.Stage3SendRecvArmA
import Fl4ProofsA64.P3.Stage3IpcWakeA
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
/-- **From a waking operation's end record to `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbWakeEpiA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {σ2 : State Unit} {s2 : S} {Q1 : U64 → U64 → List U64} {R1 : U64 → List U64}
    (J2 : JStage3A st AR { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m)
    (W : Sched.WakeEndA σ σ2) (off : OffQA σ.curThread σ2)
    (hx : ∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart ∧ x.tcbSchedContext = some σ.curSc) :
    getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
    ∃ σ3 s3, ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have P0' := J.toRecvPreA
  have B := Sched.BodyEndA.ofWakeA (nA := hPl.ipa) J J2 W
  have thr : σ2.curThread = σ.curThread := B.2
  have csc2 : σ2.curSc = σ.curSc := W.bl.csc
  have htZ : t ∈ Z.T := J.sr.curT
  obtain ⟨x2, hx2, -⟩ := J2.ep.tcb t htZ
  have hk2c : σ2.kheap σ.curThread = some (.tcb x2) := by rw [ct]; exact hx2
  have hk2 : σ2.kheap σ2.curThread = some (.tcb x2) := by rw [thr]; exact hk2c
  obtain ⟨hst2, hsc2⟩ := hx x2 hk2c
  obtain ⟨xc, hkc, hxsc⟩ : ∃ xc : Tcb, σ.kheap σ.curThread = some (.tcb xc) ∧ xc.tcbSchedContext = some σ.curSc := by
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    exact ⟨y, hy, e⟩
  have act2 : ∀ sc, x2.tcbSchedContext = some sc → ScActiveAtA σ2 sc := fun sc hs => by
    have e : σ.curSc = sc := Option.some.inj (hsc2.symm.trans hs)
    subst e
    obtain ⟨y', k, hy'⟩ := J2.sinv.curSc
    rw [csc2] at hy'
    refine ⟨y', k, hy', ?_⟩
    obtain ⟨y, hy, -, e2⟩ := W.bl.sc y' k hy'
    obtain ⟨z, j, hz, ha⟩ := P0'.scAct xc _ hkc hxsc
    rw [hy] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    unfold scActive at ha ⊢
    rw [e2]; exact ha
  have get2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
    rw [← hst2]; exact threadGet_eqA Tcb.tcbState hk2c
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩ :=
    J.epiBridgeA hA hPl J2 B.1 thr hk2 hst2 (fun d p => by rw [thr]; exact off.1 d p) (by rw [thr]; exact off.2.1)
      act2 (fun e => off.2.2 _ e thr)
  refine ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, fun x hxx => ?_, Q3, R3, P3⟩
  rw [own3 x hxx, c3, csc2]
  exact hsc2

set_option maxHeartbeats 2000000 in
/-- **`NBSendRecv` / `NBSendWait` delivering to a receiver with its own SC ends in `RecvPreA`** (module
docstring). -/
theorem JSyscallA.nbSendDeliverFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)
    (hdne : specPtr d ≠ σ.curThread) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendIpc (Z := Unit) false false badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1 ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) false false true fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hmem, hdec, W, K, hres, Q1, R1, J2⟩ :=
    J.sendRecvGA (lbl := lbl) (len := len) (buf := buf) (blk := false) (call := false) (don := true) (fp := fp)
      hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd (Or.inr (Or.inr ⟨rfl, rfl, hrcv⟩))
  have P0' := J.toRecvPreA
  have f1 : σ1.curThread = σ.curThread ∧ σ1.readyQueues = σ.readyQueues ∧ σ1.releaseQueue = σ.releaseQueue ∧
      σ1.schedulerAction = σ.schedulerAction := by rw [hσ1]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨-, f1q, f1r, f1a⟩ := f1
  have off : OffQA σ.curThread σ2 := by
    refine ⟨fun dm pr h => ?_, fun h => ?_, fun u e eu => ?_⟩
    · rcases K.rq dm pr _ h with h | h | h
      · rw [f1q] at h; exact P0'.noQ dm pr h
      · exact hdne h.symm
      · rw [f1a] at h; exact J.noSwitch _ h
    · have := K.rls _ h
      rw [f1r] at this
      exact P0'.notRel this
    · rcases K.act with c | c | ⟨y, hy, c⟩
      · rw [c, f1a] at e; exact J.noSwitch u e
      · rw [c] at e; cases e
      · rw [c] at e
        cases e
        exact hdne (hy.symm.trans eu)
  have hx : ∀ x, σ2.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .restart ∧ x.tcbSchedContext = some σ.curSc := by
    intro x h
    refine ⟨hres rfl x h, ?_⟩
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    have hk1 : σ1.kheap σ.curThread = some (.tcb { y with tcbState := .restart }) := by
      rw [hkc] at hy
      cases hy
      rw [hσ1]; simp [stUpdA, setObjA]
    have o := K.obj σ.curThread
    rw [hk1, h] at o
    cases o with
    | same => exact e
    | tcb _ _ g =>
      rcases g.sc with c | c
      · rw [c]; exact e
      · exact absurd c.1 (by simp)
  obtain ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩ :=
    J.nbWakeEpiA hA hPl J2 W off hx
  exact ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩

end

end

end Fl4ProofsA64.P3
