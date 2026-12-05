/-
P3 (aarch64, A64-P3 line RecvPreA): **the front end of the combined calls** (`ReplyRecv`, `NBSendRecv`,
`NBSendWait`), from the syscall entry to `handle_recv`.

`handle_invocation` runs with `first_phase`; `fl4HandleInvocationR` runs with `firstPhase`. The prefix (message info,
capability lookup, IPC buffer, extra caps, message words) is that of `JSyscallA.invocationA`, read from `SiteA`.

* **`JSyscallA.frontOkA`**: FL4's `handle_invocation` and the spec's, from a first half: a spec decode, perform and
  epilogue, and FL4's decode and epilogue.
* **`JSyscallA.replyRecvEntryA`**, **`replyPassiveRecvEntryA`**, **`nbSendRecvEntryA`**,
  **`nbSignalRecvEntryA`** (quiet signal): the first halves from
  the entry, ending in `RecvPreA`; the slot facts come from the site.
* **`JSyscallA.combinedDispatchA`**: `dispatch_syscall` and `fl4DispatchSyscall` from a first half and the receive's
  outcome.

[S] those of the first half used. [J] `JSyscallA`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3NBSendRecvA
import Fl4ProofsA64.P3.Stage3SiteA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem fl4HandleInvocationR_firstA (rep calling blocking donate first : Bool) (cptr : CapRef) :
    fl4HandleInvocationR (Z := Unit) rep calling blocking donate first cptr = (do
      let thread ← NonDetE.liftE <| NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread
      let info ← withoutPreemption <| getMessageInfo thread
      syscall (frontSpecA thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
        (fun (slot, cap, extracaps, buffer) => do
          let args ← NonDetE.liftE <| getMrs thread buffer info
          fl4DecodeInvocation calling first info.miLabel args cptr slot cap extracaps buffer)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep thread <| msgFromSyscallError err)
        (fun oper => do
          withoutPreemption <| setThreadState thread .restart
          let reply ← fl4PerformInvocation blocking calling donate oper
          withoutPreemption <| epiSpecA calling thread reply)) := rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation` in the first phase, both sides** (module docstring). -/
theorem JSyscallA.frontOkA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {oper : Fl4Invocation} {σ1 σ2 σ3 : State Unit} {s2 s3 : S}
    (hdecS : ∀ c : Cap, CapRelA (capA st s r1.slot) c → ∀ (lbl : Data) (args : List Data) (ci : CapRef)
      (sl : CslotPtr) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef),
      (.ok oper, σ) ∈ ((fl4DecodeInvocation (Z := Unit) false true lbl args ci sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true oper).run σ1).1)
    (hget : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False))
    (hrun : ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1)
    (hdecF : syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) false
      false true true buf e = ok (.Ok (), s2, a))
    (hstate : obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART)
    (hsr : sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3) :
    syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := by
  constructor
  · unfold syscall.handle_invocation
    rw [cur_thread_ok s, bind_ok, einfo, bind_ok, elr, bind_ok]
    dsimp only
    rw [capA_eq, bind_ok, ebuf, bind_ok, eex, bind_ok]
    dsimp only
    have elen : (if info.length > msg.N_MSG_REGISTERS then
          if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length
        else ok info.length) = ok (msgLenA info buf) := by
      unfold msgLenA; split <;> (try split) <;> rfl
    rw [elen, bind_ok, hdecF, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hstate, bind_ok, if_pos rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [hsr, bind_ok]
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have htZ : L.curW s ∈ Z.T := J.sr.curT
    have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
    obtain ⟨mi, sl, c, excaps, buffer, argsU, F⟩ := J.frontJA einfo ebuf elr eex
    have gmi := F.pin.hmi
    -- the prefix of the spec
    have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ =
        ({(.ok (sl, c, excaps, buffer), σ)}, False) := by
      obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv _ hth cptr)
      have el : lr = .Ok r1 := okinj (elr'.symm.trans elr)
      subst el
      cases se with
      | error _ => exact hrel.1.elim
      | ok v =>
        obtain ⟨sl', rest⟩ := v
        obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
        obtain ⟨c', -, hgc⟩ := J.j.1.st.slot_capA hp1 hp
        have e1 : sl' = sl := cslotAddrA_inj J.j.1.place ⟨p, hp1, Or.inl hp⟩ F.pin.habs
          (hsl.symm.trans F.pin.hslot)
        subst e1
        have e2 : c' = c := single_fstA (hgc.symm.trans F.pin.hcap)
        subst e2
        rw [← ct] at hse
        unfold frontSpecA
        rw [run_bind_okA (lcs_okA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse hgc)]
        dsimp only
        rw [run_bind_okA (run_liftEA F.pin.hbuf), run_bind_okA F.pin.hex]
        rfl
    have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
    rw [fl4HandleInvocationR_firstA, run_bind_okA (run_liftEA gc)]
    unfold withoutPreemption
    rw [run_bind_okA (run_liftEA gmi)]
    refine syscall_memA (y := oper) front ?_ ?_
    · dsimp only
      rw [run_bind_okA (run_liftEA F.pin.hargs)]
      exact hdecS c F.cap _ _ _ _ _ _
    · rw [ExceptT.run_bind]
      have m1 : ((), σ1) ∈ (setThreadState (Z := Unit) σ.curThread .restart σ).1 := by
        rw [hset]; exact Set.mem_singleton _
      refine mem_bindA.2 ⟨(.ok (), σ1), liftE_memA m1, ?_⟩
      dsimp only [ExceptT.bindCont]
      rw [ExceptT.run_bind]
      refine mem_bindA.2 ⟨(.ok [], σ2), hperf, ?_⟩
      dsimp only [ExceptT.bindCont]
      refine liftE_memA ?_
      unfold epiSpecA
      rw [nd_bind_oneA hget]
      dsimp only
      unfold Fl4Spec.NonDet.when
      rw [if_neg Bool.false_ne_true, nd_bind_oneA (show (Fl4Spec.NonDet.pure () : SMonad Unit Unit) σ2 = _ from rfl)]
      exact hrun

/-- **`dispatch_syscall` for a combined call** (module docstring): from a first half and the receive. `cptr` is the
register the call names (`REPLY`, or the destination register for `NBSendRecv`). -/
theorem JSyscallA.combinedDispatchA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (rep : Bool) (pending : SMonad Unit Unit) {call : Syscall} {receiveReply : Bool}
    (hc : DispatchCombinedAtA call receiveReply) {cptr : U64}
    (hreg : cptr = L.mem s (regWA (L.curW s)
      (if call = .sysNBSendRecv then layout.reg.NBSEND_RECV_DEST else layout.reg.REPLY)))
    {s3 s4 : S} {a4 : A} {σ3 σ4 : State Unit}
    (hinv : syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a))
    (hspec : (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
      (Fl4SpecA64.toBl cptr.bv)).run σ).1)
    (hrecv : syscall.handle_recv st ar s3 a true receiveReply = ok (s4, a4))
    (hrs : ((), σ4) ∈ (handleRecv (Z := Unit) true receiveReply σ3).1) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s' a' τ => s' = s4 ∧ a' = a4 ∧ τ = σ4)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  have regs := (J.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem s (regWA (L.curW s) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  have pins : ∀ calling blocking donate first (cp : U64),
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate first cp →
      calling = false ∧ blocking = false ∧ donate = true ∧ first = true ∧ cp = cptr := by
    intro calling blocking donate first cp h
    cases hc <;> cases h <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;> rw [hreg] <;> simp
  refine dispatchSyscall_refinesA (st := st) (ar := ar) (a := a) (InvRel := fun _ s' a' τ => s' = s3 ∧ a' = a ∧ τ = σ3)
    call (cur_thread_ok s) ?_ J.j.1.sch.curThread hk
    (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
    (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
    (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST
      (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
  refine { inv := ?_, done := ?_, preempt := ?_, combined := ?_, recv := ?_, yield := ?_ }
  · intro calling blocking donate first cp h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pins _ _ _ _ _ h
    rw [hinv, WP.spec_ok]
    exact ⟨.ok (), σ3, hspec, rfl, rfl, rfl, rfl⟩
  · intro calling blocking donate first cp s' a' τ h hf
    exact absurd ((pins _ _ _ _ _ h).2.2.2.1.symm.trans hf) (by simp)
  · intro calling blocking donate first cp s' a' τ h he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pins _ _ _ _ _ h
    rw [hinv] at he
    cases (Prod.mk.inj (okinj he)).1
  · intro cp rr s' a' τ h hr _ _ R
    obtain ⟨rfl, rfl, rfl⟩ := R
    have er : rr = receiveReply := by cases hc <;> cases hr <;> rfl
    subst er
    rw [hrecv, WP.spec_ok]
    exact ⟨σ4, hrs, rfl, rfl, rfl⟩
  · intro b rr h
    cases hc <;> cases h
  · intro h
    subst h
    cases hc

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **`NBSendRecv` / `NBSendWait` with no receiver, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSendRecvEntryA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv grant grantReply : Bool}
    (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ3, s1, s3, hkc, hσ1, hsp, hsend, mem3, hdec, hstate, eRun, haft, hcur3, -, own3, Q, Rl, P⟩ :=
    J.nbSendFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (don := true) (fp := true) hA hPl
      T.hOS T.cov hcap T.hext hp hk hc
  have f1 : σ1.curThread = σ.curThread := by rw [hσ1]; rfl
  have hk1 : σ1.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    rw [hσ1]; simp [stUpdA, setObjA]
  have get1 : getThreadState (Z := Unit) σ.curThread σ1 = ({(.restart, σ1)}, False) :=
    threadGet_eqA Tcb.tcbState hk1
  have perf : (.ok [], σ1) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeEndpoint (specPtr p) badge.bv grant grantReply)).run σ1).1 := by
    refine liftE_memA (mem_bindA.2 ⟨(σ.curThread, σ1), ?_, ?_⟩)
    · rw [← f1]; exact Set.mem_singleton _
    · refine mem_bindA.2 ⟨((), σ1), ?_, Set.mem_singleton _⟩
      rw [hsend]; exact Set.mem_singleton _
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeEndpoint (specPtr p) badge.bv grant grantReply)
    (σ1 := σ1) (σ2 := σ1) (σ3 := σ3) (s2 := s1) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Endpoint p badge true recv grant grantReply) c := hcap ▸ hcr.2
      have ec : absCapA (.Endpoint p badge true recv grant grantReply) = c := h2
      rw [← ec, decodeEndpoint_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get1 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

set_option maxHeartbeats 1000000 in
/-- **`NBSendRecv` / `NBSendWait` as a quiet signal, from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.nbSignalRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hcore : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {p badge : U64} {recv : Bool} (hcap : capA st s r1.slot = .Notification p badge true recv)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : QuietSigA σ x) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hsig, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q, Rl, P⟩ :=
    J.nbSignalQuietFirstA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := false) (call := false)
      (don := true) (fp := true) hA hM hPl hfm hcore hmb hmax htu T.hOS T.cov hcap T.hext T.hSC hp hk hq
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeNotification (specPtr p) badge.bv)).run σ1).1 := by
    have run : fl4PerformInvocation (Z := Unit) false false true (.invokeNotification (specPtr p) badge.bv) =
        (do withoutPreemption <| sendSignal (specPtr p) badge.bv
            Fl4Spec.NonDetE.returnOk []) := rfl
    rw [run, ExceptT.run_bind]
    refine mem_bindA.2 ⟨(.ok (), σ2), liftE_memA ?_, Set.mem_singleton _⟩
    rw [hsig]
    exact Set.mem_singleton _
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeNotification (specPtr p) badge.bv)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Notification p badge true recv) c := hcap ▸ hcr.2
      have ec : absCapA (.Notification p badge true recv) = c := h2
      rw [← ec, decodeNotification_specA, if_pos rfl]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, P⟩

set_option maxHeartbeats 1000000 in
/-- **`ReplyRecv` through a live Reply, the replier keeping its SC, from the syscall entry to `handle_recv`**
(module docstring). -/
theorem JSyscallA.replyRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {r : U64} {grant : Bool} (hcap : capA st s r1.slot = .Reply r grant)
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
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, hcur3, own3,
    get2, Q, Rl, stack', P⟩ :=
    J.replyKeepRecvPreA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := false) (call := false)
      (don := true) (fp := true) hA hM hPl hfm hCs h1 hag hmb T.hOS T.cov hcap T.hext T.hSC hr hk hcl hsnd hrcv hmax
      htu hconv hnt hdsc
  have f1 : σ1.curThread = σ.curThread := by rw [hσ1]; rfl
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeReply (specPtr r) grant)).run σ1).1 := by
    refine liftE_memA (mem_bindA.2 ⟨(σ.curThread, σ1), ?_, ?_⟩)
    · rw [← f1]; exact Set.mem_singleton _
    · exact mem_bindA.2 ⟨((), σ2), hmem, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeReply (specPtr r) grant)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Reply r grant) c := hcap ▸ hcr.2
      have ec : absCapA (.Reply r grant) = c := h2
      rw [← ec, decodeReply_specA]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, stack', P⟩

set_option maxHeartbeats 1000000 in
/-- **A passive server's `ReplyRecv` from the syscall entry to `handle_recv`** (module docstring). -/
theorem JSyscallA.replyPassiveRecvEntryA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (einfo : msg.msg_info st s (L.curW s) = ok info)
    (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e))
    {r : U64} {grant : Bool} (hcap : capA st s r1.slot = .Reply r grant)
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
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧ L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨mi, sl, c, excaps, buffer, argsU, T⟩ := J.siteA einfo ebuf elr eex
  obtain ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, mem3, hdec, hstate, eRun, haft, hcur3, own3,
    get2, Q, Rl, stack', P⟩ :=
    J.replyPassiveRecvPreA (lbl := info.label) (len := msgLenA info buf) (buf := buf) (blk := false) (call := false)
      (don := true) (fp := true) hA hM hPl hfm hCs h1 hag hmb T.hOS T.cov hcap T.hext T.hSC hr hk hcl hsnd hrcv hmax
      htu hconv hnt hdsc hsw hhd
  have f1 : σ1.curThread = σ.curThread := by rw [hσ1]; rfl
  have perf : (.ok [], σ2) ∈ ((fl4PerformInvocation (Z := Unit) false false true
      (.invokeReply (specPtr r) grant)).run σ1).1 := by
    refine liftE_memA (mem_bindA.2 ⟨(σ.curThread, σ1), ?_, ?_⟩)
    · rw [← f1]; exact Set.mem_singleton _
    · exact mem_bindA.2 ⟨((), σ2), hmem, Set.mem_singleton _⟩
  have F := J.frontOkA rep einfo ebuf elr eex (oper := .invokeReply (specPtr r) grant)
    (σ1 := σ1) (σ2 := σ2) (σ3 := σ3) (s2 := s2) (s3 := s3) (fun c hcr lbl args ci sl excaps buffer => by
      have h2 : CapEqA (.Reply r grant) c := hcap ▸ hcr.2
      have ec : absCapA (.Reply r grant) = c := h2
      rw [← ec, decodeReply_specA]
      exact Set.mem_singleton _)
    hsp perf get2 mem3 hdec hstate eRun
  exact ⟨s3, σ3, F.1, F.2, haft, hcur3, own3, Q, Rl, stack', P⟩

end

end

end Fl4ProofsA64.P3
