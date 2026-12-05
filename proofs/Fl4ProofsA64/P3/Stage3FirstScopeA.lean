/-
P3 (aarch64, A64-P3 Stage 3, line recvcomb): **the first-half scope of the combined calls** (`ReplyRecv`, `NBSendRecv`,
`NBSendWait`) and their `dispatch_syscall`.

* **`FirstScopeA st OS N E Rp s σ cptr`**: per combined call (indexed by the entry pre-state `(s, σ)` and the register
  value `cptr` the call names: REPLY, or the NBSend destination), one constructor per existing first half, each with
  its [S] selectors as data. `FirstPfxA` is the shared prefix (message info, IPC buffer, slot lookup, extra caps).
  * Real first halves (each ends in `RecvPreA`): `nbSendEp` (endpoint, no receiver), `nbSignalQuiet`,
    `nbSignalWaiting`, `nbSignalBound` (notification), `nbSendDeliver`, `nbSendDon` (a waiting receiver), `replyLive`,
    `replyPassive` (live Reply with a caller).
  * **F1**, failing first halves: `failDecode` (the cap found is one of `FirstFailA`: Null, Zombie, Endpoint /
    Notification without the send right, and, because `first_phase = true`, Thread / CNode / SchedContext /
    SchedControl / Domain: all `invalidCapability 0` on both sides), `lookupFail` and `extraFail`
    (`lookup_slot` / `lookup_extra_caps` fail: with `blocking = false` both sides return without a fault). With `calling = false` the decode error is
    swallowed: `handle_invocation` returns `Ok` with the store and the thread state unchanged (so the receive half runs at the *same* `(s, σ)`, `RecvPreA` from
    `JSyscallA.toRecvPreA`). This includes the first ReplyRecv of every server (REPLY register Null).
  * **Declared [S] scope limits.** F2: a first half that performs a real invocation (Untyped / IRQ / Arch, or a Reply
    to a faulted caller: `do_reply_transfer` is a real transfer, not a decode error) has no constructor. F3: no
    in-scope first half returns `Err Preempted` (every one returns `Ok` concretely), so `DispatchBranchesA.preempt` is
    discharged by contradiction and `afterPreemptA` is not needed; real preemption belongs to F2. 
* `JSyscallA.firstScopeA`: a scope member gives `handle_invocation = ok (.Ok (), s3, a)`, the spec outcome at `σ3` and
  `RecvPreA` at `(s3, σ3)`.
* `JSyscallA.combinedBodyScopeA`: `dispatch_syscall` for the three calls: `DispatchBranchesA.inv` from the first half,
  `done` absurd (`first = true`), `preempt` absurd, `combined` = `recvDispatchA` at `(s3, σ3)` over a `RecvScopeA`
  member **pinned to that `(s3, σ3)`**: the premise `Sc2` is guarded by the first half's concrete equations.

Named premises: those of the first halves ([P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`,
`hmax`, `htu`, `hag`, `hconv`; [S] `numNodes = 1`) and of `recvDispatchA`; [S] the constructors' selectors and `Sc2`.
No new kind. New module.
-/
import Fl4ProofsA64.P3.Stage3CombinedFrontA
import Fl4ProofsA64.P3.Stage3NBWakeEntryA
import Fl4ProofsA64.P3.Stage3RecvScopeA
import Fl4ProofsA64.P3.Stage3ReplyErrTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- [S] **The prefix of `handle_invocation`** a first half starts from: the message info, the IPC buffer, the slot
lookup of the register value `cptr` and the extra caps all succeed. -/
structure FirstPfxA (s : S) (cptr : U64) (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
    (e : Aeneas.Std.Array obj.Slot 3#usize) : Prop where
  einfo : msg.msg_info st s (L.curW s) = ok info
  ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf
  elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1)
  eex : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e)

/-- The caps whose decode fails with `invalidCapability 0` on both sides at `first_phase = true` (F1). -/
inductive FirstFailA : capability.Cap → Prop where
  | null : FirstFailA .Null
  | epNoSend (p badge : U64) (r g gr : Bool) : FirstFailA (.Endpoint p badge false r g gr)
  | ntNoSend (p badge : U64) (r : Bool) : FirstFailA (.Notification p badge false r)
  | thread (p : U64) : FirstFailA (.Thread p)
  | domain : FirstFailA .Domain
  | sc (p : U64) (sb : U64) : FirstFailA (.SchedContext p sb)
  | schedControl (cpu : U64) : FirstFailA (.SchedControl cpu)
  | cnode (p r gs g : U64) : FirstFailA (.CNode p r gs g)
  | zombie (p zt n : U64) : FirstFailA (.Zombie p zt n)

/-- **The first-half scope of a combined call** (module docstring). -/
inductive FirstScopeA (OS N E Rp : Set U64) (s : S) (σ : State Unit) (cptr : U64) : Prop where
  /-- NBSend to an endpoint with no receiver (`nbSendRecvEntryA`). -/
  | nbSendEp {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize}
      {p badge : U64} {recv grant grantReply : Bool} {x : Endpoint}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
      FirstScopeA OS N E Rp s σ cptr
  /-- NBSend to a notification, quiet (`nbSignalRecvEntryA`). -/
  | nbSignalQuiet {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {p badge : U64} {recv : Bool} {x : Notification}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Notification p badge true recv)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hq : QuietSigA σ x) :
      FirstScopeA OS N E Rp s σ cptr
  /-- NBSend to a notification with waiters (`nbSignalWaitingRecvEntryA`). -/
  | nbSignalWaiting {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {p badge : U64} {recv : Bool} {x : Notification} {q : List ObjRef}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Notification p badge true recv)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hw : x.ntfnObj = .waitingNtfn q) :
      FirstScopeA OS N E Rp s σ cptr
  /-- NBSend to an idle notification with a bound receiver (`nbSignalBoundRecvEntryA`). -/
  | nbSignalBound {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {p badge : U64} {recv : Bool} {x : Notification} {t : ObjRef}
      {xt : Tcb} {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Notification p badge true recv)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
      (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb xt))
      (hs : xt.tcbState = .blockedOnReceive e' ro d) :
      FirstScopeA OS N E Rp s σ cptr
  /-- NBSend delivering to a waiting receiver that has an SC (`nbSendDeliverRecvEntryA`). -/
  | nbSendDeliver {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {p badge : U64} {recv grant grantReply : Bool} {d : U64}
      {q : List ObjRef}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)
      (hdne : specPtr d ≠ σ.curThread) :
      FirstScopeA OS N E Rp s σ cptr
  /-- NBSend donating to a passive waiting receiver (`nbSendDonRecvEntryA`). [S] `hV`: no bound VCPU. -/
  | nbSendDon {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {p badge : U64} {recv grant grantReply : Bool} {d : U64}
      {q : List ObjRef}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Endpoint p badge true recv grant grantReply)
      (hp : p ∈ E) (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
      (hV : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64) :
      FirstScopeA OS N E Rp s σ cptr
  /-- A live Reply with a caller that has its own SC, the replier keeping its SC (`replyRecvEntryA`). -/
  | replyLive {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {r : U64} {grant : Bool} {xr : Reply} {d : U64}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Reply r grant) (hr : r ∈ Rp)
      (hk : σ.kheap (specPtr r) = some (.reply xr)) (hcl : xr.replyTcb = some (specPtr d))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
      (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext ≠ none)
      (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
      FirstScopeA OS N E Rp s σ cptr
  /-- A live Reply, the replier passive (`replyPassiveRecvEntryA`). -/
  | replyPassive {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {r : U64} {grant : Bool} {xr : Reply} {d : U64}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = .Reply r grant) (hr : r ∈ Rp)
      (hk : σ.kheap (specPtr r) = some (.reply xr)) (hcl : xr.replyTcb = some (specPtr d))
      (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
        ipcBufOfA false x = none ∨
        unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
      (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
        y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
      (hdsc : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = none)
      (hsw : scWithReply (specPtr r) σ = some σ.curSc)
      (hhd : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scReplies.head? = some (specPtr r))
      (hnt : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) :
      FirstScopeA OS N E Rp s σ cptr
  /-- **F1**: the cap found fails to decode (`FirstFailA`): the first half is swallowed. This is the first ReplyRecv
  of every server (REPLY register Null). -/
  | failDecode {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
      {e : Aeneas.Std.Array obj.Slot 3#usize} {c : capability.Cap}
      (P : FirstPfxA st s cptr info buf r1 e) (hcap : capA st s r1.slot = c) (hf : FirstFailA c) :
      FirstScopeA OS N E Rp s σ cptr
  /-- **F1**: the register's CSpace walk fails (`lookup_slot = Err`, a fact at `s`): with `blocking = false` the first
  half is a no-op on both sides. -/
  | lookupFail {lf : error.LookupFault} (hl : cspace.lookup_slot st s (L.curW s) cptr = ok (.Err lf)) :
      FirstScopeA OS N E Rp s σ cptr
  /-- **F1**: the extra-caps lookup fails (`lookup_extra_caps = Err`, a fact at `s`): likewise a no-op. -/
  | extraFail {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved} {f : error.Fault}
      (einfo : msg.msg_info st s (L.curW s) = ok info) (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
      (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
      (hx : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Err f)) :
      FirstScopeA OS N E Rp s σ cptr
end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The Rust decode of a failing cap at `first_phase = true`: the error, store and arch unchanged. -/
theorem decodeFail_rustA {c : capability.Cap} (hf : FirstFailA c) (lbl length : U64) (slot : obj.Slot)
    (block call don : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (s : S) (a : A) :
    syscall.decode_invocation st ar s a lbl length slot c block call don true buf extra =
      ok (.Err (error.Exc.Sys (error.SysError.InvalidCapability 0#u64)), s, a) := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok s, bind_ok]
  cases hf <;> rfl

/-- The spec decode of a failing cap at `firstPhase = true`: one `invalidCapability 0`. -/
theorem decodeFail_specA {c : capability.Cap} (hf : FirstFailA c) (calling : Bool) (lbl : Data) (args : List Data)
    (ci : CapRef) (sl : CslotPtr) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (σ : State Unit) :
    (fl4DecodeInvocation calling true lbl args ci sl (absCapA c) excaps buffer).run σ =
      ({(.error (.invalidCapability 0), σ)}, False) := by
  cases hf with
  | null => simp [fl4DecodeInvocation, absCapA]
  | epNoSend p badge r g gr => exact decodeEndpoint_specA.trans (if_neg Bool.false_ne_true)
  | ntNoSend p badge r => exact decodeNotification_specA.trans (if_neg Bool.false_ne_true)
  | thread p => simp [fl4DecodeInvocation, absCapA]
  | domain => simp [fl4DecodeInvocation, absCapA]
  | sc p sb => simp [fl4DecodeInvocation, absCapA]
  | schedControl cpu => simp [fl4DecodeInvocation, absCapA]
  | cnode p r gs g => simp [fl4DecodeInvocation, absCapA]
  | zombie p zt n => simp [fl4DecodeInvocation, absCapA]

set_option maxHeartbeats 2000000 in
/-- **F1: a failing first half is swallowed** (module docstring): `handle_invocation` of the first phase on a cap in
`FirstFailA` returns `Ok` with the store unchanged, and the spec's returns `ok` at the same `σ`. -/
theorem JSyscallA.firstFailA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize} (P : FirstPfxA st s cptr info buf r1 e) {c : capability.Cap}
    (hcap : capA st s r1.slot = c) (hf : FirstFailA c) :
    syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s, a) ∧
      (.ok (), σ) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := by
  constructor
  · unfold syscall.handle_invocation
    rw [cur_thread_ok s, bind_ok, P.einfo, bind_ok, P.elr, bind_ok]
    dsimp only
    rw [capA_eq, bind_ok, P.ebuf, bind_ok, P.eex, bind_ok]
    dsimp only
    have elen : (if info.length > msg.N_MSG_REGISTERS then
          if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length
        else ok info.length) = ok (msgLenA info buf) := by
      unfold msgLenA; split <;> (try split) <;> rfl
    rw [elen, bind_ok, hcap, decodeFail_rustA hf, bind_ok]
    rfl
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    obtain ⟨mi, sl, c', excaps, buffer, argsU, F⟩ := J.frontJA P.einfo P.ebuf P.elr P.eex
    have gmi := F.pin.hmi
    have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ =
        ({(.ok (sl, c', excaps, buffer), σ)}, False) := by
      have htZ : L.curW s ∈ Z.T := J.sr.curT
      have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
      obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv _ hth cptr)
      have el : lr = .Ok r1 := okinj (elr'.symm.trans P.elr)
      subst el
      cases se with
      | error _ => exact hrel.1.elim
      | ok v =>
        obtain ⟨sl', rest⟩ := v
        obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
        obtain ⟨c'', -, hgc⟩ := J.j.1.st.slot_capA hp1 hp
        have e1 : sl' = sl := cslotAddrA_inj J.j.1.place ⟨p, hp1, Or.inl hp⟩ F.pin.habs
          (hsl.symm.trans F.pin.hslot)
        subst e1
        have e2 : c'' = c' := single_fstA (hgc.symm.trans F.pin.hcap)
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
    have cEq : absCapA c = c' := by
      have h2 : CapEqA (capA st s r1.slot) c' := F.cap.2
      rw [hcap] at h2
      cases hf <;> exact h2
    refine ReplyErr.syscall_errA (e' := .invalidCapability 0) front ?_ ?_
    · dsimp only
      rw [run_bind_okA (run_liftEA F.pin.hargs)]
      rw [← cEq, decodeFail_specA hf]
      exact Set.mem_singleton _
    · unfold Fl4Spec.NonDet.when
      rw [if_neg Bool.false_ne_true]
      exact Set.mem_singleton _


set_option maxHeartbeats 4000000 in
/-- **F1: a failing slot lookup is a no-op** (`blocking = false`): FL4 returns `Ok` at `(s, a)`, the spec's fault
handler is `NonDet.when false`. -/
theorem JSyscallA.lookupFailA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {lf : error.LookupFault}
    (hl : cspace.lookup_slot st s (L.curW s) cptr = ok (.Err lf)) :
    syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s, a) ∧
      (.ok (), σ) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  constructor
  · obtain ⟨info, einfo, -⟩ := spec_existsA (msg_info_specA (L := L) s (L.curW s))
    unfold syscall.handle_invocation
    rw [cur_thread_ok s, bind_ok, einfo, bind_ok, hl, bind_ok]
    simp
  · have gmi : getMessageInfo (Z := Unit) σ.curThread σ =
        ({(Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register), σ)}, False) := by
      rw [ct]; exact getMessageInfo_eqA hk
    have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
    rw [fl4HandleInvocationR_firstA, run_bind_okA (run_liftEA gc)]
    unfold withoutPreemption
    rw [run_bind_okA (run_liftEA gmi)]
    obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv _ hth cptr)
    have el : lr = .Err lf := okinj (elr'.symm.trans hl)
    subst el
    cases se with
    | ok _ => exact hrel.1.elim
    | error lf' =>
      rw [← ct] at hse
      have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv)
          (Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register))).run σ =
          ({(.error (.capFault (ofBl (Fl4SpecA64.toBl cptr.bv)) false lf'), σ)}, False) := by
        unfold frontSpecA
        rw [run_bind_errorA (lcs_errA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse)]
      refine syscall_faultA (v := ()) (τ := σ) front ?_
      unfold Fl4Spec.NonDet.when
      rw [if_neg Bool.false_ne_true]
      exact Set.mem_singleton _

set_option maxHeartbeats 4000000 in
/-- **F1: a failing extra-caps lookup is a no-op** (`blocking = false`), as `lookupFailA`. -/
theorem JSyscallA.extraFailA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (rep : Bool) {cptr : U64} {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved} {f : error.Fault}
    (einfo : msg.msg_info st s (L.curW s) = ok info) (ebuf : msg.lookup_ipc_buffer st s false (L.curW s) = ok buf)
    (elr : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (hx : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Err f)) :
    syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s, a) ∧
      (.ok (), σ) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  constructor
  · unfold syscall.handle_invocation
    rw [cur_thread_ok s, bind_ok, einfo, bind_ok, elr, bind_ok]
    dsimp only
    rw [capA_eq, bind_ok, ebuf, bind_ok, hx, bind_ok]
    simp
  · set t := L.curW s with ht
    obtain ⟨info', einfo', -, -, hext, -⟩ := spec_existsA (msg_info_specA (L := L) s t)
    have ei : info' = info := okinj (einfo'.symm.trans einfo)
    subst ei
    set mi := Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register) with hmi
    have hmw := (J.ep.at_tcb htZ hk).regView.1
    have gmi : getMessageInfo (Z := Unit) (specPtr t) σ = ({(mi, σ)}, False) := getMessageInfo_eqA hk
    obtain ⟨buf', ebuf', hbuf0, hbufS⟩ := spec_existsA
      (lookup_buf_full s σ J.j.1.st hth htZ hk J.bufCover J.bufNative false)
    have eb : buf' = buf := okinj (ebuf'.symm.trans ebuf)
    subst eb
    have eIB : lookupIpcBuffer (Z := Unit) false (specPtr t) σ = ({(ipcBufOfA false x, σ)}, False) :=
      lookupIpcBuffer_eqA hk false
    have hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf' (ipcBufOfA false x) := by
      cases ho : ipcBufOfA false x with
      | none => rw [hbuf0.2 ho]; exact bufViewA_none _ _
      | some sb =>
        refine J.ep.bufView (hbufS sb ho) fun h => ?_
        rw [hbuf0.1 h] at ho; cases ho
    obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv t hth cptr)
    have el : lr = .Ok r1 := okinj (elr'.symm.trans elr)
    subst el
    cases se with
    | error _ => exact hrel.1.elim
    | ok v =>
    obtain ⟨sl, rest⟩ := v
    obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
    obtain ⟨c, hcr, hgc⟩ := J.j.1.st.slot_capA hp1 hp
    have hn : info'.extra_caps.val = unat mi.miExtraCaps := by
      show info'.extra_caps.bv.toNat = _; rw [hext, hmw]
    have hn3 : info'.extra_caps.val ≤ 3 := by
      show info'.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _
    obtain ⟨r2, er2, hx2⟩ := spec_existsA
      (lookup_extra_relA J.j.1.st J.j.1.cv hth buf' (ipcBufOfA false x) hBV info' mi hn hn3)
    have ee : r2 = .Err f := okinj (er2.symm.trans hx)
    subst ee
    obtain ⟨f', hrun, -⟩ := hx2
    have front : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ =
        ({(.error f', σ)}, False) := by
      rw [← ct] at hse
      unfold frontSpecA
      rw [run_bind_okA (lcs_okA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse hgc)]
      dsimp only
      rw [run_bind_okA (run_liftEA (show lookupIpcBuffer (Z := Unit) false σ.curThread σ =
        ({(ipcBufOfA false x, σ)}, False) by rw [ct]; exact eIB))]
      rw [← ct] at hrun
      rw [run_bind_errorA hrun]
    have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
    rw [fl4HandleInvocationR_firstA, run_bind_okA (run_liftEA gc)]
    unfold withoutPreemption
    rw [run_bind_okA (run_liftEA (show getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) by
      rw [ct]; exact gmi))]
    refine syscall_faultA (v := ()) (τ := σ) front ?_
    unfold Fl4Spec.NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _

set_option maxHeartbeats 4000000 in
/-- **A first-half scope member gives the first half and `RecvPreA`** (module docstring). -/
theorem JSyscallA.firstScopeA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (rep : Bool) {cptr : U64} (Sc : FirstScopeA st OS N E Rp s σ cptr) :
    ∃ s3 σ3, syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) ∧
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
      ∃ Q Rl stack', RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  have hmb' : ∀ a, Fl4MinBudgetAgreeA ar a := fun a => WP.spec_mono (hmb a) (fun mb h => h.trans hag.symm)
  have hcore : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  cases Sc with
  | nbSendEp P hcap hp hk hc =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSendRecvEntryA hA hPl rep P.einfo P.ebuf P.elr P.eex hcap hp hk hc
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | nbSignalQuiet P hcap hp hk hq =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSignalRecvEntryA hA hM hPl hfm hcore hmb hmax htu rep P.einfo P.ebuf
      P.elr P.eex hcap hp hk hq
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | nbSignalWaiting P hcap hp hk hw =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSignalWaitingRecvEntryA hA hM hPl hfm hCs h1 hn hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hw
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | nbSignalBound P hcap hp hk hidle hb hkt hs =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSignalBoundRecvEntryA hA hM hPl hfm hCs h1 hn hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hidle hb hkt hs
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | nbSendDeliver P hcap hp hk hsnd hrcv hdne =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSendDeliverRecvEntryA hA hM hPl hfm hCs h1 hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hsnd hrcv hdne
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | nbSendDon P hcap hp hk hsnd hrcv hV =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, R⟩ := J.nbSendDonRecvEntryA hA hM hPl hfm hCs h1 hmb hmax htu rep
      P.einfo P.ebuf P.elr P.eex hcap hp hk hsnd hrcv hV
    exact ⟨s3, σ3, e1, e2, Q, Rl, stack, R⟩
  | replyLive P hcap hr hk hcl hsnd hrcv hdsc hnt =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, st', R⟩ := J.replyRecvEntryA hA hM hPl hfm hCs h1 hag hmb' rep P.einfo P.ebuf
      P.elr P.eex hcap hr hk hcl hsnd hrcv hmax htu hconv hdsc hnt
    exact ⟨s3, σ3, e1, e2, Q, Rl, st', R⟩
  | replyPassive P hcap hr hk hcl hsnd hrcv hdsc hsw hhd hnt =>
    obtain ⟨s3, σ3, e1, e2, -, -, -, Q, Rl, st', R⟩ := J.replyPassiveRecvEntryA hA hM hPl hfm hCs h1 hag hmb' rep
      P.einfo P.ebuf P.elr P.eex hcap hr hk hcl hsnd hrcv hmax htu hconv hdsc hsw hhd hnt
    exact ⟨s3, σ3, e1, e2, Q, Rl, st', R⟩
  | failDecode P hcap hf =>
    obtain ⟨e1, e2⟩ := J.firstFailA rep P hcap hf
    refine ⟨s, σ, e1, e2, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA
  | lookupFail hl =>
    obtain ⟨e1, e2⟩ := J.lookupFailA rep hl
    refine ⟨s, σ, e1, e2, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA
  | extraFail einfo ebuf elr hx =>
    obtain ⟨e1, e2⟩ := J.extraFailA rep einfo ebuf elr hx
    refine ⟨s, σ, e1, e2, Z.Q, Z.R, stack, ?_⟩
    cases Z
    exact J.toRecvPreA

set_option maxHeartbeats 4000000 in
/-- **`dispatch_syscall` of ReplyRecv, NBSendRecv and NBSendWait over the scope** (module docstring). `Sc` selects the
first half at the entry state; `Sc2` selects the receive scope **at the state the first half reached**: it is guarded by
the first half's concrete equations (the FL4 `handle_invocation = ok` and the spec outcome). -/
theorem JSyscallA.combinedBodyScopeA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (rep : Bool) (pending : SMonad Unit Unit) {call : Syscall} {receiveReply : Bool}
    (hc : DispatchCombinedAtA call receiveReply) {cptr : U64}
    (hreg : cptr = L.mem s (regWA (L.curW s)
      (if call = .sysNBSendRecv then layout.reg.NBSEND_RECV_DEST else layout.reg.REPLY)))
    (Sc : FirstScopeA st OS N E Rp s σ cptr)
    (Sc2 : ∀ (s3 : S) (σ3 : State Unit),
      syscall.handle_invocation st ar s a false false true true cptr = ok (.Ok (), s3, a) →
      (.ok (), σ3) ∈ ((fl4HandleInvocationR (Z := Unit) rep false false true true
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 →
      RecvScopeA st OS N E Rp Z.T s3 σ3 true receiveReply) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ BodyOKA τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ := by
  obtain ⟨s3, σ3, hinv, hspec, Q, Rl, stk, P3⟩ := J.firstScopeA hA hM hPl hfm hCs h1 hn hag hmb hmax htu hconv rep Sc
  have Sr := Sc2 s3 σ3 hinv hspec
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
  refine dispatchSyscall_refinesA (st := st) (ar := ar) (a := a)
    (InvRel := fun _ s' a' τ => s' = s3 ∧ a' = a ∧ τ = σ3)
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
    exact recvDispatchA hA hPl P3 hCs h1 hmb hmax htu Sr
  · intro b rr h
    cases hc <;> cases h
  · intro h
    subst h
    cases hc

end

end

end Fl4ProofsA64.P3
