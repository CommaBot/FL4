/-
P3 (aarch64, A64-P3 Stage 3, Plan B step 3): **`handle_invocation` at the record, over the dispatch scope** (Send,
NBSend, Call).

From the syscall-entry record, FL4's `handle_invocation` returns, FL4's spec `fl4HandleInvocationR` has the outcome, and
the record at a body's end (`A64RelS3`) holds. The prefix (message info, capability lookup, IPC buffer, extra caps,
message words) is proved here; the decode and perform come from the dispatch top (`Stage3DispTopA`).

* `BodyOKA.ofSame`: the body-end facts of the unchanged entry state.
* `InvSpecA` (`Stage3DispBaseA`): [J] the spec side of one invocation: the spec decode at the looked-up cap returns an operation, and the
  perform from the restarted state reaches the arm's state (with empty reply data if the caller is still restarting),
  or is preempted there.
* `EpiP1A`: [P1] the P1 invariants after the success epilogue's writes.
* `JSyscallA.invocationA`: the wrapper.
* `JSyscallA.sendBodyA`: `dispatch_syscall` for Send, NBSend and Call (with `after_invocation`).

Named plug-ins: `hFault` [J] (a lookup fault of a blocking invocation: `handle_fault` against `handle_fault`);
`hErr` [J] (the code after a decode that returned an `Err` other than preemption: Lift 1b's error lemma); `hPre` [J]
(`after_invocation` after a preempted invocation, from `A64RelPS3` to `A64RelS3`: **discharged by `afterPreemptA`**,
`P3/Stage3AfterPreemptA`, over that theorem's named premises, of which the narrowed [J] `take` and [J]
`CurScChargeableA` (`chargeable`) must be discharged before merge; not wired here, the callers keep `hPre`); the `InvSpecA` clause of `hScope` [J] (the spec's decode and
perform, at the spec prefix's own outcome); `hP1` [P1] (`EpiP1A`).

New module.
-/
import Fl4ProofsA64.P3.Stage3DispTopA
import Fl4ProofsA64.P3.Stage3EpilogueA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.OuterEntryA
import Fl4ProofsA64.P3.ReplyLiveSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec's `handle_invocation`, in named pieces -/

/-- The prefix lookups of `fl4HandleInvocationR`. -/
def frontSpecA (t : Fl4SpecA64.ObjRef) (cptr : Fl4SpecA64.CapRef) (mi : Fl4SpecA64.MessageInfo) :
    FMonad Unit (Fl4SpecA64.CslotPtr × Fl4SpecA64.Cap × List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr) ×
      Option Fl4SpecA64.ObjRef) := do
  let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot t cptr
  let buffer ← NonDetE.liftE <| lookupIpcBuffer false t
  let extracaps ← lookupExtraCaps t buffer mi
  NonDetE.returnOk (slot, cap, extracaps, buffer)

/-- The message words and the decode of `fl4HandleInvocationR`. -/
def decSpecA (calling : Bool) (t : Fl4SpecA64.ObjRef) (cptr : Fl4SpecA64.CapRef) (mi : Fl4SpecA64.MessageInfo) :
    Fl4SpecA64.CslotPtr × Fl4SpecA64.Cap × List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr) ×
      Option Fl4SpecA64.ObjRef → SEMonad Unit Fl4Invocation :=
  fun (slot, cap, extracaps, buffer) => do
    let args ← NonDetE.liftE <| getMrs t buffer mi
    fl4DecodeInvocation calling false mi.miLabel args cptr slot cap extracaps buffer

/-- The perform of `fl4HandleInvocationR`. -/
def finSpecA (blocking calling donate : Bool) (t : Fl4SpecA64.ObjRef) (oper : Fl4Invocation) : PMonad Unit Unit := do
  withoutPreemption <| setThreadState t .restart
  let reply ← fl4PerformInvocation blocking calling donate oper
  withoutPreemption <| epiSpecA calling t reply

theorem fl4HandleInvocationR_piecesA (rep calling blocking donate : Bool) (cptr : Fl4SpecA64.CapRef) :
    fl4HandleInvocationR (Z := Unit) rep calling blocking donate false cptr = (do
      let thread ← NonDetE.liftE <| NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread
      let info ← withoutPreemption <| getMessageInfo thread
      syscall (frontSpecA thread cptr info) (fun fault => NonDet.when blocking <| handleFault thread fault)
        (decSpecA calling thread cptr info)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep thread <| msgFromSyscallError err)
        (finSpecA blocking calling donate thread)) := rfl

theorem syscall_okA {α β γ : Type} {mF : FMonad Unit α} {hF : Fl4SpecA64.Fault → SMonad Unit γ}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit γ} {mFin : β → PMonad Unit γ}
    {σ : Fl4SpecA64.State Unit} {x : α} {y : β} (h1 : mF.run σ = ({(.ok x, σ)}, False))
    (h2 : (mE x).run σ = ({(.ok y, σ)}, False)) : (syscall mF hF mE hE mFin).run σ = (mFin y).run σ := by
  unfold syscall withoutPreemption
  rw [run_bind_okA (run_liftEA (show (ExceptT.run mF : SMonad Unit _) σ = ({(.ok x, σ)}, False) from h1))]
  dsimp only
  rw [run_bind_okA (run_liftEA (show (ExceptT.run (mE x) : SMonad Unit _) σ = ({(.ok y, σ)}, False) from h2))]

/-- `syscall` along a successful front end and one outcome of the decode. -/
theorem syscall_memA {α β γ : Type} {mF : FMonad Unit α} {hF : Fl4SpecA64.Fault → SMonad Unit γ}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit γ} {mFin : β → PMonad Unit γ}
    {σ τ : Fl4SpecA64.State Unit} {x : α} {y : β} {v : Except Unit γ} (h1 : mF.run σ = ({(.ok x, σ)}, False))
    (h2 : (.ok y, σ) ∈ ((mE x).run σ).1) (h : (v, τ) ∈ ((mFin y).run σ).1) :
    (v, τ) ∈ ((syscall mF hF mE hE mFin).run σ).1 := by
  unfold syscall withoutPreemption
  rw [run_bind_okA (run_liftEA (show (ExceptT.run mF : SMonad Unit _) σ = ({(.ok x, σ)}, False) from h1))]
  dsimp only
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok (.ok y), σ), liftE_memA (m := ExceptT.run (mE x)) h2, h⟩

theorem syscall_faultA {α β γ : Type} {mF : FMonad Unit α} {hF : Fl4SpecA64.Fault → SMonad Unit γ}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit γ} {mFin : β → PMonad Unit γ}
    {σ τ : Fl4SpecA64.State Unit} {f : Fl4SpecA64.Fault} {v : γ} (h1 : mF.run σ = ({(.error f, σ)}, False))
    (h2 : (v, τ) ∈ (hF f σ).1) : (.ok v, τ) ∈ ((syscall mF hF mE hE mFin).run σ).1 := by
  unfold syscall withoutPreemption
  rw [run_bind_okA (run_liftEA (show (ExceptT.run mF : SMonad Unit _) σ = ({(.error f, σ)}, False) from h1))]
  exact liftE_memA h2

/-- FL4's register writes of the success epilogue. -/
def epiRegsA {S : Type} (st : machine.Store S) (calling : Bool) (s : S) (t : U64) : Result S :=
  if calling then msg.reply_success_empty st s t else ok s

/-- [P1] **The P1 invariants after the success epilogue** (module docstring): at any record state with the current
thread restarting, after the epilogue's register writes and `TS_RUNNING`. -/
def EpiP1A {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (AR : A → HwRootA → Prop)
    (ar : machine.Arch A) (nA : U64) (n : Nat) (m : Fl4SpecA64.McState) (calling : Bool) : Prop :=
  ∀ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit),
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m →
    L.mem s (stA (L.curW s)) = sched.TS_RESTART →
    ∀ s2, epiRegsA st calling s (L.curW s) = ok s2 → ∀ σX : Fl4SpecA64.State Unit,
      let s' := L.wr s2 (stA (L.curW s)) sched.TS_RUNNING
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s' →
      SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧ J7A st (J7R2A st ar nA) Z H OS s' σX m

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The body-end facts of the unchanged entry state.** -/
theorem Sched.BodyOKA.ofSame {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : BodyOKA σ m := by
  refine BodyOKA.ofEntry J (Or.inl rfl) rfl rfl rfl rfl rfl rfl (fun y' k h => ⟨y', h, rfl, rfl, rfl⟩)
    (fun _ x hx => ?_)
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := J.j.1.sch.curThread ▸ hx
  have c := (J.ep.at_tcb htZ hk).st
  have nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  rcases J.running with h | h | h
  · rw [h, ts_vals.1] at c
    cases e : x.tcbState <;> rw [e] at c <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp [Notif.tsCode] at c)
  · rw [h, ts_vals.2.1] at c
    cases e : x.tcbState <;> rw [e] at c <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp [Notif.tsCode] at c)
  · exact absurd h nvm

/-- **The success epilogue after a decode that returned** (`set Running`, with the empty reply for a call), at the
record at a body's end. -/
theorem A64RelS3fx.epilogueA {Cs : Set U64} (R : A64RelS3fx st AR ar nA n Cs s a σ m) (calling : Bool)
    (hP1 : EpiP1A st AR ar nA n m calling) {x : Fl4SpecA64.Tcb} (hx : σ.kheap σ.curThread = some (.tcb x))
    (hr : x.tcbState = .restart) :
    ∃ s2 σ', epiRegsA st calling s (L.curW s) = ok s2 ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok (L.wr s2 (stA (L.curW s)) sched.TS_RUNNING) ∧
      ((), σ') ∈ ((do
        Fl4Spec.NonDet.when (calling = true) (replyFromKernel (Z := Unit) σ.curThread (0, []))
        setThreadState (Z := Unit) σ.curThread .running) σ).1 ∧
      A64RelS3fx st AR ar nA n Cs (L.wr s2 (stA (L.curW s)) sched.TS_RUNNING) a σ' m := by
  obtain ⟨Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hCs, J, B⟩ := R
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x) := ct ▸ hx
  have hw : L.mem s (stA (L.curW s)) = sched.TS_RESTART := by
    have c := (J.ep.at_tcb htZ hk).st
    rw [hr] at c
    exact UScalar.eq_of_val_eq (by rw [c, ts_vals.2.1]; rfl)
  have V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ :=
    ⟨⟨Z.Q, Z.R, J.sr⟩, J.ntfn, J.ep, J.reply, J.mcp, J.yieldRel⟩
  have step : ∀ (uc : Fl4SpecA64.UserContext) (s2 : S), epiRegsA st calling s (L.curW s) = ok s2 →
      TcbIpcViewsA st Z m κ N E Rp Bf stack s2
        (setObjA σ (specPtr (L.curW s)) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })) →
      WritesIn st s s2 (ScConsumedRegsA (L.curW s)) →
      ((do
        Fl4Spec.NonDet.when (calling = true) (replyFromKernel (Z := Unit) σ.curThread (0, []))
        setThreadState (Z := Unit) σ.curThread .running) σ) =
        setThreadState (Z := Unit) (specPtr (L.curW s)) .running
          (setObjA σ (specPtr (L.curW s)) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })) →
      ∃ s2 σ', epiRegsA st calling s (L.curW s) = ok s2 ∧
        sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING =
          ok (L.wr s2 (stA (L.curW s)) sched.TS_RUNNING) ∧
        ((), σ') ∈ ((do
          Fl4Spec.NonDet.when (calling = true) (replyFromKernel (Z := Unit) σ.curThread (0, []))
          setThreadState (Z := Unit) σ.curThread .running) σ).1 ∧
        A64RelS3fx st AR ar nA n Cs (L.wr s2 (stA (L.curW s)) sched.TS_RUNNING) a σ' m := by
    intro uc s2 e2 V2 w2 spec
    have fin := fun σX : Fl4SpecA64.State Unit =>
      hP1 Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ s a σ J hw s2 e2 σX
    obtain ⟨eRun, σ', hset, e', Q, Rl, J'⟩ := J.runRestartA (t := L.curW s) rfl hk hr uc V2 w2 fin
    have mem := (congrArg (fun p : Set (Unit × Fl4SpecA64.State Unit) × Prop => ((), σ') ∈ p.1)
      (spec.trans hset)).mpr (Set.mem_singleton _)
    have e'' : σ' = setObjA σ σ.curThread
        (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running }) :=
      e'.trans (congrArg (fun p => setObjA σ p
        (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running })) ct.symm)
    have B' : Sched.BodyOKA σ' m := Sched.BodyOKA.runA (uc := uc) B hx hr e''
    exact ⟨s2, σ', e2, eRun, mem, A64RelS3fx.ofJ J' B' hCs⟩
  cases calling with
  | false =>
    have e : setObjA σ (specPtr (L.curW s)) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := x.tcbArch.tcbContext } }) =
        σ := by
      show { σ with kheap := Function.update σ.kheap (specPtr (L.curW s)) (some (.tcb x)) } = σ
      rw [← hk, Function.update_eq_self]
    refine step x.tcbArch.tcbContext s rfl (by rw [e]; exact V) (WritesIn.refl _ _) ?_
    rw [e, ct]
    unfold Fl4Spec.NonDet.when
    rw [if_neg Bool.false_ne_true, nd_bind_oneA (show (Fl4Spec.NonDet.pure () : SMonad Unit Unit) σ = _ from rfl)]
  | true =>
    have hP := J.iplaced
    have hta := hP.n.tcb _ htZ
    obtain ⟨mi, hmi, hmiv⟩ := spec_existsA (to_word_specA 0#u64 0#u64 (by simp))
    have V1 := tcbRegWrite_viewsA hP J.ipcPlace V htZ hk Fl4SpecA64.badge_register 0#u64
    set x1 := Notif.setReg x Fl4SpecA64.badge_register (0#u64 : U64).bv with hx1
    have h1 : (Notif.updK σ (specPtr (L.curW s)) (.tcb x1)).kheap (specPtr (L.curW s)) = some (.tcb x1) := by
      simp [Notif.updK]
    have V2 := tcbRegWrite_viewsA hP J.ipcPlace V1 htZ h1 Fl4SpecA64.msg_info_register mi
    set x2 := Notif.setReg x1 Fl4SpecA64.msg_info_register mi.bv with hx2
    have ex : x2 = { x with tcbArch := { x.tcbArch with tcbContext := emptyUcA x } } := by
      have hmi' : mi.bv = messageInfoToData ⟨natToLen 0, 0, 0, 0⟩ := by
        have z : (U64.bv 0#u64 &&& mask msgLabelBits) = 0 := by
          have z0 : U64.bv 0#u64 = 0#64 := rfl
          rw [z0]; simp
        rw [hmiv, z]; rfl
      rw [hx2, hx1, hmi']
      rfl
    have eσ : Notif.updK (Notif.updK σ (specPtr (L.curW s)) (.tcb x1)) (specPtr (L.curW s)) (.tcb x2) =
        setObjA σ (specPtr (L.curW s)) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := emptyUcA x } }) := by
      rw [← ex]
      unfold Notif.updK setObjA
      simp only [Function.update_idem]
    rw [eσ] at V2
    refine step (emptyUcA x) _ ?_ V2 ?_ ?_
    · show msg.reply_success_empty st s (L.curW s) = ok
        (L.wr (L.wr s (Endp.regA (L.curW s) (regIdxA Fl4SpecA64.badge_register)) 0#u64)
          (Endp.regA (L.curW s) (regIdxA Fl4SpecA64.msg_info_register)) mi)
      unfold msg.reply_success_empty
      rw [← regIdxA_badge, ut_set_regA, bind_ok]
      unfold msginfo.MessageInfo.new msg.set_msg_info
      simp only [bind_ok]
      rw [← regIdxA_msgInfo]
      change (msginfo.MessageInfo.to_word
          { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 0#u64 } >>= fun i =>
        obj.Tcb.set_reg st (L.curW s) (L.wr s (Endp.regA (L.curW s) (regIdxA Fl4SpecA64.badge_register)) 0#u64)
          (regIdxA Fl4SpecA64.msg_info_register) i) = _
      rw [hmi, bind_tc_ok]
      exact ut_set_regA _ _ _ _
    · have w : ∀ (s0 : S) (r : Fl4SpecA64.Register) (w : U64) (K : U64), (regIdxA r).val < 37 →
          K.val = 256 + 8 * (regIdxA r).val →
          WritesIn st s0 (L.wr s0 (Endp.regA (L.curW s) (regIdxA r)) w) (· = wa (L.curW s) K) := by
        intro s0 r w K hr hK
        have e : Endp.regA (L.curW s) (regIdxA r) = wa (L.curW s) K := by
          apply UScalar.eq_of_val_eq
          rw [regA_val hta hr, field_val hta (by omega)]
          omega
        rw [e]
        exact writesIn_wr (field_aligned hta (by omega) (by omega))
      have w0 := w s Fl4SpecA64.badge_register 0#u64 256#u64 (regIdxA_lt _)
        (by rw [regIdxA_badge]; simp [layout.reg.BADGE, layout.reg.X0])
      have w1 := w (L.wr s (Endp.regA (L.curW s) (regIdxA Fl4SpecA64.badge_register)) 0#u64)
        Fl4SpecA64.msg_info_register mi 264#u64 (regIdxA_lt _)
        (by rw [regIdxA_msgInfo]; simp [layout.reg.MSG_INFO, layout.reg.X1])
      refine (w0.trans w1).mono fun b h => ?_
      rcases h with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · have hc : ctxUpdA σ (specPtr (L.curW s)) x (emptyUcA x) = setObjA σ (specPtr (L.curW s))
          (.tcb { x with tcbArch := { x.tcbArch with tcbContext := emptyUcA x } }) := rfl
      rw [ct, ← hc]
      unfold Fl4Spec.NonDet.when
      rw [if_pos rfl]
      exact nd_bind_oneA (replyFromKernel_emptyA hk) _

theorem getThreadState_memA {σ σ1 : State Unit} {t : ObjRef} {s0 : ThreadState}
    (h : (s0, σ1) ∈ (getThreadState (Z := Unit) t σ).1) :
    σ1 = σ ∧ ∃ y, σ.kheap t = some (.tcb y) ∧ y.tcbState = s0 := by
  unfold getThreadState threadGet at h
  obtain ⟨x, hx, h2⟩ := mem_bindA.1 h
  change x ∈ (NonDet.assertOpt (getTcb t σ) σ).1 at hx
  cases hg : getTcb t σ with
  | none => rw [hg] at hx; exact absurd hx (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hx
    obtain rfl : x = (tcb, σ) := hx
    have e : (s0, σ1) = (tcb.tcbState, σ) := h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨e2, tcb, getTcb_kheapA hg, e1.symm⟩

/-- **After the spec's epilogue the caller is no longer `Restart`.** -/
theorem epiSpec_notRestartA {calling : Bool} {t : ObjRef} {reply : List Data} {σ2 σ' : State Unit}
    (h : ((), σ') ∈ (epiSpecA calling t reply σ2).1) :
    ∀ y, σ'.kheap t = some (.tcb y) → y.tcbState ≠ .restart := by
  intro y hy
  unfold epiSpecA at h
  obtain ⟨⟨s0, σ1⟩, hx, h2⟩ := mem_bindA.1 h
  obtain ⟨hx1, y0, hy0, hys⟩ := getThreadState_memA hx
  dsimp only at h2
  split at h2
  · obtain ⟨z, hz, h3⟩ := mem_bindA.1 h2
    obtain ⟨y1, hy1, hy1s⟩ := setThreadState_memA h3
    rw [hy1] at hy
    have e := Option.some.inj hy
    obtain rfl : y1 = y := KernelObject.tcb.inj e
    rw [hy1s]; intro hh; cases hh
  · rename_i hne
    have e : σ' = σ1 := congrArg Prod.snd h2
    rw [e, hx1, hy0] at hy
    obtain rfl : y0 = y := KernelObject.tcb.inj (Option.some.inj hy)
    rw [hys]; exact hne

/-- **`invocationA` keeping the current thread at a preemption** (P4 S3b): it carries the proof; `invocationA` is derived. -/
theorem JSyscallA.invocation_curA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (rep calling blocking donate : Bool) (cptr : U64)
    (hFault : blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hScope : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      -- only where the decode succeeds or is preempted; other errors are `hErr`'s
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
          (msgLenA info buf) r1.slot blocking calling donate false buf e Out ∧
        ∀ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
          syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
            calling donate false buf e = ok (r, s', a') → Out σ' →
          ∀ (done : Bool), (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted) →
          ∀ (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
            (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
            (args : List Fl4SpecA64.Data),
            getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) →
            (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ = ({(.ok (sl, c, excaps, buffer), σ)}, False) →
            r1.slot = cslotAddrA sl → CapRelA (capA st s r1.slot) c → ExtraOKA Z.th (L.mem s) e excaps →
            AbsSlotA Z.th sl → BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer →
            getCap (Z := Unit) sl σ = ({(c, σ)}, False) →
            lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False) →
            (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False) →
            getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False) →
            InvSpecA calling blocking donate done mi.miLabel args (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer σ σ')
    (hErr : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄)
    (hP1 : ∀ m', EpiP1A st AR ar hPl.ipa n m' calling) :
    syscall.handle_invocation st ar s a calling blocking donate false cptr ⦃ r =>
      ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
        r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧
        A64RelES3 st AR ar hPl.ipa n Z.Cs e r.2.1 r.2.2 τ m Clock ∧
        (r.1 = .Err error.Exc.Preempted → L.curW r.2.1 = L.curW s) ⦄ := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s) = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  set t := L.curW s with ht
  -- the prefix, both sides
  have ecur : sched.cur_thread st s = ok t := cur_thread_ok s
  obtain ⟨info, einfo, hlab, -, hext, hlen⟩ := spec_existsA (msg_info_specA (L := L) s t)
  set mi := Fl4SpecA64.dataToMessageInfo (x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register) with hmi
  have hmw := (J.ep.at_tcb htZ hk).regView.1
  have gmi : getMessageInfo (Z := Unit) (specPtr t) σ = ({(mi, σ)}, False) := getMessageInfo_eqA hk
  have specHead : ∀ (e : Except Unit Unit) (τ : Fl4SpecA64.State Unit),
      (e, τ) ∈ ((syscall (frontSpecA (specPtr t) (Fl4SpecA64.toBl cptr.bv) mi)
        (fun fault => NonDet.when blocking <| handleFault (specPtr t) fault)
        (decSpecA calling (specPtr t) (Fl4SpecA64.toBl cptr.bv) mi)
        (fun err => NonDet.when calling <| fl4ReplyFromKernelError rep (specPtr t) <| msgFromSyscallError err)
        (finSpecA blocking calling donate (specPtr t))).run σ).1 →
      (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := fun e τ h => by
    have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ = ({(specPtr t, σ)}, False) := by
      rw [← ct]; rfl
    rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA gc)]
    unfold withoutPreemption
    rw [run_bind_okA (run_liftEA gmi)]
    exact h
  -- the buffer
  obtain ⟨buf, ebuf, hbuf0, hbufS⟩ := spec_existsA (lookup_buf_full s σ J.j.1.st hth htZ hk J.bufCover J.bufNative false)
  have eIB : lookupIpcBuffer (Z := Unit) false (specPtr t) σ = ({(ipcBufOfA false x, σ)}, False) :=
    lookupIpcBuffer_eqA hk false
  have hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf (ipcBufOfA false x) := by
    cases ho : ipcBufOfA false x with
    | none => rw [hbuf0.2 ho]; exact bufViewA_none _ _
    | some sb =>
      refine J.ep.bufView (hbufS sb ho) fun h => ?_
      rw [hbuf0.1 h] at ho; cases ho
  -- the capability lookup
  obtain ⟨lr, elr, se, hse, hrel⟩ := spec_existsA
    (lookup_slot_refinesA Z.th s σ J.j.1.st J.j.1.cv t hth cptr)
  unfold syscall.handle_invocation
  rw [ecur, bind_ok, einfo, bind_ok, elr, bind_ok]
  -- a fault of the prefix
  have faultCase : ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      (frontSpecA (specPtr t) (Fl4SpecA64.toBl cptr.bv) mi).run σ = ({(.error f', σ)}, False) →
      (if blocking = true then do
          let (s1, a1) ← faults.handle_fault st ar s a t f
          ok (core.result.Result.Ok (), s1, a1)
        else ok (core.result.Result.Ok (), s, a)) ⦃ r =>
        ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
            (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
          r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧
          A64RelES3 st AR ar hPl.ipa n Z.Cs e r.2.1 r.2.2 τ m Clock ∧
          (r.1 = .Err error.Exc.Preempted → L.curW r.2.1 = t) ⦄ := by
    intro f f' corr run
    have go : ∀ τ, ((), τ) ∈ ((NonDet.when blocking <| handleFault (Z := Unit) (specPtr t) f') σ).1 →
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 := fun τ h => specHead _ _ (syscall_faultA run h)
    by_cases hb : blocking = true
    · rw [if_pos hb]
      refine WP.spec_bind (hFault hb f f' corr) ?_
      rintro ⟨s1, a1⟩ ⟨τ, mem, R⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      refine ⟨.ok (), τ, go τ ?_, rfl, R, fun h => by cases h⟩
      unfold Fl4Spec.NonDet.when
      rw [if_pos hb, ← ct]; exact mem
    · rw [if_neg hb, WP.spec_ok]
      refine ⟨.ok (), σ, go σ ?_, rfl, A64RelS3.ofJ J.toJStage3A (Sched.BodyOKA.ofSame J), fun h => by cases h⟩
      unfold Fl4Spec.NonDet.when
      rw [if_neg hb]; exact Set.mem_singleton _
  cases lr with
  | Err lf =>
    cases se with
    | ok _ => exact hrel.1.elim
    | error lf' =>
      dsimp only
      refine faultCase _ (.capFault (ofBl (Fl4SpecA64.toBl cptr.bv)) false lf') ?_ ?_
      · exact ⟨_, false, lf, lf', rfl, by rw [ofBl_toBlA], hrel.1⟩
      · unfold frontSpecA
        exact run_bind_errorA (lcs_errA _ hse) _
  | Ok r1 =>
    cases se with
    | error _ => exact hrel.1.elim
    | ok v =>
      obtain ⟨sl, rest⟩ := v
      obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
      obtain ⟨c, hcr, hgc⟩ := J.j.1.st.slot_capA hp1 hp
      have lcs := lcs_okA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse hgc
      dsimp only
      rw [capA_eq, bind_ok, ebuf, bind_ok]
      have hn : info.extra_caps.val = unat mi.miExtraCaps := by
        show info.extra_caps.bv.toNat = _; rw [hext, hmw]
      have hn3 : info.extra_caps.val ≤ 3 := by
        show info.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _
      obtain ⟨r2, er2, hx⟩ := spec_existsA
        (lookup_extra_relA J.j.1.st J.j.1.cv hth buf (ipcBufOfA false x) hBV info mi hn hn3)
      rw [er2, bind_ok]
      cases r2 with
      | Err f =>
        obtain ⟨f', hrun, corr⟩ := hx
        dsimp only
        refine faultCase f f' corr ?_
        unfold frontSpecA
        rw [run_bind_okA lcs]
        dsimp only
        rw [run_bind_okA (run_liftEA eIB), run_bind_errorA hrun]
      | Ok e =>
        obtain ⟨excaps, hrun, hok⟩ := hx
        dsimp only
        have elen : (if info.length > msg.N_MSG_REGISTERS then
            if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length
          else ok info.length) = ok (msgLenA info buf) := by
          unfold msgLenA; split <;> (try split) <;> rfl
        rw [elen, bind_ok]
        obtain ⟨⟨r0, s0, a0⟩, edec0, -⟩ := spec_existsA (P0.syscall.decode_invocation.p0 st ar s a info.label
          (msgLenA info buf) r1.slot (capA st s r1.slot) blocking calling donate false buf e L.total hA)
        by_cases hbad : ∃ x, r0 = .Err x ∧ x ≠ error.Exc.Preempted
        · obtain ⟨ex, rfl, hp⟩ := hbad
          rw [edec0, bind_ok]
          simp only [uncurry_apply_pair]
          have E := hErr info buf r1 e ex s0 a0 einfo ebuf elr er2 edec0 hp
          cases ex with
          | Preempted => exact absurd rfl hp
          | Sys e2 =>
            dsimp only at E ⊢
            refine WP.spec_mono E ?_
            rintro r ⟨e1, τ, mem, R'⟩
            exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩
          | Fault f =>
            dsimp only at E ⊢
            refine WP.spec_mono E ?_
            rintro r ⟨e1, τ, mem, R'⟩
            exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩
          | Lookup f =>
            dsimp only at E ⊢
            refine WP.spec_mono E ?_
            rintro r ⟨e1, τ, mem, R'⟩
            exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩
        obtain ⟨Out, hS, hSpec⟩ := hScope info buf r1 e einfo ebuf elr er2 r0 s0 a0 edec0
          (fun x h => by_contra fun hx => hbad ⟨x, h, hx⟩)
        obtain ⟨r, s', a', σ', edec, hOut, hcw, R, hclk⟩ := J.dispatchA (hCnt := hCnt) hA hM hPl hfm hS
        rw [edec, bind_ok]
        simp only [uncurry_apply_pair]
        obtain ⟨args, gargs⟩ : ∃ args, getMrs (Z := Unit) (specPtr t) (ipcBufOfA false x) mi σ = ({(args, σ)}, False) :=
          ⟨_, getMrs_eqA hk _ hBV.al mi⟩
        -- the spec's run of a decoded operation
        have decoded : ∀ done, (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted) →
            ∃ oper σ1, setThreadState (Z := Unit) (specPtr t) .restart σ = ({((), σ1)}, False) ∧
              PerfSpecA blocking calling donate done oper (specPtr t) σ1 σ' ∧ (done = false → PreExitA σ') ∧
              ∀ (e : Except Unit Unit) (τ : Fl4SpecA64.State Unit),
                (e, τ) ∈ ((do
                  let reply ← fl4PerformInvocation (Z := Unit) blocking calling donate oper
                  withoutPreemption <| epiSpecA calling (specPtr t) reply : PMonad Unit Unit).run σ1).1 →
                (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
                  (Fl4SpecA64.toBl cptr.bv)).run σ).1 := by
          intro done hd
          have gmi' : getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) := by rw [ct]; exact gmi
          have gargs' : getMrs (Z := Unit) σ.curThread (ipcBufOfA false x) mi σ = ({(args, σ)}, False) := by
            rw [ct]; exact gargs
          have hcr' : CapRelA (capA st s r1.slot) c := by rw [hsl, ← capAtA_eq]; exact hcr
          have front : (frontSpecA (specPtr t) (Fl4SpecA64.toBl cptr.bv) mi).run σ =
              ({(.ok (sl, c, excaps, ipcBufOfA false x), σ)}, False) := by
            unfold frontSpecA
            rw [run_bind_okA lcs]
            dsimp only
            rw [run_bind_okA (run_liftEA eIB), run_bind_okA hrun]
            rfl
          have front' : (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ =
              ({(.ok (sl, c, excaps, ipcBufOfA false x), σ)}, False) := by rw [ct]; exact front
          obtain ⟨oper, σ1, dec, set1, perf, pre⟩ := hSpec r s' a' σ' edec hOut done hd mi sl c excaps (ipcBufOfA false x)
            args gmi' front' hsl hcr' hok ⟨p, hp1, Or.inl hp⟩ hBV hgc (by rw [ct]; exact eIB) (by rw [ct]; exact hrun) gargs'
          rw [ct] at set1 perf
          refine ⟨oper, σ1, set1, perf, pre, fun e τ h => specHead e τ ?_⟩
          have decRun : (.ok oper, σ) ∈ ((decSpecA calling (specPtr t) (Fl4SpecA64.toBl cptr.bv) mi
              (sl, c, excaps, ipcBufOfA false x)).run σ).1 := by
            unfold decSpecA
            dsimp only
            rw [run_bind_okA (run_liftEA gargs)]; exact dec
          refine syscall_memA front decRun ?_
          unfold finSpecA withoutPreemption
          rw [ExceptT.run_bind]
          have m1 : ((), σ1) ∈ (setThreadState (Z := Unit) (specPtr t) .restart σ).1 :=
            (congrArg (fun p : Set (Unit × Fl4SpecA64.State Unit) × Prop => ((), σ1) ∈ p.1) set1).mpr
              (Set.mem_singleton _)
          exact mem_bindA.2 ⟨(.ok (), σ1), liftE_memA m1, h⟩
        have curt : sched.cur_thread st s = ok t := ecur
        cases r with
        | Ok u =>
          cases u
          replace R : A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m := R
          obtain ⟨oper, σ1, -, perfs, -, whole⟩ := decoded true (Or.inl ⟨rfl, rfl⟩)
          unfold PerfSpecA at perfs
          rw [if_pos rfl] at perfs
          obtain ⟨reply, hcase⟩ := perfs
          obtain ⟨m', hg, R'⟩ := id R
          obtain ⟨Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', hCs, J', B⟩ := id R'
          have htZ' : t ∈ Z'.T := by
            have h := J'.sr.curT
            rw [hcw] at h; exact h
          have ct' : σ'.curThread = specPtr t := by
            have h := J'.j.1.sch.curThread
            rw [hcw] at h; exact h
          obtain ⟨y, hy, -⟩ := J'.ep.tcb t htZ'
          have code := (J'.ep.at_tcb htZ' hy).st
          dsimp only
          rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s' t), bind_ok]
          have getSt : getThreadState (Z := Unit) (specPtr t) σ' = ({(y.tcbState, σ')}, False) :=
            threadGet_eqA Tcb.tcbState hy
          have finish : ∀ σ0 τ, (.ok reply, σ0) ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate
              oper).run σ1).1 → ((), τ) ∈ (epiSpecA calling (specPtr t) reply σ0).1 →
              (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
                (Fl4SpecA64.toBl cptr.bv)).run σ).1 := fun σ0 τ perf h => by
            refine whole _ _ ?_
            rw [ExceptT.run_bind]
            exact mem_bindA.2 ⟨(.ok reply, σ0), perf, liftE_memA h⟩
          by_cases hR : L.mem s' (stA t) = sched.TS_RESTART
          · rw [if_pos hR]
            have yr : y.tcbState = .restart := by
              rw [hR, ts_vals.2.1] at code
              cases e : y.tcbState <;> rw [e] at code <;> first | rfl | (simp [Notif.tsCode] at code)
            obtain ⟨perf, empty⟩ : (.ok reply, σ') ∈ ((fl4PerformInvocation (Z := Unit) blocking calling donate
                oper).run σ1).1 ∧ ∀ y, σ'.kheap (specPtr t) = some (.tcb y) → y.tcbState = .restart → reply = [] := by
              rcases hcase with h | ⟨σ2, -, hep⟩
              · exact h
              · exact absurd yr (epiSpec_notRestartA hep y hy)
            have er := empty y hy yr
            obtain ⟨s2, τ, e2, eRun, mem, R2⟩ := A64RelS3fx.epilogueA R' calling (hP1 m') (ct' ▸ hy) yr
            rw [hcw] at e2 eRun R2
            unfold epiRegsA at e2
            rw [show (if calling = true then msg.reply_success_empty st s' t else ok s') = ok s2 from e2, bind_ok,
              eRun, bind_ok, WP.spec_ok]
            refine ⟨.ok (), τ, finish σ' τ perf ?_, rfl, R2.toS3 hg, fun h => by cases h⟩
            unfold epiSpecA
            rw [nd_bind_oneA getSt, yr, er]
            rw [ct'] at mem
            exact mem
          · rw [if_neg hR, WP.spec_ok]
            have yr : y.tcbState ≠ .restart := fun h => by
              rw [h] at code
              exact hR (UScalar.eq_of_val_eq (by rw [code, ts_vals.2.1]; rfl))
            refine ⟨.ok (), σ', ?_, rfl, R, fun h => by cases h⟩
            rcases hcase with ⟨perf, -⟩ | ⟨σ2, perf2, hep⟩
            · refine finish σ' σ' perf ?_
              unfold epiSpecA
              rw [nd_bind_oneA getSt]
              cases e : y.tcbState <;> first | exact absurd e yr | exact Set.mem_singleton _
            · exact finish σ2 σ' perf2 hep
        | Err ex =>
          by_cases hp : ex = error.Exc.Preempted
          · subst hp
            obtain ⟨oper, σ1, -, perf, pre, whole⟩ := decoded false (Or.inr ⟨rfl, rfl⟩)
            unfold PerfSpecA at perf
            rw [if_neg Bool.false_ne_true] at perf
            dsimp only
            rw [WP.spec_ok]
            refine ⟨.error (), σ', whole _ _ ?_, rfl, ⟨R, pre rfl, hclk rfl⟩, fun _ => hcw⟩
            rw [ExceptT.run_bind]
            exact mem_bindA.2 ⟨(.error (), σ'), perf, Set.mem_singleton _⟩
          · have E := hErr info buf r1 e ex s' a' einfo ebuf elr er2 edec hp
            cases ex with
            | Preempted => exact absurd rfl hp
            | Sys e2 =>
              dsimp only at E ⊢
              refine WP.spec_mono E ?_
              rintro r ⟨e1, τ, mem, R'⟩
              exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩
            | Fault f =>
              dsimp only at E ⊢
              refine WP.spec_mono E ?_
              rintro r ⟨e1, τ, mem, R'⟩
              exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩
            | Lookup f =>
              dsimp only at E ⊢
              refine WP.spec_mono E ?_
              rintro r ⟨e1, τ, mem, R'⟩
              exact ⟨.ok (), τ, mem, e1, R', fun h => by rw [e1] at h; cases h⟩

/-- **`handle_invocation` at the record** (module docstring). -/
theorem JSyscallA.invocationA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (rep calling blocking donate : Bool) (cptr : U64)
    (hFault : blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hScope : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      -- only where the decode succeeds or is preempted; other errors are `hErr`'s
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
          (msgLenA info buf) r1.slot blocking calling donate false buf e Out ∧
        ∀ (r : core.result.Result Unit error.Exc) (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit),
          syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
            calling donate false buf e = ok (r, s', a') → Out σ' →
          ∀ (done : Bool), (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted) →
          ∀ (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
            (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef)
            (args : List Fl4SpecA64.Data),
            getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) →
            (frontSpecA σ.curThread (Fl4SpecA64.toBl cptr.bv) mi).run σ = ({(.ok (sl, c, excaps, buffer), σ)}, False) →
            r1.slot = cslotAddrA sl → CapRelA (capA st s r1.slot) c → ExtraOKA Z.th (L.mem s) e excaps →
            AbsSlotA Z.th sl → BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer →
            getCap (Z := Unit) sl σ = ({(c, σ)}, False) →
            lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False) →
            (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False) →
            getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False) →
            InvSpecA calling blocking donate done mi.miLabel args (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer σ σ')
    (hErr : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄)
    (hP1 : ∀ m', EpiP1A st AR ar hPl.ipa n m' calling) :
    syscall.handle_invocation st ar s a calling blocking donate false cptr ⦃ r =>
      ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧
        r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧
        A64RelES3 st AR ar hPl.ipa n Z.Cs e r.2.1 r.2.2 τ m Clock ⦄ :=
  WP.spec_mono (J.invocation_curA (hCnt := hCnt) hA hM hPl hfm rep calling blocking donate cptr hFault hScope hErr hP1)
    fun _ ⟨e, τ, mem, h1, h2, _⟩ => ⟨e, τ, mem, h1, h2⟩

/-- **Send, NBSend and Call** (module docstring): `dispatch_syscall` with `after_invocation`, from the invocation
wrapper's outcome, whose relation `InvRel e` depends on the spec outcome (`A64RelES3`: `A64RelPS3` after a preemption);
`hPre` runs from `InvRel (.error ())`. -/
theorem sendBody_of_invocationA {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
    {InvRel : Except Unit Unit → S → A → Fl4SpecA64.State Unit → Prop} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {rep : Bool}
    {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) {t : U64} {x : Fl4SpecA64.Tcb}
    (hct : sched.cur_thread st s = ok t) (hcur : σ.curThread = specPtr t) (hk : σ.kheap (specPtr t) = some (.tcb x))
    (cap : x.tcbArch.tcbContext.userRegs cap_register = (L.mem s (regWA t layout.reg.CAP)).bv)
    (reply : x.tcbArch.tcbContext.userRegs replyRegister = (L.mem s (regWA t layout.reg.REPLY)).bv)
    (dest : x.tcbArch.tcbContext.userRegs nbsendRecvDest = (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)).bv)
    (inv : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA t layout.reg.CAP)) (L.mem s (regWA t layout.reg.REPLY))
        (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA t layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA t layout.reg.CAP)) ⦃ r =>
        ∃ e τ, (e, τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
            (Fl4SpecA64.toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ).1 ∧
          r.1 = (match e with | .ok _ => .Ok () | .error _ => .Err error.Exc.Preempted) ∧ InvRel e r.2.1 r.2.2 τ ⦄)
    (hPre : ∀ calling blocking donate s' a' τ,
      DispatchInvokeAtA (L.mem s (regWA t layout.reg.CAP)) (L.mem s (regWA t layout.reg.REPLY))
        (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA t layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA t layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') → InvRel (.error ()) s' a' τ →
      syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (InvRel (.ok ())) (fl4PreemptionPath pending) τ r.2 ⦄) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (InvRel (.ok ())) (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ := by
  have same : ∀ calling blocking donate first (cptr : U64),
      DispatchInvokeAtA (L.mem s (regWA t layout.reg.CAP)) (L.mem s (regWA t layout.reg.REPLY))
        (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)) call calling blocking donate first cptr →
      first = false ∧ cptr = L.mem s (regWA t layout.reg.CAP) := by
    intro calling blocking donate first cptr h
    rcases hc with rfl | rfl | rfl <;> cases h <;> exact ⟨rfl, rfl⟩
  refine dispatchSyscall_refinesA (InvRel := InvRel) call hct ?_ hcur hk cap reply dest
  refine { inv := ?_, done := ?_, preempt := ?_, combined := ?_, recv := ?_, yield := ?_ }
  · intro calling blocking donate first cptr h
    obtain ⟨rfl, rfl⟩ := same _ _ _ _ _ h
    exact inv _ _ _ h
  · intro calling blocking donate first cptr s' a' τ _ _ _ _ R; exact R
  · intro calling blocking donate first cptr s' a' τ h e _ R
    obtain ⟨rfl, rfl⟩ := same _ _ _ _ _ h
    exact hPre _ _ _ s' a' τ h e R
  · intro cptr rr s' a' τ h _ _ _ _
    exact absurd (same _ _ _ _ _ h).1 (by simp)
  · intro b rr h
    rcases hc with rfl | rfl | rfl <;> cases h
  · intro h
    rcases hc with rfl | rfl | rfl <;> cases h

end

end

end Fl4ProofsA64.P3
