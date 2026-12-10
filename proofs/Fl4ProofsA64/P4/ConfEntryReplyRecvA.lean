/-
P4 (DESIGN.md §9), confidentiality **W15-S1, AArch64: `ReplyRecv` at the pair** (`ConfEntryReplyRecvA`; prefix `cerr_`; over `ConfEntryRecvA`, P3's `A64WitRcCombA`).

`ReplyRecv` at the receive witness `witSAc cFail`: the REPLY register `x6` is `8192` as well as the CAP register, so the CSpace walk of the
REPLY cptr fails with `GuardMismatch`. The first half (`fl4HandleInvocationR rep false false true true`) is a no-op: `syscall`'s fault handler is
`NonDet.when blocking` with `blocking = false`, so the unique outcome is `(.ok (), s)`. The second half is `handle_recv true true`, the cap-fault arm
with a `Null` fault handler (`cerc_handleRecv` of `ConfEntryRecvA`), whose body outcome is the receive family's `cefcB`.
* `cerr_first`: the first half from any state whose current thread has a `CNode` root with a guard that misses the REPLY word: one outcome, the state itself
  (any extension `Z`); `cerr_body`: the whole entry body, `cefcB`, so `cerc_detEmb` / `cerc_hEV` apply unchanged.
* `witPair_replyRecv_closed`: P3's `wit_comb_top` at both Rust stores `witSc cFail … mt` / `mt'`, `conf2_spec`, `DetEmb` and `hEV`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module; nothing in the existing files is edited.
-/
import Fl4ProofsA64.P4.ConfEntryRecvA
import Fl4ProofsA64.P3.A64WitRcCombA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cerr_replyReg : (witTcbA cFail).tcbArch.tcbContext.userRegs replyRegister = 8192 := by
  first | rfl | simp [witTcbA, witRegs, replyRegister, WitMsg.fail, cFail]

/-- The REPLY-register read. -/
theorem cerr_getCapReg {t : State Z} {T : Tcb} (hk : t.kheap t.curThread = some (.tcb T))
    (hreg : T.tcbArch.tcbContext.userRegs replyRegister = 8192) :
    Outs (getCapReg replyRegister : SMonad Z CapRef) t {(toBl (8192 : BitVec 64), t)} := by
  have e := asUser_getRegister_eqAD (σ := t) hk replyRegister
  rw [hreg] at e
  unfold getCapReg NonDet.liftM
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) t) ?_
  refine Outs.bind1 (a := (8192 : BitVec 64)) (s' := t) (fun x => by rw [e]) ?_
  exact Outs.pure' _ _

theorem cerr_lookup_fail {t : State Z} {th : ObjRef} {T : Tcb} {o : ObjRef} (hk : t.kheap th = some (.tcb T))
    (hc : T.tcbCtable = .cnodeCap o 13 (bitsOfA 0 51)) :
    Outs (ExceptT.run (lookupCapAndSlot th (toBl (8192 : BitVec 64)) : LFMonad Z (Cap × CslotPtr))) t
      {(.error (.guardMismatch (toBl (8192 : BitVec 64)).length (bitsOfA 0 51)), t)} := by
  have hg : getTcb (Z := Z) th t = some T := by simp [getTcb, readObject, hk]
  unfold lookupCapAndSlot lookupSlotForThread
  refine outsE_bind_err (outsE_bind_ok (outsE_lift (Outs.getsThe' t hg)) ?_)
  show Outs (ExceptT.run (resolveAddressBits (T.tcbCtable, toBl (8192 : BitVec 64)))) t _
  rw [hc]
  exact cerc_resolve_fail o t

/-- **The first half of `ReplyRecv`** (`handle_invocation` with a failing REPLY lookup, `blocking = false`): a no-op, any extension `Z`. -/
theorem cerr_first {t : State Z} {T : Tcb} {o : ObjRef} (hk : t.kheap t.curThread = some (.tcb T))
    (hc : T.tcbCtable = .cnodeCap o 13 (bitsOfA 0 51)) (rep : Bool) :
    Outs (ExceptT.run (fl4HandleInvocationR rep false false true true (toBl (8192 : BitVec 64)) : PMonad Z Unit)) t {(.ok (), t)} := by
  have hmi : Outs (getMessageInfo t.curThread : SMonad Z MessageInfo) t
      {(dataToMessageInfo (T.tcbArch.tcbContext.userRegs msg_info_register), t)} := by
    have e := asUser_getRegister_eqAD (σ := t) hk msg_info_register
    unfold getMessageInfo
    refine Outs.bind1 (a := T.tcbArch.tcbContext.userRegs msg_info_register) (s' := t) (fun x => by rw [e]) ?_
    exact Outs.pure' _ _
  have hlk := cerr_lookup_fail hk hc
  have hcf := outsE_handleE_err (h := NonDetE.throwError ∘ Fault.capFault (ofBl (toBl (8192 : BitVec 64))) false) hlk (outsE_throw _ _)
  unfold fl4HandleInvocationR
  refine outsE_bind_ok (outsE_lift (Outs.gets' (fun s : State Z => s.curThread) t)) ?_
  refine outsE_bind_ok (outsE_lift hmi) ?_
  unfold syscall
  refine outsE_bind_ok (outsE_lift (outsE_bind_err (m := capFaultOnFailure _ _ _) hcf)) ?_
  exact outsE_lift (Outs.when_false (by simp) _)

end

/-! ### The entry body -/

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

/-- **The entry body of `ReplyRecv` at the pair's states**: one outcome, `cefcB`. -/
theorem cerr_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState) (rep : Bool) :
    Outs (cercBd (Z := Z) rep .sysReplyRecv) s {((), cefcB (witTcbA cFail) s)} := by
  obtain ⟨-, hkh, -⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have hct0 : s.curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hct : (tsS s).curThread = specPtr (bwv RTb) := hct0
  have hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA cFail)) := by
    have := congrArg AbstractState.kheap hW
    rw [show s.kheap = (witSAc cFail wNow m sl uw).kheap from this]
    exact cerc_rt m
  have hk' : (tsS s).kheap (tsS s).curThread = some (.tcb (witTcbA cFail)) := by rw [hct, hkh]; exact cerc_rt m
  have hact : (tsS s).schedulerAction = .resumeCurThread := (congrArg AbstractState.schedulerAction hW).trans rfl
  have hev : Outs (ExceptT.run (fl4HandleEvent rep (.syscallEvent .sysReplyRecv) : PMonad Z Unit)) s
      {(.ok (), cefcB (witTcbA cFail) s)} := by
    unfold fl4HandleEvent
    refine outsE_bind_ok (outsE_lift (cerc_ok O hsl hW)) ?_
    unfold NonDetE.whenE
    rw [if_pos rfl]
    unfold fl4HandleSyscall fl4HandleSyscallWith
    dsimp only
    refine outsE_bind_ok (outsE_lift (cerr_getCapReg hk' cerr_replyReg)) ?_
    refine outsE_bind_ok (cerr_first hk' cerc_ctable rep) ?_
    exact outsE_lift (cerc_handleRecv hk' cerc_hc3 cerc_ctable cerc_capReg hact true true)
  unfold cercBd
  refine Outs.bind1 (Outs.gets' _ s) ?_
  refine Outs.bind1 (cerc_ip_id (t := s.curThread) (by rw [hct0]; exact hk)) ?_
  refine Outs.bind1 (outsE_handleE_ok hev) ?_
  exact Outs.pure' _ _

end

/-! ### The closed pair -/

section
variable {sl : U64} {uw : U64 → U64}

/-- **The closed Rust-level two-run non-interference theorem of `ReplyRecv`** (REPLY and CAP cptrs both failing; first half a no-op, receive half the
cap-fault arm, no handler): P3's `wit_comb_top` at both Rust stores `witSc cFail … mt` / `mt'`, `conf2_spec` at the policy `aagW` and label `mid`, `DetEmb`
(`cerc_detEmb`) and `hEV` (`cerc_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. -/
theorem witPair_replyRecv_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysReplyRecv) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysReplyRecv)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysReplyRecv)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysReplyRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysReplyRecv)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysReplyRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysReplyRecv)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  refine ⟨cerc_rust_ne h, cerc_refined _, cerc_refined _, cerc_reads, cerc_affects, ?_⟩
  obtain ⟨-, H₁⟩ := wit_comb_top (r := r) (mt := mt) (uw := uw) O hsl hr a ha number rep hnum
  obtain ⟨-, H₂⟩ := wit_comb_top (r := r) (mt := mt') (uw := uw) O hsl hr a' ha' number rep hnum
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z),
      s.toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState →
      Outs (cercBd (Z := Z) rep .sysReplyRecv) s {((), cefcB (witTcbA cFail) s)} := fun s hW => cerr_body O hsl hW rep
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysReplyRecv) (hb (m := mt)) _)
    (cerc_detEmb O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysReplyRecv) (hb (m := mt')) _)
    (cerc_hEV O (Bd := fun {Z : Type} [StateExt Z] => cercBd (Z := Z) rep .sysReplyRecv) (hb (m := mt)) (hb (m := mt')) aagW Lb3.mid
      cerc_reads cerc_affects _ _)

end

end

end Fl4ProofsA64.P4
