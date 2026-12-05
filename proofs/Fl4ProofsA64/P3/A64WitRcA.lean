/-
P3 (aarch64, A64-P3 non-vacuity witness, line witrc, part 1): **the receive witness state and its scope.**

At `witSc c0` with `c0 = 8192` the CAP register names a cptr whose CSpace walk fails (the root CNode cap has a 51-bit zero
guard, `8192 = 2^13` has a bit in the guard window: `GuardMismatch`), and the root thread has no fault handler. So every
receive call (`Recv`, `NBRecv`, `Wait`, `NBWait`) takes the **cap-fault arm** (`RecvScopeA.capFaultNull`): the cap fault
goes to the `Null` handler and the thread becomes `Inactive`.

**Arm exercised**: `capFaultNull` only. The blocking, polling and notification arms are not instantiated: `w1` has no
endpoint or notification object (the root CNode holds TCB / CNode / VSpace / IRQ / ASID / frame / untyped caps), and
adding one needs a new object, a cap and an extended `JSyscallA` record. The gate here is joint satisfiability of every
premise of `kernelEntryRecv_recGA`; the arm is the cheapest member of `RecvScopeA`.

* `wit_lookupCap_fail`: `cspace.lookup_cap` of the CAP word fails with `GuardMismatch 0 64 51`;
* `wit_recvScope`: `RecvScopeA` at the post-budget state, for every `(blocking, canReply)`;
* `JSyscallA.recvCapFault_vmA`, `wit_recvNoVm`: every outcome of the cap-fault receive creates no `runningVM` thread
  (`hNat`);
* `RecvEntryHyps` (the exact binder list of `kernelEntryRecv_recGA`), `wit_recv_top`, `wit_recv_nonvacuous`.

Named premises: `OpaqueWA` [P], the witness parameters (`sl >= MIN_BUDGET`, `hr`). New module.
-/
import Fl4ProofsA64.P3.A64Wit2TopA
import Fl4ProofsA64.P3.Stage3SysRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

/-- **The CAP register word of the receive witness**: a cptr outside the root CNode's 13-bit window. -/
abbrev cFail : WitMsg := WitMsg.fail

variable {r now mt sl : U64} {uw : U64 → U64} {c0 : WitMsg}

local notation "wa" => core.num.U64.wrapping_add
local notation "S3" => witSc c0 r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-- A root TCB slot is not changed. -/
theorem capS3_ts {i : U64} (hi : i.val < 7) : capA bst S3 (slotIdx RT i) = capA bst S1 (slotIdx RT i) := by
  have v : (slotIdx RT i).val = RTb + 32 * i.val := by
    have e : slotIdx RT i = ts i := rfl
    rw [e, ts_val (by omega)]
    omega
  have h8 : (wa (slotIdx RT i) 8#u64).val = RTb + 32 * i.val + 8 := by
    rw [wa_valm, v]; simp; omega
  have e1 : bL.mem S3 (slotIdx RT i) = bL.mem S1 (slotIdx RT i) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have e2 : bL.mem S3 (wa (slotIdx RT i) 8#u64) = bL.mem S1 (wa (slotIdx RT i) 8#u64) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold capA
  rw [e1, e2]

theorem tcbSlot_okc (i : U64) (hi : i.val < 7) : obj.Tcb.slot RT i = ok (slotIdx RT i) := by
  have z : layout.cte.SIZE = 32#u64 := by simp [layout.cte.SIZE]
  unfold obj.Tcb.slot slotIdx
  simp only [lift, bind_ok, z]

/-- **The CSpace walk of the root CNode fails on `8192`**: its 13 index bits are fine, the guard window is not zero. -/
theorem wit_resolve_fail :
    cspace.resolve_address_bits bst S3 RC 8192#u64 64#u64 =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) := by
  have body : cspace.resolve_address_bits_loop.body bst S3 8192#u64 RC 64#u64 65#u64 =
      ok (ControlFlow.done (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64))) := by
    have l : core.num.U64.wrapping_add 13#u64 51#u64 = 64#u64 := by rfl
    have f : (65#u64 : U64) - 1#u64 = ok 64#u64 := by rfl
    have sh : (core.num.U64.wrapping_sub 64#u64 51#u64) &&& 63#u64 = 13#u64 := by rfl
    have c13 : (8192#u64 : U64) >>> (13#u64 : U64) = ok 1#u64 := by rfl
    have m51 : cspace.mask 51#u64 = ok 2251799813685247#u64 := by
      have a : (51#u64 : U64) &&& 63#u64 = 51#u64 := by rfl
      have b : (1#u64 : U64) <<< (51#u64 : U64) = ok 2251799813685248#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have g : (1#u64 : U64) &&& 2251799813685247#u64 = 1#u64 := by rfl
    unfold cspace.resolve_address_bits_loop.body
    simp only [lift, bind_ok, l, f, sh, c13, m51, g]
    simp
  unfold cspace.resolve_address_bits
  rw [rabLoop_unfold, body, bind_ok]

theorem wit_lookupSlot_fail :
    cspace.lookup_slot bst S3 RT 8192#u64 =
      ok (.Err (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64)) := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have c : capA bst S3 (slotIdx RT 0#u64) = RC := by
    rw [capS3_ts (by simp), cap_rt lay1 (by simp)]
    simp
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot
  rw [ct, tcbSlot_okc 0#u64 (by simp), bind_ok, capA_eq, c, bind_ok, w]
  exact wit_resolve_fail

/-- **The CAP word of the receive witness fails to look up.** -/
theorem wit_lookupCap_fail (h0 : c0 = cFail) :
    cspace.lookup_cap bst S3 (bL.curW S3) (bL.mem S3 (regWA (bL.curW S3) layout.reg.CAP)) =
      ok (.Err (.Lookup (error.LookupFault.GuardMismatch 0#u64 64#u64 51#u64))) := by
  have cp : bL.mem S3 (regWA (bL.curW S3) layout.reg.CAP) = 8192#u64 := by
    rw [curW2]
    have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
    rw [e, wit_regWord (c0 := c0) 0#u64 (by simp)]
    simp [witRtW, h0, WitMsg.fail]
  rw [cp, curW2]
  unfold cspace.lookup_cap
  rw [wit_lookupSlot_fail]
  simp only [bind_ok]


/-! ## The scope: the cap-fault arm -/

/-- The same record as `WitJ`, at `witSc c0`. -/
abbrev RcJ (Z : XSetsA) (c0 : WitMsg) (r now mt sl : U64) (uw : U64 → U64) (ab : WA) (τ : Fl4SpecA64.State Unit) : Prop :=
  WitJ Z c0 r now mt sl uw (witSc c0 r now mt sl uw) ab τ

/-- **`RecvScopeA` at the post-budget state of the receive witness**, for every `(blocking, canReply)`. -/
theorem wit_recvScope {Z : XSetsA} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : RcJ Z cFail r wNow mt sl uw ab τ) (blocking canReply : Bool) :
    RecvScopeA bst (w1OS KB IB 1) ∅ ∅ ∅ Z.T (witSc cFail r wNow mt sl uw) τ blocking canReply :=
  .capFaultNull (wit_lookupCap_fail (c0 := cFail) rfl) wit_faultCap (wit_faultHandler_null Jr)

/-! ## The outcomes of the cap-fault receive -/

theorem recvLookupFaultW {m : LFMonad Unit Cap} {σ : State Unit} {e : LookupFailure}
    (h : m.run σ = ({(.error e, σ)}, False)) (p : Word) :
    (capFaultOnFailure p true m).run σ = ({(.error (.capFault p true e), σ)}, False) := by
  unfold capFaultOnFailure
  rw [run_handleE_errA h]
  rfl

/-- **The spec's `handle_fault` with no handler has one outcome.** -/
theorem handleFault_null_eqW {σ : State Unit} {t : ObjRef} {x : Tcb} {f : Fault} (hk : σ.kheap t = some (.tcb x))
    (hc : getCap (Z := Unit) (getTcbFaultHandlerPtr t) σ = ({(.nullCap, σ)}, False)) :
    handleFault (Z := Unit) t f σ =
      ({((), stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t)}, False) := by
  unfold handleFault
  rw [nd_pure_bindSc, nd_bind_oneSc hc, nd_bind_oneSc (threadGet_eq _ hk)]
  simp only [sendFaultIpc]
  rw [nd_pure_bindSc]
  unfold NonDet.unless
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold handleNoFault
  rw [nd_bind_oneSc (setThreadState_eq _ hk)]
  rfl

theorem stsAct_inactive_vm {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    VmKA σ (stsAct (updK σ t (.tcb { x with tcbState := .inactive })) t) := by
  intro p y hy v
  rw [stsAct_kheap, updK_kheap] at hy
  by_cases e : p = t
  · subst e
    rw [Function.update_self] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    cases v
  · rw [Function.update_of_ne e] at hy
    exact ⟨y, hy, v⟩

section generic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **Every outcome of a receive with a failing lookup and no fault handler creates no `runningVM` thread.** -/
theorem JSyscallA.recvCapFault_vmA (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {blocking canReply : Bool} {lf : error.LookupFault}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Err (.Lookup lf)))
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    ∀ τ', ((), τ') ∈ (handleRecv (Z := Unit) blocking canReply σ).1 → VmKA σ τ' := by
  intro τ' hτ
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  set cp := L.mem s (regWA t layout.reg.CAP) with hcp
  have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ J.j.1.st J.j.1.cv t hthT cp) hcap
  obtain ⟨e, he, hrel⟩ := l
  cases e with
  | ok _ => exact hrel.elim
  | error fault =>
    have capReg : cp.bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [hcp, ← r.regs cap_register, regIdxA_capA]; rfl
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl cp.bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead] at hτ
    obtain ⟨⟨v, σ1⟩, hv, hτ⟩ := mem_bindA.1 hτ
    simp only [ofBl_toBlA] at hv
    rw [run_bind_errorA (recvLookupFaultW he cp.bv)] at hv
    obtain ⟨hv1, hv2⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hv)
    subst hv1
    rw [hv2] at hτ
    rw [ct] at hgc
    have hτ2 : ((), τ') ∈ (handleFault (Z := Unit) (specPtr t) (.capFault cp.bv true fault) σ).1 := hτ
    rw [handleFault_null_eqW hkt hgc] at hτ2
    obtain ⟨-, hτ3⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hτ2)
    subst hτ3
    exact stsAct_inactive_vm hkt

end generic


/-- No thread of `witSAc c0` runs a guest. -/
theorem wit_noVmC {c0 : WitMsg} {now mt sl : U64} {uw : U64 → U64} : NoVmA (witSAc c0 now mt sl uw) := by
  intro p x hp v
  change Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA c0))) p = some (.tcb x) at hp
  by_cases c : p = specPtr (bwv RTb)
  · subst c
    rw [Function.update_self] at hp
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hp)
    cases v
  rw [Function.update_of_ne c] at hp
  unfold w1KA bootKA at hp
  split_ifs at hp <;> cases hp <;> cases v

set_option maxHeartbeats 4000000 in
/-- **No thread runs a guest after any outcome of the witness's receive calls.** -/
theorem wit_recvNoVm (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) {τf : Fl4SpecA64.State Unit}
    (h : ((), τf) ∈ (kOpA (.syscall number rep call) (witSAc cFail wNow mt sl uw)).1) : NoVmA τf := by
  have I := wit_entryIn O (c0 := cFail) (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witSc cFail r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSAc cFail wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  have nvτ : NoVmA τ := wit_noVmC.of_vm (budgetOk_vm (by rw [e1']; exact Set.mem_singleton _))
  have hcap := wit_lookupCap_fail (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) rfl
  have rv : ∀ b c τ', ((), τ') ∈ (handleRecv (Z := Unit) b c τ).1 → VmKA τ τ' := fun b c =>
    JSyscallA.recvCapFault_vmA Wit2.ar1_plat Jr (blocking := b) (canReply := c) hcap (wit_faultHandler_null Jr)
  have body : ∀ y, y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run
      (witSAc cFail wNow mt sl uw)).1 → y.1 = .ok () ∧ VmKA τ y.2 := fun y hy => by
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA e1'] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall] at hy
    rcases hc with rfl | rfl | rfl | rfl <;> simp only [fl4HandleSyscallWith, withoutPreemption] at hy <;>
      (unfold NonDetE.liftE at hy; rw [ExceptT.run_lift] at hy
       obtain ⟨y', hy', hx⟩ := mem_bindA.1 hy
       obtain rfl := mem_pureA hx
       exact ⟨rfl, rv _ _ y'.2 hy'⟩)
  unfold kOpA at h
  dsimp only at h
  rw [nd_gets_bindSc, nd_bind_oneSc (wit_pc (c0 := cFail))] at h
  obtain ⟨⟨v, σ1⟩, hv, h⟩ := mem_bindA.1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pureA h)
  unfold Fl4Spec.NonDetE.handleE at hv
  rw [ExceptT.run_mk] at hv
  obtain ⟨y, hy, hv⟩ := mem_bindA.1 hv
  obtain ⟨ey, ky⟩ := body y hy
  rw [ey] at hv
  obtain ⟨-, es⟩ := Prod.mk.inj (mem_pureA hv)
  subst es
  exact nvτ.of_vm ky


/-- **`kRuns` of the receive witness**: the syscall number is in range and the entry's `FAULT_IP` write finds the
`TRAP_SYSCALLS` flag clear. -/
theorem wit_kRunsR {r mt sl : U64} {uw : U64 → U64} (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) :
    kRuns bst (witSc cFail r wNow mt sl uw) (.syscall number rep call) := by
  have rng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    subst hnum
    rcases hc with rfl | rfl | rfl | rfl <;> simp only [syscallNumberA] <;>
      first | decide | scalar_tac | (constructor <;> simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
        fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait]
        <;> decide)
  have ct : sched.cur_thread bst (witSc cFail r wNow mt sl uw) = ok (bwv RTb) := by rw [cur_thread_ok, curW2]
  have hset : obj.Tcb.set_reg bst (bwv RTb) (witSc cFail r wNow mt sl uw) layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      ok (bL.wr (witSc cFail r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64)) := by
    obtain ⟨q, hq, e⟩ := spec_existsA (obj.Tcb.set_reg.spec (st := bst) (witSc cFail r wNow mt sl uw) (bwv RTb)
      layout.reg.FAULT_IP (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw)
        (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64))
    rw [hq, e]
  have fid : bL.wr (witSc cFail r wNow mt sl uw) (Endp.regA (bwv RTb) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (witSc cFail r wNow mt sl uw) (regWA (bwv RTb) layout.reg.NEXT_IP)) 4#u64) =
      witSc cFail r wNow mt sl uw := by
    have := wit_faultIP_id (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rwa [curW2] at this
  have hf : bL.mem (witSc cFail r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
    have v : (core.num.U64.wrapping_add (bwv RTb) 3456#u64).val = (bwv RTb).val + 3456 := by
      rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
    have := wit_rtWords (c0 := cFail) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 3456 (by norm_num)
      (by norm_num) v
    rw [this]; simp [witRtW, rtW]
  refine ⟨rng.1, rng.2, bwv RTb, _, witSc cFail r wNow mt sl uw, 0#u64, ct, tcb_reg_eqA _ _ _,
    hset.trans (by rw [fid]), ?_, ?_⟩
  · rw [flags_ok, hf]
  · first | simp | (apply UScalar.eq_of_val_eq; simp)

end

end Fl4ProofsA64.P3.Wit

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The premises of `kernelEntryRecv_recGA`** (exact binder list; module docstring of `P3/A64WitRcA`). -/
structure RecvEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (number : I64) (rep : Bool) (call : Syscall) : Type where
  hPl : ArchPlat ar
  Env : FaultEnvA st ar Z
  hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME
  hag : fl4MinBudget = MIN_BUDGET
  hconv : Fl4TicksToUsLegacyAgree
  v2 : config_ARM_GIC_V3 = false
  arch : ArchSwFA st ar
  P : FinPlatA ar AR'
  hnum : number = syscallNumberA call
  hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait
  run : kRuns st s (.syscall number rep call)
  I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hScope : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) sb ab τ (τPC : State Unit),
      fl4SyscallFaultIP (Z := Unit) σ.curThread σ = ({((), τPC)}, False) →
      syscall.budget_ok st ar (L.wr s (Endp.regA (L.curW s) layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (L.mem s (regWA (L.curW s) layout.reg.NEXT_IP)) 4#u64)) a = ok (true, sb, ab) →
      fl4BudgetOk (Z := Unit) τPC = ({(true, τ)}, False) →
      JSyscallA st AR' { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sb ab τ m → CounterStepA τ →
      ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
        RecvScopeA st OS N E Rp Z.T sb τ blocking canReply
  hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view
  hNat : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep call) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep call) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState} {Clock : A → MachineState → Prop} {s : S} {a : A} {σ : State Unit}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView} {number : I64} {rep : Bool} {call : Syscall}

/-- The premises give `kernelEntryRecv_recGA`'s conclusion. -/
theorem RecvEntryHyps.concl (h : RecvEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ
    tm view number rep call) :
    kCodeA st ar s a (.syscall number rep call) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntryRecv_recGA h.hPl h.Env h.hlimit h.hag h.hconv h.v2 h.arch h.P number rep call h.hnum h.hc h.run h.I
    h.hCharge h.hScope h.hGap h.hNat

end

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **`kernelEntryRecv_recGA` at the receive witness**: the premises and the conclusion at one state. -/
theorem wit_recv_top (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool)
    (call : Fl4SpecA64.Syscall) (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) :
    ∃ Hy : RecvEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)))
        number rep call,
      kCodeA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call) ⦃ out =>
        StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
          (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call))))
          (witSAc cFail wNow mt sl uw) out ⦄ := by
  let Hy : RecvEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)))
        number rep call :=
    { hPl := Wit2.ar1_plat
      Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
      hlimit := O.hlimit
      hag := O.hag
      hconv := O.hconv
      v2 := O.v2
      arch := Wit2.witArchSwOf
      P := Wit2.ar1_finPlat O
      hnum := hnum
      hc := hc
      run := wit_kRunsR number rep call hnum hc
      I := wit_entryIn O hsl hr a ha
      hCharge := wit_hCharge O hsl a
      hScope := fun Q Rl sb ab τ τPC _ eb _ Jr _ blocking canReply _ => by
        obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha
        rw [wit_faultIP_id, hb] at eb
        have e := ok_inj_ff eb
        have hsb : sb = witSc cFail r wNow mt sl uw := (congrArg (fun p => p.2.1) e).symm
        subst hsb
        exact wit_recvScope Jr blocking canReply
      hGap := Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep call)
      hNat := hNat_of_noVmA fun _ _ _ _ op _ => wit_recvNoVm O hsl hr a ha number rep call hc op }
  exact ⟨Hy, Hy.concl⟩

/-- **Non-vacuity of `kernelEntryRecv_recGA`**: with `OpaqueWA` the only hypothesis, every witness-side parameter is
existential (`r` from `wit_r_ex`, `sl = MIN_BUDGET`, `mt = 0`, `uw = 0`, the arch state `witA0`, `call = Recv`). -/
theorem wit_recv_nonvacuous (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (number : I64) (rep : Bool) (call : Syscall),
      Nonempty (RecvEntryHyps bst Wit2.AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb})
        (w1OS KB IB 1) w1U (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv
        (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1)
        Wit2.WClock (witSc cFail r wNow mt sl uw) a (witSAc cFail wNow mt sl uw) Wit2.witTm
        (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call)))
        number rep call) := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨Hy, -⟩ := wit_recv_top O (r := r) (mt := 0#u64) (sl := ⟨Fl4SpecA64.MIN_BUDGET⟩) (uw := fun _ => 0#u64)
    (BitVec.le_refl _) hr (witA0 (witSAc cFail wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ (fun _ => 0#u64)).machineState) rfl
    (syscallNumberA .sysRecv) true .sysRecv rfl (Or.inl rfl)
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, fun _ => 0#u64, _, syscallNumberA .sysRecv, true, .sysRecv, ⟨Hy⟩⟩

end

end Fl4ProofsA64.P3.Wit
