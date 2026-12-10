/-
P1 (aarch64, A64-P1 Wave-22 slot 5, part 2): **deleting an empty slot is the identity; `SetTimeoutEndpoint` with a `Null` handler over an empty
timeout-handler slot returns `Ok ()` with the restart's state** (prefix none; generic in the store and the arch).

* **`cdt.finalise_slot_immediate.null`**: on a slot holding `Null`, the first loop round returns `Ok {success, cleanup := Null}`, state unchanged.
* **`cdt.empty_slot.null`**, **`cdt.delete.null`**: `cte_delete (exposed)` of a `Null` slot is `ok (Ok (), s, a)`: no write, never `Preempted`.
* **`tcb.install_tcb_cap.null`**: installing `Null` into a TCB slot holding `Null` is `ok (Ok (), s, a)`.
* **`tcb.thread_control_caps.tmoNull`**: the `UPDATE_TIMEOUT`-only call with a `Null` handler over a `Null` timeout slot is `ok (Ok (), s, a)`.
* **`tcb.decode_set_timeout_endpoint.nullOk`**: the decode, with its first extra slot holding `Null` (`valid_fault_handler` accepts it) and the
  target's timeout slot `Null` after `restart_caller`, is `ok (Ok (), s1, a)` where `s1` is the restart's state.

This is the **Null-handler path** only (the endpoint path inserts a cap). No premise. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW22S5TmoDec
import Fl4ProofsA64.P1.S1aCDfV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`finalise_slot_immediate` of a `Null` slot** returns at its first round, the state unchanged. -/
theorem cdt.finalise_slot_immediate.null (s : S) (a : A) {x : U64} (h : capA st s x = .Null) :
    cdt.finalise_slot_immediate st ar s a x = ok (.Ok { success := true, cleanup := .Null }, s, a) := by
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  rw [loop]
  have hfu : layout.WALK_FUEL > 0#u64 := by simp [layout.WALK_FUEL, U64.rMax]
  obtain ⟨v, hv, -⟩ := spec_ex_fd (U64.sub_spec (x := layout.WALK_FUEL) (y := 1#u64)
    (by simp [layout.WALK_FUEL, U64.rMax]))
  have hb : cdt.finalise_slot_immediate_loop.body st ar x s a layout.WALK_FUEL =
      ok (ControlFlow.done (.Ok { success := true, cleanup := .Null }, s, a)) := by
    unfold cdt.finalise_slot_immediate_loop.body
    simp only [hfu, ↓reduceIte, hv, bind_ok, capA_eq, h, capability.Cap.is_null]
  dsimp only
  rw [hb]
  simp only [bind_ok]

/-- **`empty_slot` of a `Null` slot** writes nothing. -/
theorem cdt.empty_slot.null (s : S) (a : A) {x : U64} (c : capability.Cap) (h : capA st s x = .Null) :
    cdt.empty_slot st ar s a x c = ok (s, a) := by
  unfold cdt.empty_slot
  simp only [capA_eq, h, capability.Cap.is_null, bind_ok, ↓reduceIte]

/-- **`cte_delete (exposed)` of a `Null` slot is the identity** and returns `Ok ()` (never `Preempted`). -/
theorem cdt.delete.null (s : S) (a : A) {x : U64} (h : capA st s x = .Null) :
    cdt.delete st ar s a x true = ok (.Ok (), s, a) := by
  unfold cdt.delete
  repeat (first
    | (simp only [uncurry_apply_pair, ↓reduceIte, cdt.finalise_slot_immediate.null (ar := ar) s a h, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, cdt.empty_slot.null (ar := ar) s a _ h])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

/-- **Installing `Null` into a TCB slot holding `Null`** is the identity and returns `Ok ()`. -/
theorem tcb.install_tcb_cap.null (s : S) (a : A) (t slot idx src : U64) (h : capA st s (slotIdx t idx) = .Null) :
    tcb.install_tcb_cap st ar s a t slot idx .Null src = ok (.Ok (), s, a) := by
  unfold tcb.install_tcb_cap
  repeat (first
    | (simp only [uncurry_apply_pair, tcb_slot_val, bind_ok, cdt.delete.null (ar := ar) s a h, core.result.Result.Insts.CoreOpsTry.branch,
        capability.Cap.is_null, ↓reduceIte])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

set_option maxHeartbeats 1000000 in
/-- **`thread_control_caps` with `UPDATE_TIMEOUT` only, a `Null` handler, over a `Null` timeout slot** is the identity and returns `Ok ()`. -/
theorem tcb.thread_control_caps.tmoNull (s : S) (a : A) (t slot v ba : U64) (fh croot vroot buffer : capability.Cap × obj.Slot)
    (h : capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null) :
    tcb.thread_control_caps st ar s a t slot fh (.Null, v) croot vroot ba buffer tcb.UPDATE_TIMEOUT = ok (.Ok (), s, a) := by
  have u : tcb.UPDATE_TIMEOUT = 2#u64 := by simp [tcb.UPDATE_TIMEOUT]
  have f : tcb.UPDATE_FAULT = 1#u64 := by simp [tcb.UPDATE_FAULT]
  have sp : tcb.UPDATE_SPACE = 4#u64 := by simp [tcb.UPDATE_SPACE]
  have ib : tcb.UPDATE_IPC_BUFFER = 8#u64 := by simp [tcb.UPDATE_IPC_BUFFER]
  have e1 : (2#u64 : U64) &&& 1#u64 = 0#u64 := by rfl
  have e2 : (2#u64 : U64) &&& 2#u64 = 2#u64 := by rfl
  have e3 : (2#u64 : U64) &&& 4#u64 = 0#u64 := by rfl
  have e4 : (2#u64 : U64) &&& 8#u64 = 0#u64 := by rfl
  have n0 : ((0#u64 : U64) != 0#u64) = false := by first | rfl | decide | simp
  have n2 : ((2#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have hi := tcb.install_tcb_cap.null (ar := ar) s a t slot layout.tcb.SLOT_TIMEOUT_HANDLER v h
  unfold tcb.thread_control_caps
  repeat (first
    | (simp only [uncurry_apply_pair, u, f, sp, ib, e1, e2, e3, e4, lift, bind_ok, n0, n2, Bool.false_eq_true, ↓reduceIte, hi,
        core.result.Result.Insts.CoreOpsTry.branch])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

set_option maxHeartbeats 1000000 in
/-- **`decode_set_timeout_endpoint` on the Null-handler path** (module docstring): `ok (Ok (), s1, a)`, `s1` the restart's state. -/
theorem tcb.decode_set_timeout_endpoint.nullOk (s : S) (a : A) (t : U64) (c : tcb.Ctx) {x : U64} {s1 : S}
    (hx : tcb.extra c 0#usize = ok (some x)) (hn : capA st s x = .Null) (hr : tcb.restart_caller st s = ok s1)
    (hth : capA st s1 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null) :
    tcb.decode_set_timeout_endpoint st ar s a t c = ok (.Ok (), s1, a) := by
  have hge : c.length >= 0#u64 := by scalar_tac
  have hw : tcb.extra_with_length c 0#usize 0#u64 = ok (.Ok x) := by
    unfold tcb.extra_with_length
    simp only [hx, bind_ok, hge, ↓reduceIte]
  have hv : faults.valid_fault_handler .Null = ok true := by rfl
  unfold tcb.decode_set_timeout_endpoint
  have ht := tcb.thread_control_caps.tmoNull (ar := ar) s1 a t c.slot x 0#u64 (.Null, 0#u64) (.Null, 0#u64) (.Null, 0#u64)
    (.Null, 0#u64) hth
  repeat (first
    | (simp only [uncurry_apply_pair, hw, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, capA_eq, hn, hv, ↓reduceIte, hr, ht])
    | dsimp only
    | (simp only [uncurry_apply_pair]))

local macro "lbl_neT" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

variable {H : Heap} {Cs OS Vc Uq U Ac Pt : Set U64} {ia ie : Nat} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- **TCB SetTimeoutEndpoint on the Null-handler path is a `DF` step that keeps `BlkOK` and returns `Ok ()`**: the target's stall,
the restart, and the identity install (`decode_set_timeout_endpoint.nullOk`); the two `Null` slots are `OS` slots, kept by the `DF` step
(`DF.osk`). -/
theorem tcb.decode.tmoNullDFK (hA : P0.ArchTotal ar) {Rp Nt : Set U64} {s : S} {a : A} {lbl t len buf x sl0 : U64}
    {call : Bool} {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra sl0) (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (hx : tcb.extra { length := len, buf, call, slot, extra } 0#usize = ok (some x)) (hxO : x ∈ OS)
    (hxn : capA st s x = .Null) (htO : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ∈ OS)
    (hth : capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      r.1 = .Ok () ∧ DF st H Cs (L.curW s) ∅ s r.2.1 ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have keep : ∀ {q : S} {y : U64}, DF st H Cs (L.curW s) ∅ s q → y ∈ OS → capA st q y = capA st s y := by
    intro q y d hy
    have k := DF.osk P D.bxi (fun _ h => absurd h (Set.notMem_empty _)) d
    unfold capA
    rw [(k y hy).1, (k y hy).2.1]
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.dfS hA s a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, ec1, f1, fw1, l1⟩
  try simp only [uncurry_apply_pair]
  have d1 : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL fw1 l1 (LvF.none_le _)
  iterate 14
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neT
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, f1 _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  obtain ⟨s2, hs2, h2, fw2, l2⟩ := spec_ex_fd (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
  have d12 : DF st H Cs (L.curW s) ∅ s s2 := d1.trans (DF.ofKL fw2 l2 (tc_le _ _))
  have hr : tcb.restart_caller st s1 = ok s2 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, ec1]
    exact hs2
  rw [tcb.decode_set_timeout_endpoint.nullOk s1 a1 t _ hx ((keep d1 hxO).trans hxn) hr ((keep d12 htO).trans hth)]
  exact (WP.spec_ok _).2 ⟨rfl, d12, h2⟩

set_option maxHeartbeats 4000000 in
/-- **The `Thread` arm of `decode_invocation` at `TCBSetTimeoutEndpoint` on the Null-handler path returns `Ok ()` and posts `ArmNPost`**
(`tmoNullDFK` through S1aCDfV's `ArmNPost.ofDFK`). -/
theorem syscall.decode_invocation.tmo_armNOk (hA : P0.ArchTotal ar) {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot t x : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint) (len buf : U64)
    (blk call don : Bool) (hx : tcb.extra { length := len, buf, call, slot, extra } 0#usize = ok (some x)) (hxO : x ∈ OS)
    (hxn : capA st s x = .Null) (htO : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ∈ OS)
    (hth : capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) = .Null) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra
      ⦃ r s' _ => r = .Ok () ∧ ArmNPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact WP.spec_mono (tcb.decode.tmoNullDFK hA D P hl hx hxO hxn htO hth) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact ⟨d.1, ArmNPost.ofDFK I D P B Y d.2.1 d.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
