import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk
import Fl4ProofsA64.P1.S1aActFlagsSet
import Fl4ProofsA64.P1.QueueBlock
import Fl4ProofsA64.P1.QueueTcbInv

/-!
P1 (aarch64, Wave 36 slot 5): **`TCBSetSchedParams`, the success path as values** (store-generic): the inner calls `tcb.thread_control_sched.sspV`, then `tcb.decode_set_sched_params.sspV` and `syscall.dispatch_syscall.ssp` (this file's later parts).

**`tcb.thread_control_sched.sspV`**: `thread_control_sched` with `SCHED_UPDATE_MCP | PRIO | FAULT | SC`, a `Null` fault handler over a `Null` slot, a stopped (`Inactive`) target `t` and a non-null round-robin SC `sc` on `t`'s core:
`install_tcb_cap` is the identity (`tcb.install_tcb_cap.null`), `set_mcp` and `set_priority` (`Inactive`: only the `PRIO` word) write one word each, `bind_tcb` writes `SC` of `t` and `TCB` of `sc`; `migrate_tcb` (same core), the sporadic branch (round-robin) and `resume` / the final enqueue (`t` not schedulable) are no-ops.
The result is `ok (Ok (), X, a)`, `X = wr (wr (wr (wr s (MCP t) mcp) (PRIO t) prio) (SC t) sc) (TCB sc) t`.

Premises: word facts at the entry state `s` and address-distinctness facts (the five written words and the read words), as hypotheses. No [S]/[J]/[W]. Not covered: a non-`Inactive` target, an SC on another core, a sporadic SC, a non-`Null` handler. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- **A read of an aligned word other than the written one** (`S : Type _`). -/
theorem wr_off {s : S} {a v b : U64} (ha : Aligned a) (hb : Aligned b) (h : b ≠ a) :
    L.mem (L.wr s a v) b = L.mem s b := L.mem_wr_ne ha hb (fun e => h (UScalar.eq_of_val_eq e).symm)

/-- **The written word** (`S : Type _`). -/
theorem wr_on {s : S} {a v : U64} (ha : Aligned a) : L.mem (L.wr s a v) a = v := by
  rw [L.mem_wr _ _ _ _ ha ha, if_pos rfl]

/-- The accessors read the state's words (the `spec`s of the accessors). -/
theorem rd_state (s : S) (t : U64) : obj.Tcb.state st t s = ok (L.mem s (stA t)) :=
  eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t)
theorem rd_sc (s : S) (t : U64) : obj.Tcb.sc st t s = ok (L.mem s (scA t)) :=
  eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
theorem rd_aff (s : S) (t : U64) : obj.Tcb.affinity st t s = ok (L.mem s (affA t)) :=
  eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s t)
theorem rd_scTcb (s : S) (sc : U64) : obj.Sc.tcb st sc s = ok (L.mem s (scTcbA sc)) :=
  eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc)
theorem rd_scCpu (s : S) (sc : U64) : obj.Sc.cpu st sc s = ok (L.mem s (scCoreA sc)) :=
  eq_of_spec_fd (obj.Sc.cpu.spec (L := L) s sc)

/-- **`set_priority` of a stopped (`Inactive`) thread writes the `PRIO` word only.** -/
theorem sched.set_priority.inactive (s : S) (t prio : U64) (h : L.mem s (stA t) = sched.TS_INACTIVE) :
    sched.set_priority st s t prio = ok (L.wr s (prioA t) prio) := by
  have hv : sched.TS_INACTIVE = 0#u64 := by simp [sched.TS_INACTIVE]
  have n1 : ¬ ((0#u64 : U64) = sched.TS_RUNNING) := by simp [sched.TS_RUNNING]
  have n2 : ¬ ((0#u64 : U64) = sched.TS_RESTART) := by simp [sched.TS_RESTART]
  have n3 : ¬ ((0#u64 : U64) = sched.TS_RUNNING_VM) := by simp [sched.TS_RUNNING_VM]
  have n4 : ¬ ((0#u64 : U64) = sched.TS_BLOCKED_ON_RECV) := by simp [sched.TS_BLOCKED_ON_RECV]
  have n5 : ¬ ((0#u64 : U64) = sched.TS_BLOCKED_ON_SEND) := by simp [sched.TS_BLOCKED_ON_SEND]
  have n6 : ¬ ((0#u64 : U64) = sched.TS_BLOCKED_ON_NTFN) := by simp [sched.TS_BLOCKED_ON_NTFN]
  unfold sched.set_priority
  rw [rd_state, h, hv, bind_ok, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6]
  exact eq_of_spec_fd (obj.Tcb.set_prio.spec (L := L) s t prio)

/-- **A stopped thread is not schedulable** (it is not runnable). -/
theorem sched.is_schedulable.inactive (s : S) (t : U64) (h : L.mem s (stA t) = sched.TS_INACTIVE) :
    sched.is_schedulable st s t = ok false := by
  have n1 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_RUNNING) := by simp [sched.TS_INACTIVE, sched.TS_RUNNING]
  have n2 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_RESTART) := by simp [sched.TS_INACTIVE, sched.TS_RESTART]
  have n3 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_RUNNING_VM) := by simp [sched.TS_INACTIVE, sched.TS_RUNNING_VM]
  unfold sched.is_schedulable sched.is_runnable
  rw [rd_state, h, bind_ok, if_neg n1, if_neg n2]
  simp only [bind_ok, decide_eq_false n3, Bool.false_eq_true, if_false]

/-- A stopped thread is not blocked. -/
theorem sched.is_blocked.inactive (s : S) (t : U64) (h : L.mem s (stA t) = sched.TS_INACTIVE) :
    sched.is_blocked st s t = ok false := by
  have n4 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_BLOCKED_ON_RECV) := by simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_RECV]
  have n5 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_BLOCKED_ON_SEND) := by simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_SEND]
  have n6 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_BLOCKED_ON_NTFN) := by simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_NTFN]
  have n7 : ¬ ((sched.TS_INACTIVE : U64) = sched.TS_BLOCKED_ON_REPLY) := by simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_REPLY]
  unfold sched.is_blocked
  rw [rd_state, h, bind_ok, if_neg n4, if_neg n5, if_neg n6]
  simp only [decide_eq_false n7]

set_option maxHeartbeats 4000000 in
/-- **`bind_tcb` of a non-null round-robin SC on the target's core, to a stopped target, as values** (module docstring). -/
theorem schedcontext.bind_tcb.sspV (s : S) (a : A) {t sc : U64} (hsc0 : sc ≠ 0#u64) (ht0 : t ≠ 0#u64)
    (hts : L.mem s (stA t) = sched.TS_INACTIVE) (haff : L.mem s (affA t) = L.mem s (scCoreA sc))
    (hsp : L.mem s (sporA sc) = 0#u64) (ht : TcbAddr t) (hscb : sc.val + 128 ≤ 2 ^ 64)
    (haT : Aligned (scTcbA sc)) (haC : Aligned (scCoreA sc)) (haP : Aligned (sporA sc))
    (hOut : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc) :
    schedcontext.bind_tcb st ar s a sc t = ok (L.wr (L.wr s (scA t) sc) (scTcbA sc) t, a) := by
  set s1 := L.wr s (scA t) sc with hs1
  set s2 := L.wr s1 (scTcbA sc) t with hs2
  have aC : Aligned (scA t) := field_aligned (K := 3464#u64) ht (by simp) (by simp)
  have vT : (scTcbA sc).val = sc.val + 24 := by
    unfold scTcbA; rw [core.num.U64.wrapping_add_val_eq]; simp [layout.sc.TCB, U64.size_def, U64.numBits]; omega
  have vC : (scCoreA sc).val = sc.val + 16 := by
    unfold scCoreA; rw [core.num.U64.wrapping_add_val_eq]; simp [layout.sc.CORE, U64.size_def, U64.numBits]; omega
  have vP : (sporA sc).val = sc.val + 64 := by
    unfold sporA; rw [core.num.U64.wrapping_add_val_eq]; simp [layout.sc.SPORADIC, U64.size_def, U64.numBits]; omega
  have neTC : scCoreA sc ≠ scTcbA sc := fun e => by have := congrArg UScalar.val e; omega
  have neTP : sporA sc ≠ scTcbA sc := fun e => by have := congrArg UScalar.val e; omega
  have o1 : ∀ b, Aligned b → b ≠ scA t → L.mem s1 b = L.mem s b := fun b hb h =>
    wr_off aC hb h
  have o2 : ∀ b, Aligned b → b ≠ scA t → b ≠ scTcbA sc → L.mem s2 b = L.mem s b := fun b hb h h' =>
    (wr_off haT hb h').trans (o1 b hb h)
  have fA : ∀ K : U64, K.val < 4096 → K.val ≠ 3464 → wa t K ≠ scA t := fun K hK h => by
    rw [scA_eq]; exact field_ne ht ht hK (by simp) (fun _ => by simpa using h)
  have hstA : stA t ≠ scA t := by rw [stA_eq]; exact fA 3328#u64 (by simp) (by simp)
  have hafA : affA t ≠ scA t := by rw [affA_eq]; exact fA 3520#u64 (by simp) (by simp)
  have hstT : stA t ≠ scTcbA sc := by rw [stA_eq]; exact (hOut 3328#u64 (by simp)).1
  have hafT : affA t ≠ scTcbA sc := by rw [affA_eq]; exact (hOut 3520#u64 (by simp)).1
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aAf : Aligned (affA t) := by rw [affA_eq]; exact field_aligned ht (by simp) (by simp)
  have hscA : scA t ≠ scTcbA sc := (hOut 3464#u64 (by simp)).1
  have e1 : obj.Tcb.set_sc st t s sc = ok s1 := eq_of_spec_fd (obj.Tcb.set_sc.wr (L := L) s t sc)
  have e2 : obj.Sc.set_tcb st sc s1 t = ok s2 := eq_of_spec_fd (obj.Sc.set_tcb.wr (L := L) s1 sc t)
  have hcpu : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    o2 _ haC (by rw [scA_eq]; exact (hOut 3464#u64 (by simp)).2.1.symm) neTC
  have haf2 : L.mem s2 (affA t) = L.mem s2 (scCoreA sc) := by
    rw [o2 _ aAf hafA hafT, hcpu]; exact haff
  have hsp2 : L.mem s2 (sporA sc) = 0#u64 := by
    rw [o2 _ haP (by rw [scA_eq]; exact (hOut 3464#u64 (by simp)).2.2.symm) neTP]; exact hsp
  have hts2 : L.mem s2 (stA t) = sched.TS_INACTIVE := by
    rw [o2 _ aSt hstA hstT]; exact hts
  have mig : smp.migrate_tcb st ar s2 a t (L.mem s2 (scCoreA sc)) = ok (s2, a) := by
    unfold smp.migrate_tcb
    rw [rd_aff, bind_ok, haf2]
    simp
  have nul : obj.Sc.is_null sc = ok false := by
    unfold obj.Sc.is_null; exact congrArg ok (decide_eq_false hsc0)
  have spo : sporadic.sc_sporadic st s2 sc = ok false := by
    unfold sporadic.sc_sporadic obj.Sc.sporadic
    rw [nul, bind_ok]
    simp only [lift, bind_ok, L.read_eq]
    have : (sporA sc) = wa sc layout.sc.SPORADIC := rfl
    rw [← this, hsp2]
    simp
  have sch : sched.is_schedulable st s2 t = ok false := sched.is_schedulable.inactive s2 t hts2
  have tcb2 : L.mem s2 (scTcbA sc) = t := wr_on haT
  have tnul : obj.Tcb.is_null t = ok false := by
    unfold obj.Tcb.is_null; exact congrArg ok (decide_eq_false ht0)
  have res : schedcontext.resume st ar s2 a sc = ok (s2, a) := by
    unfold schedcontext.resume
    repeat (first
      | (simp only [nul, tnul, sch, rd_scTcb, tcb2, bind_ok, Bool.false_eq_true, ↓reduceIte])
      | dsimp only)
  unfold schedcontext.bind_tcb
  repeat (first
    | (simp only [e1, e2, rd_scCpu, mig, spo, res, sch, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair])
    | dsimp only)

set_option maxHeartbeats 4000000 in
/-- **`thread_control_sched` of `SetSchedParams` on a stopped target, as values** (module docstring): `flags = 15`. -/
theorem tcb.thread_control_sched.sspV (s : S) (a : A) {t sc slot v mcp prio : U64}
    (hfh : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null) (hsc0 : sc ≠ 0#u64) (ht0 : t ≠ 0#u64)
    (hts : L.mem s (stA t) = sched.TS_INACTIVE) (haff : L.mem s (affA t) = L.mem s (scCoreA sc))
    (hsp : L.mem s (sporA sc) = 0#u64) (ht : TcbAddr t) (hscb : sc.val + 128 ≤ 2 ^ 64)
    (haT : Aligned (scTcbA sc)) (haC : Aligned (scCoreA sc)) (haP : Aligned (sporA sc))
    (hOut : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc) :
    tcb.thread_control_sched st ar s a t slot (.Null, v) mcp prio sc 15#u64 =
      ok (.Ok (), L.wr (L.wr (L.wr (L.wr s (wa t 3440#u64) mcp) (prioA t) prio) (scA t) sc) (scTcbA sc) t, a) := by
  have fU : tcb.SCHED_UPDATE_FAULT = 2#u64 := by simp [tcb.SCHED_UPDATE_FAULT]
  have mU : tcb.SCHED_UPDATE_MCP = 4#u64 := by simp [tcb.SCHED_UPDATE_MCP]
  have pU : tcb.SCHED_UPDATE_PRIO = 8#u64 := by simp [tcb.SCHED_UPDATE_PRIO]
  have sU : tcb.SCHED_UPDATE_SC = 1#u64 := by simp [tcb.SCHED_UPDATE_SC]
  have ef : (15#u64 : U64) &&& 2#u64 = 2#u64 := by rfl
  have em : (15#u64 : U64) &&& 4#u64 = 4#u64 := by rfl
  have ep : (15#u64 : U64) &&& 8#u64 = 8#u64 := by rfl
  have es : (15#u64 : U64) &&& 1#u64 = 1#u64 := by rfl
  have n1 : ((1#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have n2 : ((2#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have n4 : ((4#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have n8 : ((8#u64 : U64) != 0#u64) = true := by first | rfl | decide | simp
  have aM : Aligned (wa t 3440#u64) := field_aligned ht (by simp) (by simp)
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aAf : Aligned (affA t) := by rw [affA_eq]; exact field_aligned ht (by simp) (by simp)
  have aPr : Aligned (prioA t) := field_aligned (K := 3448#u64) ht (by simp) (by simp)
  have fN : ∀ K : U64, K.val < 4096 → K.val ≠ 3440 → wa t K ≠ wa t 3440#u64 := fun K hK h =>
    field_ne ht ht hK (by simp) (fun _ => by simpa using h)
  have nSM : stA t ≠ wa t 3440#u64 := by rw [stA_eq]; exact fN 3328#u64 (by simp) (by simp)
  have nSP : stA t ≠ prioA t := by rw [stA_eq]; exact field_ne (K1 := 3328#u64) (K2 := 3448#u64) ht ht (by simp) (by simp) (fun _ => by simp)
  have nAM : affA t ≠ wa t 3440#u64 := by rw [affA_eq]; exact fN 3520#u64 (by simp) (by simp)
  have nAP : affA t ≠ prioA t := by rw [affA_eq]; exact field_ne (K1 := 3520#u64) (K2 := 3448#u64) ht ht (by simp) (by simp) (fun _ => by simp)
  set s2 := L.wr s (wa t 3440#u64) mcp with hs2
  set s3 := L.wr s2 (prioA t) prio with hs3
  have e1 : obj.Tcb.set_mcp st t s mcp = ok s2 := eq_of_spec_fd (obj.Tcb.set_mcp.wr (L := L) s t mcp)
  have e2 : sched.set_priority st s2 t prio = ok s3 :=
    sched.set_priority.inactive s2 t prio (by rw [wr_off aM aSt nSM]; exact hts)
  have hi := tcb.install_tcb_cap.null (ar := ar) s a t slot layout.tcb.SLOT_FAULT_HANDLER v hfh
  have nul : obj.Sc.is_null sc = ok false := by
    unfold obj.Sc.is_null; exact congrArg ok (decide_eq_false hsc0)
  have bt := schedcontext.bind_tcb.sspV (ar := ar) s3 a hsc0 ht0
    (by rw [hs3, wr_off aPr aSt nSP, wr_off aM aSt nSM]; exact hts)
    (by rw [hs3, wr_off aPr aAf nAP, wr_off aM aAf nAM,
          wr_off aPr haC (by rw [prioA]; exact (hOut 3448#u64 (by simp)).2.1.symm),
          wr_off aM haC (by exact (hOut 3440#u64 (by simp)).2.1.symm)]; exact haff)
    (by rw [hs3, wr_off aPr haP (by rw [prioA]; exact (hOut 3448#u64 (by simp)).2.2.symm),
          wr_off aM haP (by exact (hOut 3440#u64 (by simp)).2.2.symm)]; exact hsp)
    ht hscb haT haC haP hOut
  unfold tcb.thread_control_sched
  repeat (first
    | (simp only [fU, mU, pU, sU, ef, em, ep, es, n1, n2, n4, n8, lift, bind_ok, hi, e1, e2, nul, bt, Bool.false_eq_true,
        ↓reduceIte, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch])
    | dsimp only)

set_option maxHeartbeats 4000000 in
/-- **`decode_set_sched_params`, the success path, as values** (module docstring): the three extra slots (authority `Thread r`, `SchedContext sc`, `Null`), `mcp, prio ≤ MCP(r)`, a stopped target with no SC and an unbound `sc`;
the restart is `hrc` (state `s1`) and the call is `thread_control_sched.sspV` at `s1`. -/
theorem tcb.decode_set_sched_params.sspV (s s1 : S) (a : A) {t r sc n sa0 sa1 sa2 mcp prio m : U64} (c : tcb.Ctx)
    (hge : c.length >= 2#u64) (hx0 : tcb.extra c 0#usize = ok (some sa0)) (hx1 : tcb.extra c 1#usize = ok (some sa1))
    (hx2 : tcb.extra c 2#usize = ok (some sa2))
    (hca0 : obj.Slot.cap st sa0 s = ok (.Thread r)) (hca1 : obj.Slot.cap st sa1 s = ok (.SchedContext sc n))
    (hca2 : obj.Slot.cap st sa2 s = ok .Null)
    (harg0 : tcb.arg st s c 0#u64 = ok mcp) (harg1 : tcb.arg st s c 1#u64 = ok prio)
    (hm : obj.Tcb.mcp st r s = ok m) (hmc : ¬ mcp > m) (hpc : ¬ prio > m)
    (hts : L.mem s (stA t) = sched.TS_INACTIVE) (hs0 : L.mem s (scA t) = 0#u64) (hsctcb : L.mem s (scTcbA sc) = 0#u64)
    (hsc0 : sc ≠ 0#u64) (hrc : tcb.restart_caller st s = ok s1)
    (hfh : capA st s1 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null) (ht0 : t ≠ 0#u64)
    (hts1 : L.mem s1 (stA t) = sched.TS_INACTIVE) (haff : L.mem s1 (affA t) = L.mem s1 (scCoreA sc))
    (hsp : L.mem s1 (sporA sc) = 0#u64) (ht : TcbAddr t) (hscb : sc.val + 128 ≤ 2 ^ 64)
    (haT : Aligned (scTcbA sc)) (haC : Aligned (scCoreA sc)) (haP : Aligned (sporA sc))
    (hOut : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc) :
    tcb.decode_set_sched_params st ar s a t c =
      ok (.Ok (), L.wr (L.wr (L.wr (L.wr s1 (wa t 3440#u64) mcp) (prioA t) prio) (scA t) sc) (scTcbA sc) t, a) := by
  have ew : ∀ (i : Std.Usize) (x : U64), tcb.extra c i = ok (some x) → tcb.extra_with_length c i 2#u64 = ok (.Ok x) :=
    fun i x hx => by
      unfold tcb.extra_with_length
      simp only [hx, bind_ok, hge, ↓reduceIte]
  have cp0 : tcb.check_prio st s mcp r = ok (.Ok ()) := by
    unfold tcb.check_prio; simp only [hm, bind_ok, hmc, ↓reduceIte]
  have cp1 : tcb.check_prio st s prio r = ok (.Ok ()) := by
    unfold tcb.check_prio; simp only [hm, bind_ok, hpc, ↓reduceIte]
  have ta : tcb.thread_arg st s sa0 1#u64 = ok (.Ok r) := by
    unfold tcb.thread_arg; simp only [hca0, bind_ok]
  have nul : obj.Sc.is_null sc = ok false := by
    unfold obj.Sc.is_null; exact congrArg ok (decide_eq_false hsc0)
  have z0 : ((0#u64 : U64) != 0#u64) = false := by first | rfl | decide | simp
  have ns : ((0#u64 : U64) != sc) = true := by simpa [bne_iff_ne] using hsc0.symm
  have spc : tcb.sched_params_sc st s t sa1 = ok (.Ok sc) := by
    unfold tcb.sched_params_sc
    simp only [hca1, bind_ok, rd_sc, hs0, rd_scTcb, hsctcb, sched.is_blocked.inactive s t hts, ns, z0,
      Bool.false_eq_true, ↓reduceIte]
  have f12 : (tcb.SCHED_UPDATE_MCP ||| tcb.SCHED_UPDATE_PRIO) = 12#u64 := by
    simp [tcb.SCHED_UPDATE_MCP, tcb.SCHED_UPDATE_PRIO]; rfl
  have f14 : (12#u64 ||| tcb.SCHED_UPDATE_FAULT) = 14#u64 := by
    simp [tcb.SCHED_UPDATE_FAULT]; rfl
  have f15 : (14#u64 ||| tcb.SCHED_UPDATE_SC) = 15#u64 := by
    simp [tcb.SCHED_UPDATE_SC]; rfl
  have vh : faults.valid_fault_handler .Null = ok true := by rfl
  have tc := tcb.thread_control_sched.sspV (ar := ar) s1 a (slot := c.slot) (v := sa2) (mcp := mcp) (prio := prio) hfh hsc0 ht0
    hts1 haff hsp ht hscb haT haC haP hOut
  unfold tcb.decode_set_sched_params
  repeat (first
    | (simp only [ew _ _ hx0, ew _ _ hx1, ew _ _ hx2, harg0, harg1, ta, cp0, cp1, spc, f12, f14, f15, nul, vh, hca2, hrc, tc,
        rd_sc, hs0, ns, lift, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch])
    | dsimp only)

/-- **`tcb.extra` of an array holding `x ≠ 0` at index `i`** is `some x`. -/
theorem tcb.extra.of_arr (c : tcb.Ctx) (i : Std.Usize) (x : U64) (hi : i.val < 3) (hg : c.extra.val[i.val]? = some x)
    (hx0 : x ≠ 0#u64) : tcb.extra c i = ok (some x) := by
  unfold tcb.extra
  rw [if_neg (by scalar_tac)]
  have hl : i.val < c.extra.val.length := by simp [c.extra.property]; omega
  obtain ⟨z, hz, hv⟩ := spec_ex_fd (Aeneas.Std.Array.index_usize_spec c.extra i hl)
  have hzx : z = x := by
    rw [hv]
    exact (List.getElem?_eq_some_iff.1 hg).2
  rw [hz, bind_ok]
  have nul : obj.Slot.is_null z = ok false := by
    unfold obj.Slot.is_null; rw [hzx]; exact congrArg ok (decide_eq_false hx0)
  rw [nul, bind_ok]
  simp [hzx]

end

section d
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

local macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume,
    fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot,
    core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 16000000 in
/-- **`Send` of `TCBSetSchedParams(mcp, 255; auth, sc, Null)` to a stopped thread `t`, as values** (module docstring): `dispatch_syscall … SysSend = ok (X, a)`,
`X = wr (wr (wr (wr (wr (wr s STATE_r RESTART) (MCP t) mcp) (PRIO t) 255) (SC t) sc) (TCB sc) t) STATE_r RUNNING`. -/
theorem syscall.dispatch_syscall.ssp {T : Set U64} {s : S} (a : A) {r t c sc n cptr buf bl mcp m slot sa0 sa1 sa2 : U64}
    {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (htT : t ∈ T) (hrT : r ∈ T) (hr : TcbAddr r) (ht : TcbAddr t) (hne : t ≠ r) (np : NodePlaced st T s (L.cpu s))
    (hcur : L.curW s = r) (hact : L.actionW s = 0#u64) (hst : L.mem s (stA r) = sched.TS_RUNNING)
    (hsc : L.mem s (scA r) = c) (hc0 : c ≠ 0#u64) (hca : Aligned (wa c layout.sc.REFILL_MAX))
    (hrm : L.mem s (wa c layout.sc.REFILL_MAX) ≠ 0#u64) (hq : L.mem s (inqA r) &&& sched.Q_RELEASE = 0#u64)
    (hcap : obj.Tcb.reg st r s layout.reg.CAP = ok cptr)
    (hmi : msg.msg_info st s r = ok { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 })
    (hlk : cspace.lookup_slot st s r cptr = ok (.Ok { slot := slot, bits_left := bl }))
    (hc : obj.Slot.cap st slot s = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer st s false r = ok buf)
    (hex : ipc.lookup_extra_caps st s r buf
      { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 } = ok (.Ok ex))
    (hexv : ex.val = [sa0, sa1, sa2]) (h0 : sa0 ≠ 0#u64) (h1 : sa1 ≠ 0#u64) (h2 : sa2 ≠ 0#u64)
    (haff0 : L.mem s (affA t) = L.cpu s) (hvc : vcpu.bound st s t = ok 0#u64)
    (ha0 : msg.syscall_arg st s r buf 0#u64 = ok mcp) (ha1 : msg.syscall_arg st s r buf 1#u64 = ok 255#u64)
    (hca0 : obj.Slot.cap st sa0 s = ok (.Thread r)) (hca1 : obj.Slot.cap st sa1 s = ok (.SchedContext sc n))
    (hca2 : obj.Slot.cap st sa2 s = ok .Null) (hm : obj.Tcb.mcp st r s = ok m) (hmc : ¬ mcp > m) (hpc : ¬ (255#u64 : U64) > m)
    (hts : L.mem s (stA t) = sched.TS_INACTIVE) (hs0 : L.mem s (scA t) = 0#u64) (hsctcb : L.mem s (scTcbA sc) = 0#u64)
    (hsc0 : sc ≠ 0#u64) (ht0 : t ≠ 0#u64) (hfh : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hcore : L.mem s (scCoreA sc) = L.cpu s) (hsp : L.mem s (sporA sc) = 0#u64) (hscb : sc.val + 128 ≤ 2 ^ 64)
    (haT : Aligned (scTcbA sc)) (haC : Aligned (scCoreA sc)) (haP : Aligned (sporA sc))
    (hOut : ∀ K : U64, K.val < 4096 → wa t K ≠ scTcbA sc ∧ wa t K ≠ scCoreA sc ∧ wa t K ≠ sporA sc)
    (hRS : ∀ K : U64, K.val < 4096 → wa r K ≠ scTcbA sc ∧ wa r K ≠ scCoreA sc ∧ wa r K ≠ sporA sc)
    (hNS : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ scTcbA sc)
    (hCT : ∀ K : U64, K.val < 4096 → wa t K ≠ wa c layout.sc.REFILL_MAX)
    (hCR : ∀ K : U64, K.val < 4096 → wa r K ≠ wa c layout.sc.REFILL_MAX)
    (hCS : scTcbA sc ≠ wa c layout.sc.REFILL_MAX) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysSend =
      ok (L.wr (L.wr (L.wr (L.wr (L.wr (L.wr s (stA r) sched.TS_RESTART) (wa t 3440#u64) mcp) (prioA t) 255#u64) (scA t) sc)
        (scTcbA sc) t) (stA r) sched.TS_RUNNING, a) := by
  set M := wa t 3440#u64 with hM
  set P := prioA t with hP
  set C := scA t with hC
  set Z := scTcbA sc with hZ
  have aSr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hr (by simp) (by simp)
  have aM : Aligned M := field_aligned ht (by simp) (by simp)
  have aP : Aligned P := field_aligned (K := 3448#u64) ht (by simp) (by simp)
  have aC : Aligned C := field_aligned (K := 3464#u64) ht (by simp) (by simp)
  have aSc : Aligned (scA r) := field_aligned (K := 3464#u64) hr (by simp) (by simp)
  have aQ : Aligned (inqA r) := field_aligned (K := 3592#u64) hr (by simp) (by simp)
  have rt : ∀ K1 K2 : U64, K1.val < 4096 → K2.val < 4096 → wa r K1 ≠ wa t K2 := fun K1 K2 h1 h2 =>
    field_ne hr ht h1 h2 (fun e => absurd e.symm hne)
  set s1 := L.wr s (stA r) sched.TS_RESTART with hs1
  set s2 := L.wr s1 M mcp with hs2
  set s3 := L.wr s2 P 255#u64 with hs3
  set s4 := L.wr s3 C sc with hs4
  set s5 := L.wr s4 Z t with hs5
  set s6 := L.wr s5 (stA r) sched.TS_RUNNING with hs6
  have o1 : ∀ b, Aligned b → b ≠ stA r → L.mem s1 b = L.mem s b := fun b hb h => wr_off aSr hb h
  have o5 : ∀ b, Aligned b → b ≠ stA r → b ≠ M → b ≠ P → b ≠ C → b ≠ Z → L.mem s5 b = L.mem s b :=
    fun b hb h1 h2 h3 h4 h5 => by
      rw [wr_off haT hb h5, wr_off aC hb h4, wr_off aP hb h3, wr_off aM hb h2, wr_off aSr hb h1]
  have o6 : ∀ b, Aligned b → b ≠ stA r → b ≠ M → b ≠ P → b ≠ C → b ≠ Z → L.mem s6 b = L.mem s b :=
    fun b hb h1 h2 h3 h4 h5 => (wr_off aSr hb h1).trans (o5 b hb h1 h2 h3 h4 h5)
  have k1 : L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s := ⟨by simp [hs1], by simp [hs1]⟩
  have k5 : L.ksb s5 = L.ksb s ∧ L.cpu s5 = L.cpu s := ⟨by simp [hs5, hs4, hs3, hs2, hs1], by simp [hs5, hs4, hs3, hs2, hs1]⟩
  have k6 : L.ksb s6 = L.ksb s ∧ L.cpu s6 = L.cpu s := ⟨by simp [hs6, hs5, hs4, hs3, hs2, hs1], by simp [hs6, hs5, hs4, hs3, hs2, hs1]⟩
  have na : ∀ (x : S), L.ksb x = L.ksb s → ∀ o, L.nodeAt x (L.cpu x) o = L.nodeAt s (L.cpu x) o := fun x h o =>
    nodeAt_of_ksb h _ _
  -- the node words and the `r` fields are none of the written words
  have nSr : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ stA r := fun o ho => by
    rw [stA_eq]; exact node_ne_field np ho hrT hr (by simp)
  have nM : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ M := fun o ho => node_ne_field np ho htT ht (by simp)
  have nP : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ P := fun o ho => node_ne_field np ho htT ht (K := 3448#u64) (by simp)
  have nC : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ C := fun o ho => node_ne_field np ho htT ht (K := 3464#u64) (by simp)
  have node1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s1 (L.nodeAt s1 (L.cpu s1) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [na s1 k1.1, k1.2]; exact o1 _ (nodeAt_aligned np ho h8) (nSr o ho)
  have node6 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s6 (L.nodeAt s6 (L.cpu s6) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    rw [na s6 k6.1, k6.2]
    exact o6 _ (nodeAt_aligned np ho h8) (nSr o ho) (nM o ho) (nP o ho) (nC o ho) (hNS o ho)
  -- `r`'s fields
  have rS : ∀ K : U64, K.val < 4096 → wa r K ≠ M := fun K hK => rt K 3440#u64 hK (by simp)
  have rP : ∀ K : U64, K.val < 4096 → wa r K ≠ P := fun K hK => rt K 3448#u64 hK (by simp)
  have rC : ∀ K : U64, K.val < 4096 → wa r K ≠ C := fun K hK => rt K 3464#u64 hK (by simp)
  have fr6 : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → wa r K ≠ stA r := fun K hK h => by
    rw [stA_eq]; exact field_ne hr hr hK (by simp) (fun _ => by simpa using h)
  have scr : L.mem s6 (scA r) = c := by
    rw [o6 _ aSc (by rw [scA_eq]; exact fr6 _ (by simp) (by simp)) (rS _ (by simp)) (rP _ (by simp)) (rC _ (by simp))
      (hRS _ (by simp)).1]
    exact hsc
  have ct : sched.cur_thread st s = ok r := by rw [cur_thread_ok, hcur]
  have fSt : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → wa t K ≠ stA r := fun K hK h => by
    rw [stA_eq]; exact field_ne ht hr hK (by simp) (fun e => absurd e hne)
  have rs1 : sched.set_thread_state st s r sched.TS_RESTART = ok s1 := by
    refine sched.set_thread_state.curRun (c := c) ?_ ?_ (Or.inr rfl) (wr_on aSr) ?_ hc0 ?_ ?_
    · exact (node1 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans hcur
    · exact (node1 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans hact
    · exact (o1 _ aSc (by rw [scA_eq]; exact fr6 _ (by simp) (by simp))).trans hsc
    · change L.mem s1 _ ≠ 0#u64
      rw [o1 _ hca (by rw [stA_eq]; exact (hCR 3328#u64 (by simp)).symm)]; exact hrm
    · change L.mem s1 (inqA r) &&& _ = _
      rw [o1 (inqA r) aQ (by rw [inqA_eq]; exact fr6 3592#u64 (by simp) (by simp))]; exact hq
  have rc : tcb.restart_caller st s = ok s1 := by unfold tcb.restart_caller; rw [ct, bind_ok]; exact rs1
  -- the facts at `s1`
  have hts1 : L.mem s1 (stA t) = sched.TS_INACTIVE := by
    rw [o1 _ (by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)) (by rw [stA_eq]; exact field_ne ht hr (by simp) (by simp) (fun e => absurd e hne))]
    exact hts
  have aAf : Aligned (affA t) := by rw [affA_eq]; exact field_aligned ht (by simp) (by simp)
  have nAf : affA t ≠ stA r := by rw [affA_eq]; exact fSt _ (by simp) (by simp)
  have nStC : ∀ w, w ≠ stA r → w = scCoreA sc ∨ w = sporA sc → True := fun _ _ _ => trivial
  have haff1 : L.mem s1 (affA t) = L.mem s1 (scCoreA sc) := by
    rw [o1 _ aAf nAf, o1 _ haC (by rw [stA_eq]; exact (hRS 3328#u64 (by simp)).2.1.symm)]; rw [haff0, hcore]
  have hsp1 : L.mem s1 (sporA sc) = 0#u64 := by
    rw [o1 _ haP (by rw [stA_eq]; exact (hRS 3328#u64 (by simp)).2.2.symm)]; exact hsp
  have e3 : slotIdx t 3#u64 = wa t 96#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := ht.fits; omega) (by simp), tw_val (by have := ht.fits; omega) (by simp)]; simp
  have e3' : wa (slotIdx t 3#u64) 8#u64 = wa t 104#u64 := by
    rw [e3]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, tw_val (by have := ht.fits; omega) (by simp),
      tw_val (by have := ht.fits; omega) (by simp)]
    have := ht.fits; simp [U64.size_def, U64.numBits]; omega
  have hfh1 : capA st s1 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    have hv : layout.tcb.SLOT_FAULT_HANDLER = 3#u64 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
    rw [hv] at hfh ⊢
    unfold capA at hfh ⊢
    rw [e3', e3] at hfh ⊢
    rw [o1 _ (field_aligned ht (by simp) (by simp)) (fSt _ (by simp) (by simp)),
      o1 _ (field_aligned ht (by simp) (by simp)) (fSt _ (by simp) (by simp))]
    exact hfh
  -- the decode
  have hx0 : tcb.extra { length := 2#u64, buf, call := false, slot, extra := ex } 0#usize = ok (some sa0) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h0
  have hx1 : tcb.extra { length := 2#u64, buf, call := false, slot, extra := ex } 1#usize = ok (some sa1) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h1
  have hx2 : tcb.extra { length := 2#u64, buf, call := false, slot, extra := ex } 2#usize = ok (some sa2) :=
    tcb.extra.of_arr _ _ _ (by simp) (by simp [hexv]) h2
  have arg0 : tcb.arg st s { length := 2#u64, buf, call := false, slot, extra := ex } 0#u64 = ok mcp := by
    unfold tcb.arg; rw [ct, bind_ok]; exact ha0
  have arg1 : tcb.arg st s { length := 2#u64, buf, call := false, slot, extra := ex } 1#u64 = ok 255#u64 := by
    unfold tcb.arg; rw [ct, bind_ok]; exact ha1
  have dsp := tcb.decode_set_sched_params.sspV (ar := ar) s s1 a (t := t) (r := r) (sc := sc) (n := n) (sa0 := sa0)
    (sa1 := sa1) (sa2 := sa2) (mcp := mcp) (prio := 255#u64) (m := m) { length := 2#u64, buf, call := false, slot, extra := ex }
    (by scalar_tac) hx0 hx1 hx2 hca0 hca1 hca2 arg0 arg1 hm hmc hpc hts hs0 hsctcb hsc0 rc hfh1 ht0 hts1 haff1 hsp1 ht
    hscb haT haC haP hOut
  have affv : obj.Tcb.affinity st t s = ok (L.cpu s) := by rw [rd_aff]; exact congrArg ok haff0
  have stall : smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    unfold smp.remote_tcb_stall
    rw [affv, bind_ok, L.cur_cpu_eq, bind_ok]
    simp [hvc]
  have dec : tcb.decode st ar s a 8#u64 t { length := 2#u64, buf, call := false, slot, extra := ex } = ok (.Ok (), s5, a) := by
    have hl : (8#u64 : U64) = fl4_abi.label.TCBSetSchedParams := by simp [fl4_abi.label.TCBSetSchedParams]
    unfold tcb.decode
    rw [stall, bind_ok]
    simp only [uncurry_apply_pair]
    iterate 11 rw [if_neg (by rw [hl]; lbl_neS)]
    rw [if_pos hl]
    exact dsp
  have di : syscall.decode_invocation st ar s a 8#u64 2#u64 slot (.Thread t) true false false false buf ex =
      ok (.Ok (), s5, a) := by
    unfold syscall.decode_invocation
    rw [ct, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    exact dec
  -- the running write
  have st5 : L.mem s5 (stA r) = sched.TS_RESTART := by
    have nZ : stA r ≠ Z := by rw [stA_eq]; exact (hRS 3328#u64 (by simp)).1
    have nC' : stA r ≠ C := by rw [stA_eq]; exact rt 3328#u64 3464#u64 (by simp) (by simp)
    have nP' : stA r ≠ P := by rw [stA_eq]; exact rP 3328#u64 (by simp)
    have nM' : stA r ≠ M := by rw [stA_eq]; exact rS 3328#u64 (by simp)
    rw [wr_off haT aSr nZ, wr_off aC aSr nC', wr_off aP aSr nP', wr_off aM aSr nM']
    exact wr_on aSr
  have rs6 : sched.set_thread_state st s5 r sched.TS_RUNNING = ok s6 := by
    refine sched.set_thread_state.curRun (c := c) ?_ ?_ (Or.inl rfl) (wr_on aSr) scr hc0 ?_ ?_
    · exact (node6 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans hcur
    · exact (node6 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans hact
    · change L.mem s6 _ ≠ 0#u64
      rw [o6 _ hca (by rw [stA_eq]; exact (hCR 3328#u64 (by simp)).symm) (hCT 3440#u64 (by simp)).symm
        (hCT 3448#u64 (by simp)).symm (hCT 3464#u64 (by simp)).symm hCS.symm]; exact hrm
    · change L.mem s6 (inqA r) &&& _ = _
      rw [o6 (inqA r) aQ (by rw [inqA_eq]; exact fr6 3592#u64 (by simp) (by simp)) (rS 3592#u64 (by simp))
        (rP 3592#u64 (by simp)) (rC 3592#u64 (by simp)) (hRS 3592#u64 (by simp)).1]; exact hq
  have hi : syscall.handle_invocation st ar s a false true false false cptr = ok (.Ok (), s6, a) := by
    have n4 : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    have state : obj.Tcb.state st r s5 = ok sched.TS_RESTART := by rw [rd_state, st5]
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hmi, bind_ok, hlk, bind_ok]
    try simp only
    rw [hc, bind_ok, hbuf, bind_ok, hex, bind_ok]
    try simp only
    rw [n4, if_neg (by scalar_tac), bind_ok]
    try simp only
    rw [di, bind_ok]
    simp [state, rs6]
  have creg : obj.Tcb.reg st r s layout.reg.REPLY = ok (L.mem s (wa (wa r layout.tcb.REGS)
      (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, L.read_eq]
  unfold syscall.dispatch_syscall
  rw [ct, bind_ok, hcap, bind_ok, creg, bind_ok, if_pos rfl, hi, bind_ok]
  have ai : syscall.after_invocation st ar s6 a (core.result.Result.Ok ()) = ok (true, s6, a) := by
    unfold syscall.after_invocation; rfl
  show (do let (_, s2, a2) ← syscall.after_invocation st ar s6 a (core.result.Result.Ok ()); ok (s2, a2)) = ok (s6, a)
  rw [ai, bind_ok]
  first | done | rfl

end d

end Fl4ProofsA64.P1.W7.R.ST
