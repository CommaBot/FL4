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

end

end Fl4ProofsA64.P1.W7.R.ST
