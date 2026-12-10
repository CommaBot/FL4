import Fl4ProofsA64.P1.S1aSchedYieldEnt2
import Fl4ProofsA64.P3.A64BudgetWordsA
import Fl4ProofsA64.P3.S1aRunCtx

/-!
P3 (aarch64, Wave 36 slot 5): **the whole `syscall.syscall … SysYield` success branch of the root `Yield` that switches to another thread** (`syscall.syscall.yield.switch_ok`, mainline step 8), in the state-predicate form
(`RunCtx … s ∧ Pre_yield ∧ message words ∧ ClockStill ⇒ the entry closes ∧ Post_yield`).

The entry prefix is the identity at a `RunCtx` state: `RunCtx.fip` says `FAULT_IP = NEXT_IP − 4`, so the `FAULT_IP` write rewrites the state with its own word (`bwr_self`); `FLAGS = 0` (`RunCtx.flags`) so `TRAP_SYSCALLS` is clear;
`SysYield` is in `[SYSCALL_MIN, SYSCALL_MAX]`; `ClockStill` (S4: `ar.now a = ok (CUR_TIME word, a1)`) and the head/amount words make `syscall.budget_ok = ok (true, s, a1)` (`budget_ok_true_of_words`; `NUM_DOMAINS = 1`, no domain-time word is read).
Then `fast = false` runs `dispatch_syscall ; finish`, exactly `syscall.yield.switchV` (at `x = s`, arch state `a1`).

* **`YieldExit`** (the exit, over the entry state `s`): `t` is current and `Running`, its `NEXT_IP` word is the entry value of its `FAULT_IP`; `SchedQueuesInv` with `Q` after `QApp` and then `[r]` at `(cpu, 255)`; `CUR_SC = tsc`, `CONSUMED = REPROGRAM = ACTION = 0`;
  `t`'s `IN_QUEUES = 0`, `r`'s `Q_QUEUED`; `osc`'s `consumed` word `old + c`, head amount `old_head + old_tail`, tail amount `0`; the idle thread is unchanged (`idleW s' = idleW s`), `t`'s TCB words other than `NEXT_IP`/`STATE`/the scheduler links/`IN_QUEUES` are unchanged, and the core's `TIMER_MIN`/`RELEASE_HEAD` words stay `0`;, so `t ≠ idle` becomes `curW s' ≠ idleW s'`.
* **`syscall.syscall.yield.switch_ok`**: `syscall.syscall bst AR1 s a SysYield false ⦃ _ s' _ => YieldExit … ⦄`.

Premises: the fields of `RunCtx` (S4), `RRSc` of `osc` (head ≠ tail, `head.time ≤ CUR_TIME`) and `ClockStill`; the `Pre_yield` increment (word values and queue contents at `s`: `t` in `Q cpu 255`, `Restart`, its SC `tsc` and the words of both SCs, the numbers `hbud`); `hdtY`/`htY` are address facts a witness computes from the layout. No [S].
`hbud` ([W]): `min_budget` (`2 * kernel_wcet_ticks`, a constant) is at most `head.amount − CONSUMED` and at most `head.amount + tail.amount`.
Not covered: `fast = true` (the `reply_recv` fast path); `TRAP_SYSCALLS` set; a clock that advanced (`ClockStill` only); an insufficient budget (the `charge_budget` branch of the check) or an expired domain; a non-round-robin SC for `r` or `t`; `head = tail`;
`Q cpu 255` other than `[t]`; `t` without an SC or on `osc`; `t = idle`; any queue other than `(cpu, 255)` is only preserved; the arch state after the step is not described. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **The exit of the root `Yield` that switches to `t`** (module docstring), over the entry state `s`. -/
def YieldExit (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap) (s s' : S)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (t osc tsc hi ti c : U64) : Prop :=
  L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
  L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s (core.num.U64.wrapping_add t 528#u64) ∧
  SchedQueuesInv st T Cs Ω H s' (Function.update (QApp st s Q) (L.cpu s)
    (Function.update (QApp st s Q (L.cpu s)) 255#u64 [L.curW s])) R ∧
  L.mem s' (L.nodeA s layout.node.CUR_SC) = tsc ∧ L.mem s' (L.nodeA s layout.node.CONSUMED) = 0#u64 ∧
  L.actionW s' = 0#u64 ∧ L.mem s' (L.nodeA s layout.node.REPROGRAM) = 0#u64 ∧
  L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA (L.curW s)) = sched.Q_QUEUED ∧
  L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
    core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
  L.mem s' (raA osc hi) = core.num.U64.wrapping_add (L.mem s (raA osc hi)) (L.mem s (raA osc ti)) ∧
  L.mem s' (raA osc ti) = 0#u64 ∧ L.idleW s' = L.idleW s ∧
  (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
    K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 →
    L.mem s' (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K)) ∧
  L.mem s' (L.nodeA s layout.node.TIMER_MIN) = 0#u64 ∧ L.mem s' (L.nodeA s layout.node.RELEASE_HEAD) = 0#u64

end

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 16000000 in
/-- **The whole `Yield` entry, success branch, root thread → another thread** (module docstring). -/
theorem syscall.syscall.yield.switch_ok {T Cs Ω Sg Ac : Set U64} {H : Heap} {s : BS} {a : WA}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {zo zt : Nat} {osc tsc hi ti c t cn ib : U64}
    (hA : P0.ArchTotal AR1) (ctx : RunCtx bst T (bL.curW s) osc cn ib s)
    (rr : RRSc bst s osc (bL.mem s (bL.nodeA s layout.node.CUR_TIME))) (clk : ClockStill (st := bst) AR1 a s)
    (h : SchedQueuesInv bst T Cs Ω H s Q R) (hB : BoundInv bst T Ac s) (hS : SgOK bst Ω Sg s)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs s y) (hq : SCq bst s Ω osc zo)
    (hidle : bL.mem s (bL.nodeA s layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead s osc = hi) (hti : bL.rtail s osc = ti)
    (hc : bL.mem s (bL.nodeA s layout.node.CONSUMED) = c) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : ∀ (a1 : WA) (m : U64), sporadic.min_budget AR1 a1 = ok m →
      c.val ≤ (bL.mem s (raA osc hi)).val ∧ m.val ≤ (bL.mem s (raA osc hi)).val - c.val ∧
        m.val ≤ (wa (bL.mem s (raA osc hi)) (bL.mem s (raA osc ti))).val)
    (hQt : Q (bL.cpu s) 255#u64 = [t]) (htst : bL.mem s (stA t) = sched.TS_RESTART)
    (htinq : bL.mem s (inqA t) = sched.Q_QUEUED) (hty : bL.mem s (yieldA t) = 0#u64) (htsc : bL.mem s (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem s (prioA t) = 255#u64) (hat : bL.mem s (affA t) = bL.cpu s)
    (hrp : bL.mem s (prioA (bL.curW s)) = 255#u64) (hra : bL.mem s (affA (bL.curW s)) = bL.cpu s)
    (htin : SCin bst s Ω tsc zt) (htr : bL.rperiod s tsc = 0#u64) (htact : bL.rmax s tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW bst s osc hi ti w)
    (hdt : bL.mem s (wa (bL.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW bst s osc hi ti (wa (bL.ksb s) layout.ks.DOMAIN_TIME)) (htI : bL.idleW s ≠ t) :
    syscall.syscall bst AR1 s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      YieldExit bst T Cs Ω H s s' Q R t osc tsc hi ti c ∧ bL.curW s' ≠ bL.idleW s' ⦄ := by
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, emb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hmbc, hge⟩ := hbud a1 mb emb
  have hosc : bL.mem s (bL.nodeA s layout.node.CUR_SC) = osc := ctx.csc
  have hc' : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.CONSUMED) = c := hc
  have hbo : syscall.budget_ok bst AR1 s a = ok (true, s, a1) :=
    budget_ok_true_of_words (T := T) (sc := osc) (h := hi) (amt := bL.mem s (raA osc hi)) (mb := mb) ctx.placed hn rfl hosc
      hhi rfl emb (by rw [hc']; exact hcle) (by rw [hc']; exact hmbc)
  have fid : bL.wr s (Endp.regA (bL.curW s) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA (bL.curW s) layout.reg.NEXT_IP)) 4#u64) = s := by
    rw [show Endp.regA (bL.curW s) layout.reg.FAULT_IP = regWA (bL.curW s) layout.reg.FAULT_IP from rfl, ← ctx.fip]
    exact bwr_self s _
  have c1 : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
    simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
  have hready : (bL.mem s (rtA osc hi)).val ≤ (bL.curTime s).val := by
    have := rr.rdy
    rw [hhi] at this
    exact UScalar.le_equiv _ _ |>.1 this
  have sv := syscall.yield.switchV (st := bst) (T := T) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (H := H) hA s a1
    (Q := Q) (R := R) (zo := zo) (zt := zt) (osc := osc) (tsc := tsc) (hi := hi) (ti := ti) (c := c) (m := mb) (t := t)
    h hB hS homega hosc hq rr.act hidle rr.per hhi hti (hhi ▸ hti ▸ rr.ht) hc ctx.scw hosc0 ctx.inq
    (Or.inl ctx.run) ctx.act emb hge hba hready hQt htst htinq hty htsc htsc0 hne hpt hat hrp hra htin htr htact htY
    ctx.tmin ctx.rhd hdt hdtY
  unfold syscall.syscall
  rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok, ut_set_regA]
  rw [fid]
  simp only [bind_ok, flags_ok, ctx.flags]
  have n1 : ¬ (fl4_abi.syscall.SysYield < fl4_abi.syscall.SYSCALL_MIN) := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN]
  have n2 : ¬ (fl4_abi.syscall.SysYield > fl4_abi.syscall.SYSCALL_MAX) := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MAX]
  simp only [c1, n1, n2, hbo]
  simp only [bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
  have key : (Std.bind (do let (s1, a1') ← syscall.dispatch_syscall bst AR1 s a1 fl4_abi.syscall.SysYield
                           syscall.finish bst AR1 s1 a1')
      fun p => (ok (false, p.1, p.2) : Result (Bool × BS × WA))) ⦃ _ s' _ =>
      YieldExit bst T Cs Ω H s s' Q R t osc tsc hi ti c ∧ bL.curW s' ≠ bL.idleW s' ⦄ := by
    refine WP.spec_bind sv ?_
    rintro ⟨s', a'⟩ hx
    refine (WP.spec_ok _).2 ⟨hx, ?_⟩
    obtain ⟨hcur, -, -, -, -, -, -, -, -, -, -, -, -, hid, -⟩ := hx
    rw [hcur, hid]
    exact fun e => htI e.symm
  simp only [Std.bind_assoc] at key
  exact key

end

end Fl4ProofsA64.P3.Wit
