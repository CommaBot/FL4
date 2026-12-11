import Fl4ProofsA64.P1.S1aSchedYieldEnt2
import Fl4ProofsA64.P3.A64BudgetWordsA
import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P3.S1aBudArch

/-!
P3 (aarch64, Wave 36 slot 5): **the whole `syscall.syscall … SysYield` success branch of the root `Yield` that switches to another thread** (`syscall.syscall.yield.switch_ok`, mainline step 8), in the state-predicate form
(`RunCtx … s ∧ Pre_yield ∧ message words ∧ ClockStill ⇒ the entry closes ∧ Post_yield`).

The entry prefix writes `FAULT_IP := NEXT_IP − 4` of the current thread `r`: `x` is the state after it, and `RunCtx` crosses it by `RunCtx.wrFip` (S4: `RunCtx` mentions no saved register); `FLAGS = 0` (`RunCtx.flags`) so `TRAP_SYSCALLS` is clear;
`SysYield` is in `[SYSCALL_MIN, SYSCALL_MAX]`; `ClockStill` (S4: `ar.now a = ok (CUR_TIME word, a1)`) at `x` and the head/amount words make `syscall.budget_ok = ok (true, x, a1)` (`budget_ok_true_of_words`; `NUM_DOMAINS = 1`; the domain-time word is the premise `hdt` (nonzero), with `hdtY` that the yield's writes do not change it).
Then `fast = false` runs `dispatch_syscall ; finish`, exactly `syscall.yield.switchV` (at `x`, arch state `a1`). `Pre_yield` (the invariants, SC and thread words) is stated at `x`, the state after the prefix, as S4's `rc_prefix` does.

* **`YieldExit`** (the exit, over the post-prefix state `x`): `t` is current and `Running`, its `NEXT_IP` word is the entry value of its `FAULT_IP`; `SchedQueuesInv` with `Q` after `QApp` and then `[r]` at `(cpu, 255)`; `CUR_SC = tsc`, `CONSUMED = REPROGRAM = ACTION = 0`;
  `t`'s `IN_QUEUES = 0`, `r`'s `Q_QUEUED`; `osc`'s `consumed` word `old + c`, head amount `old_head + old_tail`, tail amount `0`; the idle thread is unchanged (`idleW s' = idleW s`), `t`'s TCB words other than `NEXT_IP`/`STATE`/the scheduler links/`IN_QUEUES` are unchanged, and the core's `TIMER_MIN`/`RELEASE_HEAD` words stay `0`; so `t ≠ idle` becomes `curW s' ≠ idleW s'`.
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

/-- **The exit of a `Yield` that switches to `t`**, over the post-prefix state `s`; `K` is the offset of the word of `t` whose entry value is `t`'s `NEXT_IP` at the exit (`528` for a `Restart` thread, `512` for a `Running` one). -/
def YieldExitK (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap) (s s' : S)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (t osc tsc hi ti c K : U64) : Prop :=
  L.curW s' = t ∧ L.mem s' (stA t) = sched.TS_RUNNING ∧
  L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s (core.num.U64.wrapping_add t K) ∧
  SchedQueuesInv st T Cs Ω H s' (Function.update (QApp st s Q) (L.cpu s)
    (Function.update (QApp st s Q (L.cpu s)) 255#u64 [L.curW s])) R ∧
  L.mem s' (L.nodeA s layout.node.CUR_SC) = tsc ∧ L.mem s' (L.nodeA s layout.node.CONSUMED) = 0#u64 ∧
  L.actionW s' = 0#u64 ∧ L.mem s' (L.nodeA s layout.node.REPROGRAM) = 0#u64 ∧
  L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA (L.curW s)) = sched.Q_QUEUED ∧
  L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
    core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
  L.mem s' (raA osc hi) = core.num.U64.wrapping_add (L.mem s (raA osc hi)) (L.mem s (raA osc ti)) ∧
  L.mem s' (raA osc ti) = 0#u64 ∧ L.idleW s' = L.idleW s ∧
  L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
  (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
    K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 →
    L.mem s' (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K)) ∧
  L.mem s' (L.nodeA s layout.node.TIMER_MIN) = 0#u64 ∧ L.mem s' (L.nodeA s layout.node.RELEASE_HEAD) = 0#u64

/-- **The exit of the root `Yield` that switches to `t`** (module docstring), over the post-prefix state `s`. -/
def YieldExit (st : machine.Store S) [L : LawfulStore st] (T Cs Ω : Set U64) (H : Heap) (s s' : S)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (t osc tsc hi ti c : U64) : Prop :=
  YieldExitK st T Cs Ω H s s' Q R t osc tsc hi ti c 528#u64

end

local notation "wa" => core.num.U64.wrapping_add

/-- **`Post_yield`: the thread switched in satisfies `RunCtx0`** (module docstring; the thread has no IPC buffer requirement). `hflags`.. `hcn` are `t`'s own words at `x` (the yield writes none of them). -/
theorem YieldExitK.runCtx0 {T Cs Ω : Set U64} {H : Heap} {x s' : BS} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {t osc tsc hi ti c K cn : U64} (E : YieldExitK bst T Cs Ω H x s' Q R t osc tsc hi ti c K) (htT : t ∈ T)
    (htI : bL.idleW x ≠ t) (hflags : bL.mem x (wa t 3456#u64) = 0#u64) (hyld : bL.mem x (yieldA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hcn : capA bst x (slotIdx t 0#u64) = .CNode cn 13#u64 51#u64 0#u64)
    :
    RunCtx0 bst T t tsc cn s' := by
  obtain ⟨ecur, erun, -, einv, ecs, -, eact, erep, einq, -, -, -, -, eidle, eks, ecp, ek, etm, erh⟩ := E
  have hta : TcbAddr t := einv.tcbs t htT
  have nA : ∀ o, bL.nodeA s' o = bL.nodeA x o := fun o => by
    unfold LawfulStore.nodeA; rw [ecp, nodeAt_of_ksb eks]
  have kf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 → bL.mem s' (wa t K) = bL.mem x (wa t K) := ek
  have e0 : slotIdx t 0#u64 = wa t 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e8 : wa (slotIdx t 0#u64) 8#u64 = wa t 8#u64 := by
    rw [e0]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  have e2 : slotIdx t 2#u64 = wa t 64#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e72 : wa (slotIdx t 2#u64) 8#u64 = wa t 72#u64 := by
    rw [e2]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  refine
    { inT := htT
      taddr := hta
      cur := ecur
      nidle := ?_
      run := erun
      flags := ?_
      yld := ?_
      scw := ?_
      inq := einq
      cnode := ?_
      placed := einv.nodes _ einv.cur
      csc := ?_
      act := eact
      repr := ?_
      tmin := ?_
      rhd := ?_ }
  · rw [eidle]; exact htI
  · rw [kf 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hflags
  · rw [show yieldA t = wa t 3472#u64 from rfl, kf 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hyld
  · rw [show scA t = wa t 3464#u64 from rfl, kf 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hsc
  · unfold capA at hcn ⊢
    rw [e8, e0] at hcn ⊢
    rw [kf 0#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      kf 8#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hcn
  · unfold LawfulStore.cscW; rw [nA]; exact ecs
  · rw [nA]; exact erep
  · rw [nA]; exact etm
  · rw [nA]; exact erh

/-- **`YieldExitK.runCtx0` at `K = 528`.** -/
theorem YieldExit.runCtx0 {T Cs Ω : Set U64} {H : Heap} {x s' : BS} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {t osc tsc hi ti c cn : U64} (E : YieldExit bst T Cs Ω H x s' Q R t osc tsc hi ti c) (htT : t ∈ T)
    (htI : bL.idleW x ≠ t) (hflags : bL.mem x (wa t 3456#u64) = 0#u64) (hyld : bL.mem x (yieldA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hcn : capA bst x (slotIdx t 0#u64) = .CNode cn 13#u64 51#u64 0#u64)
    :
    RunCtx0 bst T t tsc cn s' :=
  YieldExitK.runCtx0 E htT htI hflags hyld hsc hcn

/-- **`Post_yield` with the IPC buffer**: `YieldExit.runCtx0` and the buffer facts of `t` (`hib`, `hcap`: `t`'s own words at `x`, which the yield does not write). -/
theorem YieldExitK.runCtx {T Cs Ω : Set U64} {H : Heap} {x s' : BS} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {t osc tsc hi ti c K cn ib : U64} (E : YieldExitK bst T Cs Ω H x s' Q R t osc tsc hi ti c K) (htT : t ∈ T)
    (htI : bL.idleW x ≠ t) (hflags : bL.mem x (wa t 3456#u64) = 0#u64) (hyld : bL.mem x (yieldA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hcn : capA bst x (slotIdx t 0#u64) = .CNode cn 13#u64 51#u64 0#u64)
    (hib : ∃ iv : U64, bL.mem x (wa t 3512#u64) = iv ∧ iv &&& 4095#u64 = 0#u64)
    (hcap : capA bst x (slotIdx t 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64) :
    RunCtx bst T t tsc cn ib s' := by
  have R0 := E.runCtx0 htT htI hflags hyld hsc hcn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, eidle, eks, ecp, ek, -, -⟩ := E
  have hta : TcbAddr t := R0.taddr
  have kf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 → K.val ≠ 3328 → K.val ≠ 3480 → K.val ≠ 3488 →
      K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 → bL.mem s' (wa t K) = bL.mem x (wa t K) := ek
  have e2 : slotIdx t 2#u64 = wa t 64#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e72 : wa (slotIdx t 2#u64) 8#u64 = wa t 72#u64 := by
    rw [e2]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  refine RunCtx.mk0 R0 ?_ ?_
  · obtain ⟨iv, h1, h2⟩ := hib
    exact ⟨iv, by rw [kf 3512#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h1, h2⟩
  · unfold capA at hcap ⊢
    rw [e72, e2] at hcap ⊢
    rw [kf 64#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      kf 72#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hcap

/-- **`YieldExitK.runCtx` at `K = 528`.** -/
theorem YieldExit.runCtx {T Cs Ω : Set U64} {H : Heap} {x s' : BS} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {t osc tsc hi ti c cn ib : U64} (E : YieldExit bst T Cs Ω H x s' Q R t osc tsc hi ti c) (htT : t ∈ T)
    (htI : bL.idleW x ≠ t) (hflags : bL.mem x (wa t 3456#u64) = 0#u64) (hyld : bL.mem x (yieldA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hcn : capA bst x (slotIdx t 0#u64) = .CNode cn 13#u64 51#u64 0#u64)
    (hib : ∃ iv : U64, bL.mem x (wa t 3512#u64) = iv ∧ iv &&& 4095#u64 = 0#u64)
    (hcap : capA bst x (slotIdx t 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64) :
    RunCtx bst T t tsc cn ib s' :=
  YieldExitK.runCtx E htT htI hflags hyld hsc hcn hib hcap

set_option maxHeartbeats 16000000 in
/-- **The whole `Yield` entry, success branch, root thread → another thread** (module docstring). -/
theorem syscall.syscall.yield.switch_ok0 {T Cs Ω Sg Ac : Set U64} {H : Heap} {s x : BS} {a : WA}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {zo zt : Nat} {osc tsc hi ti c t cn r ts K : U64}
    (hA : P0.ArchTotal AR1) (ctx : RunCtx0 bst T r osc cn s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (rr : RRSc bst x osc (bL.mem x (bL.nodeA x layout.node.CUR_TIME))) (clk : ClockStill (st := bst) AR1 a x)
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hB : BoundInv bst T Ac x) (hS : SgOK bst Ω Sg x)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs x y) (hq : SCq bst x Ω osc zo)
    (hidle : bL.mem x (bL.nodeA x layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead x osc = hi) (hti : bL.rtail x osc = ti)
    (hc : bL.mem x (bL.nodeA x layout.node.CONSUMED) = c) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : BudArchOK a x (fun m =>
      c.val ≤ (bL.mem x (raA osc hi)).val ∧ m.val ≤ (bL.mem x (raA osc hi)).val - c.val ∧
        m.val ≤ (wa (bL.mem x (raA osc hi)) (bL.mem x (raA osc ti))).val))
    (hQt : Q (bL.cpu x) 255#u64 = [t]) (htst : bL.mem x (stA t) = ts)
    (hK : (ts = sched.TS_RESTART ∧ K = 528#u64) ∨ (ts = sched.TS_RUNNING ∧ K = 512#u64))
    (htinq : bL.mem x (inqA t) = sched.Q_QUEUED) (hty : bL.mem x (yieldA t) = 0#u64) (htsc : bL.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    (hrp : bL.mem x (prioA r) = 255#u64) (hra : bL.mem x (affA r) = bL.cpu x)
    (htin : SCin bst x Ω tsc zt) (htr : bL.rperiod x tsc = 0#u64) (htact : bL.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW bst x osc hi ti w)
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW bst x osc hi ti (wa (bL.ksb x) layout.ks.DOMAIN_TIME)) (htI : bL.idleW x ≠ t) :
    syscall.syscall bst AR1 s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      YieldExitK bst T Cs Ω H x s' Q R t osc tsc hi ti c K ∧ bL.curW s' ≠ bL.idleW s' ∧
        WritesIn bst x s' (YieldW bst x Q osc hi ti t) ⦄ := by
  have ctxx : RunCtx0 bst T r osc cn x := hx ▸ ctx.wrFip _
  have hcx : bL.curW x = r := ctxx.cur
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, emb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hmbc, hge⟩ := hbud a1 hn mb emb
  have hosc : bL.mem x (bL.nodeA x layout.node.CUR_SC) = osc := ctxx.csc
  have hc' : bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = c := hc
  have hbo : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := T) (sc := osc) (h := hi) (amt := bL.mem x (raA osc hi)) (mb := mb) ctxx.placed hn rfl hosc
      hhi rfl emb (by rw [hc']; exact hcle) (by rw [hc']; exact hmbc)
  have c1 : ¬ ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by
    simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
  have hready : (bL.mem x (rtA osc hi)).val ≤ (bL.curTime x).val := by
    have := rr.rdy
    rw [hhi] at this
    exact UScalar.le_equiv _ _ |>.1 this
  have sv := syscall.yield.switchG (ts := ts) (K := K) (st := bst) (T := T) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (H := H) hA x a1
    (Q := Q) (R := R) (zo := zo) (zt := zt) (osc := osc) (tsc := tsc) (hi := hi) (ti := ti) (c := c) (m := mb) (t := t)
    h hB hS homega hosc hq rr.act hidle rr.per hhi hti (hhi ▸ hti ▸ rr.ht) hc (by rw [hcx]; exact ctxx.scw) hosc0
    (by rw [hcx]; exact ctxx.inq) (Or.inl (by rw [hcx]; exact ctxx.run)) ctxx.act emb hge hba hready hQt htst hK htinq hty
    htsc htsc0 hne hpt hat (by rw [hcx]; exact hrp) (by rw [hcx]; exact hra) htin htr htact htY
    ctxx.tmin ctxx.rhd hdt hdtY
  have n1 : ¬ (fl4_abi.syscall.SysYield < fl4_abi.syscall.SYSCALL_MIN) := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN]
  have n2 : ¬ (fl4_abi.syscall.SysYield > fl4_abi.syscall.SYSCALL_MAX) := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MAX]
  unfold syscall.syscall
  rw [cur_thread_ok, ctx.cur, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok, ut_set_regA]
  rw [← hx]
  simp only [bind_ok, flags_ok, hcx, ctxx.flags]
  simp only [c1, n1, n2, hbo]
  simp only [bind_ok, Std.bind_assoc, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, if_true]
  have key : (Std.bind (do let (s1, a1') ← syscall.dispatch_syscall bst AR1 x a1 fl4_abi.syscall.SysYield
                           syscall.finish bst AR1 s1 a1')
      fun p => (ok (false, p.1, p.2) : Result (Bool × BS × WA))) ⦃ _ s' _ =>
      YieldExitK bst T Cs Ω H x s' Q R t osc tsc hi ti c K ∧ bL.curW s' ≠ bL.idleW s' ∧
        WritesIn bst x s' (YieldW bst x Q osc hi ti t) ⦄ := by
    refine WP.spec_bind sv ?_
    rintro ⟨s', a'⟩ ⟨hW, hx⟩
    refine (WP.spec_ok _).2 ⟨hx, ?_, hW⟩
    obtain ⟨hcur, -, -, -, -, -, -, -, -, -, -, -, -, hid, -⟩ := hx
    rw [hcur, hid]
    exact fun e => htI e.symm
  simp only [Std.bind_assoc] at key
  exact key

/-- **`switch_ok0` at a `RunCtx` caller and a `Restart` target.** -/
theorem syscall.syscall.yield.switch_ok {T Cs Ω Sg Ac : Set U64} {H : Heap} {s x : BS} {a : WA}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {zo zt : Nat} {osc tsc hi ti c t cn ib r : U64}
    (hA : P0.ArchTotal AR1) (ctx : RunCtx bst T r osc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (rr : RRSc bst x osc (bL.mem x (bL.nodeA x layout.node.CUR_TIME))) (clk : ClockStill (st := bst) AR1 a x)
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hB : BoundInv bst T Ac x) (hS : SgOK bst Ω Sg x)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs x y) (hq : SCq bst x Ω osc zo)
    (hidle : bL.mem x (bL.nodeA x layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead x osc = hi) (hti : bL.rtail x osc = ti)
    (hc : bL.mem x (bL.nodeA x layout.node.CONSUMED) = c) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : BudArchOK a x (fun m =>
      c.val ≤ (bL.mem x (raA osc hi)).val ∧ m.val ≤ (bL.mem x (raA osc hi)).val - c.val ∧
        m.val ≤ (wa (bL.mem x (raA osc hi)) (bL.mem x (raA osc ti))).val))
    (hQt : Q (bL.cpu x) 255#u64 = [t]) (htst : bL.mem x (stA t) = sched.TS_RESTART)
    (htinq : bL.mem x (inqA t) = sched.Q_QUEUED) (hty : bL.mem x (yieldA t) = 0#u64) (htsc : bL.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    (hrp : bL.mem x (prioA r) = 255#u64) (hra : bL.mem x (affA r) = bL.cpu x)
    (htin : SCin bst x Ω tsc zt) (htr : bL.rperiod x tsc = 0#u64) (htact : bL.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW bst x osc hi ti w)
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW bst x osc hi ti (wa (bL.ksb x) layout.ks.DOMAIN_TIME)) (htI : bL.idleW x ≠ t) :
    syscall.syscall bst AR1 s a fl4_abi.syscall.SysYield false ⦃ _ s' _ =>
      YieldExit bst T Cs Ω H x s' Q R t osc tsc hi ti c ∧ bL.curW s' ≠ bL.idleW s' ∧
        WritesIn bst x s' (YieldW bst x Q osc hi ti t) ⦄ :=
  syscall.syscall.yield.switch_ok0 hA ctx.toRunCtx0 hx rr clk h hB hS homega hq hidle hhi hti hc hosc0 hba hbud hQt htst (Or.inl ⟨rfl, rfl⟩) htinq hty htsc htsc0 hne hpt hat hrp hra htin htr htact htY hdt hdtY htI

end

end Fl4ProofsA64.P3.Wit
