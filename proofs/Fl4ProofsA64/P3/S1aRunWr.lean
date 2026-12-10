import Fl4ProofsA64.P1.S1aSchedWrResRun
import Fl4ProofsA64.P1.S1aSchedYieldEnt
import Fl4ProofsA64.P1.S1aSchedYieldVal
import Fl4ProofsA64.P3.A64BudgetWordsA
import Fl4ProofsA64.P3.S1aRunStab
import Fl4ProofsA64.P3.S1aRunMsg
import Fl4ProofsA64.P3.S1aCfgDec

/-!
P3 (aarch64, Wave 36 slot 3): **main-line step 6, `Send` of `TCBWriteRegisters` with `resume` (PC and SP) to the new thread `t`**,
in the state-predicate form: `RunCtx s ∧ Pre_wr x ∧ message words ∧ ClockStill ⇒ the entry returns ∧ RunCtx y ∧ Post_wr`,
where `x` is the state after the entry prefix's one write (`FAULT_IP := NEXT_IP − 4` of the caller `r`).

**`Pre_wr` (all at `x`) and where a run gets each fact**:
* the invoked slot holds `Thread t`: step 3's `Post` (the new Thread cap), kept by the write sets of steps 4 and 5;
* `t`: `Inactive`, in no queue, no bound VCPU, this core, the current domain: step 3 (the zeroed new TCB);
* `t`: priority `255`, `SC = tsc`, `tsc`'s thread `= t`: step 4's exit;
* `tsc`: `rmax ≠ 0`, not sporadic, head time `≤ CUR_TIME`, head amount at least the minimum budget: step 2's `Post_cfg`,
  kept by steps 3 and 4 (step 4 writes only `tsc`'s thread word);
* the caller: `RunCtx`, priority `255`, its SC's budget words; the core's `DOMAIN_TIME ≠ 0`.
No capability slot of `t` is read, so it does not matter that step 5 has filled its CSpace and VSpace slots.

**`Post_wr`**: `RunCtx` holds again; the ready queue `(cpu, 255)` is `[t]`; `t` is in `Restart`, queued, with `FAULT_IP = NEXT_IP =`
the caller's `X4` and `SP_EL0 =` its `X5`; `CONSUMED` unchanged; every TCB word other than the state, fault, saved-register and
queue words, every word of `Ω` (the SchedContexts), the node words below offset 136 other than `0`, `16`, `120`, `128`, the kernel
base and the core are unchanged.
**Not carried, supplied by the run relation's chain at step 7** (`yield.switch_ok`'s premises): `BoundInv`, `SgOK`, the placement of
`Ω` (`homega`), `SCq` of the SchedContexts; the `DOMAIN_TIME` word.

Premises: hypotheses only (`hdt` and the address facts are for the witness to compute); [W] `hmin`: the minimum budget fits both
heads. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A saved-register word of a thread, by its offset. -/
theorem rc_regWA_eq {r i K : U64} (hr : TcbAddr r) (hi : i.val < 384) (hK : K.val = 256 + 8 * i.val) :
    regWA r i = wa r K := by
  apply UScalar.eq_of_val_eq
  have e : (regWA r i).val = r.val + 256 + 8 * i.val := Fl4ProofsA64.P1.regA_val hr hi
  rw [e, Endp.tw_val hr (by omega)]; omega

/-- With no extra caps the lookup returns the empty array. -/
theorem rc_extra0 {S : Type _} (st : machine.Store S) (s : S) (c buf : U64) (info : msginfo.MessageInfo)
    (h0 : info.extra_caps = 0#u64) : ipc.lookup_extra_caps st s c buf info = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  unfold ipc.lookup_extra_caps
  split
  · rfl
  have body : ipc.lookup_extra_caps_loop.body st s c buf 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  rw [h0]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [body, bind_ok]

set_option maxHeartbeats 8000000 in
/-- **Main-line step 6** (module docstring). -/
theorem rc_writeRegsResume {T Cs Ω : Set U64} {H : Heap} {s x : BS} {a : WA} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r rsc cn ib t tsc cptr slot flags hi amt thi : U64} {info : msginfo.MessageInfo}
    (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    -- the clock and the caller's budget
    (clk : ClockStill (st := bst) AR1 a x) (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hcle : (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val)
    -- the queues
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hq : Q (bL.cpu x) 255#u64 = [])
    -- the message
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr) (hmi : msg.msg_info bst x r = ok info)
    (hlbl : info.label = fl4_abi.label.TCBWriteRegisters) (hlen : 4 ≤ info.length.val) (hec : info.extra_caps = 0#u64)
    (hX2 : bL.mem x (regWA r layout.reg.X2) = flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hX3 : bL.mem x (regWA r layout.reg.X3) = 2#u64)
    -- the invoked slot
    (hcptr : cptr.val < 8192) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) (hslot : slot.val = cn.val + 32 * cptr.val)
    (hc : capA bst x slot = .Thread t)
    -- the caller
    (hrsc0 : rsc ≠ 0#u64) (hractive : bL.mem x (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    (hpr : bL.mem x (prioA r) = 255#u64) (har : bL.mem x (affA r) = bL.cpu x)
    -- the thread being resumed
    (ht : t ∈ T) (tne : t ≠ r) (hvcpu : bL.mem x (wa t 3664#u64) = 0#u64)
    (hst : bL.mem x (stA t) = sched.TS_INACTIVE) (hinq : bL.mem x (inqA t) = 0#u64)
    (hsc : bL.mem x (scA t) = tsc) (hsc0 : tsc ≠ 0#u64) (hbound : bL.mem x (scTcbA tsc) = t)
    (hactive : bL.mem x (maxA tsc) ≠ 0#u64) (hnsp : bL.mem x (sporA tsc) = 0#u64)
    (hΩ : scTcbA tsc ∈ Ω ∧ maxA tsc ∈ Ω ∧ sporA tsc ∈ Ω)
    (haff : bL.mem x (affA t) = bL.cpu x) (hpt : bL.mem x (prioA t) = 255#u64)
    (hdom : bL.mem x (domA t) = bL.mem x (wa (bL.ksb x) layout.ks.CUR_DOMAIN))
    -- its SchedContext is ready with a sufficient budget
    (hthi : bL.rhead x tsc = thi) (hringΩ : headA tsc ∈ Ω ∧ rtA tsc thi ∈ Ω ∧ raA tsc thi ∈ Ω)
    (hrdy : (bL.mem x (rtA tsc thi)).val ≤ (bL.curTime x).val)
    -- the minimum budget (an arch constant) fits what is left of the caller's head and the new SchedContext's head
    (hmin : ∀ (a1 : WA) (m : U64), sporadic.min_budget AR1 a1 = ok m →
      m.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ∧ m.val ≤ (bL.mem x (raA tsc thi)).val)
    -- the core
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64) :
    syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false ⦃ b y _ => b = false ∧ RunCtx bst T r rsc cn ib y ∧
      SchedQueuesInv bst T Cs Ω H y (Function.update Q (bL.cpu x) (Function.update (Q (bL.cpu x)) 255#u64 [t])) R ∧
      bL.mem y (stA t) = sched.TS_RESTART ∧ bL.mem y (inqA t) = sched.Q_QUEUED ∧
      bL.mem y (wa t 528#u64) = bL.mem x (wa r 288#u64) ∧ bL.mem y (wa t 512#u64) = bL.mem x (wa r 288#u64) ∧
      bL.mem y (wa t 504#u64) = bL.mem x (wa r 296#u64) ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = bL.mem x (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) ∧
      (∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3376 → K.val ≠ 504 → K.val ≠ 512 →
        K.val ≠ 528 → (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 →
        bL.mem y (wa z K) = bL.mem x (wa z K)) ∧
      (∀ w ∈ Ω, bL.mem y w = bL.mem x w) ∧
      (∀ o : U64, o.val < 136 → o.val % 8 = 0 → (o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) →
        bL.mem y (bL.nodeAt x (bL.cpu x) o) = bL.mem x (bL.nodeAt x (bL.cpu x) o)) ∧
      bL.ksb y = bL.ksb x ∧ bL.cpu y = bL.cpu x ⦄ := by
  have ctxx : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hta : TcbAddr r := ctx.taddr
  have htt : TcbAddr t := h.tcbs t ht
  have hrT : r ∈ T := ctx.inT
  have hN := h.nodes _ h.cur
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hmbc, hsuf⟩ := hmin a1 mb hmb
  -- the prefix, in the value lemma's form
  have e528 : Endp.regA r layout.reg.FAULT_IP = wa r 528#u64 :=
    rc_regWA_eq hta (by simp [layout.reg.FAULT_IP]) (by simp [layout.reg.FAULT_IP])
  have e512 : regWA r layout.reg.NEXT_IP = wa r 512#u64 :=
    rc_regWA_eq hta (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])
  have hs1 : x = bL.wr s (wa r 528#u64) (core.num.U64.wrapping_sub (bL.mem s (wa r 512#u64)) 4#u64) := by
    rw [hx, e528, e512]
  have htrap : ∀ f, obj.Tcb.flags bst r x = ok f → f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64 := by
    intro f hf
    rw [flags_ok] at hf
    rw [← okinj hf, ctxx.flags]
    simp [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
  have hbud : syscall.budget_ok bst AR1 x a = ok (true, x, a1) :=
    budget_ok_true_of_words (T := T) (sc := rsc) (h := hi) (amt := amt) (mb := mb) ctxx.placed hn rfl ctxx.csc hhi
      (by rw [← hamt]; rfl) hmb hcle hmbc
  have hlk := rc_lookupSlot ctxx.cnode hcn hcptr hslot
  have hcapT : obj.Slot.cap bst slot x = ok (.Thread t) := by rw [capA_eq, hc]
  have hflags : msg.syscall_arg bst x r ib 0#u64 = ok flags := by
    rw [rc_syscallArg_reg (r := layout.reg.X2) (by simp) (by first | rfl | (unfold msg.msg_register; rfl) | simp [msg.msg_register]), hX2]
  have hcount : msg.syscall_arg bst x r ib 1#u64 = ok 2#u64 := by
    rw [rc_syscallArg_reg (r := layout.reg.X3) (by simp) (by first | rfl | (unfold msg.msg_register; rfl) | simp [msg.msg_register]), hX3]
  -- the registers and restart writes keep the SchedContext words and the clock
  generalize ey : resumeWr bst (bL.wr (wrRegs2 bst x r t) (wa t 512#u64) (bL.mem (wrRegs2 bst x r t) (wa t 528#u64))) t = y0
  have aSr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned htt (by simp) (by simp)
  have a528 : Aligned (wa t 528#u64) := field_aligned htt (by simp) (by simp)
  have a504 : Aligned (wa t 504#u64) := field_aligned htt (by simp) (by simp)
  have a512 : Aligned (wa t 512#u64) := field_aligned htt (by simp) (by simp)
  have aF : Aligned (faultA t) := field_aligned (K := 3376#u64) htt (by simp) (by simp)
  have W : WritesIn bst x y0 (fun b => b = stA r ∨ b = wa t 528#u64 ∨ b = wa t 504#u64 ∨ b = wa t 512#u64 ∨
      b = faultA t ∨ b = stA t) := by
    rw [← ey]
    unfold resumeWr wrRegs2
    refine ((((((writesIn_wr aSr).trans (writesIn_wr a528)).trans (writesIn_wr a504)).trans (writesIn_wr a512)).trans
      (writesIn_wr aF)).trans (writesIn_wr aSt)).mono fun b hb => ?_
    rcases hb with (((((e | e) | e) | e) | e) | e) <;> simp [e]
  have keepY : ∀ b, Aligned b → (∀ K : U64, K.val < 4096 → b ≠ wa r K ∧ b ≠ wa t K) → bL.mem y0 b = bL.mem x b := by
    intro b hb hn'
    refine W.mem_eq hb ?_
    rintro (e | e | e | e | e | e)
    · rw [stA_eq] at e; exact (hn' 3328#u64 (by simp)).1 e
    · exact (hn' 528#u64 (by simp)).2 e
    · exact (hn' 504#u64 (by simp)).2 e
    · exact (hn' 512#u64 (by simp)).2 e
    · exact (hn' 3376#u64 (by simp)).2 e
    · rw [stA_eq] at e; exact (hn' 3328#u64 (by simp)).2 e
  have keepΩ : ∀ w ∈ Ω, bL.mem y0 w = bL.mem x w := fun w hw =>
    keepY w (h.omega w hw).1 fun K hK =>
      ⟨fun e => out_ne_field (h.omega w hw) hrT hta hK (by rw [e]),
       fun e => out_ne_field (h.omega w hw) ht htt hK (by rw [e])⟩
  have hnodeY : ∀ o, bL.nodeA y0 o = bL.nodeA x o := fun o => by
    unfold LawfulStore.nodeA; rw [W.2.1, nodeAt_of_ksb W.1]
  have timeY : bL.curTime y0 = bL.curTime x := by
    unfold LawfulStore.curTime
    rw [hnodeY]
    have hv : layout.node.CUR_TIME.val < 4288 ∧ layout.node.CUR_TIME.val % 8 = 0 := by simp [layout.node.CUR_TIME]
    exact keepY _ (nodeAt_aligned hN hv.1 hv.2) fun K hK =>
      ⟨node_ne_field hN hv.1 hrT hta hK, node_ne_field hN hv.1 ht htt hK⟩
  have headY : bL.rhead y0 tsc = thi := by
    rw [← hthi]; unfold LawfulStore.rhead; exact keepΩ _ hringΩ.1
  have hready : sporadic.ready bst y0 tsc = ok true :=
    sporadic.ready.true_of y0 tsc (by rw [headY, keepΩ _ hringΩ.2.1, timeY]; exact hrdy)
  have hsuff : sporadic.sufficient bst AR1 y0 a1 tsc 0#u64 = ok true :=
    sporadic.sufficient.of_amount y0 a1 tsc hmb (by rw [headY, keepΩ _ hringΩ.2.2]; exact hsuf)
  subst ey
  refine WP.spec_mono (syscall.syscall.writeRegsResume.runF (ar := AR1) (T := T) (Cs := Cs) (Ω := Ω) (H := H) Wit2.ar1_total
    s x a a1 (Or.inl rfl) (r := r) (t := t) (sc := tsc) (rsc := rsc) (flags := flags) (cptr := cptr) (buf := ib)
    (r1 := { slot := slot, bits_left := 0#u64 }) (info := info) (e := ipc.NO_EXTRA_CAPS) (Q := Q) (R := R)
    ctx.cur hs1 htrap hbud h ctxx.cur hcap hmi hlk hcapT (rc_ipcBuffer ctxx) (rc_extra0 bst x r ib info hec) hlbl hlen
    hflags hbit hcount (Or.inl ctxx.run) ctxx.scw hrsc0 ctxx.inq hractive hrΩ hpr har ctxx.yld ht tne hvcpu hst hinq hsc
    hsc0 hbound hactive hnsp hΩ hready hsuff hdom haff hpt ctxx.act (fun e => ctxx.nidle e.symm) ctxx.tmin ctxx.rhd hdt
    ctxx.repr ctxx.csc hq) ?_
  rintro ⟨b, y, a'⟩ ⟨eb, cur, act, inv, stt, str, itq, irq, f528, f512, f504, cs, rep, cons, F1, F2, F3, ks, cp⟩
  have kr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val < 504 ∨ K.val = 3456 ∨ K.val = 3464 ∨ K.val = 3472 ∨ K.val = 3512) → bL.mem y (wa r K) = bL.mem x (wa r K) :=
    fun K hK h8 hr => F1 r hrT K hK h8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have nA : ∀ o, bL.nodeA y o = bL.nodeAt x (bL.cpu x) o := fun o => by
    unfold LawfulStore.nodeA; rw [cp, nodeAt_of_ksb ks]
  have e0 : slotIdx r 0#u64 = wa r 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e8 : wa (slotIdx r 0#u64) 8#u64 = wa r 8#u64 := by
    rw [e0]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  have e2 : slotIdx r 2#u64 = wa r 64#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e72 : wa (slotIdx r 2#u64) 8#u64 = wa r 72#u64 := by
    rw [e2]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  have nodeK : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → (o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) →
      bL.mem y (bL.nodeA y o) = bL.mem x (bL.nodeA x o) := fun o a b c => by
    rw [nA]; exact F3 o a b c
  have RY : RunCtx bst T r rsc cn ib y := by
    refine
      { inT := hrT
        taddr := hta
        cur := cur
        nidle := ?_
        run := str
        flags := ?_
        yld := ?_
        scw := ?_
        inq := irq
        cnode := ?_
        ibv := ?_
        ibcap := ?_
        placed := inv.nodes _ inv.cur
        csc := ?_
        act := act
        repr := ?_
        tmin := ?_
        rhd := ?_ }
    · have e : bL.idleW y = bL.idleW x :=
        nodeK layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
          (by simp [layout.node.IDLE_THREAD])
      rw [e]; exact ctxx.nidle
    · rw [kr 3456#u64 (by simp) (by simp) (by simp)]; exact ctxx.flags
    · rw [show yieldA r = wa r 3472#u64 from rfl, kr 3472#u64 (by simp) (by simp) (by simp)]; exact ctxx.yld
    · rw [show scA r = wa r 3464#u64 from rfl, kr 3464#u64 (by simp) (by simp) (by simp)]; exact ctxx.scw
    · have hc0 := ctxx.cnode
      unfold capA at hc0 ⊢
      rw [e8, e0] at hc0 ⊢
      rw [kr 0#u64 (by simp) (by simp) (by simp), kr 8#u64 (by simp) (by simp) (by simp)]
      exact hc0
    · obtain ⟨iv, h1, h2⟩ := ctxx.ibv
      exact ⟨iv, by rw [kr 3512#u64 (by simp) (by simp) (by simp)]; exact h1, h2⟩
    · have hc2 := ctxx.ibcap
      unfold capA at hc2 ⊢
      rw [e72, e2] at hc2 ⊢
      rw [kr 64#u64 (by simp) (by simp) (by simp), kr 72#u64 (by simp) (by simp) (by simp)]
      exact hc2
    · unfold LawfulStore.cscW; rw [nA]; exact cs
    · rw [nA]; exact rep
    · rw [nodeK layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (by simp [layout.node.TIMER_MIN])]
      exact ctxx.tmin
    · rw [nodeK layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        (by simp [layout.node.RELEASE_HEAD])]
      exact ctxx.rhd
  exact ⟨eb, RY, inv, stt, itq, f528, f512, f504, cons, F1, F2, F3, ks, cp⟩

end

end Fl4ProofsA64.P3
