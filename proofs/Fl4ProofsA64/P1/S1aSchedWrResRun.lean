import Fl4ProofsA64.P1.S1aSchedWrRegs2
import Fl4ProofsA64.P1.S1aActUtFin2
import Fl4ProofsA64.P1.S1aEntryW25S5Np

/-!
P1 (aarch64, Wave 36 slot 3): **the values after a whole `Send` / `NBSend` of `TCBWriteRegisters` with `resume`** (success path).

`syscall.syscall.writeRegsResume.run`: the caller `r` (priority 255) writes PC and SP of an `Inactive` thread `t` (priority 255)
and resumes it. The run goes: the entry prefix writes `r`'s `FAULT_IP`; the budget check passes; the lookups give `t`'s Thread
cap; the decode is `decode_write_registers.resumeV2`; `r` returns to `Running` (no reply for `Send`); `schedule` is
`appendPickV`; `activate_thread` and `vcpu::check` do nothing. At the exit `r` is current and `Running`, the ready queue
`(cpu, 255)` is `[t]`, `t` is in `Restart` with `FAULT_IP = NEXT_IP =` the caller's `X4` and `SP_EL0 =` its `X5`, the scheduler
action is resume-current, `CUR_SC` is the caller's SC, `REPROGRAM = 0` and `CONSUMED` is unchanged.

This is a value leaf for a witness: it is independent of how the entry is put into the run relation.

**Premises**: [P] `P0.ArchTotal`; the queue invariant and plain facts about words of `s₁`, the state after the prefix's one write;
the lookups as equations at `s₁`; the budget check as the equation `budget_ok … s₁ a = ok (true, s₁, a₁)` (on the witness store
`budget_ok_true_of_words` gives it); `hready` / `hsuff` on the state after the register and `restart` writes. All are [V?] until
the witness of main-line step 7 supplies them. No [S].
**Not covered**: `Call` (it replies), the fast path, any error or preemption path, other register counts. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type} {ar : machine.Arch A}

/-- `decode_invocation` on a Thread cap with the `WriteRegisters` label, for a target on this core without a VCPU, is
`decode_write_registers` on the unchanged state. -/
theorem syscall.decode_invocation.writeRegs_eq (s : S) (a : A) {t lbl len slot buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (blk call don : Bool)
    (hcore : L.mem s (affA t) = L.cpu s) (hvcpu : L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hl : lbl = fl4_abi.label.TCBWriteRegisters) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don false buf extra =
      tcb.decode_write_registers st ar s a t { length := len, buf, call, slot, extra } := by
  have stall : smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    unfold smp.remote_tcb_stall
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.affinity.spec s t) fun _ e => e.trans hcore), bind_ok, L.cur_cpu_eq,
      bind_ok]
    have ne : (L.cpu s != L.cpu s) = false := by simp
    simp only [ne, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    rw [eq_of_spec_fd (WP.spec_mono (vcpu.bound.spec s t) fun _ e => e.trans hvcpu), bind_ok]
    simp
  have n : ∀ x : U64, fl4_abi.label.TCBWriteRegisters.val ≠ x.val → ¬ lbl = x := fun x h e =>
    h (by rw [← hl, e])
  have n1 : ¬ lbl = fl4_abi.label.TCBSetPACKeys := n _ (by
    simp [fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetPACKeys, core.num.U64.MAX, U64.rMax])
  have n2 : ¬ lbl = fl4_abi.label.TCBSetHighVSpace := n _ (by
    simp [fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetHighVSpace, core.num.U64.MAX, U64.rMax])
  have n3 : ¬ lbl = fl4_abi.label.TCBSetEPTRoot := n _ (by
    simp [fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax])
  have n4 : ¬ lbl = fl4_abi.label.TCBReadRegisters := n _ (by
    simp [fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBReadRegisters, core.num.U64.MAX, U64.rMax])
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold tcb.decode
  rw [stall, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos hl]

/-- The words `Send` / `NBSend` of `WriteRegisters(resume)` may write, from the state `s` after the entry prefix: the
caller's state word, `t`'s state, fault and saved-register words, this core's scheduler action, and what `schedule` writes
when it appends `t` to the ready queue (`AppendPickW`). -/
def WrResW (st : machine.Store S) [L : LawfulStore st] (s : S) (r t b : U64) : Prop :=
  b = stA r ∨ b = core.num.U64.wrapping_add t 528#u64 ∨ b = core.num.U64.wrapping_add t 504#u64 ∨
    b = core.num.U64.wrapping_add t 512#u64 ∨ b = faultA t ∨ b = stA t ∨
    b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ AppendPickW st s r t b

set_option maxHeartbeats 2000000 in
/-- **`Send` / `NBSend` of `WriteRegisters` with `resume`: the values at the exit and what is kept**: every TCB word other than
the state, fault, saved-register and queue words; every word of `Ω`; the node words below offset 136 other than 0, 16, 120 and
128; the kernel base and the core; and all of it as one write set, `WrResW`. (`run` is the projection without these.) -/
theorem syscall.syscall.writeRegsResume.runF (hA : P0.ArchTotal ar) (s s1 : S) (a a1 : A) {number : Std.I64}
    (hnum : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    {r t sc rsc flags cptr buf : U64} {r1 info}
    {e : Aeneas.Std.Array obj.Slot 3#usize} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    -- the prefix
    (hcur0 : L.curW s = r)
    (hs1 : s1 = L.wr s (core.num.U64.wrapping_add r 528#u64)
      (core.num.U64.wrapping_sub (L.mem s (core.num.U64.wrapping_add r 512#u64)) 4#u64))
    (htrap : ∀ f, obj.Tcb.flags st r s1 = ok f → f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64)
    (hbud : syscall.budget_ok st ar s1 a = ok (true, s1, a1))
    -- the lookups
    (h : SchedQueuesInv st T Cs Ω H s1 Q R) (hcur : L.curW s1 = r)
    (hcptr : obj.Tcb.reg st r s1 layout.reg.CAP = ok cptr) (hinfo : msg.msg_info st s1 r = ok info)
    (hlk : cspace.lookup_slot st s1 r cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s1 = ok (.Thread t))
    (hbuf : msg.lookup_ipc_buffer st s1 false r = ok buf)
    (hex : ipc.lookup_extra_caps st s1 r buf info = ok (core.result.Result.Ok e))
    (hlbl : info.label = fl4_abi.label.TCBWriteRegisters) (hlen : 4 ≤ info.length.val)
    (hflags : msg.syscall_arg st s1 r buf 0#u64 = ok flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hcount : msg.syscall_arg st s1 r buf 1#u64 = ok 2#u64)
    -- the caller
    (hrrun : Runnable (L.mem s1 (stA r))) (hrsc : L.mem s1 (scA r) = rsc) (hrsc0 : rsc ≠ 0#u64)
    (hrinq : L.mem s1 (inqA r) = 0#u64) (hractive : L.mem s1 (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    (hpr : L.mem s1 (prioA r) = 255#u64) (har : L.mem s1 (affA r) = L.cpu s1)
    (hyield : L.mem s1 (yieldA r) = 0#u64)
    -- the thread being resumed
    (ht : t ∈ T) (tne : t ≠ r) (hvcpu : L.mem s1 (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hst : L.mem s1 (stA t) = sched.TS_INACTIVE) (hinq : L.mem s1 (inqA t) = 0#u64)
    (hsc : L.mem s1 (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s1 (scTcbA sc) = t)
    (hactive : L.mem s1 (maxA sc) ≠ 0#u64) (hnsp : L.mem s1 (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st (L.wr (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 528#u64))) t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st (L.wr (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 528#u64))) t) a1 sc 0#u64 = ok true)
    (hdom : L.mem s1 (domA t) = L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) layout.ks.CUR_DOMAIN))
    (haff : L.mem s1 (affA t) = L.cpu s1) (hpt : L.mem s1 (prioA t) = 255#u64)
    -- the core
    (hres : L.actionW s1 = 0#u64) (hnidle : r ≠ L.idleW s1)
    (htm : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hrep : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) = 0#u64)
    (hcsc : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_SC) = rsc)
    (hq : Q (L.cpu s1) 255#u64 = []) :
    syscall.syscall st ar s a number false ⦃ b s' _ => b = false ∧ L.curW s' = r ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s1) (Function.update (Q (L.cpu s1)) 255#u64 [t])) R ∧
      L.mem s' (stA t) = sched.TS_RESTART ∧ L.mem s' (stA r) = sched.TS_RUNNING ∧
      L.mem s' (inqA t) = sched.Q_QUEUED ∧ L.mem s' (inqA r) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add t 528#u64) = L.mem s1 (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s1 (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 504#u64) = L.mem s1 (core.num.U64.wrapping_add r 296#u64) ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.CUR_SC) = rsc ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.CONSUMED) = L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CONSUMED) ∧
      (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3376 → K.val ≠ 504 → K.val ≠ 512 →
        K.val ≠ 528 → (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 →
        L.mem s' (core.num.U64.wrapping_add y K) = L.mem s1 (core.num.U64.wrapping_add y K)) ∧
      (∀ b ∈ Ω, L.mem s' b = L.mem s1 b) ∧
      (∀ o : U64, o.val < 136 → o.val % 8 = 0 → (o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) →
        L.mem s' (L.nodeAt s1 (L.cpu s1) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o)) ∧
      L.ksb s' = L.ksb s1 ∧ L.cpu s' = L.cpu s1 ∧ WritesIn st s1 s' (WrResW st s1 r t) ∧
      L.mem s' (faultA t) = 0#u64 ⦄ := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have hra := h.tcbs r hrT
  have hta := h.tcbs t ht
  have hN := h.nodes _ h.cur
  have asr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have t0 : t ≠ 0#u64 := fun e => hta.ne0 (by rw [e]; rfl)
  have r0 : (0#u64 &&& sched.Q_RELEASE) = 0#u64 := by simp [sched.Q_RELEASE]
  have run : Runnable sched.TS_RUNNING := Or.inl rfl
  have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
  -- the decode
  obtain ⟨len, elen, h4⟩ : ∃ len, (if info.length > msg.N_MSG_REGISTERS then
        if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length else ok info.length) = ok len ∧ 4 ≤ len.val := by
    have m4 : msg.N_MSG_REGISTERS.val = 4 := by simp [msg.N_MSG_REGISTERS]
    split
    · split
      · exact ⟨_, rfl, by omega⟩
      · exact ⟨_, rfl, hlen⟩
    · exact ⟨_, rfl, hlen⟩
  have harg : ∀ (c : tcb.Ctx), c.buf = buf → ∀ i v, msg.syscall_arg st s1 r buf i = ok v → tcb.arg st s1 c i = ok v := by
    intro c hc i v hv
    unfold tcb.arg
    rw [cur_thread_ok, bind_ok, hcur, hc]; exact hv
  obtain ⟨⟨x, s2, a2⟩, edec, hp⟩ := W7.R.ST.specEx (tcb.decode_write_registers.resumeV2 (ar := ar) s1 a1
    { length := len, buf, call := false, slot := r1.slot, extra := e } (r := r) (flags := flags) h hcur ht tne h4
    (harg _ rfl _ _ hflags) hbit (harg _ rfl _ _ hcount) hrrun hrsc hrsc0 (by rw [hrinq]; exact r0) hractive hrΩ
    hst hinq hsc hsc0 hbound hactive hnsp hΩ hready hsuff hdom haff hres)
  simp only [WP.uncurry'_pair] at hp
  obtain ⟨ex, -, h2, cur2, act2, st2, sr2, f528, f512, f504, w2, ft2⟩ := hp
  -- `r` returns to `Running`
  generalize e3 : L.wr s2 (stA r) sched.TS_RUNNING = s3
  have w23 : WritesIn st s2 s3 (· = stA r) := by rw [← e3]; exact writesIn_wr asr
  have W : WritesIn st s1 s3 (fun b => b = stA r ∨ b = core.num.U64.wrapping_add t 528#u64 ∨
      b = core.num.U64.wrapping_add t 504#u64 ∨ b = core.num.U64.wrapping_add t 512#u64 ∨ b = faultA t ∨ b = stA t ∨
      b = L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) :=
    (w2.trans w23).mono fun b hb => hb.elim id Or.inl
  have sr3 : L.mem s3 (stA r) = sched.TS_RUNNING := by rw [← e3]; exact L.mem_wr_same asr
  have h3 : SchedQueuesInv st T Cs Ω H s3 Q R := by
    have nb : ¬ Blocked (L.mem s2 (stA r)) := by rw [sr2]; exact not_blocked_restart
    have nbr : ¬ Blocked sched.TS_RUNNING := by
      simp [Blocked, sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]
    rw [← e3]
    exact (inv_set_state h2 hrT nbr (Or.inr nb) ⟨fun _ _ _ _ _ => run, fun _ _ _ => run, fun _ => run⟩).congrX empty_congr
  have fk : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3376 → K.val ≠ 504 →
      K.val ≠ 512 → K.val ≠ 528 → L.mem s3 (core.num.U64.wrapping_add y K) = L.mem s1 (core.num.U64.wrapping_add y K) := by
    intro y hy K hK hK8 n1 n2 n3 n4 n5
    have hya := h.tcbs y hy
    have ne : ∀ z, TcbAddr z → ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val →
        core.num.U64.wrapping_add y K ≠ core.num.U64.wrapping_add z K' := by
      intro z hz K' hK' hne e'
      have ev := congrArg UScalar.val e'
      by_cases hyz : y = z
      · subst hyz; rw [field_val hya hK, field_val hya hK'] at ev; omega
      · exact tcb_fields_ne hya hz hyz hK hK' ev
    refine W.mem_eq (field_aligned hya hK hK8) ?_
    rintro (e' | e' | e' | e' | e' | e' | e')
    · rw [stA_eq] at e'; exact ne r hra 3328#u64 (by simp) (by simpa using n1) e'
    · exact ne t hta 528#u64 (by simp) (by simpa using n5) e'
    · exact ne t hta 504#u64 (by simp) (by simpa using n3) e'
    · exact ne t hta 512#u64 (by simp) (by simpa using n4) e'
    · exact ne t hta 3376#u64 (by simp) (by simpa using n2) e'
    · rw [stA_eq] at e'; exact ne t hta 3328#u64 (by simp) (by simpa using n1) e'
    · exact node_ne_field hN (by rw [act_val]; omega) hy hya hK e'.symm
  have outT : ∀ b, Aligned b → (∀ y ∈ T, ∀ K : U64, K.val < 4096 → (core.num.U64.wrapping_add y K).val ≠ b.val) →
      b ≠ L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION → L.mem s3 b = L.mem s1 b := by
    intro b hb hn hna
    refine W.mem_eq hb ?_
    rintro (e' | e' | e' | e' | e' | e' | e')
    · exact hn r hrT 3328#u64 (by simp) (by rw [e', stA_eq])
    · exact hn t ht 528#u64 (by simp) (by rw [e'])
    · exact hn t ht 504#u64 (by simp) (by rw [e'])
    · exact hn t ht 512#u64 (by simp) (by rw [e'])
    · exact hn t ht 3376#u64 (by simp) (by rw [e']; rfl)
    · exact hn t ht 3328#u64 (by simp) (by rw [e', stA_eq])
    · exact hna e'
  have om : ∀ b ∈ Ω, L.mem s3 b = L.mem s1 b := fun b hb =>
    outT b (h.omega b hb).1 (fun y hy K hK => out_ne_field (h.omega b hb) hy (h.tcbs y hy) hK)
      (fun e' => (out_ne_node (h.omega b hb) h.cur hN (o := layout.node.SCHED_ACTION) (by rw [act_val]; omega)) (by rw [e']))
  have node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem s3 (L.nodeAt s1 (L.cpu s1) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := fun o ho h8 hne =>
    outT _ (nodeAt_aligned hN ho h8) (fun y hy K hK e' =>
      node_ne_field hN ho hy (h.tcbs y hy) hK (UScalar.eq_of_val_eq e').symm)
      (nodeAt_ne hN ho (by rw [act_val]; omega) (by rw [act_val]; exact hne))
  have c3 : L.cpu s3 = L.cpu s1 := W.2.1
  have k3 : L.ksb s3 = L.ksb s1 := W.1
  have nd : ∀ o, L.nodeAt s3 (L.cpu s3) o = L.nodeAt s1 (L.cpu s1) o := fun o => by rw [c3, nodeAt_of_ksb k3]
  have cur3 : L.curW s3 = r := by
    unfold LawfulStore.curW
    rw [nd, node _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega)]; exact hcur
  have idle3 : L.idleW s3 = L.idleW s1 := by
    unfold LawfulStore.idleW
    rw [nd, node _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega)]
  have act3 : L.actionW s3 = t := by
    unfold LawfulStore.actionW
    rw [nd]
    refine (w23.mem_eq (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])) fun e' => ?_).trans ?_
    · rw [stA_eq] at e'; exact node_ne_field hN (by rw [act_val]; omega) hrT hra (by simp) e'
    · have := act2
      unfold LawfulStore.actionW at this
      rwa [w2.2.1, nodeAt_of_ksb w2.1] at this
  have st3 : L.mem s3 (stA t) = sched.TS_RESTART := by
    refine (w23.mem_eq (by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)) fun e' => ?_).trans st2
    rw [stA_eq, stA_eq] at e'
    exact tcb_fields_ne hta hra tne (by simp) (by simp) (congrArg UScalar.val e')
  have treg : ∀ K : U64, K.val < 3328 → K.val % 8 = 0 →
      L.mem s3 (core.num.U64.wrapping_add t K) = L.mem s2 (core.num.U64.wrapping_add t K) := by
    intro K hK hK8
    refine w23.mem_eq (field_aligned hta (by omega) hK8) fun e' => ?_
    rw [stA_eq] at e'
    exact tcb_fields_ne hta hra tne (by omega) (by simp) (congrArg UScalar.val e')
  have eset : sched.set_thread_state st s2 r sched.TS_RUNNING = ok s3 := by
    unfold sched.set_thread_state sched.schedule_tcb
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec s2 r _) fun _ e' => e'.trans e3), bind_ok, cur_thread_ok,
      bind_ok, cur3]
    have eqr : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq r r = ok true := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp
    have eac : sched.action st s3 = ok t := eq_of_spec_fd (WP.spec_mono (sched.action.spec s3) fun _ e' => e'.trans act3)
    simp only [eqr, eac, res0, t0, bind_ok, ↓reduceIte]
  have einv : ∀ blk : Bool, syscall.handle_invocation st ar s1 a1 false blk false false cptr =
      ok (core.result.Result.Ok (), s3, a2) := by
    intro blk
    have estate : obj.Tcb.state st r s2 = ok sched.TS_RESTART :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s2 r) fun _ e' => e'.trans sr2)
    unfold syscall.handle_invocation
    rw [cur_thread_ok, bind_ok, hcur, hinfo, bind_ok, hlk, bind_ok]
    dsimp only
    rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
    dsimp only
    rw [elen, bind_ok,
      syscall.decode_invocation.writeRegs_eq s1 a1 blk false false haff hvcpu hlbl, edec, bind_ok]
    try dsimp only
    rw [ex]
    simp only [Aeneas.Std.uncurry_apply_pair, estate, eset, bind_ok, Bool.false_eq_true, ↓reduceIte]
  -- the dispatch
  obtain ⟨rep, erep, -⟩ := W7.R.ST.specEx (obj.Tcb.reg.spec (st := st) s1 r layout.reg.REPLY)
  have edisp : syscall.dispatch_syscall st ar s1 a1 number = ok (s3, a2) := by
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, bind_ok, hcur, hcptr, bind_ok, erep, bind_ok]
    rcases hnum with rfl | rfl
    · simp only [↓reduceIte, einv, syscall.after_invocation, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    · have ne : fl4_abi.syscall.SysNBSend ≠ fl4_abi.syscall.SysSend := by
        simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
      simp only [ne, ↓reduceIte, einv, syscall.after_invocation, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  -- `schedule`
  have inq3 : ∀ y ∈ T, L.mem s3 (inqA y) = L.mem s1 (inqA y) := fun y hy =>
    fk y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have sc3 : ∀ y ∈ T, L.mem s3 (scA y) = L.mem s1 (scA y) := fun y hy =>
    fk y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have pr3 : ∀ y ∈ T, L.mem s3 (prioA y) = L.mem s1 (prioA y) := fun y hy =>
    fk y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have af3 : ∀ y ∈ T, L.mem s3 (affA y) = L.mem s1 (affA y) := fun y hy =>
    fk y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have dt3 : L.mem s3 (core.num.U64.wrapping_add (L.ksb s3) layout.ks.DOMAIN_TIME) ≠ 0#u64 := by
    have d : layout.ks.DOMAIN_TIME.val = 16 := by simp [layout.ks.DOMAIN_TIME]
    have hv := ks_val h (o := layout.ks.DOMAIN_TIME) (by rw [d]; omega)
    rw [k3, outT _ (ks_aligned h (by rw [d]; omega) (by rw [d])) (fun y hy K hK e' => by
      rw [field_val (h.tcbs y hy) hK, hv, d] at e'; have := h.ksOut y hy; omega)
      (fun e' => by
        have ev := congrArg UScalar.val e'
        rw [hv, d, nodeAt_val hN (by rw [act_val]; omega)] at ev
        simp only [LawfulStore.nodeBase] at ev; omega)]
    exact hdt
  have nk : ∀ (o : U64) (v : U64), o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
      L.mem s1 (L.nodeAt s1 (L.cpu s1) o) = v → L.mem s3 (L.nodeAt s3 (L.cpu s3) o) = v := fun o v ho h8 hne e' => by
    rw [nd, node o ho h8 hne]; exact e'
  have tmv : layout.node.TIMER_MIN.val = 112 := by simp [layout.node.TIMER_MIN]
  have rhv : layout.node.RELEASE_HEAD.val = 64 := by simp [layout.node.RELEASE_HEAD]
  have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have csv : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  obtain ⟨⟨s4, a3⟩, esch, hp4⟩ := W7.R.ST.specEx (sched.schedule.appendPickV (ar := ar) hA s3 a2 (r := r) (t := t)
    (sc := rsc) h3
    (nk _ _ (by rw [tmv]; omega) (by rw [tmv]) (by rw [tmv]; omega) htm)
    (nk _ _ (by rw [rhv]; omega) (by rw [rhv]) (by rw [rhv]; omega) hrh) dt3
    (nk _ _ (by rw [rpv]; omega) (by rw [rpv]) (by rw [rpv]; omega) hrep) cur3 (by rw [idle3]; exact hnidle)
    (by rw [sr3]; exact run) ((inq3 r hrT).trans hrinq) ((sc3 r hrT).trans hrsc) hrsc0 (by rw [om _ hrΩ]; exact hractive)
    (nk _ _ (by rw [csv]; omega) (by rw [csv]) (by rw [csv]; omega) hcsc) act3 ht tne (by rw [st3]; exact runnable_restart)
    ((inq3 t ht).trans hinq) ((pr3 r hrT).trans hpr) ((pr3 t ht).trans hpt) (by rw [c3, af3 r hrT]; exact har)
    (by rw [c3, af3 t ht]; exact haff) (by rw [c3]; exact hq))
  simp only [WP.uncurry'_pair] at hp4
  obtain ⟨cur4, act4, h4q, it4, ir4, cs4, w4⟩ := hp4
  rw [c3] at h4q
  have hN3 := h3.nodes _ h3.cur
  have kf : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) → K.val ≠ 3592 →
      L.mem s4 (core.num.U64.wrapping_add y K) = L.mem s3 (core.num.U64.wrapping_add y K) := fun y hy K a b c d =>
    AppendPickW.keep_field w4 h3.tcbs hrT ht hN3 hy a b c d
  have kn : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → (o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) →
      L.mem s4 (L.nodeAt s1 (L.cpu s1) o) = L.mem s3 (L.nodeAt s1 (L.cpu s1) o) := fun o a b c => by
    rw [← nd]; exact AppendPickW.keep_node w4 h3.tcbs hrT ht hN3 a b c
  have sr4 : L.mem s4 (stA r) = sched.TS_RUNNING := by
    rw [stA_eq, kf r hrT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact sr3
  have st4 : L.mem s4 (stA t) = sched.TS_RESTART := by
    rw [stA_eq, kf t ht _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact st3
  have y4 : L.mem s4 (yieldA r) = 0#u64 :=
    (kf r hrT _ (by simp) (by simp) (by simp) (by simp)).trans
      ((fk r hrT _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hyield)
  have eact : sched.activate_thread st ar s4 a3 = ok (s4, a3) :=
    sched.activate_thread.id_running a3 (by rw [cur4]; exact y4) (by rw [cur4]; exact sr4)
  have echk : vcpu.check st ar s4 a3 r = ok (s4, a3) := by
    unfold vcpu.check
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s4 r) fun _ e' => e'.trans sr4), bind_ok]
    have ne : (sched.TS_RUNNING != sched.TS_RUNNING_VM) = true := by
      simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
    simp only [ne, ↓reduceIte]
  have efin : syscall.finish st ar s3 a2 = ok (s4, a3) := by
    unfold syscall.finish
    simp only [esch, eact, cur_thread_ok, cur4, echk, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  -- the entry
  have nip : layout.reg.NEXT_IP.val = 32 := by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]
  have fip : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have enext : obj.Tcb.reg st r s layout.reg.NEXT_IP = ok (L.mem s (core.num.U64.wrapping_add r 512#u64)) :=
    obj.Tcb.reg.val s hra (by rw [nip]; omega) (by rw [nip]; rfl)
  have ewr : ∀ v, obj.Tcb.set_reg st r s layout.reg.FAULT_IP v = ok (L.wr s (core.num.U64.wrapping_add r 528#u64) v) := -- audit:sat-ok proved have, not a premise
    fun v => obj.Tcb.set_reg.val s hra (by rw [fip]; omega) (by rw [fip]; rfl)
  obtain ⟨f, ef, -⟩ := W7.R.ST.specEx (P0.obj.Tcb.flags.p0 st r s1 L.total)
  have trap : (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by rw [htrap f ef]; simp
  have range : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with rfl | rfl <;>
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have erun : syscall.syscall st ar s a number false = ok (false, s4, a3) := by
    unfold syscall.syscall
    rw [cur_thread_ok, bind_ok, hcur0, enext, bind_ok]
    simp only [lift, bind_ok]
    rw [ewr, bind_ok, ← hs1, ef, bind_ok]
    simp only [bind_ok, trap, Bool.false_eq_true, ↓reduceIte, if_neg range.1, if_neg range.2, hbud, edisp, efin,
      bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  rw [erun]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  have tr : ∀ K : U64, K.val < 3328 → K.val % 8 = 0 →
      L.mem s4 (core.num.U64.wrapping_add t K) = L.mem s2 (core.num.U64.wrapping_add t K) := fun K hK hK8 =>
    (kf t ht K (by omega) hK8 (by omega) (by omega)).trans (treg K hK hK8)
  have ft4 : L.mem s4 (faultA t) = 0#u64 := by
    have af : Aligned (faultA t) := field_aligned hta (K := 3376#u64) (by simp) (by simp)
    refine (kf t ht 3376#u64 (by simp) (by simp) (by simp) (by simp)).trans
      ((w23.mem_eq af fun e' => ?_).trans ft2)
    have ev : (core.num.U64.wrapping_add t 3376#u64).val = (core.num.U64.wrapping_add r 3328#u64).val := by
      rw [show core.num.U64.wrapping_add t 3376#u64 = faultA t from rfl, ← stA_eq]
      exact congrArg UScalar.val e'
    exact tcb_fields_ne hta hra tne (K := 3376#u64) (K' := 3328#u64) (by simp) (by simp) ev
  refine ⟨trivial, cur4, act4, h4q, st4, sr4, it4, ir4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w4.1.trans k3,
    w4.2.1.trans c3, ?_, ft4⟩
  · rw [tr _ (by simp) (by simp)]; exact f528
  · rw [tr _ (by simp) (by simp)]; exact f512
  · rw [tr _ (by simp) (by simp)]; exact f504
  · rw [← nd]; exact cs4
  · rw [kn _ (by rw [rpv]; omega) (by rw [rpv]) (by rw [rpv]; omega), node _ (by rw [rpv]; omega) (by rw [rpv])
      (by rw [rpv]; omega)]
    exact hrep
  · rw [kn _ (by rw [cnv]; omega) (by rw [cnv]) (by rw [cnv]; omega), node _ (by rw [cnv]; omega) (by rw [cnv])
      (by rw [cnv]; omega)]
  · intro y hy K hK hK8 n1 n2 n3 n4 n5 n6 n7
    exact (kf y hy K hK hK8 n6 n7).trans (fk y hy K hK hK8 n1 n2 n3 n4 n5)
  · exact fun b hb => (AppendPickW.keep_omega w4 h3 hrT ht hb).trans (om b hb)
  · intro o ho h8 hne
    exact (kn o ho h8 hne).trans (node o (by omega) h8 hne.2.1)
  · have eA : AppendPickW st s3 r t = AppendPickW st s1 r t := by
      funext b
      unfold AppendPickW LawfulStore.NodeOf
      simp only [c3, nodeAt_of_ksb k3]
    rw [eA] at w4
    refine (W.trans w4).mono fun b hb => ?_
    unfold WrResW
    rcases hb with (e | e | e | e | e | e | e) | e <;> simp only [e, true_or, or_true]

/-- **`Send` / `NBSend` of `WriteRegisters` with `resume`: the values at the exit** (module docstring). -/
theorem syscall.syscall.writeRegsResume.run (hA : P0.ArchTotal ar) (s s1 : S) (a a1 : A) {number : Std.I64}
    (hnum : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    {r t sc rsc flags cptr buf : U64} {r1 info}
    {e : Aeneas.Std.Array obj.Slot 3#usize} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    -- the prefix
    (hcur0 : L.curW s = r)
    (hs1 : s1 = L.wr s (core.num.U64.wrapping_add r 528#u64)
      (core.num.U64.wrapping_sub (L.mem s (core.num.U64.wrapping_add r 512#u64)) 4#u64))
    (htrap : ∀ f, obj.Tcb.flags st r s1 = ok f → f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64)
    (hbud : syscall.budget_ok st ar s1 a = ok (true, s1, a1))
    -- the lookups
    (h : SchedQueuesInv st T Cs Ω H s1 Q R) (hcur : L.curW s1 = r)
    (hcptr : obj.Tcb.reg st r s1 layout.reg.CAP = ok cptr) (hinfo : msg.msg_info st s1 r = ok info)
    (hlk : cspace.lookup_slot st s1 r cptr = ok (core.result.Result.Ok r1))
    (hcap : obj.Slot.cap st r1.slot s1 = ok (.Thread t))
    (hbuf : msg.lookup_ipc_buffer st s1 false r = ok buf)
    (hex : ipc.lookup_extra_caps st s1 r buf info = ok (core.result.Result.Ok e))
    (hlbl : info.label = fl4_abi.label.TCBWriteRegisters) (hlen : 4 ≤ info.length.val)
    (hflags : msg.syscall_arg st s1 r buf 0#u64 = ok flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hcount : msg.syscall_arg st s1 r buf 1#u64 = ok 2#u64)
    -- the caller
    (hrrun : Runnable (L.mem s1 (stA r))) (hrsc : L.mem s1 (scA r) = rsc) (hrsc0 : rsc ≠ 0#u64)
    (hrinq : L.mem s1 (inqA r) = 0#u64) (hractive : L.mem s1 (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    (hpr : L.mem s1 (prioA r) = 255#u64) (har : L.mem s1 (affA r) = L.cpu s1)
    (hyield : L.mem s1 (yieldA r) = 0#u64)
    -- the thread being resumed
    (ht : t ∈ T) (tne : t ≠ r) (hvcpu : L.mem s1 (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hst : L.mem s1 (stA t) = sched.TS_INACTIVE) (hinq : L.mem s1 (inqA t) = 0#u64)
    (hsc : L.mem s1 (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s1 (scTcbA sc) = t)
    (hactive : L.mem s1 (maxA sc) ≠ 0#u64) (hnsp : L.mem s1 (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st (L.wr (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 528#u64))) t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st (L.wr (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s1 r t) (core.num.U64.wrapping_add t 528#u64))) t) a1 sc 0#u64 = ok true)
    (hdom : L.mem s1 (domA t) = L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) layout.ks.CUR_DOMAIN))
    (haff : L.mem s1 (affA t) = L.cpu s1) (hpt : L.mem s1 (prioA t) = 255#u64)
    -- the core
    (hres : L.actionW s1 = 0#u64) (hnidle : r ≠ L.idleW s1)
    (htm : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s1 (core.num.U64.wrapping_add (L.ksb s1) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hrep : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) = 0#u64)
    (hcsc : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_SC) = rsc)
    (hq : Q (L.cpu s1) 255#u64 = []) :
    syscall.syscall st ar s a number false ⦃ b s' _ => b = false ∧ L.curW s' = r ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s1) (Function.update (Q (L.cpu s1)) 255#u64 [t])) R ∧
      L.mem s' (stA t) = sched.TS_RESTART ∧ L.mem s' (stA r) = sched.TS_RUNNING ∧
      L.mem s' (inqA t) = sched.Q_QUEUED ∧ L.mem s' (inqA r) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add t 528#u64) = L.mem s1 (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s1 (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 504#u64) = L.mem s1 (core.num.U64.wrapping_add r 296#u64) ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.CUR_SC) = rsc ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (L.nodeAt s1 (L.cpu s1) layout.node.CONSUMED) = L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CONSUMED) ⦄ :=
  WP.spec_mono (syscall.syscall.writeRegsResume.runF hA s s1 a a1 hnum hcur0 hs1 htrap hbud h hcur hcptr hinfo hlk hcap hbuf hex hlbl hlen hflags hbit hcount hrrun hrsc hrsc0 hrinq hractive hrΩ hpr har hyield ht tne hvcpu hst hinq hsc hsc0 hbound hactive hnsp hΩ hready hsuff hdom haff hpt hres hnidle htm hrh hdt hrep hcsc hq)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end

end Fl4ProofsA64.P1
