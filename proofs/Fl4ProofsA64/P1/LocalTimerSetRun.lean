/-
# P1 (AArch64): `TCB_SetTimer` beside the serial gate (line p2a64t)

`localtimer.handle_set_timer_local` (fl4-sync's `local_set_timer`, a `TCB_SetTimer` invocation by `SysCall`)
over `Fl4CoreA64`; the x86_64 statements of `P1/LocalTimer.lean`, re-proved over AArch64's general path:

* `set_timer_local_same` (x86_64 `set_timer_local_same`): an accepted entry ends where
  `syscall.handle_syscall … SysCall` ends, given `BXI` and `CnOff` [J] at the entry state, fl4-sync's
  contract `hL` [J] (the general CSpace lookup of the `CAP` register finds a slot holding `Thread target`)
  and `target ∈ T`. The general path: the same `FAULT_IP` write (`NEXT_IP - 4`, register 34 at offset 528)
  and `update_timestamp` (`lvr_prefix`); the flags read at the `FAULT_IP`-written state (the write misses
  them, so x86_64's `hflag` hypothesis is not needed); `budget_ok` passes without writing
  (`check_budget_restart_suf`); `handle_invocation` reads the same message info, finds the same slot and cap
  (`lookup_slot_keep`, `found_cap_keep`), no extra caps (`lec_none`); `remote_tcb_stall` stalls nothing
  (`target`'s affinity is this core and it has no bound VCPU: `set_timer_target_facts`, `stall_none`, both
  words kept by the prefix, `lt_tcbK`); the decode's `SetTimer` arm (`decode_set_timer`) reads the same two
  message registers (`syscall_arg_reg`), restarts the caller and runs the same `timer.insert`, which writes
  only timer words (`timer.insert.foot`), so the caller is still `Restart` and the reply arm runs as the
  local entry's; `after_invocation` passes; `finish`.
* `set_timer_local_decline` (x86_64 `set_timer_local_decline`): the entry state, or `LocalPre` (AArch64's,
  `NEXT_IP - 4`) with `RoT` (`SysCall` in the native range).
* `set_timer_local_triple`: the general entry's postconditions on the accepted results.

Named premises: `CnOff` [J] (`P1/LocalVcpuKeep.lean`), `hL` [J] (fl4-sync's `lookup_slot_locked` contract,
as x86_64). Other hypotheses: `BXI` at the entry state, `target ∈ T`, Arch totality.
-/
import Fl4ProofsA64.P1.LocalTimerSet
import Fl4ProofsA64.P1.LocalTimerBase
import Fl4ProofsA64.P1.QueueEntry
import Fl4ProofsA64.P1.QueueInvoke
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

/-- The tail of an accepted `handle_set_timer_local` (both deadline arms; the extraction's text). -/
def stTail (s2 : S) (a1 : A) (t target dl bd : U64) : Result (Bool × S × A) :=
  do
    let s3 ← sched.set_thread_state st s2 t sched.TS_RESTART
    let s4 ← timer.insert st s3 target dl bd
    let s5 ← msg.reply_success_empty st s4 t
    let s6 ← sched.set_thread_state st s5 t sched.TS_RUNNING
    let (s7, a2) ← sched.schedule st ar s6 a1
    let (s8, a3) ← sched.activate_thread st ar s7 a2
    let t1 ← sched.cur_thread st s8
    let (s9, a4) ← vcpu.check st ar s8 a3 t1
    ok (true, s9, a4)

/-- The tail returns `true`. -/
theorem stTail_true {s2 : S} {a1 : A} {t target dl bd : U64} {r : Bool × S × A}
    (h : stTail (st := st) ar s2 a1 t target dl bd = ok r) : r.1 = true := by
  unfold stTail at h
  obtain ⟨s3, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, -, h⟩ := bind_eq_ok h
  obtain ⟨s5, -, h⟩ := bind_eq_ok h
  obtain ⟨s6, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s7, a2⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s8, a3⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨t1, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s9, a4⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj_ff h]

variable [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_set_timer_local`**: the entry state, or the prefix (`SysCall`, trap clear;
x86_64 `set_timer_local_decline`). -/
theorem set_timer_local_decline {s s' : S} {a a' : A} {n : I64} {target : U64}
    (h : localtimer.handle_set_timer_local st ar s a n target = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ RoT st s n) := by
  unfold localtimer.handle_set_timer_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  obtain ⟨info, -, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (n != fl4_abi.syscall.SysCall) = true
  · rw [if_pos cn] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg cn] at h
  have hn : n = fl4_abi.syscall.SysCall := by simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c1] at h
  by_cases c2 : (info.label != fl4_abi.label.TCBSetTimer) = true
  · rw [if_pos c2] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c2] at h
  by_cases c3 : (info.extra_caps != 0#u64) = true
  · rw [if_pos c3] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c3] at h
  by_cases c4 : info.length < 2#u64
  · rw [if_pos c4] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c4] at h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  by_cases c5 : (i2 != sched.TS_RUNNING) = true
  · rw [if_pos c5] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c5] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  right
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try rw [insn_len_eq] at es1
  have done : LocalPre (st := st) ar s a (s2, a1) ∧ RoT st s n :=
    ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inl (by rw [hn]; exact lvr_rng_call)⟩
  -- the walk after the update, written out (x86_64: `decl_walk` / `decl_leaf`)
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨dl, -, h⟩ := bind_eq_ok h
  obtain ⟨bd, -, h⟩ := bind_eq_ok h
  obtain ⟨cns, -, h⟩ := bind_eq_ok h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [↓reduceIte] at h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  swap
  · simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b6, -, h⟩ := bind_eq_ok h
  cases b6
  swap
  · simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cd : (dl != 0#u64) = true
  · rw [if_pos cd] at h
    by_cases cd2 : dl <= now
    · rw [if_pos cd2] at h
      obtain ⟨rfl, rfl⟩ := lt_false_inj h
      exact done
    · rw [if_neg cd2] at h
      have := stTail_true (st := st) ar (t := t) (target := target) (dl := dl) (bd := bd) (s2 := s2) (a1 := a1) h
      simp at this
  · rw [if_neg cd] at h
    have := stTail_true (st := st) ar (t := t) (target := target) (dl := dl) (bd := bd) (s2 := s2) (a1 := a1) h
    simp at this

set_option maxHeartbeats 16000000 in
/-- **`set_timer_local_same`: the `TCB_SetTimer` entry beside the serial gate, where it ran, is the
general entry** `syscall.handle_syscall … SysCall` (module docstring; x86_64 `set_timer_local_same` without
its `hflag`). `CnOff` [J], `hL` [J]. -/
theorem set_timer_local_same (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s s' : S} {a a' : A} {n : I64}
    {target : U64} {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hL : ∀ t, sched.cur_thread st s = ok t → ∃ r : cspace.Resolved,
      cspace.lookup_slot st s t (L.mem s (regA t layout.reg.CAP)) = ok (core.result.Result.Ok r) ∧
      obj.Slot.cap st r.slot s = ok (capability.Cap.Thread target))
    (htg : target ∈ T)
    (h : localtimer.handle_set_timer_local st ar s a n target = ok (true, s', a')) :
    syscall.handle_syscall st ar s a n = ok (s', a') := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  unfold localtimer.handle_set_timer_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨cpu, ecpu, h⟩ := bind_eq_ok h
  rw [L.cur_cpu_eq] at ecpu
  have hcpu : cpu = L.cpu s := (ok_inj_ff ecpu).symm
  subst hcpu
  obtain ⟨info, ei, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (n != fl4_abi.syscall.SysCall) = true
  · rw [if_pos cn] at h; simp at h
  rw [if_neg cn] at h
  have hn : n = fl4_abi.syscall.SysCall := by simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn
  obtain ⟨i, ei0, h⟩ := bind_eq_ok h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  by_cases c2 : (info.label != fl4_abi.label.TCBSetTimer) = true
  · rw [if_pos c2] at h; simp at h
  rw [if_neg c2] at h
  have hlbl : info.label = fl4_abi.label.TCBSetTimer := by
    simp only [bne_iff_ne, ne_eq, not_not] at c2; exact c2
  by_cases c3 : (info.extra_caps != 0#u64) = true
  · rw [if_pos c3] at h; simp at h
  rw [if_neg c3] at h
  have hx0 : info.extra_caps = 0#u64 := by simp only [bne_iff_ne, ne_eq, not_not] at c3; exact c3
  by_cases c4 : info.length < 2#u64
  · rw [if_pos c4] at h; simp at h
  rw [if_neg c4] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
  by_cases c5 : (i2 != sched.TS_RUNNING) = true
  · rw [if_pos c5] at h; simp at h
  rw [if_neg c5] at h
  have hrun : i2 = sched.TS_RUNNING := by simp only [bne_iff_ne, ne_eq, not_not] at c5; exact c5
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  try rw [insn_len_eq] at es1
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨dl, edl, h⟩ := bind_eq_ok h
  obtain ⟨bd, ebd, h⟩ := bind_eq_ok h
  obtain ⟨cns, ecns, h⟩ := bind_eq_ok h
  obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b6, -, h⟩ := bind_eq_ok h
  cases b6
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  -- both deadline arms run the same tail
  have tail : stTail (st := st) ar s2 a1 t target dl bd = ok (true, s', a') := by
    by_cases cd : (dl != 0#u64) = true
    · rw [if_pos cd] at h
      by_cases cd2 : dl <= now
      · rw [if_pos cd2] at h; simp at h
      · rw [if_neg cd2] at h; exact h
    · rw [if_neg cd] at h; exact h
  clear h
  unfold stTail at tail
  obtain ⟨s3, es3, h⟩ := bind_eq_ok tail
  obtain ⟨s4, es4, h⟩ := bind_eq_ok h
  obtain ⟨s5, es5, h⟩ := bind_eq_ok h
  obtain ⟨s6, es6, h⟩ := bind_eq_ok h
  obtain ⟨⟨s7, a2⟩, es7, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s8, a3⟩, es8, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨t1, et1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s9, a4⟩, es9, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  -- the prefix
  have htT : t ∈ T := by
    rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  have ht' := hT t htT
  have htg' := hT target htg
  obtain ⟨e1, hW, et2⟩ := lvr_prefix ar hT hN et htT es1 eu hA
  have tK := lvr_tK hN htT ht' hW
  have oK := lvr_oK hN hcC htT ht' hW
  have uK : ∀ {u K : U64}, u ∈ T → K.val < 4096 → K.val % 8 = 0 → (u = t → K.val ≠ 528) →
      L.mem s2 (core.num.U64.wrapping_add u K) = L.mem s (core.num.U64.wrapping_add u K) :=
    fun huT hK h8 hne => lt_tcbK hT hN htT hW huT hK h8 hne
  -- the flags at the `FAULT_IP`-written state
  have efl : obj.Tcb.flags st t s1 = ok i := by
    have e0 := ei0
    rw [flags_ok] at e0 ⊢
    rw [e1, mem_wr_ne' (field_aligned ht' (by simp) (by simp)) (field_aligned ht' (by simp) (by simp))
      (tcb_word_ne ht' ht' (by simp) (by simp) (fun _ => by simp))]
    exact e0
  -- `cur_sc` at the dispatch state
  have ecsc2 : sched.cur_sc st s2 = ok csc := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s)] at ecsc
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2), ← ok_inj_ff ecsc]
    have aC : Aligned (L.nodeAt s (L.cpu s) layout.node.CUR_SC) :=
      nodeAt_aligned hN (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    have eA : L.nodeA s2 layout.node.CUR_SC = L.nodeA s layout.node.CUR_SC := by
      unfold LawfulStore.nodeA; rw [hW.2.1, nodeAt_of_ksb hW.1]
    rw [eA]
    unfold LawfulStore.nodeA
    refine congrArg ok (hW.mem_eq aC ?_)
    have vS := nodeAt_val hN (off := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])
    have vb := nodeAt_val hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
    have vn := nodeAt_val hN (off := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
    rintro (e | e | e)
    · exact tcb_node_ne hN htT ht' (K := 528#u64) (by simp) (by simp [layout.node.CUR_SC]) e.symm
    · have e' := congrArg UScalar.val e; unfold ctA at e'; rw [vS, vb] at e'
      simp [layout.node.CUR_SC, layout.node.CUR_TIME] at e'
    · have e' := congrArg UScalar.val e; unfold cnA at e'; rw [vS, vn] at e'
      simp [layout.node.CUR_SC, layout.node.CONSUMED] at e'
  have hb : syscall.budget_ok st ar s1 a = ok (true, s2, a1) := by
    unfold syscall.budget_ok
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc2 ecns eb4
  -- the reads of `handle_invocation` at the dispatch state
  have ei2' : msg.msg_info st s2 t = ok info := by
    unfold msg.msg_info at ei ⊢
    rw [reg_keepK ht' (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO, layout.reg.X1])
      (by simp [layout.reg.MSG_INFO, layout.reg.X1]) tK]; exact ei
  have ecap2 : obj.Tcb.reg st t s2 layout.reg.CAP = ok (L.mem s (regA t layout.reg.CAP)) := by
    rw [reg_keepK ht' (r := layout.reg.CAP) (by simp [layout.reg.CAP, layout.reg.X0])
      (by simp [layout.reg.CAP, layout.reg.X0]) tK, reg_ok]
  obtain ⟨r, er, ecr⟩ := hL t et
  have er2 := lookup_slot_keep ht' (hCn t et) tK oK er
  have ecr2 : obj.Slot.cap st r.slot s2 = ok (capability.Cap.Thread target) := by
    rw [found_cap_keep (hCn t et) oK er]; exact ecr
  obtain ⟨buf, ebuf, -⟩ := spec_ex_fd (P0.msg.lookup_ipc_buffer.p0 st s2 false t L.total)
  obtain ⟨ex, eex⟩ := lec_none (st := st) s2 t buf hx0
  -- the stall: `target` is this core's and has no bound VCPU, at the dispatch state
  obtain ⟨haff, hbd⟩ := set_timer_target_facts eb
  have haff2 : obj.Tcb.affinity st target s2 = ok (L.cpu s) := by
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s target)] at haff
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s2 target), affA_eq,
      uK htg (by simp) (by simp) (fun _ => by simp), ← affA_eq]
    exact haff
  have hbd2 : vcpu.bound st s2 target = ok 0#u64 := by
    have eV : ∀ X : S, vcpu.bound st X target = ok (L.mem X (core.num.U64.wrapping_add target 3664#u64)) := by
      intro X
      unfold vcpu.bound
      rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
      simp only [bind_ok, lift, L.read_eq]
    rw [eV] at hbd ⊢
    rw [uK htg (by simp) (by simp) (fun _ => by simp)]; exact hbd
  have hc2 : st.cur_cpu s2 = ok (L.cpu s) := by rw [L.cur_cpu_eq, hW.2.1]
  have hst := stall_none ar a1 haff2 hc2 hbd2
  -- the length passed to the decode
  have hN4 : msg.N_MSG_REGISTERS = 4#u64 := by unfold msg.N_MSG_REGISTERS; rfl
  obtain ⟨len, elen, hlen'⟩ : ∃ len, (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64
      then ok msg.N_MSG_REGISTERS else ok info.length) else ok info.length : Result U64) = ok len ∧
      ¬ len < 2#u64 := by
    by_cases g1 : info.length > msg.N_MSG_REGISTERS
    · rw [if_pos g1]
      by_cases g2 : buf = 0#u64
      · rw [if_pos g2]; exact ⟨_, rfl, by rw [hN4]; decide⟩
      · rw [if_neg g2]; exact ⟨_, rfl, c4⟩
    · rw [if_neg g1]; exact ⟨_, rfl, c4⟩
  -- the decode's two arguments and the restart
  have hNR : ∀ i : U64, i.val < 2 → i < msg.N_MSG_REGISTERS := by
    intro i hi
    rw [hN4]; scalar_tac
  have earg0 : tcb.arg st s2 { length := len, buf := buf, call := true, slot := r.slot, extra := ex } 0#u64 = ok dl := by
    unfold tcb.arg; rw [et2]; simp only [bind_ok]
    rw [syscall_arg_reg (st := st) s2 t buf 0#u64 0#u64 (hNR _ (by decide))]; exact edl
  have earg1 : tcb.arg st s2 { length := len, buf := buf, call := true, slot := r.slot, extra := ex } 1#u64 = ok bd := by
    unfold tcb.arg; rw [et2]; simp only [bind_ok]
    rw [syscall_arg_reg (st := st) s2 t buf 0#u64 1#u64 (hNR _ (by decide))]; exact ebd
  have erc : tcb.restart_caller st s2 = ok s3 := by
    unfold tcb.restart_caller; rw [et2]; simp only [bind_ok]; exact es3
  -- the caller is still `Restart` after the timer insert
  have hst4 : obj.Tcb.state st t s4 = ok sched.TS_RESTART := by
    have hI1 : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s1 := by
      rw [e1]; exact (regW_all (BXI.blk hI) htT (K := 528#u64) (by simp) (by simp) (by simp)).1
    have hB2 : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s2 := by
      have := sched.update_timestamp.bxc hA s1 a (BlkOK.bxi hI1)
      rw [eu, WP.spec_ok] at this
      try simp only [WP.uncurry'_pair] at this
      exact this.1.1
    have ec2 : L.curW s2 = t := by
      rw [cur_thread_ok] at et2; exact ok_inj_ff et2
    have est : stA t = core.num.U64.wrapping_add t 3328#u64 := stA_eq t
    have hs2t : L.mem s2 (stA t) = sched.TS_RUNNING := by
      rw [est, uK htT (by simp) (by simp) (fun _ => by simp), ← est]
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t)] at ei2
      rw [ok_inj_ff ei2]; exact hrun
    have hnb : ¬ Blocked (L.mem s2 (stA (L.curW s2))) := by
      rw [ec2, hs2t]; unfold Blocked
      simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN]
    have hnr : L.mem s2 (stA (L.curW s2)) ≠ sched.TS_BLOCKED_ON_REPLY := by
      rw [ec2, hs2t]; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY]
    have hR := tcb.restart_caller.blk (Es := ∅) s2 (BXI.blk hB2) hnb hnr
    rw [erc, WP.spec_ok] at hR
    obtain ⟨hBk3, -, hR3, -⟩ := hR
    rw [ec2] at hR3
    have hF := timer.insert.foot s3 target dl bd (BlkOK.tinv hBk3) htg
    rw [es4, WP.spec_ok] at hF
    obtain ⟨-, -, hW4, -⟩ := hF
    have q3 := hBk3.1.choose_spec.choose_spec
    have aS : Aligned (stA t) := by rw [est]; exact field_aligned ht' (by simp) (by simp)
    rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s4 t), hW4.mem_eq aS ?_, hR3]
    rw [est]
    rintro ((⟨y, hy, K, hK1, hK2, e⟩ | ⟨c, hc, o, ho, e⟩) | e)
    · exact tcb_word_ne ht' (hT y hy) (by simp) (by omega) (fun _ => by simp; omega) e
    · exact tcb_node_ne (q3.nodes c hc) htT ht' (by simp) (by omega) e
    · exact tcb_node_ne (q3.nodes _ q3.cur) htT ht' (by simp) (by simp [layout.node.REPROGRAM]) e
  -- the general run
  have nRR : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysReplyRecv := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysReplyRecv; decide
  have n15 : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysSend := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysSend; decide
  have n16 : ¬ fl4_abi.syscall.SysCall = fl4_abi.syscall.SysNBSend := by
    unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysNBSend; decide
  have edec : tcb.decode st ar s2 a1 info.label target
      { length := len, buf := buf, call := true, slot := r.slot, extra := ex } = ok (core.result.Result.Ok (), s4, a1) := by
    rw [hlbl, decode_set_timer ar (c := { length := len, buf := buf, call := true, slot := r.slot, extra := ex }) hst hlen']
    rw [earg0]; simp only [bind_ok]
    rw [earg1]; simp only [bind_ok]
    rw [erc]; simp only [bind_ok]
    rw [es4]; simp only [bind_ok]
  rw [hn]
  unfold syscall.handle_syscall syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [efl]
  simp only [lift, bind_ok, if_neg c1, lvr_rng_call.1, lvr_rng_call.2, ↓reduceIte, if_false]
  rw [hb]
  simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, if_true, nRR, if_false]
  unfold syscall.dispatch_syscall
  rw [et2]; simp only [bind_ok]
  rw [ecap2]; simp only [bind_ok]
  rw [reg_ok]; simp only [bind_ok]
  simp only [n15, n16, ↓reduceIte, if_true, if_false]
  unfold syscall.handle_invocation
  rw [et2]; simp only [bind_ok]
  rw [ei2']; simp only [bind_ok]
  rw [er2]; simp only [bind_ok]
  rw [ecr2]; simp only [bind_ok]
  rw [ebuf]; simp only [bind_ok]
  rw [eex]; simp only [bind_ok]
  rw [elen]; simp only [bind_ok]
  unfold syscall.decode_invocation
  rw [et2]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [edec]; simp only [bind_ok, uncurry_apply_pair]
  rw [hst4]; simp only [bind_ok, ↓reduceIte, eq_self_iff_true, if_true]
  rw [es5]; simp only [bind_ok]
  rw [es6]; simp only [bind_ok, uncurry_apply_pair]
  unfold syscall.after_invocation; simp only [bind_ok, uncurry_apply_pair]
  unfold syscall.finish
  rw [es7]; simp only [bind_ok, uncurry_apply_pair]
  rw [es8]; simp only [bind_ok, uncurry_apply_pair]
  rw [et1]; simp only [bind_ok]
  rw [es9]
  try simp only [bind_ok, uncurry_apply_pair]

/-- **The `TCB_SetTimer` local entry where it ran: the general entry's postconditions** (on the `true`
results; x86_64 `set_timer_local_triple` without its `hflag`). -/
theorem set_timer_local_triple (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s : S} {a : A} {n : I64}
    {target : U64} {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {P : S × A → Prop}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hL : ∀ t, sched.cur_thread st s = ok t → ∃ r : cspace.Resolved,
      cspace.lookup_slot st s t (L.mem s (regA t layout.reg.CAP)) = ok (core.result.Result.Ok r) ∧
      obj.Slot.cap st r.slot s = ok (capability.Cap.Thread target))
    (htg : target ∈ T) (hG : syscall.handle_syscall st ar s a n ⦃ P ⦄) :
    localtimer.handle_set_timer_local st ar s a n target ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ :=
    spec_ex_fd (P0.localtimer.handle_set_timer_local.p0 st ar s a n target L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := set_timer_local_same ar hA hI hCn hL htg e
  rw [hs, WP.spec_ok] at hG
  exact hG

end

end Fl4ProofsA64.P1
