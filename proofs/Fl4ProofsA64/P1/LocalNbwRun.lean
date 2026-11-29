/-
# P1 (AArch64): NBWait beside the serial gate (line p2a64t)

`syscall.handle_nbwait_local` (fl4-sync's `local_nbwait`) over `Fl4CoreA64`; the x86_64 statements of line
P2-NBW's `P1/FastNBWait.lean`, re-proved over AArch64's general path (`FAULT_IP` = register 34 at offset 528,
`NEXT_IP - 4`, the trap arm reading `X8`):

* `nbw_flags_fip` (x86_64 `nbw_flags_fip`): the `FAULT_IP` write misses the flags word (offset 3456);
* `nbwait_local_same`: an accepted run ends where `syscall.handle_syscall … SysNBWait` ends. The general
  entry runs the same `FAULT_IP` write, reads the same flags, is in the native range (`rng_nbwait`), and its
  `budget_ok` is the local `update_timestamp` followed by a `check_budget_restart` that passes without
  writing (`check_budget_restart_suf`). `dispatch_syscall` at the post-update state reads the current thread
  (kept, `lvr_prefix`; x86_64 uses `prefix_cur_keep`), its `CAP` and `REPLY` registers, and falls through to
  the NBWait arm, `handle_recv false false`, as the local entry runs it; then `finish`;
* `nbwait_local_decline`: a declined run returned the entry state, or the prefix (`LocalPre`) with `RoT`
  (`SysNBWait` in the native range). The walk after the update is written out (x86_64: `decl_walk`);
* `nbwait_local_triple`: every postcondition of the general entry holds on the accepted results;
* `localPre_syscall_same` / `nbwait_decline_general`: after a decline the general entry runs as from the
  entry state with the Arch value the decline left (the prefix's `FAULT_IP` value is already in place, its
  reads, `X8` included, are missed, its timestamp update superseded: `budget_ok_utW`). `StoreExt` [P].

**No named premise** (but `StoreExt` [P] for the decline congruence). Hypotheses: `TcbPlaced`, `NodePlaced`
at the entry state and the current thread placed, Arch totality.
-/
import Fl4ProofsA64.P1.LocalNbw
import Fl4ProofsA64.P1.LocalTimerBase
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_nbwait_local`**: the entry state, or the prefix (`SysNBWait`, trap clear;
x86_64 `nbwait_local_decline`). -/
theorem nbwait_local_decline {s s' : S} {a a' : A} {number : I64} {n : U64}
    (h : syscall.handle_nbwait_local st ar s a number n = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ RoT st s number) := by
  unfold syscall.handle_nbwait_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (number != fl4_abi.syscall.SysNBWait) = true
  · rw [if_pos cn] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg cn] at h
  have hn : number = fl4_abi.syscall.SysNBWait := by simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c1] at h
  right
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  have done : LocalPre (st := st) ar s a (s2, a1) ∧ RoT st s number :=
    ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inl (by rw [hn]; exact rng_nbwait)⟩
  -- the walk after the update, written out (x86_64: `decl_walk` / `decl_leaf`)
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨bound, -, h⟩ := bind_eq_ok h
  obtain ⟨cptr, -, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, mr⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  cases mr
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [↓reduceIte] at h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  by_cases g4 : (i4 != 0#u64) = true
  · rw [if_pos g4] at h; obtain ⟨rfl, rfl⟩ := lt_false_inj h; exact done
  rw [if_neg g4] at h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  by_cases g5 : (i5 != csc) = true
  · rw [if_pos g5] at h; obtain ⟨rfl, rfl⟩ := lt_false_inj h; exact done
  rw [if_neg g5] at h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  by_cases g6 : (i6 != sched.ACTION_RESUME_CURRENT) = true
  · rw [if_pos g6] at h; obtain ⟨rfl, rfl⟩ := lt_false_inj h; exact done
  rw [if_neg g6] at h
  obtain ⟨i7, -, h⟩ := bind_eq_ok h
  by_cases g7 : (i7 != 0#u64) = true
  · rw [if_pos g7] at h; obtain ⟨rfl, rfl⟩ := lt_false_inj h; exact done
  rw [if_neg g7] at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact done
  simp only [↓reduceIte] at h
  obtain ⟨⟨s3, a2⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a3⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp at e

/-- **The `FAULT_IP` write misses the flags word** (offset 3456, `FAULT_IP` at 528 of a placed thread;
x86_64 `nbw_flags_fip`). -/
theorem nbw_flags_fip {T : Set U64} (hT : TcbPlaced T) {s s1 : S} {t v : U64} (htT : t ∈ T)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s1) :
    obj.Tcb.flags st t s1 = obj.Tcb.flags st t s := by
  have ht' := hT t htT
  have hW1 := obj.Tcb.set_reg.wrK (L := L) s t layout.reg.FAULT_IP v ht' (by simp [layout.reg.FAULT_IP])
  rw [es1, WP.spec_ok] at hW1
  obtain ⟨K, hK, e1⟩ := hW1
  have hK' : K.val = 528 := by rw [hK]; simp [layout.reg.FAULT_IP]
  rw [flags_ok, flags_ok, e1]
  congr 1
  exact mem_wr_ne' (field_aligned ht' (by omega) (by omega)) (field_aligned ht' (by simp) (by simp))
    (tcb_word_ne ht' ht' (by omega) (by simp) (fun _ => by simp; omega))

set_option maxHeartbeats 4000000 in
/-- **`nbwait_local_same`: an NBWait beside the serial gate, where it ran, is the general entry**
`syscall.handle_syscall … SysNBWait` (module docstring; x86_64 `nbwait_local_same`). -/
theorem nbwait_local_same (hA : P0.ArchTotal ar) {T : Set U64} {s s' : S} {a a' : A} {number : I64}
    {n : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T)
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    syscall.handle_syscall st ar s a number = ok (s', a') := by
  unfold syscall.handle_nbwait_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (number != fl4_abi.syscall.SysNBWait) = true
  · rw [if_pos cn] at h; simp at h
  rw [if_neg cn] at h
  have hn : number = fl4_abi.syscall.SysNBWait := by simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨bound, -, h⟩ := bind_eq_ok h
  obtain ⟨cptr, ecp, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, mr⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  cases mr
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  by_cases g4 : (i4 != 0#u64) = true
  · rw [if_pos g4] at h; simp at h
  rw [if_neg g4] at h
  obtain ⟨i5, -, h⟩ := bind_eq_ok h
  by_cases g5 : (i5 != csc) = true
  · rw [if_pos g5] at h; simp at h
  rw [if_neg g5] at h
  obtain ⟨i6, -, h⟩ := bind_eq_ok h
  by_cases g6 : (i6 != sched.ACTION_RESUME_CURRENT) = true
  · rw [if_pos g6] at h; simp at h
  rw [if_neg g6] at h
  obtain ⟨i7, -, h⟩ := bind_eq_ok h
  by_cases g7 : (i7 != 0#u64) = true
  · rw [if_pos g7] at h; simp at h
  rw [if_neg g7] at h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨s3, a2⟩, ehr, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a3⟩, efi, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  -- the general entry's `budget_ok`, flags and current thread
  have hb : syscall.budget_ok st ar s1 a = ok (true, s2, a1) := by
    unfold syscall.budget_ok
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc ec eb
  have htT : t ∈ T := by rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  obtain ⟨-, -, et2⟩ := lvr_prefix ar hT hN et htT es1 eu hA
  have efl : obj.Tcb.flags st t s1 = ok i := by rw [nbw_flags_fip hT htT es1]; exact ei
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := nbw_ne_arms
  subst hn
  unfold syscall.handle_syscall syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [efl]; simp only [lift, bind_ok, if_neg c1, if_neg rng_nbwait.1, if_neg rng_nbwait.2]
  rw [hb]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, if_true, eq_self_iff_true]
  rw [if_neg n7]
  unfold syscall.dispatch_syscall
  rw [et2]; simp only [bind_ok]
  rw [ecp]; simp only [bind_ok]
  rw [reg_ok]; simp only [bind_ok]
  rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_pos trivial]
  rw [ehr]; simp only [bind_ok, uncurry_apply_pair]
  rw [efi]; simp only [bind_ok, uncurry_apply_pair]

/-- **The NBWait local entry where it ran: the general entry's postconditions** (on the `true` results;
x86_64 `nbwait_local_triple`). -/
theorem nbwait_local_triple (hA : P0.ArchTotal ar) {T : Set U64} {s : S} {a : A} {number : I64}
    {n : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T)
    {P : S × A → Prop} (hG : syscall.handle_syscall st ar s a number ⦃ P ⦄) :
    syscall.handle_nbwait_local st ar s a number n ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ :=
    spec_ex_fd (P0.syscall.handle_nbwait_local.p0 st ar s a number n L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  rw [nbwait_local_same ar hA hT hN hcT e, WP.spec_ok] at hG
  exact hG

set_option maxHeartbeats 4000000 in
/-- **The general entry after a decline's prefix** (`LocalPre`, a `RoT` number; x86_64
`localPre_syscall_same`): `syscall` from the prefix's result `r` runs as from the entry state `s` with the
Arch value `r.2`. Its `FAULT_IP` write finds the value already there (`StoreExt` [P]), the current thread,
`NEXT_IP`, the flags and (on the trap arm) `X8` are words the prefix misses (`lvr_prefix`), and its
`budget_ok` supersedes the prefix's timestamp update (`budget_ok_utW`). -/
theorem localPre_syscall_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T) {s : S}
    (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a : A} {r : S × A}
    (hP : LocalPre (st := st) ar s a r) {n : I64} (hR : RoT st s n) (f : Bool) :
    syscall.syscall st ar r.1 r.2 n f = syscall.syscall st ar s r.2 n f := by
  obtain ⟨rs, ra⟩ := r
  obtain ⟨t, nx, s1, et, enx, es1, eu⟩ := hP
  dsimp only
  have htT : t ∈ T := by rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  have ht' := hT t htT
  obtain ⟨e1, hW, hct⟩ := lvr_prefix ar hT hN et htT es1 eu hA
  have aF : Aligned (core.num.U64.wrapping_add t 528#u64) := field_aligned ht' (by simp) (by simp)
  have hN1 : NodePlaced st T s1 (L.cpu s1) := by rw [e1, LawfulStore.cpu_wr]; exact hN.wr
  obtain ⟨n1, -, er⟩ := ut_now ar hA hN1 eu
  dsimp only at er
  have keepT := lvr_tK hN htT ht' hW
  have hnx : obj.Tcb.reg st t rs layout.reg.NEXT_IP = ok nx := by
    rw [reg_keepK ht' (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])
      (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) keepT]
    exact enx
  -- the `FAULT_IP` word already holds the value
  have hset : obj.Tcb.set_reg st t rs layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok rs := by
    obtain ⟨x, ex, K2, hK2, exK⟩ := spec_ex_fd (obj.Tcb.set_reg.wrK (L := L) rs t layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub nx 4#u64) ht' (by simp [layout.reg.FAULT_IP]))
    have eK : K2 = 528#u64 := UScalar.eq_of_val_eq (by rw [hK2]; simp [layout.reg.FAULT_IP])
    rw [ex, exK, eK]
    have nct : core.num.U64.wrapping_add t 528#u64 ≠ ctA (L := L) s1 := by
      rw [e1, ctA_wr]; exact tcb_node_ne hN htT ht' (by simp) (by simp [layout.node.CUR_TIME])
    have ncn : core.num.U64.wrapping_add t 528#u64 ≠ cnA (L := L) s1 := by
      rw [e1, cnA_wr]; exact tcb_node_ne hN htT ht' (by simp) (by simp [layout.node.CONSUMED])
    have hv : L.mem rs (core.num.U64.wrapping_add t 528#u64) = core.num.U64.wrapping_sub nx 4#u64 := by
      rw [er, utW_mem hN1 n1 aF nct ncn, e1, LawfulStore.mem_wr_same aF]
    rw [← hv, wr_mem hX _ aF]
  have hfl : obj.Tcb.flags st t rs = obj.Tcb.flags st t s1 := by
    rw [nbw_flags_fip hT htT es1, flags_ok, flags_ok, keepT 3456#u64 (by simp) (by simp) (by simp)]
  -- the trap arm's `X8` read
  have h8a : obj.Tcb.reg st t rs layout.reg.X8 = obj.Tcb.reg st t s layout.reg.X8 :=
    reg_keepK ht' (r := layout.reg.X8) (by simp [layout.reg.X8]) (by simp [layout.reg.X8]) keepT
  have h8b : obj.Tcb.reg st t s1 layout.reg.X8 = obj.Tcb.reg st t s layout.reg.X8 := by
    obtain ⟨K, hK, eK⟩ := regA_eq ht' (r := layout.reg.X8) (by simp [layout.reg.X8])
    have hK8 : K.val = 320 := by rw [hK]; simp [layout.reg.X8]
    rw [reg_ok, reg_ok, eK, e1, mem_wr_ne' aF (field_aligned ht' (by omega) (by omega))
      (tcb_word_ne ht' ht' (by simp) (by omega) (fun _ => by simp; omega))]
  have hb : ∀ a', syscall.budget_ok st ar rs a' = syscall.budget_ok st ar s1 a' := by
    intro a'; rw [er]; exact budget_ok_utW ar hX hA hN1 n1 a'
  have husf : ∀ a' m g, syscall.unknown_syscall_fault st ar rs a' m g =
      syscall.unknown_syscall_fault st ar s1 a' m g := by
    intro a' m g; unfold syscall.unknown_syscall_fault; rw [hb]
  unfold syscall.syscall
  rw [hct, et]; simp only [bind_ok]
  rw [hnx, enx]; simp only [lift, bind_ok]
  rw [hset, es1]; simp only [bind_ok]
  rw [hfl]
  obtain ⟨i, ei⟩ : ∃ i, obj.Tcb.flags st t s1 = ok i := ⟨_, flags_ok s1 t⟩
  rw [ei]; simp only [lift, bind_ok]
  rw [h8a, h8b]
  simp only [husf, hb]
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · simp only [if_pos c1]
  · have hr : ¬ n < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ n > fl4_abi.syscall.SYSCALL_MAX := by
      rcases hR with hr | ⟨t', f', et', ef', hc⟩
      · exact hr
      · exfalso; apply c1
        rw [et] at et'
        obtain rfl := ok_inj_ff et'
        rw [nbw_flags_fip hT htT es1, ef'] at ei
        rw [← ok_inj_ff ei]; exact hc
    simp only [if_neg c1, if_neg hr.1, if_neg hr.2]

/-- **The decline contract of the NBWait local entry, end to end** (x86_64 `nbwait_decline_general`): a
declined run leaves a state from which the general entry fl4-sync then runs (`handle_syscall`) ends as the
general entry from the entry state `s`, with the Arch value the decline left (`StoreExt` [P]). -/
theorem nbwait_decline_general (hX : StoreExt st) (hA : P0.ArchTotal ar) {T : Set U64} (hT : TcbPlaced T) {s s' : S}
    (hN : NodePlaced st T s (L.cpu s)) (hcT : L.curW s ∈ T) {a a' : A} {number : I64} {n : U64}
    (h : syscall.handle_nbwait_local st ar s a number n = ok (false, s', a')) :
    syscall.handle_syscall st ar s' a' number = syscall.handle_syscall st ar s a' number := by
  rcases nbwait_local_decline ar h with ⟨rfl, rfl⟩ | ⟨hP, hR⟩
  · rfl
  · unfold syscall.handle_syscall
    rw [localPre_syscall_same ar hX hA hT hN hcT hP hR true]

end

end Fl4ProofsA64.P1
