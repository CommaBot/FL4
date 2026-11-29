/-
# P1 (AArch64): the VM-fault ReplyRecv entry beside the serial gate (line a64lr)

`syscall.handle_reply_recv_vm_local` (fl4-sync's `local_syscall` for a ReplyRecv whose reply goes to a thread
blocked on a VM fault) over `Fl4CoreA64`. The statement shapes are x86_64 `P1/FastVm.lean`'s ReplyRecv half
(`reply_recv_vm_found_acc`, `hfr_vm`, `rr_vm_same`, `reply_recv_vm_found_decline`), x86_64
`P1/FastVmLocal.lean`'s (`rr_found_decline_of_vm`, `syscall_rr_true`, `rr_vm_local_same`,
`rr_vm_local_triple`) and x86_64 `P1/FastLocalDecline.lean`'s (`rr_vm_local_decline`). The meeting point
itself (`RRChecksG`, `rrTail`, `rr_found_sameG`, `RRPreG`, `RRPreAtG`) is the generated
`P1/FastRR*.lean` (`port_p2_a64.py` from x86_64's).

AArch64 deltas:
* `reply_recv_vm_found` (like `reply_recv_found`) declines on a receiver with a bound VCPU
  (`RRChecksG.vcpu`): one more step of the inversion walk;
* the entry writes `NEXT_IP - 4` to `FAULT_IP` (`syscall_rr_true`);
* x86_64's flags premise `hflag` is dropped: the local entry reads the flags word at the entry state and the
  `FAULT_IP` write (offset 528) misses it (offset 3456; `flags_fip`), as in `P1/LocalSys.lean`;
* `rr_vm_local_same` takes the prefix through `local_prefix_keep` (over the prefix's `update_timestamp`).

`reply_recv_vm_found_acc`, `hfr_vm`, `reply_recv_vm_found_decline`, `vm_ne_us` are in
`P1/LocalRRVmAcc.lean`.

Named premises: `StoreExt` [P] (`hX`, as x86_64), `CnOff` [J] (`hCn`, as x86_64). Statement hypotheses as
x86_64: the read bundle `RRPreAtG … VMFault` (`hP`), fl4-sync's `found` contract (`hfd`). No new premises.
-/
import Fl4ProofsA64.P1.LocalRRVmAcc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **`rr_vm_same`: the accepted VM-fault ReplyRecv fast path ends where the general path ends** (x86_64
`P1/FastVm.lean`): from the dispatch state `X0`, with `(rptr, ep)` what `reply_caps` returns for the current
thread there, an accepted `reply_recv_vm_found` ends where `dispatch_syscall … SysReplyRecv` then `finish`
end, given `StoreExt` [P] and `RRPreG … VMFault` (through the generated `rr_found_sameG`). -/
theorem rr_vm_same (hX : StoreExt st) {X0 s' : S} {a a' : A} {t rptr ep : U64}
    (hct : sched.cur_thread st X0 = ok t) (hrc : fastpath.reply_caps st X0 t = ok (some (rptr, ep)))
    (hf : fastpath_vm.reply_recv_vm_found st ar X0 a t rptr ep = ok (true, s', a'))
    (hP : RRPreG (L := L) ar fl4_abi.consts.fault.VMFault X0 a) :
    ∃ X a'', syscall.dispatch_syscall st ar X0 a fl4_abi.syscall.SysReplyRecv = ok (X, a'') ∧
      syscall.finish st ar X a'' = ok (s', a') := by
  obtain ⟨u, usc, hC, hT⟩ := reply_recv_vm_found_acc st ar hf
  exact rr_found_sameG ar hX vm_ne_null hct hrc hC hT hP

/-- **Where `reply_recv_vm_found` accepts, `reply_recv_found` declines** at the same state with the same
reply and endpoint (x86_64 `P1/FastVmLocal.lean`): the reply's thread is the same and its fault type is
`VMFault`, not `UnknownSyscall`. -/
theorem rr_found_decline_of_vm (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {t : obj.Tcb} {rptr ep : U64}
    (hv : fastpath_vm.reply_recv_vm_found st ar s a t rptr ep = ok (true, s', a')) :
    fastpath.reply_recv_found st ar s a t rptr ep = ok (false, s, a) := by
  obtain ⟨u, usc, CV, -⟩ := reply_recv_vm_found_acc st ar hv
  obtain ⟨⟨b, x, y⟩, e, -⟩ := spec_ex_fd (P0.fastpath.reply_recv_found.p0 st ar s a t rptr ep L.total hA)
  cases b
  · obtain ⟨rfl, rfl⟩ := reply_recv_found_decline st ar e
    exact e
  · obtain ⟨u', usc', C, -⟩ := reply_recv_found_acc st ar e
    have hu : u' = u := by
      have h1 := C.tcb
      rw [CV.tcb] at h1
      exact (ok_inj_ff h1).symm
    subst hu
    obtain ⟨i, hi, hc⟩ := C.uft
    obtain ⟨i', hi', hc'⟩ := CV.uft
    rw [hi] at hi'
    have hii := ok_inj_ff hi'
    subst hii
    simp only [bne_iff_ne, ne_eq, not_not] at hc hc'
    exact absurd (hc'.symm.trans hc) vm_ne_us

/-- **The general `syscall … SysReplyRecv` with its fast paths enabled, where `fastpath.reply_recv` declines
at the dispatch state, is its general path** (x86_64 `P1/FastVmLocal.lean` `syscall_rr_true`; AArch64's
`NEXT_IP - 4`). -/
theorem syscall_rr_true {s s1 s2 s' X : S} {a a2 a' a'' : A} {t nx i1 : U64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : ¬ (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (eb : syscall.budget_ok st ar s1 a = ok (true, s2, a2))
    (hdec : fastpath.reply_recv st ar s2 a2 = ok (false, s2, a2))
    (hd : syscall.dispatch_syscall st ar s2 a2 fl4_abi.syscall.SysReplyRecv = ok (X, a''))
    (hf : syscall.finish st ar X a'' = ok (s', a')) :
    syscall.syscall st ar s a fl4_abi.syscall.SysReplyRecv true = ok (false, s', a') := by
  unfold syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [ef]; simp only [lift, bind_ok, if_neg c1, if_neg rr_range.1, if_neg rr_range.2]
  rw [eb]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, if_true, eq_self_iff_true]
  rw [hdec]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]
  rw [hd]; simp only [bind_ok, uncurry_apply_pair]
  rw [hf]; simp only [bind_ok, uncurry_apply_pair]

set_option maxHeartbeats 4000000 in
/-- **`rr_vm_local_same`: the VM-fault ReplyRecv entry beside the serial gate, where its fast path ran, is
the general entry** `syscall.handle_syscall … SysReplyRecv` (whose own fast path declines there,
`rr_found_decline_of_vm`), given `StoreExt` [P], `RRPreAtG … VMFault`, `BXI` and `CnOff` [J] at the entry
state, and that `found` is what `reply_caps` returns at the entry state (fl4-sync's `local_syscall`
computes it there). x86_64 `P1/FastVmLocal.lean` without `hflag` (module docstring). -/
theorem rr_vm_local_same (hX : StoreExt st) (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s s' : S} {a a' : A}
    {found : U64 × U64}
    (hP : RRPreAtG (L := L) ar fl4_abi.consts.fault.VMFault s a)
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t, sched.cur_thread st s = ok t → fastpath.reply_caps st s t = ok (some found))
    (h : syscall.handle_reply_recv_vm_local st ar s a found = ok (true, s', a')) :
    syscall.handle_syscall st ar s a fl4_abi.syscall.SysReplyRecv = ok (s', a') := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
  have hT : TcbPlaced T := hSQ.tcbs
  have hcC : L.cpu s ∈ Cs := hSQ.cur
  have hN : NodePlaced st T s (L.cpu s) := hSQ.nodes _ hcC
  have hcT : L.curW s ∈ T := hSQ.curT
  obtain ⟨rptr, ep⟩ := found
  unfold syscall.handle_reply_recv_vm_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  try dsimp only at h
  have hb : syscall.budget_ok st ar s1 a = ok (true, s2, a1) := by
    unfold syscall.budget_ok
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc ec eb
  have htT : t ∈ T := by
    rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  have ht' := hT t htT
  obtain ⟨et2, hrcK⟩ := local_prefix_keep ar hT hN hcC et htT (hCn t et) es1 eu hA
  have hrc := hrcK rptr ep (hfd t et)
  obtain ⟨X, a'', hd, hf⟩ := rr_vm_same ar hX et2 hrc h (hP t nx s1 s2 a1 et enx es1 hb)
  have hdec : fastpath.reply_recv st ar s2 a1 = ok (false, s2, a1) := by
    unfold fastpath.reply_recv
    rw [et2]; simp only [bind_ok]
    rw [hrc]; simp only [bind_ok]
    exact rr_found_decline_of_vm ar hA h
  have ef : obj.Tcb.flags st t s1 = ok i := by
    rw [(lvr_prefix ar hT hN et htT es1 eu hA).1, flags_fip ht', ei]
  have hs := syscall_rr_true ar et enx es1 ef c1 hb hdec hd hf
  unfold syscall.handle_syscall
  rw [hs]; simp only [bind_ok, uncurry_apply_pair]

/-- **The VM-fault ReplyRecv local entry where it ran: the general entry's postconditions** (on the `true`
results; x86_64 `P1/FastVmLocal.lean` `rr_vm_local_triple` without `hflag`). -/
theorem rr_vm_local_triple (hX : StoreExt st) (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s : S} {a : A}
    {found : U64 × U64} {P : S × A → Prop} (hP : RRPreAtG (L := L) ar fl4_abi.consts.fault.VMFault s a)
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t, sched.cur_thread st s = ok t → fastpath.reply_caps st s t = ok (some found))
    (hG : syscall.handle_syscall st ar s a fl4_abi.syscall.SysReplyRecv ⦃ P ⦄) :
    syscall.handle_reply_recv_vm_local st ar s a found ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.syscall.handle_reply_recv_vm_local.p0 st ar s a found L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := rr_vm_local_same ar hX hA hP hI hCn hfd e
  rw [hs, WP.spec_ok] at hG
  exact hG

/-- **A declined `handle_reply_recv_vm_local`** (x86_64 `P1/FastLocalDecline.lean` `rr_vm_local_decline`, with
`SysRoT` for x86_64's `RoT`): the entry state, or the entry state after the prefix `LocalPre`. The tail after
the prefix is walked directly (`sufficient`, then `reply_recv_vm_found_decline`). -/
theorem rr_vm_local_decline {s s' : S} {a a' : A} {found : U64 × U64}
    (h : syscall.handle_reply_recv_vm_local st ar s a found = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨
      (LocalPre (st := st) ar s a (s', a') ∧ SysRoT st s fl4_abi.syscall.SysReplyRecv) := by
  obtain ⟨rp, ep⟩ := found
  unfold syscall.handle_reply_recv_vm_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h
    exact Or.inl (lvr_fin h)
  · rw [if_neg c1] at h
    right
    obtain ⟨nx, enx, h⟩ := bind_eq_ok h
    obtain ⟨s1, es1, h⟩ := bind_eq_ok h
    obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨csc, -, h⟩ := bind_eq_ok h
    obtain ⟨c, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    have e : s' = s2 ∧ a' = a1 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact lvr_fin h
      · simp only [↓reduceIte] at h
        try dsimp only at h
        exact reply_recv_vm_found_decline st ar h
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inl rr_range⟩

end

end Fl4ProofsA64.P1
