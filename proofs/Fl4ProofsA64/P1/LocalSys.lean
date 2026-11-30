/-
# P1 (AArch64): the syscall entry beside the serial gate (line a64lr)

`syscall.handle_syscall_local` (fl4-sync's `local_syscall` for a trapped thread or a ReplyRecv) over
`Fl4CoreA64`. The statement shapes are x86_64 `P1/FastSysLocal.lean`'s (`syscall_local_same`,
`syscall_local_triple`, `found_vacuous`) and x86_64 `P1/FastLocalDecline.lean`'s (`syscall_local_decline`).
Where it returns `true` it is the general entry `syscall.handle_syscall` itself, fast paths included:

* its ReplyRecv arm runs `fastpath.reply_recv_found` with fl4-sync's `found`: the general
  `syscall … SysReplyRecv true` passes the same checks (the same `FAULT_IP` write from `NEXT_IP - 4`, the
  flags word at offset 3456 untouched by the `FAULT_IP` write at 528, `budget_ok` passing without a write,
  `check_budget_restart_suf`) and its own fast path `fastpath.reply_recv` reads the current thread and
  `reply_caps` at the dispatch state, which are `t` and `found` (`local_prefix_keep`);
* its trap arm (`TRAP_SYSCALLS` set) runs `fastpath.fault` with the number read from `X8`. AArch64 differs
  from x86_64 here: the local entry reads `X8` after `update_timestamp`, the general
  `unknown_syscall_fault` gets the `X8` the general entry read after the `FAULT_IP` write (x86_64 casts the
  `number` argument in both). `X8` (offset 320) is written by neither, so both read the entry state's value
  (`reg_keepK`).

Items:

* `RCaps`, `reply_caps_some` (x86_64 `P1/FastRR.lean`, the A64 extraction of `reply_caps`);
* `regA_fip`, `flags_fip`, `fip_tK` (x86_64 `P1/FastSysLocal.lean` `flags_fip` / `set_fip_wr`, with the
  AArch64 offset 528);
* `reply_caps_keep` (x86_64 `P1/FastVmLocal.lean`): stated, like `lookup_slot_keep`, over the TCB words but
  `FAULT_IP` (`tK`) and the words outside the TCBs and nodes (`oK`), which is what `lvr_prefix` provides;
* `local_prefix_keep` (x86_64 `P1/FastVmLocal.lean`) on top of `lvr_prefix` / `lvr_tK` / `lvr_oK`: the
  prefix keeps the current thread and `reply_caps`. AArch64 form: it takes the prefix's
  `update_timestamp` (as `lvr_prefix`), not x86_64's passing `budget_ok`, which both callers here have
  only through that `update_timestamp`;
* `syscall_rr_fast`, `syscall_trap_fast` (x86_64 `P1/FastSysLocal.lean`, AArch64's `NEXT_IP - 4` and `X8`);
* **`syscall_local_same`**, `syscall_local_triple`, **`syscall_local_decline`** (with `SysRoT`, x86_64's
  `RoT`; the name `RoT` is taken by line p2a64t), **`found_vacuous`**.

Named premises: `CnOff` [J] (as x86_64, a hypothesis `hCn`); the `found` contract `hfd` (fl4-sync computes
`found` at the entry state; a hypothesis of the statement, as x86_64). No other premises.
-/
import Fl4ProofsA64.P1.LocalVcpuRun
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-! ## What `reply_caps` found (x86_64 `P1/FastRR.lean`) -/

section
variable {S : Type _} (st : machine.Store S)

/-- **What `reply_caps` found**: the CSpace root, the `REPLY` register resolving to a slot holding a
Reply cap on `rptr`, the `CAP` register resolving to a slot holding an Endpoint cap on `ep_ptr` with the
receive right (x86_64 `RCaps`). -/
structure RCaps (s : S) (t : obj.Tcb) (rptr ep_ptr : Std.U64) : Prop where
  root : ∃ sl root, obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl ∧ obj.Slot.cap st sl s = ok root ∧
    (∃ i found g, obj.Tcb.reg st t s layout.reg.REPLY = ok i ∧
      cspace.resolve_address_bits st s root i cspace.WORD_BITS = ok (core.result.Result.Ok found) ∧
      obj.Slot.cap st found.slot s = ok (capability.Cap.Reply rptr g)) ∧
    (∃ i1 found1 b0 b1 b3 b4, obj.Tcb.reg st t s layout.reg.CAP = ok i1 ∧
      cspace.resolve_address_bits st s root i1 cspace.WORD_BITS = ok (core.result.Result.Ok found1) ∧
      obj.Slot.cap st found1.slot s = ok (capability.Cap.Endpoint ep_ptr b0 b1 true b3 b4))

/-- x86_64 `reply_caps_some`, over AArch64's `reply_caps`. -/
theorem reply_caps_some {s : S} {t : obj.Tcb} {rptr ep_ptr : Std.U64}
    (h : fastpath.reply_caps st s t = ok (some (rptr, ep_ptr))) : RCaps st s t rptr ep_ptr := by
  unfold fastpath.reply_caps at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨root, hroot, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp at h
  | Ok found =>
    simp only at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    cases c
    all_goals try (simp at h; done)
    rename_i p g
    simp only at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h
    | Ok found1 =>
      simp only at h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      cases c1
      all_goals try (simp at h; done)
      rename_i p1 b0 b1 b2 b3 b4
      simp only at h
      cases b2
      · simp at h
      · simp only [↓reduceIte] at h
        have e := ok_inj_ff h
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨⟨sl, root, hsl, hroot, ⟨i, found, g, hi, hr, hc⟩, ⟨i1, found1, b0, b1, b3, b4, hi1, hr1, hc1⟩⟩⟩

end

/-! ## Reads across the prefix -/

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- AArch64's `FAULT_IP` register (34) sits at offset 528. -/
theorem regA_fip {t : U64} (ht : TcbAddr t) : regA t layout.reg.FAULT_IP = core.num.U64.wrapping_add t 528#u64 := by
  obtain ⟨K, hK, eK⟩ := regA_eq ht (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
  rw [eK]; congr 1; apply UScalar.eq_of_val_eq; rw [hK]; simp [layout.reg.FAULT_IP]

/-- The `FAULT_IP` write keeps every other word of the TCB. -/
theorem fip_tK {s : S} {t v : U64} (ht : TcbAddr t) :
    ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      L.mem (L.wr s (core.num.U64.wrapping_add t 528#u64) v) (core.num.U64.wrapping_add t K) =
        L.mem s (core.num.U64.wrapping_add t K) := by
  intro K hK h8 hK5
  exact mem_wr_ne' (field_aligned ht (by simp) (by simp)) (field_aligned ht hK h8)
    (tcb_word_ne ht ht (by simp) hK (fun _ => by simp; omega))

/-- **The flags word past the `FAULT_IP` write** (offset 3456 against 528; x86_64 `flags_fip`). -/
theorem flags_fip {s : S} {t v : U64} (ht : TcbAddr t) :
    obj.Tcb.flags st t (L.wr s (core.num.U64.wrapping_add t 528#u64) v) = obj.Tcb.flags st t s := by
  rw [flags_ok, flags_ok, fip_tK ht 3456#u64 (by simp) (by simp) (by simp)]

/-- **`reply_caps` past writes that keep `t`'s TCB words but `FAULT_IP` and every word outside the TCBs
and nodes** (x86_64 `reply_caps_keep`, whose write set `W` misses the same words: the root slot words 0
and 8, the `REPLY` / `CAP` registers, the cap-slot words of `CnOff`). -/
theorem reply_caps_keep {T Cs Sg : Set U64} {s s' : S} {t rptr ep : U64}
    (ht' : TcbAddr t) (hCn : CnOff (L := L) T Cs Sg s t)
    (tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 528 →
      L.mem s' (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K))
    (oK : ∀ b, OutsideObjs st T Cs s b → L.mem s' b = L.mem s b)
    (hrc : fastpath.reply_caps st s t = ok (some (rptr, ep))) :
    fastpath.reply_caps st s' t = ok (some (rptr, ep)) := by
  obtain ⟨⟨sl, root, hsl, hroot, ⟨i, found, g, hi, hr, hc⟩, ⟨i1, found1, b0, b1, b3, b4, hi1, hr1, hc1⟩⟩⟩ :=
    reply_caps_some st hrc
  obtain ⟨C, hC0, hcl, hWc⟩ := hCn sl root hsl hroot
  have slotK : ∀ p r, C p r → ∀ m, cspace.mask r = ok m → ∀ x : U64,
      obj.Slot.cap st (cnSlot p (x &&& m)) s' = obj.Slot.cap st (cnSlot p (x &&& m)) s := by
    intro p r hp m hm x
    obtain ⟨h1, h2⟩ := hWc p r m x hp hm
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, oK _ h1.1, oK _ h2.1]
  have esl : sl = core.num.U64.wrapping_add t (core.num.U64.wrapping_mul layout.tcb.SLOT_CTABLE layout.cte.SIZE) := by
    simp only [obj.Tcb.slot, lift, bind_ok] at hsl; exact (ok_inj_ff hsl).symm
  have tf := ht'.fits
  have vsl : sl.val = t.val := by
    rw [esl]; simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    all_goals omega
  have e0 : sl = core.num.U64.wrapping_add t 0#u64 := by
    apply UScalar.eq_of_val_eq; rw [vsl, tcb_wadd_val ht' (by decide)]; simp
  have e8 : core.num.U64.wrapping_add sl 8#u64 = core.num.U64.wrapping_add t 8#u64 := by
    apply UScalar.eq_of_val_eq; rw [tcb_wadd_val ht' (by decide)]
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, vsl]; omega
  have hroot' : obj.Slot.cap st sl s' = ok root := by
    rw [← hroot]; unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, e8, e0,
      tK 0#u64 (by decide) (by decide) (by decide), tK 8#u64 (by decide) (by decide) (by decide)]
  have hregR : obj.Tcb.reg st t s' layout.reg.REPLY = obj.Tcb.reg st t s layout.reg.REPLY :=
    reg_keepK ht' (by simp [layout.reg.REPLY, layout.reg.X6]) (by simp [layout.reg.REPLY, layout.reg.X6]) tK
  have hregC : obj.Tcb.reg st t s' layout.reg.CAP = obj.Tcb.reg st t s layout.reg.CAP :=
    reg_keepK ht' (by simp [layout.reg.CAP, layout.reg.X0]) (by simp [layout.reg.CAP, layout.reg.X0]) tK
  have hr' : cspace.resolve_address_bits st s' root i cspace.WORD_BITS = ok (core.result.Result.Ok found) :=
    rab_loop_congr2 st C slotK hcl 66 root _ 65#u64 _ (by simp) hC0 hr
  have hr1' : cspace.resolve_address_bits st s' root i1 cspace.WORD_BITS = ok (core.result.Result.Ok found1) :=
    rab_loop_congr2 st C slotK hcl 66 root _ 65#u64 _ (by simp) hC0 hr1
  have hc' : obj.Slot.cap st found.slot s' = ok (capability.Cap.Reply rptr g) := by
    obtain ⟨p, r, m, y, hp, hm, hs⟩ := rab_loop_slot st C hcl 66 root _ 65#u64 found (by simp) hC0 hr
    rw [hs, slotK p r hp m hm y, ← hs]; exact hc
  have hc1' : obj.Slot.cap st found1.slot s' = ok (capability.Cap.Endpoint ep b0 b1 true b3 b4) := by
    obtain ⟨p, r, m, y, hp, hm, hs⟩ := rab_loop_slot st C hcl 66 root _ 65#u64 found1 (by simp) hC0 hr1
    rw [hs, slotK p r hp m hm y, ← hs]; exact hc1
  unfold fastpath.reply_caps
  rw [hsl]; simp only [bind_ok]
  rw [hroot']; simp only [bind_ok]
  rw [hregR, hi]; simp only [bind_ok]
  rw [hr']; simp only [bind_ok]
  rw [hc']; simp only [bind_ok]
  rw [hregC, hi1]; simp only [bind_ok]
  rw [hr1']; simp only [bind_ok]
  rw [hc1']; simp only [bind_ok, ↓reduceIte]

/-- **The local syscall prefix keeps the current thread and what `reply_caps` found** (x86_64
`local_prefix_keep`, on `lvr_prefix`; AArch64 form over the prefix's `update_timestamp`). -/
theorem local_prefix_keep {T Cs Sg : Set U64} {s s1 s2 : S} {a a2 : A} {t v : U64}
    (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcC : L.cpu s ∈ Cs)
    (et : sched.cur_thread st s = ok t) (htT : t ∈ T) (hCn : CnOff (L := L) T Cs Sg s t)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP v = ok s1)
    (hu : sched.update_timestamp st ar s1 a = ok (s2, a2)) (hA : P0.ArchTotal ar) :
    sched.cur_thread st s2 = ok t ∧ ∀ rptr ep, fastpath.reply_caps st s t = ok (some (rptr, ep)) →
      fastpath.reply_caps st s2 t = ok (some (rptr, ep)) := by
  have ht' := hT t htT
  obtain ⟨-, hW, et2⟩ := lvr_prefix ar hT hN et htT es1 hu hA
  exact ⟨et2, fun _ _ hrc => reply_caps_keep ht' hCn (lvr_tK hN htT ht' hW) (lvr_oK hN hcC htT ht' hW) hrc⟩

theorem rr_range : ¬ fl4_abi.syscall.SysReplyRecv < fl4_abi.syscall.SYSCALL_MIN ∧
    ¬ fl4_abi.syscall.SysReplyRecv > fl4_abi.syscall.SYSCALL_MAX := by
  constructor
  · unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SYSCALL_MIN
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)
  · unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SYSCALL_MAX
    first | decide | simp | (simp [IScalar.lt_equiv]) | (simp [IScalar.lt_equiv]; omega)

/-- **The general `syscall … SysReplyRecv` with its fast paths enabled, where `fastpath.reply_recv` runs
at the dispatch state** (x86_64 `syscall_rr_fast`, AArch64's `NEXT_IP - 4`). -/
theorem syscall_rr_fast {s s1 s2 s' : S} {a a2 a' : A} {t nx i1 : U64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : ¬ (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (eb : syscall.budget_ok st ar s1 a = ok (true, s2, a2))
    (hrr : fastpath.reply_recv st ar s2 a2 = ok (true, s', a')) :
    syscall.syscall st ar s a fl4_abi.syscall.SysReplyRecv true = ok (true, s', a') := by
  unfold syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [ef]; simp only [lift, bind_ok, if_neg c1, if_neg rr_range.1, if_neg rr_range.2]
  rw [eb]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, if_true, eq_self_iff_true]
  rw [hrr]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]

/-- **The general `syscall … true` of a trapped thread, where `fastpath.fault` runs after `budget_ok`**
(x86_64 `syscall_trap_fast`; AArch64 passes the `X8` read after the `FAULT_IP` write). -/
theorem syscall_trap_fast {s s1 s2 s' : S} {a a2 a' : A} {t nx i1 x8 : U64} {n : I64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (ex8 : obj.Tcb.reg st t s1 layout.reg.X8 = ok x8)
    (eb : syscall.budget_ok st ar s1 a = ok (true, s2, a2))
    (et2 : sched.cur_thread st s2 = ok t)
    (hf : fastpath.fault st ar s2 a2 t x8 = ok (true, s', a')) :
    syscall.syscall st ar s a n true = ok (true, s', a') := by
  unfold syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [ef]; simp only [lift, bind_ok, if_pos c1]
  rw [ex8]; simp only [bind_ok]
  unfold syscall.unknown_syscall_fault
  rw [eb]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
  rw [et2]; simp only [bind_ok, ↓reduceIte]
  rw [hf]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- **`syscall_local_same`: the AArch64 syscall entry beside the serial gate, where it ran, is the general
entry** `syscall.handle_syscall` (module docstring; x86_64 `syscall_local_same`, same hypotheses). -/
theorem syscall_local_same (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s s' : S} {a a' : A} {n : I64}
    {found : U64 × U64}
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t f, sched.cur_thread st s = ok t → obj.Tcb.flags st t s = ok f →
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 → n = fl4_abi.syscall.SysReplyRecv →
      fastpath.reply_caps st s t = ok (some found))
    (h : syscall.handle_syscall_local st ar s a n found = ok (true, s', a')) :
    syscall.handle_syscall st ar s a n = ok (s', a') := by
  obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
  have hT : TcbPlaced T := hSQ.tcbs
  have hcC : L.cpu s ∈ Cs := hSQ.cur
  have hN : NodePlaced st T s (L.cpu s) := hSQ.nodes _ hcC
  have hcT : L.curW s ∈ T := hSQ.curT
  obtain ⟨rptr, ep⟩ := found
  unfold syscall.handle_syscall_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have htT : t ∈ T := by
    rw [cur_thread_ok] at et; rw [← ok_inj_ff et]; exact hcT
  have ht' := hT t htT
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · -- the trap arm: `fastpath.fault` on `X8`
    rw [if_pos c1] at h
    obtain ⟨nx, enx, h⟩ := bind_eq_ok h
    obtain ⟨s1, es1, h⟩ := bind_eq_ok h
    obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
    obtain ⟨c, ec, h⟩ := bind_eq_ok h
    obtain ⟨b, eb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    simp only [↓reduceIte, if_pos c1] at h
    obtain ⟨x8, ex8, h⟩ := bind_eq_ok h
    have hb : syscall.budget_ok st ar s1 a = ok (true, s2, a1) := by
      unfold syscall.budget_ok
      rw [eu]; simp only [bind_ok, uncurry_apply_pair]
      exact check_budget_restart_suf ar ecsc ec eb
    obtain ⟨e1, hW, et2⟩ := lvr_prefix ar hT hN et htT es1 eu hA
    have ef : obj.Tcb.flags st t s1 = ok i := by rw [e1, flags_fip ht', ei]
    have ex8' : obj.Tcb.reg st t s1 layout.reg.X8 = ok x8 := by
      have k2 := reg_keepK (r := layout.reg.X8) ht' (by simp [layout.reg.X8]) (by simp [layout.reg.X8])
        (lvr_tK hN htT ht' hW)
      have k1 := reg_keepK (r := layout.reg.X8) (s2 := s1) ht' (by simp [layout.reg.X8])
        (by simp [layout.reg.X8]) (by rw [e1]; exact fip_tK ht')
      rw [k1, ← k2]; exact ex8
    have hs := syscall_trap_fast ar (n := n) et enx es1 ef c1 ex8' hb et2 h
    unfold syscall.handle_syscall
    rw [hs]; simp only [bind_ok, uncurry_apply_pair]
  · -- the ReplyRecv arm: `fastpath.reply_recv_found` with `found`
    rw [if_neg c1] at h
    by_cases c2 : (n != fl4_abi.syscall.SysReplyRecv) = true
    · rw [if_pos c2] at h; simp at h
    rw [if_neg c2] at h
    have hn : n = fl4_abi.syscall.SysReplyRecv := by simpa only [bne_iff_ne, ne_eq, not_not] using c2
    obtain ⟨nx, enx, h⟩ := bind_eq_ok h
    obtain ⟨s1, es1, h⟩ := bind_eq_ok h
    obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
    obtain ⟨c, ec, h⟩ := bind_eq_ok h
    obtain ⟨b, eb, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    simp only [↓reduceIte, if_neg c1] at h
    try dsimp only at h
    have hb : syscall.budget_ok st ar s1 a = ok (true, s2, a1) := by
      unfold syscall.budget_ok
      rw [eu]; simp only [bind_ok, uncurry_apply_pair]
      exact check_budget_restart_suf ar ecsc ec eb
    have hi0 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 := by
      simpa only [bne_iff_ne, ne_eq, not_not] using c1
    obtain ⟨et2, hrcK⟩ := local_prefix_keep ar hT hN hcC et htT (hCn t et) es1 eu hA
    have hrc := hrcK rptr ep (hfd t i et ei hi0 hn)
    have hrr : fastpath.reply_recv st ar s2 a1 = ok (true, s', a') := by
      unfold fastpath.reply_recv
      rw [et2]; simp only [bind_ok]
      rw [hrc]; simp only [bind_ok]
      exact h
    have ef : obj.Tcb.flags st t s1 = ok i := by
      rw [(lvr_prefix ar hT hN et htT es1 eu hA).1, flags_fip ht', ei]
    subst hn
    have hs := syscall_rr_fast ar et enx es1 ef c1 hb hrr
    unfold syscall.handle_syscall
    rw [hs]; simp only [bind_ok, uncurry_apply_pair]

/-- **The syscall local entry where it ran: the general entry's postconditions** (on the `true` results;
x86_64 `syscall_local_triple`). -/
theorem syscall_local_triple (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s : S} {a : A} {n : I64}
    {found : U64 × U64} {P : S × A → Prop}
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t f, sched.cur_thread st s = ok t → obj.Tcb.flags st t s = ok f →
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 → n = fl4_abi.syscall.SysReplyRecv →
      fastpath.reply_caps st s t = ok (some found))
    (hG : syscall.handle_syscall st ar s a n ⦃ P ⦄) :
    syscall.handle_syscall_local st ar s a n found ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.syscall.handle_syscall_local.p0 st ar s a n found L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := syscall_local_same ar hA hI hCn hfd e
  rw [hs, WP.spec_ok] at hG
  exact hG

/-- **A trapped-or-out-of-range entry asks nothing of `found`** (x86_64 `found_vacuous`): where the flags
word after the `FAULT_IP` write has `TRAP_SYSCALLS` set (or the number is outside the native range),
fl4-sync's `found` contract holds vacuously. -/
theorem found_vacuous {T Cs Sg : Set U64} {s : S} {n : I64} {found : U64 × U64}
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : n < fl4_abi.syscall.SYSCALL_MIN ∨ n > fl4_abi.syscall.SYSCALL_MAX ∨
      ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
        ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) ≠ 0#u64 ⦄) :
    ∀ t f, sched.cur_thread st s = ok t → obj.Tcb.flags st t s = ok f →
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 → n = fl4_abi.syscall.SysReplyRecv →
      fastpath.reply_caps st s t = ok (some found) := by
  intro t f et ef hf hn
  exfalso
  subst hn
  rcases hU with hU | hU | hU
  · exact rr_range.1 hU
  · exact rr_range.2 hU
  · obtain ⟨⟨Q, R, hSQ⟩, -⟩ := hI
    have htT : t ∈ T := by
      have et' := et
      rw [cur_thread_ok] at et'; rw [← ok_inj_ff et']; exact hSQ.curT
    have ht' := hSQ.tcbs t htT
    have h1 := hU t 0#u64 et
    rw [regA_fip ht', flags_fip ht', ef, WP.spec_ok] at h1
    exact h1 hf

/-! ## The declined entry (x86_64 `P1/FastLocalDecline.lean`) -/

variable (st) in
/-- **The general entry takes no unknown-syscall branch it would not take at the entry** (x86_64 `RoT`):
the number is in the native range, or the current thread traps its syscalls (flags at the entry state). -/
def SysRoT (s : S) (n : I64) : Prop :=
  (¬ n < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ n > fl4_abi.syscall.SYSCALL_MAX) ∨
    ∃ t f, sched.cur_thread st s = ok t ∧ obj.Tcb.flags st t s = ok f ∧
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true

/-- The tail after the prefix's `update_timestamp` declines at the state it starts from. -/
theorem sys_tail_false {s2 s' : S} {a1 a' : A} {t i1 : U64} {rp ep : U64}
    (h : (do
      let csc ← sched.cur_sc st s2
      let i3 ← sched.consumed st s2
      let b ← sporadic.sufficient st ar s2 a1 csc i3
      if b then
        if i1 != 0#u64 then
          let i4 ← obj.Tcb.reg st t s2 layout.reg.X8
          fastpath.fault st ar s2 a1 t i4
        else fastpath.reply_recv_found st ar s2 a1 t rp ep
      else ok (false, s2, a1)) = ok (false, s', a')) :
    s' = s2 ∧ a' = a1 := by
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact lvr_fin h
  simp only [↓reduceIte] at h
  by_cases c : (i1 != 0#u64) = true
  · rw [if_pos c] at h
    obtain ⟨x8, -, h⟩ := bind_eq_ok h
    exact fault_decline st ar h
  · rw [if_neg c] at h
    exact reply_recv_found_decline st ar h

set_option maxHeartbeats 4000000 in
/-- **A declined `handle_syscall_local`** (x86_64 `syscall_local_decline`): the entry state, or the prefix
(trapped, or ReplyRecv). -/
theorem syscall_local_decline {s s' : S} {a a' : A} {n : I64} {found : U64 × U64}
    (h : syscall.handle_syscall_local st ar s a n found = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ (LocalPre (st := st) ar s a (s', a') ∧ SysRoT st s n) := by
  obtain ⟨rp, ep⟩ := found
  unfold syscall.handle_syscall_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases c1 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos c1] at h
    right
    obtain ⟨nx, enx, h⟩ := bind_eq_ok h
    obtain ⟨s1, es1, h⟩ := bind_eq_ok h
    obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    try dsimp only at h
    obtain ⟨rfl, rfl⟩ := sys_tail_false (st := st) ar h
    exact ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inr ⟨t, i, et, ei, c1⟩⟩
  · rw [if_neg c1] at h
    by_cases c2 : (n != fl4_abi.syscall.SysReplyRecv) = true
    · rw [if_pos c2] at h
      exact Or.inl (lvr_fin h)
    · rw [if_neg c2] at h
      right
      have hn : n = fl4_abi.syscall.SysReplyRecv := by simpa only [bne_iff_ne, ne_eq, not_not] using c2
      obtain ⟨nx, enx, h⟩ := bind_eq_ok h
      obtain ⟨s1, es1, h⟩ := bind_eq_ok h
      obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
      try simp only [uncurry_apply_pair] at h
      try dsimp only at h
      obtain ⟨rfl, rfl⟩ := sys_tail_false (st := st) ar h
      subst hn
      exact ⟨⟨t, nx, s1, et, enx, es1, eu⟩, Or.inl rr_range⟩

end

end Fl4ProofsA64.P1
