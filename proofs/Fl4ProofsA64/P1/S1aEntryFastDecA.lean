/-
P1 (aarch64, Wave 16 slot 4, T4): **`syscall.syscall` with `fast = true` reaches `S1aStepEnt` through the Wave 13–15 `fast = false` theorems**.

`syscall.syscall … true` differs from `… false` in two places only (`Funs.lean`, `syscall.syscall`): `SysReplyRecv` tries `fastpath.reply_recv`, and
`unknown_syscall_fault` tries `fastpath.fault` (reached by the trapped `SVC` and by every out-of-range number). AArch64 has no `fastpath_call`: `Call`,
`Send`, `Recv`, `Yield`, … under `fast = true` are the general dispatch verbatim.
* `FastPre`: the per-run read facts of the two hit routes (`RRPreAt` of P1/FastRRSame; `UsfPre` / `HusPre` of S1aEntryFastFaultA), each behind the
  run's own prefix (cur_thread, `NEXT_IP`, `FAULT_IP` write, flags, number range): hypotheses of the statement, vacuous off the runs where a fast path answers.
* `syscall_same`: a `true` run ends where the `fast = false` run ends (`rr_hit_same`, `usf_same`, `hus_same`; `StoreExt` [P]).
* `syscall.syscall.fast_of_general`: **any** postcondition proved of `syscall … false` holds of `syscall … true` — a declined fast path is the general run
  (`syscall_decline`), an answered one is `syscall_same` — so every Wave 13–15 `.chain` / `.ent` (`Send`, `Recv`, `ReplyRecv`, `Call`, `Yield`, out-of-range) carries
  over to the fast entry; `syscall.syscall.replyRecv.fast.ent` and `syscall.syscall.unkTotal.fast.ent` are the two hit-route instances.
Named premises: [P] `P0.StoreTotal`, `P0.ArchTotal`, `StoreExt`; the `FastPre` facts; `.ent` additionally [S] the run keeps `ksb`. No new [J]/[W]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntryFastFaultA
import Fl4ProofsA64.P1.S1aEntryFastRRA
import Fl4ProofsA64.P1.S1aEntrySysUnkTA
import Fl4ProofsA64.P1.S1aEntrySysReplyRecvA
import Fl4ProofsA64.P1.S1aEntryTop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **The read facts of the two hit routes of `syscall … true` from `s`** (module docstring). -/
structure FastPre (s : S) (a : A) (n : I64) : Prop where
  rr : RRPreAt (L := L) ar s a
  trap : ∀ (t nx i1 x8 : U64) (s1 : S), sched.cur_thread st s = ok t → obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx →
    obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →
    obj.Tcb.flags st t s1 = ok i1 → (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true →
    obj.Tcb.reg st t s1 layout.reg.X8 = ok x8 → UsfPre (L := L) ar s1 a x8
  unk : ∀ (t nx i1 : U64) (s1 : S), sched.cur_thread st s = ok t → obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx →
    obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →
    obj.Tcb.flags st t s1 = ok i1 → ¬ (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true →
    (n < fl4_abi.syscall.SYSCALL_MIN ∨ n > fl4_abi.syscall.SYSCALL_MAX) → HusPre (L := L) ar s1 a n

/-- **A `true` run of the fast entry ends where the general entry ends** (module docstring). -/
theorem syscall_same (hX : StoreExt st) {s : S} {a : A} {n : I64} {s' : S} {a' : A}
    (hP : FastPre (L := L) ar s a n)
    (h : syscall.syscall st ar s a n true = ok (true, s', a')) :
    syscall.syscall st ar s a n false = ok (false, s', a') := by
  have h' := spec_of_eq_fd h
  clear h
  unfold syscall.syscall at h'
  simp only [lift, bind_ok] at h'
  obtain ⟨t, et, h'⟩ := spec_bind_inv h'
  obtain ⟨nx, enx, h'⟩ := spec_bind_inv h'
  obtain ⟨s1, es1, h'⟩ := spec_bind_inv h'
  obtain ⟨i1, ef, h'⟩ := spec_bind_inv h'
  by_cases c1 : (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · simp only [if_pos c1] at h'
    obtain ⟨i3, ex8, h'⟩ := spec_bind_inv h'
    exact syscall_trap_general ar et enx es1 ef c1 ex8
      (usf_same ar hX (hP.trap t nx i1 i3 s1 et enx es1 ef c1 ex8) (eq_of_spec_fd h'))
  simp only [if_neg c1] at h'
  by_cases c2 : n < fl4_abi.syscall.SYSCALL_MIN
  · simp only [if_pos c2] at h'
    exact syscall_unk_general ar et enx es1 ef c1 (Or.inl c2)
      (hus_same ar hX (hP.unk t nx i1 s1 et enx es1 ef c1 (Or.inl c2)) (eq_of_spec_fd h'))
  simp only [if_neg c2] at h'
  by_cases c3 : n > fl4_abi.syscall.SYSCALL_MAX
  · simp only [if_pos c3] at h'
    exact syscall_unk_general ar et enx es1 ef c1 (Or.inr c3)
      (hus_same ar hX (hP.unk t nx i1 s1 et enx es1 ef c1 (Or.inr c3)) (eq_of_spec_fd h'))
  simp only [if_neg c3] at h'
  obtain ⟨⟨b, s2, a1⟩, e, h'⟩ := spec_bind_inv h'
  try simp only [uncurry_apply_pair] at h'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h'
    fd_absurd h'
  simp only [↓reduceIte] at h'
  by_cases c4 : n = fl4_abi.syscall.SysReplyRecv
  · simp only [if_pos c4] at h'
    obtain ⟨⟨b1, s3, a2⟩, e2, h'⟩ := spec_bind_inv h'
    try simp only [uncurry_apply_pair] at h'
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h'
      fd_absurd h'
    · simp only [↓reduceIte, WP.spec_ok, Prod.mk.injEq, true_and] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact rr_hit_same ar hX et enx es1 ef c1 c4 c2 c3 e (hP.rr t nx s1 s2 a1 et enx es1 e) e2
  · simp only [if_neg c4] at h'
    fd_absurd h'

/-- **Any postcondition of the general entry holds of the fast entry** (module docstring). -/
theorem syscall.syscall.fast_of_general (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {s : S} {a : A} {n : I64} (hP : FastPre (L := L) ar s a n) {Q : S → Prop}
    (hgen : syscall.syscall st ar s a n false ⦃ _ s' _ => Q s' ⦄) :
    syscall.syscall st ar s a n true ⦃ _ s' _ => Q s' ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.syscall.syscall.p0 st ar s a n true hS hA)
  rw [e, WP.spec_ok]
  cases b
  · rw [syscall_decline st ar e, WP.spec_ok] at hgen
    simpa only [WP.uncurry'_pair] using hgen
  · rw [syscall_same ar hX hP e, WP.spec_ok] at hgen
    simpa only [WP.uncurry'_pair] using hgen

end

namespace W7.R.ST
open Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- **The `ReplyRecv`-class `syscall` with `fast = true`: `S1aStepEnt`** (the accepted `fastpath.reply_recv` route included; `fast_of_general` on
`syscall.syscall.replyRecv.ent`). -/
theorem syscall.syscall.replyRecv.fast.ent (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool} (hF : FastPre (L := L) ar s a number)
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : RrPre st ar H Cs OS U Ac extra slot rg blk rep s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hF (syscall.syscall.replyRecv.ent hA a hnum D Pz hpre hU hksb)

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall` with `fast = true`: `S1aStepEnt`** (the accepted `fastpath.fault` route included). -/
theorem syscall.syscall.unkTotal.fast.ent (hS : P0.StoreTotal st) (hA : P0.ArchTotal ar) (hX : StoreExt st)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} (hF : FastPre (L := L) ar s a number)
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number true ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.fast_of_general ar hS hA hX hF (syscall.syscall.unkTotal.ent hA a hu D Pz hpre hU hksb)

end W7.R.ST
end Fl4ProofsA64.P1
