-- GENERATED from Fl4Proofs/P2/AccessNbwPath.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the accepted NBWait local path on the guarded store (line P2-NBW)

`syscall.handle_nbwait_local.guard_acc`: an accepted run of the NBWait local path (`true`) on any store `gS`
answering as `st` on `R` / `W` (`GRd` / `GWr`, e.g. `guard st R W`) ends exactly as the real run, given the words
each step touches, stated where the step runs (run-relative), as `AccessIoPath`'s `guard_acc`:

* at the entry state: the node's words (read and written), the current thread's flags, `NEXT_IP` (read) and
  `FAULT_IP` (written);
* after the prefix (`FAULT_IP` write, `update_timestamp`), `NbwMid`: the current thread's `CAP`, `YIELD_TO`,
  `SC`, `IN_QUEUE`, affinity / domain words, `BADGE` (written), its CSpace walk (`lookup_cap.guardM`'s premises),
  the current SC's head refill, `schedulable_here`'s words, `n`'s `BOUND_TCB`, `SC`, `TAIL_STATE` (read and
  written) and `BADGE`, and the placement facts `receive_signal.guard_nb` uses;
* after the receive, `FinOK`: `finish.guard_resume`'s premises, with the entry's kernel base and core.

* `nbw_match_true`: the local entry's `may_receive` match answers `true` only on a `Notification n _ _ true` cap
  with `n` unbound or bound to the caller (and keeps the thread).

Generic over the Arch instance. Premises: none (the hypotheses are the run-relative sets, discharged at the
path's entry).

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the prefix writes `NEXT_IP - 4`; other deltas are
marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessNbwRecv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- The words the steps between the prefix and the receive touch, at the post-prefix state `s2` (entry `s`,
current thread `t`, notification `n`; `C` the CNodes the CSpace walk may enter, `sl` the thread's CTABLE slot). -/
structure NbwMid (R W : U64 → Prop) (s s2 : S) (t n : U64) (C : U64 → U64 → Prop) (sl : U64) : Prop where
  k : L.ksb s2 = L.ksb s
  c : L.cpu s2 = L.cpu s
  cur : L.curW s2 = t
  cap : R (regA t layout.reg.CAP)
  yld : R (core.num.U64.wrapping_add t 3472#u64)
  sc : R (scA t)
  inq : R (inqA t)
  af : R (affA t)
  dom : R (core.num.U64.wrapping_add t 3432#u64)
  wbr : W (regA t layout.reg.BADGE)
  hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl
  hR0 : R sl
  hR8 : R (core.num.U64.wrapping_add sl 8#u64)
  hRc : WalkRc (st := st) R s2 C
  hcl : WalkCl (st := st) s2 C
  hroot : ∀ p r gs g, obj.Slot.cap st sl s2 = ok (.CNode p r gs g) → C p r
  hRf : ∀ y, cspace.lookup_slot st s2 t (L.mem s2 (regA t layout.reg.CAP)) = ok (.Ok y) →
    R y.slot ∧ R (core.num.U64.wrapping_add y.slot 8#u64)
  rh : RdHead (L := L) R s2 (L.cscW s2)
  td : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem s2 (tmA (L := L) s2)) 3528#u64)
  rs : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → R (scA (L.mem s2 (rhA (L := L) s2))) ∧
    RdHead (L := L) R s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
  dt : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.DOMAIN_TIME)
  cd : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN)
  nbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB)
  /-- `n`'s words the run reads and writes once it found `n` unbound or bound to the caller. -/
  nw : L.mem s2 (ntfnBtA n) = 0#u64 ∨ L.mem s2 (ntfnBtA n) = t →
    R (ntfnScA n) ∧ R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
      W (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧ R (core.num.U64.wrapping_add n layout.ntfn.BADGE)
  aBg : Aligned (regA t layout.reg.BADGE)
  aTs : Aligned (epTSA n)
  hD : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt s2 (L.cpu s2) layout.node.CUR_SC) →
    Aligned w ∧ w ≠ regA t layout.reg.BADGE ∧ w ≠ epTSA n

/-- **The `may_receive` match answers `true`** only on a receive-right notification cap naming `n`, unbound or
bound to the caller. -/
theorem nbw_match_true {t n bound t1 : U64} {r : core.result.Result capability.Cap error.Exc}
    (h : (match r with
      | core.result.Result.Ok c =>
        match c with
        | capability.Cap.Null => ok (t, false)
        | capability.Cap.Untyped _ _ _ _ => ok (t, false)
        | capability.Cap.Endpoint _ _ _ _ _ _ => ok (t, false)
        | capability.Cap.Notification ptr _ _ recv =>
          if ptr = n
          then
            if recv
            then if bound = 0#u64
                 then ok (t, true)
                 else ok (t, bound = t)
            else ok (t, false)
          else ok (t, false)
        | capability.Cap.Reply _ _ => ok (t, false)
        | capability.Cap.CNode _ _ _ _ => ok (t, false)
        | capability.Cap.Thread _ => ok (t, false)
        | capability.Cap.IrqControl => ok (t, false)
        | capability.Cap.IrqHandler _ => ok (t, false)
        | capability.Cap.Zombie _ _ _ => ok (t, false)
        | capability.Cap.Domain => ok (t, false)
        | capability.Cap.SchedContext _ _ => ok (t, false)
        | capability.Cap.SchedControl _ => ok (t, false)
        | capability.Cap.Frame _ _ _ _ _ _ _ _ => ok (t, false)
        | capability.Cap.PageTable _ _ _ _ => ok (t, false)
        | capability.Cap.PageDirectory _ _ _ _ => ok (t, false)
        | capability.Cap.Pdpt _ _ _ _ => ok (t, false)
        | capability.Cap.Pml4 _ _ _ => ok (t, false)
        | capability.Cap.Vcpu _ => ok (t, false)
        | capability.Cap.Ept _ _ _ _ _ => ok (t, false)
        | capability.Cap.AsidControl => ok (t, false)
        | capability.Cap.AsidPool _ _ => ok (t, false)
        | capability.Cap.IoPortControl => ok (t, false)
        | capability.Cap.IoPort _ _ _ => ok (t, false)
        | capability.Cap.TdxControl => ok (t, false)
        | capability.Cap.HighVSpace _ _ _ => ok (t, false)  -- a64: the extra cap arm
      | core.result.Result.Err _ => ok (t, false) : Result (U64 × Bool)) = ok (t1, true)) :
    t1 = t ∧ ∃ x g, r = .Ok (.Notification n x g true) ∧ (bound = 0#u64 ∨ bound = t) := by
  rcases r with c | e
  · cases c <;> try (simp at h; done)
    case Notification ptr x g recv =>
      dsimp only at h
      by_cases hp : ptr = n
      · rw [if_pos hp] at h
        cases recv
        · simp at h
        · simp only [↓reduceIte] at h
          by_cases hb : bound = 0#u64
          · rw [if_pos hb] at h
            have e := ok_inj_ff h
            simp only [Prod.mk.injEq] at e
            exact ⟨e.1.symm, x, g, by rw [hp], Or.inl hb⟩
          · rw [if_neg hb] at h
            have e := ok_inj_ff h
            simp only [Prod.mk.injEq, decide_eq_true_eq] at e
            exact ⟨e.1.symm, x, g, by rw [hp], Or.inr e.2⟩
      · rw [if_neg hp] at h; simp at h
  · simp at h

set_option maxHeartbeats 4000000 in
/-- **`syscall.handle_nbwait_local.guard_acc`: the accepted NBWait local path on the guarded store ends as the
real run** (module docstring). -/
theorem syscall.handle_nbwait_local.guard_acc {A : Type} (ar : machine.Arch A) {s s' : S} {a a' : A}
    {number : I64} {n : U64}
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) ∧ W (L.nodeAt s (L.cpu s) o))
    (hfl : R (core.num.U64.wrapping_add (L.curW s) 3456#u64))
    (hnx : R (regA (L.curW s) layout.reg.NEXT_IP)) (hfi : W (regA (L.curW s) layout.reg.FAULT_IP))
    (hmid : ∀ nx s1 s2 a1, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      ∃ C sl, NbwMid (L := L) R W s s2 (L.curW s) n C sl)
    (hfin : ∀ nx s1 s2 a1 s3 a2, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      sched.action st s2 = ok sched.ACTION_RESUME_CURRENT → obj.Tcb.yield_to st (L.curW s) s2 = ok 0#u64 →
      fastpath.schedulable_here st s2 (L.curW s) = ok true →
      L.mem s2 (scA (L.curW s)) = L.cscW s2 → L.mem s2 (ntfnScA n) = 0#u64 →
      notification.receive_signal st ar s2 a1 (L.curW s) n false = ok (s3, a2) →
      FinOK (L := L) gS R W ar s s3 a2)
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    syscall.handle_nbwait_local gS ar s a number n = ok (true, s', a') := by
  unfold syscall.handle_nbwait_local at h ⊢
  revert h
  rw [sched.cur_thread.guard (gS := gS) s (hNd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).1,
    cur_thread_ok]
  simp only [bind_ok]
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  rw [obj.Tcb.flags.guard (gS := gS) _ s hfl]
  refine tr_bind_same (fun i _ => ?_)
  refine tr_bind_same (fun i1 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind (fun x hx _ => by rw [obj.Tcb.reg.guard _ s _ hnx]; exact hx) (fun nx enx => ?_)
  simp only [lift, bind_ok]
  refine tr_bind (fun x hx _ => by rw [obj.Tcb.set_reg.guard _ s _ _ hfi]; exact hx) (fun s1 es1 => ?_)
  have e1 : s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 4#u64) := by  -- a64: 2#u64->4#u64
    rw [set_reg_ok'] at es1; exact (ok_inj_ff es1).symm
  have k1 : L.ksb s1 = L.ksb s := by rw [e1, L.ksb_wr]
  have c1 : L.cpu s1 = L.cpu s := by rw [e1, LawfulStore.cpu_wr]
  refine tr_bind (fun x hx _ => by
      rw [sched.update_timestamp.guard ar s1 a (LT.nd_at hNd k1 c1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
        (LT.nd_at hNd k1 c1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).2
        (LT.nd_at hNd k1 c1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1
        (LT.nd_at hNd k1 c1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).2]; exact hx)
    (fun x eu => ?_)
  obtain ⟨s2, a1⟩ := x
  try simp only [uncurry_apply_pair]
  obtain ⟨C, sl, M⟩ := hmid nx s1 s2 a1 enx es1 eu
  have nd2 := LT.nd_at hNd M.k M.c
  rw [sched.cur_sc.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1]
  refine tr_bind_same (fun csc ecsc => ?_)
  rw [obj.Ntfn.bound_tcb.guard (gS := gS) n s2 M.nbt]
  refine tr_bind_same (fun bound ebound => ?_)
  rw [obj.Tcb.reg.guard (gS := gS) _ s2 _ M.cap]
  refine tr_bind_same (fun cptr ecptr => ?_)
  have ecp' : cptr = L.mem s2 (regA (L.curW s) layout.reg.CAP) := by rw [reg_ok] at ecptr; exact (ok_inj_ff ecptr).symm
  subst ecp'
  refine tr_bind (fun r hr _ => cspace.lookup_cap.guardM C M.hsl M.hR0 M.hR8 M.hRc M.hcl M.hroot M.hRf hr)
    (fun r er => ?_)
  refine tr_bind_same (fun p ep => ?_)
  obtain ⟨t1, mr⟩ := p
  try simp only [uncurry_apply_pair]
  try dsimp only
  refine tr_ite (fun hmr => ?_) (fun _ h => h)
  subst hmr
  obtain ⟨rfl, x0, g0, rfl, hbd⟩ := nbw_match_true ep
  have hbd' : L.mem s2 (ntfnBtA n) = 0#u64 ∨ L.mem s2 (ntfnBtA n) = L.curW s := by
    rw [eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) s2 n)] at ebound
    rw [ok_inj_ff ebound]; exact hbd
  obtain ⟨nsc, nts, wts, nbg⟩ := M.nw hbd'
  rw [obj.Ntfn.sc.guard (gS := gS) n s2 nsc]
  refine tr_bind_same (fun i4 ei4 => ?_)
  refine tr_ite (fun _ h => h) (fun hi4 => ?_)
  rw [obj.Tcb.sc.guard (gS := gS) _ s2 M.sc]
  refine tr_bind_same (fun i5 ei5 => ?_)
  refine tr_ite (fun _ h => h) (fun hi5 => ?_)
  rw [sched.action.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).1]
  refine tr_bind_same (fun i6 ei6 => ?_)
  refine tr_ite (fun _ h => h) (fun hi6 => ?_)
  rw [obj.Tcb.yield_to.guard (gS := gS) _ s2 M.yld]
  refine tr_bind_same (fun i7 ei7 => ?_)
  refine tr_ite (fun _ h => h) (fun hi7 => ?_)
  rw [sched.consumed.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).1]
  refine tr_bind_same (fun i8 _ => ?_)
  have ecsc' : csc = L.cscW s2 := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)] at ecsc; exact (ok_inj_ff ecsc).symm
  subst ecsc'
  rw [sporadic.sufficient.guard (gS := gS) ar s2 a1 _ i8 M.rh]
  refine tr_bind_same (fun b2 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  rw [fastpath.schedulable_here.guard (gS := gS) s2 (L.curW s)
    (nd2 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
    (nd2 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).1
    (nd2 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).1
    M.td M.rs M.dt M.cd M.af M.dom M.sc M.inq]
  refine tr_bind_same (fun b3 eb3 => ?_)
  refine tr_ite (fun hb3 => ?_) (fun _ h => h)
  -- the facts the receive reads
  have hsc : L.mem s2 (scA (L.curW s)) = L.cscW s2 := by
    rw [tcb_sc_ok] at ei5
    simp only [bne_iff_ne, ne_eq, not_not] at hi5
    rw [← hi5]; exact (ok_inj_ff ei5)
  have hn0 : L.mem s2 (ntfnScA n) = 0#u64 := by
    rw [eq_of_spec_fd (obj.Ntfn.sc.val (L := L) s2 n)] at ei4
    simp only [bne_iff_ne, ne_eq, not_not] at hi4
    rw [← hi4]; exact (ok_inj_ff ei4)
  have et2 : sched.cur_thread st s2 = ok (L.curW s) := by rw [cur_thread_ok, M.cur]
  rw [syscall.handle_recv.guard_nbw (gS := gS) ar s2 a1 C
      (nd2 _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).1 M.cur M.cap M.hsl M.hR0 M.hR8
      M.hRc M.hcl M.hroot M.hRf er M.nbt hbd' nts wts nbg M.wbr M.sc nsc
      (nd2 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1 M.aBg M.aTs M.hD hsc hn0,
    handle_recv_nbw_eq st ar s2 a1 et2 (reg_ok s2 _ _) er ebound hbd]
  refine tr_bind_same (fun y ey => ?_)
  obtain ⟨s3, a2⟩ := y
  try simp only [uncurry_apply_pair]
  have F := by
    simp only [bne_iff_ne, ne_eq, not_not] at hi6 hi7
    subst hi6 hi7 hb3
    exact hfin nx s1 s2 a1 s3 a2 enx es1 eu ei6 ei7 eb3 hsc hn0 ey
  rw [syscall.finish.guard_resume ar s3 a2 (LT.nd_at hNd F.k F.c) F.nd F.td F.rs F.ha F.hsw F.hfr F.hact F.hvc]
  exact fun h => h

end

end Fl4ProofsA64.P2.PathObl
