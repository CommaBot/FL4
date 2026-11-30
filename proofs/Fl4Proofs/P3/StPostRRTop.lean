/-
P3 (line stpost, generation 4): **the ReplyRecv kernel entry at stable ghosts, where the fast path
accepts** (KEntryU's `kernel_entryJ13PUGMD4S` restricted to `SysReplyRecv` at a dispatch state
whose `fastpath.reply_recv` accepts).

* `kernel_entry_rrSt`: the general path `handle_syscall_old` from a `JAtZ Z H Cs` entry state with
  the trap flag clear and `SysReplyRecv`, under `kernel_entryJ13PUGMD4S`'s inputs (`hFin`, platform premises; no `hDL`: the Reply cap's
  decode is StPostInv's, not `JDecMRLK`; no `hK`: the dispatch state's `cnf`, `ctnq` and
  `JMidPerfHypQ` are derived from `hS : SInvB σ` and `hQ` as `KDispHypsKV27.to26`,
  `KDispHypsKV27b.to27` and `KDispHyps28M.to27M` derive them),
  given `hacc` (the passing budget check of this entry reaches a dispatch state where
  `fastpath.reply_recv` accepts), `hRPd : P1.RRPreAt` (`JAtZ.rrPreAt` gives it) and `hRV` (as `JAtZ.rrPreAt`):
  every outcome is a `fl4KernelEntrySyscall true .sysReplyRecv` outcome with `RJ`, `MR` **and**
  `JStab Z H Cs`. The FAULT_IP write as the template; the budget stop by `JAtZ.budgetOkBSt` and
  `jat_finishJRNMSt` (StPostEv); the dispatch by StPostRecv's `dispatch_replyRecvJStF` with the
  Reply cap from `reply_recv_acc` / `reply_caps_some` / `RCaps.replyLookup` and `hMid` from
  StPostRRMid's `rrMid_of` (`RRPl` by `P1.rrPl_lk` at the dispatch `JAtZ`, `RRSum` by
  `JAtZ.rrSum`); no preemption (the Reply-cap invocation is never preempted); the finish by
  `jat_finishJRNMSt`.

* (P2-NBW gen 6) `dispatch_rrMidSt`: the dispatch tail above (Reply cap, `JMidPerfHypQ`,
  `dispatch_replyRecvJStF`) given the mid result, shared with StPostRRVm's `kernel_entry_rrVmSt`.

Premises: `kernel_entryJ13PUGMD4S`'s (a subset) and `hacc` / `hRPd` / `hRV` above; the receive's
[W] `JMidRecvHypSt` is gone (StPostRecv), and no [W] is left: `JMidPerfHypQ` comes from
`jMidPerfHypQ_of2` with `jPerfRegHyp_27b` / `jPerfIrqSlotHyp_27b`.
-/
import Fl4Proofs.P3.StPostDisp
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P1
open fl4_core Fl4Proofs.P0.Consts

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

set_option maxHeartbeats 1600000 in
/-- (stpost) **An accepted ReplyRecv run beside the gate accepts at its dispatch state**: where
`handle_syscall_local … SysReplyRecv` returns `true` and the trap flag is clear, the general
entry's `FAULT_IP` write and passing `budget_ok` reach a state where `fastpath.reply_recv`
accepts (`syscall_local_same`'s ReplyRecv arm; `budget_ok` and the reads deterministic). -/
theorem syscall_local_rr_acc (hA : P0.ArchTotal ar) {T Cs Sg : Set U64} {s s' : S} {a a' : A}
    {found : U64 × U64}
    {Ω Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hCn : ∀ t, sched.cur_thread st s = ok t → CnOff (L := L) T Cs Sg s t)
    (hfd : ∀ t f, sched.cur_thread st s = ok t → obj.Tcb.flags st t s = ok f →
      (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 → fl4_abi.syscall.SysReplyRecv = fl4_abi.syscall.SysReplyRecv →
      fastpath.reply_caps st s t = ok (some found))
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (h : syscall.handle_syscall_local st ar s a fl4_abi.syscall.SysReplyRecv found = ok (true, s', a')) :
    ∀ ct nx s2 a2, sched.cur_thread st s = ok ct → obj.Tcb.reg st ct s layout.reg.NEXT_IP = ok nx →
      syscall.budget_ok st ar (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) a =
        ok (true, s2, a2) → ∃ r : S × A, fastpath.reply_recv st ar s2 a2 = ok (true, r) := by
  intro ct nx s2 a2 hct hnx hb2
  obtain ⟨⟨Q, R, hSQ⟩, -, -, -, -⟩ := hI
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
  have hi0 : (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 := by
    have hf := hflag t 0#u64 et
    rw [flags_fip ht', ei, WP.spec_ok] at hf
    exact hf
  have c1 : ¬ (i &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by simp [hi0]
  rw [if_neg c1] at h
  have c2 : ¬ (fl4_abi.syscall.SysReplyRecv != fl4_abi.syscall.SysReplyRecv) = true := by simp
  rw [if_neg c2] at h
  obtain ⟨nx', enx, h⟩ := bind_eq_ok h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2', a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte, if_neg c1] at h
  try dsimp only at h
  have hb : syscall.budget_ok st ar s1 a = ok (true, s2', a1) := by
    unfold syscall.budget_ok
    rw [eu]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc ec eb
  obtain ⟨et2, hrcK⟩ := local_prefix_keep ar hT hN hcC et htT (hCn t et) es1 hb hA
  have hrc := hrcK rptr ep (hfd t i et ei hi0 rfl)
  have hrr : fastpath.reply_recv st ar s2' a1 = ok (true, s', a') := by
    unfold fastpath.reply_recv
    rw [et2]; simp only [bind_ok]
    rw [hrc]; simp only [bind_ok]
    exact h
  have e1 : ct = t := ok_inj_ff (hct.symm.trans et)
  subst e1
  have e2 : nx = nx' := ok_inj_ff (hnx.symm.trans enx)
  subst e2
  have hs1 := set_fip_wr ht' es1
  rw [← hs1, hb] at hb2
  have e3 := ok_inj_ff hb2
  simp only [Prod.mk.injEq] at e3
  obtain ⟨-, rfl, rfl⟩ := e3
  exact ⟨(s', a'), hrr⟩

end

end Fl4Proofs.P1

namespace Fl4Proofs.P3.SInvR.G5
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3 Fl4Proofs.P3.SInvR.G4

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 6) **The ReplyRecv dispatch at the general entry's dispatch state, given the Reply-cap
invocation's mid result** (the common tail of `kernel_entry_rrSt` and StPostRRVm's `kernel_entry_rrVmSt`:
the Reply cap by `reply_caps_some` / `RCaps.replyLookup`, `JMidPerfHypQ` by `jMidPerfHypQ_of2`, the dispatch
by `dispatch_replyRecvJStF`). -/
theorem dispatch_rrMidSt [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {σ : Fl4Spec.State Unit} (s2 : S) (a2 : A)
    (σb : Fl4Spec.State Unit) (J' : JAtZ (L := L) arI AR Z H Cs Ac Lst D s2 a2 σb) [VxE Z] (hni : Entered σ)
    (hS : SInvAll.SInvB σ) (hBA : BudgetAt σ σb true) (hnd : Fl4Spec.numDomains = 1) (hnib : Entered σb)
    (hcnf : ∀ x, σb.kheap σb.curThread = some (.tcb x) → x.tcbFault = none)
    (hqb : ∀ d p, σb.curThread ∉ σb.readyQueues d p)
    (hA : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hM : MachPlat arI MR) (hKD : MRKeepD arI MR) (hMb : MR a2 σb.machineState)
    {t2 rptr2 ep2 : U64} (hct2 : sched.cur_thread st s2 = ok t2)
    (hrc2 : fastpath.reply_caps st s2 t2 = ok (some (rptr2, ep2)))
    (hmid : ∃ (t : U64) (X8 : S) (a8 : A) (rptr ep : U64), sched.cur_thread st s2 = ok t ∧
      syscall.handle_invocation st arI s2 a2 false false true true (L.mem s2 (regA t layout.reg.REPLY)) =
        ok (.Ok (), X8, a8) ∧ RRMidSt (st := st) X8 t rptr ep) :
    syscall.dispatch_syscall st arI s2 a2 fl4_abi.syscall.SysReplyRecv ⦃ r =>
      ∃ y ∈ ((Fl4Spec.fl4HandleSyscall (Z := Unit) true .sysReplyRecv).run σb).1, y.1 = .ok () ∧
        RelTopM (L := L) r.1 y.2 ∧ JStabR (L := L) arI AR Z H Cs r.1 r.2 y.2 ∧ MR r.2 y.2.machineState ⦄ := by
  obtain ⟨i, found, g, hi, hls, hcap⟩ := (P1.reply_caps_some st hrc2).replyLookup
  have hiv : i = L.mem s2 (regA t2 layout.reg.REPLY) := by
    rw [P1.reg_ok] at hi; exact (P1.ok_inj_ff hi).symm
  subst hiv
  obtain ⟨t3, X8, a8, rptr, ep, hct3, hinv, hMs⟩ := hmid
  have e23 : t3 = t2 := P1.ok_inj_ff (hct3.symm.trans hct2)
  subst e23
  have hME := J'.midEntry hnib hcnf
  have hcq : MidRun.CQ σb.curThread σb :=
    ⟨⟨rfl, fun x hx => ⟨hME.run x hx, hME.nf x hx⟩⟩, hqb, by rw [hnib.2]; intro e; cases e⟩
  have hPQ : MidRun.JMidPerfHypQ true (Fl4Spec.toBl (L.mem s2 (regA t3 layout.reg.REPLY)).bv) σb :=
    MidRun.jMidPerfHypQ_of2 hcq hME.nq (jPerfRegHyp_27b hnd hS hni.1 hBA _) (jPerfIrqSlotHyp_27b hnd hS hBA _)
  exact dispatch_replyRecvJStF s2 a2 σb J' hnib hcnf hqb hA hmax htu hmb hM hKD hMb t3 hct2 found hls hcap hPQ
    ⟨X8, a8, rptr, ep, hinv, hMs⟩

set_option maxHeartbeats 16000000 in
/-- (stpost) **The accepted ReplyRecv entry at stable ghosts** (module docstring). -/
theorem kernel_entry_rrSt [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z] (hni : Entered σ)
    (hR : MR a σ.machineState) (hVI : ValidIrqMasks σ) (hNS0 : NativeScope σ)
    (hn : NativeSys fl4_abi.syscall.SysReplyRecv .sysReplyRecv)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hB : ∀ x, σ.kheap σ.curThread = some (.tcb x) → KBudgetB arI a (faultIPSt σ σ.curThread x))
    (hS : SInvAll.SInvB σ) (hQ : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hFin : ∀ x ∈ (specFront .sysReplyRecv σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI fl4_abi.syscall.SysReplyRecv s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR (L := L) arI AR Z' H' Cs' s' a' x.2)
    (hacc : ∀ ct nx s2 a2, sched.cur_thread st s = ok ct → obj.Tcb.reg st ct s layout.reg.NEXT_IP = ok nx →
      syscall.budget_ok st arI (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) a =
        ok (true, s2, a2) → ∃ r : S × A, fastpath.reply_recv st arI s2 a2 = ok (true, r))
    (hRPd : P1.RRPreAt (L := L) arI s a)
    (hRV : SInvR.RV σ)
    (hARI : ARIface arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR)
    (hKD : MRKeepD arI MR)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.handle_syscall_old st arI s a fl4_abi.syscall.SysReplyRecv ⦃ r =>
      ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true .sysReplyRecv σ).1 ∧
        RJ (L := L) arI AR r.1 r.2 σ' ∧ MR r.2 σ'.machineState ∧ JStab (L := L) arI AR Z H Cs r.1 r.2 σ' ⦄ := by
  exact kernel_entry_dispSt s a σ J hni hR hVI hNS0 fl4_abi.syscall.SysReplyRecv .sysReplyRecv hn hflag hB hS hQ
    hFin
    (by
      intro ct nx s2 a2 et hnx hb _ _ _ _ _ σb J' hnib hqb _ _ hMb hBA _ _ hcnf hkb
      have es1 : obj.Tcb.set_reg st ct s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 2#u64) =
          ok (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) :=
        P1.eq_of_spec_fd (Endp.obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP _)
      -- the accepted fast path at the dispatch state
      obtain ⟨⟨s'', a''⟩, hrr⟩ := hacc ct nx s2 a2 et hnx hb
      obtain ⟨t2, rptr2, ep2, hct2, hrc2, -⟩ := P1.reply_recv_acc st arI hrr
      obtain ⟨x0, hk0, -⟩ := hS.1.2
      exact dispatch_rrMidSt s2 a2 σb J' hni hS hBA hnd hnib hcnf hqb hA hmax htu hmb hM hKD hMb hct2 hrc2
        (rrMid_of arI hrr (hRPd ct nx _ s2 a2 et hnx es1 hb)
          (fun _ _ _ _ _ et' hrc hC => P1.rrPl_lk arI (fun _ h => h) J'.bxi J'.lkTyped et' hrc hC)
          (J'.rrSum (rv_faultIP (hkb x0 hk0) hRV))))
    hARI hA hnd hM hKD hmrt hmb hT hmax htu


end

end

end Fl4Proofs.P3.SInvR.G5
