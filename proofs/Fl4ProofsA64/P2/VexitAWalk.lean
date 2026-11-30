/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): the `ARMVCPURun` exit body on a guarded store

`localvm.handle_arm_vcpu_run_exit_local` (fl4-sync's `local_arm_vcpu_run_exit`, the VMM's guest exits beside
the serial gate) on any store `gS` answering as `st` on `R` (`GRd`) and writing as `st` on `W` (`GWr`):

* guard lemmas of the exit's checks (AArch64's own bodies): `localvm.run_vcpu.guard`, `localvm.vcpu_guest.guard`,
  `localvm.current_vm_ok.guard`, `localtimer.sched_quiet.guard`, `localtimer.timer_due.guard`,
  `localtimer.release_due.guard`, `localvm.awaken_quiet.guard`;
* `XRd0 R vc X`: the words the checks read at the entry state (this core's node, the kernel globals, the current
  thread's `STATE` / `RUN_VCPU` / `AFFINITY` / `YIELD_TO` / `SC` / `DOMAIN` / `IN_QUEUES`, its SC's `REFILL_MAX`,
  the current SC's `CORE`, the VCPU's `TCB` word); `XRd1 R c X1`: the words after `update_timestamp` (node, the
  earliest timer's deadline, the release head's SC and refill head, the current SC's refill head);
* `vxTail` / `vxTailH`: the accepted tails (`complete_run`, `check_budget`, `finish`; the HVC exit first fixes
  up the guest's `ELR_EL1`), with `vxTail_fst` / `vxTailH_fst` (they accept);
* **`vexitA_gs_of`**: a run on `st` runs the same on `gS`, given `XRd0` at the entry, `XRd1` after
  `update_timestamp`, the two timestamp words in `R` and `W`, and the accepted tails agreeing (`hfin`,
  `hfinH`); **`vexitA_dec_gs`**: a declined run needs no tail hypothesis.

No premises (hypotheses only).
-/
import Fl4ProofsA64.P2.VmDec
import Fl4ProofsA64.P2.AccessVcpuRun
import Fl4ProofsA64.P2.OwnMapVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable {A : Type} (ar : machine.Arch A)

/-! ## Guards of the exit's checks -/

theorem localvm.run_vcpu.guard (s : S) (t : U64) (h : R (runVcpuA t)) :
    localvm.run_vcpu gS s t = localvm.run_vcpu st s t := by
  unfold localvm.run_vcpu
  rw [eq_ok_of_spec Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift]
  exact gst_read h

theorem localvm.vcpu_guest.guard (s : S) (vc : U64)
    (h : vc ≠ 0#u64 → R (core.num.U64.wrapping_add vc vcpu.TCB)) :
    localvm.vcpu_guest gS s vc = localvm.vcpu_guest st s vc := by
  unfold localvm.vcpu_guest
  by_cases hv : vc = 0#u64
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    simp only [lift, bind_ok]
    rw [gst_read (h hv)]

theorem localvm.current_vm_ok.guard (s : S) (cpu ct csc : U64)
    (hi : R (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD)) (ha : R (affA ct)) (hy : R (yieldA ct))
    (hs : R (scA ct)) (hc : R (scCoreA csc)) (hd : R (domA ct))
    (hcd : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN)) :
    localvm.current_vm_ok gS s cpu ct csc = localvm.current_vm_ok st s cpu ct csc := by
  unfold localvm.current_vm_ok
  rw [sched.idle_thread.guard s hi, obj.Tcb.affinity.guard ct s ha, obj.Tcb.yield_to.guard ct s hy,
    obj.Tcb.sc.guard ct s hs, obj.Sc.cpu.guard csc s hc, obj.Tcb.domain.guard ct s hd,
    sched.cur_domain.guard s hcd]

theorem localtimer.sched_quiet.guard (s : S) (cpu : U64)
    (h1 : R (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (h2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (h3 : R (L.nodeAt s cpu layout.node.IPI_PENDING)) (h4 : R (L.nodeAt s cpu layout.node.IPI_PENDING_HI)) :
    localtimer.sched_quiet gS s cpu = localtimer.sched_quiet st s cpu := by
  unfold localtimer.sched_quiet smp.none_pending
  rw [sched.action.guard s h1, sched.domain_time.guard s h2, obj.node_get.guard s cpu _ h3,
    obj.node_get.guard s cpu _ h4]

theorem localtimer.timer_due.guard (s : S) (cpu now : U64) (h1 : R (L.nodeAt s cpu layout.node.TIMER_MIN))
    (h2 : L.mem s (L.nodeAt s cpu layout.node.TIMER_MIN) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (L.nodeAt s cpu layout.node.TIMER_MIN)) 3528#u64)) :
    localtimer.timer_due gS s cpu now = localtimer.timer_due st s cpu now := by
  unfold localtimer.timer_due
  rw [obj.node_get.guard s cpu _ h1, node_get_ok]
  simp only [bind_ok, is_null_ok]
  by_cases h0 : L.mem s (L.nodeAt s cpu layout.node.TIMER_MIN) = 0#u64
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [obj.Tcb.timer_deadline.guard _ s (h2 h0)]

theorem localtimer.release_due.guard (s : S) (cpu : U64) (h1 : R (L.nodeAt s cpu layout.node.RELEASE_HEAD))
    (h2 : L.mem s (L.nodeAt s cpu layout.node.RELEASE_HEAD) ≠ 0#u64 →
      R (scA (L.mem s (L.nodeAt s cpu layout.node.RELEASE_HEAD))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (L.nodeAt s cpu layout.node.RELEASE_HEAD)))))
    (hct : R (ctA (L := L) s)) :
    localtimer.release_due gS s cpu = localtimer.release_due st s cpu := by
  unfold localtimer.release_due
  rw [obj.node_get.guard s cpu _ h1, node_get_ok]
  simp only [bind_ok, is_null_ok]
  by_cases h0 : L.mem s (L.nodeAt s cpu layout.node.RELEASE_HEAD) = 0#u64
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [obj.Tcb.sc.guard _ s (h2 h0).1, tcb_sc_ok]
    simp only [bind_ok]
    rw [sporadic.ready.guard s _ (h2 h0).2 hct]

theorem localvm.awaken_quiet.guard (s : S) (now : U64)
    (h1 : R (tmA (L := L) s)) (h2 : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (h3 : R (rhA (L := L) s)) (h4 : L.mem s (rhA (L := L) s) ≠ 0#u64 →
      R (scA (L.mem s (rhA (L := L) s))) ∧ RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (hct : R (ctA (L := L) s)) :
    localvm.awaken_quiet gS s (L.cpu s) now = localvm.awaken_quiet st s (L.cpu s) now := by
  unfold localvm.awaken_quiet
  rw [localtimer.timer_due.guard s _ now h1 h2, localtimer.release_due.guard s _ h3 h4 hct]

/-- `is_schedulable` reads its SC's `REFILL_MAX` only when the SC is not null. -/
theorem sched.is_schedulable.guardC (s : S) (t : obj.Tcb) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : L.mem s (scA t) ≠ 0#u64 → R (maxA (L.mem s (scA t)))) (h4 : R (inqA t)) :
    sched.is_schedulable gS s t = sched.is_schedulable st s t := by
  unfold sched.is_schedulable
  rw [sched.is_runnable.guard (gS := gS) s t h1, obj.Tcb.sc.guard (gS := gS) t s h2, tcb_sc_ok s t]
  simp only [bind_ok, obj.Sc.is_null]
  by_cases h0 : L.mem s (scA t) = 0#u64
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [sporadic.sc_active.guard (gS := gS) s _ (h3 h0), sched.in_release_queue.guard (gS := gS) s t h4]

/-! ## What the checks read -/

variable (R) in
/-- **The words the exit's checks read at the entry state `X`** (current thread `L.curW X`, VCPU `vc`). -/
structure XRd0 (vc : U64) (X : S) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X (L.cpu X) o)
  ks : ∀ o : U64, o.val < 256 → o.val % 8 = 0 → R (core.num.U64.wrapping_add (L.ksb X) o)
  sta : R (stA (L.curW X))
  rv : R (runVcpuA (L.curW X))
  aff : R (affA (L.curW X))
  yt : R (yieldA (L.curW X))
  sc : R (scA (L.curW X))
  dom : R (domA (L.curW X))
  inq : R (inqA (L.curW X))
  smax : L.mem X (scA (L.curW X)) ≠ 0#u64 → R (maxA (L.mem X (scA (L.curW X))))
  ccore : R (scCoreA (L.cscW X))
  vt : vc ≠ 0#u64 → R (core.num.U64.wrapping_add vc vcpu.TCB)

variable (R) in
/-- **The words the exit's checks read after `update_timestamp`** (state `X1`). -/
structure XRd1 (c : U64) (X1 : S) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X1 (L.cpu X1) o)
  td : L.mem X1 (tmA (L := L) X1) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem X1 (tmA (L := L) X1)) 3528#u64)
  rs : L.mem X1 (rhA (L := L) X1) ≠ 0#u64 → R (scA (L.mem X1 (rhA (L := L) X1))) ∧
    RdHead (L := L) R X1 (L.mem X1 (scA (L.mem X1 (rhA (L := L) X1))))
  suf : RdHead (L := L) R X1 c

/-! ## The accepted tails -/

/-- The accepted tail of a plain exit: `complete_run`, `check_budget`, `finish`. -/
def vxTail (m : machine.Store S) (X1 : S) (a1 : A) (ct stop w1 w2 w3 : U64) : Result (Bool × S × A) := do
  let (s2, a2) ← vcpu.complete_run m ar X1 a1 ct stop w1 w2 w3
  let (_, s3, a3) ← sched.check_budget m ar s2 a2
  let (s4, a4) ← localvm.finish m ar s3 a3
  ok (true, s4, a4)

/-- The accepted tail of an HVC exit: the guest's `ELR_EL1` fix-up, then `vxTail`'s steps. -/
def vxTailH (m : machine.Store S) (X1 : S) (a1 : A) (ct stop w1 w2 w3 : U64) (g elr : U64) :
    Result (Bool × S × A) := do
  let i3 ← obj.Tcb.reg m g X1 layout.reg.ELR_EL1
  let i4 ← lift (core.num.U64.wrapping_sub elr 4#u64)
  let s2 ← if i3 = i4 then obj.Tcb.set_reg m g X1 layout.reg.ELR_EL1 elr else ok X1
  let (s3, a2) ← vcpu.complete_run m ar s2 a1 ct stop w1 w2 w3
  let (_, s4, a3) ← sched.check_budget m ar s3 a2
  let (s5, a4) ← localvm.finish m ar s4 a3
  ok (true, s5, a4)

theorem vxTail_fst {m : machine.Store S} {X1 : S} {a1 : A} {ct stop w1 w2 w3 : U64} {r : Bool × S × A}
    (h : vxTail ar m X1 a1 ct stop w1 w2 w3 = ok r) : r.1 = true := by
  unfold vxTail at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj_ff h]

theorem vxTailH_fst {m : machine.Store S} {X1 : S} {a1 : A} {ct stop w1 w2 w3 g elr : U64}
    {r : Bool × S × A} (h : vxTailH ar m X1 a1 ct stop w1 w2 w3 g elr = ok r) : r.1 = true := by
  unfold vxTailH at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj_ff h]

/-! ## The walk -/

/-- **The exit body runs the same on `gS`** (module docstring). -/
theorem vexitA_gs_of {X : S} {a : A} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}
    {r : Bool × S × A} (D : XRd0 (st := st) R vc X) (hwct : W (ctA (L := L) X)) (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) →
      L.cpu X1 = L.cpu X ∧ XRd1 (st := st) R (L.cscW X) X1)
    (hfin : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) →
      vxTail ar st X1 a1 (L.curW X) stop w1 w2 w3 = ok r → vxTail ar gS X1 a1 (L.curW X) stop w1 w2 w3 = ok r)
    (hfinH : ∀ X1 a1 g elr, sched.update_timestamp st ar X a = ok (X1, a1) → hvc = some (g, elr) →
      vxTailH ar st X1 a1 (L.curW X) stop w1 w2 w3 g elr = ok r →
      vxTailH ar gS X1 a1 (L.curW X) stop w1 w2 w3 g elr = ok r)
    (h : localvm.handle_arm_vcpu_run_exit_local st ar X a vc stop w1 w2 w3 hvc = ok r) :
    localvm.handle_arm_vcpu_run_exit_local gS ar X a vc stop w1 w2 w3 hvc = ok r := by
  have nd := D.nd
  unfold localvm.handle_arm_vcpu_run_exit_local at h ⊢
  revert h
  rw [sched.cur_thread.guard (gS := gS) X (nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))]
  refine tr_bind_same (fun ct et => ?_)
  have e1 : ct = L.curW X := ok_inj_ff (et.symm.trans (eq_of_spec_fd (sched.cur_thread.spec X)))
  subst e1
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [sched.cur_sc.guard (gS := gS) X (nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))]
  refine tr_bind_same (fun csc ecsc => ?_)
  have e2 : csc = L.cscW X := ok_inj_ff (ecsc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec X)))
  subst e2
  simp only [num_domains_ne_one_false, Bool.false_eq_true, ↓reduceIte]
  rw [obj.Tcb.state.guard (gS := gS) _ X D.sta]
  refine tr_bind_same (fun i _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  refine tr_ite (fun _ h' => h') (fun hv0 => ?_)
  rw [localvm.run_vcpu.guard (gS := gS) X _ D.rv]
  refine tr_bind_same (fun i1 _ => ?_)
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [localvm.current_vm_ok.guard (gS := gS) X _ _ _
    (nd _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) D.aff D.yt D.sc D.ccore D.dom
    (D.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]))]
  refine tr_bind_same (fun b _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [sched.is_schedulable.guardC (gS := gS) X _ D.sta D.sc D.smax D.inq]
  refine tr_bind_same (fun b1 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [localtimer.sched_quiet.guard (gS := gS) X _
    (nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    (D.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
    (nd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))
    (nd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))]
  refine tr_bind_same (fun b2 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  -- after the checks: the timestamp, then the budget and timer checks after it
  have hct : R (ctA (L := L) X) := nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  have hcn : R (cnA (L := L) X) := nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  rcases hvc with _ | ⟨g, elr⟩
  · dsimp only
    rw [sched.update_timestamp.guard (gS := gS) ar X a hct hwct hcn hwcn]
    refine tr_bind_same (fun y eu => ?_)
    obtain ⟨X1, a1⟩ := y
    obtain ⟨hcpu, D1⟩ := hmid X1 a1 eu
    try simp only [uncurry_apply_pair]
    rw [sched.cur_time.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
    refine tr_bind_same (fun now _ => ?_)
    rw [sched.consumed.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
    refine tr_bind_same (fun i2 _ => ?_)
    rw [sporadic.sufficient.guard (gS := gS) ar X1 a1 _ _ D1.suf]
    refine tr_bind_same (fun b3 _ => ?_)
    refine tr_ite (fun _ => ?_) (fun _ h' => h')
    rw [← hcpu, localvm.awaken_quiet.guard (gS := gS) X1 now
      (D1.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) D1.td
      (D1.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D1.rs
      (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
    refine tr_bind_same (fun b4 _ => ?_)
    exact tr_ite (fun _ => hfin X1 a1 eu) (fun _ h' => h')
  · dsimp only
    rw [localvm.vcpu_guest.guard (gS := gS) X vc D.vt]
    refine tr_bind_same (fun t _ => ?_)
    refine tr_bind_same (fun b3 _ => ?_)
    refine tr_ite (fun _ h' => h') (fun _ => ?_)
    rw [sched.update_timestamp.guard (gS := gS) ar X a hct hwct hcn hwcn]
    refine tr_bind_same (fun y eu => ?_)
    obtain ⟨X1, a1⟩ := y
    obtain ⟨hcpu, D1⟩ := hmid X1 a1 eu
    try simp only [uncurry_apply_pair]
    rw [sched.cur_time.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
    refine tr_bind_same (fun now _ => ?_)
    rw [sched.consumed.guard (gS := gS) X1 (D1.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
    refine tr_bind_same (fun i2 _ => ?_)
    rw [sporadic.sufficient.guard (gS := gS) ar X1 a1 _ _ D1.suf]
    refine tr_bind_same (fun b4 _ => ?_)
    refine tr_ite (fun _ => ?_) (fun _ h' => h')
    rw [← hcpu, localvm.awaken_quiet.guard (gS := gS) X1 now
      (D1.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) D1.td
      (D1.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D1.rs
      (D1.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))]
    refine tr_bind_same (fun b5 _ => ?_)
    exact tr_ite (fun _ => hfinH X1 a1 g elr eu rfl) (fun _ h' => h')

/-- **A declined exit runs the same on `gS`**: it never reaches an accepted tail. -/
theorem vexitA_dec_gs {X : S} {a : A} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}
    {r : Bool × S × A} (D : XRd0 (st := st) R vc X) (hwct : W (ctA (L := L) X)) (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) →
      L.cpu X1 = L.cpu X ∧ XRd1 (st := st) R (L.cscW X) X1)
    (h : localvm.handle_arm_vcpu_run_exit_local st ar X a vc stop w1 w2 w3 hvc = ok r) (hn : r.1 ≠ true) :
    localvm.handle_arm_vcpu_run_exit_local gS ar X a vc stop w1 w2 w3 hvc = ok r :=
  vexitA_gs_of ar D hwct hwcn hmid (fun _ _ _ hk => absurd (vxTail_fst ar hk) hn)
    (fun _ _ _ _ _ _ hk => absurd (vxTailH_fst ar hk) hn) h

end

end Fl4ProofsA64.P2.PathObl
