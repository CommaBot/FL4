/-
# P1 (AArch64): the VM-fault entry beside the serial gate (FL4 #71 pf1, #110)

The AArch64 counterpart of the fault half of `Fl4Proofs/P1/FastVm.lean` and of `vm_local_triple` in
`Fl4Proofs/P1/FastVmLocal.lean`, over `Fl4CoreA64`. AArch64's `syscall.handle_vm_fault_local` has
x86_64's shape (`update_timestamp`, `sufficient`, `cur_thread`, the fault, `fastpath_vm.vm_fault`); the fault's
instruction flag is `(code >>> 26) &&& 63 = 32` (ESR_EL2's EC) where x86_64 tests a bit, and the fast path is
`fastFaultG … f VMFault` with AArch64's `vcpu.bound` decline (`P1/FastFault.lean`, `FaultChecks.vcpu`).
The meeting-point proof (`fault_accG`, `fault_sameG`, `FaultOKG`) is already AArch64's (`P1/FastFault.lean`,
`P1/FastFin.lean`); here:

* `vm_fault_decline`: a `false` return of `fastpath_vm.vm_fault` is the entry state;
* `vm_fault_acc` (`fault_accG` at `VMFault`), **`vm_fault_same`**: an accepted `fastpath_vm.vm_fault` run ends
  where `handle_fault f` + `finish` end, given `FaultOKG … VMFault` and `VmFaultNvm`;
* `check_budget_restart_suf`: with budget left and one domain, `check_budget_restart` passes without writing;
* **`vm_local_same`**: an accepted `syscall.handle_vm_fault_local` run (`ok (true, s', a')`) ends where the
  general entry `syscall.handle_vm_fault` ends (`= ok (s', a')`), given `StoreExt` [P] and `VmFaultOK`;
* **`vm_local_decline`**: a declined run (`ok (false, s', a')`) has written at most its `update_timestamp`,
  which the general entry fl4-sync then runs repeats (the VM-fault entry writes no `FAULT_IP`);
* `vm_local_triple`: the general entry's postconditions on the `true` results.

Premises: `StoreExt` [P] (as x86_64's `vm_local_same`); `VmFaultOK` is the general path's reads (a
hypothesis of the statement, as on x86_64). No other named premises.
-/
import Fl4ProofsA64.P1.FastFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

theorem vm_ne_null : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.NullFault := by
  unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.NullFault; decide

theorem num_domains_ne_one_false : (layout.NUM_DOMAINS != 1#u64) = false := by
  simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]

section
variable {S : Type _} {A : Type _} (st : machine.Store S) (ar : machine.Arch A)

/-- **`fastpath_vm.vm_fault` declines without a trace** (every `false` exit is `ok (false, s, a)`; the
write sequence ends in `faultTailG`, `true` or a failure). -/
theorem vm_fault_decline {s : S} {a : A} {t : obj.Tcb} {f : error.Fault} {s' : S} {a' : A}
    (h : fastpath_vm.vm_fault st ar s a t f = ok (false, s', a')) : s' = s ∧ a' = a := by
  have h' := spec_of_eq_fd h
  clear h
  unfold fastpath_vm.vm_fault at h'
  revert h'
  repeat' (first
    | (with_reducible_and_instances refine spec_bind_imp (fun _ => ?_); try simp only [uncurry_eta_fd])
    | (with_reducible_and_instances refine spec_bind_imp' (fun _ => ?_); try simp only [uncurry_eta_fd])
    | (with_reducible refine spec_ite_imp (fun _ => ?_) (fun _ => ?_))
    | split
    | (refine spec_bind_imp (fun _ => ?_); try simp only [uncurry_eta_fd]))
  all_goals (intro h'; rw [WP.spec_ok] at h')
  all_goals first
    | exact ⟨(congrArg (fun r => r.2.1) h').symm, (congrArg (fun r => r.2.2) h').symm⟩
    | simp at h'

/-- **Inversion of an accepted `fastpath_vm.vm_fault`** (`fault_accG`: the VM fast path is
`fastFaultG … f VMFault` by definition). -/
theorem vm_fault_acc {s : S} {a : A} {t : obj.Tcb} {f : error.Fault} {s' : S} {a' : A}
    (h : fastpath_vm.vm_fault st ar s a t f = ok (true, s', a')) :
    ∃ ptr badge dest r, FaultChecks st s t ptr badge dest r ∧
      faultTailG st ar s a t f fl4_abi.consts.fault.VMFault ptr badge dest r = ok (true, s', a') :=
  fault_accG st ar (f := f) (ty := fl4_abi.consts.fault.VMFault) h

end

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **The thread an accepted `vm_fault` switches to is not `TS_RUNNING_VM`** (x86_64's `VmFaultNvm`). -/
def VmFaultNvm (s : S) (a : A) (t : obj.Tcb) (f : error.Fault) : Prop :=
  ∀ sF aF, fastpath_vm.vm_fault st ar s a t f = ok (true, sF, aF) →
    L.mem sF (stA (L.curW sF)) ≠ sched.TS_RUNNING_VM

/-- **`vm_fault_same`**: an accepted `fastpath_vm.vm_fault` run ends exactly where the general
`handle_fault f` + `finish` ends, given the general path's reads (`FaultOKG … VMFault`, `VmFaultNvm`). -/
theorem vm_fault_same (hX : StoreExt st) {s : S} {a : A} {t : obj.Tcb} {f : error.Fault} {sF : S} {aF : A}
    (h : fastpath_vm.vm_fault st ar s a t f = ok (true, sF, aF))
    (hR : FaultOKG (L := L) ar s a t f fl4_abi.consts.fault.VMFault)
    (hV : VmFaultNvm (L := L) ar s a t f) :
    (do
      let (s2, a2) ← faults.handle_fault st ar s a t f
      syscall.finish st ar s2 a2) = ok (sF, aF) := by
  obtain ⟨ptr, badge, dest, r, hc, hfast⟩ := vm_fault_acc st ar h
  exact fault_sameG ar hX vm_ne_null hc hfast hR (hV sF aF h)

/-- `check_budget_restart` with budget left (one domain: never expired) writes nothing and passes. -/
theorem check_budget_restart_suf {s : S} {a : A} {csc c : U64}
    (ecsc : sched.cur_sc st s = ok csc) (ec : sched.consumed st s = ok c)
    (eb : sporadic.sufficient st ar s a csc c = ok true) :
    sched.check_budget_restart st ar s a = ok (true, s, a) := by
  unfold sched.check_budget_restart sched.check_budget
  rw [ecsc]; simp only [bind_ok]
  rw [ec]; simp only [bind_ok]
  rw [eb]; simp only [bind_ok, ↓reduceIte]
  unfold sched.is_cur_domain_expired
  simp only [num_domains_one, ↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [cur_thread_ok]
  simp

/-- The general path's reads for `handle_vm_fault s a`: at the state after a passing `budget_ok`, for the
current thread and every VM fault. -/
def VmFaultOK (s : S) (a : A) : Prop :=
  ∀ s1 a1 t addr fsr ins, syscall.budget_ok st ar s a = ok (true, s1, a1) → sched.cur_thread st s1 = ok t →
    FaultOKG (L := L) ar s1 a1 t (error.Fault.VmFault addr fsr ins) fl4_abi.consts.fault.VMFault ∧
      VmFaultNvm (L := L) ar s1 a1 t (error.Fault.VmFault addr fsr ins)

/-- **`vm_local_same`: the AArch64 VM-fault entry beside the serial gate, where its fast path ran, is the
general entry** `syscall.handle_vm_fault` (the same `update_timestamp`; `budget_ok` then passes without
writing, since the local entry checked `sufficient` at the same state; the same EC decode; then
`vm_fault_same`). -/
theorem vm_local_same (hX : StoreExt st) {s : S} {a : A} {addr code : U64} {s' : S} {a' : A}
    (hF : VmFaultOK (L := L) ar s a)
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok (true, s', a')) :
    syscall.handle_vm_fault st ar s a addr code = ok (s', a') := by
  unfold syscall.handle_vm_fault_local at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, e1, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨i1, ei1, h⟩ := bind_eq_ok h
  obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
  obtain ⟨f, ef, h⟩ := bind_eq_ok h
  have hb : syscall.budget_ok st ar s a = ok (true, s1, a1) := by
    unfold syscall.budget_ok
    rw [e1]; simp only [bind_ok, uncurry_apply_pair]
    exact check_budget_restart_suf ar ecsc ec eb
  have hf := ef
  unfold vspace.vm_fault at hf
  have hf' := (ok_inj_ff hf).symm
  subst hf'
  obtain ⟨hR, hV⟩ := hF s1 a1 t addr code _ hb et
  have hs := vm_fault_same ar hX h hR hV
  obtain ⟨⟨p1, p2⟩, ehf, hs⟩ := bind_eq_ok hs
  try simp only [uncurry_apply_pair] at hs
  unfold syscall.handle_vm_fault
  rw [hb]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
  rw [et]; simp only [bind_ok]
  rw [ei1]; simp only [bind_ok]
  rw [ei2]; simp only [bind_ok]
  rw [ef]; simp only [bind_ok]
  rw [ehf]; simp only [bind_ok, uncurry_apply_pair]
  exact hs

/-- **A declined `handle_vm_fault_local` has written at most its `update_timestamp`** (fl4-sync then runs
the general entry, whose own `update_timestamp` follows it). -/
theorem vm_local_decline {s : S} {a : A} {addr code : U64} {s' : S} {a' : A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok (false, s', a')) :
    sched.update_timestamp st ar s a = ok (s', a') := by
  unfold syscall.handle_vm_fault_local at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, e1, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := ok_inj_ff h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    exact e1
  · simp only [↓reduceIte] at h
    obtain ⟨t, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨f, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := vm_fault_decline st ar h
    exact e1

/-- **The VM-fault local entry where it ran: the general entry's postconditions** (on the `true`
results; x86_64's `vm_local_triple`). -/
theorem vm_local_triple (hX : StoreExt st) (hA : P0.ArchTotal ar) {s : S} {a : A} {addr code : U64}
    {P : S × A → Prop} (hF : VmFaultOK (L := L) ar s a)
    (hG : syscall.handle_vm_fault st ar s a addr code ⦃ P ⦄) :
    syscall.handle_vm_fault_local st ar s a addr code ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.syscall.handle_vm_fault_local.p0 st ar s a addr code L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := vm_local_same ar hX hF e
  rw [hs, WP.spec_ok] at hG
  exact hG

end

end Fl4ProofsA64.P1
