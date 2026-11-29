/-
# P2 (localvm, line P2-LVM gen 1): **an accepted `SysVMEnter` on the guarded store** (`hAU` / `hAm`)

* `venter_split` / `venterTail_split`: an accepted `handle_vm_enter_local`, read back (its checks at the entry; its
  work: `syscall_prefix`, the budget and wake checks, `check_budget_restart`, `vcpu.enter`, `finish`);
* `cbr_guard`: `check_budget_restart` with budget left is the same on a guarded store (no write, `true`);
* **`venter_accG`**: from a state with P1's invariant (`BXI`), an accepted run is the same run on any store `gS`
  answering the `IrqRd` reads (unconditionally), the domain words, the bound notification's `TAIL_STATE` and every
  aligned word of the bound VCPU `v` (`VW R v`) as `st`, and writing the `IrqWr` words but the caller's `STATE`, the
  non-binding VCPU words (`VEW v`) and, at the state where it happens, the caller's `STATE := RUNNING_VM` (`gSt`) as
  `st`. The walk: `venter_head_tr` (the checks), the prefix (`set_timer_prefix`, `prefix_writes`), `cbr_guard`,
  `vcpu.enter.guardW` (`P2/AccessLvmEnterV.lean`), and `lvm_finishQ` (`P2/AccessLvmEnterF.lean`) at the state after
  `vcpu.enter`, whose last `vcpu.check` finds the thread `RUNNING_VM`, `PENDING = 0` and the notification quiet;
* `VenterPEnt`: the entry facts beyond `VexitEnt` (below);
* **`venter_acc_ownU`** (`hAU`) / **`venter_move`** (`hAm`): its instances on `guard st (VexitRSU …) (VexitWS …)` and
  on the checked store of `ownV`'s `StepOK`;
* **`venter_localPathG3`**: `venter_localPathG2` with `Px = VenterPEnt` and `hAU` / `hAm` discharged.

Premises (fields of `VenterPEnt`):
* `vfit` [J]: the VCPU `v` does not wrap (`v + 0x8000 ≤ 2^64`; P1's heap places objects below `2^64`, as
  `VexitPEnt.vfit`);
* `vfar` [J]: `v`'s aligned words lie outside every TCB, node and SC (`VFar`; P1's typed heap: a VCPU is a heap
  object of its own, as `VexitEnt.vfar` for `PENDING`);
* `aff0` [J]: the ownership map's memory agrees with the entry on the current thread's `AFFINITY` (as
  `VexitPEnt.aff0`).
Premises of `venter_localPathG3` otherwise `venter_localPathG2`'s minus `hAU` / `hAm`, plus **[J] `hVU`** (`VcpuNU`:
no VCPU word is a user word, as `vexit_localPathPG2`).
-/
import Fl4Proofs.P2.AccessLvmEnterV
import Fl4Proofs.P2.AccessLvmEnterF
import Fl4Proofs.P2.AccessIoMid
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (VW NodeSt ScAcc RdHead rhA tmA tr_bind_same tr_bind tr_ite bind_guard_congr)

section split
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **An accepted `SysVMEnter`, read back** (module docstring). -/
theorem venter_split {s s' : S} {a a' : A} {number : I64} {v n : U64}
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (true, s', a')) :
    v ≠ 0#u64 ∧ vcpu.bound st s (L.curW s) = ok v ∧ obj.Tcb.bound_ntfn st (L.curW s) s = ok n ∧
      localvm.ntfn_quiet st s n = ok true ∧
      localvm.current_vm_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true ∧
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING ∧
      sched.is_schedulable st s (L.curW s) = ok true ∧ localtimer.sched_quiet st s (L.cpu s) = ok true ∧
      venterTail st ar s a (L.curW s) (L.cscW s) (L.cpu s) = ok (true, s', a') := by
  rw [venter_eq] at h
  unfold venterHead at h
  rw [cur_thread_ok, L.cur_cpu_eq, eq_of_spec_fd (sched.cur_sc.spec (L := L) s)] at h
  simp only [bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases c0 : (number != fl4_abi.syscall.SysVMEnter) = true
  · rw [if_pos c0] at h; simp at h
  rw [if_neg c0] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c1 : (i1 != 0#u64) = true
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  by_cases c2 : i2 = 0#u64
  · rw [if_pos c2] at h; simp at h
  rw [if_neg c2] at h
  by_cases c3 : v = 0#u64
  · rw [if_pos c3] at h; simp at h
  rw [if_neg c3] at h
  obtain ⟨i3, e3, h⟩ := bind_eq_ok h
  by_cases c4 : (i3 != v) = true
  · rw [if_pos c4] at h; simp at h
  rw [if_neg c4] at h
  have e3' : i3 = v := by
    by_contra hne; exact c4 (bne_iff_ne.mpr hne)
  rw [e3'] at e3
  obtain ⟨i4, e4, h⟩ := bind_eq_ok h
  by_cases c5 : (i4 != n) = true
  · rw [if_pos c5] at h; simp at h
  rw [if_neg c5] at h
  have e4' : i4 = n := by
    by_contra hne; exact c5 (bne_iff_ne.mpr hne)
  rw [e4'] at e4
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)] at h
  simp only [bind_ok] at h
  by_cases c6 : (L.mem s (stA (L.curW s)) != sched.TS_RUNNING) = true
  · rw [if_pos c6] at h; simp at h
  rw [if_neg c6] at h
  have hst : L.mem s (stA (L.curW s)) = sched.TS_RUNNING := by
    by_contra hne; exact c6 (bne_iff_ne.mpr hne)
  obtain ⟨b2, eb2, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, eb3, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  exact ⟨c3, e3, e4, eb, eb1, hst, eb2, eb3, h⟩

/-- **The work of an accepted `SysVMEnter`, read back.** -/
theorem venterTail_split {s s' : S} {a a' : A} {ct csc cpu : U64}
    (h : venterTail st ar s a ct csc cpu = ok (true, s', a')) :
    ∃ s1 a1 now i6 x s2 a2 s3 a3, localvm.syscall_prefix st ar s a ct = ok (s1, a1) ∧
      sched.cur_time st s1 = ok now ∧ sched.consumed st s1 = ok i6 ∧
      sporadic.sufficient st ar s1 a1 csc i6 = ok true ∧ localvm.awaken_quiet st s1 cpu now = ok true ∧
      sched.check_budget_restart st ar s1 a1 = ok (x, s2, a2) ∧ vcpu.enter st ar s2 a2 ct = ok (s3, a3) ∧
      localvm.finish st ar s3 a3 = ok (s', a') := by
  unfold venterTail at h
  obtain ⟨⟨s1, a1⟩, epre, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, enow, h⟩ := bind_eq_ok h
  obtain ⟨i6, ei6, h⟩ := bind_eq_ok h
  obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b5, eb5, h⟩ := bind_eq_ok h
  cases b5
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨x, s2, a2⟩, ecb, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s3, a3⟩, een, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨s1, a1, now, i6, x, s2, a2, s3, a3, epre, enow, ei6, eb4, eb5, ecb, een, efin⟩

end split

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **`check_budget_restart` with budget left on a guarded store.** -/
theorem cbr_guard {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W] (s : S) (a : A)
    {csc c : U64} (h1 : R (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    (h2 : R (L.nodeAt s (L.cpu s) layout.node.CONSUMED)) (h3 : R (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hd : RdHead (L := L) R s csc) (ecsc : sched.cur_sc st s = ok csc) (ec : sched.consumed st s = ok c)
    (eb : sporadic.sufficient st ar s a csc c = ok true) :
    sched.check_budget_restart gS ar s a = sched.check_budget_restart st ar s a := by
  rw [check_budget_restart_suf ar ecsc ec eb]
  unfold sched.check_budget_restart
  rw [sched.check_budget.guard_suf ar s a h1 h2 (fun sc e => by rw [ecsc] at e; rw [← ok_inj_ff e]; exact hd)
    (fun sc c' e1 e2 => by
      rw [ecsc] at e1; rw [ec] at e2; rw [← ok_inj_ff e1, ← ok_inj_ff e2]; exact eb),
    check_budget_suf ar ecsc ec eb]
  simp only [bind_ok]
  show Std.bind (sched.cur_thread gS s) (fun _ => ok (true, s, a)) = ok (true, s, a)
  rw [PathObl.sched.cur_thread.guard (gS := gS) s h3, cur_thread_ok]
  simp only [bind_ok]

set_option maxHeartbeats 4000000 in
/-- **An accepted `SysVMEnter` on the guarded store** (module docstring). -/
theorem venter_accG {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {number : I64} {v n : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hRn : ∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 →
      R (core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE))
    (fN : ∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 →
      VFar st T Cs Scs Z s (core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE))
    (gV : VW R v) (gVW : ∀ b, VEW v b → W b) (fV : ∀ b, VEW v b → VFar st T Cs Scs Z s b)
    (fNV : ∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 → ∀ b, VEW v b →
      b ≠ core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE)
    (gSt : IrqOk st s → ∀ X, L.mem X (stA (L.curW s)) = sched.TS_RUNNING → L.mem X (affA (L.curW s)) = L.cpu s →
      gS.write X (stA (L.curW s)) sched.TS_RUNNING_VM = st.write X (stA (L.curW s)) sched.TS_RUNNING_VM)
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (true, s', a')) :
    localvm.handle_vm_enter_local gS ar s a number v n = ok (true, s', a') := by
  obtain ⟨hv0, eb, en, enq, eok, hst, esch, eq, et⟩ := venter_split ar h
  obtain ⟨haff, hy0, hsct, hcore⟩ := current_vm_ok_true eok
  have hok : IrqOk st s := ⟨haff, hsct, hcore⟩
  replace gWr := gWr hok
  replace gSt := gSt hok
  have hbn : L.mem s (boundA (L.curW s)) = n := by
    rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at en; exact ok_inj_ff en
  have hnq := nq_true enq
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hO := hI.2.2.1.1
  have hS := hI.2.2.2.2
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hO hS hcs
  have hmaxΩ : maxA (L.cscW s) ∈ Ω := hcq.2.1 _ hcq.2.2.2.2 hcq.2.2.2.1
  have hact0 : L.actionW s = sched.ACTION_RESUME_CURRENT := sq_true eq
  have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := hI.2.1.resume (hact0.trans resume_val)
  have hAc : L.cscW s ∈ Ac := by
    rw [← hsct]
    exact hI.2.1.sact _ hcT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact0.trans resume_val, rfl⟩))))) hsc0
  have hmx0 : L.rmax s (L.cscW s) ≠ 0#u64 := (hS.act _ hcs).1 hAc
  obtain ⟨nR, cR, scR, rMx, -⟩ := lvm_curRd hI gRd
  have hSc : ScAcc R (fun _ => True) (L.cscW s) (Z (L.cscW s)) :=
    ⟨fun b ha hb => scR b hb ha, fun _ _ _ => trivial, trivial⟩
  have hdC : ∀ Y : S, (∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem Y b = L.mem s b) →
      RdHead (L := L) R Y (L.cscW s) := fun Y ag =>
    hSc.head ((scq_agree' hcq (fun b hb hin => ag _ hcs b hb hin)).1 (by
      unfold LawfulStore.rmax; rw [ag _ hcs _ hcq.2.2.2.2 hcq.2.2.2.1]; exact hmx0))
  obtain ⟨rSt, rSc, rIq, rVc, rBn⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧ R (inqA (L.curW s)) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3664#u64) ∧ R (core.num.U64.wrapping_add (L.curW s) 3368#u64) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ?_, ?_, ?_, ?_⟩ <;> exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rRg : ∀ r : U64, r.val < 384 → R (regA (L.curW s) r) := fun r hr => by
    obtain ⟨K, hK, e⟩ := regA_eq ht' hr
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have nW : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → W (L.nodeAt s (L.cpu s) o) := fun o h1 h2 =>
    gWr _ (nodeAt_aligned hN h1 h2) (Or.inl ⟨o, h1, h2, rfl⟩) (fun e => by
      rw [stA_eq] at e; exact node_ne_field hN h1 hcT ht' (by simp) e)
  have wFi : W (regA (L.curW s) layout.reg.FAULT_IP) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have hK' : K.val = 392 := by rw [hK]; simp [layout.reg.FAULT_IP]
    rw [e]
    exact gWr _ (field_aligned ht' (by omega) (by omega)) (Or.inr (Or.inl ⟨K, by omega, by omega, by omega, rfl⟩))
      (fun e' => by
        rw [stA_eq] at e'
        exact tcb_word_ne ht' ht' (by omega) (by simp) (fun _ h => by simp at h; omega) e')
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned ht' (by simp) (by simp)
  have fT : ∀ b, VEW v b → Aligned b ∧ ∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add (L.curW s) K :=
    fun b hb => ⟨(fV b hb).1.1, fun K hK e => out_ne_field (fV b hb).1 hcT ht' hK (congrArg UScalar.val e).symm⟩
  have vS : ∀ b, VEW v b → b ≠ stA (L.curW s) := fun b hb e => (fT b hb).2 3328#u64 (by simp) (by rw [e, stA_eq])
  have vP : VEW v (core.num.U64.wrapping_add v vcpu.PENDING) :=
    vew_of (by simp [vcpu.PENDING]) (by simp [vcpu.PENDING])
  -- the work
  obtain ⟨s1, a1, now, i6, x, s2, a2, s3, a3, epre, enow, ei6, eb4, eaq, ecbr, eent, efin⟩ := venterTail_split ar et
  obtain ⟨edue, erel⟩ := aq_true eaq
  have epre' := epre
  unfold localvm.syscall_prefix at epre'
  obtain ⟨nx, -, epre'⟩ := bind_eq_ok epre'
  try simp only [lift, bind_ok] at epre'
  obtain ⟨s0, es0, eu⟩ := bind_eq_ok epre'
  obtain ⟨k1, c1, uK, hnode1, agΩ1, hB1⟩ := set_timer_prefix ar hA hI rfl (cur_thread_ok s) es0 eu
  have wP := PathObl.prefix_writes ar hA hT hN hcT es0 eu
  have out1 : ∀ b, OutsideObjs st T Cs s b → L.mem s1 b = L.mem s b := fun b hb =>
    PathObl.pre_out wP hN hcC hcT hT hb
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have uKc : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → 3328 ≤ K.val →
      L.mem s1 (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
    fun K h1 h2 h3 => uK hcT h1 h2 (fun _ => by omega)
  have agS1 : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem s1 b = L.mem s b := fun c hc b hb hin =>
    agΩ1 b ((scq_of hO hS hc).2.1 b hb hin)
  have scK1 : ∀ y ∈ T, L.mem s1 (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact uK hy (by simp) (by simp) (fun _ => by simp)
  have hcs1 : L.cscW s1 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [e1N]
    exact hnode1 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC])
  have ecs1 : sched.cur_sc st s1 = ok (L.cscW s) := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s1)]; exact congrArg ok hcs1
  have ndR1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s1 (L.cpu s1) o) := fun o h1 h2 => by
    rw [e1N]; exact nR o h1 h2
  -- `check_budget_restart` writes nothing
  have ecbr' := check_budget_restart_suf ar ecs1 ei6 eb4
  rw [ecbr'] at ecbr
  obtain ⟨-, rfl, rfl⟩ : true = x ∧ s1 = s2 ∧ a1 = a2 := by
    have e := ok_inj_ff ecbr
    simp only [Prod.mk.injEq] at e
    exact e
  -- `vcpu.enter` at `s1`
  have eb1 : vcpu.bound st s1 (L.curW s) = ok v := by
    rw [vcpu_bound_congr (uKc _ (by simp) (by simp) (by simp))]; exact eb
  have en1 : obj.Tcb.bound_ntfn st (L.curW s) s1 = ok n := by
    rw [bound_ntfn_congr (by unfold boundA; exact uKc _ (by simp) (by simp) (by simp))]; exact en
  have hst1 : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [stA_eq, uKc _ (by simp) (by simp) (by simp), ← stA_eq]; exact hst
  have sc1 : L.mem s1 (scA (L.curW s)) = L.cscW s := by
    rw [scA_eq, uKc _ (by simp) (by simp) (by simp), ← scA_eq]; exact hsct
  have hsch1 : sched.is_schedulable st s1 (L.curW s) = ok true := by
    rw [is_schedulable_rel (s := s) (by rw [hst1, hst]) (by rw [sc1, hsct])
      (fun _ => by rw [hsct]; unfold LawfulStore.rmax; exact agΩ1 _ hmaxΩ)
      (by rw [show L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) from
        uKc _ (by simp) (by simp) (by simp)])]
    exact esch
  have hq1 : n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n s1 = ok x → x ≠ obj.NTFN_ACTIVE := fun hn x ex =>
    hnq hn x (by rw [← ntfn_state_congr (out1 _ (fN n hbn hn).1)]; exact ex)
  have hlb : msg.lookup_ipc_buffer gS s1 false (L.curW s) = msg.lookup_ipc_buffer st s1 false (L.curW s) := by
    have hsl : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
      unfold obj.Tcb.slot sbWordA; simp only [lift, bind_ok]
    refine PathObl.msg.lookup_ipc_buffer.guard s1 false (L.curW s) hsl
      (cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_ ?_
    · rw [sbWordA_eq]
      exact gRd _ (field_aligned ht' (by simp) (by simp))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨64#u64, by simp, by simp, by simp, rfl⟩)))))
    · rw [sbWordA8_eq]
      exact gRd _ (field_aligned ht' (by simp) (by simp))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨72#u64, by simp, by simp, by simp, rfl⟩)))))
  have hn1 : NodeSt (L := L) R W s1 := by
    unfold PathObl.NodeSt
    rw [e1N, e1N]
    exact ⟨nR _ (by rw [curth_val]; omega) (by rw [curth_val]), nR _ (by rw [act_val]; omega) (by rw [act_val]),
      nW _ (by rw [act_val]; omega) (by rw [act_val])⟩
  have fMs : maxA (L.cscW s) ≠ stA (L.curW s) := fun e => by
    rw [stA_eq] at e
    exact out_ne_field (h0.omega _ hmaxΩ) hcT ht' (by simp) (congrArg UScalar.val e).symm
  obtain ⟨genter, s3', w3, p3, e3⟩ := vcpu.enter.guardW (gS := gS) ar s1 a1 ht' eb1 hv0 rVc hlb rRg gV gVW fT
    (by rw [sc1]; exact hcq.2.2.2.2) (by rw [sc1]; exact fMs)
    (fun b hb e => (fV b hb).2 _ hcs (by rw [sc1] at e; exact e ▸ hcq.2.2.2.1))
    rBn en1 (hRn n hbn) (fun hn => (fN n hbn hn).1.1) (fNV n hbn) hq1 hsch1 hst1 hn1 rSt rSc
    (by rw [sc1]; exact rMx) rIq
    (fun X' w => gSt X' (by rw [w.mem_eq aS (fun hb => vS _ hb rfl)]; exact hst1)
      ((w.mem_eq (b := affA (L.curW s)) (field_aligned (K := 3520#u64) ht' (by simp) (by simp))
        (fun hb => (fT _ hb).2 3520#u64 (by simp) rfl)).trans
        ((uKc 3520#u64 (by simp) (by simp) (by simp)).trans haff)))
    eent
  subst e3
  -- the state after `vcpu.enter`
  have w13 : WritesIn st s1 (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
      (fun b => VEW v b ∨ b = stA (L.curW s)) := w3.trans (writesIn_wr aS)
  have kX : L.ksb (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) = L.ksb s := w13.1.trans k1
  have cX : L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) = L.cpu s := w13.2.1.trans c1
  have nB : ∀ o : U64, o.val < 4288 →
      ¬ (VEW v (L.nodeAt s (L.cpu s) o) ∨ L.nodeAt s (L.cpu s) o = stA (L.curW s)) := by
    rintro o ho (hb | e)
    · exact out_ne_node (fV _ hb).1 hcC hN ho rfl
    · rw [stA_eq] at e; exact node_ne_field hN ho hcT ht' (by simp) e
  have nd1X : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (L.nodeAt s (L.cpu s) o) =
        L.mem s1 (L.nodeAt s (L.cpu s) o) := fun o ho h8 => w13.mem_eq (nodeAt_aligned hN ho h8) (nB o ho)
  have ndX : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (L.nodeAt s (L.cpu s) o) =
        L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 h40 h48 =>
    (nd1X o ho h8).trans (hnode1 o ho h8 h40 h48)
  have tB : ∀ z ∈ T, ∀ K : U64, K.val < 4096 → (z = L.curW s → K.val ≠ 3328) →
      ¬ (VEW v (core.num.U64.wrapping_add z K) ∨ core.num.U64.wrapping_add z K = stA (L.curW s)) := by
    rintro z hz K hK hne (hb | e)
    · exact out_ne_field (fV _ hb).1 hz (hT z hz) hK rfl
    · rw [stA_eq] at e; exact field_ne (hT z hz) ht' hK (by simp) (fun h => by have := hne h; simpa using this) e
  have tfX : ∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (z = L.curW s → K.val < 256 ∨ 3328 < K.val) →
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (core.num.U64.wrapping_add z K) =
        L.mem s (core.num.U64.wrapping_add z K) := fun z hz K hK h8 hne =>
    (w13.mem_eq (field_aligned (hT z hz) hK h8) (tB z hz K hK (fun e => by have := hne e; omega))).trans
      (uK hz hK h8 (fun e => by have := hne e; omega))
  have sB : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → ¬ (VEW v b ∨ b = stA (L.curW s)) := by
    rintro c hc b hb hin (hv | rfl)
    · exact (fV _ hv).2 c hc hin
    · exact out_ne_field (K := 3328#u64) (h0.omega _ ((scq_of hO hS hc).2.1 _ hb hin)) hcT ht' (by simp) (by rw [stA_eq])
  have scX : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b →
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) b = L.mem s b := fun c hc b hb hin =>
    (w13.mem_eq hb (sB c hc b hb hin)).trans (agS1 c hc b hb hin)
  -- the quiet schedule facts at that state
  have hcC1 : L.cpu s1 ∈ Cs := by rw [c1]; exact hcC
  have hm1 := (TInv.tm (BXI.blk hB1)).min _ hcC1
  have hnow : L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_TIME) = now := by
    rw [cur_time_ok] at enow; exact ok_inj_ff enow
  have nd1 : NoDueT st s1 now := td_false (by rw [c1]; exact edue)
  have nd1X' : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (L.nodeAt s1 (L.cpu s1) o) =
        L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := fun o ho h8 => by rw [e1N]; exact nd1X o ho h8
  have tdX : ∀ y ∈ T, L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (tdA y) = L.mem s1 (tdA y) :=
    fun y hy => w13.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) (tB y hy 3528#u64 (by simp) (fun _ => by simp))
  have scKX : ∀ y ∈ T, L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (scA y) = L.mem s1 (scA y) :=
    fun y hy => w13.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) (tB y hy 3464#u64 (by simp) (fun _ => by simp))
  have hTX : L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
        (L.nodeAt (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
          (L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
        (L.nodeAt (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
          (L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)) layout.node.CUR_TIME) <
        L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
          (tdA (L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
            (L.nodeAt (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
              (L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)) layout.node.TIMER_MIN))) := by
    have ndX3 := nodue_ag (Y := L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) w13.1 w13.2.1 hm1
      (nd1X' _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tdX nd1
    have hct : L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
        (L.nodeAt (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
          (L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)) layout.node.CUR_TIME) = now := by
      rw [w13.2.1, nodeAt_of_ksb w13.1, nd1X' _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
      exact hnow
    rw [hct]; exact ndX3
  have hRX : RelNone st (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) :=
    rel_ag hB1 w13.1 w13.2.1 nd1X' scKX
      (fun c hc b hb hin => w13.mem_eq hb (sB c hc b hb hin)) (rel_false (by rw [c1]; exact erel))
  have eXN : ∀ o, L.nodeAt (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)
      (L.cpu (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM)) o = L.nodeAt s (L.cpu s) o := fun o => by
    rw [cX, nodeAt_of_ksb kX]
  have hactX : L.actionW (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) = sched.ACTION_RESUME_CURRENT := by
    have e := hact0
    unfold LawfulStore.actionW at e ⊢
    rw [eXN, ndX _ (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)]
    exact e
  have hstX : L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    rw [L.mem_wr _ _ _ _ aS aS, if_pos rfl]
  have hnr : L.mem (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) (stA (L.curW s)) ≠ sched.TS_RESTART := by
    rw [hstX]; simp [sched.TS_RUNNING_VM, sched.TS_RESTART]
  -- the last `vcpu.check`
  have hvc : ∀ (Y : S) (a'' : A), WritesIn st (L.wr s3' (stA (L.curW s)) sched.TS_RUNNING_VM) Y
      (fun b => ((∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add (L.curW s) K) ∧
        b ≠ L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∧
        (b ≠ core.num.U64.wrapping_add v vcpu.PENDING ∧
          (n ≠ 0#u64 → b ≠ core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))) →
      vcpu.check gS ar Y a'' (L.curW s) = vcpu.check st ar Y a'' (L.curW s) := by
    intro Y a'' wY
    have tY : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → 3328 < K.val →
        L.mem Y (core.num.U64.wrapping_add (L.curW s) K) = L.mem s (core.num.U64.wrapping_add (L.curW s) K) :=
      fun K hK h8 h3 => (wY.mem_eq (field_aligned ht' hK h8) (fun hb => hb.1.1 K hK rfl)).trans
        (tfX _ hcT K hK h8 (fun _ => Or.inr h3))
    have pY : L.mem Y (core.num.U64.wrapping_add v vcpu.PENDING) = 0#u64 := by
      rw [wY.mem_eq (fT _ vP).1 (fun hb => hb.2.1 rfl), mem_wr_ne' aS (fT _ vP).1 (Ne.symm (vS _ vP))]
      exact p3
    have nY : n ≠ 0#u64 → L.mem Y (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) =
        L.mem s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := fun hn => by
      have f := fN n hbn hn
      rw [wY.mem_eq f.1.1 (fun hb => hb.2.2 hn rfl),
        mem_wr_ne' aS f.1.1 (fun e => out_ne_field (K := 3328#u64) f.1 hcT ht' (by simp) (by rw [← e, stA_eq])),
        w3.mem_eq f.1.1 (fun hb => fNV n hbn hn _ hb rfl)]
      exact out1 _ f.1
    exact vcpu.check.guard_vmq ar Y a'' (L.curW s) v n rSt rVc rBn
      (gV _ (by simp [vcpu.PENDING]) (by simp [vcpu.PENDING])) (hRn n hbn)
      (by rw [vcpu_bound_congr (tY _ (by simp) (by simp) (by simp))]; exact eb) hv0
      (by unfold vcpu.get; simp only [lift, bind_ok, L.read_eq, pY])
      (by rw [bound_ntfn_congr (by unfold boundA; exact tY _ (by simp) (by simp) (by simp))]; exact en)
      (fun hn x ex => hnq hn x (by rw [← ntfn_state_congr (nY hn)]; exact ex))
  have gfin := lvm_finishQ (gS := gS) (a := a3) ar hA hI gRd gWr hD2 hsct hy0 hmx0 kX cX ndX tfX scX hTX hRX
    hactX hnr
    (Bx := fun b => b ≠ core.num.U64.wrapping_add v vcpu.PENDING ∧
      (n ≠ 0#u64 → b ≠ core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (fun o ho => ⟨fun e => out_ne_node (fV _ vP).1 hcC hN ho (congrArg UScalar.val e),
      fun hn e => out_ne_node (fN n hbn hn).1 hcC hN ho (congrArg UScalar.val e)⟩)
    (fun b hb hin => ⟨fun e => (fV _ vP).2 _ hcs (e ▸ hin), fun hn e => (fN n hbn hn).2 _ hcs (e ▸ hin)⟩)
    hvc
  -- the guarded run
  obtain ⟨rhd1, tm1⟩ := lvm_postRd hI gRd k1 c1 hnode1 scK1 agΩ1
  refine venter_head_tr ar hI gRd hD1 hD2 hRn (fun _ _ ht => ?_) h
  revert ht
  unfold venterTail
  rw [localvm.syscall_prefix.guard (gS := gS) ar s a ht' (rRg _ (by simp [layout.reg.NEXT_IP])) wFi
    (nR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nW _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
    (nW _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])), epre]
  simp only [bind_ok]
  try simp only [uncurry_apply_pair]
  rw [PathObl.sched.cur_time.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])),
    PathObl.sched.consumed.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])),
    enow, ei6]
  try simp only [bind_ok]
  rw [PathObl.sporadic.sufficient.guard (gS := gS) ar s1 a1 (L.cscW s) i6 (hdC s1 agS1), eb4]
  try simp only [↓reduceIte]
  have gaq := localvm.awaken_quiet.guard (gS := gS) s1 now
    (ndR1 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tm1
    (ndR1 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) rhd1
    (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
  rw [c1] at gaq
  rw [gaq, eaq]
  try simp only [↓reduceIte]
  rw [cbr_guard (gS := gS) ar s1 a1 (ndR1 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))
    (ndR1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
    (ndR1 _ (by rw [curth_val]; omega) (by rw [curth_val])) (hdC s1 agS1) ecs1 ei6 eb4, ecbr']
  try simp only [bind_ok]
  try simp only [uncurry_apply_pair]
  rw [genter, eent]
  try simp only [bind_ok]
  try simp only [uncurry_apply_pair]
  rw [gfin]
  exact id

end main

section own
open Fl4Proofs.P2.OwnMap Fl4Proofs.P2.PathObl
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV InVcpu VcpuGate RegionOKV UserOKV rpermV_of_own wpermV_of_own'
  wpermV_vcpu stepOKV_of_stepOK vcpu_nondec)
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {v n : U64} {lk : S → U64 → Prop} {m : U64 → U64}

/-- **The `SysVMEnter` path's entry facts beyond `VexitEnt`** (module docstring): `vfit` [J], `vfar` [J], `aff0`
[J]. -/
structure VenterPEnt (K : KLayoutV) (st : machine.Store S) [L : LawfulStore st] (T Cs Scs : Set U64) (Z : U64 → Nat)
    (m : U64 → U64) (v : U64) (s : S) : Prop where
  vfit : v.val + 32768 ≤ 2 ^ 64
  vfar : ∀ o : U64, o.val < 32768 → o.val % 8 = 0 → VFar st T Cs Scs Z s (core.num.U64.wrapping_add v o)
  aff0 : m (fld (L.curW s) oAFFINITY) = L.mem s (affA (L.curW s))

/-- The facts both instances share: the VCPU's words and the bound notification's. -/
theorem venter_vfacts (hK : RegionOKV K) {s : S} (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    (hX : VenterPEnt K st T Cs Scs Z m v s) (hv0 : v ≠ 0#u64) :
    (∀ o : U64, o.val < 32768 → InVcpu K v (core.num.U64.wrapping_add v o)) ∧
    (∀ b, VEW v b → InVcpu K v b ∧ ¬ VcpuGate (b.val - v.val)) ∧
    (∀ b, VEW v b → VFar st T Cs Scs Z s b) ∧
    (∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 → ∀ b, VEW v b →
      b ≠ core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE) := by
  have hv := (hE.vin hv0).1
  have hI := hE.inv
  have hcT : L.curW s ∈ T := hI.1.choose_spec.choose_spec.curT
  have iV : ∀ o : U64, o.val < 32768 → InVcpu K v (core.num.U64.wrapping_add v o) := fun o ho =>
    ⟨hv, by unfold InW; have := vadd_val hX.vfit ho; omega⟩
  have eV : ∀ b, VEW v b → InVcpu K v b ∧ ¬ VcpuGate (b.val - v.val) := by
    rintro b ⟨o, ho, -, hg, rfl⟩
    refine ⟨iV o ho, ?_⟩
    rw [vadd_val hX.vfit ho]
    simpa using hg
  refine ⟨iV, eV, fun b ⟨o, ho, h8, _, e⟩ => e ▸ hX.vfar o ho h8, fun n' hbn hn b hb e => ?_⟩
  have hNt : n' ∈ Nt := by
    have := hI.2.2.1.2.2.bnd _ hcT (by rw [hbn]; exact hn)
    rwa [hbn] at this
  have h1 := hK.none v b (eV b hb).1
  rw [e, hE.ntw n' hNt _ (by simp [layout.ntfn.TAIL_STATE])] at h1
  cases h1

set_option maxHeartbeats 4000000 in
/-- **`hAU`: an accepted `SysVMEnter` on the user-free guard** (module docstring). -/
theorem venter_acc_ownU (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hVU : VcpuNU K) {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VenterPEnt K st T Cs Scs Z m v s)
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (true, s', a')) :
    localvm.handle_vm_enter_local (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) ar s a number v n =
      ok (true, s', a') := by
  obtain ⟨hv0, -⟩ := venter_split ar h
  obtain ⟨iV, eV, fV, fNV⟩ := venter_vfacts hK hE hX hv0
  have hI := hE.inv
  have hL := hE.lay
  have ht' : TcbAddr (L.curW s) := hI.1.choose_spec.choose_spec.tcbs _ hI.1.choose_spec.choose_spec.curT
  have aS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned ht' (by simp) (by simp)
  exact venter_accG (gS := guard st (VexitRSU K st lk s) (VexitWS K st lk s)) (R := VexitRSU K st lk s)
    (W := VexitWS K st lk s) ar hA hI
    (fun w ha hw => ⟨⟨ha, Or.inr (vexit_rd hK hI hL hE.ntw hE.cs hE.aff hE.curAff hE.cscCore hw)⟩,
      vexit_rd_nu hI hL hE.ntw hE.cs hw⟩)
    (fun hok w ha hw _ => ⟨ha, Or.inr (wpermV_of_own' hK (irq_wr_own hI hL hok hw))⟩)
    ⟨⟨hL.domA, Or.inr (rpermV_of_own hE.ksv.1 (rperm_none hL.dom _))⟩, hL.domU⟩
    ⟨⟨hL.dtmA, Or.inr (rpermV_of_own hE.ksv.2 (rperm_none hL.dtm _))⟩, hL.dtmU⟩
    (fun n' hbn hn => by
      rw [← hbn] at hn ⊢
      obtain ⟨q1, q2⟩ := ntfn_tail_rd (lk := lk s) hK hI hL hE.ntw hE.curAff hn
      exact ⟨⟨q1, Or.inr q2⟩, ntfn_tail_nu hI hL hE.ntw hn⟩)
    (fun n' hbn hn => hE.nfar n' hbn hn)
    (fun o ho h8 => ⟨⟨(hX.vfar o ho h8).1.1, Or.inr (vcpu_rd hK (hE.vin hv0).1 hX.vfit ho (hE.vlk hv0))⟩,
      hVU _ _ (iV o ho)⟩)
    (fun b hb => ⟨(fV b hb).1.1, Or.inr (wpermV_vcpu hK (eV b hb).1 (eV b hb).2 (hE.vlk hv0))⟩)
    fV fNV
    (fun hok X _ _ => PathObl.GWr.write (g := guard st (VexitRSU K st lk s) (VexitWS K st lk s))
      ⟨aS, Or.inr (wpermV_of_own' hK (irq_wr_own hI hL hok (Or.inr (Or.inl ⟨3328#u64, by simp, by simp, by simp,
        stA_eq _⟩))))⟩ X _)
    h

set_option maxHeartbeats 4000000 in
/-- **`hAm`: `move` of an accepted `SysVMEnter`** under `ownV` (module docstring): `venter_accG` on the store whose
writes are `ownV`'s `StepOK` (`StWrOKV`), then `interp_gd`. -/
theorem venter_move (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    {F : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A)} {p : SProg Bool}
    (hF : IsProg F p)
    (eF : ∀ mm : machine.Store S, F ar mm = fun s a => localvm.handle_vm_enter_local mm ar s a number v n)
    {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VenterPEnt K st T Cs Scs Z m v s)
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (true, s', a')) :
    localvm.handle_vm_enter_local (mguard st
      (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s) (lk s)
        (L.mem x) (L.mem y))) ar s a number v n = ok (true, s', a') := by
  obtain ⟨hv0, -⟩ := venter_split ar h
  obtain ⟨-, eV, fV, fNV⟩ := venter_vfacts hK hE hX hv0
  have hI := hE.inv
  have hL := hE.lay
  have hcT : L.curW s ∈ T := hI.1.choose_spec.choose_spec.curT
  have heap : K.heap (L.curW s) = some .tcb := hK.base.tcbOf _ _ (hL.tcb _ hcT 3328#u64 (by simp) (by simp))
  have es : stA (L.curW s) = fld (L.curW s) oSTATE := by rw [stA_eq]; rfl
  have hg : localvm.handle_vm_enter_local (gd st (fun _ => True) (StWrOKV st K m (L.cpu s) (lk s))) ar s a
      number v n = ok (true, s', a') :=
    venter_accG (gS := gd st (fun _ => True) (StWrOKV st K m (L.cpu s) (lk s))) (R := fun _ => True)
      (W := WAll (StWrOKV st K m (L.cpu s) (lk s))) ar hA hI (fun _ _ _ => trivial)
      (fun _ w ha hw hn x _ => stepOKV_of_stepOK hK
        (stepOK_nondec hK.base hU.base ha (irq_wr_nondec hK.base hI hL hw hn)))
      trivial trivial (fun _ _ _ => trivial) (fun n' hbn hn => hE.nfar n' hbn hn)
      (fun _ _ _ => trivial)
      (fun b hb x _ => stepOKV_of_stepOK hK (stepOK_nondec hK.base hU.base (fV b hb).1.1 (vcpu_nondec hK (eV b hb).1)))
      fV fNV
      (fun _ X hXs haffX => gd_write (by
        show StWrOKV st K m (L.cpu s) (lk s) X (stA (L.curW s)) sched.TS_RUNNING_VM
        unfold StWrOKV
        rw [es]
        exact stepOKV_of_stepOK hK (stepOK_state hK.base hU.base heap haffX
          (by rw [hX.aff0]; exact hE.curAff)
          (fun hq => absurd hq (by rw [← es, hXs]; simp [QueuedState, sched.TS_RUNNING]))
          (fun hq => absurd hq (by simp [QueuedState, sched.TS_RUNNING_VM])))))
      h
  have eP : ∀ mm : machine.Store S, localvm.handle_vm_enter_local mm ar s a number v n = interp mm ar p s a := by
    intro mm
    have e1 := congrFun (congrFun (eF mm) s) a
    have e2 := congrFun (congrFun (hF A ar mm) s) a
    try simp only at e1
    rw [← e1]
    exact e2
  rw [eP] at hg
  rw [eP]
  exact interp_gd (R := fun _ => True) (P := StWrOKV st K m (L.cpu s) (lk s))
    (Q := fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
      (lk s) (L.mem x) (L.mem y)) (I := fun _ => True)
    (fun x q w x' _ hq hw => by
      rw [L.write_eq] at hw
      have e := ok_inj_ff hw
      subst e
      exact ⟨hq, trivial⟩) p s a _ trivial hg

/-- **`local_vm_syscall` `SysVMEnter` as an `E2E.LocalPath` under `ownV`, accepted runs and declines proved**
(module docstring): `venter_localPathG2` with `Px = VenterPEnt`, `hAU` by `venter_acc_ownU`, `hAm` by `venter_move`.
Premises: `hA`, `hK` [J], `hU` [J], `hm` [P], **`hVU` [J]**, `hEU` [J], `hlk` [P], `VexitEnt`'s and `VenterPEnt`'s
fields. -/
noncomputable def venter_localPathG3 (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st) (hVU : VcpuNU K)
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ VenterPEnt K st T Cs Scs Z m v s →
      b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ VenterPEnt K st T Cs Scs Z m v (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  venter_localPathG2 (number := number) ar hA hK hU hm hEU hlk
    (fun _ _ _ _ hE hX h => venter_acc_ownU ar hA hK hVU hE hX h)
    (fun _ _ _ _ hE hX h => venter_move ar hA hK hU (venter_isProg S number v n) (fun _ => rfl) hE hX h)

end own

end Fl4Proofs.P2
