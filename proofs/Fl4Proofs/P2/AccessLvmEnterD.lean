/-
# P2 (localvm, line P2-LVM gen 1): **a declined `SysVMEnter` on the guarded store** (`hDU` of `venter_localPathG`)

* `lvm_curRd` / `lvm_postRd`: the current thread's, current SC's and node words a VM head reads, and what
  `sufficient` / `awaken_quiet` read after a step that keeps all but the caller's registers and the timestamp words,
  are `IrqRd` words (stated once, for this walk and the accept walk still to come);
* `localvm.syscall_prefix.guard`: `syscall_prefix` (the caller's `NEXT_IP` read, its `FAULT_IP` written, then
  `update_timestamp`) on any store answering those words and the node's `CUR_TIME` / `CONSUMED` as `st`;
* **`venter_decG`**: from a state with P1's invariant (`BXI`), a declined run of `handle_vm_enter_local` is the same
  run on any store `gS` answering the reads of `IrqRd` (the current thread's words, this core's node words, the
  current SC, the release head and the earliest armed thread), the two kernel-global domain words and the bound
  notification's `TAIL_STATE` as `st`, and writing `IoDS`'s three words as `st`. A declined run stops in the head's
  checks (no write) or after `syscall_prefix`, at `sufficient` or `awaken_quiet` (`venterTail`); the state after the
  prefix is `TCB_SetTimer`'s (`set_timer_prefix`: only the caller's `FAULT_IP` and the timestamp words change). The walk
  is `vexit_decG`'s (`P2/AccessLvmDw.lean`) with `venterHead`'s checks and the prefix;
* **`venter_dec_ownU`**: its instance on `guard st (VexitRSU …) (IoDS …)` under `VexitEnt` (reads by `vexit_rd` /
  `vexit_rd_nu`, `ntfn_tail_rd` / `ntfn_tail_nu`, the domain words by `VexitEnt.ksv` and `StLay`), which is
  `venter_localPathG`'s `hDU`;
* **`venter_localPathG2`**: `venter_localPathG` with `hDU` discharged.

Premises of `venter_localPathG2`: `venter_localPathG`'s minus `hDU` [W]: `hA`, `hK` [J], `hU` [J], `hm` [P], `hEU` [J],
`hlk` [P], `VexitEnt`'s fields, **`hAU` [W]**, **`hAm` [W]**.
-/
import Fl4Proofs.P2.AccessLvmEnter
import Fl4Proofs.P2.FootTimerSetDec
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt tr_bind_same tr_ite bind_guard_congr)

section guard
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

/-- **`syscall_prefix` on a guarded store** (module docstring). -/
theorem localvm.syscall_prefix.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A) {t : U64} (ht : TcbAddr t)
    (hr : R (regA t layout.reg.NEXT_IP)) (hw : W (regA t layout.reg.FAULT_IP))
    (hr1 : R (ctA (L := L) s)) (hw1 : W (ctA (L := L) s)) (hr2 : R (cnA (L := L) s))
    (hw2 : W (cnA (L := L) s)) :
    localvm.syscall_prefix gS ar s a t = localvm.syscall_prefix st ar s a t := by
  unfold localvm.syscall_prefix
  rw [PathObl.obj.Tcb.reg.guard t s _ hr]
  refine bind_guard_congr rfl fun nx _ => ?_
  simp only [lift, bind_ok]
  rw [PathObl.obj.Tcb.set_reg.guard t s _ _ hw]
  refine bind_guard_congr rfl fun s0 e0 => ?_
  have hW1 := obj.Tcb.set_reg.wrK (L := L) s t layout.reg.FAULT_IP
    (core.num.U64.wrapping_sub nx localtimer.SYSCALL_INSN_LEN) ht (by simp [layout.reg.FAULT_IP])
  rw [e0, WP.spec_ok] at hW1
  obtain ⟨K, -, e1⟩ := hW1
  subst e1
  rw [PathObl.sched.update_timestamp.guard ar _ a (by rw [ctA_wr]; exact hr1) (by rw [ctA_wr]; exact hw1)
    (by rw [cnA_wr]; exact hr2) (by rw [cnA_wr]; exact hw2)]

end guard

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **What a VM head reads of the current thread, the current SC and this core's node**, from `IrqRd`. -/
theorem lvm_curRd {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w) :
    (∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o)) ∧
    (∀ K : U64, 256 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → (K.val < 3528 ∨ 3576 ≤ K.val) →
      K.val ≠ 3496 → K.val ≠ 3504 → R (core.num.U64.wrapping_add (L.curW s) K)) ∧
    (∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → Aligned b → R b) ∧ R (maxA (L.cscW s)) ∧ R (scCoreA (L.cscW s)) := by
  have h0 := hI.1.choose_spec.choose_spec
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ h0.cur
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  have iS : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → Aligned b → R b := fun b hb ha =>
    gRd _ ha (Or.inr (Or.inr (Or.inl hb)))
  refine ⟨fun o h1 h2 => gRd _ (nodeAt_aligned hN h1 h2) (Or.inl ⟨o, h1, h2, rfl⟩),
    fun K h1 h2 h3 h4 h5 h6 => gRd _ (field_aligned (h0.tcbs _ h0.curT) h2 h3)
      (Or.inr (Or.inl ⟨K, h1, h2, h3, h4, h5, h6, rfl⟩)), iS, iS _ hq.2.2.2.1 hq.2.2.2.2, ?_⟩
  obtain ⟨hP, hz⟩ := hI.2.2.1.1.sc _ hcs
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CORE) (by simp [layout.sc.CORE])
  have hc16 : layout.sc.CORE.val = 16 := by simp [layout.sc.CORE]
  exact iS _ ⟨by unfold scCoreA; rw [hv]; omega, by unfold scCoreA; rw [hv, hc16]; omega⟩
    (by unfold Aligned scCoreA; rw [hv, hc16]; omega)

/-- **What `sufficient` / `awaken_quiet` read after a write-only-the-caller step** (as after `syscall_prefix`):
at any `Y` keeping the kernel base, the core, the node words other than `CUR_TIME` / `CONSUMED`, every thread's SC
word and `Ω`, the release head's SC and its head, and the earliest armed thread's deadline, are `IrqRd` words of `s`. -/
theorem lvm_postRd {s Y : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w) (kY : L.ksb Y = L.ksb s) (cY : L.cpu Y = L.cpu s)
    (nY : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      L.mem Y (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o))
    (sY : ∀ y ∈ T, L.mem Y (scA y) = L.mem s (scA y)) (gY : ∀ b ∈ Ω, L.mem Y b = L.mem s b) :
    (L.mem Y (rhA (L := L) Y) ≠ 0#u64 → R (scA (L.mem Y (rhA (L := L) Y))) ∧
      RdHead (L := L) R Y (L.mem Y (scA (L.mem Y (rhA (L := L) Y))))) ∧
    (L.mem Y (L.nodeAt Y (L.cpu Y) layout.node.TIMER_MIN) ≠ 0#u64 →
      R (tdA (L.mem Y (L.nodeAt Y (L.cpu Y) layout.node.TIMER_MIN)))) := by
  have h0 := hI.1.choose_spec.choose_spec
  have eN : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt s (L.cpu s) o := fun o => by rw [cY, nodeAt_of_ksb kY]
  constructor
  · have eh : L.mem Y (rhA (L := L) Y) = L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) := by
      show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
      rw [eN]
      exact nY _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
    rw [eh]
    intro h1
    obtain ⟨q1, -, -, q4, q5⟩ := rel_facts hI h1
    rw [sY _ q1]
    have hq := scq_of hI.2.2.1.1 hI.2.2.2.2 q4
    refine ⟨gRd _ (by rw [scA_eq]; exact field_aligned (h0.tcbs _ q1) (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)))), PathObl.ScAcc.head (W := fun _ => True)
        ⟨fun b ha hb => gRd _ ha (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inr hb⟩)))), fun _ _ _ => trivial, trivial⟩
        ((SCq.agree hq gY).1 (by unfold LawfulStore.rmax; rw [gY _ (hq.2.1 _ hq.2.2.2.2 hq.2.2.2.1)]; exact q5))⟩
  · have et : L.mem Y (L.nodeAt Y (L.cpu Y) layout.node.TIMER_MIN) =
        L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) := by
      rw [eN]
      exact nY _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
        (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
    rw [et]
    intro h1
    exact gRd _ (field_aligned (h0.tcbs _ (tmin_facts (BXI.blk hI) h0.cur h1).1) (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl ⟨3528#u64, by simp, rfl⟩⟩)))))

/-- **The checks of `handle_vm_enter_local` on the guarded store**: a run with result `y` is the same run on any
store answering the head's reads (`IrqRd`, the domain words, the bound notification's `TAIL_STATE`) as `st`, once
the work (`venterTail`) is, at an entry whose checks passed. -/
theorem venter_head_tr {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    {s : S} {a : A} {number : I64} {v n : U64} {y : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hRn : ∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 →
      R (core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE))
    (tail : localtimer.sched_quiet st s (L.cpu s) = ok true → L.mem s (scA (L.curW s)) = L.cscW s →
      venterTail st ar s a (L.curW s) (L.cscW s) (L.cpu s) = ok y →
      venterTail gS ar s a (L.curW s) (L.cscW s) (L.cpu s) = ok y)
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok y) :
    localvm.handle_vm_enter_local gS ar s a number v n = ok y := by
  obtain ⟨nR, cR, -, rMx, rCore⟩ := lvm_curRd hI gRd
  obtain ⟨rSt, rSc, rIq, rYt, rAf, rDm, rVc, rBn, rFl⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧
      R (inqA (L.curW s)) ∧ R (yieldA (L.curW s)) ∧ R (affA (L.curW s)) ∧ R (domA (L.curW s)) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3664#u64) ∧ R (core.num.U64.wrapping_add (L.curW s) 3368#u64) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3456#u64) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hcsc : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec (L := L) s)
  revert h
  rw [venter_eq, venter_eq]
  unfold venterHead
  rw [PathObl.sched.cur_thread.guard (gS := gS) s (nR _ (by rw [curth_val]; omega) (by rw [curth_val])), cur_thread_ok,
    PathObl.gst_cur_cpu (g := gS), L.cur_cpu_eq,
    PathObl.sched.cur_sc.guard (gS := gS) s (nR _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])),
    hcsc]
  simp only [bind_ok]
  rw [PathObl.obj.Tcb.flags.guard (gS := gS) _ s rFl, PathObl.obj.Tcb.state.guard (gS := gS) _ s rSt,
    vcpu.bound.guardT (gS := gS) s _ rVc, PathObl.obj.Tcb.bound_ntfn.guard (gS := gS) _ s rBn,
    current_vm_ok.guard (gS := gS) s _ _ _ rAf rYt rSc rCore
      (nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) rDm hD1,
    sched_quiet.guard (gS := gS) s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2
      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun i _ => ?_)
  refine tr_bind_same (fun i1 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun i2 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun i3 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun i4 ei4 => ?_)
  refine tr_ite (fun _ h => h) (fun hb4 => ?_)
  have hn4 : i4 = n := by
    by_contra hne; exact hb4 (bne_iff_ne.mpr hne)
  have hbn := ei4
  rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s _)] at hbn
  have hbn' : L.mem s (boundA (L.curW s)) = n := (ok_inj_ff hbn).trans hn4
  rw [ntfn_quiet.guard (gS := gS) s n (hRn n hbn')]
  refine tr_bind_same (fun b _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  refine tr_bind_same (fun b1 eb1 => ?_)
  refine tr_ite (fun hb1 => ?_) (fun _ h => h)
  subst hb1
  obtain ⟨-, -, hsct, -⟩ := current_vm_ok_true eb1
  refine tr_bind_same (fun i5 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  rw [PathObl.sched.is_schedulable.guard (gS := gS) s _ rSt rSc (by rw [hsct]; exact rMx) rIq]
  refine tr_bind_same (fun b2 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  refine tr_bind_same (fun b3 eb3 => ?_)
  refine tr_ite (fun hb3 => ?_) (fun _ h => h)
  subst hb3
  exact tail eb3 hsct

set_option maxHeartbeats 4000000 in
/-- **A declined `SysVMEnter` on the guarded store** (module docstring). -/
theorem venter_decG {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {number : I64} {v n : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hRn : ∀ n', L.mem s (boundA (L.curW s)) = n' → n' ≠ 0#u64 →
      R (core.num.U64.wrapping_add n' layout.ntfn.TAIL_STATE))
    (hW0 : W (regA (L.curW s) layout.reg.FAULT_IP)) (hW1 : W (ctA (L := L) s)) (hW2 : W (cnA (L := L) s))
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (false, s', a')) :
    localvm.handle_vm_enter_local gS ar s a number v n = ok (false, s', a') := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hX := hI.2.2.1
  have hS := hI.2.2.2.2
  have hO := hX.1
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hO hS hcs
  have hmaxΩ : maxA (L.cscW s) ∈ Ω := hcq.2.1 _ hcq.2.2.2.2 hcq.2.2.2.1
  obtain ⟨nR, cR, scR, rMx, rCore⟩ := lvm_curRd hI gRd
  have hSc : ScAcc R (fun _ => True) (L.cscW s) (Z (L.cscW s)) :=
    ⟨fun b ha hb => scR b hb ha, fun _ _ _ => trivial, trivial⟩
  obtain ⟨rSt, rSc, rIq, rYt, rAf, rDm, rVc, rBn, rFl⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧
      R (inqA (L.curW s)) ∧ R (yieldA (L.curW s)) ∧ R (affA (L.curW s)) ∧ R (domA (L.curW s)) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3664#u64) ∧ R (core.num.U64.wrapping_add (L.curW s) 3368#u64) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3456#u64) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rNx : R (regA (L.curW s) layout.reg.NEXT_IP) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])
    have hK' : K.val = 368 := by rw [hK]; simp [layout.reg.NEXT_IP]
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the work, declining
  have tailD : localtimer.sched_quiet st s (L.cpu s) = ok true → L.mem s (scA (L.curW s)) = L.cscW s →
      venterTail st ar s a (L.curW s) (L.cscW s) (L.cpu s) = ok (false, s', a') →
      venterTail gS ar s a (L.curW s) (L.cscW s) (L.cpu s) = ok (false, s', a') := by
    intro eq hsct
    have hact0 : L.actionW s = sched.ACTION_RESUME_CURRENT := sq_true eq
    have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := hI.2.1.resume (hact0.trans resume_val)
    have hAc : L.cscW s ∈ Ac := by
      rw [← hsct]
      exact hI.2.1.sact _ hcT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact0.trans resume_val, rfl⟩))))) hsc0
    have hmx0 : L.rmax s (L.cscW s) ≠ 0#u64 := (hS.act _ hcs).1 hAc
    have hdC : ∀ Y : S, (∀ b ∈ Ω, L.mem Y b = L.mem s b) → RdHead (L := L) R Y (L.cscW s) := fun Y ag =>
      hSc.head ((SCq.agree hcq ag).1 (by
        unfold LawfulStore.rmax; rw [ag _ hmaxΩ]; exact hmx0))
    unfold venterTail
    rw [localvm.syscall_prefix.guard (gS := gS) ar s a ht' rNx hW0
      (nR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) hW1
      (nR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) hW2]
    refine tr_bind_same (fun q epre => ?_)
    obtain ⟨s1, a1⟩ := q
    try simp only [uncurry_apply_pair]
    -- `s → s1`: the prefix
    unfold localvm.syscall_prefix at epre
    obtain ⟨nx, -, epre⟩ := bind_eq_ok epre
    try simp only [lift, bind_ok] at epre
    obtain ⟨s0, es0, eu⟩ := bind_eq_ok epre
    obtain ⟨k1, c1, uK, hnode1, agΩ1, -⟩ := set_timer_prefix ar hA hI rfl (cur_thread_ok s) es0 eu
    have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
    have ndR : ∀ (Y : S), (∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt s (L.cpu s) o) → ∀ o : U64, o.val < 4288 →
        o.val % 8 = 0 → R (L.nodeAt Y (L.cpu Y) o) := fun Y e o h1 h2 => by rw [e]; exact nR o h1 h2
    have scK1 : ∀ y ∈ T, L.mem s1 (scA y) = L.mem s (scA y) := fun y hy => by
      rw [scA_eq]; exact uK hy (by simp) (by simp) (fun _ => by simp)
    obtain ⟨rhd, tm1⟩ := lvm_postRd hI gRd k1 c1 hnode1 scK1 agΩ1
    rw [PathObl.sched.cur_time.guard (gS := gS) s1 (ndR s1 e1N _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])),
      PathObl.sched.consumed.guard (gS := gS) s1 (ndR s1 e1N _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
    refine tr_bind_same (fun now _ => ?_)
    refine tr_bind_same (fun i6 _ => ?_)
    rw [PathObl.sporadic.sufficient.guard (gS := gS) ar s1 a1 (L.cscW s) i6 (hdC s1 agΩ1)]
    refine tr_bind_same (fun b4 _ => ?_)
    refine tr_ite (fun _ => ?_) (fun _ h => h)
    have gaq := localvm.awaken_quiet.guard (gS := gS) s1 now
      (ndR s1 e1N _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tm1
      (ndR s1 e1N _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) rhd
      (ndR s1 e1N _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    rw [c1] at gaq
    rw [gaq]
    refine tr_bind_same (fun b5 _ => ?_)
    refine tr_ite (fun _ h => ?_) (fun _ h => h)
    exfalso
    obtain ⟨⟨x, s2, a2⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨s3, a3⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨s4, a4⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    have e := ok_inj_ff h
    simp at e
  exact venter_head_tr ar hI gRd hD1 hD2 hRn tailD h

end main

section own
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : OwnMapV.KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {v n : U64} {lk : S → U64 → Prop}
open Fl4Proofs.P2.OwnMapV (rpermV_of_own)

/-- **`venter_decG` on `guard st (VexitRSU …) (IoDS …)`** (module docstring): `venter_localPathG`'s `hDU`. -/
theorem venter_dec_ownU (hA : P0.ArchTotal ar) (hK : OwnMapV.RegionOKV K) {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s)
    (h : localvm.handle_vm_enter_local st ar s a number v n = ok (false, s', a')) :
    localvm.handle_vm_enter_local (PathObl.guard st (VexitRSU K st lk s) (PathObl.IoDS (st := st) s)) ar s a
      number v n = ok (false, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  exact venter_decG (gS := PathObl.guard st (VexitRSU K st lk s) (PathObl.IoDS (st := st) s))
    (R := VexitRSU K st lk s) (W := PathObl.IoDS (st := st) s) ar hA hI
    (fun w ha hw => ⟨⟨ha, Or.inr (vexit_rd hK hI hL hE.ntw hE.cs hE.aff hE.curAff hE.cscCore hw)⟩,
      vexit_rd_nu hI hL hE.ntw hE.cs hw⟩)
    ⟨⟨hL.domA, Or.inr (rpermV_of_own hE.ksv.1 (rperm_none hL.dom _))⟩, hL.domU⟩
    ⟨⟨hL.dtmA, Or.inr (rpermV_of_own hE.ksv.2 (rperm_none hL.dtm _))⟩, hL.dtmU⟩
    (fun n' hbn hn => by
      rw [← hbn] at hn ⊢
      obtain ⟨q1, q2⟩ := ntfn_tail_rd (lk := lk s) hK hI hL hE.ntw hE.curAff hn
      exact ⟨⟨q1, Or.inr q2⟩, ntfn_tail_nu hI hL hE.ntw hn⟩)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h

variable {Px : S → Prop} {m : U64 → U64}
open Fl4Proofs.P2.PathObl (guard mguard StepOK)

/-- **`venter_localPathG` with the declines proved** (module docstring); `hAU` / `hAm` [W] left. -/
noncomputable def venter_localPathG2 (hA : P0.ArchTotal ar) (hK : OwnMapV.RegionOKV K) (hU : OwnMapV.UserOKV K)
    (hm : E2E.MasksWr st)
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hAU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vm_enter_local st ar s a number v n = ok (true, s1, a1) →
      localvm.handle_vm_enter_local (guard st (VexitRSU K st lk s) (VexitWS K st lk s)) ar s a number v n =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vm_enter_local st ar s a number v n = ok (true, s1, a1) →
      localvm.handle_vm_enter_local (mguard st
        (fun x y => StepOK (OwnMapV.ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)
          (L.cpu s) (lk s) (L.mem x) (L.mem y))) ar s a number v n = ok (true, s1, a1)) :
    E2E.LocalPath (OwnMapV.ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  venter_localPathG ar hA hK hU hm hEU hlk hAU hAm (fun s a _ _ hE _ h => venter_dec_ownU ar hA hK hE h)

end own

end Fl4Proofs.P2
