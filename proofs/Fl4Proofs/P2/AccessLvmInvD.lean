/-
# P2 (localvm, line P2-LVM gen 1): **a declined VCPU state invocation on the guarded store** (`hDU` of
`vinv_localPathG`)

* **`vinv_head_tr`**: the checks of `handle_vcpu_invocation_local` (`vinvHead`, `P2/AccessLvm.lean`) on any store
  answering their reads as `st` (`IrqRd`'s, the domain words, the invoked cap's slot words `slot` / `slot + 8`,
  and, for `v ≠ 0`, the VCPU's binding word `v.TCB`): a run with result `y` is the same run once the work
  (`vinvTail`) is, at an entry whose checks passed (a VCPU state label, the message info's `extra_caps = 0`,
  `v ≠ 0` bound to the current thread (`v.TCB`), `current_vm_ok`, the thread `RUNNING` and schedulable,
  `sched_quiet`, the current thread on the current SC; gen 4 added the facts after `extra_caps` but the last two for
  the accepted walk, `P2/AccessLvmInvA.lean`). The chain is `venter_head_tr`'s for `vinvHead`'s checks (both syscall-number arms);
* **`vinv_decG`**: a declined run is the same run on any store answering those reads and writing `IoDS`'s words
  as `st`: after `syscall_prefix` it declines at `sufficient` or `awaken_quiet` (`lookup_extra_caps` with no
  extra caps reads nothing and returns `Ok`, so the decode arm returns `true`), as `venter_decG`;
* **`vinv_dec_ownU`**: its instance on `guard st (VexitRSU …) (IoDS …)` under `VexitEnt ∧ VinvPEnt` (`hDU` of
  `vinv_localPathG`; gen 2's `vinv_localPathG2`, whose `hAU` was false, removed in gen 5).

Premises (fields of `VinvPEnt`):
* `slotR` [P]: the invoked cap's slot words are readable by this core and no user words (fl4-sync's
  `local_vm_syscall` found `slot` with the slots of its lookup locked: the lookup / lock contract);
* `vtcbR` [J]: for `v ≠ 0` the binding word `v.TCB` is aligned, readable (gate-owned, `rpermV_vtcb` for a VCPU of
  the layout) and no user word.
-/
import Fl4Proofs.P2.AccessLvmInv
import Fl4Proofs.P2.AccessLvmEnterD
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (ScAcc rhA tmA RdHead NodeSt tr_bind_same tr_ite)

section main
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **The checks of `handle_vcpu_invocation_local` on the guarded store** (module docstring). -/
theorem vinv_head_tr {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    {s : S} {a : A} {number : I64} {slot : obj.Slot} {v : U64} {y : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hsl : R slot) (hsl8 : R (core.num.U64.wrapping_add slot 8#u64))
    (hvt : v ≠ 0#u64 → R (core.num.U64.wrapping_add v vcpu.TCB))
    (tail : ∀ info, msg.msg_info st s (L.curW s) = ok info → localvm.is_vcpu_state_label info.label = ok true →
      info.extra_caps = 0#u64 → v ≠ 0#u64 → L.mem s (core.num.U64.wrapping_add v vcpu.TCB) = L.curW s →
      localvm.current_vm_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true →
      L.mem s (stA (L.curW s)) = sched.TS_RUNNING → sched.is_schedulable st s (L.curW s) = ok true →
      localtimer.sched_quiet st s (L.cpu s) = ok true → L.mem s (scA (L.curW s)) = L.cscW s →
      vinvTail st ar s a number v (L.curW s) (L.cscW s) (L.cpu s) info = ok y →
      vinvTail gS ar s a number v (L.curW s) (L.cscW s) (L.cpu s) info = ok y)
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok y) :
    localvm.handle_vcpu_invocation_local gS ar s a number slot v = ok y := by
  obtain ⟨nR, cR, -, rMx, rCore⟩ := lvm_curRd hI gRd
  obtain ⟨rSt, rSc, rIq, rYt, rAf, rDm, rVc, rFl⟩ : R (stA (L.curW s)) ∧ R (scA (L.curW s)) ∧
      R (inqA (L.curW s)) ∧ R (yieldA (L.curW s)) ∧ R (affA (L.curW s)) ∧ R (domA (L.curW s)) ∧
      R (core.num.U64.wrapping_add (L.curW s) 3664#u64) ∧ R (core.num.U64.wrapping_add (L.curW s) 3456#u64) := by
    refine ⟨by rw [stA_eq]; exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ht' : TcbAddr (L.curW s) := hI.1.choose_spec.choose_spec.tcbs _ hI.1.choose_spec.choose_spec.curT
  have rMi : R (regA (L.curW s) layout.reg.MSG_INFO) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.MSG_INFO) (by simp [layout.reg.MSG_INFO])
    have hK' : K.val = 264 := by rw [hK]; simp
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcsc : sched.cur_sc st s = ok (L.cscW s) := eq_of_spec_fd (sched.cur_sc.spec (L := L) s)
  revert h
  rw [vinv_eq, vinv_eq]
  unfold vinvHead
  rw [PathObl.sched.cur_thread.guard (gS := gS) s (nR _ (by rw [curth_val]; omega) (by rw [curth_val])), cur_thread_ok,
    PathObl.gst_cur_cpu (g := gS), L.cur_cpu_eq]
  simp only [bind_ok]
  rw [PathObl.msg.msg_info.guard (gS := gS) s _ rMi, PathObl.obj.Tcb.flags.guard (gS := gS) _ s rFl,
    PathObl.obj.Slot.cap.guard (gS := gS) slot s hsl hsl8, vcpu.bound.guardT (gS := gS) s _ rVc,
    PathObl.sched.cur_sc.guard (gS := gS) s (nR _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])),
    hcsc]
  simp only [bind_ok]
  rw [current_vm_ok.guard (gS := gS) s _ _ _ rAf rYt rSc rCore
      (nR _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) rDm hD1,
    PathObl.obj.Tcb.state.guard (gS := gS) _ s rSt,
    sched_quiet.guard (gS := gS) s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2
      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]
  refine tr_bind_same (fun info einfo => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_bind_same (fun i _ => ?_)
  refine tr_bind_same (fun i1 _ => ?_)
  refine tr_ite (fun _ h => h) (fun _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ => ?_)
  on_goal 1 => refine tr_ite (fun _ h => h) (fun _ => ?_)
  all_goals
    refine tr_bind_same (fun b eb => ?_)
    refine tr_ite (fun hb => ?_) (fun _ h => h)
    subst hb
    refine tr_ite (fun _ h => h) (fun hx => ?_)
    have hx0 : info.extra_caps = 0#u64 := by
      by_contra hne; exact hx (bne_iff_ne.mpr hne)
    refine tr_bind_same (fun i2 _ => ?_)
    refine tr_ite (fun _ h => h) (fun _ => ?_)
    refine tr_ite (fun _ h => h) (fun hv => ?_)
    refine tr_bind_same (fun c _ => ?_)
    refine tr_bind_same (fun b1 _ => ?_)
    refine tr_ite (fun _ h => h) (fun _ => ?_)
    rw [vcpu.get.guard (gS := gS) s v _ (hvt hv)]
    refine tr_bind_same (fun i3 ei3 => ?_)
    refine tr_ite (fun _ h => h) (fun hi3 => ?_)
    have et0 : L.mem s (core.num.U64.wrapping_add v vcpu.TCB) = L.curW s := by
      have e3 : i3 = L.curW s := by
        by_contra hne; exact hi3 (bne_iff_ne.mpr hne)
      unfold vcpu.get at ei3
      simp only [lift, bind_ok, L.read_eq] at ei3
      exact (ok_inj_ff ei3).trans e3
    refine tr_bind_same (fun i4 _ => ?_)
    refine tr_ite (fun _ h => h) (fun _ => ?_)
    refine tr_bind_same (fun b2 eb2 => ?_)
    refine tr_ite (fun hb2 => ?_) (fun _ h => h)
    subst hb2
    obtain ⟨-, -, hsct, -⟩ := current_vm_ok_true eb2
    refine tr_bind_same (fun i5 ei5 => ?_)
    refine tr_ite (fun _ h => h) (fun hi5 => ?_)
    have hst0 : L.mem s (stA (L.curW s)) = sched.TS_RUNNING := by
      rw [PathObl.state_ok'] at ei5
      rw [ok_inj_ff ei5]
      by_contra hne; exact hi5 (bne_iff_ne.mpr hne)
    rw [PathObl.sched.is_schedulable.guard (gS := gS) s _ rSt rSc (by rw [hsct]; exact rMx) rIq]
    refine tr_bind_same (fun b3 eb3 => ?_)
    refine tr_ite (fun hb3 => ?_) (fun _ h => h)
    subst hb3
    refine tr_bind_same (fun b4 eb4 => ?_)
    refine tr_ite (fun hb4 => ?_) (fun _ h => h)
    subst hb4
    exact tail info einfo eb hx0 hv et0 eb2 hst0 eb3 eb4 hsct

set_option maxHeartbeats 4000000 in
/-- **A declined VCPU state invocation on the guarded store** (module docstring). -/
theorem vinv_decG {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {number : I64} {slot : obj.Slot} {v : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (gRd : ∀ w, Aligned w → IrqRd st Z s w → R w)
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hsl : R slot) (hsl8 : R (core.num.U64.wrapping_add slot 8#u64))
    (hvt : v ≠ 0#u64 → R (core.num.U64.wrapping_add v vcpu.TCB))
    (hW0 : W (regA (L.curW s) layout.reg.FAULT_IP)) (hW1 : W (ctA (L := L) s)) (hW2 : W (cnA (L := L) s))
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (false, s', a')) :
    localvm.handle_vcpu_invocation_local gS ar s a number slot v = ok (false, s', a') := by
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have hcs : L.cscW s ∈ Scs := hI.2.2.1.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hI.2.2.1.1 hI.2.2.2.2 hcs
  have hmaxΩ : maxA (L.cscW s) ∈ Ω := hcq.2.1 _ hcq.2.2.2.2 hcq.2.2.2.1
  obtain ⟨nR, cR, scR, -, -⟩ := lvm_curRd hI gRd
  have hSc : ScAcc R (fun _ => True) (L.cscW s) (Z (L.cscW s)) :=
    ⟨fun b ha hb => scR b hb ha, fun _ _ _ => trivial, trivial⟩
  have rNx : R (regA (L.curW s) layout.reg.NEXT_IP) := by
    obtain ⟨K, hK, e⟩ := regA_eq ht' (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP])
    have hK' : K.val = 368 := by rw [hK]; simp [layout.reg.NEXT_IP]
    rw [e]; exact cR K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine vinv_head_tr ar hI gRd hD1 hD2 hsl hsl8 hvt (fun info _ _ hx0 _ _ _ _ _ eq hsct => ?_) h
  have hact0 : L.actionW s = sched.ACTION_RESUME_CURRENT := sq_true eq
  have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := hI.2.1.resume (hact0.trans resume_val)
  have hAc : L.cscW s ∈ Ac := by
    rw [← hsct]
    exact hI.2.1.sact _ hcT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact0.trans resume_val, rfl⟩))))) hsc0
  have hmx0 : L.rmax s (L.cscW s) ≠ 0#u64 := (hI.2.2.2.2.act _ hcs).1 hAc
  have hdC : ∀ Y : S, (∀ b ∈ Ω, L.mem Y b = L.mem s b) → RdHead (L := L) R Y (L.cscW s) := fun Y ag =>
    hSc.head ((SCq.agree hcq ag).1 (by
      unfold LawfulStore.rmax; rw [ag _ hmaxΩ]; exact hmx0))
  unfold vinvTail
  rw [localvm.syscall_prefix.guard (gS := gS) ar s a ht' rNx hW0
    (nR _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) hW1
    (nR _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) hW2]
  refine tr_bind_same (fun q epre => ?_)
  obtain ⟨s1, a1⟩ := q
  try simp only [uncurry_apply_pair]
  unfold localvm.syscall_prefix at epre
  obtain ⟨nx, -, epre⟩ := bind_eq_ok epre
  try simp only [lift, bind_ok] at epre
  obtain ⟨s0, es0, eu⟩ := bind_eq_ok epre
  obtain ⟨k1, c1, uK, hnode1, agΩ1, -⟩ := set_timer_prefix ar hA hI rfl (cur_thread_ok s) es0 eu
  have e1N : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have ndR1 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s1 (L.cpu s1) o) := fun o h1 h2 => by
    rw [e1N]; exact nR o h1 h2
  have scK1 : ∀ y ∈ T, L.mem s1 (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact uK hy (by simp) (by simp) (fun _ => by simp)
  obtain ⟨rhd, tm1⟩ := lvm_postRd hI gRd k1 c1 hnode1 scK1 agΩ1
  rw [PathObl.sched.cur_time.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])),
    PathObl.sched.consumed.guard (gS := gS) s1 (ndR1 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun now _ => ?_)
  refine tr_bind_same (fun i6 _ => ?_)
  rw [PathObl.sporadic.sufficient.guard (gS := gS) ar s1 a1 (L.cscW s) i6 (hdC s1 agΩ1)]
  refine tr_bind_same (fun b5 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  have gaq := localvm.awaken_quiet.guard (gS := gS) s1 now
    (ndR1 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])) tm1
    (ndR1 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) rhd
    (ndR1 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
  rw [c1] at gaq
  rw [gaq]
  refine tr_bind_same (fun b6 _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h => h)
  have hsl1 : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
    unfold obj.Tcb.slot sbWordA; simp only [lift, bind_ok]
  have rB0 : R (sbWordA (L.curW s)) := by
    rw [sbWordA_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨64#u64, by simp, by simp, by simp, rfl⟩)))))
  have rB8 : R (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by
    rw [sbWordA8_eq]
    exact gRd _ (field_aligned ht' (by simp) (by simp))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨72#u64, by simp, by simp, by simp, rfl⟩)))))
  rw [PathObl.msg.lookup_ipc_buffer.guard (gS := gS) s1 false (L.curW s) hsl1
    (cR _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rB0 rB8]
  refine tr_bind_same (fun buf _ => ?_)
  rw [PathObl.ipc.lookup_extra_caps.guard_zero (gS := gS) s1 _ buf info hx0]
  refine tr_bind_same (fun r _ => ?_)
  rcases r with e | e
  · intro h
    exfalso
    obtain ⟨len, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s2, a2⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨s3, a3⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨s4, a4⟩, -, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    have e := ok_inj_ff h
    simp at e
  · exact id

end main

section own
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : OwnMapV.KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {slot : obj.Slot} {v n : U64} {lk : S → U64 → Prop}
  {m : U64 → U64}
open Fl4Proofs.P2.OwnMapV (rpermV_of_own)
open Fl4Proofs.P2.PathObl (guard mguard StepOK IoDS)

/-- **The VCPU-invocation path's entry facts beyond `VexitEnt`** (module docstring): `slotR` [P], `vtcbR` [J]. -/
structure VinvPEnt (K : OwnMapV.KLayoutV) (st : machine.Store S) [L : LawfulStore st] (lk : S → U64 → Prop)
    (slot : obj.Slot) (v : U64) (s : S) : Prop where
  slotR : VexitRSU K st lk s slot ∧ VexitRSU K st lk s (core.num.U64.wrapping_add slot 8#u64)
  vtcbR : v ≠ 0#u64 → VexitRSU K st lk s (core.num.U64.wrapping_add v vcpu.TCB)

/-- **`hDU`: a declined VCPU state invocation on the user-free guard** (module docstring). -/
theorem vinv_dec_ownU (hA : P0.ArchTotal ar) (hK : OwnMapV.RegionOKV K) {s s' : S} {a a' : A}
    (hE : VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s) (hX : VinvPEnt K st lk slot v s)
    (h : localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (false, s', a')) :
    localvm.handle_vcpu_invocation_local (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) ar s a number slot v =
      ok (false, s', a') := by
  have hI := hE.inv
  have hL := hE.lay
  exact vinv_decG (gS := guard st (VexitRSU K st lk s) (IoDS (st := st) s))
    (R := VexitRSU K st lk s) (W := IoDS (st := st) s) ar hA hI
    (fun w ha hw => ⟨⟨ha, Or.inr (vexit_rd hK hI hL hE.ntw hE.cs hE.aff hE.curAff hE.cscCore hw)⟩,
      vexit_rd_nu hI hL hE.ntw hE.cs hw⟩)
    ⟨⟨hL.domA, Or.inr (rpermV_of_own hE.ksv.1 (rperm_none hL.dom _))⟩, hL.domU⟩
    ⟨⟨hL.dtmA, Or.inr (rpermV_of_own hE.ksv.2 (rperm_none hL.dtm _))⟩, hL.dtmU⟩
    hX.slotR.1 hX.slotR.2 hX.vtcbR (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h

end own

end Fl4Proofs.P2
