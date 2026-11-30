/-
# P2 (localvm, line P2-LVM gen 1): **`vcpu.enter` on a guarded store** (the work of an accepted `SysVMEnter`)

`vcpu.enter` of a thread `t` with bound VCPU `v ≠ 0` reads the thread's IPC-buffer slot and its first three message
registers, writes `v`'s entry state (SVM: `RIP`, `INTERCEPT_EXC`, `EVENT_INJ`; VMX: three VMCS shadow words), then
`VALID` and `PENDING`, reads the bound notification, and (no signal to complete) sets `t`'s state to `RUNNING_VM`.

* `VEW v`: the aligned non-binding words of `v` (rule 7: `lock v`'s);
* `enterBlk` / `enterFin`: the text after the reads, split by definition (`vcpu.enter_eq`: `rfl`);
* `enterBlk_run` / `enterBlk.guard`: the SVM / VMX block writes only `VEW v` words, and runs alike on a store
  answering its reads (`VW R v`, `t`'s `MSG_INFO`) and its writes (`VEW v ⊆ W`) as `st`;
* **`vcpu.enter.frame`**: an accepted entry (bound notification without a signal, `t` schedulable and `RUNNING`)
  ends at `L.wr s3 (stA t) RUNNING_VM`, `s3` differing from the entry only on `VEW v` words, with `PENDING = 0`;
* **`vcpu.enter.guardW`**: and it is the same run on the guarded store, the `STATE` write answered as `st`'s at the
  state where it happens (`gSt`).

No named premises (hypotheses about the guarded store and the entry state only).
-/
import Fl4Proofs.P2.AccessLvmEnterD
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (VW NodeSt bind_guard_congr)

/-- The words `vcpu.enter` writes in the VCPU `v`: its aligned non-binding words. -/
def VEW (v b : U64) : Prop :=
  ∃ o : U64, o.val < 32768 ∧ o.val % 8 = 0 ∧ ¬ OwnMapV.VcpuGate o.val ∧ b = core.num.U64.wrapping_add v o

section defs
variable {S : Type} {A : Type}

/-- `vcpu.enter`'s SVM / VMX block. -/
def enterBlk (m : machine.Store S) (ar : machine.Arch A) (s : S) (a1 : A) (v ip ctl intr i t : U64) :
    Result S :=
  if i = 2#u64
  then
    do
    let i1 ← vcpu.svm.RIP
    let s2 ← vcpu.set m s v i1 ip
    let old ← vcpu.get m s2 v vcpu.svm.INTERCEPT_EXC
    let i2 ← lift (ctl &&& vcpu.SVM_I1_WRITABLE)
    let val ← lift (i2 ||| vcpu.SVM_I1_FORCED)
    let i3 ← lift (old &&& 4294967295#u64)
    let i4 ← val <<< 32#i32
    let i5 ← lift (i3 ||| i4)
    let s3 ← vcpu.set m s2 v vcpu.svm.INTERCEPT_EXC i5
    let b1 ← vcpu.full_reply m s3 t
    let intr1 ←
      if b1
      then
        do
        let i6 ← vcpu.get m s3 v vcpu.svm.EVENT_INJ
        let i7 ← lift (~~~ 4294967295#u64)
        let i8 ← lift (i6 &&& i7)
        let i9 ← lift (intr &&& 4294967295#u64)
        ok (i8 ||| i9)
      else ok intr
    let i6 ← lift (intr1 &&& vcpu.SVM_EVENT)
    vcpu.set m s3 v vcpu.svm.EVENT_INJ i6
  else
    do
    let s2 ← vcpu.write_vmcs m s v vcpu.vmx.GUEST_RIP ip
    let r ←
      vcpu.sanitize_vmcs ar a1
        vcpu.vmx.CONTROL_PRIMARY_PROCESSOR_CONTROLS ctl
    let i1 ← vcpu.PRIMARY_FORCED
    let val ← lift (core.result.Result.unwrap_or r i1)
    let s3 ←
      vcpu.write_vmcs m s2 v
        vcpu.vmx.CONTROL_PRIMARY_PROCESSOR_CONTROLS val
    let i2 ← lift (intr &&& 4294967295#u64)
    vcpu.write_vmcs m s3 v
      vcpu.vmx.CONTROL_ENTRY_INTERRUPTION_INFO i2

/-- `vcpu.enter` after its block. -/
def enterFin (m : machine.Store S) (ar : machine.Arch A) (s1 : S) (a1 : A) (v t : U64) : Result (S × A) := do
  let s2 ← vcpu.set m s1 v vcpu.VALID 0#u64
  let s3 ← vcpu.set m s2 v vcpu.PENDING 0#u64
  let i1 ← obj.Tcb.bound_ntfn m t s3
  if i1 != 0#u64
  then
    let i2 ← obj.Ntfn.state m i1 s3
    if i2 = obj.NTFN_ACTIVE
    then
      let (s4, a2) ←
        notification.complete_signal m ar s3 a1
          i1 t
      let b1 ← vcpu.full_reply m s4 t
      if b1
      then
        let i3 ← obj.Tcb.reg m t s4 layout.reg.BADGE
        let s5 ← vcpu.report m ar s4 a2 t i3
        ok (s5, a2)
      else
        let s5 ←
          obj.Tcb.set_reg m t s4 layout.reg.MSG_INFO 0#u64
        ok (s5, a2)
    else
      let s4 ←
        sched.set_thread_state m s3 t sched.TS_RUNNING_VM
      ok (s4, a1)
  else
    let s4 ←
      sched.set_thread_state m s3 t sched.TS_RUNNING_VM
    ok (s4, a1)

theorem vcpu.enter_eq (m : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (t : U64) :
    vcpu.enter m ar s a t = (do
      let a1 ← ar.vcpu_barrier a
      let v ← vcpu.bound m s t
      if v = 0#u64
      then
        let s1 ← obj.Tcb.set_reg m t s layout.reg.MSG_INFO 0#u64
        ok (s1, a1)
      else
        let b ← msg.lookup_ipc_buffer m s false t
        let ip ← msg.syscall_arg m s t b 0#u64
        let ctl ← msg.syscall_arg m s t b 1#u64
        let intr ← msg.syscall_arg m s t b 2#u64
        let i ← ar.virtualization a1
        let s1 ← enterBlk m ar s a1 v ip ctl intr i t
        enterFin m ar s1 a1 v t) := by
  rfl

end defs

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

theorem vset_ok (Y : S) (v o x : U64) : vcpu.set st Y v o x = ok (L.wr Y (core.num.U64.wrapping_add v o) x) := by
  unfold vcpu.set; simp only [lift, bind_ok, L.write_eq]

theorem vset_guard (Y : S) (v o x : U64) (h : W (core.num.U64.wrapping_add v o)) :
    vcpu.set gS Y v o x = vcpu.set st Y v o x := by
  unfold vcpu.set; simp only [lift, bind_ok]; exact PathObl.gst_write h

theorem wvmcs_ok (Y : S) (v f x : U64) {b : U64} (hb : vcpu.vmcs_addr v f = ok b) :
    vcpu.write_vmcs st Y v f x = ok (L.wr Y b x) := by
  unfold vcpu.write_vmcs; rw [hb]; simp only [bind_ok, L.write_eq]

theorem wvmcs_guard (Y : S) (v f x : U64) {b : U64} (hb : vcpu.vmcs_addr v f = ok b) (h : W b) :
    vcpu.write_vmcs gS Y v f x = vcpu.write_vmcs st Y v f x := by
  unfold vcpu.write_vmcs; rw [hb]; simp only [bind_ok]; exact PathObl.gst_write h

theorem vmcs_vew (v f : U64) {b : U64} (hb : vcpu.vmcs_addr v f = ok b) : VEW v b := by
  have hx := vcpu.vmcs_addr.off v f
  rw [hb, WP.spec_ok] at hx
  obtain ⟨o, ho, h8, rfl⟩ := hx
  exact ⟨o, by omega, h8, by unfold OwnMapV.VcpuGate; omega, rfl⟩

theorem vew_of {v o : U64} (h1 : o.val < 20480 ∨ o.val = 20520 ∨ o.val = 20528) (h8 : o.val % 8 = 0) :
    VEW v (core.num.U64.wrapping_add v o) :=
  ⟨o, by omega, h8, by unfold OwnMapV.VcpuGate; omega, rfl⟩

theorem vmcs_ex (v f : U64) : ∃ b, vcpu.vmcs_addr v f = ok b := by
  obtain ⟨b, e, -⟩ := spec_ex_fd (vcpu.vmcs_addr.off v f)
  exact ⟨b, e⟩

/-- A write of a `VEW v` word keeps a `VEW v` frame. -/
theorem wi_vew {X Y : S} {v b x : U64} (w : WritesIn st X Y (VEW v)) (hb : VEW v b)
    (fA : ∀ b, VEW v b → Aligned b) : WritesIn st X (L.wr Y b x) (VEW v) :=
  (w.trans (writesIn_wr (fA b hb))).mono fun c hc => hc.elim id fun e => e ▸ hb

theorem full_reply.guard (s : S) (t : U64) (h : R (regA t layout.reg.MSG_INFO)) :
    vcpu.full_reply gS s t = vcpu.full_reply st s t := by
  unfold vcpu.full_reply
  rw [PathObl.obj.Tcb.reg.guard t s _ h]

set_option maxHeartbeats 4000000 in
/-- **The block, read back and guarded** (module docstring). -/
theorem enterBlk_run {A : Type} (ar : machine.Arch A) (X : S) (a1 : A) {v ip ctl intr i t : U64} {s1 : S}
    (gV : VW R v) (gVW : ∀ b, VEW v b → W b) (fA : ∀ b, VEW v b → Aligned b)
    (rMi : R (regA t layout.reg.MSG_INFO))
    (h : enterBlk st ar X a1 v ip ctl intr i t = ok s1) :
    enterBlk gS ar X a1 v ip ctl intr i t = ok s1 ∧ WritesIn st X s1 (VEW v) := by
  unfold enterBlk at h ⊢
  by_cases hi : i = 2#u64
  · rw [if_pos hi] at h ⊢
    rw [eq_of_spec_fd vcpu.svm.RIP.spec] at h ⊢
    simp only [bind_ok] at h ⊢
    have v1 : VEW v (core.num.U64.wrapping_add v 1400#u64) := vew_of (by simp) (by simp)
    have v8 : VEW v (core.num.U64.wrapping_add v vcpu.svm.INTERCEPT_EXC) :=
      vew_of (by simp [vcpu.svm.INTERCEPT_EXC]) (by simp [vcpu.svm.INTERCEPT_EXC])
    have v168 : VEW v (core.num.U64.wrapping_add v vcpu.svm.EVENT_INJ) :=
      vew_of (by simp [vcpu.svm.EVENT_INJ]) (by simp [vcpu.svm.EVENT_INJ])
    rw [vset_guard _ _ _ _ (gVW _ v1)]
    rw [vset_ok] at h ⊢
    simp only [bind_ok] at h ⊢
    have w1 := wi_vew (x := ip) (WritesIn.refl (st := st) X _) v1 fA
    rw [Fl4Proofs.P2.vcpu.get.guard _ v _ (gV _ (by simp [vcpu.svm.INTERCEPT_EXC])
      (by simp [vcpu.svm.INTERCEPT_EXC]))]
    obtain ⟨old, eold, h⟩ := bind_eq_ok h
    rw [eold]
    try simp only [lift, bind_ok] at h
    try simp only [lift, bind_ok]
    obtain ⟨i4, ei4, h⟩ := bind_eq_ok h
    rw [ei4]
    try simp only [bind_ok] at h
    try simp only [bind_ok]
    rw [vset_guard _ _ _ _ (gVW _ v8)]
    rw [vset_ok] at h ⊢
    try simp only [bind_ok] at h
    try simp only [bind_ok]
    have w2 := wi_vew (x := (old &&& 4294967295#u64) ||| i4) w1 v8 fA
    rw [full_reply.guard _ _ rMi]
    obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
    rw [eb1]
    try simp only [bind_ok] at h
    try simp only [bind_ok]
    rw [Fl4Proofs.P2.vcpu.get.guard _ v _ (gV _ (by simp [vcpu.svm.EVENT_INJ]) (by simp [vcpu.svm.EVENT_INJ]))]
    obtain ⟨intr1, ei1, h⟩ := bind_eq_ok h
    rw [ei1]
    try simp only [lift, bind_ok] at h
    try simp only [lift, bind_ok]
    rw [vset_guard _ _ _ _ (gVW _ v168)]
    rw [vset_ok] at h ⊢
    have e := ok_inj_ff h
    subst e
    exact ⟨rfl, wi_vew w2 v168 fA⟩
  · rw [if_neg hi] at h ⊢
    obtain ⟨b0, e0⟩ := vmcs_ex v vcpu.vmx.GUEST_RIP
    obtain ⟨b1, e1⟩ := vmcs_ex v vcpu.vmx.CONTROL_PRIMARY_PROCESSOR_CONTROLS
    obtain ⟨b2, e2⟩ := vmcs_ex v vcpu.vmx.CONTROL_ENTRY_INTERRUPTION_INFO
    rw [wvmcs_guard _ _ _ _ e0 (gVW _ (vmcs_vew _ _ e0))]
    rw [wvmcs_ok _ _ _ _ e0] at h ⊢
    try simp only [bind_ok] at h
    try simp only [bind_ok]
    have w1 := wi_vew (x := ip) (WritesIn.refl (st := st) X _) (vmcs_vew _ _ e0) fA
    obtain ⟨r, er, h⟩ := bind_eq_ok h
    rw [er]
    try simp only [bind_ok]
    obtain ⟨i1, ei1, h⟩ := bind_eq_ok h
    rw [ei1]
    try simp only [lift, bind_ok] at h
    try simp only [lift, bind_ok]
    rw [wvmcs_guard _ _ _ _ e1 (gVW _ (vmcs_vew _ _ e1))]
    rw [wvmcs_ok _ _ _ _ e1] at h ⊢
    try simp only [lift, bind_ok] at h
    try simp only [lift, bind_ok]
    have w2 := wi_vew (x := core.result.Result.unwrap_or r i1) w1 (vmcs_vew _ _ e1) fA
    rw [wvmcs_guard _ _ _ _ e2 (gVW _ (vmcs_vew _ _ e2))]
    rw [wvmcs_ok _ _ _ _ e2] at h ⊢
    have e := ok_inj_ff h
    subst e
    exact ⟨rfl, wi_vew w2 (vmcs_vew _ _ e2) fA⟩

set_option maxHeartbeats 4000000 in
/-- **`vcpu.enter` of an entering thread, read back and guarded** (module docstring). -/
theorem vcpu.enter.guardW {A : Type} (ar : machine.Arch A) (X : S) (a : A) {t v n : U64} {Y : S} {a' : A}
    (ht : TcbAddr t) (eb : vcpu.bound st X t = ok v) (hv0 : v ≠ 0#u64)
    (rVc : R (core.num.U64.wrapping_add t 3664#u64))
    (hlb : msg.lookup_ipc_buffer gS X false t = msg.lookup_ipc_buffer st X false t)
    (rRg : ∀ r : U64, r.val < 384 → R (regA t r))
    (gV : VW R v) (gVW : ∀ b, VEW v b → W b)
    (fT : ∀ b, VEW v b → Aligned b ∧ ∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add t K)
    (aMx : Aligned (maxA (L.mem X (scA t)))) (fMs : maxA (L.mem X (scA t)) ≠ stA t)
    (fM : ∀ b, VEW v b → b ≠ maxA (L.mem X (scA t)))
    (rBn : R (core.num.U64.wrapping_add t 3368#u64)) (en : obj.Tcb.bound_ntfn st t X = ok n)
    (hRn : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (aN : n ≠ 0#u64 → Aligned (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (fN : n ≠ 0#u64 → ∀ b, VEW v b → b ≠ core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)
    (hq : n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n X = ok x → x ≠ obj.NTFN_ACTIVE)
    (hsch : sched.is_schedulable st X t = ok true) (hst : L.mem X (stA t) = sched.TS_RUNNING)
    (hn : NodeSt (L := L) R W X) (rS : R (stA t)) (rSc : R (scA t)) (rMx : R (maxA (L.mem X (scA t))))
    (rIq : R (inqA t))
    (gSt : ∀ X', WritesIn st X X' (VEW v) →
      gS.write X' (stA t) sched.TS_RUNNING_VM = st.write X' (stA t) sched.TS_RUNNING_VM)
    (h : vcpu.enter st ar X a t = ok (Y, a')) :
    vcpu.enter gS ar X a t = ok (Y, a') ∧ ∃ s3, WritesIn st X s3 (VEW v) ∧
      L.mem s3 (core.num.U64.wrapping_add v vcpu.PENDING) = 0#u64 ∧ Y = L.wr s3 (stA t) sched.TS_RUNNING_VM := by
  have fA : ∀ b, VEW v b → Aligned b := fun b hb => (fT b hb).1
  have aS : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aC : Aligned (scA t) := field_aligned ht (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned ht (by simp) (by simp)
  have nSC : stA t ≠ scA t := by
    rw [stA_eq]; exact tcb_word_ne ht ht (by simp) (by simp) (fun _ => by simp)
  have nSQ : stA t ≠ inqA t := by
    rw [stA_eq]; exact tcb_word_ne ht ht (by simp) (by simp) (fun _ => by simp)
  rw [vcpu.enter_eq] at h ⊢
  obtain ⟨a1, ea1, h⟩ := bind_eq_ok h
  rw [ea1]
  simp only [bind_ok]
  rw [eb] at h
  rw [vcpu.bound.guardT X t rVc, eb]
  simp only [bind_ok] at h ⊢
  rw [if_neg hv0] at h ⊢
  obtain ⟨b, eb0, h⟩ := bind_eq_ok h
  rw [hlb, eb0]
  simp only [bind_ok]
  have sa : ∀ i : U64, i < msg.N_MSG_REGISTERS → msg.syscall_arg gS X t b i = msg.syscall_arg st X t b i :=
    fun i hi => PathObl.msg.syscall_arg.guard_lt X t b i hi (fun r hr => rRg r (by
      have := msg.msg_register.lt i
      rw [hr, WP.spec_ok] at this
      exact this))
  obtain ⟨ip, eip, h⟩ := bind_eq_ok h
  obtain ⟨ctl, ectl, h⟩ := bind_eq_ok h
  obtain ⟨intr, eintr, h⟩ := bind_eq_ok h
  rw [sa 0#u64 (by rw [PathObl.n_msg_regs]; decide), eip, sa 1#u64 (by rw [PathObl.n_msg_regs]; decide), ectl,
    sa 2#u64 (by rw [PathObl.n_msg_regs]; decide), eintr]
  simp only [bind_ok]
  obtain ⟨i, ei, h⟩ := bind_eq_ok h
  rw [ei]
  simp only [bind_ok]
  obtain ⟨s1, e1, h⟩ := bind_eq_ok h
  obtain ⟨g1, w1⟩ := enterBlk_run (gS := gS) ar X a1 gV gVW fA (rRg _ (by simp [layout.reg.MSG_INFO])) e1
  rw [g1]
  simp only [bind_ok]
  unfold enterFin at h ⊢
  have vV : VEW v (core.num.U64.wrapping_add v vcpu.VALID) :=
    vew_of (by simp [vcpu.VALID]) (by simp [vcpu.VALID])
  have vP : VEW v (core.num.U64.wrapping_add v vcpu.PENDING) :=
    vew_of (by simp [vcpu.PENDING]) (by simp [vcpu.PENDING])
  rw [vset_guard _ _ _ _ (gVW _ vV)]
  rw [vset_ok] at h ⊢
  simp only [bind_ok] at h ⊢
  rw [vset_guard _ _ _ _ (gVW _ vP)]
  rw [vset_ok] at h ⊢
  simp only [bind_ok] at h ⊢
  have w3 := wi_vew (x := 0#u64) (wi_vew (x := 0#u64) w1 vV fA) vP fA
  have p3 : L.mem (L.wr (L.wr s1 (core.num.U64.wrapping_add v vcpu.VALID) 0#u64)
      (core.num.U64.wrapping_add v vcpu.PENDING) 0#u64) (core.num.U64.wrapping_add v vcpu.PENDING) = 0#u64 := by
    rw [L.mem_wr _ _ _ _ (fA _ vP) (fA _ vP), if_pos rfl]
  generalize L.wr (L.wr s1 (core.num.U64.wrapping_add v vcpu.VALID) 0#u64)
    (core.num.U64.wrapping_add v vcpu.PENDING) 0#u64 = s3 at h p3 w3 ⊢
  have tK : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s3 (core.num.U64.wrapping_add t K) = L.mem X (core.num.U64.wrapping_add t K) :=
    fun K hK h8 => w3.mem_eq (field_aligned ht hK h8) (fun hb => (fT _ hb).2 K hK rfl)
  have en3 : obj.Tcb.bound_ntfn st t s3 = ok n := by
    rw [bound_ntfn_congr (by unfold boundA; exact tK _ (by simp) (by simp))]; exact en
  rw [PathObl.obj.Tcb.bound_ntfn.guard _ s3 rBn, en3]
  rw [en3] at h
  simp only [bind_ok] at h ⊢
  -- `set_thread_state t RUNNING_VM` at `s3`: guarded, and only the `STATE` write
  have eSc : L.mem (L.wr s3 (stA t) sched.TS_RUNNING_VM) (scA t) = L.mem X (scA t) := by
    rw [mem_wr_ne' aS aC nSC, scA_eq]; exact tK _ (by simp) (by simp)
  have hset : sched.set_thread_state gS s3 t sched.TS_RUNNING_VM =
      sched.set_thread_state st s3 t sched.TS_RUNNING_VM :=
    set_thread_state.gw s3 t _ (NodeSt.of_wi hn w3) (gSt s3 w3) rS rSc (by rw [eSc]; exact rMx) rIq
  have hreal : sched.set_thread_state st s3 t sched.TS_RUNNING_VM =
      ok (L.wr s3 (stA t) sched.TS_RUNNING_VM) := by
    unfold sched.set_thread_state
    rw [PathObl.set_state_ok']
    simp only [bind_ok]
    apply schedule_tcb_sch
    have eS : L.mem (L.wr s3 (stA t) sched.TS_RUNNING_VM) (stA t) = sched.TS_RUNNING_VM := by
      rw [L.mem_wr _ _ _ _ aS aS, if_pos rfl]
    have eQ : L.mem (L.wr s3 (stA t) sched.TS_RUNNING_VM) (inqA t) = L.mem X (inqA t) := by
      rw [mem_wr_ne' aS aQ nSQ]; exact tK _ (by simp) (by simp)
    rw [is_schedulable_rel (s := X) ⟨fun _ => Or.inl hst, fun _ => Or.inr (Or.inr eS)⟩ eSc
      (fun _ => by
        unfold LawfulStore.rmax
        rw [mem_wr_ne' aS aMx (Ne.symm fMs)]
        exact w3.mem_eq aMx (fun hb => fM _ hb rfl)) (by rw [eQ])]
    exact hsch
  have fin : (do let s4 ← sched.set_thread_state st s3 t sched.TS_RUNNING_VM; ok (s4, a1)) =
      ok (Y, a') → (do let s4 ← sched.set_thread_state gS s3 t sched.TS_RUNNING_VM; ok (s4, a1)) = ok (Y, a') ∧
        ∃ s3', WritesIn st X s3' (VEW v) ∧ L.mem s3' (core.num.U64.wrapping_add v vcpu.PENDING) = 0#u64 ∧
          Y = L.wr s3' (stA t) sched.TS_RUNNING_VM := by
    intro hh
    rw [hset]
    rw [hreal] at hh ⊢
    simp only [bind_ok] at hh ⊢
    refine ⟨hh, s3, w3, p3, ?_⟩
    have e := ok_inj_ff hh
    simp only [Prod.mk.injEq] at e
    exact e.1.symm
  by_cases h0 : n = 0#u64
  · subst h0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact fin h
  · have hb : (n != 0#u64) = true := bne_iff_ne.mpr h0
    rw [if_pos hb] at h ⊢
    rw [PathObl.obj.Ntfn.state.guard _ s3 (hRn h0)]
    obtain ⟨x, ex, -⟩ := spec_ex_fd (obj.Ntfn.state.spec (L := L) s3 n)
    have ex' : obj.Ntfn.state st n X = ok x := by
      rw [← ntfn_state_congr (w3.mem_eq (aN h0) (fun hb => fN h0 _ hb rfl))]; exact ex
    rw [ex] at h ⊢
    simp only [bind_ok] at h ⊢
    rw [if_neg (hq h0 x ex')] at h ⊢
    exact fin h

end

end Fl4Proofs.P2
