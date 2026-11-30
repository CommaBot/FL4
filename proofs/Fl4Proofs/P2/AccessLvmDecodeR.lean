/-
# P2 (localvm, line P2-LVM gen 3): **`vcpu.decode` at a VCPU state label on a guarded store**

At the state `X` after `syscall_prefix` (the invoker `L.curW X` of this core, its VCPU `v` bound to it), `vcpu.decode`
at each label of `localvm.is_vcpu_state_label` is the same on a store `gS` answering the reads `R` and the writes `W`
as `st` (`PathObl.GRd` / `GWr`), given `DecH`:

* `DecH`: the invoker's registers, `AFFINITY`, IPC-buffer lookup words and this core's `CUR_THREAD` word read; its
  registers and the VCPU's non-binding words (`VEW v`) written; every aligned VCPU word read (`VW R v`); for
  `X86VCPUWriteRegisters` the IPC-buffer words `buf + 8(i+1)`, `4 ≤ i < 15`, read (`bufR`, the one premise only that
  arm uses); for `X86VCPUReadVMCB` the receive buffer's words written; and `set_thread_state` of the invoker to
  `RUNNING` / `RESTART` the same at every state reached from `X` writing only `D` (`hST`), `D` holding the VCPU's and
  the invoker's register words;
* `vdec_guard`: the common prefix; `decWR_guard` … `decWMSR_guard`: the arms (`P2/AccessLvmDecode.lean`);
* **`vcpu.decode.guardS`**: `vcpu.decode gS … lbl … = vcpu.decode st … lbl …` for the eight state labels.
* gen 6: `DecH` is `DecH0` (every field but `bufR`) plus `bufR`; `vcpu.decode.guard0` (the arms but
  `X86VCPUWriteRegisters`' given), **`vcpu.decode.guardN`** (on `DecH0`, for every state label but
  `X86VCPUWriteRegisters` with `length ≥ 15`: the case of a user-free read set, `P2/LvmInvOnce.lean`).

No named premises (hypotheses about the guarded store and the state only).
-/
import Fl4Proofs.P2.AccessLvmDecodeG
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.PathObl (Regs BufW bind_guard_congr)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
variable {A : Type} (ar : machine.Arch A)

/-- **The hypotheses of the guarded decode** (module docstring). -/
structure DecH0 (gS st : machine.Store S) [L : LawfulStore st] (R W : U64 → Prop) (X : S) (v buf : U64)
    (D : U64 → Prop) : Prop where
  ht : TcbAddr (L.curW X)
  hc : R (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD)
  rT : R (core.num.U64.wrapping_add v vcpu.TCB)
  et : L.mem X (core.num.U64.wrapping_add v vcpu.TCB) = L.curW X
  rA : R (affA (L.curW X))
  hy : L.mem X (affA (L.curW X)) = L.cpu X
  rRg : Regs R (L.curW X)
  wRg : Regs W (L.curW X)
  gV : PathObl.VW R v
  gVW : ∀ b, VEW v b → W b
  aV : ∀ b, VEW v b → Aligned b
  rI : R (core.num.U64.wrapping_add (L.curW X) 3512#u64)
  rB0 : R (sbWordA (L.curW X))
  rB8 : R (core.num.U64.wrapping_add (sbWordA (L.curW X)) 8#u64)
  dV : ∀ b, VEW v b → D b
  dR : ∀ b, RegW (L.curW X) b → D b
  cur : ∀ Y, WritesIn st X Y D → L.curW Y = L.curW X
  hST : ∀ Y x, WritesIn st X Y D → (x = sched.TS_RUNNING ∨ x = sched.TS_RESTART) →
    sched.set_thread_state gS Y (L.curW X) x = sched.set_thread_state st Y (L.curW X) x

/-- `DecH0` with `X86VCPUWriteRegisters`' buffer words read (`bufR`, the one field only that arm uses). -/
structure DecH (gS st : machine.Store S) [L : LawfulStore st] (R W : U64 → Prop) (X : S) (v buf : U64)
    (D : U64 → Prop) : Prop extends DecH0 gS st R W X v buf D where
  bufW : ∀ b, msg.lookup_ipc_buffer st X true (L.curW X) = ok b → BufW (fun w => W w ∧ D w ∧ Aligned w) b
  bufR : ∀ j : U64, 4 ≤ j.val → j.val < 15 → buf ≠ 0#u64 →
    R (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64))

variable {X : S} {v buf : U64} {D : U64 → Prop}

theorem tcb_slot_buf (t : U64) : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by
  unfold obj.Tcb.slot sbWordA; simp only [lift, bind_ok]

/-- A `VEW` write keeps a `D` frame. -/
theorem DecH0.wi_v (H : DecH0 gS st R W X v buf D) {Y : S} {b x : U64} (w : WritesIn st X Y D) (hb : VEW v b) :
    WritesIn st X (L.wr Y b x) D :=
  (w.trans (writesIn_wr (H.aV b hb))).mono fun c hc => hc.elim id fun e => e ▸ H.dV b hb

/-- **The reply at a state of the frame, guarded.** -/
theorem DecH0.reply (H : DecH0 gS st R W X v buf D) {Y : S} (w : WritesIn st X Y D) (call : Bool) (val : U64) :
    vcpu.reply gS Y call val = vcpu.reply st Y call val := by
  have ec := H.cur Y w
  have eN : L.nodeAt Y (L.cpu Y) layout.node.CUR_THREAD = L.nodeAt X (L.cpu X) layout.node.CUR_THREAD := by
    rw [w.2.1, nodeAt_of_ksb w.1]
  refine vcpu.reply.guard Y call val (sl := sbWordA (L.curW Y)) (by rw [ec]; exact H.ht) (by rw [eN]; exact H.hc)
    (tcb_slot_buf _) (by rw [ec]; exact H.rI) (by rw [ec]; exact H.rB0) (by rw [ec]; exact H.rB8)
    (by rw [ec]; exact H.wRg) (fun Z wz => ?_)
  rw [ec]
  refine H.hST Z _ ((w.trans wz).mono fun b hb => hb.elim id fun h => H.dR b (by rw [← ec]; exact h)) (Or.inl rfl)

/-- `X86VCPUWriteRegisters`' loop writes only `REGS` words of `v`. -/
theorem vcpu.decode_loop0.wi (aV : ∀ b, VEW v b → Aligned b) {X0 : S} (ct i : U64) :
    vcpu.decode_loop0 st X0 v buf ct i ⦃ Y => WritesIn st X0 Y (VEW v) ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vcpu.decode_loop0
  apply loop.spec_decr_nat (measure := fun y => 15 - y.2.val) (inv := fun y => WritesIn st X0 y.1 (VEW v))
  · rintro ⟨s1, j⟩ h1
    simp only at h1
    try dsimp only
    unfold vcpu.decode_loop0.body
    try dsimp only
    split
    · rename_i hj
      have hj' : j.val < 15 := by scalar_tac
      refine WP.spec_bind (P0.msg.syscall_arg.p0 _ _ _ _ _ hS) fun val _ => ?_
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [vset_ok]
      simp only [bind_ok]
      step as ⟨j2, hj2⟩
      have hb : VEW v (core.num.U64.wrapping_add v i2) :=
        ⟨i2, by simp [vcpu.REGS] at hi2; omega, by simp [vcpu.REGS] at hi2; omega,
          by unfold OwnMapV.VcpuGate; simp [vcpu.REGS] at hi2; omega, rfl⟩
      exact ⟨wi_vew h1 hb aV, by omega⟩
    · exact (WP.spec_ok _).2 h1
  · exact WritesIn.refl X0 _

/-- `vdec` after the stall. -/
def vdecB {Z : Type} (m : machine.Store S) (s1 : S) (a1 : A) (length v buf : Std.U64)
    (k : S → A → obj.Tcb → Std.U64 → Std.U64 → Std.U64 → Result Z) : Result Z := do
  let ct ← sched.cur_thread m s1
  let i ← ar.virtualization a1
  let f ← if length > 0#u64 then msg.syscall_arg m s1 ct buf 0#u64 else ok 0#u64
  let value ← if length > 1#u64 then msg.syscall_arg m s1 ct buf 1#u64 else ok 0#u64
  k s1 a1 ct i f value

theorem vdec_split {Z : Type} (m : machine.Store S) (s : S) (a : A) (length v buf : Std.U64)
    (k : S → A → obj.Tcb → Std.U64 → Std.U64 → Std.U64 → Result Z) :
    vdec m ar s a length v buf k = Std.bind (vcpu.stall m ar s a v) (fun p => vdecB ar m p.1 p.2 length v buf k) :=
  rfl

/-- **The common prefix, guarded**, the continuations alike at the run's values (`hk` also gets that the run on `st`
is the continuation's). -/
theorem vdec_guardP (H : DecH0 gS st R W X v buf D) {Z : Type} (a : A) (length : U64)
    {kg ks : S → A → obj.Tcb → U64 → U64 → U64 → Result Z}
    (hk : ∀ a1 i f value, vdec st ar X a length v buf ks = ks X a1 (L.curW X) i f value →
      kg X a1 (L.curW X) i f value = ks X a1 (L.curW X) i f value) :
    vdec gS ar X a length v buf kg = vdec st ar X a length v buf ks := by
  rw [vdec_split, vdec_split, vcpu.stall.guardC ar X a v H.rT H.et H.rA H.hy]
  refine bind_guard_congr rfl fun p hp => ?_
  rw [vcpu.stall_cur ar X a v H.et H.hy] at hp
  obtain ⟨a1, ha1, hp⟩ := bind_eq_ok hp
  cases ok_inj_ff hp
  unfold vdecB
  rw [PathObl.sched.cur_thread.guard X H.hc, cur_thread_ok]
  simp only [bind_ok]
  refine bind_guard_congr rfl fun i hi => ?_
  have sa : ∀ j : U64, j.val < 4 → msg.syscall_arg gS X (L.curW X) buf j = msg.syscall_arg st X (L.curW X) buf j :=
    fun j hj => PathObl.msg.syscall_arg.guard_lt X _ buf j (by rw [PathObl.n_msg_regs]; scalar_tac)
      (fun r hr => H.rRg r (by
        have := msg.msg_register.lt j
        rw [hr, WP.spec_ok] at this
        exact this))
  rw [sa 0#u64 (by simp), sa 1#u64 (by simp)]
  refine bind_guard_congr rfl fun f hf => ?_
  refine bind_guard_congr rfl fun value hv => ?_
  refine hk a1 i f value ?_
  rw [vdec_split, vcpu.stall_cur ar X a v H.et H.hy, ha1]
  simp only [bind_ok]
  unfold vdecB
  rw [cur_thread_ok]
  simp only [bind_ok]
  rw [hi]
  simp only [bind_ok]
  rw [hf]
  simp only [bind_ok]
  rw [hv]
  simp only [bind_ok]

/-- **The common prefix, guarded** (module docstring). -/
theorem vdec_guard (H : DecH0 gS st R W X v buf D) {Z : Type} (a : A) (length : U64)
    {kg ks : S → A → obj.Tcb → U64 → U64 → U64 → Result Z}
    (hk : ∀ a1 i f value, kg X a1 (L.curW X) i f value = ks X a1 (L.curW X) i f value) :
    vdec gS ar X a length v buf kg = vdec st ar X a length v buf ks :=
  vdec_guardP ar H a length fun a1 i f value _ => hk a1 i f value

/-- **`X86VCPUWriteRegisters`, guarded.** -/
theorem decWR_guard0 (H : DecH0 gS st R W X v buf D)
    (bufR : ∀ j : U64, 4 ≤ j.val → j.val < 15 → buf ≠ 0#u64 →
      R (core.num.U64.wrapping_add buf (core.num.U64.wrapping_mul (core.num.U64.wrapping_add j 1#u64) 8#u64)))
    (a1 : A) (i length : U64) :
    decWR gS X a1 (L.curW X) i length v buf = decWR st X a1 (L.curW X) i length v buf := by
  unfold decWR
  split
  · rfl
  rw [vcpu.decode_loop0.guard X v buf _ 0#u64 H.rRg bufR (fun o h1 h2 h3 =>
    H.gVW _ ⟨o, by omega, h3, by unfold OwnMapV.VcpuGate; omega, rfl⟩)]
  refine bind_guard_congr rfl fun s2 hs2 => ?_
  have w2 : WritesIn st X s2 D := by
    have := vcpu.decode_loop0.wi (st := st) (buf := buf) H.aV (X0 := X) (L.curW X) 0#u64
    rw [hs2, WP.spec_ok] at this
    exact this.mono H.dV
  have vR : VEW v (core.num.U64.wrapping_add v 1528#u64) := vew_c v (by simp) (by simp) (by simp)
  have eRAX : vcpu.svm.RAX = ok 1528#u64 := eq_of_spec_fd vcpu.svm.RAX.spec
  refine bind_guard_congr ?_ fun s3 hs3 => ?_
  · split
    · rw [vcpu.get.guard s2 v _ (H.gV _ (by simp [vcpu.REGS]) (by simp [vcpu.REGS])), eRAX]
      refine bind_guard_congr rfl fun val _ => ?_
      simp only [bind_ok]
      exact vset_guard _ _ _ _ (H.gVW _ vR)
    · rfl
  · have w3 : WritesIn st X s3 D := by
      split at hs3
      · rw [eRAX] at hs3
        obtain ⟨val, -, hs3⟩ := bind_eq_ok hs3
        simp only [bind_ok, vset_ok] at hs3
        cases ok_inj_ff hs3
        exact H.wi_v w2 vR
      · cases ok_inj_ff hs3; exact w2
    rw [H.hST s3 _ w3 (Or.inr rfl)]

/-- **`X86VCPUWriteRegisters`, guarded** (`decWR_guard0` at `DecH`'s `bufR`). -/
theorem decWR_guard (H : DecH gS st R W X v buf D) (a1 : A) (i length : U64) :
    decWR gS X a1 (L.curW X) i length v buf = decWR st X a1 (L.curW X) i length v buf :=
  decWR_guard0 H.toDecH0 H.bufR a1 i length

/-- **`X86VCPUFlushTLB`, guarded.** -/
theorem decFL_guard (H : DecH0 gS st R W X v buf D) (a1 : A) :
    decFL gS X a1 (L.curW X) v = decFL st X a1 (L.curW X) v := by
  unfold decFL
  have vS : VEW v (core.num.U64.wrapping_add v vcpu.SVM_CPU) :=
    vew_c v (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU])
  rw [vset_guard _ _ _ _ (H.gVW _ vS), vset_ok]
  simp only [bind_ok]
  rw [H.hST _ _ (H.wi_v (WritesIn.refl X D) vS) (Or.inr rfl)]

/-- **`X86VCPUReadVMCS`, guarded.** -/
theorem decRVMCS_guard (H : DecH0 gS st R W X v buf D) (a1 : A) (i f length : U64) (call : Bool) :
    decRVMCS gS ar X a1 i f length v call = decRVMCS st ar X a1 i f length v call := by
  unfold decRVMCS
  split
  · rfl
  split
  · rfl
  refine bind_guard_congr rfl fun s2 _ => ?_
  refine bind_guard_congr rfl fun b _ => ?_
  split
  · refine bind_guard_congr rfl fun a2 _ => ?_
    refine bind_guard_congr rfl fun sup _ => ?_
    refine bind_guard_congr ?_ fun val _ => ?_
    · split
      · obtain ⟨b0, e0⟩ := vmcs_ex v f
        obtain ⟨o, ho, h8, -, eo⟩ := vmcs_vew v f e0
        exact vcpu.read_vmcs.guard X v f e0 (by rw [eo]; exact H.gV o ho h8)
      · rfl
    · rw [H.reply (WritesIn.refl X D)]
  · rfl

/-- Two runs alike with a frame, on both arms of an `if`. -/
theorem qite {Y : S} {c : Prop} [Decidable c] {g1 s1 g2 s2 : Result S}
    (h1 : g1 = s1 ∧ ∀ Z, s1 = ok Z → WritesIn st Y Z D) (h2 : g2 = s2 ∧ ∀ Z, s2 = ok Z → WritesIn st Y Z D) :
    (if c then g1 else g2) = (if c then s1 else s2) ∧
      ∀ Z, (if c then s1 else s2) = ok Z → WritesIn st Y Z D := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact h1
  · simp only [hc, ite_false]; exact h2

set_option maxHeartbeats 4000000 in
/-- `X86VCPUWriteVMCS`' flush test, guarded, and its frame. -/
theorem vmcsFlush_guard (H : DecH0 gS st R W X v buf D) {Y : S} (w : WritesIn st X Y D) (f : U64) :
    vmcsFlush gS Y v f = vmcsFlush st Y v f ∧ ∀ Z, vmcsFlush st Y v f = ok Z → WritesIn st X Z D := by
  have vS : VEW v (core.num.U64.wrapping_add v vcpu.SVM_CPU) :=
    vew_c v (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU])
  have hv : vcpu.set gS Y v vcpu.SVM_CPU 0#u64 = vcpu.set st Y v vcpu.SVM_CPU 0#u64 ∧
      ∀ Z, vcpu.set st Y v vcpu.SVM_CPU 0#u64 = ok Z → WritesIn st X Z D :=
    ⟨vset_guard _ _ _ _ (H.gVW _ vS), fun Z hZ => by rw [vset_ok] at hZ; cases ok_inj_ff hZ; exact H.wi_v w vS⟩
  have hk : (ok Y : Result S) = ok Y ∧ ∀ Z, (ok Y : Result S) = ok Z → WritesIn st X Z D :=
    ⟨rfl, fun Z hZ => by cases ok_inj_ff hZ; exact w⟩
  unfold vmcsFlush
  exact qite hv (qite hv (qite hv (qite hv (qite hv (qite hv (qite hv (qite hv (qite hv (qite hv hk)))))))))

/-- **`X86VCPUWriteVMCS`, guarded.** -/
theorem decWVMCS_guard (H : DecH0 gS st R W X v buf D) (a1 : A) (i f value length : U64) (call : Bool) :
    decWVMCS gS ar X a1 i f value length v call = decWVMCS st ar X a1 i f value length v call := by
  unfold decWVMCS
  split
  · rfl
  split
  · rfl
  refine bind_guard_congr rfl fun r _ => ?_
  refine bind_guard_congr rfl fun cf _ => ?_
  rcases cf with val | res
  · try simp only []
    refine bind_guard_congr rfl fun a2 _ => ?_
    obtain ⟨b0, e0⟩ := vmcs_ex v f
    rw [wvmcs_guard _ _ _ _ e0 (H.gVW _ (vmcs_vew _ _ e0)), wvmcs_ok _ _ _ _ e0]
    simp only [bind_ok]
    have w1 := H.wi_v (x := val) (WritesIn.refl X D) (vmcs_vew _ _ e0)
    obtain ⟨g1, f1⟩ := vmcsFlush_guard H w1 f
    rw [g1]
    refine bind_guard_congr rfl fun s3 hs3 => ?_
    rw [H.reply (f1 s3 hs3)]
  · rfl

/-- **`X86VCPUReadMSR`, guarded.** -/
theorem decRMSR_guard (H : DecH0 gS st R W X v buf D) (a1 : A) (i f length : U64) (call : Bool) :
    decRMSR gS ar X a1 i f length v call = decRMSR st ar X a1 i f length v call := by
  unfold decRMSR
  split
  · rfl
  split
  · split
    · rw [H.reply (WritesIn.refl X D)]
    · refine bind_guard_congr rfl fun i2 _ => ?_
      rw [H.reply (WritesIn.refl X D)]
  · refine bind_guard_congr rfl fun o ho => ?_
    rcases o with _ | x
    · rfl
    · obtain ⟨k, hk, h8, -, ek⟩ := vcpu.msr_addr.vew ho
      simp only []
      rw [PathObl.gst_read (by rw [ek]; exact H.gV k hk h8)]
      refine bind_guard_congr rfl fun i2 _ => ?_
      rw [H.reply (WritesIn.refl X D)]

/-- `X86VCPUWriteMSR`'s write and read-back, guarded. -/
theorem msrW_guard (H : DecH0 gS st R W X v buf D) (a1 : A) {x : U64} (hx : VEW v x) (value : U64)
    (call : Bool) : msrW gS X a1 x value call = msrW st X a1 x value call := by
  unfold msrW
  rw [PathObl.gst_write (H.gVW x hx), L.write_eq]
  simp only [bind_ok]
  have w1 := H.wi_v (x := value) (WritesIn.refl X D) hx
  obtain ⟨k, hk, h8, -, ek⟩ := hx
  rw [PathObl.gst_read (by rw [ek]; exact H.gV k hk h8)]
  refine bind_guard_congr rfl fun i3 _ => ?_
  rw [H.reply w1]

/-- **`X86VCPUWriteMSR`, guarded.** -/
theorem decWMSR_guard (H : DecH0 gS st R W X v buf D) (a1 : A) (i f value length : U64) (call : Bool) :
    decWMSR gS ar X a1 i f value length v call = decWMSR st ar X a1 i f value length v call := by
  unfold decWMSR
  split
  · rfl
  refine bind_guard_congr rfl fun o ho => ?_
  rcases o with _ | x
  · rfl
  have hx := vcpu.msr_addr.vew ho
  have hT : ∀ (f : U64), msrT gS X a1 x f value call = msrT st X a1 x f value call := fun f => by
    unfold msrT
    repeat' split
    all_goals first | rfl | exact msrW_guard H a1 hx value call
  have hX : ∀ (f : U64), msrX gS ar X a1 x f value call = msrX st ar X a1 x f value call := fun f => by
    unfold msrX
    split
    · refine bind_guard_congr rfl fun i3 _ => ?_
      refine bind_guard_congr rfl fun b1 _ => ?_
      split
      · exact hT f
      · rfl
    · exact hT f
  have hC : ∀ (f : U64), msrC gS ar X a1 x f value call = msrC st ar X a1 x f value call := fun f => by
    unfold msrC
    refine bind_guard_congr rfl fun i2 _ => ?_
    refine bind_guard_congr rfl fun b _ => ?_
    split
    · exact hX f
    · rfl
  simp only []
  repeat' split
  all_goals first | exact hC f | exact hX f

/-- `f &&& 7 = 0`: `f` is a multiple of 8. -/
theorem and7_zero' {f : U64} (h : f.val &&& 7 = 0) : f.val % 8 = 0 := by
  have e7 : (7 : Nat) = 2 ^ 3 - 1 := by rfl
  rw [e7, Nat.and_two_pow_sub_one_eq_mod] at h
  simpa using h

theorem and7_zero {f : U64} (h : (f &&& 7#u64) = 0#u64) : f.val % 8 = 0 :=
  and7_zero' (by have e := congrArg UScalar.val h; simpa using e)

/-- `msg.set_mr`'s write is a register of the invoker or a receive-buffer word. -/
theorem DecH0.set_mr_wi (H : DecH0 gS st R W X v buf D) {Y : S} (w : WritesIn st X Y D) {b j val : U64}
    (hbD : BufW (fun w => W w ∧ D w ∧ Aligned w) b) (hj : j.val < 127) :
    msg.set_mr st Y (L.curW X) b j val ⦃ r => WritesIn st X r.2 D ⦄ := by
  unfold msg.set_mr
  split
  · refine WP.spec_bind (msg.msg_register.lt _) fun rg hrg => ?_
    rw [PathObl.set_reg_ok']
    simp only [bind_ok, lift]
    exact (WP.spec_ok _).2 ((w.trans (wi_reg H.ht hrg)).mono fun c hc => hc.elim id (H.dR c))
  · split
    · rename_i hb0
      have hb0' : b ≠ 0#u64 := by simpa using hb0
      have hix : (core.num.U64.wrapping_add j 1#u64).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      obtain ⟨-, hD, ha⟩ := hbD hb0' _ hix
      simp only [lift, bind_ok]
      unfold msg.buf_set
      simp only [lift, bind_ok, L.write_eq]
      exact (WP.spec_ok _).2 ((w.trans (writesIn_wr ha)).mono fun c hc => hc.elim id fun e => e ▸ hD)
    · exact (WP.spec_ok _).2 w

theorem off_val {f j : U64} (hf : f.val < 1768) (hj : j.val ≤ 64) :
    (core.num.U64.wrapping_add f (core.num.U64.wrapping_mul j 8#u64)).val = f.val + 8 * j.val := by
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega

set_option maxHeartbeats 4000000 in
/-- **`X86VCPUReadVMCB`'s loop, guarded.** -/
theorem vcpu.decode_loop1.guard (H : DecH0 gS st R W X v buf D) {f value b : U64} (hf8 : f.val % 8 = 0)
    (hfE : f.val < 1768) (hv : value.val ≤ 64) (hbw : BufW W b) (Y : S) (i n : U64) (hi : i.val ≤ value.val) :
    vcpu.decode_loop1 gS Y v (L.curW X) f value b i n = vcpu.decode_loop1 st Y v (L.curW X) f value b i n := by
  unfold vcpu.decode_loop1
  refine PathObl.loop_guard_congr (fun y => y.2.1.val ≤ value.val) (fun y => value.val - y.2.1.val) ?_ (Y, i, n) hi
  rintro ⟨s1, j, m⟩ hj0
  simp only at hj0
  try dsimp only
  unfold vcpu.decode_loop1.body
  try dsimp only
  by_cases hj : j < value
  swap
  · rw [if_neg hj, if_neg hj]
    exact ⟨rfl, fun y hy => by have := ok_inj_ff hy; cases this⟩
  have hj' : j.val < value.val := by scalar_tac
  rw [if_pos hj, if_pos hj]
  simp only [lift, bind_ok]
  have hoff := off_val (j := j) hfE (by omega)
  refine ⟨?_, ?_⟩
  · refine bind_guard_congr rfl fun hid _ => ?_
    refine bind_guard_congr ?_ fun val _ => ?_
    · split
      · rfl
      · refine bind_guard_congr rfl fun i2 _ => ?_
        split
        · exact vcpu.get.guard _ v _ (H.gV _ (by simp [vcpu.REGS]) (by simp [vcpu.REGS]))
        · exact vcpu.get.guard _ v _ (H.gV _ (by rw [hoff]; omega) (by rw [hoff]; omega))
    · rw [PathObl.msg.set_mr.guard s1 (L.curW X) b j val (by omega) H.wRg hbw]
  · intro y hy
    obtain ⟨hid, -, hy⟩ := bind_eq_ok hy
    obtain ⟨val, -, hy⟩ := bind_eq_ok hy
    obtain ⟨⟨n1, s2⟩, -, hy⟩ := bind_eq_ok hy
    obtain ⟨j2, hj2, hy⟩ := bind_eq_ok hy
    cases ok_inj_ff hy
    have e3 : j2.val = j.val + 1 := by have := PathObl.lv_addv hj2 (by scalar_tac); simpa using this
    exact ⟨by simp only; omega, by simp only; omega⟩

set_option maxHeartbeats 4000000 in
/-- `X86VCPUReadVMCB`'s loop writes only `D` words. -/
theorem vcpu.decode_loop1.wi (H : DecH0 gS st R W X v buf D) {f value b : U64} (hv : value.val ≤ 64)
    (hbD : BufW (fun w => W w ∧ D w ∧ Aligned w) b) {Y : S} (w : WritesIn st X Y D) (i n : U64) :
    vcpu.decode_loop1 st Y v (L.curW X) f value b i n ⦃ r => WritesIn st X r.1 D ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vcpu.decode_loop1
  apply loop.spec_decr_nat (measure := fun y => 64 - y.2.1.val) (inv := fun y => WritesIn st X y.1 D)
  · rintro ⟨s1, j, m⟩ h1
    simp only at h1
    try dsimp only
    unfold vcpu.decode_loop1.body
    try dsimp only
    split
    swap
    · exact (WP.spec_ok _).2 h1
    rename_i hj
    have hj' : j.val < 64 := by
      have : j.val < value.val := by simpa using hj
      omega
    simp only [lift, bind_ok]
    refine WP.spec_bind (P0.vcpu.vmcb_hidden.p0 _) fun hid _ => ?_
    refine WP.spec_bind (Pₘ := fun _ => True) (by
      split
      · exact (WP.spec_ok _).2 trivial
      · refine WP.spec_bind (vcpu.svm.RAX.spec) fun _ _ => ?_
        split
        · exact vcpu.get.any _ _ _
        · exact vcpu.get.any _ _ _) fun val _ => ?_
    refine WP.spec_bind (H.set_mr_wi (val := val) h1 hbD (by omega)) ?_
    rintro ⟨_, s2⟩ h2
    try simp only [uncurry_apply_pair]
    step as ⟨j2, hj2⟩
    exact ⟨h2, by first | omega | (dsimp only; omega)⟩
  · exact w

set_option maxHeartbeats 4000000 in
/-- **`X86VCPUReadVMCB`, guarded.** -/
theorem decRVMCB_guard0 (H : DecH0 gS st R W X v buf D)
    (bufW : ∀ b, msg.lookup_ipc_buffer st X true (L.curW X) = ok b → BufW (fun w => W w ∧ D w ∧ Aligned w) b)
    (a1 : A) (i f value length : U64) (call : Bool) :
    decRVMCB gS X a1 (L.curW X) i f value length v call = decRVMCB st X a1 (L.curW X) i f value length v call := by
  unfold decRVMCB
  split
  · split
    · rfl
    simp only [lift, bind_ok]
    split
    · rfl
    rename_i h7
    have hf8 : f.val % 8 = 0 := and7_zero' (by simpa using h7)
    rw [eq_of_spec_fd vcpu.svm.END.spec]
    simp only [bind_ok]
    split
    · rfl
    rename_i hE
    have hfE : f.val < 1768 := by
      have : ¬ (1768 : Nat) ≤ f.val := fun h => hE (by scalar_tac)
      omega
    split
    · rfl
    split
    · rfl
    rename_i h64
    have hv : value.val ≤ 64 := by
      have : ¬ (64 : Nat) < value.val := fun h => h64 (by scalar_tac)
      omega
    refine bind_guard_congr rfl fun i3 _ => ?_
    refine bind_guard_congr rfl fun i4 _ => ?_
    split
    · rfl
    split
    · rw [PathObl.msg.lookup_ipc_buffer.guard X true _ (tcb_slot_buf _) H.rI H.rB0 H.rB8]
      refine bind_guard_congr rfl fun b hb => ?_
      have hbw := bufW b hb
      rw [vcpu.decode_loop1.guard H hf8 hfE hv (fun h0 k hk => (hbw h0 k hk).1) X 0#u64 0#u64 (by simp)]
      refine bind_guard_congr rfl fun p hp => ?_
      have w2 : WritesIn st X p.1 D := by
        have := vcpu.decode_loop1.wi (f := f) H hv hbw (WritesIn.refl X D) 0#u64 0#u64
        rw [hp, WP.spec_ok] at this
        exact this
      obtain ⟨s2, n⟩ := p
      show (do
          let s3 ← obj.Tcb.set_reg gS (L.curW X) s2 layout.reg.BADGE 0#u64
          let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
          let s4 ← msg.set_msg_info gS s3 (L.curW X) mi
          let s5 ← sched.set_thread_state gS s4 (L.curW X) sched.TS_RUNNING
          ok (core.result.Result.Ok (), s5, a1)) = (do
          let s3 ← obj.Tcb.set_reg st (L.curW X) s2 layout.reg.BADGE 0#u64
          let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
          let s4 ← msg.set_msg_info st s3 (L.curW X) mi
          let s5 ← sched.set_thread_state st s4 (L.curW X) sched.TS_RUNNING
          ok (core.result.Result.Ok (), s5, a1))
      rw [PathObl.obj.Tcb.set_reg.guard _ _ _ _ (H.wRg layout.reg.BADGE (by simp [layout.reg.BADGE]))]
      refine bind_guard_congr rfl fun s3 hs3 => ?_
      rw [PathObl.set_reg_ok'] at hs3
      cases ok_inj_ff hs3
      refine bind_guard_congr rfl fun mi _ => ?_
      rw [PathObl.msg.set_msg_info.guard _ _ mi (H.wRg layout.reg.MSG_INFO (by simp [layout.reg.MSG_INFO]))]
      refine bind_guard_congr rfl fun s4 hs4 => ?_
      have w4 : WritesIn st X s4 D := by
        unfold msg.set_msg_info at hs4
        obtain ⟨wd, -, hs4⟩ := bind_eq_ok hs4
        rw [PathObl.set_reg_ok'] at hs4
        cases ok_inj_ff hs4
        exact ((w2.trans (wi_reg H.ht (by simp [layout.reg.BADGE]))).trans
          (wi_reg H.ht (by simp [layout.reg.MSG_INFO]))).mono fun c hc => by
            rcases hc with (hc | hc) | hc
            · exact hc
            · exact H.dR c hc
            · exact H.dR c hc
      exact bind_guard_congr (H.hST s4 _ w4 (Or.inl rfl)) fun _ _ => rfl
    · rw [H.hST X _ (WritesIn.refl X D) (Or.inl rfl)]
  · rfl

/-- **`X86VCPUReadVMCB`, guarded** (`decRVMCB_guard0` at `DecH`'s `bufW`). -/
theorem decRVMCB_guard (H : DecH gS st R W X v buf D) (a1 : A) (i f value length : U64) (call : Bool) :
    decRVMCB gS X a1 (L.curW X) i f value length v call = decRVMCB st X a1 (L.curW X) i f value length v call :=
  decRVMCB_guard0 H.toDecH0 H.bufW a1 i f value length call

set_option maxHeartbeats 4000000 in
/-- **`X86VCPUWriteVMCB`, guarded.** -/
theorem decWVMCB_guard (H : DecH0 gS st R W X v buf D) (a1 : A) (i f value length : U64) (call : Bool) :
    decWVMCB gS ar X a1 i f value length v call = decWVMCB st ar X a1 i f value length v call := by
  unfold decWVMCB
  split
  · split
    · rfl
    rw [eq_of_spec_fd vcpu.svm.END.spec]
    simp only [bind_ok]
    refine bind_guard_congr ?_ fun old _ => ?_
    · split
      · rename_i hE
        simp only [lift, bind_ok]
        split
        · rename_i h7
          have hf8 := and7_zero h7
          have hfE : f.val < 1768 := by scalar_tac
          exact vcpu.get.guard _ v _ (H.gV _ (by omega) hf8)
        · rfl
      · rfl
    refine bind_guard_congr rfl fun r hr => ?_
    refine bind_guard_congr rfl fun cf hcf => ?_
    rcases cf with val | res
    · try simp only []
      have hf : f.val < 2048 ∧ f.val % 8 = 0 := by
        by_contra hn
        have := vcpu.sanitize_vmcb.off (ar := ar) a1 f old value hn
        rw [hr, WP.spec_ok] at this
        obtain ⟨e, rfl⟩ := this
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have vf : VEW v (core.num.U64.wrapping_add v f) := vew_c v (by omega) hf.2 (by omega)
      have vS : VEW v (core.num.U64.wrapping_add v vcpu.SVM_CPU) :=
        vew_c v (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU]) (by simp [vcpu.SVM_CPU])
      have vG : VEW v (core.num.U64.wrapping_add v vcpu.REGS) :=
        vew_c v (by simp [vcpu.REGS]) (by simp [vcpu.REGS]) (by simp [vcpu.REGS])
      rw [vset_guard _ _ _ _ (H.gVW _ vf), vset_ok]
      simp only [bind_ok]
      have w1 := H.wi_v (x := val) (WritesIn.refl X D) vf
      refine bind_guard_congr rfl fun b _ => ?_
      refine bind_guard_congr ?_ fun s3 hs3 => ?_
      · split
        · exact vset_guard _ _ _ _ (H.gVW _ vS)
        · rfl
      have w3 : WritesIn st X s3 D := by
        split at hs3
        · rw [vset_ok] at hs3; cases ok_inj_ff hs3; exact H.wi_v w1 vS
        · cases ok_inj_ff hs3; exact w1
      rw [eq_of_spec_fd vcpu.svm.RAX.spec]
      simp only [bind_ok]
      refine bind_guard_congr ?_ fun s4 hs4 => ?_
      · split
        · exact vset_guard _ _ _ _ (H.gVW _ vG)
        · rfl
      have w4 : WritesIn st X s4 D := by
        split at hs4
        · rw [vset_ok] at hs4; cases ok_inj_ff hs4; exact H.wi_v w3 vG
        · cases ok_inj_ff hs4; exact w3
      rw [H.reply w4]
    · rfl
  · rfl

/-- `localvm.is_vcpu_state_label`'s labels. -/
theorem state_label_cases {l : U64} (h : localvm.is_vcpu_state_label l = ok true) :
    l = fl4_abi.label.X86VCPUWriteRegisters ∨ l = fl4_abi.label.X86VCPUFlushTLB ∨
      l = fl4_abi.label.X86VCPUReadVMCS ∨ l = fl4_abi.label.X86VCPUWriteVMCS ∨
      l = fl4_abi.label.X86VCPUReadVMCB ∨ l = fl4_abi.label.X86VCPUWriteVMCB ∨
      l = fl4_abi.label.X86VCPUReadMSR ∨ l = fl4_abi.label.X86VCPUWriteMSR := by
  unfold localvm.is_vcpu_state_label at h
  by_cases h1 : l = fl4_abi.label.X86VCPUWriteRegisters
  · exact Or.inl h1
  rw [if_neg h1] at h
  by_cases h2 : l = fl4_abi.label.X86VCPUFlushTLB
  · exact Or.inr (Or.inl h2)
  rw [if_neg h2] at h
  by_cases h3 : l = fl4_abi.label.X86VCPUReadVMCS
  · exact Or.inr (Or.inr (Or.inl h3))
  rw [if_neg h3] at h
  by_cases h4 : l = fl4_abi.label.X86VCPUWriteVMCS
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  rw [if_neg h4] at h
  by_cases h5 : l = fl4_abi.label.X86VCPUReadVMCB
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  rw [if_neg h5] at h
  by_cases h6 : l = fl4_abi.label.X86VCPUWriteVMCB
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  rw [if_neg h6] at h
  by_cases h7 : l = fl4_abi.label.X86VCPUReadMSR
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  rw [if_neg h7] at h
  by_cases h8 : l = fl4_abi.label.X86VCPUWriteMSR
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))))
  first
    | (rw [if_neg h8] at h; have e := ok_inj_ff h; cases e)
    | (have e := ok_inj_ff h; simp [h8] at e)
    | (simp [h8] at h)

set_option maxHeartbeats 4000000 in
/-- **`vcpu.decode` at a VCPU state label, guarded**, given the `X86VCPUWriteRegisters` arm (`hWR`). -/
theorem vcpu.decode.guard0 (H : DecH0 gS st R W X v buf D) (a : A) {lbl : U64}
    (hl : localvm.is_vcpu_state_label lbl = ok true) (length : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (hWR : lbl = fl4_abi.label.X86VCPUWriteRegisters → ∀ (a1 : A) (i : U64),
      decWR gS X a1 (L.curW X) i length v buf = decWR st X a1 (L.curW X) i length v buf)
    (hRV : lbl = fl4_abi.label.X86VCPUReadVMCB → ∀ (a1 : A) (i f value : U64),
      decRVMCB gS X a1 (L.curW X) i f value length v call = decRVMCB st X a1 (L.curW X) i f value length v call) :
    vcpu.decode gS ar X a lbl length v call buf ex = vcpu.decode st ar X a lbl length v call buf ex := by
  rcases state_label_cases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vcpu.decode_wr, vcpu.decode_wr]
    exact vdec_guard ar H a length fun a1 i _ _ => hWR rfl a1 i
  · rw [vcpu.decode_fl, vcpu.decode_fl]
    exact vdec_guard ar H a length fun a1 _ _ _ => decFL_guard H a1
  · rw [vcpu.decode_rvmcs, vcpu.decode_rvmcs]
    exact vdec_guard ar H a length fun a1 i f _ => decRVMCS_guard ar H a1 i f length call
  · rw [vcpu.decode_wvmcs, vcpu.decode_wvmcs]
    exact vdec_guard ar H a length fun a1 i f value => decWVMCS_guard ar H a1 i f value length call
  · rw [vcpu.decode_rvmcb, vcpu.decode_rvmcb]
    exact vdec_guard ar H a length fun a1 i f value => hRV rfl a1 i f value
  · rw [vcpu.decode_wvmcb, vcpu.decode_wvmcb]
    exact vdec_guard ar H a length fun a1 i f value => decWVMCB_guard ar H a1 i f value length call
  · rw [vcpu.decode_rmsr, vcpu.decode_rmsr]
    exact vdec_guard ar H a length fun a1 i f _ => decRMSR_guard ar H a1 i f length call
  · rw [vcpu.decode_wmsr, vcpu.decode_wmsr]
    exact vdec_guard ar H a length fun a1 i f value => decWMSR_guard ar H a1 i f value length call

/-- **`vcpu.decode` at a VCPU state label, guarded** (module docstring). -/
theorem vcpu.decode.guardS (H : DecH gS st R W X v buf D) (a : A) {lbl : U64}
    (hl : localvm.is_vcpu_state_label lbl = ok true) (length : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vcpu.decode gS ar X a lbl length v call buf ex = vcpu.decode st ar X a lbl length v call buf ex :=
  vcpu.decode.guard0 ar H.toDecH0 a hl length call ex (fun _ a1 i => decWR_guard H a1 i length)
    (fun _ a1 i f value => decRVMCB_guard H a1 i f value length call)

/-- **`vcpu.decode` guarded without the IPC-buffer reads** (`DecH0`): every state label but
`X86VCPUWriteRegisters` with `length ≥ 15` (whose loop reads the IPC buffer), the receive buffer written for
`X86VCPUReadVMCB` (`hrv`). -/
theorem vcpu.decode.guardN (H : DecH0 gS st R W X v buf D) (a : A) {lbl : U64}
    (hl : localvm.is_vcpu_state_label lbl = ok true) (length : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (hwr : lbl = fl4_abi.label.X86VCPUWriteRegisters → length < 15#u64)
    (hrv : lbl = fl4_abi.label.X86VCPUReadVMCB →
      ∀ b, msg.lookup_ipc_buffer st X true (L.curW X) = ok b → BufW (fun w => W w ∧ D w ∧ Aligned w) b) :
    vcpu.decode gS ar X a lbl length v call buf ex = vcpu.decode st ar X a lbl length v call buf ex :=
  vcpu.decode.guard0 ar H a hl length call ex (fun e a1 i => by unfold decWR; simp only [if_pos (hwr e)])
    (fun e a1 i f value => decRVMCB_guard0 H (hrv e) a1 i f value length call)

/-- An `X86VCPUReadVMCB` that returns an error decides in its pure checks: the same on every store. -/
theorem decRVMCB_errS (m m' : machine.Store S) {s1 : S} {a1 : A} {ct i f value length : U64} {call : Bool}
    {y : DecR S A} (h : decRVMCB m s1 a1 ct i f value length v call = ok y) (hy : y.1 ≠ .Ok ()) :
    decRVMCB m' s1 a1 ct i f value length v call = ok y := by
  revert h
  unfold decRVMCB
  split
  · split
    · exact id
    simp only [lift, bind_ok]
    split
    · exact id
    rw [eq_of_spec_fd vcpu.svm.END.spec]
    simp only [bind_ok]
    split
    · exact id
    split
    · exact id
    split
    · exact id
    intro h
    obtain ⟨i3, e3, h⟩ := bind_eq_ok h
    obtain ⟨i4, e4, h⟩ := bind_eq_ok h
    rw [e3, bind_ok, e4, bind_ok]
    revert h
    split
    · exact id
    split
    · intro h
      exfalso
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases ok_inj_ff h
      exact hy rfl
    · intro h
      exfalso
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases ok_inj_ff h
      exact hy rfl
  · exact id

/-- **A `vcpu.decode` that returns an error, guarded without the IPC buffer** (`DecH0`; not
`X86VCPUWriteRegisters` with `length ≥ 15`, which does not fail): the error is decided before any buffer access. -/
theorem vcpu.decode.guardE (H : DecH0 gS st R W X v buf D) (a : A) {lbl : U64}
    (hl : localvm.is_vcpu_state_label lbl = ok true) (length : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (hwr : lbl = fl4_abi.label.X86VCPUWriteRegisters → length < 15#u64)
    {y : DecR S A} (h : vcpu.decode st ar X a lbl length v call buf ex = ok y) (hy : y.1 ≠ .Ok ()) :
    vcpu.decode gS ar X a lbl length v call buf ex = ok y := by
  by_cases hR : lbl = fl4_abi.label.X86VCPUReadVMCB
  · subst hR
    rw [vcpu.decode_rvmcb] at h ⊢
    rw [vdec_guardP (kg := fun s1 a1 ct i f value => decRVMCB gS s1 a1 ct i f value length v call)
      (ks := fun s1 a1 ct i f value => decRVMCB st s1 a1 ct i f value length v call) ar H a length
      fun a1 i f value e => (decRVMCB_errS st gS (e.symm.trans h) hy).trans (e.symm.trans h).symm]
    exact h
  · rw [vcpu.decode.guard0 ar H a hl length call ex (fun e a1 i => by unfold decWR; simp only [if_pos (hwr e)])
      (fun e => absurd e hR)]
    exact h
end

end Fl4Proofs.P2
