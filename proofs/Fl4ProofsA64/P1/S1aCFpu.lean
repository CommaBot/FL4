/-
P1 (aarch64, A64-P1 completion, stage 1 (a4)): **TCB WriteFPU keeps every capability** (tcb.rs `fpu_transfer`,
`to_frame = false`).

* **`armS_of_DF`**: a decode arm that is one `DF` step from the decode's state exports the cap-keeping record.
* **`LvF.ofFpu`**: writes to a TCB's FPU area write no liveness word.
* **`syscall.decode_invocation.writeFpu_armS`**: the stall, the caller's restart, then 65 words copied into the
  target's FPU area (`K8.KW` words), so one `DF` step.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCStall
import Fl4ProofsA64.P1.MdbFpuL
import Fl4ProofsA64.P1.MdbRegL

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A decode arm that is one `DF` step** keeps every capability. -/
theorem armS_of_DF {s s' : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (d : DF st H Cs (L.curW s) ∅ s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' := by
  have kt := DF.osTab I.del.heap I.del.os D.bxi B I.del.vr P.core0 d
  have hS := SysL.df P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d
  have hK := ArmVsK.ofDFI I D P B d
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have F : TabF st H Cs OS s := TabF.of I.del.vr q B.ly.ksw P.core0
  have a := ArmQIAt.ofW (Vc := Vc) I.del.vr d.w
    (fun b hd => DfW.notAsW I.del.heap F I.del.vr (fun c hc => q.nodes c hc) hd) kt.1 hS hb hK.toVs
  exact ⟨a, kt.2.toDel, hK, kt.1⟩

/-- The words of the FPU area of `t` (TCB offsets `1088 … 1600`). -/
def FpuArea (t b : U64) : Prop := ∃ K : U64, 1088 ≤ K.val ∧ K.val < 1608 ∧ K.val % 8 = 0 ∧ b = wa t K

theorem fpuArea_of_cww {t b : U64} (ht : TcbAddr t) (h : CWW (wa t layout.tcb.FPU) 65#u64 b) : FpuArea t b := by
  obtain ⟨k, hk, e⟩ := h
  have hv := field_val ht (K := layout.tcb.FPU) (by simp [layout.tcb.FPU])
  have hk' : k < 65 := by simpa using hk
  let K : U64 := ⟨BitVec.ofNat 64 (1088 + 8 * k)⟩
  have hK : K.val = 1088 + 8 * k := by
    show (BitVec.ofNat 64 (1088 + 8 * k)).toNat = _
    simp; omega
  refine ⟨K, by omega, by omega, by omega, UScalar.eq_of_val_eq ?_⟩
  rw [e, hv, field_val ht (by omega), hK]; simp [layout.tcb.FPU]; omega

/-- **Writes to a TCB's FPU area write no liveness word.** -/
theorem LvF.ofFpu {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s s' : S} {t : U64}
    (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (ht : t ∈ T) (w : WritesIn st s s' (FpuArea t)) :
    LvF st T Cs Rp Scs Nt LvX.none s s' := by
  have hT := C.tcb
  have hta := hT t ht
  have keep : ∀ b, Aligned b → ¬ FpuArea t b → L.mem s' b = L.mem s b := fun b ha hn => w.mem_eq ha hn
  have hS : ∀ b ∈ Sg, ¬ FpuArea t b := by
    rintro b hb ⟨K, h1, h2, -, e⟩
    have hK4 : K.val < 4096 := by omega
    exact out_ne_field (C.om b (C.sub b hb)) ht hta hK4 (by rw [← e])
  have hN : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8
    refine keep _ (nodeAt_aligned (C.nodes c hc) ho h8) ?_
    rintro ⟨K, h1, h2, -, e⟩
    have hK4 : K.val < 4096 := by omega
    exact node_ne_field (C.nodes c hc) ho ht hta hK4 e
  refine ⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK _ => ?_,
    fun c hc o hO _ => keep _ (C.al_c hc hO) (hS _ (C.sgC c hc o hO)),
    fun n hn o hO _ => keep _ (C.al_n hn hO) (hS _ (C.sgN n hn o hO)),
    fun r hr o hO _ => keep _ (C.al_r hr hO) (hS _ (C.obj.rword hr hO.lt.1 hO.lt.2))⟩
  · unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact hN _ C.cur _ (by rw [idle8]; omega) (by rw [idle8])
  · rw [nodeAt_of_ksb w.1]
    exact hN c hc _ (by rw [debug_val]; omega) (by rw [debug_val])
  · have hK' := hK.lt
    refine keep _ (C.al_t hy hK) ?_
    rintro ⟨K', h1, h2, -, e⟩
    refine field_ne (hT y hy) hta hK'.1 (by omega) (fun _ h => ?_) e
    unfold LvO at hK; omega

theorem DF.ofFpu {Cs : Set U64} {c t : U64} {Ko : Set Nat} {Ω Rp : Set U64} {s s' : S}
    (C : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) (ht : t ∈ H.tcbs)
    (w : WritesIn st s s' (FpuArea t)) : DF st H Cs c Ko s s' := by
  refine DF.ofKL (X := LvX.none) (w.mono ?_) (LvF.ofFpu C ht w) (LvF.none_le _)
  rintro b ⟨K, h1, h2, -, e⟩
  exact Or.inl ⟨t, ht, K, by omega, by omega, by omega, ⟨by omega, by omega, by omega, by omega⟩, e⟩

/-- **TCB WriteFPU** keeps every capability. -/
theorem syscall.decode_invocation.writeFpu_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBWriteFPU) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  refine syscall.decode_invocation.tcbG
    (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
      OSKeep st OS s x)
    ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩ a len blk call don fp buf
    fun lbl' call' e => ?_
  have hl : lbl' = fl4_abi.label.TCBWriteFPU := e.trans hl
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, -, -⟩
  simp only [uncurry_apply_pair]
  iterate 25
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters, fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority, fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer, fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, fl4_abi.label.TCBWriteFPU, core.num.U64.MAX, U64.rMax])
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have done : ∀ {s' : S} (_ : DF st H Cs (L.curW s) ∅ s s')
      (_ : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s'),
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' :=
    fun d hb => armS_of_DF I D P B Y d hb
  have E1 := done d1 h1.bxi.blk
  unfold tcb.fpu_transfer
  have E : ∀ (m : Result (core.result.Result Unit error.Exc)), m ⦃ _ => True ⦄ →
      (do let r ← m; ok (r, s1, a1)) ⦃ r => ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧
        ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ⦄ :=
    fun m hm => WP.spec_bind hm fun _ _ => (WP.spec_ok _).2 E1
  refine WP.spec_bind (tcb.extra.mem0 _) fun o ho => ?_
  rcases o with _ | x
  · exact E _ (P0.error.truncated.p0 _)
  show (if len >= 1#u64 then _ else _) ⦃ _ ⦄
  by_cases hln : len >= 1#u64
  swap
  · rw [if_neg hln]; exact E _ (P0.error.truncated.p0 _)
  rw [if_pos hln]
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun off _ => ?_
  rw [capA_eq s1 x, bind_ok]
  generalize capA st s1 x = cp
  cases cp
  all_goals first | exact E _ (P0.error.invalid_cap.p0 _ _) | skip
  rename_i ptr sz r d m ep asid va
  show (if d = true then _ else _) ⦃ _ ⦄
  by_cases hd : d = true
  · rw [if_pos hd]; exact E _ (P0.error.invalid_cap.p0 _ _)
  rw [if_neg hd]
  show (if r = capability.VM_KERNEL_ONLY then _ else _) ⦃ _ ⦄
  by_cases hk : r = capability.VM_KERNEL_ONLY
  · rw [if_pos hk]; exact E _ (P0.error.invalid_cap.p0 _ _)
  rw [if_neg hk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine fpu_chkO s1 a1 sz off _ (fun bits _ ho hob => ?_) (fun _ => E1)
  beta_reduce
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (Pₘ := fun s2 => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      DF st H Cs (L.curW s) ∅ s s2) ?_ ?_
  · unfold tcb.restart_caller
    step with sched.cur_thread.spec as ⟨ct, ect⟩
    have e : ct = L.curW s := (show ct = L.curW s1 from ect).trans h1.cur
    subst e
    refine WP.spec_mono (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1) ?_
    rintro s2 ⟨h2, fw2, l2⟩
    exact ⟨h2, d1.trans (DF.ofKL fw2 l2 (tc_le _ _))⟩
  rintro s2 ⟨h2, d2⟩
  refine WP.spec_bind (hA.fpu_flush a1 t) fun a2 _ => ?_
  step as ⟨i4, hi4⟩
  step as ⟨words, hw⟩
  have hw' : words = 65#u64 := by
    apply UScalar.eq_of_val_eq; simp at hi4; simp at hw ⊢; omega
  subst hw'
  simp only [lift, bind_ok, obj.Tcb.fpu_addr, Bool.false_eq_true, ↓reduceIte]
  have hT := (LvC.of_blk h2).tcb
  have hta := hT t ht
  have hfv := field_val hta (K := layout.tcb.FPU) (by simp [layout.tcb.FPU])
  have hfa : Aligned (wa t layout.tcb.FPU) := by
    unfold Aligned; rw [hfv]; have := hta.align; simp [layout.tcb.FPU]; omega
  have hff : (wa t layout.tcb.FPU).val + 8 * (65#u64 : U64).val ≤ 2 ^ 64 := by
    rw [hfv]; have := hta.fits; simp [layout.tcb.FPU]; omega
  unfold tcb.copy_words
  refine WP.spec_bind (tcb.copy_words_loop.w s2 _ _ _ 0#u64 hfa hff) fun s3 w3 => ?_
  have w3' : WritesIn st s2 s3 (FpuArea t) := w3.mono fun b hb => fpuArea_of_cww hta hb
  refine WP.spec_bind (hA.fpu_sanitise a2 t) fun a3 _ => ?_
  refine WP.spec_bind (hA.fpu_reload a3 t) fun a4 _ => ?_
  have d3 : DF st H Cs (L.curW s) ∅ s s3 :=
    d2.trans (DF.ofFpu (Ω := H.omega) (Rp := H.replies) (LvC.of_blk h2) ht w3')
  have b3 := (blk_rf h2 (w3.mono fun b hb => fpu_area_xfer hT ht hb)).1
  exact (WP.spec_ok _).2 (done d3 b3)

end Fl4ProofsA64.P1.W7.R.ST
