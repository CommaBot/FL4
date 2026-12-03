/-
P1 (aarch64, gen 152): **TCB Suspend to `ArmQIAt ∧ TabKeepOrZero`, `vcpu::cancel_run` included** (Architect 11:49Z
ruling, item a: no `hrv` — the target may be in an `ARMVCPURun`).

* **`DMR.ofNoneE`**: a step over MdbSspTail's `SusW` footprint writing no liveness word, the endpoint / notification
  states monotone, is a MdbSspBind `DMR p q` step (MdbSigL's `DMD.ofNoneE` over `SusW`).
* **`vcpu.cancel_run.wi`** (the exact frame: the run VCPU's `RUN_CALLER` word, a `VcW Vc` word by `VcTy.run`, and the
  thread's `RUN_VCPU` word) and **`vcpu.cancel_run.dmr`**: `cancel_run t` is a `DMR p q` step (liveness by MdbLiveV's
  `LvF.ofVW`: no liveness word; endpoints by `ep_keptX`), with QueueDecTcbB's `cancel_run.w8` (`BlkOK`, `RUN_VCPU`
  zero, `ANI`) and MdbRegRL's `OthF` (every other thread's fields kept).
* **`sched.suspend.dmr`**: `suspend t` for any `RUN_VCPU` — `cancel_run.dmr`, then MdbDfM's `sched.suspend.dm`,
  QueueFoot8T's `K8.sched.suspend.blk`, MdbRegRL's `sched.suspend.othF` and QueueFinThr's `sched.suspend.curR` at the
  post-`cancel_run` state (`RUN_VCPU` zero there: QueueDecTcb2's `cancel_run.eq0`, as `suspend.blk7`): `BlkOK`, a
  `DMR t t` step, `OthF`, the current thread kept.
* Tops: **`tcb.decode.suspendQAt`** (the stall, MdbHiVsArm's `restart_caller.delRP` → `ArmQIAt.ofDelR`, then
  `suspend.dmr`, `SysL.dfMDR` with the target named by the invoked slot, MdbSspTail's `ArmQIAt.ofSusW`,
  `ArmQIAt.transZ`), **`syscall.decode_invocation.suspend_armQIAt`**.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `tcb.decode.suspendQAt` / `suspend_armQIAt` also post `ArmVsK` (last
conjunct; the restart's by MdbHiVsArm's `tcb.restart_caller.armVsK`).

Named premises: none. Case facts: none new (`DelIn`, `HeapKsOff` as the other arms; the target's run VCPU is a `Vc`
VCPU by `VcTy.run` at the post-restart `DelR` state).
-/
import Fl4ProofsA64.P1.MdbSspArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A `SusW` step writing no liveness word is a `DMR p q` step**, the endpoint / notification states monotone
(MdbSigL's `DMD.ofNoneE` over `SusW`). -/
theorem DMR.ofNoneE {p q : U64} {s s' : S} (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (f : WritesIn st s s' (SusW st H Cs Vc s))
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') (M : EpM st H s s') : DMR st H Cs Vc p q s s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g (fun _ _ e => (e : False).elim),
    Y.yld.lv hX.2.2.yt g (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)⟩
  have VR' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim)
    (fun _ _ e => e) (fun t ht e => by rw [stA_eq, g.t t ht 3328#u64 (by unfold LvO; simp) id, ← stA_eq]; exact e)
  have K : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun _ => False) s s' :=
    LvK.ofLv g (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => e) (fun _ e => e)
  have lm : LvM st H Cs p s s' := LvM.ofNzXL (NzX.ofLvK (K.mono fun _ e => (e : False).elim)
    (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn)) Y Y' hz h0
  refine ⟨f, fun x hp _ hl => lm x hp hl, g.idle, ?_, VR', Y'⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) id

/-- **`vcpu::cancel_run t`'s exact frame**: the run VCPU's `RUN_CALLER` word and `t`'s `RUN_VCPU` word. -/
theorem vcpu.cancel_run.wi {s : S} (a : A) (t : U64) (hT : TcbPlaced H.tcbs) (ht : t ∈ H.tcbs)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    vcpu.cancel_run st ar s a t ⦃ r => WritesIn st s r.1 (fun b => VcW Vc b ∨ b = wa t 3672#u64) ⦄ := by
  unfold vcpu.cancel_run
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq, L.write_eq]
  split
  · rename_i hne
    have hv : L.mem s (runVcpuA t) ≠ 0#u64 := by simpa [runVcpuA] using hne
    have hvc := hrv hv
    have hx := hVc _ hvc vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
    have a4 : Aligned (wa t 3672#u64) := field_aligned (hT t ht) (by simp) (by simp)
    refine (WP.spec_ok _).2 (((writesIn_wr (st := st) (s := s) (v := 0#u64) hx.1).trans
      (writesIn_wr a4)).mono fun b hb => ?_)
    rcases hb with e | e
    · exact Or.inl ⟨_, hvc, vcpu.RUN_CALLER, by simp [vcpu.RUN_CALLER], by simp [vcpu.RUN_CALLER], e⟩
    · exact Or.inr e
  · exact (WP.spec_ok _).2 (WritesIn.refl _ _)

set_option maxHeartbeats 2000000 in
/-- **`vcpu::cancel_run t` is a `DMR p q` step** (module docstring), with `BlkOK`, `RUN_VCPU` zero, `ANI`, `OthF`. -/
theorem vcpu.cancel_run.dmr {s : S} (a : A) (t : U64) (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (ht : t ∈ H.tcbs)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) {p q : U64} :
    vcpu.cancel_run st ar s a t ⦃ r => r.2 = a ∧ (BK r.1) ∧ L.mem r.1 (runVcpuA t) = 0#u64 ∧
      DMR st H Cs Vc p q s r.1 ∧ ANI st s r.1 ∧ OthF st H.tcbs t s r.1 ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, qq⟩, -⟩ := id h
  have hT := qq.tcbs
  have hW : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => by
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    exact ⟨(hVc v hv o ho h8).2.1, (hVc v hv o ho h8).2.2⟩
  refine WP.spec_mono (WP.spec_and (vcpu.cancel_run.w8 s a t h ht fun hnz => hVc _ (hrv hnz))
    (vcpu.cancel_run.wi (Vc := Vc) a t hT ht hrv hVc)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ea, h1, rv1, -, ani1, -, -⟩, w⟩
  refine ⟨ea, h1, rv1, ?_, ani1, ?_⟩
  · have g0 := LvF.ofVW (Cw := fun _ => False) (Ub := ∅) C (fun b hb => absurd hb (Set.notMem_empty b)) hW
      (w.mono fun b hb => hb.elim (fun hv => Or.inr (Or.inl hv))
        (fun e => Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inr (Or.inr (Or.inl e))⟩)))) ani1.2.1
    have g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s1 :=
      g0.mono ⟨fun _ _ e => e.1.elim, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e⟩
    have M : EpM st H s s1 := EpM.ofK (ep_keptX h w fun b _ hb => hb.elim (fun hv => Or.inl (hW b hv).1)
      (fun e => Or.inr (Or.inl ⟨t, ht, 3672#u64, by simp, e⟩)))
    exact DMR.ofNoneE h h0 Y VR (w.mono fun b hb => hb.elim (fun hv => Or.inl (Or.inr (Or.inr hv)))
      (fun e => Or.inr ⟨t, ht, e⟩)) g M
  · intro y hy hne K' k1 k2 _ _ _ _
    refine w.mem_eq (field_aligned (hT y hy) k1 k2) fun hb => ?_
    rcases hb with ⟨v, hv, o, ho, h8, e⟩ | e
    · exact out_ne_field (qq.omega _ (hVc v hv o ho h8).2.1) hy (hT y hy) k1 (by rw [e])
    · exact field_ne (hT y hy) (hT t ht) k1 (by simp) (fun e' => absurd e' hne) e

set_option maxHeartbeats 2000000 in
/-- **`suspend t` for any `RUN_VCPU`** (module docstring): `BlkOK`, a `DMR t t` step, `OthF`, the current thread
kept. -/
theorem sched.suspend.dmr (a : A) {s : S} (t : U64) (h : BK s) (ht : t ∈ H.tcbs) (h0 : H 0#u64 = none)
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hna : L.actionW s ≠ t)
    (hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) {u : U64} (hu : u ∈ H.tcbs) :
    sched.suspend st ar s a t ⦃ s' _ => (BK s') ∧ DMR st H Cs Vc t t s s' ∧ OthF st H.tcbs t s s' ∧
      L.curW s' = L.curW s ⦄ := by
  unfold sched.suspend
  refine WP.spec_bind (vcpu.cancel_run.dmr (p := t) (q := t) a t h h0 Y VR ht hrv hVc) ?_
  rintro ⟨s1, a1⟩ ⟨ea, h1, rv1, d1, ani1, o1⟩
  have hna1 : L.actionW s1 ≠ t := by rw [ani1.1]; exact hna
  obtain ⟨⟨Q, R', q⟩, hB, hX, hS, hSg⟩ := id h1
  have hs := WP.spec_and (WP.spec_and (sched.suspend.dm (ar := ar) a1 t h1 ht h0 d1.vr d1.sym hna1 rv1)
      (K8.sched.suspend.blk (ar := ar) s1 a1 t h1 ht hna1 rv1))
    (WP.spec_and (sched.suspend.othF (ar := ar) s1 a1 t h1 ht rv1)
      (sched.suspend.curR (ar := ar) s1 a1 t u Q R' q ht hB hX hSg hS hna1 (hX.2.2.yt.2.1 t ht) hu rv1))
  unfold sched.suspend at hs
  rw [vcpu.cancel_run.eq0 s1 a1 t rv1] at hs
  simp only [bind_ok] at hs
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  refine WP.spec_mono hs fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨⟨d2, b2, -⟩, o2, c2⟩ := hr
  exact ⟨b2, d1.trans (DMV.toR (DMD.toV (DM.toDMD d2))), o1.trans o2, c2.1.trans ani1.2.2⟩

local macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **`suspendQAt` exporting the slot fact**: every `OS` word kept (A64-S1A gen 41). -/
theorem tcb.decode.suspendSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBSuspend) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 6
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neS
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)) ?_
  rintro s2 ⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, K2⟩
  have A2 := ArmQIAt.ofDelR R2 Q2 Z2.1.toVs
  have hct2 : L.curW s2 ∈ H.tcbs := RS2.blk.1.choose_spec.choose_spec.curT
  refine WP.spec_bind (sched.suspend.dmr a1 t RS2.blk ht B.ly.h0 RS2.sys.vr RS2.sym (RS2.na t ht)
    (fun hnz => (R2.jv.2.run t ht).resolve_left hnz) hW hct2) ?_
  rintro ⟨s3, a3⟩ ⟨b3, d3, -, -⟩
  have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) RS2.blk I.del.sca
    (RS2.namedT hcap ht) (RS2.namedT hcap ht) R2.sys d3
  have vk := (ArmVsK.ofSusW I R2 hks P.core0 RS2.blk d3.w).2
  exact (WP.spec_ok _).2 ((fun h => ⟨h.1, h.2, ArmVsK.trans K2.1 K2.2 vk.1, OSKeep.trans' K2.2 vk.2⟩)
    (ArmQIAt.transZ A2 Z2 (ArmQIAt.ofSusW I R2 hks P.core0 RS2.blk d3.w hS3 b3) vk))

set_option maxHeartbeats 2000000 in
/-- **TCB Suspend to `ArmQIAt ∧ TabKeepOrZero`** (module docstring; no `hrv`). -/
theorem tcb.decode.suspendQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBSuspend) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.suspendSAt hA I D P B Y hks hcap hl) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`suspend_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.suspend_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSuspend)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
      OSKeep st OS s x)
    ((fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)))
    a len blk call don fp buf
    fun _ _ e => tcb.decode.suspendSAt hA I D P B Y hks hcap (e.trans hl)

/-- **The Thread arm of `decode_invocation` at Suspend to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.suspend_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSuspend)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.suspend_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
