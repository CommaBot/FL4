/-
P1 (aarch64, A64-P1 Wave-17 slot 3, T3): **the real TCB `Suspend` arm of `decode_invocation` with the VCPU typing** (prefix `tcsv_`).

`vcpu::cancel_run` zeroes the run VCPU's `RUN_CALLER` word and the thread's `RUN_VCPU` word, so `VKeep` (MdbSusQ's arm keeps `VcTy` only up to
those zeroes) fails across `Suspend`: the chain's `DelIn` is rebuilt from `VcTy` directly (`DelIn.ofCarryTy`).

* **`vcpu.cancel_run.ds`**: `cancel_run` is a `DS` step (`DS.vc0` at `RUN_CALLER`, `DS.lnk0` at `RUN_VCPU`, QueueVcTyThr).
* **`sched.suspend.vcty`**: `suspend t` keeps `VcTy` (`VcTy.keepZ` across `cancel_run`, then QueueFoot8T's `K8.sched.suspend.blk` footprint by `VKeep.of_kwd8`).
* **`ArmTPost`**: `ArmVPost` with the VCPU frame replaced by `VcTy` at the end (an implication from the start); `ArmTPost.ofV`, `ArmTPost.refl`, **`S1aChainD.ofArmT`**.
* **`tcb.decode.suspendT`**, **`syscall.decode_invocation.suspend_armT`**: MdbSusQ's `suspendSAt` walk with `BlkOK`, `XC`, `XV`, `VcTy`, `IrqN` at its end.

Named premises: [P] `P0.ArchTotal`. No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.MdbSusQ
import Fl4ProofsA64.P1.S1aCSendEV
import Fl4ProofsA64.P1.S1aEntryRpWVE
import Fl4ProofsA64.P1.QueueVcTyThr

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`vcpu::cancel_run p` is a `DS` step** (module docstring). -/
theorem vcpu.cancel_run.ds (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (hW : ∀ v ∈ Vc, VcWords H.omega H.frame v) {s : S} (h : BK s) (a : A) (p : U64) (hp : p ∈ H.tcbs)
    (hrc : L.mem s (runVcpuA p) ≠ 0#u64 → L.mem s (runVcpuA p) ∈ Vc) :
    vcpu.cancel_run st ar s a p ⦃ r => DS st H.tcbs OS Vc s r.1 ⦄ := by
  have q := h.1.choose_spec.choose_spec
  unfold vcpu.cancel_run
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq, L.write_eq]
  split
  · rename_i hne
    have hv : L.mem s (runVcpuA p) ≠ 0#u64 := by simpa [runVcpuA] using hne
    have hvc := hrc hv
    have hx := hW _ hvc vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
    have w3 := writesIn_wr (st := st) (s := s) (v := 0#u64) hx.1
    obtain ⟨h3, -⟩ := blk_of_capw h w3 fun b e => by subst e; exact Or.inr ⟨hx.2.1, hx.2.2⟩
    have D1 := DS.vc0 (o := vcpu.RUN_CALLER) hO hV q hW hvc (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
    have D2 := DS.lnk0 (K := 3672#u64) hO hV h3.1.choose_spec.choose_spec hW hp (Or.inr (by simp))
    exact (WP.spec_ok _).2 (D1.trans D2)
  · exact (WP.spec_ok _).2 (DS.refl s)

set_option maxHeartbeats 4000000 in
/-- **`suspend t` keeps the VCPU typing** (module docstring). -/
theorem sched.suspend.vcty (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub)
    (hSA : ScApart H.scs H.scBits OS) {s : S} (a : A) (t : U64) (h : BK s)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) (ht : t ∈ H.tcbs) (hna : L.actionW s ≠ t) :
    sched.suspend st ar s a t ⦃ s' _ => VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s' ⦄ := by
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv' => (hv.obj v hv').1
  have hrv : L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (runVcpuA t) ∈ Vc := fun hnz => (hv.run t ht).resolve_left hnz
  unfold sched.suspend
  refine WP.spec_bind (WP.spec_and (vcpu.cancel_run.w8 s a t h ht (fun hnz => hW _ (hrv hnz)))
    (vcpu.cancel_run.ds hO hV hW h a t ht hrv)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨-, h1, rv1, -, ani1, -, -⟩, D1⟩
  have hna1 : L.actionW s1 ≠ t := by rw [ani1.1]; exact hna
  have hv1 := hv.keepZ D1.2
  have hs := K8.sched.suspend.blk (ar := ar) s1 a1 t h1 ht hna1 rv1
  unfold sched.suspend at hs
  rw [vcpu.cancel_run.eq0 s1 a1 t rv1] at hs
  simp only [bind_ok] at hs
  try simp only [uncurry_apply_pair, WP.uncurry'_pair]
  refine WP.spec_mono hs fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  exact hv1.keep (VKeep.of_kwd8 hO hV hSA h1.1.choose_spec.choose_spec h1.2.2.1.1 h1.2.2.2.2.sub
    (fun _ he => he) hv1 (K8.Foot.d hr.2))

variable (st) in
/-- **An arm's post with `VcTy` at its end** (module docstring). -/
def ArmTPost (H : Heap) (Cs OS Vc Uq : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ XC st OS Vc s q ∧ XV st H OS Vc s q ∧
    (VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s → VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq q) ∧
    IrqN st (L.ksb q) q

/-- **An `ArmVPost` is an `ArmTPost`** (`VcTy.keep`). -/
theorem ArmTPost.ofV {s q : S} (P : ArmVPost st H Cs OS Vc ia ie Ac s q) : ArmTPost st H Cs OS Vc Uq ia ie Ac s q :=
  ⟨P.1, P.2.1, P.2.2.1, P.2.2.2.1, fun v => v.keep P.2.2.2.2.1, P.2.2.2.2.2⟩

/-- **The unchanged state posts `ArmTPost`**. -/
theorem ArmTPost.refl {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ir : IrqN st (L.ksb s) s) :
    ArmTPost st H Cs OS Vc Uq ia ie Ac s s :=
  ArmTPost.ofV (ArmNPost.toV (ArmNPost.refl B Y hb ir))

/-- **An `ArmTPost` keeps the chain with `DelIn`** (`S1aChain.ofXfer2`, `DelIn.ofCarryTy`). -/
theorem S1aChainD.ofArmT {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmTPost st H Cs OS Vc Uq ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q :=
  let ⟨Ub', hs, c⟩ := D.ch.ofXfer2 P.1 P.2.1
  ⟨Ub', hs, ⟨c, DelIn.ofCarryTy D.I P.2.2.1 P.2.2.2.1 (P.2.2.2.2.1 D.I.vty) P.2.2.2.2.2⟩⟩

local macro "lbl_neS" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 4000000 in
/-- **TCB Suspend to `ArmTPost`** (MdbSusQ's `suspendSAt` walk, module docstring). -/
theorem tcb.decode.suspendT (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBSuspend) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s r.2.1 ⦄ := by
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
  have hk2 : L.ksb s2 = L.ksb s := R2.jv.ksb
  refine WP.spec_bind (WP.spec_and (sched.suspend.dmr a1 t RS2.blk ht B.ly.h0 RS2.sys.vr RS2.sym (RS2.na t ht)
    (fun hnz => (R2.jv.2.run t ht).resolve_left hnz) hW hct2)
    (sched.suspend.vcty I.del.os I.del.vc I.del.sca a1 t RS2.blk R2.jv.2 ht (RS2.na t ht))) ?_
  rintro ⟨s3, a3⟩ ⟨⟨b3, d3, -, -⟩, hv3⟩
  have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) RS2.blk I.del.sca
    (RS2.namedT hcap ht) (RS2.namedT hcap ht) R2.sys d3
  have vk := (ArmVsK.ofSusW I R2 hks P.core0 RS2.blk d3.w).2
  have F := ArmQIAt.transZ A2 Z2 (ArmQIAt.ofSusW I R2 hks P.core0 RS2.blk d3.w hS3 b3) vk
  have avk := ArmVsK.trans K2.1 K2.2 vk.1
  have osk := OSKeep.trans' K2.2 vk.2
  have xv : XV st H OS Vc s s3 := XV.keep avk osk
  have xc : XC st OS Vc s s3 := ⟨ApMap.keep osk, ⟨fun v => v.keepO osk, CapSrc.ofOSK osk⟩, F.2⟩
  have hirq : IrqN st (L.ksb s3) s3 := IrqN.ofK I hk2 vk.1.1 (by rw [hk2]; exact R2.irq) vk.2
  exact (WP.spec_ok _).2 ⟨⟨F.1, F.2, avk, s, XferSlots.refl s, XV.refl s, Or.inl fun z hz => osk.capA hz, xv⟩,
    b3, xc, xv, fun _ => hv3, hirq⟩

/-- **The Thread arm of `decode_invocation` at Suspend posts `ArmTPost`** (module docstring). -/
theorem syscall.decode_invocation.suspend_armT (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSuspend)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmTPost st H Cs OS Vc Uq ia ie Ac s s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmTPost st H Cs OS Vc Uq ia ie Ac s x)
    (ArmTPost.refl B Y D.bxi.blk I.irq) a len blk call don fp buf
    fun _ _ e => tcb.decode.suspendT hA I D P B Y hks hcap (e.trans hl)

end Fl4ProofsA64.P1.W7.R.ST
