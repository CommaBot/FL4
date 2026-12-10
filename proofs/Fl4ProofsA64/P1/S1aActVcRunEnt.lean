import Fl4ProofsA64.P1.S1aActEntDGen
import Fl4ProofsA64.P1.S1aActCallEnt
import Fl4ProofsA64.P1.S1aActSendEEnt
import Fl4ProofsA64.P1.S1aActVcRun
import Fl4ProofsA64.P1.S1aActVcRunChain
import Fl4ProofsA64.P1.LocalVcpuRun

/-!
P1 (aarch64, A64-P1 Wave-32 slot 2): **`SysCall` on a VCPU cap with label `ARMVCPURun` (the entry into a guest), from the start-state facts.**

* **`syscall.decode_invocation.vcRun_eq`**: at a `Vcpu` cap and label `ARMVCPURun`, `decode_invocation` is `vcpu::decode_run`.
* **`KDec.ofVr`**: the chain decode hook over `vcpu.decode_run.chainDA` (the fixed-`Ac` exit, `S1aEntryStagesA` / `S1aActVcRunChain`).
* **`VrArm.caRun`**, **`InvDec.ofVrC`**: `CaRun` and the decode hook (`call = true`); `SchedAct` at the decode comes from `DecPre`
  (`run`, `cb.nq`, `cb.nr`), `RunVcpuInv` from `vcpu.decode_run.act`, `r ≠ Err Preempted` from `lvr_decode_run_np`.
* **`syscall.syscall.callVcRun.entBA`** / **`.entCA`** / **`.entD`**: `callGen.entBA` / `.entCA` / `.entD` over the arm fact `VrArm`.

**Exit** (`.entD`): the caller is in `TS_RUNNING_VM` (`decode_run` sets it), which `CurRun` allows (`Runnable`); the next entry from such a
state is one without the `nvm` condition. That the guest runs (and its VM exit writes the VCPU object) is a user-step extension, not
modelled here.

**`[V?]` (no witness)**: `VrArm` (a `Vcpu` cap at the invoked slot with label `ARMVCPURun`, lookups succeed), `DecPre` at a `Vcpu` cap
(`S2` has no VCPU object), the entry's `hpre`. No `[S]`; [P] `P0.ArchTotal`, [J] `RunVcpuInv`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
set_option quotPrecheck false in
local notation "ED" s':max =>
  ((S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
    ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s')

/-! ## The arm -/

/-- **The covered cap and label**: a `Vcpu` cap invoked with `ARMVCPURun`. -/
def SnArmVr (cap : capability.Cap) (lbl : U64) : Prop := ∃ vc, cap = .Vcpu vc ∧ lbl = fl4_abi.label.ARMVCPURun

variable (st) in
/-- **The VCPU-run arm** `[V?]`: the lookups give a `Vcpu` cap and the label is `ARMVCPURun`. -/
def VrArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 vc buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Vcpu vc) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    info.label = fl4_abi.label.ARMVCPURun ∧ msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e)

theorem InvLk.ofVr {s : S} {cptr : U64} (h : VrArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, vc, buf, info, e, h1, h2, h3, -, h4, h5⟩ := h
  exact ⟨r1, _, buf, info, e, h1, h2, h3, h4, h5⟩

theorem SnDecL.ofVr {s : S} {cptr : U64} (h : VrArm st s cptr) : SnDecL st SnArmVr XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', vc, buf', info', e', hlk, hcap, hinfo, hl, -⟩ := h
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hinfo; cases ok_inj_ff hinfo
  exact ⟨⟨vc, rfl, hl⟩, trivial⟩

/-! ## `decode_invocation` at the arm -/

theorem syscall.decode_invocation.vcRun_eq {s : S} (a : A) (len : U64) (slot : obj.Slot) (vc : U64) (blk call don fp : Bool)
    (buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPURun len slot (.Vcpu vc) blk call don fp buf ex =
      vcpu.decode_run st ar s a vc len call buf := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact lvr_decode_eq ar s a len vc call buf ex

/-- **`vcpu::decode_run` never returns `Err Preempted`**, as a triple. -/
theorem vcpu.decode_run.np (hA : P0.ArchTotal ar) (s : S) (a : A) (vc len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_run st ar s a vc len call buf ⦃ r _ _ => r ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  have h0 := P0.vcpu.decode_run.p0 st ar s a vc len call buf L.total hA
  obtain ⟨⟨r, s', a'⟩, hm⟩ : ∃ y, vcpu.decode_run st ar s a vc len call buf = ok y := by
    revert h0; cases vcpu.decode_run st ar s a vc len call buf <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]
  rw [hm, WP.spec_ok]
  exact lvr_decode_run_np ar hm

theorem KDec.ofVr (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDecFull st SnArmVr XnoneG H Cs OS U Ac s cptr) (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨⟨vc, hcv, hl⟩, DP, Pp', -⟩ := hDec r1 cap buf info e er ec ei eb er2
  subst hcv
  rw [hl, syscall.decode_invocation.vcRun_eq]
  refine WP.spec_mono (vcpu.decode_run.chainDA hA D DP Pp' ec a length call buf) fun r h => ?_
  obtain ⟨x, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨Ub', hs, C, k, -⟩ := h
  exact ⟨Ub', hs, C, k⟩

set_option maxHeartbeats 8000000 in
/-- **The decode of the arm: the chain, `SchedAct`, `RunVcpuInv`, `SysPlace`, no preemption** (shared by `caRun` and the hook). -/
theorem syscall.decode_invocation.vcRun_post (hA : P0.ArchTotal ar) {s : S} {vc : U64} (D : CD Ub s)
    (DP : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMVCPURun len slot (.Vcpu vc) blk call don fp buf extra
      ⦃ r s1 _ => r ≠ core.result.Result.Err error.Exc.Preempted ∧ SchedAct st s1 ∧ RunVcpuInv st H.tcbs s1 ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
        S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1 ⦄ := by
  rw [syscall.decode_invocation.vcRun_eq]
  have hs : SchedAct st s := fun _ _ => ⟨DP.run, DP.cb.nq, DP.cb.nr⟩
  have hvc : vc ∈ Vc := D.I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  refine WP.spec_mono (WP.spec_and (vcpu.decode_run.np hA s a vc len call buf)
    (WP.spec_and (vcpu.decode_run.act hA D.I DP P D.ch.sys hcap a len call buf hs DP.rv)
      (vcpu.decode_run.chainDA hA D DP P hcap a len call buf))) fun r h => ?_
  obtain ⟨x, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hnp, ⟨hsa, hrv⟩, Ub', hsub, C, k, ok'⟩ := h
  exact ⟨hnp, hsa, hrv, P.keepO ok' k, Ub', hsub, C, k⟩

set_option maxHeartbeats 8000000 in
/-- **`CaRun` holds on the arm**. -/
theorem VrArm.caRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (harm : VrArm st s cptr) : CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, vc, buf, info, e, hlk, hcap, hinfo, hl, hbuf, hex⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo
    hbuf hex fun length => ?_)
  rw [hl]
  refine WP.spec_mono (syscall.decode_invocation.vcRun_post hA D Dp Pp' hcap a length true true true false buf) fun r h => ?_
  obtain ⟨x, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hnp, -, hrv, hP, hk⟩ := h
  exact ⟨fun e1 he h2 => hnp (by rw [he, h2]), hP, hrv, hk⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the arm, `SysCall` shape**. -/
theorem InvDec.ofVrC (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hLk : LkDec st H Cs OS U Ac s cptr) (harm : VrArm st s cptr) : ID Ub s a cptr true true true false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', vc, buf', info', e', hlk, hcap, hinfo, hl, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hinfo; cases ok_inj_ff hinfo
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  rw [hl]
  refine WP.spec_mono (syscall.decode_invocation.vcRun_post hA D Dp Pp' ec a length true true true false buf) fun r h => ?_
  obtain ⟨x, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hnp, hsa, -, -, hk⟩ := h
  refine ⟨hk, hsa, hnp, fun _ e2 he => ?_⟩
  obtain ⟨Ub1, -, D1, -⟩ := hk
  exact syscall.reply_error.schedActC (Ac := Ac) (L.curW s) e2 D1 hct hsa

/-! ## The entry -/

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the arm: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callVcRun.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecFull st SnArmVr XnoneG H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2
      (Dec := fun s c => SnDecFull st SnArmVr XnoneG H Cs OS U Ac s c) hQ (fun _ h => KDec.ofVr hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 16000000 in
/-- **`SysCall` on the arm keeps `SchedAct` and gives `CurRun`**, from the start-state facts. -/
theorem syscall.syscall.callVcRun.entBA (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → VrArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.callGen.entBA hA a D Pz hU hC ni nvm hRV (G := SnArmVr)
    (Dec := fun s c => SnDecFull st SnArmVr XnoneG H Cs OS U Ac s c) (Arm := fun s c => VrArm st s c) hpre
    (fun h => SnDecL.ofVr h) (fun h => h) (fun h => InvLk.ofVr h)
    (fun D2 Pz2 hLk2 _ harm => VrArm.caRun hA D2 Pz2 hLk2 harm)
    (fun h => syscall.syscall.callVcRun.entK hA a D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofVr hA D2 h _ _ _ _)
    (fun D2 _ h harm => InvDec.ofVrC hA D2
      (fun r1 cap buf info e x1 x2 x3 x4 x5 => let y := h r1 cap buf info e x1 x2 x3 x4 x5; ⟨y.2.1, y.2.2.1⟩) harm)

set_option maxHeartbeats 16000000 in
/-- **The entry with the chain at the exit.** After it the current thread is in `TS_RUNNING_VM` (module docstring). -/
theorem syscall.syscall.callVcRun.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st fun s c => VrArm st s c)) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ED s' ⦄ :=
  syscall.syscall.callGen.entD hA a D Pz hU hC ni nvm hRV (G := SnArmVr)
    (Dec := fun s c => SnDecFull st SnArmVr XnoneG H Cs OS U Ac s c) (Arm := fun s c => VrArm st s c) hpre
    (fun h => SnDecL.ofVr h) (fun h => h)
    (fun D2 Pz2 hLk2 _ harm => VrArm.caRun hA D2 Pz2 hLk2 harm)
    (fun D2 h _ _ _ _ => KDec.ofVr hA D2 h _ _ _ _)
    (syscall.syscall.callVcRun.entBA hA a D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
