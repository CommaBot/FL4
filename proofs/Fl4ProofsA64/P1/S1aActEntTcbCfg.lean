import Fl4ProofsA64.P1.S1aActEntTcbCfgAct
import Fl4ProofsA64.P1.S1aActEntTcbWrCall
import Fl4ProofsA64.P1.S1aSeamCfgKD
import Fl4ProofsA64.P1.S1aSeamCfgPost

/-!
P1 (aarch64, Wave 36 slot 2, leaf 3b): **TCB `Configure` over `Null` old slots as a D-layer arm** (the pieces that do not depend on the family's gate; the family's `TcbGate.cfg` / `TcbArm.cfg` cases use them).

* **`SnArmCfg`**, **`XCfg`**, **`CfgArm st H s cptr`**: the lookups succeed on a `Thread` cap, the label is `TCBConfigure`, and the arm's per-run conditions (its domain), **[V?]**: the old CSpace-root, VSpace-root and IPC-buffer slots of
  the target hold `Null`, and the caller's entry word **`X4` (message word 2, the buffer address) is `0`** (Configure with no IPC buffer; `msg.syscall_arg.two`: `msg.syscall_arg … 2` reads that word for every buffer, and the arm derives the `∀`-buffer form from it).
* **`CfgArm.snRun` / `.caRun`** (`cfg_post`'s `E := True` instance through `run_of_dec`), **`InvDec.ofCfg`** (`cfg_postE` with `E := SchedAct`, the step hooks of `S1aActEntTcbCfgAct`).

Premises: [P] `P0.ArchTotal`, `ArchPlat`; **[V?]** the arm's per-run conditions (its domain): the `Null` slots and the buffer word (inside `CfgArm`); [J] `RunVcpuInv` at the start. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The label gate of `Configure`.** -/
def SnArmCfg (cap : capability.Cap) (lbl : U64) : Prop :=
  ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBConfigure

variable (st) in
/-- **`Configure`'s tail fact** (label-guarded): the old CSpace-root, VSpace-root and IPC-buffer slots hold `Null`, and the message's buffer-address word is `0`. -/
def XCfg (s : S) (cap : capability.Cap) (lbl : U64) : Prop :=
  ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBConfigure →
    capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null ∧ capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null ∧
    capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null ∧ L.mem s (Fl4ProofsA64.P3.regWA (L.curW s) layout.reg.X4) = 0#u64

variable (st) in
/-- **The arm** (module docstring). -/
def CfgArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 t buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Thread t) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
    info.label = fl4_abi.label.TCBConfigure ∧
    capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null ∧ capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null ∧
    capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null ∧ L.mem s (Fl4ProofsA64.P3.regWA (L.curW s) layout.reg.X4) = 0#u64

/-- **`CfgArm` gives the lookups.** -/
theorem InvLk.ofCfg {s : S} {cptr : U64} (h : CfgArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, t, buf, info, e, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨r1, .Thread t, buf, info, e, h1, h2, h3, h4, h5⟩

/-- **`msg.syscall_arg` at index 2 reads register `X4`, whatever the buffer is** (`2 < N_MSG_REGISTERS`). -/
theorem msg.syscall_arg.two (s : S) (t buf : U64) :
    msg.syscall_arg st s t buf 2#u64 = ok (L.mem s (Fl4ProofsA64.P3.regWA t layout.reg.X4)) := by
  unfold msg.syscall_arg
  simp only [show (2#u64 < msg.N_MSG_REGISTERS) = True from by simp [msg.N_MSG_REGISTERS], ite_true]
  simp only [msg.msg_register, Aeneas.Std.bind_ok, show (2#u64 = 0#u64) = False from by decide,
    show (2#u64 = 1#u64) = False from by decide, ite_false, ite_true]
  unfold obj.Tcb.reg Fl4ProofsA64.P3.regWA
  simp only [lift, bind_ok, L.read_eq]

/-- **The buffer-address word is `0` as `tcb.arg`** (the arm's `X4` word fact: `msg.syscall_arg … 2` is that word for every buffer). -/
theorem tcb.arg.zero_of {s : S} (hbf : L.mem s (Fl4ProofsA64.P3.regWA (L.curW s) layout.reg.X4) = 0#u64)
    (len buf : U64) (call : Bool) (slot' : obj.Slot) (extra' : Aeneas.Std.Array obj.Slot 3#usize) :
    tcb.arg st s { length := len, buf, call, slot := slot', extra := extra' } 2#u64 = ok 0#u64 := by
  unfold tcb.arg
  rw [cur_thread_ok, bind_ok, msg.syscall_arg.two, hbf]

/-- **`cfg_postE` at `E := True`.** -/
theorem syscall.decode_invocation.cfg_postT (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : capA st s (slotIdx t layout.tcb.SLOT_CTABLE) = .Null)
    (hv : capA st s (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hb : capA st s (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBConfigure) (len : U64) (blk call don fp : Bool) (buf : U64)
    (hbuf0 : tcb.arg st s { length := len, buf, call, slot, extra } 2#u64 = ok 0#u64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      NPe r ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ∧ RunVcpuInv st H.tcbs s' ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.cfg_postE hA hPl D Dp P hc hv hb a hl len blk call don fp buf hbuf0
    (E := fun _ => True) trivial (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)) fun r h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **`handle_invocation` on the `Configure` arm, `Send` / `NBSend` shape.** -/
theorem syscall.handle_invocation.cfg.run (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} (a : A) (cptr : U64) (blk don : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : CfgArm st s cptr) :
    syscall.handle_invocation st ar s a false blk don false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl, hc, hv, hb, hbf⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  exact syscall.handle_invocation.run_of_dec a cptr blk don D Pz hlk hcap hinfo hbuf hex fun length =>
    syscall.decode_invocation.cfg_postT hA hPl D Dp Pp' hc hv hb a hlbl length blk false don false buf
      (tcb.arg.zero_of hbf length buf false r1.slot e)

/-- **`SnRun` holds on the `Configure` arm** (`Send` / `NBSend` shape). -/
theorem CfgArm.snRun (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hDec : LkDec st H Cs OS U Ac s cptr) (harm : CfgArm st s cptr) :
    SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.cfg.run hA hPl a cptr blk false D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

/-- **`CaRun` holds on the `Configure` arm.** -/
theorem CfgArm.caRun (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (hK : KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr true true true false)
    (harm : CfgArm st s cptr) : CaRun st ar H Cs OS Ac extra slot s a cptr := by
  obtain ⟨r1, t, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl, hc, hv, hb, hbf⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  refine CaRun.of_run (syscall.handle_invocation.run_of_decC (extra' := e) (slot' := r1.slot) a cptr D Pz hlk hcap hinfo hbuf hex
    fun length => ?_)
  exact WP.spec_mono (KDec.and_post hK hlk hcap hinfo hbuf hex length
    (syscall.decode_invocation.cfg_postT hA hPl D Dp Pp' hc hv hb a hlbl length true true true false buf
      (tcb.arg.zero_of hbf length buf true r1.slot e)))
    fun r h => by
    obtain ⟨_, _, _⟩ := r; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the `Configure` arm** (any `call` / `blk` / `don`): `cfg_postE` with `E := SchedAct`; the chain at the exit is the caller's `hK`. -/
theorem InvDec.ofCfg (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s)
    (hDec : LkDec st H Cs OS U Ac s cptr) (call blk don : Bool)
    (hK : KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don false)
    (hs : SchedAct st s) (harm : CfgArm st s cptr) :
    InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv hPl.ipa ia ie Ac K Ty s a cptr call blk don false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  have KD := hK r1 cap buf info e length er ec ei eb er2
  obtain ⟨r1', t, buf', info', e', hlk, hcap, hi, hb', he, hl, hc, hv, hbs, hargs⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  rw [ei] at hi; cases ok_inj_ff hi
  have ht : t ∈ H.tcbs := Dp.cap.2.1 t rfl
  refine WP.spec_mono (WP.spec_and KD
    (syscall.decode_invocation.cfg_postE hA hPl D Dp Pp' hc hv hbs a hl length blk call don false buf
      (tcb.arg.zero_of hargs length buf call r1.slot e)
      (E := SchedAct st) hs
      (fun s1 a1 er1 h1 hksb vk ds hk e0 => CfgAct.stall hA Dp er1 e0)
      (fun Ty' s1 s2 er1 h1 vk os R hk e0 => CfgAct.restart h1 er1 e0)
      (fun index Ty' s2 s3 a2 a3 nc src r hidx e0 R2 B2 hnull hsrc hnc er3 R3 B3 F ha hst hk =>
        CfgAct.install B2 F ha e0)
      (fun Ty' x y a2 a3 r e0 R B hnull er4 R' B' hfr => CfgAct.bufdel hnull er4 e0)
      (fun x y e0 B hk1 hk2 vk os er5 B' => CfgAct.setbuf B ht er5 e0)
      (fun x y e0 B hk1 hk2 vk os er7 B' => CfgAct.resched B er7))) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hnp, -, -, -, hE⟩ := h
  exact ⟨hk, hE, fun h => hnp _ h rfl, fun hc' e2 _ => by cases hc'; exact InvDec.replyC D hk hE e2⟩

end Fl4ProofsA64.P1.W7.R.ST
