import Fl4ProofsA64.P1.S1aActClose
import Fl4ProofsA64.P1.S1aActCall
import Fl4ProofsA64.P1.S1aKsbHi
import Fl4ProofsA64.P3.Stage3DecErrKeepA
import Fl4ProofsA64.P3.DelScStallA

/-!
P1 (aarch64, Wave 36 slot 1): **the failing `Send` / `NBSend` / `Call`** as one entry of the run.

* **`InvFail`**: at the post-prefix state, the invocation fails: the cap lookup fails, the extra-cap lookup fails, or `decode_invocation`
  returns an `Err` other than `Preempted`, whatever the cap.
* **`syscall.handle_invocation.fail`**: it returns `Ok`, keeps the chain and the kernel base, `SchedAct` and [J] `RunVcpuInv`
  (a blocking lookup failure goes to `handle_fault`; a failed `Call` goes to `reply_error`; a decode `Err` changes no word).
* **`syscall.syscall.invFail.entD`**: the entry, from the start-state facts to the exit state with the chain.

**Not covered**: a *successful* invocation of a cap type or label with no arm; a decode that returns `Preempted`; a failing send phase of
`ReplyRecv` / `NBSendRecv` / `NBSendWait`; a caller in `TS_RUNNING_VM`; a decode `Err` on the x86-only cap kinds `PageDirectory`, `Pdpt`,
`IoPortControl`, `IoPort`, `TdxControl`.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` and `stA cur ≠ TS_RUNNING_VM` at the start; per run `BudgetSuff`, the clear trap flag and
`InvFail` (its `DecStay` is a condition on the cap kind only); [P] `hCs : ∀ c ∈ Cs, c.val < numNodes` and `h1 : numNodes = 1` (single-core platform; with
the chain they give the stalls of the Thread, SchedContext and VCPU decoders). No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The cap kinds whose decode `Err` is covered**: all A64 kinds.  Not covered: the x86-only kinds `PageDirectory`, `Pdpt`, `IoPortControl`,
`IoPort`, `TdxControl`.  A condition on the kind only. -/
def DecStay (cap : capability.Cap) : Prop :=
  Fl4ProofsA64.P3.NonArchA cap ∨ cap = .IrqControl ∨ Fl4ProofsA64.P3.ReplyErr.ArchKCapA cap

/-- **At one core the chain gives the remote stall of a TCB of the heap**: it leaves the store.  [P] `hCs`, `h1` (single core). -/
theorem smp.remote_tcb_stall.stayCD {s : S} (D : CD Ub s) (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) {t : U64} (ht : t ∈ H.tcbs) (b : A) :
    smp.remote_tcb_stall st ar s b t = ok (s, b) := by
  obtain ⟨Q, R, q⟩ := D.ch.blk.1
  have eqc : ∀ c ∈ Cs, c = L.cpu s := fun c hc => by
    have a1 := hCs c hc
    have a2 := hCs _ q.cur
    apply UScalar.eq_of_val_eq; omega
  have eR : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
  refine Fl4ProofsA64.P3.stall_localA b (q.tcbs t ht) (eqc _ (q.aff t ht)) fun w hw hw0 => ?_
  have hwV : w ∈ Vc := by
    rcases D.I.vty.bnd t ht with h | h <;> rw [hw] at h
    · exact absurd h hw0
    · exact h
  rcases (D.I.vty.obj w hwV).2.2 with h | h <;> rw [eR] at h
  · exact Or.inl h
  · exact Or.inr (eqc _ (q.aff _ h))

/-- **A guarded stall of a word that is `0` or a TCB of the heap** leaves the store (as above). -/
theorem smp.remote_tcb_stall.stayCD0 {s : S} (D : CD Ub s) (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) {t : U64} (ht : t = 0#u64 ∨ t ∈ H.tcbs) (b : A) :
    (if t != 0#u64 then smp.remote_tcb_stall st ar s b t else ok (s, b)) = ok (s, b) := by
  by_cases h0 : t = 0#u64
  · rw [if_neg (by simp [h0])]
  · rw [if_pos (by simpa using h0)]
    exact smp.remote_tcb_stall.stayCD D hCs h1 (ht.resolve_left h0) b

/-- **At one core the chain gives the VCPU stall**: it leaves the store for every VCPU of `Vc`.  [P] `hCs`, `h1` (single core). -/
theorem vcpu.stall_vcpu.stayCD (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {v : U64} (hv : v ∈ Vc) : vcpu.stall_vcpu st ar s a v ⦃ r => r.1 = s ⦄ := by
  have o := D.I.vty.obj v hv
  unfold vcpu.stall_vcpu
  simp only [lift, bind_ok, L.read_eq]
  rw [smp.remote_tcb_stall.stayCD0 D hCs h1 o.2.1, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok, L.read_eq]
  rw [smp.remote_tcb_stall.stayCD0 D hCs h1 o.2.2, bind_ok]
  simp only [uncurry_apply_pair]
  exact WP.spec_bind (hA.vcpu_flush _ v) fun _ _ => (WP.spec_ok _).2 rfl

/-- **A decode `Err` other than `Preempted` leaves the store** (the three families of `DecStay`). -/
theorem syscall.decode_invocation.stay (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len : U64) (slot : obj.Slot)
    (cap : capability.Cap) (blk call don fp : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (h : DecStay cap) (hsn : Fl4ProofsA64.P3.NonArchA cap → Fl4ProofsA64.P3.StallSitesA st ar s a cap)
    (hst : ∀ v, cap = .Vcpu v → vcpu.stall_vcpu st ar s a v ⦃ r => r.1 = s ⦄) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∀ x, r = .Err x → x ≠ error.Exc.Preempted → s' = s ⦄ := by
  rcases h with hn | rfl | hk
  · refine WP.spec_mono (Fl4ProofsA64.P3.syscall.decode_invocation.errKA hA s a lbl len slot cap blk call don fp buf extra hn (hsn hn))
      fun r k => ?_
    obtain ⟨r, s', a'⟩ := r
    intro x hx hne
    exact (Prod.mk.inj (k x hx hne)).1
  · unfold syscall.decode_invocation
    step with sched.cur_thread.spec as ⟨ct, ect⟩
    try dsimp only
    refine WP.spec_mono (Fl4ProofsA64.P3.interrupt.decode_irq_control.errKA hA s a (fun _ => True) trivial
      (fun irq dev ev cpu => hA.msi_map _ irq dev ev cpu) lbl len slot buf extra) fun r k => ?_
    obtain ⟨r, s', a'⟩ := r
    intro x hx hne
    exact (k x hx hne).1
  · refine WP.spec_mono (Fl4ProofsA64.P3.ReplyErr.syscall.decode_invocation.errKArchA (AR := fun _ (_ : Unit) => True)
      (hw := ()) hA s a trivial lbl len slot cap blk call don fp buf extra
      (fun v e => WP.spec_mono (hst v e) fun r h => ⟨h, trivial⟩) hk) fun r k => ?_
    obtain ⟨r, s', a'⟩ := r
    intro x hx hne
    exact (k x hx hne).1

variable (st ar) in
/-- **The invocation of the current thread fails at `s`** (module docstring). -/
def InvFail (s : S) (a : A) (blk call : Bool) : Prop :=
  ∃ cptr info, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr ∧ msg.msg_info st s (L.curW s) = ok info ∧
    ((∃ lf, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Err lf)) ∨
     ∃ r1 cap buf, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
       obj.Slot.cap st r1.slot s = ok cap ∧ msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
       ((∃ f, ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Err f)) ∨
        ∃ e x s' a', ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) ∧
          DecStay cap ∧
          syscall.decode_invocation st ar s a info.label (Fl4ProofsA64.P3.msgLenA info buf) r1.slot cap blk call call false buf e
            = ok (core.result.Result.Err x, s', a') ∧ x ≠ error.Exc.Preempted))

/-- **`handle_invocation` on a failing invocation** (module docstring). -/
theorem syscall.handle_invocation.fail (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk call : Bool) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hc : CanBlock st H.tcbs Ac s (L.curW s))
    (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcp : obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr) (F : InvFail st ar s a blk call)
    (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) :
    syscall.handle_invocation st ar s a call blk call false cptr ⦃ r s' _ =>
      r = core.result.Result.Ok () ∧ KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have D0 : KD Ub s s := S1aKD.refl D
  have Fl : ∀ f : error.Fault, (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r s' _ => r = core.result.Result.Ok () ∧ KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
    intro f
    refine WP.spec_bind (WP.spec_and (faults.handle_fault.chainDK hA a (L.curW s) f D Pz hc hrun hRV)
      (faults.handle_fault.schedRvX hA a (L.curW s) f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks hc hRV hvm hs
        (fun _ => rfl))) ?_
    rintro ⟨s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    exact (WP.spec_ok _).2 ⟨rfl, h.1, h.2.1, h.2.2⟩
  have nf : ∀ b : A, (ok (core.result.Result.Ok (), s, b) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r s' _ => r = core.result.Result.Ok () ∧ KD Ub s s' ∧ SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
    fun _ => (WP.spec_ok _).2 ⟨rfl, D0, hs, hRV⟩
  obtain ⟨cptr', info, hc', ei, F⟩ := F
  obtain rfl : cptr' = cptr := ok_inj_ff (hc'.symm.trans hcp)
  unfold syscall.handle_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  rw [ei]
  simp only [bind_tc_ok, bind_ok]
  rcases F with ⟨lf, er⟩ | ⟨r1, cap, buf, er, ec, eb, F⟩
  · rw [er]
    simp only [bind_tc_ok, bind_ok]
    by_cases hb : blk = true
    · rw [ite_eq_left hb]; exact Fl _
    · rw [ite_eq_right hb]; exact nf _
  rw [er]
  simp only [bind_tc_ok, bind_ok]
  rw [ec]
  simp only [bind_tc_ok, bind_ok]
  rw [eb]
  simp only [bind_tc_ok, bind_ok]
  rcases F with ⟨f, er2⟩ | ⟨e, x, s1, a1, er2, hst, hd, hne⟩
  · rw [er2]
    simp only [bind_tc_ok, bind_ok]
    by_cases hb : blk = true
    · rw [ite_eq_left hb]; exact Fl _
    · rw [ite_eq_right hb]; exact nf _
  rw [er2]
  simp only [bind_tc_ok, bind_ok]
  have hsl : r1.slot ∈ OS := by
    have hct : L.curW s ∈ OS := by
      have := D.I.ts _ hct0 0#u64 (by simp)
      simpa [slotIdx0] using this
    have k := lookup_slotO Pz.ty hct cptr'
    rw [er, WP.spec_ok] at k
    exact k r1 rfl
  have hsv : ∀ v, cap = .Vcpu v → vcpu.stall_vcpu st ar s a v ⦃ r => r.1 = s ⦄ := fun v ev => by
    have k := D.I.vcc r1.slot hsl
    rw [capA_okZ ec] at k
    exact vcpu.stall_vcpu.stayCD hA a D hCs h1 (k v ev)
  have hsn : Fl4ProofsA64.P3.NonArchA cap → Fl4ProofsA64.P3.StallSitesA st ar s a cap := fun _ => by
    refine ⟨fun t ev => ?_, fun sc b ev => ?_⟩
    · have k := (Pz.ty r1.slot hsl).1 cap (by rw [capA_dec, capA_okZ ec])
      exact smp.remote_tcb_stall.stayCD D hCs h1 (k.1.2.2.2.2.2 t ev) a
    · have k := D.ch.sys.sc r1.slot hsl
      rw [capA_okZ ec] at k
      have hS' : sc ∈ H.scs := (k sc b ev).1
      refine ⟨L.mem s (scTcbA sc), eq_of_spec_fd (Fl4ProofsA64.P1.obj.Sc.tcb.spec s sc), smp.remote_tcb_stall.stayCD0 D hCs h1 ?_ a⟩
      by_cases h0 : L.mem s (scTcbA sc) = 0#u64
      · exact Or.inl h0
      · exact Or.inr (D.ch.blk.2.2.1.2.2.yt.1 sc hS' h0)
  have es : s1 = s := by
    have k := syscall.decode_invocation.stay hA s a info.label (Fl4ProofsA64.P3.msgLenA info buf) r1.slot cap blk call call false buf e hst hsn hsv
    rw [hd, WP.spec_ok] at k
    exact k x rfl hne
  rw [es] at hd
  refine WP.spec_bind (Pₘ := fun length => length = Fl4ProofsA64.P3.msgLenA info buf) ?_ fun length hl => ?_
  · unfold Fl4ProofsA64.P3.msgLenA
    split <;> (try split) <;> simp_all
  subst hl
  rw [hd]
  simp only [bind_tc_ok, bind_ok]
  try dsimp only
  cases x with
  | Fault f1 => exact nf _
  | Lookup l1 => exact nf _
  | Preempted => exact absurd rfl hne
  | Sys e2 =>
    cases call
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact nf _
    · simp only [↓reduceIte]
      refine WP.spec_bind (WP.spec_and (WP.spec_and
        (syscall.reply_error.rpwv (L.curW s) e2 D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hc0 D.ch.hks hct0)
        (syscall.reply_error.schedActC (L.curW s) e2 D hct0 hs))
        (syscall.reply_error.run (L.curW s) e2 D hct0 Pz)) ?_
      rintro s2 ⟨⟨P2, h2⟩, -, -, h3⟩
      exact (WP.spec_ok _).2 ⟨rfl, D.ofRpPIK P2, h2, hRV.rvSt h3⟩

/-- **The dispatch of a failing `Send` / `NBSend` / `Call`**. -/
theorem syscall.dispatch_syscall.invFail (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk call : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true ∧ call = false) ∨
      (number = fl4_abi.syscall.SysNBSend ∧ blk = false ∧ call = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true ∧ call = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hc : CanBlock st H.tcbs Ac s (L.curW s))
    (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) (F : InvFail st ar s a blk call)
    (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ∧ SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hcp => ?_
  obtain ⟨-, ec, -⟩ := hcp
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  have k := syscall.handle_invocation.fail hA a cptr blk call D Pz hc hrun hRV hvm hs ec F hCs h1
  have body : (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a call blk call false cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ∧ SchedAct st s3 ⦄ := by
    refine WP.spec_bind k ?_
    rintro ⟨r, s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    unfold syscall.after_invocation
    try dsimp only
    try simp only [bind_tc_ok, bind_ok]
    try dsimp only
    show (do
        let (_, s2, a2) ← (ok (true, s1, a1) : Result (Bool × S × A))
        ok (s2, a2)) ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ∧ SchedAct st s3 ⦄
    simp only [bind_tc_ok, bind_ok]
    try dsimp only
    exact (WP.spec_ok _).2 ⟨h1, h3, h2⟩
  rcases hnum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
    exact body

set_option maxHeartbeats 8000000 in
/-- **A failing `Send` / `NBSend` / `Call`, from the start-state facts to the exit state with the chain** (module docstring). -/
theorem syscall.syscall.invFail.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk call : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true ∧ call = false) ∨
      (number = fl4_abi.syscall.SysNBSend ∧ blk = false ∧ call = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true ∧ call = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (fun s2 a2 => InvFail st ar s2 a2 blk call))
    (hCs : ∀ c ∈ Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => InvFail st ar s2 a2 blk call ∧ RunVcpuInv st H.tcbs s2)
    (fun _ _ _ _ _ rv q => ⟨q, rv⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧ InvFail st ar s2 a2 blk call) ∧ SchedAct st s2)
    (fun s2 a2 d Pz2 hU2 k q => by
      obtain ⟨_, -, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      exact ⟨⟨Pz2, CanBlock.ofCur D2.ch.sys D2.ch.blk C2 ni2, Runnable.ne_inactive (C2 ni2).2.1, q.2, k.nvm nvm, q.1⟩,
        SchedAct.ofCurKeep hs k⟩) hR
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SYSCALL_MIN,
        fl4_abi.syscall.SYSCALL_MAX]
  have dsp : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A},
      (SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧ InvFail st ar s2 a2 blk call) → SchedAct st s2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ∧ SchedAct st s3 ⦄ :=
    fun q hs2 D2 => syscall.dispatch_syscall.invFail hA _ hnum D2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 hs2 q.2.2.2.2.2 hCs h1
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (syscall.syscall.gen.chainKD hA a hmm D Pz hP fun q D2 => WP.spec_mono (dsp q.1 q.2 D2) fun r h => by
      obtain ⟨s3, a3⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2.1⟩)
    (syscall.syscall.gen.schedAct hA a hmm D Pz (Q := fun s2 a2 =>
        SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s2 ∧
        L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧ InvFail st ar s2 a2 blk call) hP
      (fun q hsa D2 => WP.spec_mono (dsp q hsa D2) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3)))
    (syscall.syscall.gen.rv hA a hmm D Pz hP fun q D2 => WP.spec_mono (dsp q.1 q.2 D2) fun r h => by
      obtain ⟨s3, a3⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      exact ⟨h.1, h.2.1⟩)) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨⟨Ac', Ub', hs', c, hk⟩, h1, h2⟩, h3⟩ := h
    exact ⟨⟨S1aStepEnt.ofChain c.ch hU hk, h1, h2, h3⟩, Ac', Ub', hs', c⟩

end Fl4ProofsA64.P1.W7.R.ST
