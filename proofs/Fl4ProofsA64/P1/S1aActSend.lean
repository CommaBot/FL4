import Fl4ProofsA64.P1.S1aActInv

/-!
P1 (aarch64, A64-P1 Wave-28 slot 1): **`SchedAct` through the `Send` / `NBSend` entry on the `SnArm` gate** (Notification signal).

* **`syscall.decode_invocation.rejected_ne`**: a rejected invocation does not return `Preempted` (`rejected_eq` gives only the state;
  its case script is repeated with this conclusion).
* **`syscall.decode_invocation.sendArm.act`**: on every `SnArm` cap the decode keeps `SchedAct` and does not return `Preempted`;
  a Notification cap with the send right returns `Ok` (`send_signal.schedAct`; the other arms write nothing).
* **`InvDec.ofSn`**: the decode hook of `S1aActInv` from `SnDec`; in the call shape, for the Notification signal arm.
* **`syscall.syscall.send.entA`**: `send.entR`'s premises, `SchedAct s` and, for the blocking `Send`, `SnLk` (the lookups succeed at the
  decode state) give `S1aStepEnt`, `SchedAct` and `CurRun` at the exit. `SnLk` is needed because a failed lookup of a blocking send runs
  `handle_fault`, which has no `SchedAct` lemma yet.
* **`syscall.syscall.send.entB`**: the same gate with `CurRun`, `idle ≠ cur`, `STATE cur ≠ RUNNING_VM` and [J] `RunVcpuInv` at the
  start; per run: the clock and flag facts, the cap gate, `SnRunR` and, blocking, the lookups.
* **`syscall.syscall.send.entBN`**: on the Notification signal arm (`NtfnArm`) only the clock and flag facts and the arm are left.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv`; `SchedAct s` / `CurRun s` (state facts). No `[S]`. New file only.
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

/-- **A rejected invocation does not return `Preempted`** (`rejected_eq`'s case script). -/
theorem syscall.decode_invocation.rejected_ne (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hc : obj.Slot.cap st slot s = ok cap)
    (src : slot ∈ OS) (B : SysL st H Cs OS ia ie s) (a : A) {lbl : U64} (hr : DecArmRej cap lbl)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r _ _ =>
      r ≠ core.result.Result.Err error.Exc.Preempted ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  rcases hr with ⟨p, m, x, rfl⟩ | ⟨p, b, c, d, rfl, h⟩ | ⟨irq, rfl, h1, h2, h3⟩ |
    ⟨fp', fsz, fr, fd, fm, fe, fa, fv, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨p, m, x, v, rfl, h1, h2⟩ |
    ⟨rfl, h⟩ | ⟨p, b, rfl, h⟩ | ⟨v, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨rfl | rfl, h⟩ | ⟨f, l, o, rfl⟩
  · simp [vspace.decode, cur_thread_ok, error.illegal, WP.spec_ok]
  · cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte, cnode.decode]
      rcases h with h | h
      · simp [h, error.illegal, WP.spec_ok]
      · by_cases h' : lbl < fl4_abi.label.CNodeRevoke
        · simp [h', error.illegal, WP.spec_ok]
        · simp [h', h, error.illegal, WP.spec_ok]
    · simp [WP.spec_ok]
  · simp [interrupt.decode_irq_handler, cur_thread_ok, h1, h2, h3, error.illegal, WP.spec_ok]
  · simp [vspace.decode, vspace.decode_frame, vspace.as_frame, vspace.is_cache_label, cur_thread_ok, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, error.illegal, WP.spec_ok]
  · simp [vspace.decode, vspace.decode_page_table, cur_thread_ok, h1, h2, error.illegal, WP.spec_ok]
  · simp [vspace.decode, cur_thread_ok, h, error.illegal, WP.spec_ok]
  · simp [vspace.decode, cur_thread_ok, h, error.illegal, WP.spec_ok]
  · simp [vcpu.decode, h1, h2, h3, h4, h5, h6, h7, h8, error.illegal, WP.spec_ok]
  · have e : lbl ≠ fl4_abi.label.X86IOPortControlIssue := by
      simp only [fl4_abi.label.X86IOPortControlIssue]; exact label_ne_max h
    simp [ioport.decode_control, e, error.illegal, WP.spec_ok]
  · have e1 : lbl ≠ fl4_abi.label.X86TdxControlGetReport := by
      simp only [fl4_abi.label.X86TdxControlGetReport]; exact label_ne_max h
    have e2 : lbl ≠ fl4_abi.label.X86TdxControlExtendRTMR := by
      simp only [fl4_abi.label.X86TdxControlExtendRTMR]; exact label_ne_max h
    have e3 : lbl ≠ fl4_abi.label.X86TdxControlGetQuote := by
      simp only [fl4_abi.label.X86TdxControlGetQuote]; exact label_ne_max h
    simp only [tdx.decode]
    refine WP.spec_bind (hA.tdx_active a) fun act _ => ?_
    cases act <;> simp [e1, e2, e3, error.illegal, WP.spec_ok]
  · have bad := B.ci slot src
    rw [show capA st s slot = .IoPort f l o from okinj ((capA_eq s slot).symm.trans hc)] at bad
    exact (bad.2.2 f l o rfl).elim

/-- A Notification cap with the send right. -/
def NtfnSend (cap : capability.Cap) : Prop := ∃ nn b rv, cap = .Notification nn b true rv

set_option maxHeartbeats 4000000 in
/-- **The `SnArm` decode keeps `SchedAct`** (module docstring). -/
theorem syscall.decode_invocation.sendArm.act (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (D : CD Ub s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64} (hc : SnArm cap lbl) (len : U64)
    (blk call don fp : Bool) (buf : U64) (hs : SchedAct st s) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s1 _ =>
      SchedAct st s1 ∧ r ≠ core.result.Result.Err error.Exc.Preempted ∧
      (NtfnSend cap → r = core.result.Result.Ok ()) ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  rcases hc with ⟨nn, b, sd, rv, rfl⟩ | hn | hr
  · cases sd
    · unfold syscall.decode_invocation
      rw [cur_thread_ok, bind_ok]
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨hs, by simp, ?_⟩
      rintro ⟨_, _, _, e⟩
      cases e
    · obtain ⟨hn, hH⟩ := Dp.cap.1.2.1 nn b true rv rfl
      unfold syscall.decode_invocation
      rw [cur_thread_ok, bind_ok]
      dsimp only
      rw [ite_eq_left rfl]
      have q := Dp.bxi.blk.1.choose_spec.choose_spec
      refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restart_blk (Es := ∅) s _ Dp.bxi.blk hct
        (runnable_ok Dp.run).1 (runnable_ok Dp.run).2)
        (sched.set_thread_state.schedAct s _ sched.TS_RESTART q hct hs)) ?_
      rintro s1 ⟨⟨h1, -, -, kt1⟩, hs1⟩
      refine WP.spec_bind (notification.send_signal.schedAct hA s1 a nn b h1 hn hH
        (fun y hy hb => (Dp.rv.restart kt1 (Dp.rv.zero hct Dp.nvm)).blocked hy hb) hs1) ?_
      rintro ⟨s2, a2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      exact (WP.spec_ok _).2 ⟨h2, by simp, fun _ => rfl⟩
  · have nns : ¬ NtfnSend cap := by
      rintro ⟨nn, b, rv, rfl⟩
      rcases hn with h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
    refine WP.spec_mono (WP.spec_and (syscall.decode_invocation.nop_eq (st := st) (ar := ar) (s := s) (extra := extra)
      (slot := slot) hn a lbl len blk call don fp buf)
      (show syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r _ _ =>
          r ≠ core.result.Result.Err error.Exc.Preempted ⦄ by
        unfold syscall.decode_invocation
        rw [cur_thread_ok, bind_ok]
        rcases hn with rfl | ⟨x, y, z, rfl⟩ | ⟨p, b, r, g, gr, rfl⟩ <;> simp [WP.spec_ok])) fun r h => ?_
    obtain ⟨r, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨hs, h, fun x => absurd x nns⟩
  · have nns : ¬ NtfnSend cap := by
      rintro ⟨nn, b, rv, rfl⟩
      simp [DecArmRej] at hr
    refine WP.spec_mono (WP.spec_and (syscall.decode_invocation.rejected_eq hA hcap Pz.src D.ch.sys a hr len blk call
      don fp buf) (syscall.decode_invocation.rejected_ne hA hcap Pz.src D.ch.sys a hr len blk call don fp buf))
      fun r h => ?_
    obtain ⟨r, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨hs, h, fun x => absurd x nns⟩

/-- **The decode hook from `SnDec`**; the call shape needs the Notification signal arm. -/
theorem InvDec.ofSn (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s)
    (hDec : SnDec st H Cs OS U Ac s cptr) (hs : SchedAct st s) (call blk don fp : Bool)
    (hcall : call = true → NtfnArm st s cptr) :
    InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  refine WP.spec_mono (WP.spec_and (KDec.ofSn hA D hDec call blk don fp r1 cap buf info e length er ec ei eb er2)
    (syscall.decode_invocation.sendArm.act hA D Dp Pp' ec a hsn length blk call don fp buf hs)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, hsa, hnp, hok⟩ := h
  refine ⟨hk, hsa, hnp, fun hc e2 he => ?_⟩
  obtain ⟨r1', nn, b, rv, buf', info', e', hlk, hcap', -⟩ := hcall hc
  rw [er] at hlk
  cases ok_inj_ff hlk
  rw [ec] at hcap'
  rw [hok ⟨nn, b, rv, ok_inj_ff hcap'⟩] at he
  cases he

variable (st) in
/-- **A blocking send's lookups succeed** at the decode state. -/
def SnLk (blk : Bool) (s : S) : Prop :=
  blk = true → ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr → InvLk st s cptr

set_option maxHeartbeats 16000000 in
/-- **The `Send` / `NBSend` entry keeps `SchedAct` and gives `CurRun`** on the `SnArm` gate (module docstring). -/
theorem syscall.syscall.send.entA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SnQR st ar (fun s c => SnDecMinX' st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot blk s2 a2 ∧
            SnLk st blk s2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have h0 : SnPreR st ar (fun s c => SnDecMinX' st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot blk s a :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1⟩⟩
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (SnQG st ar (fun s c => SnDec st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s2 a2 ∧
      SnLk st blk s2) ∧ SchedAct st s2)
    (fun s2 a2 d Pz2 hU2 k hq => ⟨⟨fun cptr hc => by
      obtain ⟨x, y, z⟩ := hq.1 cptr hc
      obtain ⟨_, _, D2⟩ := d
      have m := SnDecMinX'.toMinX D2 Pz2 x
      exact ⟨SnDecFull.toSn (SnDecMinX.toFull D2 Pz2 hU2 m), y,
        z.elim (fun h => h.snRun hA D2 Pz2 (LkDec.ofMinX D2 Pz2 hU2 m)) id⟩, hq.2⟩,
      SchedAct.ofCurKeep hs k⟩) hpre
  refine WP.spec_mono (WP.spec_and (syscall.syscall.send.entR hA a hnum D Pz h0 hU)
    (syscall.syscall.gen.schedAct hA a (syscall.send_range hnum) D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_)
      (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  refine WP.spec_mono (WP.spec_and (syscall.dispatch_syscall.sendGen.chainDK hA a2 hnum D2
      (Dec := fun s c => SnDec st H Cs OS U Ac s c) hQ.1 (fun _ h => KDec.ofSn hA D2 h _ _ _ _))
    (syscall.dispatch_syscall.sendGen.schedAct a2 hnum D2 hsa fun cptr hc =>
      ⟨fun hb => hQ.2 hb cptr hc,
        InvDec.ofSn hA D2 (hQ.1 cptr hc).1 hsa false blk false false (fun h => by cases h)⟩)) fun r h => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact h

set_option maxHeartbeats 4000000 in
/-- **The `Send` / `NBSend` entry on the whole `SnArm` gate, from state facts at the start** (module docstring). The per-run premise is
the clock and flag facts and, of the invocation: the gate, `SnRunR` (free on the Notification signal arm) and, blocking, `InvLk`. -/
theorem syscall.syscall.send.entB (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
              SnDecL st SnArm XnoneG s2 cptr ∧ SnRunR st ar H Cs OS Ac extra slot blk s2 a2 cptr ∧
              (blk = true → InvLk st s2 cptr)) ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr →
        SnDecL st SnArm XnoneG s2 cptr ∧ SnRunR st ar H Cs OS Ac extra slot blk s2 a2 cptr ∧
        (blk = true → InvLk st s2 cptr))
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => SnQR st ar (fun s c => SnDecMinX' st SnArm XnoneG H Ac s c) H Cs OS Ac extra slot blk s2 a2 ∧
      SnLk st blk s2)
    (fun s2 a2 d Pz2 _ k hq => by
      obtain ⟨_, _, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      refine ⟨fun cptr hc => ?_, fun hb cptr hc => (hq.2 cptr hc).2.2 hb⟩
      obtain ⟨hg, hrun, -⟩ := hq.2 cptr hc
      exact ⟨SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 hg,
        fun _ => SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1, hrun⟩) hR
  exact syscall.syscall.send.entA hA a hnum D Pz hP hU hs

set_option maxHeartbeats 4000000 in
/-- **`send.entB` on the Notification signal arm**: only the clock and flag facts and `NtfnArm` are left per run. -/
theorem syscall.syscall.send.entBN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → NtfnArm st s2 cptr) ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  refine syscall.syscall.send.entB hA a hnum D Pz hU hC ni nvm hRV
    (WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => ?_⟩)
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  refine ⟨hr.1, fun cptr hc => ?_⟩
  have harm := hr.2 cptr hc
  refine ⟨?_, Or.inl harm, fun _ => ?_⟩
  · intro r1 cap buf info e er ec _ _ _
    obtain ⟨r1', nn, b, rv, _, _, _, hlk, hcap, -⟩ := harm
    rw [er] at hlk
    cases ok_inj_ff hlk
    rw [ec] at hcap
    exact ⟨Or.inl ⟨nn, b, true, rv, ok_inj_ff hcap⟩, trivial⟩
  · obtain ⟨r1, nn, b, rv, buf, info, e, h1, h2, h3, h4, h5⟩ := harm
    exact ⟨r1, _, buf, info, e, h1, h2, h3, h4, h5⟩

end Fl4ProofsA64.P1.W7.R.ST
