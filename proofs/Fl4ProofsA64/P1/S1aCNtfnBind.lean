/-
P1 (aarch64, A64-P1 completion, stage 1 (a6)): **TCB BindNotification keeps every capability**
(notification.rs `bind_notification`).

* **`notification.bind_notification.dmE`**: the two writes (the notification's `BOUND_TCB`, the thread's
  `BOUND_NTFN`) let only the thread and the notification become live.
* **`syscall.decode_invocation.bindN_armS`**: the stall, the lookup of the notification cap, the caller's restart,
  then the bind. Both objects are named: the invoked slot and the extra cap's slot are in `OS`.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCDm2
import Fl4ProofsA64.P1.MdbArmDm
import Fl4ProofsA64.P1.MdbSigL

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-- **`bind_notification`**, with its footprint and exact liveness frame. -/
theorem notification.bind_notification.footL {s : S} (t n : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (hn : n ∈ H.ntfns) :
    notification.bind_notification st s t n ⦃ s' =>
      K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ∧
        LvF st H.tcbs Cs H.replies H.scs H.ntfns ((LvX.nt n 24).u (LvX.tc t 3368)) s s' ⦄ := by
  have C := LvC.of_blk h
  have hT := h.1.choose_spec.choose_spec.tcbs
  have hm : ntfnBtA n ∈ H.frame := (h.2.2.1.1.ntB n hn).2
  unfold notification.bind_notification
  refine WP.spec_bind (obj.Ntfn.set_bound_tcb.wr s n t) fun s1 e1 => ?_
  subst e1
  have f1 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s (L.wr s (ntfnBtA n) t) :=
    K8.foot_wr (h.1.choose_spec.choose_spec.omega _ (h.2.2.2.2.sub _ hm)).1 (K8.kw_sg hm)
  have g1 : LvF st H.tcbs Cs H.replies H.scs H.ntfns (LvX.nt n 24) s (L.wr s (ntfnBtA n) t) :=
    LvF.wrN C hn (o0 := layout.ntfn.BOUND_TCB) (v := t) (by simp [layout.ntfn.BOUND_TCB])
      (C.ntO hn (by unfold LvNO; simp [layout.ntfn.BOUND_TCB])) (by simp [layout.ntfn.BOUND_TCB])
  refine WP.spec_mono (obj.Tcb.set_bound_ntfn.wr _ t n) fun s2 e2 => ?_
  subst e2
  exact ⟨f1.trans (K8.foot_field (K := 3368#u64) hT ht (by simp) (by simp) (by simp) (by simp)),
    g1.trans (LvF.wrT (C.wr _ _) ht (K0 := 3368#u64) (v := n) (by simp) (by simp) (j := 3368) (by simp))⟩

set_option maxHeartbeats 1000000 in
/-- **`bind_notification t n`** lets only `t` and `n` become live. -/
theorem notification.bind_notification.dmE {s : S} (t n : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (hn : n ∈ H.ntfns) (h0t : L.mem s (boundA t) = 0#u64) (h0n : L.mem s (ntfnBtA n) = 0#u64)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    notification.bind_notification st s t n ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' ∧ DME st H Cs (fun q => q = t ∨ q = n) s s' ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (notification.bind_notification.blk s t n h ht hn h0t h0n)
    (notification.bind_notification.footL t n h ht hn)) ?_
  rintro s' ⟨h', f, g⟩
  have V' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g
    (fun c k hk => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (fun r k hk => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (BorK.of_lv g fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
  have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g
    (fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
    (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk)
  have D' := Y.dbg.lv hz g fun y k hk => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at hk
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  have Kk : LvK st H.tcbs Cs H.replies H.scs H.ntfns (fun q => q = t ∨ q = n) s s' :=
    LvK.ofLv g (fun y k e => by rcases e with e | e; exact (e : False).elim; exact Or.inl e.1)
      (fun c k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun m k e => by
        rcases e with e | e
        · exact Or.inr e.1
        · exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim)
  have M := EpM.ofK (ep_kept_kw h f)
  refine ⟨h', f, K8.Foot.d (WritesIn.mono f fun _ hb => kw8_es hb),
    LvM.ofNzX (NzX.ofLvK Kk (fun e he _ => M.1 e he) (fun m hm _ => M.2 m hm)) Y Ys hz h0, g.idle, ?_, V', Ys⟩
  rw [g.idle]
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none] at e

/-- **`decode_bind_notification` after the stall**: `SysL ∧ SymL`, `BlkOK` and the `DmW` frame. -/
theorem tcb.decode.bindNLK (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt Pt' Vc' Ub' : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBBindNotification) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 15
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters, fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority, fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer, fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, fl4_abi.label.TCBWriteFPU, core.num.U64.MAX, U64.rMax])
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
    DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
      h1.bxi.blk (DmW.ofDF d1)
  refine WP.spec_bind (Pₘ := fun r : (core.result.Result Unit error.Exc) × S =>
    DmPost st H Cs OS ia ie Ac s r.2) ?_ ?_
  swap
  · rintro ⟨r, s2⟩ hr
    exact (WP.spec_ok _).2 hr
  unfold tcb.decode_bind_notification
  refine WP.spec_bind (tcb.extra_with_length.mem _ 0#u64) ?_
  rintro r ⟨-, hx⟩
  rcases r with x | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 E1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm, hx0⟩ := hx x rfl
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s1 t) fun i ei => ?_
  split
  · simp only [error.illegal, bind_ok]
    exact (WP.spec_ok _).2 E1
  rename_i hi
  have hb0 : L.mem s1 (boundA t) = 0#u64 := by rw [← ei]; exact UScalar.eq_of_val_eq (by simpa using hi)
  refine WP.spec_bind (Pₘ := fun r : core.result.Result obj.Ntfn error.Exc =>
    ∀ n, r = .Ok n → n ∈ H.ntfns ∧ L.mem s1 (ntfnBtA n) = 0#u64 ∧
      ∃ b sd rv, capA st s1 x = .Notification n b sd rv) ?_ ?_
  · unfold tcb.bindable_ntfn
    refine WP.spec_bind (WP.spec_and (D.extra s1 h1.node x hxm hx0)
      (show obj.Slot.cap st x s1 ⦃ c => c = capA st s1 x ⦄ by rw [capA_eq]; exact (WP.spec_ok _).2 rfl))
      fun c ⟨hc, ec⟩ => ?_
    have H1 : ∀ p b y z, c = .Notification p b y z → p ∈ H.ntfns := fun p b y z e => (hc.1.2.1 p b y z e).1
    have H2 : ∀ p b y z, c = .Notification p b y z → ∃ b sd rv, capA st s1 x = .Notification p b sd rv :=
      fun p b y z e => ⟨b, y, z, ec.symm.trans e⟩
    clear hc ec
    cases c <;> dsimp only
    all_goals first | (simp [error.illegal, WP.spec_ok]; done) | skip
    split
    · refine WP.spec_bind (P0.obj.Ntfn.head.p0 st _ s1 hS) fun _ _ => ?_
      split
      · simp [error.illegal, WP.spec_ok]
      · refine WP.spec_bind (obj.Ntfn.bound_tcb.val s1 _) fun j ej => ?_
        split
        · simp [error.illegal, WP.spec_ok]
        · rename_i hj
          exact (WP.spec_ok _).2 fun n' e => by
            cases e
            exact ⟨H1 _ _ _ _ rfl, by rw [← ej]; exact UScalar.eq_of_val_eq (by simpa using hj), H2 _ _ _ _ rfl⟩
    · simp [error.illegal, WP.spec_ok]
  rintro r hr
  rcases r with n | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 E1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hn, hn0, bb, sd, rv, hcx⟩ := hr n rfl
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.restartRK D P B Y h1 d1) (h1.restart D))
    fun s2 ⟨⟨R, d2⟩, _, _, _, k⟩ => ?_
  have hb2 : L.mem s2 (boundA t) = 0#u64 := by rw [k.bndf ht]; exact hb0
  have hn2 : L.mem s2 (ntfnBtA n) = 0#u64 := by rw [k.ntb _ hn]; exact hn0
  refine WP.spec_bind (notification.bind_notification.dmE t n R.blk ht hn hb2 hn2 B.ly.h0 R.sys.vr R.sym)
    fun s3 ⟨h3, f3, d3⟩ => ?_
  have hxO : x ∈ OS := P.ext x hxm hx0
  have kO1 : OSKeep st OS s s1 := (DF.osTab P.heap P.os D.bxi B hvr P.core0 d1).1
  have kO2 : OSKeep st OS s s2 := (DF.osTab P.heap P.os D.bxi B hvr P.core0 d2).1
  have named : ∀ q k', (q = t ∨ q = n) → H q = some k' → ∃ y ∈ OS, NamesA (capA st s2 y) q k' := by
    rintro q k' (rfl | rfl) hq
    · exact R.namedT hcap ht k' hq
    · have e : H q = some .ntfn := hn
      rw [e] at hq; cases hq
      refine ⟨x, hxO, ?_⟩
      rw [kO2.capA hxO, ← kO1.capA hxO, hcx]
      exact names_ntfn
  exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfE R.pl.heap R.pl.os R.blk.bxi.blk hSA named R.sys d3) h3
    (DmW.trans (DmW.ofDF d2) (WritesIn.mono f3 fun _ hb => Or.inr (kw8_es hb))))

/-- **TCB BindNotification** keeps every capability. -/
theorem syscall.decode_invocation.bindN_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBBindNotification) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono (tcb.decode.bindNLK hA D P B Y I.del.vr hSA hcap hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      have x := ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk
      exact ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
