/-
P1 (aarch64, A64-P1 completion, stage 1 (a5)): **TCB SetTimer keeps every capability** (timer.rs `insert`).

* **`timer.insert.nz`**: no other thread's deadline becomes nonzero.
* **`timer.insert.dmT`**: a `DM t` step (only `t` may become live).
* **`syscall.decode_invocation.setTimer_armS`**: the stall, the caller's restart, the insertion.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCDm2
import Fl4ProofsA64.P1.MdbArmDm
import Fl4ProofsA64.P1.TimerRBRmv
import Fl4ProofsA64.P1.TimerRBInsF

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-- **No other thread's deadline becomes nonzero** under `timer::insert`. -/
theorem timer.insert.nz {s : S} (t d bd : U64) {T Cs : Set U64} (hT : TcbPlaced T) (ht : t ∈ T)
    (hR : TimerRB st T Cs s) (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hc : L.cpu s ∈ Cs) :
    timer.insert st s t d bd ⦃ s' => ∀ y ∈ T, y ≠ t → NzW st s s' (tdA y) ⦄ := by
  have hrem : timer.remove st s t ⦃ s1 => (∀ y ∈ T, y ≠ t → NzW st s s1 (tdA y)) ∧ TimerRB st T Cs s1 ∧
      L.mem s1 (tdA t) = 0#u64 ∧ (∀ c ∈ Cs, NodePlaced st T s1 c) ∧ L.cpu s1 = L.cpu s ⦄ := by
    refine WP.spec_mono (timer.remove.rb s t hT ht hR hN) ?_
    rintro s1 ⟨hR1, htd, hN1, h | ⟨c, hcC, W, ct, htW, wi⟩⟩
    · obtain ⟨-, e⟩ := h
      subst e
      exact ⟨fun _ _ _ h => h, hR1, htd, hN1, rfl⟩
    · refine ⟨fun y hy _ => ?_, hR1, htd, hN1, wi.2.1⟩
      by_cases hX : y ∈ W.keys
      · exact NzW.old (ct.armed y hX)
      · have k := KeepOut.of_wi hT (hN c hcC) wi
        exact NzW.eq (k.fld y hy hX 3528#u64 (by simp) (by simp))
  refine WP.spec_mono (timer.insert.coreW s t d bd (P := fun s1 => (∀ y ∈ T, y ≠ t → NzW st s s1 (tdA y)) ∧
      TimerRB st T Cs s1 ∧ L.mem s1 (tdA t) = 0#u64 ∧ (∀ c ∈ Cs, NodePlaced st T s1 c) ∧ L.cpu s1 = L.cpu s)
    hT ht hrem fun s1 h1 => ?_) ?_
  · obtain ⟨-, hR1, htd, hN1, ec⟩ := h1
    have hc1 : L.cpu s1 ∈ Cs := ec ▸ hc
    obtain ⟨t0, ct⟩ := hR1.tree _ hc1
    exact ⟨hN1 _ hc1, t0, ct, fun hm => ct.armed t hm htd⟩
  rintro s' (⟨-, h⟩ | ⟨-, s1, ctx, W, h1, cto, -, -, wi⟩)
  · exact h.1
  obtain ⟨nz, -, -, hN1, ec⟩ := h1
  have hc1 : L.cpu s1 ∈ Cs := ec ▸ hc
  have k := KeepOut.of_wi hT (hN1 _ hc1) wi
  intro y hy hyt h
  by_cases hX : InsX ctx t y
  · exact nz y hy hyt (hX.elim (fun e => absurd e hyt) fun ho => cto.armed y ho)
  · have e : L.mem s' (tdA y) = L.mem s1 (tdA y) := k.fld y hy hX 3528#u64 (by simp) (by simp)
    exact nz y hy hyt (by rwa [e] at h)

/-- The deadline words. -/
@[reducible] def DlX : LvX := ⟨fun _ k => k = 3528, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

set_option maxHeartbeats 1000000 in
/-- **`timer::insert t`** is a `DM t` step. -/
theorem timer.insert.dmT {s : S} (t d bd : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    timer.insert st s t d bd ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' ∧ DM st H Cs t s s' ⦄ := by
  have C := LvC.of_blk h
  have hT := C.tcb
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (WP.spec_and (timer.insert.blk s t d bd h ht)
    (timer.insert.footR s t d bd h.tinv ht)) (timer.insert.nz t d bd hT ht (TInv.rb h) C.nodes C.cur)) ?_
  rintro s' ⟨⟨h', -, f, w, -⟩, nz⟩
  have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have kO : ∀ b ∈ H.omega, L.mem s' b = L.mem s b := fun b hb => w.2.2 b (C.om b hb).1 (by
    rintro ((⟨y, hy, K, -, hK, e⟩ | ⟨c, hc, o, ho, e⟩) | e)
    · exact out_ne_field (C.om b hb) hy (C.tcb y hy) (by omega) (congrArg UScalar.val e).symm
    · exact out_ne_node (C.om b hb) hc (C.nodes c hc) (by omega) (congrArg UScalar.val e).symm
    · exact out_ne_node (C.om b hb) C.cur (C.nodes _ C.cur) (by rw [rp]; omega) (congrArg UScalar.val e).symm)
  have idl : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]
    have hN := C.nodes _ C.cur
    have hi : layout.node.IDLE_THREAD.val < 4288 := by rw [idle8]; omega
    refine w.2.2 _ (nodeAt_aligned hN hi (by rw [idle8])) ?_
    rintro ((⟨y, hy, K, -, hK, e⟩ | ⟨c, hc, o, ho, e⟩) | e)
    · exact node_ne_field hN hi hy (hT y hy) (by omega) e
    · exact node_ne_node hN (C.nodes c hc) hi (by omega) (fun _ => by rw [idle8]; omega) (congrArg UScalar.val e)
    · exact node_ne_node hN hN hi (by rw [rp]; omega) (fun _ => by rw [idle8, rp]; omega) (congrArg UScalar.val e)
  have g : LvF st H.tcbs Cs H.replies H.scs H.ntfns DlX s s' := by
    refine ⟨f.1, f.2.1, idl, C.foot_hd f, fun y hy K hK hx => ?_, fun c hc o hO _ => kO _ (C.scO hc hO.lt.1 hO.lt.2),
      fun n hn o hO _ => kO _ (C.ntO hn hO), fun r hr o hO _ => kO _ (C.rpO hr hO.lt.1 hO.lt.2)⟩
    have hx' : K.val ≠ 3528 := hx
    have hK' := hK.lt
    refine w.2.2 _ (C.al_t hy hK) ?_
    rintro ((⟨y', hy', K', h1, h2, e⟩ | ⟨c, hc, o, ho, e⟩) | e)
    · refine field_ne (hT y hy) (hT y' hy') hK'.1 (by omega) (fun _ h => ?_) e
      unfold LvO at hK; omega
    · exact node_ne_field (C.nodes c hc) (by omega) hy (hT y hy) hK'.1 e.symm
    · exact node_ne_field (C.nodes _ C.cur) (by rw [rp]; omega) hy (hT y hy) hK'.1 e.symm
  have V' : ValidReplies st H s' := ValidReplies.lv VR hX.2.1 g
    (fun c k hk => hk.elim) (fun r k hk => hk.elim)
    (BorK.of_lv g fun y k hk => by have e : k = 3528 := hk; subst e; decide)
  have Y' : YieldS st H.tcbs H.scs s' := Y.yld.lv hX.2.2.yt g
    (fun y k hk => by have e : k = 3528 := hk; subst e; decide) (fun c k hk => hk.elim)
  have D' := Y.dbg.lv hz g fun y k hk => by
    have e : k = 3528 := hk
    subst e; decide
  have Ys : SymL st H Cs s' := ⟨D', Y'⟩
  have fl : ∀ y ∈ H.tcbs, ∀ o : U64, LvO o.val → o.val ≠ 3528 → L.mem s' (wa y o) = L.mem s (wa y o) :=
    fun y hy o hO hne => g.t y hy o hO hne
  have f0 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits ∅ s s' := by
    refine WritesIn.mono w fun b hb => ?_
    rcases hb with (⟨y, hy, K, h1, h2, e⟩ | ⟨c, hc, o, ho, e⟩) | e
    · exact Or.inl ⟨y, hy, K, by omega, by omega, by omega, ⟨by omega, by omega, by omega, by omega⟩, e⟩
    · exact Or.inr (Or.inl ⟨c, hc, o, by omega, by intro h; rw [h] at ho; simp at ho, e⟩)
    · exact Or.inr (Or.inl ⟨_, C.cur, _, by rw [rp]; omega, by intro h; rw [h] at rp; simp at rp, e⟩)
  have M := EpM.ofK (ep_kept_kw h f0)
  have fk : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
    WritesIn.mono f0 fun _ hb => kw8_es hb
  have nzx : NzX st H Cs (fun q => q = t) s s' := by
    refine ⟨fun y hy _ hs => ?_, fun y hy hne => ⟨NzW.eq (fl y hy 3464#u64 (by unfold LvO; simp) (by simp)),
        NzW.eq (fl y hy 3368#u64 (by unfold LvO; simp) (by simp)),
        NzW.eq (fl y hy 3472#u64 (by unfold LvO; simp) (by simp)), nz y hy hne,
        NzW.eq (fl y hy 3576#u64 (by unfold LvO; simp) (by simp)),
        NzW.eq (fl y hy 3584#u64 (by unfold LvO; simp) (by simp))⟩,
      fun c hc _ => ⟨NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.TCB]) (fun h => h)),
        NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY]) (fun h => h)),
        NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.NTFN]) (fun h => h)),
        NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) (fun h => h)),
        NzW.eq (g.c c hc _ (by unfold LvSO; simp [layout.sc.REFILL_MAX]) (fun h => h))⟩,
      fun e he _ => M.1 e he, fun n hn _ => M.2 n hn,
      fun n hn _ => ⟨NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.BOUND_TCB]) (fun h => h)),
        NzW.eq (g.n n hn _ (by unfold LvNO; simp [layout.ntfn.SC]) (fun h => h))⟩,
      fun r hr _ => NzW.eq (g.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) (fun h => h)),
      fun c hc q _ _ e => Or.inr ⟨c, hc, (g.hd c hc).symm.trans e⟩⟩
    rw [stA_eq] at hs ⊢
    rwa [fl y hy 3328#u64 (by unfold LvO; simp) (by simp)] at hs
  refine ⟨h', fk, fk, LvM.ofNzX nzx Y Ys hz h0, idl, ?_, V', Ys⟩
  rw [idl]
  exact fl _ hI 3464#u64 (by unfold LvO; simp) (by simp)

/-- **TCB SetTimer** keeps every capability. -/
theorem syscall.decode_invocation.setTimer_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetTimer) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have key : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
    rintro ⟨s1, a1⟩ ⟨h1, d1⟩
    try simp only [uncurry_apply_pair]
    iterate 23
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters, fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority, fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer, fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification, fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint, fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot, fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, fl4_abi.label.TCBWriteFPU, core.num.U64.MAX, U64.rMax])
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    have E1 : DmPost st H Cs OS ia ie Ac s s1 :=
      DmPost.mk' (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1)
        h1.bxi.blk (DmW.ofDF d1)
    refine spec_ite (fun _ => ?_) fun _ => ?_
    · simp only [error.truncated, bind_ok]
      exact (WP.spec_ok _).2 E1
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun deadline _ => ?_
    refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun badge _ => ?_
    refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    refine WP.spec_bind (timer.insert.dmT t deadline badge R.blk ht B.ly.h0 R.sys.vr R.sym) fun s3 ⟨h3, f3, d3⟩ => ?_
    exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedT hcap ht) R.sys d3) h3
      (DmW.trans (DmW.ofDF d2) (WritesIn.mono f3 fun _ hb => Or.inr hb)))
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
        OSKeep st OS s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeepOrZero.refl s, ArmVsK.refl s, OSKeep.rfl' s⟩)
  · exact WP.spec_mono key fun r d => by
      obtain ⟨_, s', a'⟩ := r
      have x := ArmQIAt.ofDMK (Vc := Vc) D P B I.del.vr hks hSA d.w d.sys d.blk
      exact ⟨x.1, x.2.1.toDel, x.2.2.2, x.2.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
