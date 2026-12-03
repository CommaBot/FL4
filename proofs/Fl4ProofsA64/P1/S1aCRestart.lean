/-
P1 (aarch64, A64-P1 completion, stage 1 (a8)): **`restart t` and TCB Resume keep every capability**
(sched.rs `restart`).

* **`ipc.cancel_ipc.dmdC`**: cancelling the IPC is a `DMD t` step.
* **`schedcontext.resume.footK8`**: `schedcontext.resume`'s footprint in `K8`.
* **`sched.restart.dm`**: `restart t` is a `DM t` step, with `BlkOK` and the `K8` footprint at its end (shared by
  Resume, WriteRegisters and CopyRegisters).
* **`syscall.decode_invocation.resume_armS`**.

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
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "FK" => K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H)

set_option maxHeartbeats 1000000 in
/-- A program with a triple returns a value satisfying it. -/
theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  revert h
  cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- `set_thread_state`'s footprint (no SC word) inside the `K8` one. -/
theorem foot_noSc {s s' : S} {Es : Set U64} (f : K8.Foot st H.tcbs Cs H.frame ∅ H.scBits ∅ s s') :
    K8.Foot st H.tcbs Cs H.frame H.scs H.scBits Es s s' :=
  WritesIn.mono f fun b hb => by
    rcases hb with h | h | hm | ⟨c, hc, -⟩ | ⟨e, he, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact absurd hc (Set.notMem_empty _)
    · exact absurd he (Set.notMem_empty _)

/-- **`cancel_ipc t`** is a `DMD t` step. -/
theorem ipc.cancel_ipc.dmdC {s : S} (a : A) (t : U64) (h : BK s) (ht : t ∈ H.tcbs) (h0 : H 0#u64 = none)
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hna : L.actionW s ≠ t) :
    ipc.cancel_ipc st ar s a t ⦃ s' _ => (BK s') ∧ FK s s' ∧ DMD st H Cs t s s' ∧
      ¬ Blocked (L.mem s' (stA t)) ∧ L.mem s' (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.actionW s' ≠ t ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  obtain ⟨Q, R, q⟩ := h.1
  obtain ⟨hO, hR, hE⟩ := id hX
  have hSg := h.2.2.2.2
  have hreply : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY → ReplyT st H.replies H.scs s t := fun hs => by
    obtain ⟨h1, h2⟩ := hR.reply t ht hs
    exact ⟨h1, h2, hR.next _ h1, hR.prev _ h1⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and (ipc.cancel_ipc.all s a t Q R q ht h.2.1 hX hSg.sub)
    (ipc.cancel_ipc.lv a t h ht h0 VR)) (WP.spec_and (ipc.cancel_ipc.stbm s a t h ht)
    (K8.ipc.cancel_ipc.kw8 s a t q ht hO hSg.sub hreply (fun a b => (hR.recv t ht a b).1)))) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨⟨q1', -, -, nb, nr, hst, -, -⟩, g, V1, K1⟩, ⟨B1, m1⟩, f⟩ := hh
  have M := epS_mono h B1 m1.blk
  have Y' : YieldS st H.tcbs H.scs s1 := Y.yld.lv hX.2.2.yt g
    (fun y k hk => by have e : k = 3328 := hk; subst e; decide)
    (fun c k hk => by have e : k = 32 := hk; subst e; decide)
  have D' := Y.dbg.lv hz g fun y k hk => by
    have e : k = 3328 := hk
    subst e; decide
  have Ys : SymL st H Cs s1 := ⟨D', Y'⟩
  have na1 : L.actionW s1 ≠ t := by
    rcases hst with e | ⟨-, e⟩
    · intro ea
      have := (q1'.actOK (ea ▸ ht)).1; rw [ea, e] at this; exact not_runnable_inactive this
    · rw [e]; exact hna
  refine ⟨B1, f, DMD.ofK h h0 Y Ys V1 (K8.Foot.d f) K1 (fun q hq => canE_live h ht h0 Y.yld (Or.inl hq)) M g.idle ?_, nb, nr, na1⟩
  exact g.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by
    have e' : (3464#u64 : U64).val = 3328 := e
    simp at e'

/-- **`schedcontext.resume`'s footprint** in `K8`. -/
theorem schedcontext.resume.footK8 (hA : P0.ArchTotal ar) {s : S} (a : A) (sc : U64) (h : BK s)
    (hsc : sc ≠ 0#u64 → L.mem s (scTcbA sc) ≠ 0#u64 →
      L.mem s (scTcbA sc) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s (scCoreA sc) ∧ L.mem s (scCoreA sc) ∈ Cs ∧
        L.actionW s ≠ L.mem s (scTcbA sc)) :
    schedcontext.resume st ar s a sc ⦃ s' _ => FK s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have F := spec_all (P := fun (K : {K : U64 // K.val < 4096 ∧ K.val % 8 = 0 ∧
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672)}) (r : S × A) =>
      ∀ y ∈ H.tcbs, L.mem r.1 (wa y K.1) = L.mem s (wa y K.1))
    (WP.spec_mono (schedcontext.resume.all hA s a sc Q R q hB hX hSg hS hsc) fun _ _ => trivial)
    fun K => WP.spec_mono (schedcontext.resume.fld hA s a sc Q R q hsc K.2.1 K.2.2.1 (by omega) (by omega))
      fun r hr => by obtain ⟨_, _⟩ := r; exact hr
  refine WP.spec_mono (WP.spec_and
    (schedcontext.resume.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s a sc Q R q hsc) F) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨f, k⟩ := hh
  exact WritesIn.mono (K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 => k ⟨K, h1, h2, h3⟩ y hy) fun _ hb => kw8_es hb

set_option maxHeartbeats 2000000 in
/-- **`restart t`** is a `DM t` step. -/
theorem sched.restart.dm (hA : P0.ArchTotal ar) {s : S} (a : A) (t : U64) (h : BK s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) :
    sched.restart st ar s a t ⦃ s' _ => (BK s') ∧ FK s s' ∧ DM st H Cs t s s' ⦄ := by
  have done : ∀ s' : S, (BK s') → FK s s' → DMD st H Cs t s s' → (BK s') ∧ FK s s' ∧ DM st H Cs t s s' :=
    fun s' b f d => ⟨b, f, ⟨f, d.lv, d.idle, d.isc, d.vr, d.sym⟩⟩
  unfold sched.restart
  step with sched.is_stopped.spec as ⟨b, b_post⟩
  split
  swap
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact done s h (WritesIn.refl _ _) (DMD.refl t h h0 Y VR)
  have hnr : ¬ Runnable (L.mem s (stA t)) := b_post (by assumption)
  have hna : L.actionW s ≠ t := fun e => by
    obtain ⟨Q, R, q⟩ := h.1
    exact hnr (by have := (q.actOK (e ▸ ht)).1; rwa [e] at this)
  refine WP.spec_bind (ipc.cancel_ipc.dmdC a t h ht h0 VR Y hna) ?_
  rintro ⟨s1, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh
  try simp only [uncurry_apply_pair]
  obtain ⟨b1, f1, d1, nb, nr, na1⟩ := hh
  -- `TS_RESTART`
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfA s1 t sched.TS_RESTART b1 ht)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 t b1 ht nb nr)) ?_
  rintro s2 ⟨⟨f2, g2⟩, b2, -, -, k2⟩
  have na2 : L.actionW s2 ≠ t := by
    rcases k2.act with e | e
    · rw [e]; exact na1
    · rw [e]; intro e'
      obtain ⟨Q, R, q⟩ := b1.1
      exact notT_small q.tcbs (by simp) (e' ▸ ht)
  have d2 : DMD st H Cs t s1 s2 ∧ FK s1 s2 := by
    have f2' : FK s1 s2 := foot_noSc f2
    have hX := b1.2.2.1
    have hz : DbgTz st H.tcbs Cs s1 := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
    have hI : L.idleW s1 ∈ H.tcbs := b1.1.choose_spec.choose_spec.idleT
    have Y' : YieldS st H.tcbs H.scs s2 := d1.sym.yld.lv hX.2.2.yt g2
      (fun y k hk => by rw [hk.2]; decide) (fun c k hk => (hk : False).elim)
    have D' := d1.sym.dbg.lv hz g2 fun y k hk => by rw [hk.2]; decide
    have V' : ValidReplies st H s2 := ValidReplies.lv d1.vr hX.2.1 g2 (fun _ _ hk => (hk : False).elim)
      (fun _ _ hk => hk) (BorK.of_eq t nr fun z hz hzt => by
        rw [stA_eq]; exact g2.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
    refine ⟨DMD.ofK (E := fun q => q = t) b1 h0 d1.sym ⟨D', Y'⟩ V' (K8.Foot.d f2')
      (LvK.ofLv g2 (fun y k e => e.1) (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)
        (fun _ e => (e : False).elim)) (fun q e => Or.inl e) (EpM.ofK (ep_kept_kw b1 (foot_noSc f2))) g2.idle ?_, f2'⟩
    exact g2.t _ hI 3464#u64 (by unfold LvO; simp) fun e => by
      have e' : (3464#u64 : U64).val = 3328 := e.2
      simp at e'
  obtain ⟨d2, f2'⟩ := d2
  -- the unblock check, as `unblock_sporadic`
  obtain ⟨i, ei, -⟩ := ok_of_spec (obj.Tcb.sc.spec (st := st) s2 t)
  rw [ei, bind_ok]
  have hX2 := b2.2.2.1
  obtain ⟨⟨Q2, R2, q2⟩, hB2, -, hS2, hSg2⟩ := id b2
  obtain ⟨b3', eb, -⟩ := ok_of_spec (sporadic.sc_sporadic.spec (st := st) s2 i)
  rw [eb, bind_ok]
  have eu : notification.unblock_sporadic st s2 t = (if b3' then do
      let s4 ← sched.cur_sc st s2
      let b2 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i s4
      if b2 then sporadic.unblock_check st s2 i else ok s2
    else ok s2) := by
    unfold notification.unblock_sporadic
    rw [ei, bind_ok, eb, bind_ok]
  rw [← eu]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (notification.unblock_sporadic.dmd t t b2 h0 d2.sym d2.vr ht)
    (K8.notification.unblock_sporadic.kw8 (Es := ∅) s2 t q2 hX2 hS2 ht))
    (WP.spec_and (notification.unblock_sporadic.ring (Ac := Ac) s2 t q2 hX2 hS2 ht)
      (notification.unblock_sporadic.lv (Ac := Ac) s2 t (LvC.of_blk b2) q2 hX2 hS2 ht))) ?_
  rintro s3 ⟨⟨⟨d3, b3⟩, f3⟩, w3, g3⟩
  have f3' : FK s2 s3 := WritesIn.mono f3 fun _ hb => kw8_es hb
  -- `resume`
  obtain ⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩ := id b3
  have hT := q3.tcbs
  have sc3 : L.mem s3 (scA t) = i := by
    have e2 : L.mem s2 (scA t) = i := by
      obtain ⟨j, ej, pj⟩ := ok_of_spec (obj.Tcb.sc.spec (st := st) s2 t)
      rw [ei] at ej
      cases ok_inj_ff ej
      exact pj.symm
    rw [← e2]
    exact g3.t t ht 3464#u64 (by unfold LvO; simp) fun e => (e : False).elim
  have hna3 : L.actionW s3 ≠ t := by
    have e : L.actionW s3 = L.actionW s2 := by
      unfold LawfulStore.actionW
      rw [w3.2.1, nodeAt_of_ksb w3.1]
      have hN := q2.nodes _ q2.cur
      have o88 : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
      have al := nodeAt_aligned hN o88 (by rw [act_val])
      refine w3.2.2 _ al ?_
      rintro (⟨j, hj, hr⟩ | e)
      · have hm := hX2.1.scW j hj _ al hr.inSC
        exact out_ne_node (q2.omega _ hm) q2.cur hN o88 rfl
      · have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
        have := congrArg UScalar.val e
        rw [nodeAt_val hN o88, nodeAt_val hN (by rw [rp]; omega), rp, act_val] at this; omega
    rw [e]; exact na2
  have hsc : i ≠ 0#u64 → L.mem s3 (scTcbA i) ≠ 0#u64 →
      L.mem s3 (scTcbA i) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s3 (scCoreA i) ∧ L.mem s3 (scCoreA i) ∈ Cs ∧
        L.actionW s3 ≠ L.mem s3 (scTcbA i) := fun hi0 _ => by
    obtain ⟨hiS, hti, hci⟩ := hX3.2.2.bound t ht (by rw [sc3]; exact hi0)
    rw [sc3] at hiS hti hci
    rw [hti]
    exact ⟨ht, q3.omega _ ((objs_omega hX3.1 hSg3.sub).2 i hiS).2.1, hci, hna3⟩
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.dmd hA t a1 i b3 h0 d3.sym d3.vr hsc)
    (schedcontext.resume.footK8 hA a1 i b3 hsc)) ?_
  rintro ⟨s4, a2⟩ hh
  simp only [WP.uncurry'_pair] at hh
  try simp only [uncurry_apply_pair]
  obtain ⟨⟨d4, b4⟩, f4⟩ := hh
  have d14 : DMD st H Cs t s s4 := d1.trans (d2.trans (d3.trans d4))
  have f14 : FK s s4 := f1.trans (f2'.trans (f3'.trans f4))
  obtain ⟨⟨Q4, R4, q4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
  step with sched.is_schedulable.spec' as ⟨b5, hb5⟩
  split
  · rename_i hb
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.dmd t t b4 h0 d4.sym d4.vr ht (hb5 hb).1
      (fun _ => (hS4.act _ (hX4.2.2.bound t ht (hb5 hb).2.1).1).2 (hb5 hb).2.2.2))
      (K8.sched.possible_switch_to.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 t q4 ht))
      fun s5 ⟨⟨d5, b5'⟩, f5⟩ => ?_
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact done s5 b5' (f14.trans (WritesIn.mono f5 fun _ hb => kw8_es hb)) (d14.trans d5)
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact done s4 b4 f14 d14

/-- **TCB Resume** keeps every capability. -/
theorem syscall.decode_invocation.resume_armS (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hSA : ScApart H.scs H.scBits OS)
    (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBResume) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have key : tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
    unfold tcb.decode
    refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
    rintro ⟨s1, a1⟩ ⟨h1, d1⟩
    try simp only [uncurry_apply_pair]
    iterate 7
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · exact lbl_ne_of_val (by simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBSetPACKeys, fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetEPTRoot, core.num.U64.MAX, U64.rMax])
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    refine WP.spec_bind (tcb.restart_caller.restartRK D P B Y h1 d1) fun s2 ⟨R, d2⟩ => ?_
    refine WP.spec_bind (sched.restart.dm hA a1 t R.blk ht B.ly.h0 R.sys.vr R.sym) ?_
    rintro ⟨s3, a3⟩ hh
    simp only [WP.uncurry'_pair] at hh
    try simp only [uncurry_apply_pair]
    obtain ⟨h3, f3, d3⟩ := hh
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
