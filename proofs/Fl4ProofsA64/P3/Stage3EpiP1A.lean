/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **`EpiP1A`, the P1 invariants after the success epilogue.**

The epilogue's register writes are A64 P1's Reply-walk steps (`XJX.regT`, as `msg.reply_success_empty.s1a`), the
`TS_RUNNING` write its `DMD` step (`dmdT`, `RpPost.dmdK`); J7 comes from the fixed-witness step
(`S1aStepFix.ofXfer2`, `J7A.of_stepFixedA`).

Named premises: [P] `P0.ArchTotal`, `ArchPlat`. New module.
-/
import Fl4ProofsA64.P3.Stage3WrapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`EpiP1A` holds** (module docstring). -/
theorem epiP1A {AR : A → HwRootA → Prop} {ar : machine.Arch A} {n : Nat} {m : Fl4SpecA64.McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (calling : Bool) :
    EpiP1A st AR ar hPl.ipa n m calling := by
  intro Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ s a σ J hw s2 e2 σX s' hrun
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hH := I.del.heap
  have hO := I.del.os
  have hc0 := J.core0
  have B := J.sys.sysl
  have Y := J.symL
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have ht : L.curW s ∈ H.tcbs := by rw [J.tcbs]; exact J.sr.curT
  set t := L.curW s with htdef
  -- the register writes
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 ∧ L.mem s2 (stA t) = sched.TS_RESTART := by
    unfold epiRegsA at e2
    cases calling with
    | false =>
      cases okinj e2
      exact ⟨(RpW.start B Y h).post, hw⟩
    | true =>
      rw [if_pos rfl] at e2
      have i0 : XKoQ st H Z.Cs OS ia ie Ac ∅ s s ∧ XV st H OS Z.V s s :=
        ⟨⟨⟨XJX.start B Y h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩
      have hR : ∀ s1 r v, (XKoQ st H Z.Cs OS ia ie Ac ∅ s s1 ∧ XV st H OS Z.V s s1) → r.val < 384 →
          obj.Tcb.set_reg st t s1 r v ⦃ s3 => XKoQ st H Z.Cs OS ia ie Ac ∅ s s3 ∧ XV st H OS Z.V s s3 ⦄ :=
        fun s1 _ _ ⟨h1, x1⟩ hr' => by
          have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s1) Pt := by
            rw [h1.2.1]; exact I.del.vr
          exact WP.spec_mono (XJX.regT (Vc := Z.V) hH hO hc0 h1.1.1 hvr1 ht hr')
            fun _ ⟨h3, k3, t3, a3⟩ => ⟨⟨⟨h3, OSKeep.trans' h1.1.2 k3⟩, h1.2.trans t3⟩, x1.trans (XV.keep a3 k3)⟩
      have walk : msg.reply_success_empty st s t ⦃ q => RpPost st H Z.Cs OS Z.V ia ie Ac s q ∧
          L.mem q (stA t) = sched.TS_RESTART ⦄ := by
        unfold msg.reply_success_empty
        refine WP.spec_bind (hR s _ 0#u64 i0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s1 h1 => ?_
        refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
        unfold msg.set_msg_info
        refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ => ?_
        refine WP.spec_mono (hR s1 _ w h1 (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun q hf => ?_
        obtain ⟨⟨⟨Jx, k⟩, tk⟩, x⟩ := hf
        refine ⟨RpW.post ⟨Jx.sys, Jx.sym, Jx.blk, XC.keep k tk, x,
          (XferSlots.refl s).keep fun z hz => k.capA hz⟩, ?_⟩
        rw [stA_eq] at hw ⊢
        rw [Jx.fr t ht _ (by simp) (by simp) (by simp) (by simp)]
        exact hw
      exact post_of_okA (P := fun q => RpPost st H Z.Cs OS Z.V ia ie Ac s q ∧ L.mem q (stA t) = sched.TS_RESTART)
        walk e2
  obtain ⟨P2, hw2⟩ := regs
  -- the state write
  have P2' := P2
  obtain ⟨B2, Y2, h2, -, xv2, -⟩ := P2'
  have bx2 : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
    obtain ⟨q, b, x, sc, sg⟩ := h2
    exact ⟨q, b, x, sg, sc⟩
  have bx3 := post_of_okA (sched.set_thread_state.running_bxi bx2 ht hw2) hrun
  have d := post_of_okA (sched.set_thread_state.dmdT t sched.TS_RUNNING h2 B2.ly.h0 Y2 B2.vr ht
    (by rw [hw2]; simp [sched.TS_RESTART, sched.TS_BLOCKED_ON_REPLY])) hrun
  have h3 : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    obtain ⟨q, b, x, sg, sc⟩ := bx3
    exact ⟨q, b, x, sc, sg⟩
  have hp : ∀ k, H t = some k → ¬ (ia ≤ t.val ∧ t.val < ie) → ∃ x ∈ OS, NamesA (capA st s2 x) t k := by
    intro k hk hia
    have e : H t = some .tcb := ht
    rw [e] at hk
    cases hk
    exact B2.ln t .tcb ht (LiveQ.tcb ht (Or.inl (by rw [hw2]; simp [sched.TS_RESTART, sched.TS_INACTIVE]))) hia
  have hvr' := I.del.vr
  obtain ⟨P3, k3⟩ := P2.dmdK hH hO I.del.sca hc0 hvr' J.ko hp d h3
  -- the fixed-witness step
  have d3 := (fun q => ⟨q.1, q.2, P3.2.2.2.2.1.1, P3.2.2.2.2.2⟩ :
      ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' →
        ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Z.V s s' ∧
          XferSlots2 st H OS Z.V s s')
    (ArmQIAt.ofXC (Vc := Z.V) ⟨P3.1, P3.2.1⟩ ⟨Ac, P3.2.2.1⟩ P3.2.2.2.1 P3.2.2.2.2.1.1.toVs)
  have Fx := S1aStepFix.ofXfer2 (n := hPl.ipa) d3 I.del.vr I.fu I.vcc W.col W.df W.r2 W.sep W.hiK
  have hk : L.ksb s' = L.ksb s := P3.2.2.2.2.1.1.1
  have hPN : PoolNamed st OS s' := d3.1.2.2.2.2.2.1 W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    have Fx' := Fx
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx'
    exact schedPage_ptA R' W.sp
  have sym : SymL st H Z.Cs s' := P3.2.1
  refine ⟨P3.1, sym, bx3, J.sys.ent.user.ksb hk, ?_⟩
  exact J7A.of_stepFixedA Fx W.vr hk W.al W.vu hPN hsp (fun b hb o ho => by rw [hk]; exact W.ks b hb o ho)
    (J7R2K.of_stepFixedA (σ' := σX) (m := m) Fx W.ktK)

end

end Fl4ProofsA64.P3
