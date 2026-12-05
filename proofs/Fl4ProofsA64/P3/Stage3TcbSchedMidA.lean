/-
P3 (aarch64, A64-P3 Stage 4, tcbsched): **the P1 facts after `set_priority`, from the record state before it**.

SetSchedParams with a changed SC runs `unbind_tcb` / `bind_tcb` after `set_mcp` and `set_priority`, so those steps need
the record (`JStage3A`) at the state after `set_priority`, which is not the final state.

* **`setPriority_dm0A`**: `set_priority t` of a non-current thread from a `BlkOK` state is a `DM 0` step with `BlkOK` at
  its end (P1's `sched.set_priority.dmK` with the label free: it writes no liveness word, `DM.ofNoneE`).
* **`armVsK_ofSusW0A`**: P1's `ArmVsK.ofSusW` at the state the footprint starts from (`R3` only gave `ksb s3 = ksb s0`).
* **`JStage3A.p1StepSusA`**: `JStage3A.p1StepA` over a `SusW` footprint (`K8` words, debug words, `RUN_VCPU` words).

Named premises: [P] `ArchTotal`, `ArchPlat`. New module.
-/
import Fl4ProofsA64.P3.Stage3P1StepA
import Fl4ProofsA64.P1.MdbPrioArm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s s' : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`set_priority` of a non-current thread is a `DM p` step for any `p`** (module docstring). -/
theorem setPriority_dm0A {Cs : Set U64} {p : U64} (t prio : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hv : prio.val < 256)
    (hcur : t ≠ L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) :
    sched.set_priority st s t prio ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs p s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, -⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.set_priority.blk s t prio h ht hv
      (fun e => absurd e hcur) (fun e => absurd e hcur) (fun e => absurd e hcur))
    (sched.set_priority.spk s t prio Q R q ht hv (fun e => absurd e hcur) hna)) ?_
  rintro s' ⟨⟨h', f, pf⟩, k⟩
  have f8 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
    K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 =>
      k.fld y hy K h1 h2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' :=
    ⟨f.1, f.2.1, pf.idle, fun c hc => by rw [nodeAt_of_ksb f.1]; exact k.hd c hc,
      fun y hy K hK _ => k.fld y hy K hK.lt.1 hK.lt.2 (by unfold LvO at hK; omega) (by unfold LvO at hK; omega)
        (by unfold LvO at hK; omega) (by unfold LvO at hK; omega) (by unfold LvO at hK; omega)
        (by unfold LvO at hK; omega),
      fun c hc o hO _ => pf.sig _ (C.sgC c hc o hO), fun n hn o hO _ => pf.sig _ (C.sgN n hn o hO),
      fun r hr o hO _ => pf.sig _ (C.obj.rword hr hO.lt.1 hO.lt.2)⟩
  have M : EpM st H s s' := epS_mono h h' fun y hy _ =>
    ⟨pf.st y hy, k.fld y hy 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)⟩
  exact ⟨h', DM.ofNoneE h h0 Y VR f8 g M⟩

set_option maxHeartbeats 4000000 in
/-- **`ArmVsK.ofSusW` at the state the footprint starts from** (module docstring). -/
theorem armVsK_ofSusW0A {Cs Vc : Set U64} {Ub Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {Ac3 : Set U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hks : HeapKsOff H (L.ksb s))
    (hksw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (hc0 : 0#u64 ∈ Cs)
    (h3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s)
    (w : WritesIn st s s' (SusW st H Cs Vc s)) :
    (∀ b, SusW st H Cs Vc s b → ¬ AsW (L.ksb s) b) ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := h3.1
  have hSg := h3.2.2.2.2
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt := I.del.vr
  have F : TabF st H Cs OS s := TabF.of hvr q hksw hc0
  have k : OSKeep st OS s s' := OSKeep.of_in I.del.os w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | hd | hv) | ⟨y, hy, e⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q hb hd
    · exact I.del.vc.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)
  have hA : ∀ b, SusW st H Cs Vc s b → ¬ AsW (L.ksb s) b := fun b hd => by
    rcases hd with (hd | hd | hv) | ⟨y, hy, e⟩
    · exact fun ha => K8.KW.notAsWE I.del.heap F hvr hks (fun _ he => he) (fun c hc => q.nodes c hc) hd ha
    · intro ha
      rcases hd with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
      · exact F.tcb I.del.heap hy (K := 3576#u64) (by simp) ha e.symm
      · exact F.tcb I.del.heap hy (K := 3584#u64) (by simp) ha e.symm
      · exact F.node rfl hc (q.nodes c hc) (by rw [debug_val]; omega) ha e.symm
    · exact fun ha => hvr.vc b (Or.inr ha) hv
    · exact fun ha => F.tcb I.del.heap hy (K := 3672#u64) (by simp) ha e.symm
  exact ⟨hA, ArmVsK.ofFoot (Ko := ∅) I.del.heap q w (fun b hb => Or.inr (Or.inl (SusW.tk hb))) hA, k⟩

/-- **The P1 facts across a `SusW` `DMD` step from a record state** (module docstring; `JStage3A.p1StepA`'s body with
`armVsK_ofSusW0A` for the footprint facts). -/
theorem JStage3A.p1StepSusA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (w : WritesIn st s s' (SusW st H Z.Cs Z.V s))
    {p : U64} (d : DMD st H Z.Cs p s s') (hp : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s x) p k)
    {Ac' : Set U64} (hb : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s' ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) Z H OS s' σ' m' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have kb : L.ksb s' = L.ksb s := w.1
  have SY : SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' :=
    SysL.dfMDO I.del.heap I.del.os (BXI.blk J.sys.ent.bxi) I.del.sca hp J.sys.sysl d
  obtain ⟨notAs, hvk, osk⟩ := armVsK_ofSusW0A I J.ko J.sys.ent.ksw J.core0 (BXI.blk J.sys.ent.bxi) w
  obtain ⟨arm, tk⟩ := ArmQIAt.ofWK W.vr w notAs osk SY hb hvk.toVs
  have Fx := S1aStepFix.ofKeep ⟨arm, tk.toDel, hvk, osk⟩ W.vr W.fu W.vcc W.col W.df W.r2 W.sep W.hiK
  have pn : PoolNamed st OS s' := PoolNamed.ofTab kb tk.2 osk W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := id Fx
    exact schedPage_ptA R' W.sp
  refine ⟨SY.1, SY.2, J.sys.ent.user.ksb kb, BlkOK.bxi hb, fun σ' m' => ?_⟩
  exact J7A.of_stepFixedA Fx W.vr kb W.al W.vu pn hsp
    (fun b hb o ho => by rw [kb]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ') (m := m') Fx W.ktK)

end

end

end Fl4ProofsA64.P3
