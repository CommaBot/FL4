/-
P3 (aarch64, A64-P3 Lift 3b labels): **the P1 facts across a scheduler-word step from a record state**.

The Stage-3 step lemmas (`setMcp_stepA`, `prio*_stepA`, `capInsertTcbSlotA`) take `SysL`, `SymL`, `UserOK`, `J7A` and
`BXI` at their post state. At the final decode state they come from `JSyscallA.decodeFinA`; this module gives them at
an intermediate state reached from a `JStage3A` state by a step that writes only `SchedStepNWA` words and is a P1
`DMD` step.

* **`JStage3A.p1StepA`**: from `J` at `s`, `WritesIn s s' SchedStepNWA`, a `DMD p s s'` step whose `p` is named by an
  `OS` cap, and `BlkOK` at `s'`: `SysL` and `SymL` (`SysL.dfMDO`), `UserOK` (`UserOK.ksb`), `BXI`, and `J7A` at any
  spec state (`ArmQIAt.ofWK`, `ArmVsK.ofW`, `S1aStepFix.ofKeep`, `J7A.of_stepFixedA`, as `J7A.of_rpPostA`).

Named premises: [P] `ArchTotal`, `ArchPlat`. New module.
-/
import Fl4ProofsA64.P3.Stage3FaultSetA
import Fl4ProofsA64.P1.MdbSspTail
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

/-- **The P1 facts across a scheduler-word `DMD` step** (module docstring). -/
theorem JStage3A.p1StepA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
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
  have osk : OSKeep st OS s s' := J.osKeep_stepNA w
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have notAs : ∀ b, SchedStepNWA (st := st) N E Rp Z m σ s b → ¬ AsW (L.ksb s) b := by
    rintro b hb ⟨o, o1, o2, -, rfl⟩
    have ev : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepNA (by omega) (by omega) hb
  have hvk : ArmVsK st H OS Z.V s s' := ArmVsK.ofW w fun Ub' Pt' hvr _ b hb hv => by
    rcases hv with hv | hv
    · exact J.vsr_offStepNA hvr (Or.inl hv) (notAs b hb) hb
    · exact notAs b hb hv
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
