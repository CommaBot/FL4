/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **the P1 facts at the mid state of a register-writing invocation**.

WriteRegisters / CopyRegisters with a restart or a reschedule continue after their register writes, so the record at the mid
state needs `SysL/SymL/UserOK/BXI/J7A` there (`decodeFinA` only gives them at the final decode state). The register writes
are A64 P1's Reply-walk steps (`XJX.regT`); this module turns their `RpPost` into the five facts exactly as `epiP1A` does for
the epilogue, with the `DMD` step the identity (no state write).

* **`JStage3A.midFactsA`**.

Named premises: [P] `ArchTotal`, `ArchPlat`. New module.
-/
import Fl4ProofsA64.P3.Stage3P1StepA
import Fl4ProofsA64.P1.S1aCReplyTo
import Fl4ProofsA64.P1.S1aCBudget
import Fl4ProofsA64.P3.Stage3TcbRegInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **`SysL/SymL/UserOK/BXI/J7A` after a run of register writes** (module docstring). -/
theorem JStage3A.midFactsA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {t : U64} (ht : t ∈ H.tcbs) (P2 : RpPost st H Z.Cs OS Z.V ia ie Ac s s2)
    (hcap2 : ∃ x ∈ OS, capA st s2 x = .Thread t) :
    SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) Z H OS s2 σ' m' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hH := I.del.heap
  have hO := I.del.os
  have hc0 := J.core0
  have P2' := P2
  obtain ⟨B2, Y2, h2, -, xv2, -⟩ := P2'
  have bx2 : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
    obtain ⟨q, b, x, sc, sg⟩ := h2
    exact ⟨q, b, x, sg, sc⟩
  have d : DMD st H Z.Cs t s2 s2 := DMD.refl t h2 B2.ly.h0 Y2 B2.vr
  have hp : ∀ k, H t = some k → ¬ (ia ≤ t.val ∧ t.val < ie) → ∃ x ∈ OS, NamesA (capA st s2 x) t k := by
    intro k hk hia
    have e : H t = some .tcb := ht
    rw [e] at hk
    cases hk
    obtain ⟨x, hx, hc⟩ := hcap2
    exact ⟨x, hx, by rw [hc]; exact names_thread⟩
  have hvr' := I.del.vr
  obtain ⟨P3, k3⟩ := P2.dmdK hH hO I.del.sca hc0 hvr' J.ko hp d h2
  have d3 := (fun q => ⟨q.1, q.2, P3.2.2.2.2.1.1, P3.2.2.2.2.2⟩ :
      ArmQIAt st H Z.Cs OS Z.V ia ie s s2 ∧ TabKeepOrZero st s s2 →
        ArmQIAt st H Z.Cs OS Z.V ia ie s s2 ∧ TabKeepOrZero st s s2 ∧ ArmVsK st H OS Z.V s s2 ∧
          XferSlots2 st H OS Z.V s s2)
    (ArmQIAt.ofXC (Vc := Z.V) ⟨P3.1, P3.2.1⟩ ⟨Ac, P3.2.2.1⟩ P3.2.2.2.1 P3.2.2.2.2.1.1.toVs)
  have Fx := S1aStepFix.ofXfer2 (n := hPl.ipa) d3 I.del.vr I.fu I.vcc W.col W.df W.r2 W.sep W.hiK
  have hk : L.ksb s2 = L.ksb s := P3.2.2.2.2.1.1.1
  have hPN : PoolNamed st OS s2 := d3.1.2.2.2.2.2.1 W.pn
  have hsp : ∀ p, SchedPageA st Z OS s2 p → p ∈ Pt := by
    have Fx' := Fx
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx'
    exact schedPage_ptA R' W.sp
  refine ⟨P3.1, P3.2.1, J.sys.ent.user.ksb hk, bx2, fun σ' m' => ?_⟩
  exact J7A.of_stepFixedA Fx W.vr hk W.al W.vu hPN hsp (fun b hb o ho => by rw [hk]; exact W.ks b hb o ho)
    (J7R2K.of_stepFixedA (σ' := σ') (m := m') Fx W.ktK)


set_option maxHeartbeats 8000000 in
/-- **The register-write invariant's closure under `set_reg` of one thread** (as `epiP1A`'s `hR`). -/
theorem JStage3A.regClosureA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {t : U64} (ht : t ∈ H.tcbs) :
    ∀ s1 r v, (XKoQ st H Z.Cs OS ia ie Ac ∅ s s1 ∧ XV st H OS Z.V s s1) → r.val < 384 →
      obj.Tcb.set_reg st t s1 r v ⦃ s3 => XKoQ st H Z.Cs OS ia ie Ac ∅ s s3 ∧ XV st H OS Z.V s s3 ⦄ := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hH := I.del.heap
  have hO := I.del.os
  have hc0 := J.core0
  intro s1 r v ⟨h1, x1⟩ hr'
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s1) Pt := by
    rw [h1.2.1]; exact I.del.vr
  exact WP.spec_mono (XJX.regT (Vc := Z.V) hH hO hc0 h1.1.1 hvr1 ht hr')
    fun _ ⟨h3, k3, t3, a3⟩ => ⟨⟨⟨h3, OSKeep.trans' h1.1.2 k3⟩, h1.2.trans t3⟩, x1.trans (XV.keep a3 k3)⟩

/-- The invariant at the start. -/
theorem JStage3A.regStartA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m) :
    XKoQ st H Z.Cs OS ia ie Ac ∅ s s ∧ XV st H OS Z.V s s := by
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  exact ⟨⟨⟨XJX.start J.sys.sysl J.symL h, OSKeep.rfl' _⟩, TabKeep.refl s⟩, XV.refl s⟩

/-- The closing of a run of register writes into the Reply-walk post. -/
theorem JStage3A.regEndA {s2 : S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hf : XKoQ st H Z.Cs OS ia ie Ac ∅ s s2 ∧ XV st H OS Z.V s s2) :
    RpPost st H Z.Cs OS Z.V ia ie Ac s s2 ∧ ∀ z ∈ OS, capA st s2 z = capA st s z := by
  obtain ⟨⟨⟨Jx, k⟩, tk⟩, x⟩ := hf
  exact ⟨RpW.post ⟨Jx.sys, Jx.sym, Jx.blk, XC.keep k tk, x, (XferSlots.refl s).keep fun z hz => k.capA hz⟩,
    fun z hz => k.capA hz⟩

set_option maxHeartbeats 8000000 in
/-- **WriteRegisters' register block as a Reply-walk run** (module docstring). -/
theorem JStage3A.writeRegsRpA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {dest buf count caller : U64} (ht : dest ∈ H.tcbs) :
    (do
      let sGp ← (do
        let sFrame ← tcb.write_registers_loop0 st s dest buf caller count 0#u64
        tcb.write_registers_loop1 st sFrame dest buf caller count 0#u64)
      ok (L.wr sGp (Endp.regA dest layout.reg.NEXT_IP) (L.mem sGp (Endp.regA dest layout.reg.FAULT_IP)))) ⦃ s2 =>
      RpPost st H Z.Cs OS Z.V ia ie Ac s s2 ∧ ∀ z ∈ OS, capA st s2 z = capA st s z ⦄ := by
  have hR := J.regClosureA hA hPl ht
  refine WP.spec_bind (Pₘ := fun sGp => XKoQ st H Z.Cs OS ia ie Ac ∅ s sGp ∧ XV st H OS Z.V s sGp) ?_ fun sGp hG => ?_
  · exact WP.spec_bind (Pₘ := fun sF => XKoQ st H Z.Cs OS ia ie Ac ∅ s sF ∧ XV st H OS Z.V s sF)
      (tcb.write_registers_loop0.invA _ hR J.regStartA)
      fun sF hF => tcb.write_registers_loop1.invA _ hR hF
  · rw [← Endp.set_reg_eqA]
    exact WP.spec_mono (hR sGp _ (L.mem sGp (Endp.regA dest layout.reg.FAULT_IP)) hG
      (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])) fun s2 hf => J.regEndA hf

end

end

end Fl4ProofsA64.P3
