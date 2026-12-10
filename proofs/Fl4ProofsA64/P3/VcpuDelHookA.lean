/-
P3 (aarch64, A64-P3 S4): **VCPU deletion / finalisation hooks on `JStage3TA`**.

Provides the `JStage3TA` refinement theorems for the VCPU deletion/finalisation chain
(synced to record edit #7 and `WS/handoff/s4-detach-stmt.lean` / `DelS4A`):
- `set_thread_state_running_stage3TA`: `sched.set_thread_state` setting a runnable TCB with
  cleared `RUN_VCPU` to `TS_RUNNING` on `JStage3TA` via `sc_set_runnable_stateA` +
  `set_thread_state_exAnyA` + `sts_all` + `JStage3TA.of_schedWr`.
- `vcpu_complete_run_stage3TA`: `vcpu.complete_run` refines `fl4CompleteRun` on `JStage3TA`.
- `vcpu_unbind_stage3TA`: `vcpu.unbind` refines `fl4VcpuUnbind` on `JStage3TA`, unconditionally
  clearing both `vc + 0` (`TCB`) and `vc + 24` (`RUN_CALLER`).
- `vcpu_finalise_stage3TA`: `vcpu.finalise` refines `fl4VcpuUnbind` on `JStage3TA`,
  unconditionally clearing both `vc + 0` (`TCB`) and `vc + 24` (`RUN_CALLER`) for `RvVcA`.
- `vcpu_detach_stage3TA`: `vcpu.detach` refines `fl4VcpuDetach` on `JStage3TA` (exact signature
  matching `WS/handoff/s4-detach-stmt.lean` and `DelS4A.detach`).

Re-exports `fl4Dissociate_comm_tcbFinA`, `fl4VcpuDetach_timeA`, `fl4VcpuEndRun_keeps_bindA`
via imports of `VcpuDelSpecA` (which imports `VcpuDelCommA`).

No new named premise (uses `[P] VcpuPlatAgreeA`, `[P] VcpuArchKeepsA`, `[P] VcpuVmRootA`,
and `[S] numNodes = 1`).
-/
import Fl4ProofsA64.P3.VcpuDelFrameA
import Fl4ProofsA64.P3.VcpuDelSpecA
import Fl4ProofsA64.P3.VcpuDelStepsA
import Fl4ProofsA64.P3.VcpuDelReadA
import Fl4ProofsA64.P3.Stage3SchedWrTA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.ReplyRunExA
import Fl4ProofsA64.P3.Stage3DelInA
import Fl4ProofsA64.P1.MdbSetTcbQ

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section hooks
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem lift_okH {α : Type} (x : α) : lift x = ok x := rfl

private theorem wa_zeroH (x : U64) : wa x 0#u64 = x := by
  apply UScalar.eq_of_val_eq
  have h0v : (0#u64).val = 0 := rfl
  rw [wa_valm, h0v, Nat.add_zero]; exact Nat.mod_eq_of_lt x.hBounds

private theorem u64_eq_of_bv_eqH {x y : U64} (h : x.bv = y.bv) : x = y := by
  apply UScalar.eq_of_val_eq; exact congrArg BitVec.toNat h

private theorem u64_sub_okH {x y : U64} (h : y.val ≤ x.val) :
    x - y = ok ⟨BitVec.ofNat 64 (x.val - y.val)⟩ := by
  change UScalar.sub x y = _
  unfold UScalar.sub
  rw [if_neg (Nat.not_lt.mpr h)]; rfl

private theorem u64_shl_u64_okH {x y : U64} (hy : y.val < 64) :
    x <<< y = ok ⟨x.bv <<< y.val⟩ := by
  change UScalar.shiftLeft x y = _
  unfold UScalar.shiftLeft
  have hy' : y.val < UScalarTy.numBits UScalarTy.U64 := hy
  rw [if_pos hy']; rfl

private theorem u64_shl_i32_okH {x : U64} {y : I32} (h0 : 0 ≤ y.val) (h64 : y.val < 64) :
    x <<< y = ok ⟨x.bv <<< y.val.toNat⟩ := by
  change UScalar.shiftLeft_IScalar x y = _
  unfold UScalar.shiftLeft_IScalar
  rw [if_pos h0]
  unfold UScalar.shiftLeft
  have h1 : y.toNat < UScalarTy.numBits UScalarTy.U64 := by
    change y.val.toNat < 64; omega
  rw [if_pos h1]; rfl

private theorem regs_sanitise_spsr_eqH (v : U64) :
    regs.sanitise layout.reg.SPSR_EL1 v = ok ⟨sanitiseRegister false .spsrEl1 v.bv⟩ := by
  unfold regs.sanitise
  rw [if_pos rfl, lift_okH, bind_ok]
  have hpu : regs.PSTATE_USER = ok 320#u64 := by
    unfold regs.PSTATE_USER
    rw [u64_shl_i32_okH (by decide) (by decide), bind_ok,
        u64_shl_i32_okH (by decide) (by decide), bind_ok]
    congr 1
  rw [hpu, bind_ok]
  congr 1
  apply u64_eq_of_bv_eqH
  unfold sanitiseRegister regs.PSTATE_FLAGS
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

private theorem msginfo_4_eqH :
    msginfo.MessageInfo.new 0#u64 0#u64 0#u64 4#u64 = ok ⟨0#u64, 0#u64, 0#u64, 4#u64⟩ ∧
    msginfo.MessageInfo.to_word ⟨0#u64, 0#u64, 0#u64, 4#u64⟩ = ok 4#u64 ∧
    (4#u64 : U64).bv = Fl4SpecA64.messageInfoToData ⟨4, 0, 0, 0⟩ := by
  refine ⟨by unfold msginfo.MessageInfo.new; rfl, ?_, by unfold Fl4SpecA64.messageInfoToData; decide⟩
  unfold msginfo.MessageInfo.to_word
  rw [lift_okH, bind_ok, u64_shl_i32_okH (by decide) (by decide), bind_ok,
      lift_okH, bind_ok, u64_shl_i32_okH (by decide) (by decide), bind_ok,
      lift_okH, bind_ok, lift_okH, bind_ok, u64_shl_i32_okH (by decide) (by decide), bind_ok,
      lift_okH, bind_ok, lift_okH, bind_ok]
  congr 1

private theorem msg_reg_0_3_eqH :
    msg.msg_register 0#u64 = ok layout.reg.X2 ∧
    msg.msg_register 1#u64 = ok layout.reg.X3 ∧
    msg.msg_register 2#u64 = ok layout.reg.X4 ∧
    msg.msg_register 3#u64 = ok layout.reg.X5 :=
  ⟨by unfold msg.msg_register; rfl, by unfold msg.msg_register; rfl,
   by unfold msg.msg_register; rfl, by unfold msg.msg_register; rfl⟩

private theorem tcb_set_reg_eqH (s : S) (t r v : U64) :
    obj.Tcb.set_reg st t s r v = ok (L.wr s (Endp.regA t r) v) := by
  unfold obj.Tcb.set_reg Endp.regA
  rw [lift_okH, bind_ok, lift_okH, bind_ok, lift_okH, bind_ok, L.write_eq]

private theorem tcb_reg_eqH (s : S) (t r : U64) :
    obj.Tcb.reg st t s r = ok (L.mem s (Endp.regA t r)) := by
  unfold obj.Tcb.reg Endp.regA
  rw [lift_okH, bind_ok, lift_okH, bind_ok, lift_okH, bind_ok, L.read_eq]

private theorem tcb_reg_addr_eqH {t r : U64} (hr : r.val < 384) (hfit : t.val + 4096 ≤ 2 ^ 64) :
    Endp.regA t r = wa t ⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩ := by
  unfold Endp.regA
  have hregs : layout.tcb.REGS = 256#u64 := by simp [layout.tcb.REGS]
  rw [hregs]
  apply UScalar.eq_of_val_eq
  have h256 : (256#u64 : U64).val = 256 := rfl
  have h8 : (8#u64 : U64).val = 8 := rfl
  have hmul : (core.num.U64.wrapping_mul r 8#u64).val = 8 * r.val := by
    rw [core.num.U64.wrapping_mul_val_eq, h8]
    have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
    rw [hs, Nat.mod_eq_of_lt (by omega)]; omega
  have hadd1 : (wa t 256#u64).val = t.val + 256 := by
    rw [wa_valm, h256]; exact Nat.mod_eq_of_lt (by omega)
  have hdv : (⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩ : U64).val = 256 + 8 * r.val := by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [wa_valm, hadd1, hmul, wa_valm, hdv, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem tcb_reg_in_vcpuWrH {Z : XSetsA} {OS : Set U64} {s : S}
    {t r : U64} (ht : t ∈ Z.T) (hfit : t.val + 4096 ≤ 2 ^ 64) (hr : r.val < 384) :
    VcpuWrNoStA st Z OS s (Endp.regA t r) := by
  rw [tcb_reg_addr_eqH hr hfit]
  refine Or.inr (Or.inl ⟨t, ht, ⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩, ?_, Or.inl ⟨?_, ?_⟩, rfl⟩)
  · have hdv : (⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩ : U64).val = 256 + 8 * r.val := by
      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hdv]; omega
  · have hdv : (⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩ : U64).val = 256 + 8 * r.val := by
      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hdv]; omega
  · have hdv : (⟨BitVec.ofNat 64 (256 + 8 * r.val)⟩ : U64).val = 256 + 8 * r.val := by
      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hdv]; omega

private theorem setObject_tcb_eqH {σ : State Unit} {t : ObjRef} {x x' : Tcb}
    (hkt : σ.kheap t = some (.tcb x)) :
    setObject (Z := Unit) t (.tcb x') σ = ({((), updKSc σ t (.tcb x'))}, False) := by
  unfold setObject getObject
  have hg0 : NonDet.getsThe (readObject (Z := Unit) t) σ = ({(.tcb x, σ)}, False) := by
    simp [NonDet.getsThe, readObject, hkt, NonDet.assertOpt]; rfl
  rw [nd_bind_oneSc hg0]
  have ha : NonDet.assert (σ := State Unit) (aType (.tcb x) = aType (.tcb x')) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, aType]
  rw [nd_bind_oneSc ha]; simp [updKSc, NonDet.get, NonDet.put]

private theorem asUser_eq_updH {α : Type} {σ : State Unit} {t : ObjRef} {x : Tcb}
    {f : NonDet UserContext α} {a : α} {uc' : UserContext}
    (hkt : σ.kheap t = some (.tcb x))
    (hf : f (archTcbContextGet x.tcbArch) = ({(a, uc')}, False)) :
    asUser (Z := Unit) t f σ = ({(a, updKSc σ t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }))}, False) := by
  unfold asUser
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hkt, NonDet.assertOpt]; rfl
  rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl), hf]
  have hsf : NonDet.selectF (σ := State Unit) ({(a, uc')}, False) σ = ({((a, uc'), σ)}, False) := by
    unfold NonDet.selectF; simp; ext ⟨x1, x2⟩; simp
  rw [nd_bind_oneSc hsf]
  dsimp only
  rw [nd_bind_oneSc (show (pure ({ x with tcbArch := archTcbContextSet uc' x.tcbArch } : Tcb) : SMonad Unit Tcb) σ = _ from rfl),
      nd_bind_oneSc (setObject_tcb_eqH hkt)]
  rfl

private theorem asUser_setReg_eqH {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hkt : σ.kheap t = some (.tcb x)) (r : Register) (v : Word) :
    let uc := x.tcbArch.tcbContext
    let x' := { x with tcbArch := { x.tcbArch with tcbContext := ⟨uc.userFpuState, Function.update uc.userRegs r v⟩ } }
    asUser (Z := Unit) t (setRegister r v) σ = ({((), updKSc σ t (.tcb x'))}, False) :=
  asUser_eq_updH hkt rfl

private theorem asUser_seqH {σ σ1 σ2 : State Unit} {t : ObjRef} {x : Tcb}
    {f : NonDet UserContext Unit} {g : NonDet UserContext Unit}
    {uc1 uc2 : UserContext}
    (hkt : σ.kheap t = some (.tcb x))
    (hf : f (archTcbContextGet x.tcbArch) = ({((), uc1)}, False))
    (hg : g uc1 = ({((), uc2)}, False))
    (h1 : asUser (Z := Unit) t f σ = ({((), σ1)}, False))
    (h2 : asUser (Z := Unit) t g σ1 = ({((), σ2)}, False)) :
    asUser (Z := Unit) t (do f; g) σ = ({((), σ2)}, False) := by
  have hfg : (do f; g) (archTcbContextGet x.tcbArch) = ({((), uc2)}, False) := by
    rw [nd_bind_oneSc hf]; exact hg
  have h1' : σ1 = updKSc σ t (.tcb { x with tcbArch := archTcbContextSet uc1 x.tcbArch }) :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h1.symm.trans (asUser_eq_updH hkt hf))))).2
  subst h1'
  have hkt1 : (updKSc σ t (.tcb { x with tcbArch := archTcbContextSet uc1 x.tcbArch })).kheap t =
      some (.tcb { x with tcbArch := archTcbContextSet uc1 x.tcbArch }) := by
    simp [updKSc, Function.update]
  have h2' : σ2 = updKSc (updKSc σ t (.tcb { x with tcbArch := archTcbContextSet uc1 x.tcbArch })) t
      (.tcb { x with tcbArch := archTcbContextSet uc2 x.tcbArch }) :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h2.symm.trans (asUser_eq_updH hkt1 hg))))).2
  have h2'' : σ2 = updKSc σ t (.tcb { x with tcbArch := archTcbContextSet uc2 x.tcbArch }) := by
    rw [h2']; simp [updKSc, Function.update_idem]
  rw [h2'']; exact asUser_eq_updH hkt hfg

private theorem VcpuRec6A.with_hw {Z : XSetsA} {H : Heap} {OS : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {s : S} {σ : Fl4SpecA64.State Unit} (R6 : VcpuRec6A st Z H OS Bf s σ) (hw' : HwRootA) :
    VcpuRec6A st { Z with hw := hw' } H OS Bf s σ :=
  ⟨R6.snap, R6.vcSym1, R6.vcSym2, R6.vcBack, R6.runBack, R6.vcOS, R6.frOff, R6.userFr, R6.frTh, R6.bfSpec⟩

private def j3aVcpuRec6A {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    VcpuRec6A st Z H OS Bf s σ :=
  ⟨J.vcSnap, J.vcSym1, J.vcSym2, J.vcBack, J.runBack, J.vcOS, J.sys.sysl.fo, J.userFr, J.frTh, J.bfSpec⟩

/-! ## Section 0b: `SysL ∧ SymL` transport for VCPU / `set_thread_state` writes on `JStage3A` -/

theorem sysL_symL_of_vwA
    {AR : A → HwRootA → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    {Cw : U64 → Prop}
    (w : WritesIn st s s' (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) Cw))
    (hi : L.idleW s' = L.idleW s)
    (hc : ∀ y, Cw y → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE) :
    SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' := by
  have hB : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := J.sys.ent.bxi.blk
  have h0 : H 0#u64 = none := J.sys.sysl.ly.h0
  have V := J.vcOK W J.vcOS
  have vty := J.vcTy W V.bcov
  have hW : ∀ b, VcW Z.V b → b ∈ H.omega ∧ b ∉ H.frame := fun b ⟨v, hv, o, ho, h8, e⟩ => by
    subst e; exact ⟨(vty.obj v hv).1 o ho h8 |>.2.1, (vty.obj v hv).1 o ho h8 |>.2.2⟩
  have d := DMB.ofVW (U := {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b}) (sd := s)
    hB h0 J.symL J.sys.sysl.vr (fun b hb => vty.usr b hb.1) (fun _ hb => hb.2) hW w hi hc
  have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
    rw [h0] at hk; cases hk
  exact SysL.dfMDB J.sys.ent.heap J.sys.ent.os V (fun b hb => (hW b hb).1) hB J.ap.sca hp0 hp0 J.sys.sysl d

private theorem vcpuWrNoSt_to_vwA
    {AR : A → HwRootA → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    {b : U64} (hb : VcpuWrNoStA st Z OS s b) :
    VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun _ => False) b := by
  rcases hb with ⟨v, hv, e | e | e⟩ | ⟨t, ht, K, hK, hcase, rfl⟩ |
      ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, h1, h2⟩
  · exact Or.inr (Or.inl ⟨v, hv, 0#u64, by decide, by decide, e.trans (wa_zeroH v).symm⟩)
  · exact Or.inr (Or.inl ⟨v, hv, 8#u64, by decide, by decide, e⟩)
  · exact Or.inr (Or.inl ⟨v, hv, 24#u64, by decide, by decide, e⟩)
  · have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    rcases hcase with ⟨hlo, hhi⟩ | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨t, htH, Or.inl ⟨K, hlo, hhi, hK, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t, htH, Or.inr (Or.inl rfl)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t, htH, Or.inr (Or.inr (Or.inl rfl))⟩))
  · have hp : FrAt H ptr bits := W.cc.fo y hy ptr sz r mp ept asid va hc bits hbits
    have hFo := (J.sys.sysl.fo y hy ptr sz r mp ept asid va hc bits hbits).1
    have hb12 : 12 ≤ bits.val := by
      cases sz <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
    exact Or.inl ⟨W.fu y hy ptr sz r mp ept asid va hc bits hbits b hal h1 h2,
      ⟨hp.word J.sys.ent.heap hal ⟨h1, h2⟩, hp.frBw hb12 ⟨h1, h2⟩, fun z hz g => by
        rcases hFo z hz with g' | g' <;> omega⟩,
      ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, h1, h2⟩⟩

private theorem sysL_symL_of_vcpuWrA
    {AR : A → HwRootA → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7FrA st J7]
    {Pt Ub Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits KLv : U64 → Nat}
    {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (W : J7UnpA st ar nA Z H OS s Pt Ub Pp' Tb' Hr Te Kt Lv' Re bits KLv)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (w : WritesIn st s s' (VcpuWrNoStA st Z OS s)) :
    SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' := by
  have wv := w.mono (fun _ hb => vcpuWrNoSt_to_vwA J W hb)
  have hi : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hal : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD) :=
      nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact w.mem_eq hal (fun hb => by
      have hna := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
      unfold LawfulStore.nodeBase at hna
      have hcpu128 : (L.cpu s).val < 128 := by
        obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN; have := (pcs _).1 J.sr.sch.cpuCs; omega
      have hfit := J.sys.ent.ksw
      have hks : (L.ksb s).val ≤ (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD).val ∧
          (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD).val < (L.ksb s).val + ksSizeA := by
        unfold ksSizeA; rw [hna, h8]; omega
      exact ks_off_vcpuWrCoreA (J.toVcpuCoreA hNoSw) hks.1 hks.2 hb)
  exact sysL_symL_of_vwA J W wv hi (fun _ h => h.elim)

/-! ## Section 1: `sched.set_thread_state ... TS_RUNNING` on `JStage3TA` and `JStage3A` -/

private structure StsRunOutA
    (AR : A → HwRootA → Prop) (Clock : A → Fl4SpecA64.MachineState → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (J7 : JSlotA S)
    (s s' : S) (a : A) (σ σ' : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (t : U64) (x : Fl4SpecA64.Tcb) : Prop where
  hsts : setThreadState (Z := Unit) (specPtr t) .running σ = ({((), σ')}, False)
  hkh' : σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := .running })).kheap
  hKhOther : ∀ p, p ≠ specPtr t → σ'.kheap p = σ.kheap p
  hcur : σ'.curThread = σ.curThread
  hms : σ'.machineState = σ.machineState
  hstepW : WritesIn st s s' (SchedStepWA (st := st) Z m σ s)
  hSpecS : SpecSchedA σ σ'
  hSSz : SSzA σ σ'
  hQk : QKeepA σ σ'
  bufAl' : UtBufAlA Z.T σ'
  ent' : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s'
  sq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R
  poolOff' : PoolOff st H Z.Cs OS s'
  sr' : SchedSRA st Z m κ s' σ'
  scCov' : ScCovA Z.C m σ'
  ep' : EpStateRel Z.T E Rp Bf (L.mem s') σ'
  ntfn' : NtfnStateRel N Z.T (L.mem s') σ'
  reply' : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack
  bufCover' : BufCover st Z.T Bf s' σ'
  idleNoFault' : IdleNoFaultA m σ'
  mcp' : McpRelA Z.T m (L.mem s') σ'
  yieldRel' : YieldRelA Z.T Z.C m (L.mem s') σ'
  sinv' : SInvXA σ' m n
  sidle' : SIdleA σ' m n
  runVcpu' : RunVcpuInv st Z.T s'
  vr'' : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s' r
  blkQ' : BlkQueuedA Z.T E N (L.mem s') σ'
  noSwitch' : ∀ u, σ'.schedulerAction ≠ .switchThread u
  j5' : J5A st Z H OS s' σ' m
  j7' : J7 Z H OS s' σ' m
  hSV' : SchedValidA σ'
  hR6' : VcpuRec6A st Z H OS Bf s' σ'
  hCl' : Clock a σ'.machineState
  kb : L.ksb s' = L.ksb s
  hc : L.cpu s' = L.cpu s
  osk : OSKeep st OS s s'
  w2 : WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)

set_option maxHeartbeats 1200000 in
private theorem set_thread_state_running_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hrun : runnable x.tcbState = true)
    (hrv0 : L.mem s (runVcpuA t) = 0#u64)
    (hOskStep : ∀ {s'}, WritesIn st s s' (SchedStepWA (st := st) Z m σ s) → OSKeep st OS s s')
    (hHeapOffNodes : ∀ {p : U64} {k : HKind}, H p = some k → ∀ {b : U64}, p.val ≤ b.val → b.val < p.val + 2 ^ k.bits →
      ¬ ((L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352))
    (hAsidOff : ∀ {b : U64}, (L.ksb s).val + 772352 ≤ b.val → b.val < (L.ksb s).val + 773376 →
      ¬ SchedStepWA (st := st) Z m σ s b)
    (hVsrOff : ∀ {b : U64}, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ AsW (L.ksb s) b →
      ¬ SchedStepWA (st := st) Z m σ s b)
    (hPpVsr : ∀ {s'}, WritesIn st s s' (SchedStepWA (st := st) Z m σ s) →
      ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt → VsKeep st (L.ksb s) Pt s s') :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      ∃ σ' : Fl4SpecA64.State Unit,
        StsRunOutA (st := st) AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J7 s s' a σ σ' m t x ⦄ := by
  have hst : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
  have hv : sched.TS_RUNNING.val = tsCodeA .running := by unfold sched.TS_RUNNING; rfl
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hRunC : Runnable (L.mem s (stA t)) := (runnable_iffA (hst t ht x hk)).2 hrun
  have hnb : ¬ Blocked (L.mem s (stA t)) := by
    intro hb
    rcases hRunC with h | h | h <;> rcases hb with h' | h' | h' <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hnr : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by
    intro h'
    rcases hRunC with h | h | h <;>
      (rw [h] at h'; have hv' := congrArg UScalar.val h'; simp [sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY] at hv')
  obtain ⟨-, hB, hX, hSg, hS⟩ := J.ent.bxi
  have hnoref : ∀ r ∈ H.replies, L.mem s (P1.rTcbA r) ≠ t :=
    hX.noref (J.sq.tcbs t htH) hnr (fun e => hnb (Or.inr (Or.inl e)))
  have hnb_run : ¬ Blocked sched.TS_RUNNING := by
    rintro (h | h | h) <;>
      (have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_SEND,
        sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN] at hv')
  have hne_rep : sched.TS_RUNNING ≠ sched.TS_BLOCKED_ON_REPLY ∧ sched.TS_RUNNING ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY] at hv',
     fun h => by have hv' := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_BLOCKED_ON_RECV] at hv'⟩
  have hrun_run : Runnable sched.TS_RUNNING := Or.inl rfl
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (sc_set_runnable_stateA J.sr hst ht hk hrun (ts := .running) rfl hv)
    (set_thread_state_exAnyA J.sr hst ht hk (ts := .running) rfl hv))
    (sts_all s t sched.TS_RUNNING Z.Q Z.R J.sq hB hX hS hSg htH hnb_run hne_rep (Or.inr hnb) hnoref
      ⟨fun _ _ _ _ _ => hrun_run, fun _ _ _ => hrun_run, fun _ => hrun_run⟩)) ?_
  rintro s' ⟨⟨⟨σ', hsts, sr', hst', hkh', wS⟩, ⟨-, -, -, -, -, w2⟩⟩, ⟨sq1, hB1, hX1, hS1, hSg1, -, -⟩⟩
  have sq' : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := sq1.congrX empty_congr
  have hσ'_eq : σ' = stsActA (updKSc σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t) :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1
      (congrArg Prod.fst (hsts.symm.trans (setThreadState_stsActExA hk .running))))
  have hms : σ'.machineState = σ.machineState := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hrq : σ'.readyQueues = σ.readyQueues := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hrls : σ'.releaseQueue = σ.releaseQueue := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hcur : σ'.curThread = σ.curThread := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hidle : σ'.idleThread = σ.idleThread := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hct : σ'.curTime = σ.curTime := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hcsc : σ'.curSc = σ.curSc := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have hact_cases : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread := by
    rw [hσ'_eq]; unfold stsActA; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hstepW : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) :=
    wS.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h))
      (fun e => by subst e; exact Or.inr (stA_tcbStepWA (fun u hu => J.sr.core.tcbs u hu) ht))
  have hSpecS : SpecSchedA σ σ' := by
    refine ⟨fun p => ?_,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
            by rw [hσ'_eq]; unfold stsActA; split <;> rfl⟩
    by_cases ep : p = specPtr t
    · subst ep
      refine Or.inr (Or.inl ⟨x, { x with tcbState := .running }, hk, by rw [hkh', updKSc_same],
        ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl (by rw [hkh', updKSc_kheap, Function.update_of_ne ep])
  have hSSz : SSzA σ σ' := fun p y k h => by
    by_cases ep : p = specPtr t
    · subst ep; rw [hkh', updKSc_same] at h; cases h
    · exact ⟨y, by rw [hkh', updKSc_kheap, Function.update_of_ne ep] at h; exact h⟩
  have kb := w2.1
  have hc := w2.2.1
  have osk := hOskStep hstepW
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => by
    unfold capA; rw [(osk y hy).1, (osk y hy).2.1]
  have hksFit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have hcpu_lt : (L.cpu s).val < 128 := by
    obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN
    have := (pcs (L.cpu s)).1 J.sr.sch.cpuCs; omega
  have hnode_val : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val =
      (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 16 := by
    have h16 : (layout.node.SCHED_ACTION : U64).val = 16 := by unfold layout.node.SCHED_ACTION; rfl
    have hna := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h16]; omega)
    rw [hna, h16]; rfl
  have hTcbOff : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (u ≠ t ∨ K ≠ 3328#u64) → L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K hK1 hK8 hne => by
    have hal := field_aligned (J.sr.core.tcbs u hu) hK1 hK8
    refine w2.mem_eq hal fun h => ?_
    rcases h with h | h
    · rw [stA_eq] at h
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have htH' : H t = some .tcb := htH
      have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
      have hft := J.ent.heap.fits t .tcb htH'; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hv1 : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hv2 : (wa t 3328#u64).val = t.val + 3328 := by
        rw [wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hev := congrArg UScalar.val h; rw [hv1, hv2] at hev
      rcases hne with eut | eK
      · have hd := J.ent.heap.disj u .tcb t .tcb huH htH' eut
        change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
      · exact eK (UScalar.eq_of_val_eq (by
          by_cases eut : u = t
          · subst eut; change K.val = 3328; omega
          · have hd := J.ent.heap.disj u .tcb t .tcb huH htH' eut
            change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega))
    · have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
      have hv1 : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hko := hHeapOffNodes huH (b := wa u K) (by omega) (by change (wa u K).val < u.val + 4096; omega)
      rw [h] at hko; exact hko ⟨by omega, by omega⟩
  have hNonTcb : ∀ p k, H p = some k → k ≠ .tcb → (∀ z, k ≠ .other z) →
      ∀ b, Aligned b → p.val ≤ b.val → b.val < p.val + 2 ^ k.bits → L.mem s' b = L.mem s b := by
    intro p k hp hkT hkO b hb h1 h2
    refine w2.mem_eq hb fun h => ?_
    rcases h with rfl | rfl
    · have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hne : p ≠ t := fun e => by rw [e, htH] at hp; cases hp; exact hkT rfl
      have hd := J.ent.heap.disj p k t .tcb hp htH hne
      have hv : (stA t).val = t.val + 3328 := by
        rw [stA_eq, wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      change p.val + 2 ^ k.bits ≤ t.val ∨ t.val + 4096 ≤ p.val at hd; omega
    · exact hHeapOffNodes hp h1 h2 ⟨by omega, by omega⟩
  have hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine hstepW.mem_eq (J.vsOk.al b hb) ?_
    by_cases ha : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := ha
      have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact hAsidOff (by omega) (by omega)
    · exact hVsrOff hb ha
  have hvsT : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := (utVsPt_keepA J.ent.vs kb hvs).1
  have ent' : EntryInvA3 st H Z.Cs OS U Ac Pp Tb Lv s' :=
    ppEntA3 J.ent ⟨⟨Z.Q, Z.R, sq'⟩, hB1, hX1, hS1, hSg1⟩ kb hvsT
  have poolOff' : PoolOff st H Z.Cs OS s' := by
    refine poolOff_keepTableA (Z := Z) J.poolOff kb fun i => ?_
    have hv := AtOff.v i
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hba : Aligned (wa (L.ksb s) (AtOff i)) := by
      have := J.j.1.ksbAl; show _ % 8 = 0; omega
    exact hstepW.mem_eq hba (hAsidOff (by omega) (by omega))
  have hKhOther : ∀ p, p ≠ specPtr t → σ'.kheap p = σ.kheap p := fun p hp => by
    rw [hkh', updKSc_kheap, Function.update_of_ne hp]
  have scCov' : ScCovA Z.C m σ' := fun p y k hp =>
    J.scCov p y k (by
      by_cases ep : p = specPtr t
      · subst ep; rw [hkh', updKSc_same] at hp; cases hp
      · exact (hKhOther p ep).symm.trans hp)
  have hBufEq : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 → L.mem s' (bufW bp.1 k) = L.mem s (bufW bp.1 k) := by
    intro bp hbp k hk
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    refine w2.mem_eq (J.iplaced.e.balign _ hbw) fun h => ?_
    rcases h with h | h
    · have hbt := J.iplaced.e.bt _ hbw t ht
      have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hv : (stA t).val = t.val + 3328 := by
        rw [stA_eq, wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      rw [h, hv] at hbt; omega
    · obtain ⟨p, len, hp, hlo, hhi⟩ := J.ipcPlace.buffer _ hbw
      have hks := J.sr.place.ks p (.other len) hp (fun irq => by cases J.sr.place.irqK hp irq)
      simp only [ObjKindA.size] at hks
      rw [h, hnode_val] at hlo hhi; unfold ksSizeA at hks; omega
  have ep' : EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
    refine ⟨fun e he => ?_, fun r hr => ?_, fun u hu => ?_, fun bp hbp k hk => ?_⟩
    · obtain ⟨ep0, hke, hrel⟩ := J.ep.ep e he
      have heH : H e = some .ep := J.utIpc.ep e he
      have hne : specPtr e ≠ specPtr t := fun eq => by
        have : e = t := specPtr_inj eq; rw [this, htH] at heH; cases heH
      have hfe := J.ent.heap.fits e .ep heH; simp only [HKind.bits] at hfe
      have hae := J.ent.heap.align e .ep heH; simp only [HKind.bits] at hae
      have heq : ∀ o : U64, o.val < 16 → o.val % 8 = 0 → L.mem s' (wa e o) = L.mem s (wa e o) := fun o ho1 ho8 => by
        have ev : (wa e o).val = e.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb e .ep heH (by intro h; cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; omega) (by omega) (by simp only [HKind.bits]; omega)
      refine ⟨ep0, by rw [hKhOther _ hne]; exact hke, ?_⟩
      refine hrel.frame (by unfold epHeadA layout.ep.HEAD; exact heq 0#u64 (by decide) (by decide))
        (by unfold epTSA layout.ep.TAIL_STATE; exact heq 8#u64 (by decide) (by decide)) fun y hy hq => ?_
      have hne_yt : y ≠ t := fun ey => by
        subst ey
        have hcode := (J.ep.at_tcb ht hk).st
        cases ep0 with
        | idleEP => simp [Endpoint.epQueue] at hq
        | sendEP q =>
          obtain ⟨-, xs, -, rfl, -, hxs⟩ := hrel
          obtain ⟨y', hy', e⟩ := List.mem_map.1 hq
          have := specPtr_inj e; subst this
          have h4 := (hxs y' hy').1; rw [hcode] at h4
          cases hs : x.tcbState with
          | ext e => cases e; rw [hs] at h4; simp [tsCode] at h4
          | _ => rw [hs] at h4 hrun; simp [tsCode, runnable] at h4 hrun
        | recvEP q =>
          obtain ⟨-, xs, -, rfl, -, hxs⟩ := hrel
          obtain ⟨y', hy', e⟩ := List.mem_map.1 hq
          have := specPtr_inj e; subst this
          have h3 := (hxs y' hy').1; rw [hcode] at h3
          cases hs : x.tcbState with
          | ext e => cases e; rw [hs] at h3; simp [tsCode] at h3
          | _ => rw [hs] at h3 hrun; simp [tsCode, runnable] at h3 hrun
      exact ⟨by rw [stA_eq, hTcbOff y hy 3328#u64 (by decide) (by decide) (Or.inl hne_yt), ← stA_eq],
             by unfold tBlockA; exact hTcbOff y hy _ (by simp) (by simp) (Or.inl hne_yt),
             by rw [prevA_eq']; exact hTcbOff y hy _ (by simp [prevOff]) (by simp [prevOff]) (Or.inl hne_yt),
             by rw [nextA_eq']; exact hTcbOff y hy _ (by simp [nextOff]) (by simp [nextOff]) (Or.inl hne_yt)⟩
    · obtain ⟨rp0, hkr, hrel⟩ := J.ep.reply r hr
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have hne : specPtr r ≠ specPtr t := fun eq => by
        have : r = t := specPtr_inj eq; rw [this, htH] at hrH; cases hrH
      have hfr := J.ent.heap.fits r .reply hrH; simp only [HKind.bits] at hfr
      have har := J.ent.heap.align r .reply hrH; simp only [HKind.bits] at har
      have hrt : L.mem s' (Endp.rTcbA r) = L.mem s (Endp.rTcbA r) := by
        unfold Endp.rTcbA layout.reply.TCB; rw [wa_zeroH]
        exact hNonTcb r .reply hrH (by intro h; cases h) (fun _ h => by cases h) r (by show r.val % 8 = 0; omega) (le_refl _) (by simp only [HKind.bits]; omega)
      exact ⟨rp0, by rw [hKhOther _ hne]; exact hkr, by rw [hrt]; exact hrel⟩
    · obtain ⟨y, hy, hrel⟩ := J.ep.tcb u hu
      by_cases eu : u = t
      · subst eu; rw [hk] at hy; cases hy
        refine ⟨{ x with tcbState := .running }, by rw [hkh', updKSc_same], ?_⟩
        refine ⟨by rw [hst' u hu _ (by rw [hkh', updKSc_same])]; rfl,
                (fun _ h => by simp [epBlocked] at h),
                (fun _ _ h => by cases h),
                (fun _ _ _ h => by cases h),
                (fun _ h => by cases h),
                (fun r => by
                  have hr := regIdxA_lt r
                  have hft := J.ent.heap.fits u .tcb htH; change u.val + 4096 ≤ 2 ^ 64 at hft
                  rw [tcb_reg_addr_eqH (by omega) hft]
                  have hdv : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ : U64).val = 256 + 8 * (regIdxA r).val := by
                    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hTcbOff u hu _ (by omega) (by omega) (Or.inr (by intro e; have := congrArg UScalar.val e; rw [hdv] at this; change 256 + 8 * (regIdxA r).val = 3328 at this; omega))]
                  rw [← tcb_reg_addr_eqH (by omega) hft]; exact hrel.regs r),
                (by unfold prioA; rw [hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))]; exact hrel.prio),
                (by unfold tFaultA; rw [hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))]; exact hrel.fault0),
                (by unfold tFaultA; rw [hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))]; exact hrel.faultT),
                (by unfold tBoundA; rw [hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))]; exact hrel.bound),
                (by unfold FaultRel tFaultA tFw0A tFw1A tFw2A tLfA tLf0A tLf1A
                    rw [hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
                        hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))]
                    exact hrel.faultR)⟩
      · have hne : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        refine ⟨y, by rw [hKhOther _ hne]; exact hy, hrel.frame (J.sr.core.tcbs u hu) fun b hb hbu => ?_⟩
        have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
        have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
        have hlt : b.val - u.val < 3664 := by have := hbu.2; unfold TOffN at this; omega
        have hb_eq : b = wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ := by
          apply UScalar.eq_of_val_eq; rw [wa_valm]
          have hdv : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
            show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hdv, Nat.add_sub_of_le hbu.1]; exact (Nat.mod_eq_of_lt (by omega)).symm
        have hdv : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hua := J.ent.heap.align u .tcb huH; change u.val % 4096 = 0 at hua
        have h8 : (b.val - u.val) % 8 = 0 := by have : b.val % 8 = 0 := hb; omega
        rw [hb_eq]; exact hTcbOff u hu _ (by omega) (by omega) (Or.inl eu)
    · rw [hBufEq bp hbp k hk, hms]; exact J.ep.buf bp hbp k hk
  have ntfn' : NtfnStateRel N Z.T (L.mem s') σ' := by
    refine ⟨fun n' hn' => ?_, fun u hu => ?_⟩
    · obtain ⟨nf, hkn, hrel⟩ := J.ntfn.ntfn n' hn'
      have hnH : H n' = some .ntfn := J.utIpc.ntfn n' hn'
      have hne : specPtr n' ≠ specPtr t := fun eq => by
        have : n' = t := specPtr_inj eq; rw [this, htH] at hnH; cases hnH
      have hfn := J.ent.heap.fits n' .ntfn hnH; change n'.val + 64 ≤ 2 ^ 64 at hfn
      have han := J.ent.heap.align n' .ntfn hnH; change n'.val % 64 = 0 at han
      have hnq : ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s' (wa n' o) = L.mem s (wa n' o) := fun o ho1 ho8 => by
        have ev : (wa n' o).val = n'.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact hNonTcb n' .ntfn hnH (by intro h; cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; omega) (by omega) (by change (wa n' o).val < n'.val + 64; omega)
      refine ⟨nf, by rw [hKhOther _ hne]; exact hkn, ?_⟩
      refine hrel.frame ⟨by unfold epHeadA layout.ep.HEAD; exact hnq 0#u64 (by decide) (by decide),
                         by unfold epTSA layout.ep.TAIL_STATE; exact hnq 8#u64 (by decide) (by decide),
                         by unfold nBadgeA; exact hnq _ (by simp [layout.ntfn.BADGE]) (by simp [layout.ntfn.BADGE]),
                         by unfold nBoundA; exact hnq _ (by simp [layout.ntfn.BOUND_TCB]) (by simp [layout.ntfn.BOUND_TCB]),
                         by unfold nScA; exact hnq _ (by simp [layout.ntfn.SC]) (by simp [layout.ntfn.SC])⟩ fun y hy hq => ?_
      have hne_yt : y ≠ t := fun ey => by
        subst ey
        have hblk := (hrel.obj.blocked hq).2.1
        have hcode := (J.ep.at_tcb ht hk).st; rw [hcode] at hblk
        cases hs : x.tcbState with
        | ext e => cases e; rw [hs] at hblk; simp [tsCode] at hblk
        | _ => rw [hs] at hblk hrun; simp [tsCode, runnable] at hblk hrun
      exact ⟨by rw [stA_eq, hTcbOff y hy 3328#u64 (by decide) (by decide) (Or.inl hne_yt), ← stA_eq],
             by unfold tBlockA; exact hTcbOff y hy _ (by simp) (by simp) (Or.inl hne_yt),
             by rw [prevA_eq']; exact hTcbOff y hy _ (by simp [prevOff]) (by simp [prevOff]) (Or.inl hne_yt),
             by rw [nextA_eq']; exact hTcbOff y hy _ (by simp [nextOff]) (by simp [nextOff]) (Or.inl hne_yt)⟩
    · obtain ⟨y, hy, hrel⟩ := J.ntfn.tcb u hu
      by_cases eu : u = t
      · subst eu; rw [hk] at hy; cases hy
        refine ⟨{ x with tcbState := .running }, by rw [hkh', updKSc_same],
          ⟨(by rw [hst' u hu _ (by rw [hkh', updKSc_same])]; rfl),
           (fun _ hn => by cases hn),
           (by rw [badgeRegA_eq, hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)), ← badgeRegA_eq]; exact hrel.badge),
           (by rw [prioA_eq', hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)), ← prioA_eq']; exact hrel.prio)⟩⟩
      · have hne : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        exact ⟨y, by rw [hKhOther _ hne]; exact hy,
          ⟨(by rw [stA_eq, hTcbOff u hu _ (by simp) (by simp) (Or.inl eu), ← stA_eq]; exact hrel.st),
           (fun n' hn => by unfold tBlockA; rw [hTcbOff u hu _ (by simp) (by simp) (Or.inl eu)]; exact hrel.blk n' hn),
           (by rw [badgeRegA_eq, hTcbOff u hu _ (by simp) (by simp) (Or.inl eu), ← badgeRegA_eq]; exact hrel.badge),
           (by rw [prioA_eq', hTcbOff u hu _ (by simp) (by simp) (Or.inl eu), ← prioA_eq']; exact hrel.prio)⟩⟩
  have reply' : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_)
      (fun c _ y k h => ⟨y, k, by rw [hKhOther _ (fun e => by rw [e, hk] at h; cases h)]; exact h, rfl⟩)
      (fun r _ y h => ⟨y, by
        by_cases e : specPtr r = specPtr t
        · rw [e, hkh', updKSc_same] at h; cases h
        · exact (hKhOther _ e).symm.trans h, rfl⟩)
    have hrH : H r = some .reply := J.utIpc.reply r hr
    have hfr := J.ent.heap.fits r .reply hrH; change r.val + 32 ≤ 2 ^ 64 at hfr
    have har := J.ent.heap.align r .reply hrH; change r.val % 32 = 0 at har
    have hrq : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := fun o ho1 ho8 => by
      have ev : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact hNonTcb r .reply hrH (by intro h; cases h) (fun _ h => by cases h) _ (by show _ % 8 = 0; omega) (by omega) (by change (wa r o).val < r.val + 32; omega)
    exact ⟨hrq _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
           hrq _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have bufCover' : BufCover st Z.T Bf s' σ' := by
    intro u hu y b sb v hy hb hl
    have hib : IbSame (L := L) s s' u := by
      refine ⟨hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)), ?_, ?_⟩
      · rw [sbWordA_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
      · rw [sbWordA8_eq]; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    rw [lookup_ipc_buffer_sameA hib] at hl
    by_cases eu : u = t
    · rcases eu with rfl; rw [hkh', updKSc_same] at hy; cases hy
      exact J.bufCover u hu x b sb v hk hb hl
    · rw [hKhOther _ (fun e => eu (specPtr_inj e))] at hy
      exact J.bufCover u hu y b sb v hy hb hl
  have idleNoFault' : IdleNoFaultA m σ' := fun c hc' => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc'
    by_cases e : m.idleThreadOf c = specPtr t
    · rw [e, hk] at hy; cases hy
      exact ⟨{ x with tcbState := .running }, by rw [e, hkh', updKSc_same], hf⟩
    · exact ⟨y, by rw [hKhOther _ e]; exact hy, hf⟩
  have mcp' : McpRelA Z.T m (L.mem s') σ' :=
    J.mcp.congrA (fun u hu => ⟨by unfold mcpA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide)),
        by unfold flagsA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))⟩) (fun u hu y hy => by
      by_cases eu : u = t
      · rcases eu with rfl; rw [hk] at hy; cases hy
        exact ⟨{ x with tcbState := .running }, by rw [hkh', updKSc_same], rfl, rfl⟩
      · exact ⟨y, by rw [hKhOther _ (fun e => eu (specPtr_inj e))]; exact hy, rfl, rfl⟩)
  have yieldRel' : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    have hye : ∀ u ∈ Z.T, L.mem s' (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact hTcbOff u hu _ (by simp) (by simp) (Or.inr (by decide))
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k h p hp => ?_⟩
    · obtain ⟨y, hy, e⟩ := J.yieldRel.tcb u hu
      by_cases eu : u = t
      · rcases eu with rfl; rw [hk] at hy; cases hy
        exact ⟨{ x with tcbState := .running }, by rw [hkh', updKSc_same], by rw [hye u hu]; exact e⟩
      · exact ⟨y, by rw [hKhOther _ (fun e => eu (specPtr_inj e))]; exact hy, by rw [hye u hu]; exact e⟩
    · rw [hye u hu] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc u hu h
      exact ⟨hC, y, k, by rw [hKhOther _ (fun eq => by rw [eq, hk] at hy; cases hy)]; exact hy, e⟩
    · have h0 : σ.kheap (scNameA m c) = some (.schedContext y k) := by
        by_cases e : scNameA m c = specPtr t
        · rw [e, hkh', updKSc_same] at h; cases h
        · rwa [hKhOther _ e] at h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hcc y k h0 p hp
      exact ⟨u, hu, e1, by rw [hye u hu]; exact e2⟩
  have htNotIdle : x.tcbState ≠ .idleThreadState := fun hi => by rw [hi] at hrun; exact absurd hrun (by decide)
  have htNeIdle : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have htNeCurIdle : σ.idleThread ≠ specPtr t := fun e => by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb; rw [e, hk] at hy; cases hy; exact htNotIdle hs
  have hSpecCapEq : ∀ sl, specCapAtA σ' sl = specCapAtA σ sl := fun sl => by
    unfold specCapAtA
    by_cases e : sl.1 = specPtr t
    · rw [e, hkh', updKSc_same, hk]; rfl
    · rw [hKhOther _ e]
  have hcn : σ'.consumedTime = σ.consumedTime := by
    rw [hσ'_eq]; unfold stsActA; split <;> rfl
  have CF := CurFactsA.back (σ := σ) (σ' := σ') ⟨J.sinv.zc, J.sinv.rlsRun, J.sinv.curScReady⟩
    (fun t' h => by rw [hrls] at h; exact h) hcn hcsc hct
    (fun t' x' hx' => by
      by_cases e : t' = specPtr t
      · subst e; rw [hkh', updKSc_same] at hx'; cases hx'; exact ⟨x, hk, rfl⟩
      · exact ⟨x', by rw [← hKhOther _ e]; exact hx', rfl⟩)
    (fun t' x0 hx0 _ => by
      by_cases e : t' = specPtr t
      · subst e; rw [hk] at hx0; cases hx0
        exact ⟨{ x with tcbState := .running }, by rw [hkh', updKSc_same], fun _ => rfl⟩
      · exact ⟨x0, by rw [hKhOther _ e]; exact hx0, id⟩)
    (fun y k hy => by
      have hneSc : σ.curSc ≠ specPtr t := fun e => by
        obtain ⟨y1, k1, h1⟩ := J.sinv.curSc
        rw [e, hk] at h1; cases h1
      rw [hKhOther _ hneSc] at hy
      exact ⟨y, hy, fun a => ⟨a, id⟩⟩)
  have sinv' : SInvXA σ' m n :=
    { mc := J.sinv.mc
      view := by unfold McView; rw [hidle]; exact J.sinv.view
      curTcb := by
        obtain ⟨y, hy⟩ := J.sinv.curTcb
        rw [hcur]
        by_cases e : σ.curThread = specPtr t
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, hkh', updKSc_same]⟩
        · exact ⟨y, by rw [hKhOther _ e]; exact hy⟩
      idleTcb := by
        obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
        exact ⟨y, by rw [hidle, hKhOther _ htNeCurIdle]; exact hy, hs⟩
      onlyIdle := fun p y hy hs => by
        by_cases e : p = specPtr t
        · rw [e, hkh', updKSc_same] at hy; cases hy; cases hs
        · rw [hKhOther _ e] at hy; exact J.sinv.onlyIdle p y hy hs
      idleSc := by
        obtain ⟨y, sc, k, hy, hsc1, hsc2, hsc3⟩ := J.sinv.idleSc
        have hneSc : Fl4SpecA64.idleScPtr ≠ specPtr t := fun e => by rw [e, hk] at hsc2; cases hsc2
        exact ⟨y, sc, k, by rw [hidle, hKhOther _ htNeCurIdle]; exact hy, hsc1,
          by rw [hKhOther _ hneSc]; exact hsc2, by rw [hidle]; exact hsc3⟩
      curSc := by
        obtain ⟨sc, k, hsc⟩ := J.sinv.curSc
        have hneSc : σ.curSc ≠ specPtr t := fun e => by rw [e, hk] at hsc; cases hsc
        exact ⟨sc, k, by rw [hcsc, hKhOther _ hneSc]; exact hsc⟩
      ctQ := fun ha d p => by
        rw [hcur, hrq]
        rcases hact_cases with h | h
        · exact J.sinv.ctQ (h.symm.trans ha) d p
        · rw [h] at ha; cases ha
      idleQ := fun d p c hc => by rw [hrq]; exact J.sinv.idleQ d p c hc
      rq := fun d p q hq => by
        rw [hrq] at hq
        obtain ⟨y, hy, hry⟩ := J.sinv.rq d p q hq
        by_cases e : q = specPtr t
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, hkh', updKSc_same], rfl⟩
        · exact ⟨y, by rw [hKhOther _ e]; exact hy, hry⟩
      rls := fun q hq => by
        rw [hrls] at hq
        obtain ⟨y, hy⟩ := J.sinv.rls q hq
        by_cases e : q = specPtr t
        · rw [e, hk] at hy; cases hy; exact ⟨{ x with tcbState := .running }, by rw [e, hkh', updKSc_same]⟩
        · exact ⟨y, by rw [hKhOther _ e]; exact hy⟩
      rpos := fun p sc k hsc => by
        have hneSc : p ≠ specPtr t := fun e => by rw [e, hkh', updKSc_same] at hsc; cases hsc
        rw [hKhOther _ hneSc] at hsc; exact J.sinv.rpos p sc k hsc
      irqN := by
        have hirqn : σ'.interruptIrqNode = σ.interruptIrqNode := hSpecS.irqN
        have hcnIff : ∀ p sz cn, σ'.kheap p = some (.cnode sz cn) ↔ σ.kheap p = some (.cnode sz cn) := fun p sz cn => by
          by_cases e : p = specPtr t
          · rw [e, hkh', updKSc_same, hk]; simp
          · rw [hKhOther _ e]
        have hi := J.sinv.irqN
        refine ⟨⟨⟨fun irq1 irq2 h1 h2 heq => by rw [hirqn] at heq; exact hi.node.1.1 irq1 irq2 h1 h2 heq,
                  fun irq h1 => by
                    obtain ⟨cn, hcn, hwf⟩ := hi.node.1.2 irq h1
                    exact ⟨cn, by rw [hirqn, hcnIff]; exact hcn, hwf⟩⟩,
                fun irq h1 sz hcn => by
                  obtain ⟨cn, hcn', hwf⟩ := hcn
                  rw [hirqn, hcnIff] at hcn'
                  exact hi.node.2 irq h1 sz ⟨cn, hcn', hwf⟩⟩,
                fun irq h1 o b a ho hcap => by
                  rw [hirqn] at ho
                  by_cases e : σ.interruptIrqNode irq = specPtr t
                  · rw [e, hkh', updKSc_same] at ho; cases ho
                    exact hi.slot irq h1 (.tcb x) b a (by rw [e]; exact hk) hcap
                  · rw [hKhOther _ e] at ho; exact hi.slot irq h1 o b a ho hcap,
                fun p o b a ho hcap => by
                  rw [hirqn]
                  by_cases e : p = specPtr t
                  · rw [e, hkh', updKSc_same] at ho; cases ho
                    exact hi.ref p (.tcb x) b a (by rw [e]; exact hk) hcap
                  · rw [hKhOther _ e] at ho; exact hi.ref p o b a ho hcap⟩
      zc := CF.1
      rlsRun := CF.2.1
      curScReady := CF.2.2
      faultSt := fun p y hy hf => by
        by_cases e : p = specPtr t
        · subst e; rw [hkh', updKSc_same] at hy; cases hy
          have h0 := J.sinv.faultSt (specPtr t) x hk hf
          exact absurd hrun (by rw [h0.notRun]; decide)
        · rw [hKhOther _ e] at hy; exact J.sinv.faultSt p y hy hf }
  have sidle' : SIdleA σ' m n :=
    { f3 := fun c hc => by
        obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
        exact ⟨y, by rw [hKhOther _ (htNeIdle c hc)]; exact hy, hs⟩
      f4 := fun y k hy => by
        have hne : Fl4SpecA64.idleScPtr ≠ specPtr t := fun e => by rw [e, hkh', updKSc_same] at hy; cases hy
        rw [hKhOther _ hne] at hy; exact J.sidle.f4 y k hy
      f5 := fun p y k hy he => by
        have hne : p ≠ specPtr t := fun e => by rw [e, hkh', updKSc_same] at hy; cases hy
        rw [hKhOther _ hne] at hy; rw [hidle] at he; exact J.sidle.f5 p y k hy he
      f6 := J.sidle.f6.of_eq hSpecCapEq
      f7 := fun y k hy => by
        have hne : Fl4SpecA64.idleScPtr ≠ specPtr t := fun e => by rw [e, hkh', updKSc_same] at hy; cases hy
        rw [hKhOther _ hne] at hy; rw [hct]; exact J.sidle.f7 y k hy
      idleSlot := fun c hc =>
        (idleVtSameA (hKhOther _ (htNeIdle c hc)) (J.sidle.idleSlot c hc) (J.sidle.idleBound c hc)).1
      idleBound := fun c hc =>
        (idleVtSameA (hKhOther _ (htNeIdle c hc)) (J.sidle.idleSlot c hc) (J.sidle.idleBound c hc)).2 }
  have runVcpu' : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have hrv : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA; exact hTcbOff u hu 3672#u64 (by simp) (by simp) (Or.inr (by decide))
    rw [hrv] at h0
    have hne : u ≠ t := fun e => h0 (e ▸ hrv0)
    rw [stA_eq, hTcbOff u hu 3328#u64 (by simp) (by simp) (Or.inl hne), ← stA_eq]
    exact J.runVcpu u hu h0
  have vr'' : ∀ sc ∈ Z.C, ∀ r ∈ stack sc, RBlk st s' r := by
    intro sc hsc r hr
    have h0 := J.vr sc hsc r hr
    have hrRp : r ∈ Rp := (J.reply.stackRel sc hsc).2.1 r hr
    have hrH : H r = some .reply := J.utIpc.reply r hrRp
    have hfr := J.ent.heap.fits r .reply hrH; change r.val + 32 ≤ 2 ^ 64 at hfr
    have har := J.ent.heap.align r .reply hrH; change r.val % 32 = 0 at har
    have hrt : L.mem s' (P1.rTcbA r) = L.mem s (P1.rTcbA r) := by
      unfold P1.rTcbA layout.reply.TCB; rw [wa_zeroH]
      exact hNonTcb r .reply hrH (by intro h; cases h) (fun _ h => by cases h) r (by show r.val % 8 = 0; omega) (le_refl _) (by change r.val < r.val + 32; omega)
    have hne_t : L.mem s (P1.rTcbA r) ≠ t := fun et => by
      have hb := congrArg UScalar.val h0.blk; rw [et, (J.ep.at_tcb ht hk).st] at hb
      cases hs : x.tcbState with
      | ext e => cases e; rw [hs] at hb; simp [tsCode, sched.TS_BLOCKED_ON_REPLY] at hb
      | _ => rw [hs] at hb hrun; simp [tsCode, runnable, sched.TS_BLOCKED_ON_REPLY] at hb hrun
    have huT : L.mem s (P1.rTcbA r) ∈ Z.T := by
      rw [← J.tcbs]
      exact (J.ent.bxi.2.2.1.2.1.back r hrH h0.tcb).2.1
    have hst_eq : L.mem s' (stA (L.mem s (P1.rTcbA r))) = L.mem s (stA (L.mem s (P1.rTcbA r))) := by
      rw [stA_eq, hTcbOff _ huT 3328#u64 (by simp) (by simp) (Or.inl hne_t), ← stA_eq]
    exact ⟨by rw [hrt]; exact h0.tcb, by rw [hrt, hst_eq]; exact h0.blk⟩
  have blkQ' : BlkQueuedA Z.T E N (L.mem s') σ' :=
    { ep := fun u hu y hy e hb => by
        by_cases eu : specPtr u = specPtr t
        · rw [eu, hkh', updKSc_same] at hy; cases hy; simp [epBlocked] at hb
        · rw [hKhOther _ eu] at hy
          obtain ⟨a, ep0, b, c⟩ := J.blkQ.ep u hu y hy e hb
          have hne : e ≠ specPtr t := fun eq => by rw [eq, hk] at b; cases b
          exact ⟨by unfold tBlockA; rw [hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide))]; exact a,
            ep0, by rw [hKhOther _ hne]; exact b, c⟩
      ntfn := fun u hu y hy p hb => by
        by_cases eu : specPtr u = specPtr t
        · rw [eu, hkh', updKSc_same] at hy; cases hy; cases hb
        · rw [hKhOther _ eu] at hy
          obtain ⟨a, nf0, q, b, c, d⟩ := J.blkQ.ntfn u hu y hy p hb
          have hne : p ≠ specPtr t := fun eq => by rw [eq, hk] at b; cases b
          exact ⟨by unfold tBlockA; rw [hTcbOff u hu 3336#u64 (by simp) (by simp) (Or.inr (by decide))]; exact a,
            nf0, q, by rw [hKhOther _ hne]; exact b, c, d⟩ }
  have noSwitch' : ∀ u, σ'.schedulerAction ≠ .switchThread u := fun u => by
    rcases hact_cases with h | h
    · rw [h]; exact J.noSwitch u
    · rw [h]; intro e; cases e
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun y hy hn => J.j5.2.2 y hy hn)
  have j5' : J5A st Z H OS s' σ' m := by
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb ?_⟩, J.j5.2.1,
      fun y hy hn => by rw [capE y hy]; exact J.j5.2.2 y hy hn⟩
    intro i hi
    have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
    have hv := irqWordA_val J.sr.ksFit hi
    have hal : Aligned (irqWordA (L.ksb s) i) := by
      have := J.j.1.ksbAl; show _ % 8 = 0; omega
    rw [eI]
    refine w2.mem_eq hal fun h => ?_
    rcases h with h | h
    · have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hstV : (stA t).val = t.val + 3328 := by
        rw [stA_eq, wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hkt := J.sr.tcb_ks ht; unfold ksSizeA at hkt
      rw [h, hstV] at hv; omega
    · rw [h, hnode_val] at hv; omega
  have j7' : J7 Z H OS s' σ' m :=
    J7PpKA.keep (st := st) _ _ _ _ _ σ σ' _ J.j7 kb osk (hPpVsr hstepW)
  have bufAl' : UtBufAlA Z.T σ' := fun u hu y hy => by
    by_cases eu : u = t
    · rcases eu with rfl; rw [hkh', updKSc_same] at hy; cases hy; exact J.bufAl u hu x hk
    · rw [hKhOther _ (fun e => eu (specPtr_inj e))] at hy; exact J.bufAl u hu y hy
  have hQk : QKeepA σ σ' := by
    have tc : ∀ p o, σ'.kheap p = some o → (∀ y, o ≠ .tcb y) → σ.kheap p = some o := fun p o hp hn => by
      by_cases e : p = specPtr t
      · subst e; rw [hkh', updKSc_same] at hp; cases hp; exact absurd rfl (hn _)
      · rw [hKhOther _ e] at hp; exact hp
    refine ⟨fun q y hy => ?_, fun p x' hp => ⟨x', tc _ _ hp (fun _ h => by cases h), List.Sublist.refl _⟩,
      fun p x' hp => ⟨x', tc _ _ hp (fun _ h => by cases h), List.Sublist.refl _⟩,
      fun p y k hp => ⟨y, k, tc _ _ hp (fun _ h => by cases h), fun r => ⟨r, id⟩⟩,
      fun p y hp => ⟨y, tc _ _ hp (fun _ h => by cases h), id⟩,
      ⟨by rw [hσ'_eq]; unfold stsActA; split <;> rfl, by rw [hσ'_eq]; unfold stsActA; split <;> rfl,
        by rw [hσ'_eq]; unfold stsActA; split <;> rfl, by rw [hσ'_eq]; unfold stsActA; split <;> rfl⟩⟩
    by_cases e : q = specPtr t
    · subst e; rw [hkh', updKSc_same] at hy; cases hy; exact ⟨x, hk, rfl⟩
    · rw [hKhOther _ e] at hy; exact ⟨y, hy, rfl⟩
  have hSV' : SchedValidA σ' := by
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, by rw [hKhOther p (fun h => by rw [h, hk] at e; cases e)]; exact e, act⟩
    have tcbAct : ∀ p, (∃ y c, σ.kheap p = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, σ'.kheap p = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ' c := fun p ⟨y, c, e, es, act⟩ => by
      by_cases h : p = specPtr t
      · rw [h] at e ⊢; rw [hk] at e; cases e; exact ⟨{ x with tcbState := .running }, c, by rw [hkh', updKSc_same], es, sc _ act⟩
      · exact ⟨y, c, by rw [hKhOther p h]; exact e, es, sc _ act⟩
    refine ⟨fun d p u hm => ?_, fun e1 e2 => ?_, fun u x' c e1 e2 e3 => ?_, fun u hu => ?_⟩
    · rw [hrq] at hm; obtain ⟨a0, nr⟩ := hSV.rq d p u hm
      exact ⟨tcbAct u a0, by rw [hrls]; exact nr⟩
    · rcases hact_cases with h | h
      · rw [h] at e1; rw [hcur, hidle] at e2
        obtain ⟨act0, nr⟩ := hSV.act e1 e2
        exact ⟨by rw [hcur]; exact tcbAct _ act0, by rw [hcur, hrls]; exact nr⟩
      · rw [h] at e1; cases e1
    · by_cases h : u = specPtr t
      · subst h; rw [hkh', updKSc_same] at e1; cases e1; simp [BlockedTsA] at e2
      · rw [hKhOther u h] at e1; exact sc _ (hSV.blk u x' c e1 e2 e3)
    · rw [hrls] at hu; exact tcbAct u (hSV.rls u hu)
  have hVcEq : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho1 ho8
    obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
    have hvH := arm.vh v hv
    have hfv := J.ent.heap.fits v _ hvH; have hav := J.ent.heap.align v _ hvH
    simp only [HKind.bits] at hfv hav
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w2.mem_eq (by show _ % 8 = 0; omega) fun h => ?_
    rcases h with h | h
    · have hne : v ≠ t := fun e => by rw [e, htH] at hvH; cases hvH
      have hd := J.ent.heap.disj v (.other 12) t .tcb hvH htH hne
      have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hstV : (stA t).val = t.val + 3328 := by
        rw [stA_eq, wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      change v.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ v.val at hd
      have := congrArg UScalar.val h; rw [ev, hstV] at this; omega
    · have hko := hHeapOffNodes hvH (b := wa v o) (by omega) (by change (wa v o).val < v.val + 4096; omega)
      rw [h] at hko; exact hko ⟨by omega, by omega⟩
  have hSnap' : VcpuStateSnapA Z.V (L.mem s') σ' := by
    have hkv0f : ∀ v xv, σ'.kheap (specPtr v) = some (.archObj (.vcpu xv)) →
        σ.kheap (specPtr v) = some (.archObj (.vcpu xv)) := fun v xv hkv => by
      by_cases e : specPtr v = specPtr t
      · rw [e, hkh', updKSc_same] at hkv; cases hkv
      · rwa [hKhOther _ e] at hkv
    refine ⟨fun v hv xv hkv => ?_, fun v hv xv hkv => R6.snap.mask v hv xv (hkv0f v xv hkv)⟩
    have hkv0 := hkv0f v xv hkv
    have h0 := R6.snap.snap v hv xv hkv0
    exact ⟨fun r hr => by
             have hdv : (⟨BitVec.ofNat 64 (64 + 8 * r)⟩ : U64).val = 64 + 8 * r := by
               show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
             rw [hVcEq v hv _ (by omega) (by omega)]; exact h0.1 r hr,
           by rw [hVcEq v hv 16#u64 (by decide) (by decide)]; exact h0.2.1,
           by rw [hVcEq v hv 32#u64 (by decide) (by decide)]; exact h0.2.2.1,
           by rw [hVcEq v hv 40#u64 (by decide) (by decide)]; exact h0.2.2.2.1,
           by rw [hVcEq v hv 8#u64 (by decide) (by decide)]; exact h0.2.2.2.2⟩
  have hFrOff' : FrOff st Z.Cs OS (L.ksb s') s' := by
    rw [kb]
    intro u hu p0 sz0 r0 mp0 ept0 a0 va0 hc0 b0 hb0
    exact R6.frOff u hu p0 sz0 r0 mp0 ept0 a0 va0 ((capE u hu).symm.trans hc0) b0 hb0
  have hFrTh' : FrThA st Z.th OS s' := R6.frTh.keepA capE fun _ _ e => e
  have hUserFr' : UserFrSpecA st H OS s' σ' :=
    R6.userFr.keepA capE (fun _ _ e => e) fun p _ _ h => by
      rw [hKhOther p (fun e => by rw [e, hk] at h; cases h)]; exact h
  have hR6' : VcpuRec6A st Z H OS Bf s' σ' := by
    refine ⟨hSnap', fun u hu => ?_, fun v hv => ?_, fun v hv hv0 => ?_, fun u hu hu0 => ?_,
      R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
    · rw [hTcbOff u hu 3664#u64 (by simp) (by simp) (Or.inr (by decide))]
      intro hne
      have hvV := (J.vcRun.tcb u hu).resolve_left hne
      have h0 := hVcEq _ hvV 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0
      rw [h0]; exact R6.vcSym1 u hu hne
    · rw [hVcEq v hv 24#u64 (by decide) (by decide)]
      intro hne
      have huT := (J.vcRun.vcpu v hv).resolve_left hne
      unfold runVcpuA; rw [hTcbOff _ huT 3672#u64 (by simp) (by simp) (Or.inr (by decide))]
      exact R6.vcSym2 v hv hne
    · have h0 := hVcEq v hv 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0
      rw [h0] at hv0 ⊢
      have huT := (J.vcRun.vtcb v hv).resolve_left hv0
      rw [hTcbOff _ huT 3664#u64 (by simp) (by simp) (Or.inr (by decide))]
      exact R6.vcBack v hv hv0
    · unfold runVcpuA at hu0 ⊢
      rw [hTcbOff u hu 3672#u64 (by simp) (by simp) (Or.inr (by decide))] at hu0 ⊢
      have hvV : L.mem s (wa u 3672#u64) ∈ Z.V := (J.vcRun.run u hu).resolve_left hu0
      rw [hVcEq _ hvV 24#u64 (by decide) (by decide)]
      exact R6.runBack u hu hu0
  exact ⟨σ', ⟨hsts, hkh', hKhOther, hcur, hms, hstepW, hSpecS, hSSz, hQk, bufAl', ent', sq', poolOff', sr',
    scCov', ep', ntfn', reply', bufCover', idleNoFault', mcp', yieldRel', sinv', sidle', runVcpu', vr'', blkQ',
    noSwitch', j5', j7', hSV', hR6', by rw [hms]; exact hCl, kb, hc, osk, w2⟩⟩

/-- Setting a runnable TCB (with cleared `RUN_VCPU`) to `TS_RUNNING` refines
`setThreadState (specPtr t) .running` on `JStage3TA` without changing `Z`. -/
theorem set_thread_state_running_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hrun : runnable x.tcbState = true)
    (hrv0 : L.mem s (runVcpuA t) = 0#u64) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      ∃ σ' : Fl4SpecA64.State Unit,
        setThreadState (Z := Unit) (specPtr t) .running σ = ({((), σ')}, False) ∧
        σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := .running })).kheap ∧
        JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z H OS Bf s' σ' ∧
        Clock a σ'.machineState ∧
        σ'.machineState = σ.machineState ∧
        L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        OSKeep st OS s s' ∧
        WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      FrKeepA st OS s σ s' σ' ⦄ := by
  refine WP.spec_mono (set_thread_state_running_coreA J.toVcpuCoreA hSV R6 hCl ht hk hrun hrv0
    (fun w => J.osKeep_stepA w) (fun {_ _} hp {_} h1 h2 => J.heap_offNodesPA hp h1 h2)
    (fun {_} h1 h2 => J.asid_offStepA h1 h2) (fun {_} hb ha => J.vsr_offStepA J.vsOk hb ha)
    (fun w => J.pp_vsrA w)) ?_
  rintro s' ⟨σ', o⟩
  have sact' : SActA σ' :=
    { f1 := fun u hu => absurd hu (o.noSwitch' u)
      f2 := by
        obtain ⟨y, hy, hs⟩ := J.sact.f2
        rw [o.hcur]
        by_cases e : σ.curThread = specPtr t
        · rw [e, hk] at hy; cases hy
          exact ⟨{ x with tcbState := .running }, by rw [e, o.hkh', updKSc_same], Or.inl rfl⟩
        · exact ⟨y, by rw [o.hKhOther _ e]; exact hy, hs⟩ }
  have J' := JStage3TA.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    J o.hstepW o.hSpecS o.hSSz o.hQk (by rw [o.hms]) J.j.1.ar (fun _ _ => rfl) o.bufAl' o.ent' o.sq' o.poolOff' o.sr' o.scCov'
    o.ep' o.ntfn' o.reply' o.bufCover' o.idleNoFault' o.mcp' o.yieldRel' o.sinv' o.sidle' o.runVcpu' o.vr'' o.blkQ'
    o.noSwitch' sact' o.j5' o.j7'
  exact ⟨σ', o.hsts, o.hkh', J', o.hSV', o.hR6', o.hCl', o.hms, o.kb, o.hc, o.osk, o.w2,
    FrKeepA.of_off (fun u hu => by unfold capA; rw [(o.osk u hu).1, (o.osk u hu).2.1])
      (fun b al lv => by
        obtain ⟨-, nt, p, k, hpH, lo, hi⟩ := J.liveOffKerA al lv
        refine o.w2.mem_eq al fun h => ?_
        rcases h with h | h
        · exact nt t ht 3328#u64 (by decide) (h.trans (stA_eq t))
        · have hcpu_lt : (L.cpu s).val < 128 := by
            obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN
            have := (pcs (L.cpu s)).1 J.sr.sch.cpuCs; omega
          have hksFit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
          have hnode : (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION).val =
              (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + 16 := by
            have h16 : (layout.node.SCHED_ACTION : U64).val = 16 := by unfold layout.node.SCHED_ACTION; rfl
            have hna := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h16]; omega)
            rw [hna, h16]; rfl
          have hko := J.heap_offNodesPA hpH (b := b) lo hi
          rw [h] at hko; exact hko ⟨by omega, by omega⟩)
      (by rw [o.hms])⟩

/-- Setting a runnable TCB (with cleared `RUN_VCPU`) to `TS_RUNNING` refines
`setThreadState (specPtr t) .running` on `JStage3A` without requiring `SActA σ`
(valid even when `curThread` is in `.ext .runningVM`). -/
theorem set_thread_state_running_stage3A
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hCl : Clock a σ.machineState)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hrun : runnable x.tcbState = true)
    (hrv0 : L.mem s (runVcpuA t) = 0#u64) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      ∃ σ' : Fl4SpecA64.State Unit,
        setThreadState (Z := Unit) (specPtr t) .running σ = ({((), σ')}, False) ∧
        σ'.kheap = (updKSc σ (specPtr t) (.tcb { x with tcbState := .running })).kheap ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m ∧
        (∀ u, σ'.schedulerAction ≠ .switchThread u) ∧
        Clock a σ'.machineState ∧
        σ'.machineState = σ.machineState ∧
        L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        OSKeep st OS s s' ∧
        WritesIn st s s' (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
  refine WP.spec_mono (set_thread_state_running_coreA (J.toVcpuCoreA hNoSw) J.schedValid (j3aVcpuRec6A J) hCl ht hk hrun hrv0
    (fun w => J.osKeep_stepA w)
    (fun {p k} hp {_} h1 h2 ⟨n1, n2⟩ => by
      by_cases ho : ∃ z, k = HKind.other z
      · obtain ⟨z, rfl⟩ := ho; simp only [HKind.bits] at h2
        rcases J.ko.2 p z hp with h | h | h | h <;> omega
      · have := J.ko.1 p k hp (fun z e => ho ⟨z, e⟩); omega)
    (fun {_} h1 h2 => J.asid_offStepA h1 h2)
    (fun {_} hb ha => J.vsr_offStepA J.vsOk hb ha)
    (fun w Pt Ub vr b hb => w.mem_eq (vr.al b hb) (by
      by_cases ha : AsW (L.ksb s) b
      · obtain ⟨o, o1, o2, -, e⟩ := ha
        have hfit := J.sys.ent.ksw
        have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        exact J.asid_offStepA (by omega) (by omega)
      · exact J.vsr_offStepA vr hb ha))) ?_
  rintro s' ⟨σ', o⟩
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have wv : WritesIn st s s' (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun y => y = t)) :=
    o.w2.mono fun b hb => by
      rcases hb with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨t, htH, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨L.cpu s, J.sr.sch.cpuCs, layout.node.SCHED_ACTION,
          by unfold layout.node.SCHED_ACTION; decide, by unfold layout.node.SCHED_ACTION; decide, s, rfl, rfl⟩))
  have hi : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have h16 : layout.node.SCHED_ACTION.val = 16 := by unfold layout.node.SCHED_ACTION; rfl
    have hna8 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
    have hna16 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h16]; decide)
    unfold LawfulStore.nodeBase at hna8 hna16
    have hal : Aligned (L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD) :=
      nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [o.hc, nodeAt_of_ksb o.kb]
    refine o.w2.mem_eq hal fun h => ?_
    rcases h with h | h
    · have hft := J.sys.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
      have hstV : (stA t).val = t.val + 3328 := by
        rw [stA_eq, wa_valm]; change (t.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hkt := J.sr.tcb_ks ht; unfold ksSizeA at hkt
      have hcpu128 : (L.cpu s).val < 128 := by
        obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN; have := (pcs _).1 J.sr.sch.cpuCs; omega
      have hfit := J.sys.ent.ksw
      have ev := congrArg UScalar.val h; rw [hna8, h8, hstV] at ev; omega
    · have ev := congrArg UScalar.val h; rw [hna8, hna16, h8, h16] at ev; omega
  have hc_st : ∀ y, y = t → L.mem s (stA y) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s (stA y) ≠ sched.TS_INACTIVE := by
    intro y hy; rw [hy]
    have hRunC : Runnable (L.mem s (stA t)) := (runnable_iffA (J.ep.at_tcb ht hk).st).2 hrun
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      rcases hRunC with h' | h' | h' <;> rw [h'] at h <;>
        (have hv := congrArg UScalar.val h; simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
          sched.TS_BLOCKED_ON_REPLY, sched.TS_INACTIVE] at hv)
  obtain ⟨sysl', symL'⟩ := sysL_symL_of_vwA J W wv hi hc_st
  have J' := JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    J o.hstepW o.hSpecS o.hSSz o.hQk (by rw [o.hms]) J.j.1.ar (fun _ _ => rfl) o.bufAl' ⟨o.ent', sysl'⟩ o.sq'
    o.poolOff' o.sr' o.scCov' o.ep' o.ntfn' o.reply' o.bufCover' o.idleNoFault' o.mcp' o.yieldRel' o.sinv' o.sidle'
    o.runVcpu' o.blkQ' symL' o.hSV' o.j5' o.j7'
  exact ⟨σ', o.hsts, o.hkh', J', o.noSwitch', o.hCl', o.hms, o.kb, o.hc, o.osk, o.w2⟩

/-! ## Section 1b: Reusable `JStage3TA` micro-steps (clear run-link, single TCB reg write, dissoc, vm_root) -/

set_option maxHeartbeats 800000 in
/-- Clear `vc + 24 := 0` (`RUN_CALLER`) and `ct + 3672 := 0` (`RUN_VCPU`) in lockstep with
`fl4VcpuExtUpdate (specPtr vc) (runCaller := none) >> setRunVcpu (specPtr ct) none`. -/
private theorem vcpu_clear_run_pair_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {vc ct : U64} (hvc : vc ∈ Z.V) (hct : ct ∈ Z.T)
    (hlink : L.mem s (wa vc 24#u64) = ct) (hback : L.mem s (runVcpuA ct) = vc)
    {xv : Fl4SpecA64.Vcpu} {xt : Fl4SpecA64.Tcb}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    (hkt : σ.kheap (specPtr ct) = some (.tcb xt)) :
    let s1 := L.wr s (wa vc 24#u64) 0#u64
    let s2 := L.wr s1 (runVcpuA ct) 0#u64
    let σ' := updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } })))
      (specPtr ct) (.tcb { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } })
    JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s2 a σ' m ∧
    VcpuSpecStepA H σ σ' ∧
    WritesIn st s s2 (VcpuWrNoStA st Z OS s) ∧
    SchedValidA σ' ∧
    VcpuRec6A st Z H OS Bf s2 σ' ∧
    Clock a σ'.machineState ∧
    L.mem s2 (wa vc 24#u64) = 0#u64 ∧
    L.mem s2 (runVcpuA ct) = 0#u64 ∧
    (∀ v ∈ Z.V, L.mem s2 v = L.mem s v) ∧
    (∀ u ∈ Z.T, L.mem s2 (wa u 3664#u64) = L.mem s (wa u 3664#u64)) ∧
    (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (u ≠ ct ∨ o ≠ 3672#u64) → L.mem s2 (wa u o) = L.mem s (wa u o)) ∧
    L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
    OSKeep st OS s s2 ∧
      FrKeepA st OS s σ s2 σ' := by
  dsimp only
  set s1 := L.wr s (wa vc 24#u64) 0#u64
  set s2 := L.wr s1 (runVcpuA ct) 0#u64
  set σ' := updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } })))
    (specPtr ct) (.tcb { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } })
  obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hvH : H vc = some (.other 12) := arm.vh vc hvc
  have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
  have hne_spec : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv] at hkt; cases hkt
  have al_tcb : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa u o) := fun u hu o h1 h8 =>
    field_aligned (J.sr.core.tcbs u hu) h1 h8
  have al_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa v o) := fun v hv o h1 h8 => by
    have hv' := arm.vh v hv
    have hf := J.ent.heap.fits v _ hv'; have ha := J.ent.heap.align v _ hv'
    simp only [HKind.bits] at hf ha
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    show _ % 8 = 0; omega
  have hal_vc24 : Aligned (wa vc 24#u64) := al_vc vc hvc 24#u64 (by decide) (by decide)
  have hal_rt : Aligned (runVcpuA ct) := al_tcb ct hct 3672#u64 (by decide) (by decide)
  have hdisj_vc_t : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → wa v o ≠ runVcpuA ct := fun v hv o ho e => by
    have hv' := arm.vh v hv
    have hfv := J.ent.heap.fits v _ hv'; have hft := J.ent.heap.fits ct .tcb htH
    simp only [HKind.bits] at hfv hft
    have hne : v ≠ ct := fun eq => by rw [eq, htH] at hv'; cases hv'
    have hd := J.ent.heap.disj v (.other 12) ct .tcb hv' htH hne
    change v.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ v.val at hd
    have ev1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have ev2 : (runVcpuA ct).val = ct.val + 3672 := by
      unfold runVcpuA; rw [wa_valm]; change (ct.val + 3672) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have ev := congrArg UScalar.val e; rw [ev1, ev2] at ev; omega
  have hdisj_tcb_vc : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → wa u o ≠ wa vc 24#u64 := fun u hu o ho e => by
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    have hfu := J.ent.heap.fits u .tcb huH; have hfv := J.ent.heap.fits vc _ hvH
    simp only [HKind.bits] at hfu hfv
    have hne : u ≠ vc := fun eq => by rw [eq, hvH] at huH; cases huH
    have hd := J.ent.heap.disj u .tcb vc (.other 12) huH hvH hne
    change u.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ u.val at hd
    have ev1 : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have ev2 : (wa vc 24#u64).val = vc.val + 24 := by
      rw [wa_valm]; change (vc.val + 24) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have ev := congrArg UScalar.val e; rw [ev1, ev2] at ev; omega
  have hdisj_tcb_t : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → (u ≠ ct ∨ o ≠ 3672#u64) → wa u o ≠ runVcpuA ct := fun u hu o ho hne e => by
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    have hfu := J.ent.heap.fits u .tcb huH; have hft := J.ent.heap.fits ct .tcb htH
    simp only [HKind.bits] at hfu hft
    have ev1 : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have ev2 : (runVcpuA ct).val = ct.val + 3672 := by
      unfold runVcpuA; rw [wa_valm]; change (ct.val + 3672) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have ev := congrArg UScalar.val e; rw [ev1, ev2] at ev
    rcases hne with eut | eo
    · have hd := J.ent.heap.disj u .tcb ct .tcb huH htH eut
      change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
    · by_cases eut : u = ct
      · subst eut; exact eo (UScalar.eq_of_val_eq (by change o.val = 3672; omega))
      · have hd := J.ent.heap.disj u .tcb ct .tcb huH htH eut
        change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
  have hdisj_vc_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → (v ≠ vc ∨ o ≠ 24#u64) → wa v o ≠ wa vc 24#u64 := fun v hv o ho hne e => by
    have hv' := arm.vh v hv
    have hfv := J.ent.heap.fits v _ hv'; have hfvc := J.ent.heap.fits vc _ hvH
    simp only [HKind.bits] at hfv hfvc
    have ev1 : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have ev2 : (wa vc 24#u64).val = vc.val + 24 := by
      rw [wa_valm]; change (vc.val + 24) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have ev := congrArg UScalar.val e; rw [ev1, ev2] at ev
    rcases hne with evc | eo
    · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
      change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
    · by_cases evc : v = vc
      · subst evc; exact eo (UScalar.eq_of_val_eq (by change o.val = 24; omega))
      · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
        change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
  have hmem_other : ∀ b, Aligned b → b ≠ wa vc 24#u64 → b ≠ runVcpuA ct → L.mem s2 b = L.mem s b := fun b hb h1 h2 => by
    rw [L.mem_wr_ne hal_rt hb (fun e => h2 (UScalar.eq_of_val_eq e).symm),
        L.mem_wr_ne hal_vc24 hb (fun e => h1 (UScalar.eq_of_val_eq e).symm)]
  have hmem_rt : L.mem s2 (runVcpuA ct) = 0#u64 := L.mem_wr_same hal_rt
  have hmem_vc24 : L.mem s2 (wa vc 24#u64) = 0#u64 := by
    rw [L.mem_wr_ne hal_rt hal_vc24 (fun e => (hdisj_vc_t vc hvc 24#u64 (by decide)) (UScalar.eq_of_val_eq e).symm)]
    exact L.mem_wr_same hal_vc24
  have hw1 : WritesIn st s s1 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_vc24).mono (fun _ e => by subst e; exact Or.inl ⟨vc, hvc, Or.inr (Or.inr rfl)⟩)
  have hw2 : WritesIn st s1 s2 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_rt).mono (fun _ e => by
      subst e; exact Or.inr (Or.inl ⟨ct, hct, 3672#u64, by decide, Or.inr (Or.inr rfl), rfl⟩))
  have hw : WritesIn st s s2 (VcpuWrNoStA st Z OS s) := (hw1.trans hw2).mono (fun _ h => h.elim id id)
  have hHS : VcpuSpecStepA H σ σ' := by
    refine VcpuSpecStepA.ofKey rfl ?_ (fun _ h => absurd rfl h)
    intro p
    by_cases ept : p = specPtr ct
    · subst ept
      exact Or.inr (Or.inl ⟨xt, { xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } }, hkt,
        by simp [σ', updKSc, Function.update],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by first | exact id | exact fun _ => rfl⟩⟩)
    · by_cases epv : p = specPtr vc
      · subst epv
        exact Or.inr (Or.inr ⟨xv, { xv with vcpuExt := { xv.vcpuExt with runCaller := none } }, hkv,
          by simp [σ', updKSc, Function.update, ept], rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl (by simp [σ', updKSc, Function.update, ept, epv])
  have osk := osKeep_of_vcpuWrCoreA J R6.vcOS R6.frOff hw
  have capE : ∀ y ∈ OS, capA st s2 y = capA st s y := fun y hy => by
    unfold capA; rw [(osk y hy).1, (osk y hy).2.1]
  have hVcCore : VcpuCoreA (L := L) Z s2 σ' := by
    refine ⟨fun v hv => ?_, fun p xv' hxp => ?_, fun u hu => ?_, fun y hy p hc => ?_⟩
    · obtain ⟨xv0, hkv0, hvt0, hrc0⟩ := J.j.2.1.obj v hv
      have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
      have hm0 : L.mem s2 v = L.mem s v := by
        have h1 := hdisj_vc_vc v hv 0#u64 (by decide) (Or.inr (by decide))
        have h2 := hdisj_vc_t v hv 0#u64 (by decide)
        rw [wa_zeroH] at h1 h2; exact hmem_other v hal0 h1 h2
      by_cases ev : v = vc
      · subst ev; rw [hkv] at hkv0; cases hkv0
        exact ⟨{ xv with vcpuExt := { xv.vcpuExt with runCaller := none } },
          by simp [σ', updKSc, Function.update, hne_spec.symm], by rw [hm0]; exact hvt0, by rw [hmem_vc24]; rfl⟩
      · have hne_s1 : specPtr v ≠ specPtr ct := fun e => by
          have : v = ct := specPtr_inj e; have hv' := arm.vh v hv; rw [this, htH] at hv'; cases hv'
        have hne_s2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
        have hm24 : L.mem s2 (wa v 24#u64) = L.mem s (wa v 24#u64) :=
          hmem_other _ (al_vc v hv 24#u64 (by decide) (by decide))
            (hdisj_vc_vc v hv 24#u64 (by decide) (Or.inl ev)) (hdisj_vc_t v hv 24#u64 (by decide))
        exact ⟨xv0, by simp [σ', updKSc, Function.update, hne_s1, hne_s2, hkv0], by rw [hm0]; exact hvt0, by rw [hm24]; exact hrc0⟩
    · by_cases ept : p = specPtr ct
      · subst ept; simp [σ', updKSc, Function.update] at hxp
      · by_cases epv : p = specPtr vc
        · subst epv; exact ⟨vc, hvc, rfl⟩
        · exact J.j.2.1.back p xv' (by simpa [σ', updKSc, Function.update, ept, epv] using hxp)
    · obtain ⟨xt0, hkt0, h1, h2⟩ := J.j.2.1.tcb u hu
      have hm3664 : L.mem s2 (wa u 3664#u64) = L.mem s (wa u 3664#u64) :=
        hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
          (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))
      by_cases eu : u = ct
      · subst eu; rw [hkt] at hkt0; cases hkt0
        exact ⟨{ xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } },
          by simp [σ', updKSc, Function.update], by rw [hm3664]; exact h1, by rw [hmem_rt]; rfl⟩
      · have hne_s1 : specPtr u ≠ specPtr ct := fun e => eu (specPtr_inj e)
        have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
        have hne_s2 : specPtr u ≠ specPtr vc := fun e => by
          have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
        have hm3672 : L.mem s2 (runVcpuA u) = L.mem s (runVcpuA u) :=
          hmem_other _ (al_tcb u hu 3672#u64 (by decide) (by decide))
            (hdisj_tcb_vc u hu 3672#u64 (by decide)) (hdisj_tcb_t u hu 3672#u64 (by decide) (Or.inl eu))
        exact ⟨xt0, by simp [σ', updKSc, Function.update, hne_s1, hne_s2, hkt0], by rw [hm3664]; exact h1, by rw [hm3672]; exact h2⟩
    · have hyOS : y ∈ OS := J.j5.2.1 y hy
      unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
      exact J.j.2.1.cap y hy p hc
  have hVcRun : VcRunA st Z.T Z.V s2 := by
    refine ⟨fun u hu => ?_, fun v hv => ?_, fun v hv => ?_, fun u hu => ?_, fun u hu h => ?_⟩
    · rw [hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
        (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))]
      exact J.vcRun.tcb u hu
    · by_cases ev : v = vc
      · subst ev; exact Or.inl hmem_vc24
      · rw [hmem_other _ (al_vc v hv 24#u64 (by decide) (by decide))
          (hdisj_vc_vc v hv 24#u64 (by decide) (Or.inl ev)) (hdisj_vc_t v hv 24#u64 (by decide))]
        exact J.vcRun.vcpu v hv
    · have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
      have h1 := hdisj_vc_vc v hv 0#u64 (by decide) (Or.inr (by decide))
      have h2 := hdisj_vc_t v hv 0#u64 (by decide)
      rw [wa_zeroH] at h1 h2; rw [hmem_other v hal0 h1 h2]; exact J.vcRun.vtcb v hv
    · by_cases eu : u = ct
      · subst eu; exact Or.inl hmem_rt
      · unfold runVcpuA
        rw [hmem_other _ (al_tcb u hu 3672#u64 (by decide) (by decide))
          (hdisj_tcb_vc u hu 3672#u64 (by decide)) (hdisj_tcb_t u hu 3672#u64 (by decide) (Or.inl eu))]
        exact J.vcRun.run u hu
    · by_cases eu : u = ct
      · subst eu; exact hmem_rt
      · rw [hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
          (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))] at h
        unfold runVcpuA
        rw [hmem_other _ (al_tcb u hu 3672#u64 (by decide) (by decide))
          (hdisj_tcb_vc u hu 3672#u64 (by decide)) (hdisj_tcb_t u hu 3672#u64 (by decide) (Or.inl eu))]
        exact J.vcRun.disj u hu h
  have hRunVcpu : RunVcpuInv st Z.T s2 := fun u hu => by
    have hst_eq : L.mem s2 (stA u) = L.mem s (stA u) := by
      rw [stA_eq]
      exact hmem_other _ (al_tcb u hu 3328#u64 (by decide) (by decide))
        (hdisj_tcb_vc u hu 3328#u64 (by decide)) (hdisj_tcb_t u hu 3328#u64 (by decide) (Or.inr (by decide)))
    by_cases eu : u = ct
    · subst eu; intro h; exact absurd hmem_rt h
    · unfold runVcpuA
      rw [hst_eq, hmem_other _ (al_tcb u hu 3672#u64 (by decide) (by decide))
        (hdisj_tcb_vc u hu 3672#u64 (by decide)) (hdisj_tcb_t u hu 3672#u64 (by decide) (Or.inl eu))]
      exact J.runVcpu u hu
  have hEpTcb : ∀ u ∈ Z.T, ∃ x, σ'.kheap (specPtr u) = some (.tcb x) ∧ TcbRelE Rp (L.mem s2) u x := fun u hu => by
    obtain ⟨x0, hkx0, hrel0⟩ := J.ep.tcb u hu
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
    have hrel_s2 : TcbRelE Rp (L.mem s2) u x0 := by
      refine hrel0.frame (J.sq.tcbs u huH) fun b hb hbu => ?_
      have hlt : b.val - u.val < 3664 := by have := hbu.2; unfold TOffN at this; omega
      have hb_eq : b = wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ := by
        apply UScalar.eq_of_val_eq; rw [wa_valm]
        have hdv : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hdv, Nat.add_sub_of_le hbu.1]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hdv : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
        show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hb_eq]
      exact hmem_other _ (by rw [← hb_eq]; exact hb) (hdisj_tcb_vc u hu _ (by omega))
        (hdisj_tcb_t u hu _ (by omega) (Or.inr (by intro e; have := congrArg UScalar.val e; rw [hdv] at this; change b.val - u.val = 3672 at this; omega)))
    by_cases eu : u = ct
    · rcases eu with rfl; rw [hkt] at hkx0; cases hkx0
      exact ⟨{ xt with tcbExt := { xt.tcbExt with tcbRunVcpu := none } }, by simp [σ', updKSc, Function.update],
        ⟨hrel_s2.st, hrel_s2.blk, hrel_s2.send, hrel_s2.recv, hrel_s2.reply, hrel_s2.regs, hrel_s2.prio,
         hrel_s2.fault0, hrel_s2.faultT, hrel_s2.bound, hrel_s2.faultR⟩⟩
    · have hne_s1 : specPtr u ≠ specPtr ct := fun e => eu (specPtr_inj e)
      have hne_s2 : specPtr u ≠ specPtr vc := fun e => by
        have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
      exact ⟨x0, by simp [σ', updKSc, Function.update, hne_s1, hne_s2, hkx0], hrel_s2⟩
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s2 (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hmem_bw : L.mem s2 (bufW bp.1 k) = L.mem s (bufW bp.1 k) := by
      refine hmem_other _ (J.iplaced.e.balign _ hbw) (J.bufOff.vcw _ hbw vc hvc 24#u64 (by decide) (by decide)) ?_
      intro e
      have hft := J.ent.heap.fits ct .tcb htH; change ct.val + 4096 ≤ 2 ^ 64 at hft
      have ev : (runVcpuA ct).val = ct.val + 3672 := by
        unfold runVcpuA; rw [wa_valm]; change (ct.val + 3672) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hbt := J.iplaced.e.bt _ hbw ct hct; rw [e, ev] at hbt; omega
    rw [hmem_bw]; exact ⟨h1, h2⟩
  have hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s2 v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none := fun v hv hd x hx => by
    have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
    by_cases ev : v = vc
    · rcases ev with rfl; simp [σ', updKSc, Function.update, hne_spec.symm] at hx; subst hx
      exact J.deadExt.vcpu v hvc hd0 xv hkv
    · have hne_s1 : specPtr v ≠ specPtr ct := fun e => by
        have : v = ct := specPtr_inj e; have hv' := arm.vh v hv; rw [this, htH] at hv'; cases hv'
      have hne_s2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
      simp [σ', updKSc, Function.update, hne_s1, hne_s2] at hx
      exact J.deadExt.vcpu v hv hd0 x hx
  have hDeadTvcpu : ∀ u ∈ Z.T, DeadA st OS .tcb s2 u → L.mem s2 (wa u 3664#u64) = 0#u64 := fun u hu hd => by
    have hd0 : DeadA st OS .tcb s u := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
    rw [hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
      (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))]
    exact J.deadExt.tvcpu u hu hd0
  have hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s2 v → L.mem s2 (wa v 24#u64) = 0#u64 := fun v hv hd => by
    by_cases ev : v = vc
    · subst ev; exact hmem_vc24
    · have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
      rw [hmem_other _ (al_vc v hv 24#u64 (by decide) (by decide))
        (hdisj_vc_vc v hv 24#u64 (by decide) (Or.inl ev)) (hdisj_vc_t v hv 24#u64 (by decide))]
      exact J.deadExt.vcDeadRun v hv hd0
  have hZombNoVc : ZombieTcbNoVcpuA st OS s2 := fun y hy u num hz => by
    have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [capE y hy] at hz
    have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
    rw [hmem_other _ (al_tcb u huT 3664#u64 (by decide) (by decide))
      (hdisj_tcb_vc u huT 3664#u64 (by decide)) (hdisj_tcb_t u huT 3664#u64 (by decide) (Or.inr (by decide)))]
    exact J.zombieNoVcpu y hy u num hz0
  have hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s2 b = L.mem s b := fun b hb => by
    have hno := utVs_off_vcpuWrCoreA (regWr := false) J hb
    exact hmem_other b (J.vsOk.al b hb) (fun e => hno (Or.inl ⟨vc, hvc, Or.inr (Or.inr e)⟩))
      (fun e => hno (Or.inr (Or.inl ⟨ct, hct, 3672#u64, by decide, Or.inr (Or.inr rfl), e⟩)))
  have J' := JStage3VcpuCoreA.of_vcpuStepA J R6 hw hHS J.j.1.ar hUtVs hVcCore hVcRun hRunVcpu
    hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc
  have hSV' := SchedValidA.of_vcpuStepA hSV hHS
  have hSnap' := VcpuStateSnapA.of_vcpuStepCoreA J R6.snap hw hHS fun v hv => by
    rw [hmem_other _ (al_vc v hv 8#u64 (by decide) (by decide))
      (hdisj_vc_vc v hv 8#u64 (by decide) (Or.inr (by decide))) (hdisj_vc_t v hv 8#u64 (by decide))]
    obtain ⟨x, hkx, -⟩ := J.j.2.1.obj v hv
    exact (R6.snap.snap v hv x hkx).2.2.2.2
  have hFrOff' : FrOff st Z.Cs OS (L.ksb s2) s2 := by
    rw [hw.1]; intro u hu p0 sz0 r0 mp0 ept0 a0 va0 hc0 b0 hb0
    exact R6.frOff u hu p0 sz0 r0 mp0 ept0 a0 va0 ((capE u hu).symm.trans hc0) b0 hb0
  have hFrTh' : FrThA st Z.th OS s2 := R6.frTh.keepA capE fun _ _ e => e
  have hUserFr' : UserFrSpecA st H OS s2 σ' :=
    R6.userFr.keepA capE (fun _ _ e => e) fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
  have hR6' : VcpuRec6A st Z H OS Bf s2 σ' := by
    refine ⟨hSnap', fun u hu => ?_, fun v hv => ?_, fun v hv hv0 => ?_, fun u hu hu0 => ?_,
      R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
    · rw [hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
        (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))]
      intro hne
      have hvV' := (J.vcRun.tcb u hu).resolve_left hne
      have hal0 : Aligned (L.mem s (wa u 3664#u64)) := by
        have := al_vc _ hvV' 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
      have h1 := hdisj_vc_vc _ hvV' 0#u64 (by decide) (Or.inr (by decide))
      have h2 := hdisj_vc_t _ hvV' 0#u64 (by decide)
      rw [wa_zeroH] at h1 h2; rw [hmem_other _ hal0 h1 h2]; exact R6.vcSym1 u hu hne
    · by_cases ev : v = vc
      · subst ev; intro h; exact absurd hmem_vc24 h
      · rw [hmem_other _ (al_vc v hv 24#u64 (by decide) (by decide))
          (hdisj_vc_vc v hv 24#u64 (by decide) (Or.inl ev)) (hdisj_vc_t v hv 24#u64 (by decide))]
        intro hne
        have huT := (J.vcRun.vcpu v hv).resolve_left hne
        have hne_ut : L.mem s (wa v 24#u64) ≠ ct := fun e => by
          have := R6.vcSym2 v hv hne; rw [e, hback] at this; exact ev this.symm
        unfold runVcpuA
        rw [hmem_other _ (al_tcb _ huT 3672#u64 (by decide) (by decide))
          (hdisj_tcb_vc _ huT 3672#u64 (by decide)) (hdisj_tcb_t _ huT 3672#u64 (by decide) (Or.inl hne_ut))]
        exact R6.vcSym2 v hv hne
    · have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
      have h1 := hdisj_vc_vc v hv 0#u64 (by decide) (Or.inr (by decide))
      have h2 := hdisj_vc_t v hv 0#u64 (by decide)
      rw [wa_zeroH] at h1 h2; rw [hmem_other v hal0 h1 h2] at hv0 ⊢
      have huT := (J.vcRun.vtcb v hv).resolve_left hv0
      rw [hmem_other _ (al_tcb _ huT 3664#u64 (by decide) (by decide))
        (hdisj_tcb_vc _ huT 3664#u64 (by decide)) (hdisj_tcb_t _ huT 3664#u64 (by decide) (Or.inr (by decide)))]
      exact R6.vcBack v hv hv0
    · by_cases eu : u = ct
      · subst eu; exact absurd hmem_rt hu0
      · unfold runVcpuA at hu0 ⊢
        rw [hmem_other _ (al_tcb u hu 3672#u64 (by decide) (by decide))
          (hdisj_tcb_vc u hu 3672#u64 (by decide)) (hdisj_tcb_t u hu 3672#u64 (by decide) (Or.inl eu))] at hu0 ⊢
        have hvV' : L.mem s (wa u 3672#u64) ∈ Z.V := (J.vcRun.run u hu).resolve_left hu0
        have hne_v : L.mem s (wa u 3672#u64) ≠ vc := fun e => by
          have := R6.runBack u hu hu0; rw [show runVcpuA u = wa u 3672#u64 from rfl, e, hlink] at this; exact eu this.symm
        rw [hmem_other _ (al_vc _ hvV' 24#u64 (by decide) (by decide))
          (hdisj_vc_vc _ hvV' 24#u64 (by decide) (Or.inl hne_v)) (hdisj_vc_t _ hvV' 24#u64 (by decide))]
        exact R6.runBack u hu hu0
  refine ⟨J', hHS, hw, hSV', hR6', hCl, hmem_vc24, hmem_rt, ?_, ?_, ?_, hw.1, hw.2.1, osk,
    FrKeepA.kerCoreA J osk rfl fun b al nv nt =>
      hmem_other b al (fun e => nv ⟨vc, hvc, 24#u64, by decide, by decide, e⟩) (nt ct hct 3672#u64 (by decide))⟩
  · intro v hv
    have hal0 : Aligned v := by have := al_vc v hv 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
    have h1 := hdisj_vc_vc v hv 0#u64 (by decide) (Or.inr (by decide))
    have h2 := hdisj_vc_t v hv 0#u64 (by decide)
    rw [wa_zeroH] at h1 h2; exact hmem_other v hal0 h1 h2
  · intro u hu
    exact hmem_other _ (al_tcb u hu 3664#u64 (by decide) (by decide))
      (hdisj_tcb_vc u hu 3664#u64 (by decide)) (hdisj_tcb_t u hu 3664#u64 (by decide) (Or.inr (by decide)))
  · intro u hu o ho1 ho8 hne
    exact hmem_other _ (al_tcb u hu o ho1 ho8) (hdisj_tcb_vc u hu o ho1) (hdisj_tcb_t u hu o ho1 hne)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
/-- Single TCB user-register write (`obj.Tcb.set_reg ct (regIdxA r) v`) in lockstep with
`asUser (specPtr ct) (setRegister r v.bv)` on `JStage3TA`. -/
private theorem vcpu_tcb_reg_wr_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr ct) = some (.tcb x))
    (r : Register) (v : U64) :
    let s' := L.wr s (Endp.regA ct (regIdxA r)) v
    let uc := x.tcbArch.tcbContext
    let x' := { x with tcbArch := { x.tcbArch with tcbContext := ⟨uc.userFpuState, Function.update uc.userRegs r v.bv⟩ } }
    let σ' := updKSc σ (specPtr ct) (.tcb x')
    asUser (Z := Unit) (specPtr ct) (setRegister r v.bv) σ = ({((), σ')}, False) ∧
    JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
    VcpuSpecStepA H σ σ' ∧
    WritesIn st s s' (VcpuWrNoStA st Z OS s) ∧
    SchedValidA σ' ∧
    VcpuRec6A st Z H OS Bf s' σ' ∧
    Clock a σ'.machineState ∧
    (∀ vc ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa vc o) = L.mem s (wa vc o)) ∧
    (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (u ≠ ct ∨ o.val < 256 ∨ 3328 ≤ o.val) → L.mem s' (wa u o) = L.mem s (wa u o)) ∧
    L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
    OSKeep st OS s s' ∧
      FrKeepA st OS s σ s' σ' := by
  dsimp only
  set s' := L.wr s (Endp.regA ct (regIdxA r)) v
  set uc := x.tcbArch.tcbContext
  set x' : Tcb := { x with tcbArch := { x.tcbArch with tcbContext := ⟨uc.userFpuState, Function.update uc.userRegs r v.bv⟩ } }
  set σ' := updKSc σ (specPtr ct) (.tcb x')
  have hsp : asUser (Z := Unit) (specPtr ct) (setRegister r v.bv) σ = ({((), σ')}, False) :=
    asUser_setReg_eqH hkt r v.bv
  obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
  have hft := J.ent.heap.fits ct .tcb htH; change ct.val + 4096 ≤ 2 ^ 64 at hft
  have hr : (regIdxA r).val < 384 := by have := regIdxA_lt r; omega
  have hreg_eq : Endp.regA ct (regIdxA r) = wa ct ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ :=
    tcb_reg_addr_eqH hr hft
  have hdv : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ : U64).val = 256 + 8 * (regIdxA r).val := by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hal_reg : Aligned (Endp.regA ct (regIdxA r)) := by
    rw [hreg_eq]; exact field_aligned (J.sr.core.tcbs ct hct) (by omega) (by omega)
  have hreg_val : (Endp.regA ct (regIdxA r)).val = ct.val + (256 + 8 * (regIdxA r).val) := by
    rw [hreg_eq, wa_valm, hdv]; exact Nat.mod_eq_of_lt (by omega)
  have hw : WritesIn st s s' (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_reg).mono fun _ e => by subst e; exact tcb_reg_in_vcpuWrH hct hft hr
  have hHS : VcpuSpecStepA H σ σ' := by
    refine VcpuSpecStepA.ofKey rfl (?_) (fun _ h => absurd rfl h)
    intro p
    by_cases ep : p = specPtr ct
    · subst ep
      exact Or.inr (Or.inl ⟨x, x', hkt, by simp [σ', updKSc, Function.update],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by first | exact id | exact fun _ => rfl⟩⟩)
    · exact Or.inl (by simp [σ', updKSc, Function.update, ep])
  have osk := osKeep_of_vcpuWrCoreA J R6.vcOS R6.frOff hw
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => by
    unfold capA; rw [(osk y hy).1, (osk y hy).2.1]
  have hVcEq : ∀ vc ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa vc o) = L.mem s (wa vc o) := by
    intro vc hvc o ho1 ho8
    have hvH := arm.vh vc hvc
    have hfv := J.ent.heap.fits vc _ hvH; have hav := J.ent.heap.align vc _ hvH
    simp only [HKind.bits] at hfv hav
    have hne : vc ≠ ct := fun e => by rw [e, htH] at hvH; cases hvH
    have hd := J.ent.heap.disj vc (.other 12) ct .tcb hvH htH hne
    change vc.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ vc.val at hd
    have ev : (wa vc o).val = vc.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact L.mem_wr_ne hal_reg (by show _ % 8 = 0; omega) (fun e => by rw [hreg_val, ev] at e; omega)
  have hTcbEq : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (u ≠ ct ∨ o.val < 256 ∨ 3328 ≤ o.val) → L.mem s' (wa u o) = L.mem s (wa u o) := by
    intro u hu o ho1 ho8 hne
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
    have ev : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine L.mem_wr_ne hal_reg (field_aligned (J.sr.core.tcbs u hu) ho1 ho8) fun e => ?_
    rw [hreg_val, ev] at e
    rcases hne with eut | hlo | hhi
    · have hd := J.ent.heap.disj u .tcb ct .tcb huH htH eut
      change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
    · by_cases eut : u = ct
      · subst eut; omega
      · have hd := J.ent.heap.disj u .tcb ct .tcb huH htH eut
        change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
    · by_cases eut : u = ct
      · subst eut; omega
      · have hd := J.ent.heap.disj u .tcb ct .tcb huH htH eut
        change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
  have hVcCore : VcpuCoreA (L := L) Z s' σ' := by
    refine ⟨fun vc hvc => ?_, fun p xv' hxp => ?_, fun u hu => ?_, fun y hy p hc => ?_⟩
    · obtain ⟨xv0, hkv0, hvt0, hrc0⟩ := J.j.2.1.obj vc hvc
      have hne : specPtr vc ≠ specPtr ct := fun e => by
        have : vc = ct := specPtr_inj e; have hvH := arm.vh vc hvc; rw [this, htH] at hvH; cases hvH
      have h0 := hVcEq vc hvc 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0
      exact ⟨xv0, by simp [σ', updKSc, Function.update, hne, hkv0], by rw [h0]; exact hvt0,
        by rw [hVcEq vc hvc 24#u64 (by decide) (by decide)]; exact hrc0⟩
    · by_cases ept : p = specPtr ct
      · subst ept; simp [σ', updKSc, Function.update] at hxp
      · exact J.j.2.1.back p xv' (by simpa [σ', updKSc, Function.update, ept] using hxp)
    · obtain ⟨xt0, hkt0, h1, h2⟩ := J.j.2.1.tcb u hu
      have hm3664 := hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))
      have hm3672 := hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))
      by_cases eu : u = ct
      · subst eu; rw [hkt] at hkt0; cases hkt0
        exact ⟨x', by simp [σ', updKSc, Function.update], by rw [hm3664]; exact h1, by unfold runVcpuA; rw [hm3672]; exact h2⟩
      · have hne : specPtr u ≠ specPtr ct := fun e => eu (specPtr_inj e)
        exact ⟨xt0, by simp [σ', updKSc, Function.update, hne, hkt0],
          by rw [hm3664]; exact h1, by unfold runVcpuA; rw [hm3672]; exact h2⟩
    · have hyOS : y ∈ OS := J.j5.2.1 y hy
      unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
      exact J.j.2.1.cap y hy p hc
  have hVcRun : VcRunA st Z.T Z.V s' :=
    ⟨fun u hu => by rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]; exact J.vcRun.tcb u hu,
     fun vc hvc => by rw [hVcEq vc hvc 24#u64 (by decide) (by decide)]; exact J.vcRun.vcpu vc hvc,
     fun vc hvc => by have h0 := hVcEq vc hvc 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0; rw [h0]; exact J.vcRun.vtcb vc hvc,
     fun u hu => by unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]; exact J.vcRun.run u hu,
     fun u hu h => by
       rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))] at h
       unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
       exact J.vcRun.disj u hu h⟩
  have hRunVcpu : RunVcpuInv st Z.T s' := fun u hu => by
    rw [stA_eq, hTcbEq u hu 3328#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide))), ← stA_eq]
    unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
    exact J.runVcpu u hu
  have hEpTcb : ∀ u ∈ Z.T, ∃ y, σ'.kheap (specPtr u) = some (.tcb y) ∧ TcbRelE Rp (L.mem s') u y := fun u hu => by
    obtain ⟨y0, hky0, hrel0⟩ := J.ep.tcb u hu
    by_cases eu : u = ct
    · subst eu; rw [hkt] at hky0; cases hky0
      refine ⟨x', by simp [σ', updKSc, Function.update], ?_⟩
      refine ⟨(by rw [stA_eq, hTcbEq u hu 3328#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide))), ← stA_eq]; exact hrel0.st),
              (fun e he => by unfold tBlockA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.blk e he),
              (fun e d hs => by unfold tBadgeA tFlagsA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))), hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.send e d hs),
              (fun e r0 d hr0 => by unfold tReplyA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.recv e r0 d hr0),
              (fun r0 hr0 => by unfold tReplyA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.reply r0 hr0),
              (fun r' => ?_),
              (by unfold prioA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.prio),
              (by unfold tFaultA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.fault0),
              (by unfold tFaultA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.faultT),
              (by unfold tBoundA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]; exact hrel0.bound),
              (by unfold FaultRel tFaultA tFw0A tFw1A tFw2A tLfA tLf0A tLf1A
                  rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide))),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr (Or.inr (by decide)))]
                  exact hrel0.faultR)⟩
      by_cases er : r' = r
      · subst er; rw [L.mem_wr_same hal_reg]; simp [x', uc, Function.update]
      · have hr' : (regIdxA r').val < 384 := by have := regIdxA_lt r'; omega
        have hreg'_eq := tcb_reg_addr_eqH (t := u) hr' hft
        have hdv' : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r').val)⟩ : U64).val = 256 + 8 * (regIdxA r').val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hal' : Aligned (Endp.regA u (regIdxA r')) := by
          rw [hreg'_eq]; exact field_aligned (J.sr.core.tcbs u hu) (by omega) (by omega)
        have hne_idx : (regIdxA r').val ≠ (regIdxA r).val := fun e => er (regIdxA_inj e)
        have hne_val : (Endp.regA u (regIdxA r)).val ≠ (Endp.regA u (regIdxA r')).val := by
          rw [hreg_val, hreg'_eq, wa_valm, hdv', Nat.mod_eq_of_lt (by omega)]; omega
        rw [L.mem_wr_ne hal_reg hal' hne_val]; simp [x', uc, Function.update, er]; exact hrel0.regs r'
    · have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
      have hne : specPtr u ≠ specPtr ct := fun e => eu (specPtr_inj e)
      refine ⟨y0, by simp [σ', updKSc, Function.update, hne, hky0], hrel0.frame (J.sq.tcbs u huH) fun b hb hbu => ?_⟩
      have hlt : b.val - u.val < 3664 := by have := hbu.2; unfold TOffN at this; omega
      have hb_eq : b = wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ := by
        apply UScalar.eq_of_val_eq; rw [wa_valm]
        have hdv' : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hdv', Nat.add_sub_of_le hbu.1]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hdv' : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
        show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hua := J.ent.heap.align u .tcb huH; change u.val % 4096 = 0 at hua
      have h8 : (b.val - u.val) % 8 = 0 := by have : b.val % 8 = 0 := hb; omega
      rw [hb_eq]; exact hTcbEq u hu _ (by omega) (by omega) (Or.inl eu)
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s' (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hmem_bw : L.mem s' (bufW bp.1 k) = L.mem s (bufW bp.1 k) := by
      refine L.mem_wr_ne hal_reg (J.iplaced.e.balign _ hbw) fun e => ?_
      have hbt := J.iplaced.e.bt _ hbw ct hct; rw [hreg_val] at e; omega
    rw [hmem_bw]; exact ⟨h1, h2⟩
  have hDeadVcpu : ∀ vc ∈ Z.V, DeadA st OS .vcpu s' vc → ∀ xv0, σ'.kheap (specPtr vc) = some (.archObj (.vcpu xv0)) →
      xv0.vcpuTcb = none := fun vc hvc hd xv0 hx => by
    have hne : specPtr vc ≠ specPtr ct := fun e => by
      have : vc = ct := specPtr_inj e; have hvH := arm.vh vc hvc; rw [this, htH] at hvH; cases hvH
    simp [σ', updKSc, Function.update, hne] at hx
    exact J.deadExt.vcpu vc hvc (fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)) xv0 hx
  have hDeadTvcpu : ∀ u ∈ Z.T, DeadA st OS .tcb s' u → L.mem s' (wa u 3664#u64) = 0#u64 := fun u hu hd => by
    rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
    exact J.deadExt.tvcpu u hu (fun y hy hc => hd y hy (by rw [capE y hy]; exact hc))
  have hDeadVcRun : ∀ vc ∈ Z.V, DeadA st OS .vcpu s' vc → L.mem s' (wa vc 24#u64) = 0#u64 := fun vc hvc hd => by
    rw [hVcEq vc hvc 24#u64 (by decide) (by decide)]
    exact J.deadExt.vcDeadRun vc hvc (fun y hy hc => hd y hy (by rw [capE y hy]; exact hc))
  have hZombNoVc : ZombieTcbNoVcpuA st OS s' := fun y hy u num hz => by
    have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [capE y hy] at hz
    have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
    rw [hTcbEq u huT 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
    exact J.zombieNoVcpu y hy u num hz0
  have hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    have hno := utVs_off_vcpuWrCoreA (regWr := false) J hb
    exact L.mem_wr_ne hal_reg (J.vsOk.al b hb) (fun e => by
      have hbe : b = Endp.regA ct (regIdxA r) := (UScalar.eq_of_val_eq e).symm
      rw [hbe, hreg_eq] at hno
      exact hno (Or.inr (Or.inl ⟨ct, hct, ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩)))
  have J' := JStage3VcpuCoreA.of_vcpuStepA J R6 hw hHS J.j.1.ar hUtVs hVcCore hVcRun hRunVcpu
    hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc
  have hSV' := SchedValidA.of_vcpuStepA hSV hHS
  have hSnap' := VcpuStateSnapA.of_vcpuStepCoreA J R6.snap hw hHS fun vc hvc => by
    rw [hVcEq vc hvc 8#u64 (by decide) (by decide)]
    obtain ⟨xv, hkv, -⟩ := J.j.2.1.obj vc hvc
    exact (R6.snap.snap vc hvc xv hkv).2.2.2.2
  have hFrOff' : FrOff st Z.Cs OS (L.ksb s') s' := by
    rw [hw.1]; intro u hu p0 sz0 r0 mp0 ept0 a0 va0 hc0 b0 hb0
    exact R6.frOff u hu p0 sz0 r0 mp0 ept0 a0 va0 ((capE u hu).symm.trans hc0) b0 hb0
  have hFrTh' : FrThA st Z.th OS s' := R6.frTh.keepA capE fun _ _ e => e
  have hUserFr' : UserFrSpecA st H OS s' σ' :=
    R6.userFr.keepA capE (fun _ _ e => e) fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
  have hR6' : VcpuRec6A st Z H OS Bf s' σ' := by
    refine ⟨hSnap', fun u hu => ?_, fun vc hvc => ?_, fun vc hvc hv0 => ?_, fun u hu hu0 => ?_,
      R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
    · rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
      intro hne
      have hvV' := (J.vcRun.tcb u hu).resolve_left hne
      have h0 := hVcEq _ hvV' 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0
      rw [h0]; exact R6.vcSym1 u hu hne
    · rw [hVcEq vc hvc 24#u64 (by decide) (by decide)]
      intro hne
      have huT := (J.vcRun.vcpu vc hvc).resolve_left hne
      unfold runVcpuA; rw [hTcbEq _ huT 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
      exact R6.vcSym2 vc hvc hne
    · have h0 := hVcEq vc hvc 0#u64 (by decide) (by decide); rw [wa_zeroH] at h0
      rw [h0] at hv0 ⊢
      have huT := (J.vcRun.vtcb vc hvc).resolve_left hv0
      rw [hTcbEq _ huT 3664#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))]
      exact R6.vcBack vc hvc hv0
    · unfold runVcpuA at hu0 ⊢
      rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))] at hu0 ⊢
      have hvV' : L.mem s (wa u 3672#u64) ∈ Z.V := (J.vcRun.run u hu).resolve_left hu0
      rw [hVcEq _ hvV' 24#u64 (by decide) (by decide)]
      exact R6.runBack u hu hu0
  exact ⟨hsp, J', hHS, hw, hSV', hR6', hCl, hVcEq, hTcbEq, hw.1, hw.2.1, osk,
    FrKeepA.kerCoreA J osk rfl fun b al _ nt => (writesIn_wr hal_reg).mem_eq al fun e =>
      nt ct hct ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ (by rw [hdv]; omega) (e.trans hreg_eq)⟩

set_option maxHeartbeats 800000 in
/-- Lockstep dissociation of `(vc, t)`: clearing `vc.TCB := 0`, `vc.OWNER_CPU := 0`,
`t.VCPU := 0`, and sanitising `t.SPSR_EL1` matches `dissociateVcpuTcb (specPtr vc) (specPtr t)`
on `JStage3TA`. -/
private theorem vcpu_dissoc_bind_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    {vc t : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) (ht : t ∈ Z.T)
    (hlink : L.mem s vc = t) (hback : L.mem s (wa t 3664#u64) = vc)
    {xv : Fl4SpecA64.Vcpu} {xt : Fl4SpecA64.Tcb}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    let s1 := L.wr s vc 0#u64
    let s2 := L.wr s1 (wa vc 8#u64) 0#u64
    let s3 := L.wr s2 (wa t 3664#u64) 0#u64
    let spsr' : U64 := ⟨sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv⟩
    let s4 := L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr'
    let σ' := updKSc (updKSc σ (specPtr t) (.tcb (dissociateTcbA xt))) (specPtr vc)
      (.archObj (.vcpu { xv with vcpuTcb := none }))
    dissociateVcpuTcb (Z := Unit) (specPtr vc) (specPtr t) σ = ({((), σ')}, False) ∧
    JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s4 a σ' m ∧
    SchedValidA σ' ∧
    VcpuRec6A st Z H OS Bf s4 σ' ∧
    Clock a σ'.machineState ∧
    L.mem s4 vc = 0#u64 ∧
    L.mem s4 (wa t 3664#u64) = 0#u64 ∧
    L.mem s4 (wa vc 24#u64) = L.mem s (wa vc 24#u64) ∧
    (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (u ≠ t ∨ (o ≠ 3664#u64 ∧ (o.val < 256 ∨ 3328 ≤ o.val))) → L.mem s4 (wa u o) = L.mem s (wa u o)) ∧
    L.ksb s4 = L.ksb s ∧ L.cpu s4 = L.cpu s ∧
    OSKeep st OS s s4 ∧
      FrKeepA st OS s σ s4 σ' := by
  dsimp only
  set s1 := L.wr s vc 0#u64
  set s2 := L.wr s1 (wa vc 8#u64) 0#u64
  set s3 := L.wr s2 (wa t 3664#u64) 0#u64
  set spsr' : U64 := ⟨sanitiseRegister false .spsrEl1 (L.mem s3 (Endp.regA t (regIdxA .spsrEl1))).bv⟩
  set s4 := L.wr s3 (Endp.regA t (regIdxA .spsrEl1)) spsr'
  set σ' := updKSc (updKSc σ (specPtr t) (.tcb (dissociateTcbA xt))) (specPtr vc)
    (.archObj (.vcpu { xv with vcpuTcb := none }))
  obtain ⟨xv0, hkv0, hvt0, -⟩ := J.j.2.1.obj vc hvc
  rw [hkv] at hkv0; cases hkv0
  obtain ⟨xt0, hkt0, htv0, -⟩ := J.j.2.1.tcb t ht
  rw [hkt] at hkt0; cases hkt0
  have hvt : xv.vcpuTcb = some (specPtr t) := by
    have hne : t ≠ 0#u64 := fun e => (J.sr.core.tcbs t ht).ne0 (by rw [e]; rfl)
    rw [hlink] at hvt0; rw [hvt0]; unfold optRefA; simp [hne]
  have htv : xt.tcbArch.tcbVcpu = some (specPtr vc) := by
    rw [hback] at htv0; rw [htv0]; unfold optRefA; simp [hvc_nz]
  have hsp : dissociateVcpuTcb (Z := Unit) (specPtr vc) (specPtr t) σ = ({((), σ')}, False) :=
    dissociateVcpuTcb_eqA J.curVcpuNone hkv hkt hvt htv
  obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hvH : H vc = some (.other 12) := arm.vh vc hvc
  have htH : H t = some .tcb := show t ∈ H.tcbs by rw [J.tcbs]; exact ht
  have hft := J.ent.heap.fits t .tcb htH; change t.val + 4096 ≤ 2 ^ 64 at hft
  have hne_spec : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv] at hkt; cases hkt
  have al_tcb : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa u o) := fun u hu o h1 h8 =>
    field_aligned (J.sr.core.tcbs u hu) h1 h8
  have al_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa v o) := fun v hv o h1 h8 => by
    have hv' := arm.vh v hv
    have hf := J.ent.heap.fits v _ hv'; have ha := J.ent.heap.align v _ hv'
    simp only [HKind.bits] at hf ha
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    show _ % 8 = 0; omega
  have hal_v0 : Aligned vc := by have := al_vc vc hvc 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this
  have hal_v8 : Aligned (wa vc 8#u64) := al_vc vc hvc 8#u64 (by decide) (by decide)
  have hal_t3664 : Aligned (wa t 3664#u64) := al_tcb t ht 3664#u64 (by decide) (by decide)
  have hr_spsr : (regIdxA .spsrEl1).val < 384 := by have := regIdxA_lt .spsrEl1; omega
  have hspsr_eq : Endp.regA t (regIdxA .spsrEl1) = wa t ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA .spsrEl1).val)⟩ :=
    tcb_reg_addr_eqH hr_spsr hft
  have hdv_spsr : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA .spsrEl1).val)⟩ : U64).val = 256 + 8 * (regIdxA .spsrEl1).val := by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hal_spsr : Aligned (Endp.regA t (regIdxA .spsrEl1)) := by
    rw [hspsr_eq]; exact al_tcb t ht _ (by omega) (by omega)
  have hspsr_val : (Endp.regA t (regIdxA .spsrEl1)).val = t.val + (256 + 8 * (regIdxA .spsrEl1).val) := by
    rw [hspsr_eq, wa_valm, hdv_spsr]; exact Nat.mod_eq_of_lt (by omega)
  have hmem_other : ∀ b, Aligned b → b ≠ vc → b ≠ wa vc 8#u64 → b ≠ wa t 3664#u64 →
      b ≠ Endp.regA t (regIdxA .spsrEl1) → L.mem s4 b = L.mem s b := fun b hb h1 h2 h3 h4 => by
    rw [L.mem_wr_ne hal_spsr hb (fun e => h4 (UScalar.eq_of_val_eq e).symm),
        L.mem_wr_ne hal_t3664 hb (fun e => h3 (UScalar.eq_of_val_eq e).symm),
        L.mem_wr_ne hal_v8 hb (fun e => h2 (UScalar.eq_of_val_eq e).symm),
        L.mem_wr_ne hal_v0 hb (fun e => h1 (UScalar.eq_of_val_eq e).symm)]
  have hVcEq : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (v ≠ vc ∨ (o ≠ 0#u64 ∧ o ≠ 8#u64)) → L.mem s4 (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho1 ho8 hne
    have hv' := arm.vh v hv
    have hfv := J.ent.heap.fits v _ hv'; have hfvc := J.ent.heap.fits vc _ hvH
    simp only [HKind.bits] at hfv hfvc
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hne_vt : v ≠ t := fun e => by rw [e, htH] at hv'; cases hv'
    have hdt := J.ent.heap.disj v (.other 12) t .tcb hv' htH hne_vt
    change v.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ v.val at hdt
    refine hmem_other _ (al_vc v hv o ho1 ho8) ?_ ?_ ?_ ?_
    · intro e; have hv0 := congrArg UScalar.val e; rw [ev] at hv0
      rcases hne with evc | ⟨ho0, -⟩
      · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
        change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
      · by_cases evc : v = vc
        · subst evc; exact ho0 (UScalar.eq_of_val_eq (by change o.val = 0; omega))
        · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
          change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
    · intro e; have hv8 := congrArg UScalar.val e
      rw [ev, wa_valm] at hv8; change v.val + o.val = (vc.val + 8) % _ at hv8
      rw [Nat.mod_eq_of_lt (by omega)] at hv8
      rcases hne with evc | ⟨-, ho8'⟩
      · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
        change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
      · by_cases evc : v = vc
        · subst evc; exact ho8' (UScalar.eq_of_val_eq (by change o.val = 8; omega))
        · have hd := J.ent.heap.disj v (.other 12) vc (.other 12) hv' hvH evc
          change v.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ v.val at hd; omega
    · intro e; have hv3 := congrArg UScalar.val e
      rw [ev, wa_valm] at hv3; change v.val + o.val = (t.val + 3664) % _ at hv3
      rw [Nat.mod_eq_of_lt (by omega)] at hv3; omega
    · intro e; have hvs := congrArg UScalar.val e; rw [ev, hspsr_val] at hvs; omega
  have hTcbEq : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (u ≠ t ∨ (o ≠ 3664#u64 ∧ (o.val < 256 ∨ 3328 ≤ o.val))) → L.mem s4 (wa u o) = L.mem s (wa u o) := by
    intro u hu o ho1 ho8 hne
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    have hfu := J.ent.heap.fits u .tcb huH; have hfvc := J.ent.heap.fits vc _ hvH
    simp only [HKind.bits] at hfu hfvc
    have ev : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hne_uv : u ≠ vc := fun e => by rw [e, hvH] at huH; cases huH
    have hdv := J.ent.heap.disj u .tcb vc (.other 12) huH hvH hne_uv
    change u.val + 4096 ≤ vc.val ∨ vc.val + 4096 ≤ u.val at hdv
    refine hmem_other _ (al_tcb u hu o ho1 ho8) ?_ ?_ ?_ ?_
    · intro e; have hv0 := congrArg UScalar.val e; rw [ev] at hv0; omega
    · intro e; have hv8 := congrArg UScalar.val e
      rw [ev, wa_valm] at hv8; change u.val + o.val = (vc.val + 8) % _ at hv8
      rw [Nat.mod_eq_of_lt (by omega)] at hv8; omega
    · intro e; have hv3 := congrArg UScalar.val e
      rw [ev, wa_valm] at hv3; change u.val + o.val = (t.val + 3664) % _ at hv3
      rw [Nat.mod_eq_of_lt (by omega)] at hv3
      rcases hne with eut | ⟨ho3, -⟩
      · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eut
        change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
      · by_cases eut : u = t
        · subst eut; exact ho3 (UScalar.eq_of_val_eq (by change o.val = 3664; omega))
        · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eut
          change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
    · intro e; have hvs := congrArg UScalar.val e; rw [ev, hspsr_val] at hvs
      rcases hne with eut | ⟨-, hlo | hhi⟩
      · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eut
        change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
      · by_cases eut : u = t
        · subst eut; omega
        · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eut
          change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
      · by_cases eut : u = t
        · subst eut; omega
        · have hd := J.ent.heap.disj u .tcb t .tcb huH htH eut
          change u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val at hd; omega
  have hmem_v0 : L.mem s4 vc = 0#u64 := by
    have hfvc := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hfvc
    have hne_vt : vc ≠ t := fun e => by rw [e, htH] at hvH; cases hvH
    have hdt := J.ent.heap.disj vc (.other 12) t .tcb hvH htH hne_vt
    change vc.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ vc.val at hdt
    have hv8 : (wa vc 8#u64).val = vc.val + 8 := by rw [wa_valm]; change (vc.val + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have hv3 : (wa t 3664#u64).val = t.val + 3664 := by rw [wa_valm]; change (t.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    rw [L.mem_wr_ne hal_spsr hal_v0 (by omega), L.mem_wr_ne hal_t3664 hal_v0 (by omega),
        L.mem_wr_ne hal_v8 hal_v0 (by omega), L.mem_wr_same hal_v0]
  have hmem_v8 : L.mem s4 (wa vc 8#u64) = 0#u64 := by
    have hfvc := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hfvc
    have hne_vt : vc ≠ t := fun e => by rw [e, htH] at hvH; cases hvH
    have hdt := J.ent.heap.disj vc (.other 12) t .tcb hvH htH hne_vt
    change vc.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ vc.val at hdt
    have hv8 : (wa vc 8#u64).val = vc.val + 8 := by rw [wa_valm]; change (vc.val + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have hv3 : (wa t 3664#u64).val = t.val + 3664 := by rw [wa_valm]; change (t.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    rw [L.mem_wr_ne hal_spsr hal_v8 (by omega), L.mem_wr_ne hal_t3664 hal_v8 (by omega), L.mem_wr_same hal_v8]
  have hmem_t3664 : L.mem s4 (wa t 3664#u64) = 0#u64 := by
    have hv3 : (wa t 3664#u64).val = t.val + 3664 := by rw [wa_valm]; change (t.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    rw [L.mem_wr_ne hal_spsr hal_t3664 (by omega), L.mem_wr_same hal_t3664]
  have hmem_spsr3 : L.mem s3 (Endp.regA t (regIdxA .spsrEl1)) = L.mem s (Endp.regA t (regIdxA .spsrEl1)) := by
    have hfvc := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hfvc
    have hne_vt : vc ≠ t := fun e => by rw [e, htH] at hvH; cases hvH
    have hdt := J.ent.heap.disj vc (.other 12) t .tcb hvH htH hne_vt
    change vc.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ vc.val at hdt
    have hv8 : (wa vc 8#u64).val = vc.val + 8 := by rw [wa_valm]; change (vc.val + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    have hv3 : (wa t 3664#u64).val = t.val + 3664 := by rw [wa_valm]; change (t.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
    rw [L.mem_wr_ne hal_t3664 hal_spsr (by omega), L.mem_wr_ne hal_v8 hal_spsr (by omega), L.mem_wr_ne hal_v0 hal_spsr (by omega)]
  have hw1 : WritesIn st s s1 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_v0).mono (fun _ e => by rw [e]; exact Or.inl ⟨vc, hvc, Or.inl rfl⟩)
  have hw2 : WritesIn st s1 s2 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_v8).mono (fun _ e => by rw [e]; exact Or.inl ⟨vc, hvc, Or.inr (Or.inl rfl)⟩)
  have hw3 : WritesIn st s2 s3 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_t3664).mono (fun _ e => by subst e; exact Or.inr (Or.inl ⟨t, ht, 3664#u64, by decide, Or.inr (Or.inl rfl), rfl⟩))
  have hw4 : WritesIn st s3 s4 (VcpuWrNoStA st Z OS s) :=
    (writesIn_wr hal_spsr).mono (fun _ e => by subst e; exact tcb_reg_in_vcpuWrH ht hft hr_spsr)
  have hw : WritesIn st s s4 (VcpuWrNoStA st Z OS s) :=
    (((hw1.trans hw2).mono (fun _ h => h.elim id id)).trans hw3 |>.mono (fun _ h => h.elim id id)).trans hw4 |>.mono (fun _ h => h.elim id id)
  have hHS : VcpuSpecStepA H σ σ' := by
    refine VcpuSpecStepA.ofKey rfl (?_) (fun _ h => absurd rfl h)
    intro p
    by_cases epv : p = specPtr vc
    · subst epv
      exact Or.inr (Or.inr ⟨xv, { xv with vcpuTcb := none }, hkv, by simp [σ', updKSc, Function.update], rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · by_cases ept : p = specPtr t
      · subst ept
        exact Or.inr (Or.inl ⟨xt, dissociateTcbA xt, hkt, by simp [σ', updKSc, Function.update, epv],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by first | exact id | exact fun _ => rfl⟩⟩)
      · exact Or.inl (by simp [σ', updKSc, Function.update, epv, ept])
  have osk := osKeep_of_vcpuWrA J R6.vcOS R6.frOff hw
  have capE : ∀ y ∈ OS, capA st s4 y = capA st s y := fun y hy => by
    unfold capA; rw [(osk y hy).1, (osk y hy).2.1]
  have hVcCore : VcpuCoreA (L := L) Z s4 σ' := by
    refine ⟨fun v hv => ?_, fun p xv' hxp => ?_, fun u hu => ?_, fun y hy p hc => ?_⟩
    · obtain ⟨xv0, hkv0, hvt0, hrc0⟩ := J.j.2.1.obj v hv
      have hm24 := hVcEq v hv 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)
      by_cases ev : v = vc
      · rcases ev with rfl; rw [hkv] at hkv0; cases hkv0
        exact ⟨{ xv with vcpuTcb := none }, by simp [σ', updKSc, Function.update], by rw [hmem_v0]; rfl, by rw [hm24]; exact hrc0⟩
      · have hne_s1 : specPtr v ≠ specPtr t := fun e => by
          have : v = t := specPtr_inj e; have hv' := arm.vh v hv; rw [this, htH] at hv'; cases hv'
        have hne_s2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
        have h0 := hVcEq v hv 0#u64 (by decide) (by decide) (Or.inl ev); rw [wa_zeroH] at h0
        exact ⟨xv0, by simp [σ', updKSc, Function.update, hne_s1, hne_s2, hkv0], by rw [h0]; exact hvt0, by rw [hm24]; exact hrc0⟩
    · by_cases epv : p = specPtr vc
      · subst epv; exact ⟨vc, hvc, rfl⟩
      · by_cases ept : p = specPtr t
        · subst ept; simp [σ', updKSc, Function.update, epv] at hxp
        · exact J.j.2.1.back p xv' (by simpa [σ', updKSc, Function.update, epv, ept] using hxp)
    · obtain ⟨xt0, hkt0, h1, h2⟩ := J.j.2.1.tcb u hu
      have hm3672 := hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      by_cases eu : u = t
      · subst eu; rw [hkt] at hkt0; cases hkt0
        exact ⟨dissociateTcbA xt, by simp [σ', updKSc, Function.update, hne_spec],
          by rw [hmem_t3664]; rfl, by unfold runVcpuA; rw [hm3672]; exact h2⟩
      · have hne_s1 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
        have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
        have hne_s2 : specPtr u ≠ specPtr vc := fun e => by
          have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
        have hm3664 := hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inl eu)
        exact ⟨xt0, by simp [σ', updKSc, Function.update, hne_s1, hne_s2, hkt0],
          by rw [hm3664]; exact h1, by unfold runVcpuA; rw [hm3672]; exact h2⟩
    · have hyOS : y ∈ OS := J.j5.2.1 y hy
      unfold capAtA at hc; rw [(osk y hyOS).1, (osk y hyOS).2.1] at hc
      exact J.j.2.1.cap y hy p hc
  have hVcRun : VcRunA st Z.T Z.V s4 := by
    refine ⟨fun u hu => ?_, fun v hv => ?_, fun v hv => ?_, fun u hu => ?_, fun u hu h => ?_⟩
    · by_cases eu : u = t
      · subst eu; exact Or.inl hmem_t3664
      · rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inl eu)]; exact J.vcRun.tcb u hu
    · rw [hVcEq v hv 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]; exact J.vcRun.vcpu v hv
    · by_cases ev : v = vc
      · subst ev; exact Or.inl hmem_v0
      · have h0 := hVcEq v hv 0#u64 (by decide) (by decide) (Or.inl ev); rw [wa_zeroH] at h0; rw [h0]; exact J.vcRun.vtcb v hv
    · unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
      exact J.vcRun.run u hu
    · by_cases eu : u = t
      · subst eu; exact absurd hmem_t3664 h
      · rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inl eu)] at h
        unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
        exact J.vcRun.disj u hu h
  have hRunVcpu : RunVcpuInv st Z.T s4 := fun u hu => by
    rw [stA_eq, hTcbEq u hu 3328#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩), ← stA_eq]
    unfold runVcpuA; rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
    exact J.runVcpu u hu
  have hEpTcb : ∀ u ∈ Z.T, ∃ y, σ'.kheap (specPtr u) = some (.tcb y) ∧ TcbRelE Rp (L.mem s4) u y := fun u hu => by
    obtain ⟨y0, hky0, hrel0⟩ := J.ep.tcb u hu
    by_cases eu : u = t
    · subst eu; rw [hkt] at hky0; cases hky0
      refine ⟨dissociateTcbA xt, by simp [σ', updKSc, Function.update, hne_spec], ?_⟩
      refine ⟨(by rw [stA_eq, hTcbEq u hu 3328#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩), ← stA_eq]; exact hrel0.st),
              (fun e he => by unfold tBlockA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.blk e he),
              (fun e d hs => by unfold tBadgeA tFlagsA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩), hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.send e d hs),
              (fun e r0 d hr0 => by unfold tReplyA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.recv e r0 d hr0),
              (fun r0 hr0 => by unfold tReplyA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.reply r0 hr0),
              (fun r' => ?_),
              (by unfold prioA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.prio),
              (by unfold tFaultA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.fault0),
              (by unfold tFaultA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.faultT),
              (by unfold tBoundA; rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]; exact hrel0.bound),
              (by unfold FaultRel tFaultA tFw0A tFw1A tFw2A tLfA tLf0A tLf1A
                  rw [hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩),
                      hTcbEq u hu _ (by simp) (by simp) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
                  exact hrel0.faultR)⟩
      by_cases er : r' = .spsrEl1
      · subst er; rw [L.mem_wr_same hal_spsr]; simp [dissociateTcbA, Function.update, spsr', hmem_spsr3]
        rw [hrel0.regs .spsrEl1]
      · have hr' : (regIdxA r').val < 384 := by have := regIdxA_lt r'; omega
        have hreg'_eq := tcb_reg_addr_eqH (t := u) hr' hft
        have hdv' : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r').val)⟩ : U64).val = 256 + 8 * (regIdxA r').val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hal' : Aligned (Endp.regA u (regIdxA r')) := by
          rw [hreg'_eq]; exact al_tcb u hu _ (by omega) (by omega)
        have hne_idx : (regIdxA r').val ≠ (regIdxA .spsrEl1).val := fun e => er (regIdxA_inj e)
        have hne_val : (Endp.regA u (regIdxA .spsrEl1)).val ≠ (Endp.regA u (regIdxA r')).val := by
          rw [hspsr_val, hreg'_eq, wa_valm, hdv', Nat.mod_eq_of_lt (by omega)]; omega
        have hfvc := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hfvc
        have hne_vt : vc ≠ u := fun e => by rw [e, htH] at hvH; cases hvH
        have hdt := J.ent.heap.disj vc (.other 12) u .tcb hvH htH hne_vt
        change vc.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ vc.val at hdt
        have hrv' : (Endp.regA u (regIdxA r')).val = u.val + (256 + 8 * (regIdxA r').val) := by
          rw [hreg'_eq, wa_valm, hdv']; exact Nat.mod_eq_of_lt (by omega)
        have hv8 : (wa vc 8#u64).val = vc.val + 8 := by rw [wa_valm]; change (vc.val + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        have hv3 : (wa u 3664#u64).val = u.val + 3664 := by rw [wa_valm]; change (u.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        rw [L.mem_wr_ne hal_spsr hal' hne_val, L.mem_wr_ne hal_t3664 hal' (by omega),
            L.mem_wr_ne hal_v8 hal' (by omega), L.mem_wr_ne hal_v0 hal' (by omega)]
        simp [dissociateTcbA, Function.update, er]; exact hrel0.regs r'
    · have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have hfu := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
      have hne1 : specPtr u ≠ specPtr t := fun e => eu (specPtr_inj e)
      have hne2 : specPtr u ≠ specPtr vc := fun e => by
        have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
      refine ⟨y0, by simp [σ', updKSc, Function.update, hne1, hne2, hky0], hrel0.frame (J.sq.tcbs u huH) fun b hb hbu => ?_⟩
      have hlt : b.val - u.val < 3664 := by have := hbu.2; unfold TOffN at this; omega
      have hb_eq : b = wa u ⟨BitVec.ofNat 64 (b.val - u.val)⟩ := by
        apply UScalar.eq_of_val_eq; rw [wa_valm]
        have hdv' : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
          show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hdv', Nat.add_sub_of_le hbu.1]; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hdv' : (⟨BitVec.ofNat 64 (b.val - u.val)⟩ : U64).val = b.val - u.val := by
        show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hua := J.ent.heap.align u .tcb huH; change u.val % 4096 = 0 at hua
      have h8 : (b.val - u.val) % 8 = 0 := by have : b.val % 8 = 0 := hb; omega
      rw [hb_eq]; exact hTcbEq u hu _ (by omega) (by omega) (Or.inl eu)
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s4 (bufW bp.1 k)).bv = loadWordAt σ'.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have ⟨h1, h2⟩ := J.ep.buf bp hbp k hk
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    have hmem_bw : L.mem s4 (bufW bp.1 k) = L.mem s (bufW bp.1 k) := by
      refine hmem_other _ (J.iplaced.e.balign _ hbw)
        (by have := J.bufOff.vcw _ hbw vc hvc 0#u64 (by decide) (by decide); rwa [wa_zeroH] at this)
        (by
          intro e
          have h8v : (8#u64 : U64).val = 8 := rfl
          have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
          have hfvc := J.ent.heap.fits vc _ hvH; simp only [HKind.bits] at hfvc
          have hkm : (core.num.U64.wrapping_mul k 8#u64).val = 8 * k.val := by
            rw [core.num.U64.wrapping_mul_val_eq, h8v, hsz, Nat.mod_eq_of_lt (by omega)]; omega
          have hvc8 : (wa vc 8#u64).val = vc.val + 8 := by
            rw [wa_valm, h8v]; exact Nat.mod_eq_of_lt (by omega)
          have hev : (bp.1.val + 8 * k.val) % 2 ^ 64 = vc.val + 8 := by
            have h0 := congrArg UScalar.val e
            unfold bufW at h0
            rw [wa_valm, hkm, hvc8] at h0
            exact h0
          by_cases hk0 : k.val = 0
          · have hk2 : (2#u64 : U64).val < 128 := by decide
            have h24 : bufW bp.1 2#u64 = wa vc 24#u64 := by
              apply UScalar.eq_of_val_eq
              unfold bufW
              have h2m : (core.num.U64.wrapping_mul 2#u64 8#u64).val = 16 := by decide
              have h24v : (24#u64 : U64).val = 24 := rfl
              have hvc24 : (wa vc 24#u64).val = vc.val + 24 := by
                rw [wa_valm, h24v]; exact Nat.mod_eq_of_lt (by omega)
              rw [hk0] at hev
              have hbp : bp.1.val = vc.val + 8 := by
                have hlt : bp.1.val < 2 ^ 64 := bp.1.hBounds
                rw [mul_zero, add_zero, Nat.mod_eq_of_lt hlt] at hev; exact hev
              rw [wa_valm, h2m, hbp, hvc24, Nat.mod_eq_of_lt (by omega)]
            exact J.bufOff.vcw _ ⟨bp, hbp, 2#u64, hk2, rfl⟩ vc hvc 24#u64 (by decide) (by decide) h24
          · set k' : U64 := ⟨BitVec.ofNat 64 (k.val - 1)⟩
            have hk'v : k'.val = k.val - 1 := by
              show (BitVec.ofNat 64 (k.val - 1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hk' : k'.val < 128 := by omega
            have h00 : bufW bp.1 k' = wa vc 0#u64 := by
              apply UScalar.eq_of_val_eq
              unfold bufW
              have hk'm : (core.num.U64.wrapping_mul k' 8#u64).val = 8 * (k.val - 1) := by
                rw [core.num.U64.wrapping_mul_val_eq, h8v, hsz, hk'v]
                have hlt : (k.val - 1) * 8 < 2 ^ 64 := by omega
                rw [Nat.mod_eq_of_lt hlt]; omega
              rw [wa_valm, hk'm, wa_zeroH]
              have h1 : bp.1.val + 8 * k.val = bp.1.val + 8 * (k.val - 1) + 8 := by omega
              rw [h1] at hev
              have hlt : vc.val + 8 < 2 ^ 64 := by omega
              omega
            exact J.bufOff.vcw _ ⟨bp, hbp, k', hk', rfl⟩ vc hvc 0#u64 (by decide) (by decide) h00)
        (by
          have hbt := J.iplaced.e.bt _ hbw t ht
          have hv3 : (wa t 3664#u64).val = t.val + 3664 := by rw [wa_valm]; change (t.val + 3664) % _ = _; exact Nat.mod_eq_of_lt (by omega)
          intro e; rw [e, hv3] at hbt; omega)
        (by
          have hbt := J.iplaced.e.bt _ hbw t ht
          intro e; rw [e, hspsr_val] at hbt; omega)
    rw [hmem_bw]; exact ⟨h1, h2⟩
  have hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s4 v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      x.vcpuTcb = none := fun v hv hd x hx => by
    have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [capE y hy]; exact hc)
    by_cases ev : v = vc
    · subst ev; simp [σ', updKSc, Function.update] at hx; subst hx; rfl
    · have hne1 : specPtr v ≠ specPtr t := fun e => by
        have : v = t := specPtr_inj e; have hv' := arm.vh v hv; rw [this, htH] at hv'; cases hv'
      have hne2 : specPtr v ≠ specPtr vc := fun e => ev (specPtr_inj e)
      simp [σ', updKSc, Function.update, hne1, hne2] at hx
      exact J.deadExt.vcpu v hv hd0 x hx
  have hDeadTvcpu : ∀ u ∈ Z.T, DeadA st OS .tcb s4 u → L.mem s4 (wa u 3664#u64) = 0#u64 := fun u hu hd => by
    by_cases eu : u = t
    · subst eu; exact hmem_t3664
    · rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inl eu)]
      exact J.deadExt.tvcpu u hu (fun y hy hc => hd y hy (by rw [capE y hy]; exact hc))
  have hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s4 v → L.mem s4 (wa v 24#u64) = 0#u64 := fun v hv hd => by
    rw [hVcEq v hv 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
    exact J.deadExt.vcDeadRun v hv (fun y hy hc => hd y hy (by rw [capE y hy]; exact hc))
  have hZombNoVc : ZombieTcbNoVcpuA st OS s4 := fun y hy u num hz => by
    have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [capE y hy] at hz
    have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
    by_cases eu : u = t
    · subst eu; exact hmem_t3664
    · rw [hTcbEq u huT 3664#u64 (by decide) (by decide) (Or.inl eu)]
      exact J.zombieNoVcpu y hy u num hz0
  have hUtVs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s4 b = L.mem s b := fun b hb => by
    have hno := utVs_off_vcpuNoFrA J b hb
    exact hmem_other b (J.vsOk.al b hb) (fun e => hno (Or.inl ⟨vc, hvc, Or.inl e⟩))
      (fun e => hno (Or.inl ⟨vc, hvc, Or.inr (Or.inl e)⟩))
      (fun e => hno (Or.inr ⟨t, ht, 3664#u64, by decide, Or.inr (Or.inl rfl), e⟩))
      (fun e => hno (Or.inr ⟨t, ht, ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA .spsrEl1).val)⟩, by omega, Or.inl ⟨by omega, by omega⟩, by rwa [← hspsr_eq]⟩))
  have J' := JStage3TA.of_vcpuStepA J R6 hw hHS J.j.1.ar hUtVs hVcCore hVcRun hRunVcpu
    hEpTcb hEpBuf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc
  have hSV' := SchedValidA.of_vcpuStepA hSV hHS
  have hSnap' := VcpuStateSnapA.of_vcpuStepA J R6.snap hw hHS (fun v hv => by
    by_cases ev : v = vc
    · subst ev; rw [hmem_v8]; simp
    · rw [hVcEq v hv 8#u64 (by decide) (by decide) (Or.inl ev)]; exact JStage3TA.ownLeA J R6.snap v hv)
  have hFrOff' : FrOff st Z.Cs OS (L.ksb s4) s4 := by
    rw [hw.1]; intro u hu p0 sz0 r0 mp0 ept0 a0 va0 hc0 b0 hb0
    exact R6.frOff u hu p0 sz0 r0 mp0 ept0 a0 va0 ((capE u hu).symm.trans hc0) b0 hb0
  have hFrTh' : FrThA st Z.th OS s4 := R6.frTh.keepA capE fun _ _ e => e
  have hUserFr' : UserFrSpecA st H OS s4 σ' :=
    R6.userFr.keepA capE (fun _ _ e => e) fun _ _ _ h => hHS.keepObj h (fun _ e => by cases e) (fun _ e => by cases e)
  have hR6' : VcpuRec6A st Z H OS Bf s4 σ' := by
    refine ⟨hSnap', fun u hu => ?_, fun v hv => ?_, fun v hv hv0 => ?_, fun u hu hu0 => ?_,
      R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
    · by_cases eu : u = t
      · subst eu; intro h; exact absurd hmem_t3664 h
      · rw [hTcbEq u hu 3664#u64 (by decide) (by decide) (Or.inl eu)]
        intro hne
        have hvV' := (J.vcRun.tcb u hu).resolve_left hne
        have hne_v : L.mem s (wa u 3664#u64) ≠ vc := fun e => by
          have := R6.vcSym1 u hu hne; rw [e, hlink] at this; exact eu this.symm
        have h0 := hVcEq _ hvV' 0#u64 (by decide) (by decide) (Or.inl hne_v); rw [wa_zeroH] at h0
        rw [h0]; exact R6.vcSym1 u hu hne
    · rw [hVcEq v hv 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
      intro hne
      have huT := (J.vcRun.vcpu v hv).resolve_left hne
      unfold runVcpuA; rw [hTcbEq _ huT 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)]
      exact R6.vcSym2 v hv hne
    · by_cases ev : v = vc
      · subst ev; exact absurd hmem_v0 hv0
      · have h0 := hVcEq v hv 0#u64 (by decide) (by decide) (Or.inl ev); rw [wa_zeroH] at h0
        rw [h0] at hv0 ⊢
        have huT := (J.vcRun.vtcb v hv).resolve_left hv0
        have hne_ut : L.mem s v ≠ t := fun e => by
          have := R6.vcBack v hv hv0; rw [e, hback] at this; exact ev this.symm
        rw [hTcbEq _ huT 3664#u64 (by decide) (by decide) (Or.inl hne_ut)]
        exact R6.vcBack v hv hv0
    · unfold runVcpuA at hu0 ⊢
      rw [hTcbEq u hu 3672#u64 (by decide) (by decide) (Or.inr ⟨by decide, Or.inr (by decide)⟩)] at hu0 ⊢
      have hvV' : L.mem s (wa u 3672#u64) ∈ Z.V := (J.vcRun.run u hu).resolve_left hu0
      rw [hVcEq _ hvV' 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩)]
      exact R6.runBack u hu hu0
  exact ⟨hsp, J', hSV', hR6', hCl, hmem_v0, hmem_t3664,
    hVcEq vc hvc 24#u64 (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩), hTcbEq, hw.1, hw.2.1, osk,
    FrKeepA.kerA J osk rfl fun b al nv nt => by
      refine ((((writesIn_wr hal_v0).trans (writesIn_wr hal_v8)).trans (writesIn_wr hal_t3664)).trans
        (writesIn_wr hal_spsr)).mem_eq al fun h => ?_
      rcases h with ((h | h) | h) | h
      · exact nv ⟨vc, hvc, 0#u64, by decide, by decide, h.trans (wa_zeroH vc).symm⟩
      · exact nv ⟨vc, hvc, 8#u64, by decide, by decide, h⟩
      · exact nt t ht 3664#u64 (by decide) h
      · exact nt t ht ⟨BitVec.ofNat 64 (256 + 8 * (regIdxA .spsrEl1).val)⟩
          (by change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat]; omega)
          (h.trans (tcb_reg_addr_eqH hr_spsr hft))⟩

/-- Optional `vspace.set_vm_root` when `t = cur_thread`: leaves store and spec state unchanged,
updating only `Z.hw` and preserving `Clock`. -/
private theorem vcpu_set_vm_root_if_cur_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hVR : VcpuVmRootA st ar AR) (u : U64) :
    (do
      let cur ← sched.cur_thread st s
      let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq u cur
      if b then vspace.set_vm_root st ar s a u else ok (s, a)) ⦃ res =>
      res.1 = s ∧ ∃ hw' : HwRootA,
        JStage3VcpuCoreA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s res.2 σ m ∧
        Clock res.2 σ.machineState ⦄ := by
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro cur hcur
  unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq
  simp only [bind_ok]
  by_cases heq : u = cur
  · rw [if_pos (decide_eq_true heq)]
    refine WP.spec_mono (WP.spec_and (hVR.set_vm_root s a Z.hw u J.j.1.ar) (hClVm s a σ.machineState u hCl)) ?_
    rintro ⟨s', a'⟩ ⟨⟨hs', hw', har'⟩, hCl'⟩
    dsimp only at hs' har' hCl'
    rcases hs' with rfl
    refine ⟨rfl, hw', ?_, hCl'⟩
    exact JStage3VcpuCoreA.of_vcpuStepA J R6 (WritesIn.refl s' _) (VcpuSpecStepA.refl H σ) har'
      (fun _ _ => rfl) ⟨J.j.2.1.obj, J.j.2.1.back, J.j.2.1.tcb, J.j.2.1.cap⟩ J.vcRun J.runVcpu J.ep.tcb J.ep.buf
      J.deadExt.vcpu J.deadExt.tvcpu J.deadExt.vcDeadRun J.zombieNoVcpu
  · rw [decide_eq_false heq]; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, Z.hw, J, hCl⟩

/-- Single-register opaque step wrapper around `vcpu_tcb_reg_wr_coreA`, keeping `σ'` and `x'`
atomic so multi-register chains never build nested `updKSc` / `Tcb` record updates. -/
private theorem vcpu_tcb_reg_wr_step_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z H OS Bf s σ) (hCl : Clock a σ.machineState)
    {t : U64} (ht : t ∈ Z.T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (r : Fl4SpecA64.Register) (v : U64) :
    ∃ (σ' : Fl4SpecA64.State Unit) (x' : Fl4SpecA64.Tcb),
      asUser (Z := Unit) (specPtr t) (setRegister r v.bv) σ = ({((), σ')}, False) ∧
      σ'.kheap (specPtr t) = some (.tcb x') ∧
      (∀ p, p ≠ specPtr t → σ'.kheap p = σ.kheap p) ∧
      x'.tcbState = xt.tcbState ∧
      x'.tcbArch.tcbVcpu = xt.tcbArch.tcbVcpu ∧
      x'.tcbBoundNotification = xt.tcbBoundNotification ∧
      x'.tcbSchedContext = xt.tcbSchedContext ∧
      JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 (L.wr s (Endp.regA t (regIdxA r)) v) a σ' m ∧
      VcpuSpecStepA H σ σ' ∧
      WritesIn st s (L.wr s (Endp.regA t (regIdxA r)) v) (VcpuWrNoStA st Z OS s) ∧
      SchedValidA σ' ∧
      VcpuRec6A st Z H OS Bf (L.wr s (Endp.regA t (regIdxA r)) v) σ' ∧
      Clock a σ'.machineState ∧
      σ'.machineState = σ.machineState ∧
      (∀ vc ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        L.mem (L.wr s (Endp.regA t (regIdxA r)) v) (wa vc o) = L.mem s (wa vc o)) ∧
      (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        (u ≠ t ∨ o.val < 256 ∨ 3328 ≤ o.val) →
        L.mem (L.wr s (Endp.regA t (regIdxA r)) v) (wa u o) = L.mem s (wa u o)) ∧
      L.ksb (L.wr s (Endp.regA t (regIdxA r)) v) = L.ksb s ∧
      L.cpu (L.wr s (Endp.regA t (regIdxA r)) v) = L.cpu s ∧
      OSKeep st OS s (L.wr s (Endp.regA t (regIdxA r)) v) ∧
      FrKeepA st OS s σ (L.wr s (Endp.regA t (regIdxA r)) v) σ' := by
  obtain ⟨hsp, J', hHS, hw, hSV', R6', hCl', hvc, htcb, hksb, hcpu, osk, fk⟩ :=
    vcpu_tcb_reg_wr_coreA J hSV R6 hCl ht hkt r v
  let x' : Fl4SpecA64.Tcb := { xt with tcbArch := { xt.tcbArch with tcbContext :=
    ⟨xt.tcbArch.tcbContext.userFpuState, Function.update xt.tcbArch.tcbContext.userRegs r v.bv⟩ } }
  exact ⟨updKSc σ (specPtr t) (.tcb x'), x', hsp, updKSc_same _ _ _, fun p hp => updKSc_other _ hp,
    rfl, rfl, rfl, rfl, J', hHS, hw, hSV', R6', hCl', rfl, hvc, htcb, hksb, hcpu, osk, fk⟩

/-- The 4-register payload write (`X2 := stop`, `X3 := w1`, `X4 := w2`, `X5 := w3`). -/
private theorem vcpu_complete_run_4regs_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s4 : S} {a : A} {σ4 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J4 : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s4 a σ4 m)
    (hSV4 : SchedValidA σ4) (R6_4 : VcpuRec6A st Z H OS Bf s4 σ4) (hCl4 : Clock a σ4.machineState)
    {ct : U64} (hct : ct ∈ Z.T) {x4 : Fl4SpecA64.Tcb}
    (hkc4 : σ4.kheap (specPtr ct) = some (.tcb x4))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64) :
    let s8 := L.wr (L.wr (L.wr (L.wr s4 (Endp.regA ct (regIdxA .x2)) stop)
      (Endp.regA ct (regIdxA .x3)) w1) (Endp.regA ct (regIdxA .x4)) w2) (Endp.regA ct (regIdxA .x5)) w3
    ∃ (σ8 : Fl4SpecA64.State Unit) (x8 : Fl4SpecA64.Tcb),
      asUser (Z := Unit) (specPtr ct) (do
        setRegister .x2 stopSpec.word
        setRegister .x3 w1.bv
        setRegister .x4 w2.bv
        setRegister .x5 w3.bv) σ4 = ({((), σ8)}, False) ∧
      σ8.kheap (specPtr ct) = some (.tcb x8) ∧
      (∀ p, p ≠ specPtr ct → σ8.kheap p = σ4.kheap p) ∧
      x8.tcbState = x4.tcbState ∧
      x8.tcbArch.tcbVcpu = x4.tcbArch.tcbVcpu ∧
      x8.tcbBoundNotification = x4.tcbBoundNotification ∧
      x8.tcbSchedContext = x4.tcbSchedContext ∧
      JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s8 a σ8 m ∧
      (SActA σ4 → SActA σ8) ∧
      WritesIn st s4 s8 (VcpuWrNoStA st Z OS s4) ∧
      SchedValidA σ8 ∧ VcpuRec6A st Z H OS Bf s8 σ8 ∧ Clock a σ8.machineState ∧
      σ8.machineState = σ4.machineState ∧
      (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s8 (wa v o) = L.mem s4 (wa v o)) ∧
      (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        (u ≠ ct ∨ o.val < 256 ∨ 3328 ≤ o.val) → L.mem s8 (wa u o) = L.mem s4 (wa u o)) ∧
      L.ksb s8 = L.ksb s4 ∧ L.cpu s8 = L.cpu s4 ∧ OSKeep st OS s4 s8 ∧
      FrKeepA st OS s4 σ4 s8 σ8 := by
  dsimp only
  have hOskT : ∀ {a b c : S}, OSKeep st OS a b → OSKeep st OS b c → OSKeep st OS a c := fun h1 h2 y hy =>
    ⟨(h2 y hy).1.trans (h1 y hy).1, (h2 y hy).2.1.trans (h1 y hy).2.1,
     (h2 y hy).2.2.1.trans (h1 y hy).2.2.1, (h2 y hy).2.2.2.trans (h1 y hy).2.2.2⟩
  have hWrKeep : ∀ {sA sB : S} (osk : OSKeep st OS sA sB) {b}, VcpuWrNoStA st Z OS sB b → VcpuWrNoStA st Z OS sA b := by
    intro sA sB osk b hb
    rcases hb with h | h | ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, by rw [← osk.capA hy]; exact hc, hbits, hal, h1, h2⟩)
  obtain ⟨σ5, x5, hsp5, hkc5, hne5, hst5, hv5, hb5, hsc5, J5, hHS5, hw5, hSV5, R6_5, hCl5, hms5, hvc5, htcb5, hksb5, hcpu5, osk5, fk5⟩ :=
    vcpu_tcb_reg_wr_step_coreA J4 hSV4 R6_4 hCl4 hct hkc4 .x2 stop
  obtain ⟨σ6, x6, hsp6, hkc6, hne6, hst6, hv6, hb6, hsc6, J6, hHS6, hw6, hSV6, R6_6, hCl6, hms6, hvc6, htcb6, hksb6, hcpu6, osk6, fk6⟩ :=
    vcpu_tcb_reg_wr_step_coreA J5 hSV5 R6_5 hCl5 hct hkc5 .x3 w1
  obtain ⟨σ7, x7, hsp7, hkc7, hne7, hst7, hv7, hb7, hsc7, J7', hHS7, hw7, hSV7, R6_7, hCl7, hms7, hvc7, htcb7, hksb7, hcpu7, osk7, fk7⟩ :=
    vcpu_tcb_reg_wr_step_coreA J6 hSV6 R6_6 hCl6 hct hkc6 .x4 w2
  obtain ⟨σ8, x8, hsp8, hkc8, hne8, hst8, hv8, hb8, hsc8, J8, hHS8, hw8, hSV8, R6_8, hCl8, hms8, hvc8, htcb8, hksb8, hcpu8, osk8, fk8⟩ :=
    vcpu_tcb_reg_wr_step_coreA J7' hSV7 R6_7 hCl7 hct hkc7 .x5 w3
  have hw48 : WritesIn st s4 _ (VcpuWrNoStA st Z OS s4) :=
    (((hw5.trans (hw6.mono (fun _ h => hWrKeep osk5 h))).mono fun _ h => h.elim id id).trans
      (hw7.mono (fun _ h => hWrKeep (hOskT osk5 osk6) h)) |>.mono fun _ h => h.elim id id).trans
      (hw8.mono (fun _ h => hWrKeep (hOskT (hOskT osk5 osk6) osk7) h)) |>.mono fun _ h => h.elim id id
  have hsp78 : asUser (Z := Unit) (specPtr ct) (do setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ6 = ({((), σ8)}, False) :=
    asUser_seqH hkc6 rfl rfl hsp7 hsp8
  have hsp68 : asUser (Z := Unit) (specPtr ct) (do setRegister .x3 w1.bv; setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ5 = ({((), σ8)}, False) :=
    asUser_seqH hkc5 rfl (by rw [nd_bind_oneSc (m := setRegister .x4 w2.bv) rfl]; rfl) hsp6 hsp78
  have hsp58 : asUser (Z := Unit) (specPtr ct) (do setRegister .x2 stopSpec.word; setRegister .x3 w1.bv; setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ4 = ({((), σ8)}, False) := by
    rw [← hstop]
    exact asUser_seqH hkc4 rfl (by rw [nd_bind_oneSc (m := setRegister .x3 w1.bv) rfl, nd_bind_oneSc (m := setRegister .x4 w2.bv) rfl]; rfl) hsp5 hsp68
  exact ⟨σ8, x8, hsp58, hkc8, fun p hp => (hne8 p hp).trans ((hne7 p hp).trans ((hne6 p hp).trans (hne5 p hp))),
    hst8.trans (hst7.trans (hst6.trans hst5)), hv8.trans (hv7.trans (hv6.trans hv5)),
    hb8.trans (hb7.trans (hb6.trans hb5)), hsc8.trans (hsc7.trans (hsc6.trans hsc5)),
    J8, fun hs => (((hs.of_vcpuStepA hHS5).of_vcpuStepA hHS6).of_vcpuStepA hHS7).of_vcpuStepA hHS8, hw48,
    hSV8, R6_8, hCl8, hms8.trans (hms7.trans (hms6.trans hms5)),
    fun v hv o h1 h8 => (hvc8 v hv o h1 h8).trans ((hvc7 v hv o h1 h8).trans ((hvc6 v hv o h1 h8).trans (hvc5 v hv o h1 h8))),
    fun u hu o h1 h8 hn => (htcb8 u hu o h1 h8 hn).trans ((htcb7 u hu o h1 h8 hn).trans ((htcb6 u hu o h1 h8 hn).trans (htcb5 u hu o h1 h8 hn))),
    hksb8.trans (hksb7.trans (hksb6.trans hksb5)), hcpu8.trans (hcpu7.trans (hcpu6.trans hcpu5)),
    hOskT (hOskT (hOskT osk5 osk6) osk7) osk8,
    ((fk5.trans fk6).trans fk7).trans fk8⟩

/-- The 7-register reply sequence of `vcpu.complete_run` (`BADGE := 0`, `X2 := stop`,
`X3 := w1`, `X4 := w2`, `X5 := w3`, `MSG_INFO := 4`, `FAULT_IP := NEXT_IP`) packaged
with an opaque post-state `σ10` / `x10`. -/
private theorem vcpu_complete_run_7regs_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s3 : S} {a : A} {σ3 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J3 : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s3 a σ3 m)
    (hSV3 : SchedValidA σ3)
    (R6_3 : VcpuRec6A st Z H OS Bf s3 σ3)
    (hCl3 : Clock a σ3.machineState)
    {ct : U64} (hct : ct ∈ Z.T) {x3 : Fl4SpecA64.Tcb}
    (hkc3 : σ3.kheap (specPtr ct) = some (.tcb x3))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64) :
    let s4 := L.wr s3 (Endp.regA ct (regIdxA .x0)) 0#u64
    let s5 := L.wr s4 (Endp.regA ct (regIdxA .x2)) stop
    let s6 := L.wr s5 (Endp.regA ct (regIdxA .x3)) w1
    let s7 := L.wr s6 (Endp.regA ct (regIdxA .x4)) w2
    let s8 := L.wr s7 (Endp.regA ct (regIdxA .x5)) w3
    let s9 := L.wr s8 (Endp.regA ct (regIdxA .x1)) 4#u64
    let s10 := L.wr s9 (Endp.regA ct (regIdxA .faultIP)) (L.mem s9 (Endp.regA ct (regIdxA .nextIP)))
    ∃ (σ10 : Fl4SpecA64.State Unit) (x10 : Fl4SpecA64.Tcb),
      (∀ {α : Type} (k : Unit → NonDet (Fl4SpecA64.State Unit) α), (do
        asUser (Z := Unit) (specPtr ct) (setRegister badge_register 0)
        asUser (Z := Unit) (specPtr ct) do
          setRegister .x2 stopSpec.word
          setRegister .x3 w1.bv
          setRegister .x4 w2.bv
          setRegister .x5 w3.bv
        setMessageInfo (Z := Unit) (specPtr ct) ⟨4, 0, 0, 0⟩
        asUser (Z := Unit) (specPtr ct) do
          let ip ← getRegister nextInstructionRegister
          setRegister faultRegister ip
        k ()) σ3 = k () σ10) ∧
      σ10.kheap (specPtr ct) = some (.tcb x10) ∧
      (∀ p, p ≠ specPtr ct → σ10.kheap p = σ3.kheap p) ∧
      x10.tcbState = x3.tcbState ∧
      x10.tcbArch.tcbVcpu = x3.tcbArch.tcbVcpu ∧
      x10.tcbBoundNotification = x3.tcbBoundNotification ∧
      x10.tcbSchedContext = x3.tcbSchedContext ∧
      JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s10 a σ10 m ∧
      (SActA σ3 → SActA σ10) ∧
      WritesIn st s3 s10 (VcpuWrNoStA st Z OS s3) ∧
      SchedValidA σ10 ∧
      VcpuRec6A st Z H OS Bf s10 σ10 ∧
      Clock a σ10.machineState ∧
      σ10.machineState = σ3.machineState ∧
      (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s10 (wa v o) = L.mem s3 (wa v o)) ∧
      (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        (u ≠ ct ∨ o.val < 256 ∨ 3328 ≤ o.val) → L.mem s10 (wa u o) = L.mem s3 (wa u o)) ∧
      L.ksb s10 = L.ksb s3 ∧ L.cpu s10 = L.cpu s3 ∧
      OSKeep st OS s3 s10 ∧
      FrKeepA st OS s3 σ3 s10 σ10 := by
  dsimp only
  have hmi := msginfo_4_eqH
  have hOskT : ∀ {a b c : S}, OSKeep st OS a b → OSKeep st OS b c → OSKeep st OS a c := fun h1 h2 y hy =>
    ⟨(h2 y hy).1.trans (h1 y hy).1, (h2 y hy).2.1.trans (h1 y hy).2.1,
     (h2 y hy).2.2.1.trans (h1 y hy).2.2.1, (h2 y hy).2.2.2.trans (h1 y hy).2.2.2⟩
  have hWrKeep : ∀ {sA sB : S} (osk : OSKeep st OS sA sB) {b}, VcpuWrNoStA st Z OS sB b → VcpuWrNoStA st Z OS sA b := by
    intro sA sB osk b hb
    rcases hb with h | h | ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, by rw [← osk.capA hy]; exact hc, hbits, hal, h1, h2⟩)
  obtain ⟨σ4, x4, hsp4, hkc4, hne4, hst4, hv4, hb4, hsc4, J4, hHS4, hw4, hSV4, R6_4, hCl4, hms4, hvc4, htcb4, hksb4, hcpu4, osk4, fk4⟩ :=
    vcpu_tcb_reg_wr_step_coreA J3 hSV3 R6_3 hCl3 hct hkc3 .x0 0#u64
  obtain ⟨σ8, x8, hsp58, hkc8, hne8, hst8, hv8, hb8, hsc8, J8, hSAct8, hw8, hSV8, R6_8, hCl8, hms8, hvc8, htcb8, hksb8, hcpu8, osk8, fk8⟩ :=
    vcpu_complete_run_4regs_coreA J4 hSV4 R6_4 hCl4 hct hkc4 hstop w1 w2 w3
  obtain ⟨σ9, x9, hsp9, hkc9, hne9, hst9, hv9, hb9, hsc9, J9, hHS9, hw9, hSV9, R6_9, hCl9, hms9, hvc9, htcb9, hksb9, hcpu9, osk9, fk9⟩ :=
    vcpu_tcb_reg_wr_step_coreA J8 hSV8 R6_8 hCl8 hct hkc8 .x1 4#u64
  set s9 := L.wr (L.wr (L.wr (L.wr (L.wr (L.wr s3 (Endp.regA ct (regIdxA .x0)) 0#u64)
    (Endp.regA ct (regIdxA .x2)) stop) (Endp.regA ct (regIdxA .x3)) w1)
    (Endp.regA ct (regIdxA .x4)) w2) (Endp.regA ct (regIdxA .x5)) w3) (Endp.regA ct (regIdxA .x1)) 4#u64
  obtain ⟨σ10, x10, hsp10, hkc10, hne10, hst10, hv10, hb10, hsc10, J10, hHS10, hw10, hSV10, R6_10, hCl10, hms10, hvc10, htcb10, hksb10, hcpu10, osk10, fk10⟩ :=
    vcpu_tcb_reg_wr_step_coreA J9 hSV9 R6_9 hCl9 hct hkc9 .faultIP (L.mem s9 (Endp.regA ct (regIdxA .nextIP)))
  have hw310 : WritesIn st s3 _ (VcpuWrNoStA st Z OS s3) :=
    (((hw4.trans (hw8.mono (fun _ h => hWrKeep osk4 h))).mono fun _ h => h.elim id id).trans
      (hw9.mono (fun _ h => hWrKeep (hOskT osk4 osk8) h)) |>.mono fun _ h => h.elim id id).trans
      (hw10.mono (fun _ h => hWrKeep (hOskT (hOskT osk4 osk8) osk9) h)) |>.mono fun _ h => h.elim id id
  have hsp : ∀ {α : Type} (k : Unit → NonDet (Fl4SpecA64.State Unit) α), (do
        asUser (Z := Unit) (specPtr ct) (setRegister badge_register 0)
        asUser (Z := Unit) (specPtr ct) do
          setRegister .x2 stopSpec.word
          setRegister .x3 w1.bv
          setRegister .x4 w2.bv
          setRegister .x5 w3.bv
        setMessageInfo (Z := Unit) (specPtr ct) ⟨4, 0, 0, 0⟩
        asUser (Z := Unit) (specPtr ct) do
          let ip0 ← getRegister nextInstructionRegister
          setRegister faultRegister ip0
        k ()) σ3 = k () σ10 := by
    intro α k
    have hbr : badge_register = .x0 := rfl
    have h0bv : U64.bv 0#u64 = 0 := rfl
    rw [h0bv] at hsp4
    rw [hbr, nd_bind_oneSc hsp4, nd_bind_oneSc hsp58]
    have hsmi : setMessageInfo (Z := Unit) (specPtr ct) ⟨4, 0, 0, 0⟩ σ8 = ({((), σ9)}, False) := by
      unfold setMessageInfo
      have hmi_reg : msg_info_register = .x1 := rfl
      rw [hmi_reg, ← hmi.2.2]; exact hsp9
    rw [nd_bind_oneSc hsmi]
    have hget_ip : (L.mem s9 (Endp.regA ct (regIdxA .nextIP))).bv = x9.tcbArch.tcbContext.userRegs .nextIP :=
      (J9.ep.at_tcb hct hkc9).regs .nextIP
    have hnr : nextInstructionRegister = .nextIP := rfl
    have hfr : faultRegister = .faultIP := rfl
    rw [hnr, hfr]
    have hf_eq : (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) (archTcbContextGet x9.tcbArch) =
        setRegister .faultIP (L.mem s9 (Endp.regA ct (regIdxA .nextIP))).bv (archTcbContextGet x9.tcbArch) := by
      rw [nd_bind_oneSc (m := getRegister .nextIP) rfl]; dsimp only [archTcbContextGet]; rw [← hget_ip]
    have hfault_eq : asUser (Z := Unit) (specPtr ct) (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) σ9 =
        asUser (Z := Unit) (specPtr ct) (setRegister .faultIP (L.mem s9 (Endp.regA ct (regIdxA .nextIP))).bv) σ9 := by
      unfold asUser
      have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr ct)) σ9 = ({(x9, σ9)}, False) := by
        simp [NonDet.getsThe, getTcb, readObject, hkc9, NonDet.assertOpt]; rfl
      rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x9.tcbArch) : SMonad Unit UserContext) σ9 = _ from rfl), hf_eq]
      rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x9.tcbArch) : SMonad Unit UserContext) σ9 = _ from rfl)]
    exact nd_bind_oneSc (f := fun _ => k ()) (hfault_eq.trans hsp10)
  exact ⟨σ10, x10, hsp, hkc10,
    fun p hp => (hne10 p hp).trans ((hne9 p hp).trans ((hne8 p hp).trans (hne4 p hp))),
    hst10.trans (hst9.trans (hst8.trans hst4)), hv10.trans (hv9.trans (hv8.trans hv4)),
    hb10.trans (hb9.trans (hb8.trans hb4)), hsc10.trans (hsc9.trans (hsc8.trans hsc4)),
    J10, fun hs => ((hSAct8 (hs.of_vcpuStepA hHS4)).of_vcpuStepA hHS9).of_vcpuStepA hHS10, hw310,
    hSV10, R6_10, hCl10, hms10.trans (hms9.trans (hms8.trans hms4)),
    fun v hv o h1 h8 => (hvc10 v hv o h1 h8).trans ((hvc9 v hv o h1 h8).trans ((hvc8 v hv o h1 h8).trans (hvc4 v hv o h1 h8))),
    fun u hu o h1 h8 hn => (htcb10 u hu o h1 h8 hn).trans ((htcb9 u hu o h1 h8 hn).trans ((htcb8 u hu o h1 h8 hn).trans (htcb4 u hu o h1 h8 hn))),
    hksb10.trans (hksb9.trans (hksb8.trans hksb4)), hcpu10.trans (hcpu9.trans (hcpu8.trans hcpu4)),
    hOskT (hOskT (hOskT osk4 osk8) osk9) osk10,
    ((fk4.trans fk8).trans fk9).trans fk10⟩

/-! ## Section 2: `vcpu.complete_run` on `JStage3TA` and `JStage3A` -/

set_option maxHeartbeats 1200000 in
/-- Steps 1–4 of `vcpu.complete_run` (when `ct.RUN_VCPU ≠ 0`): `vcpu_flush_state`, optional
`read_state_to_frame`, clear `(vc.RUN_CALLER, ct.RUN_VCPU)`, and the 7 reply/IP register writes,
on `JStage3VcpuCoreA` (requiring no `SActA σ`). -/
private theorem vcpu_complete_run_pre_sts_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR)
    {ct : U64} (hct : ct ∈ Z.T) {xct : Fl4SpecA64.Tcb}
    (hkc : σ.kheap (specPtr ct) = some (.tcb xct))
    (hvc0 : L.mem s (runVcpuA ct) ≠ 0#u64)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64)
    {k : S → A → Result (S × A)} {P : S × A → Prop}
    (hk_cont : ∀ s10 a1,
      (∃ (σ10 : Fl4SpecA64.State Unit) (x10 : Fl4SpecA64.Tcb),
        fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ =
          setThreadState (Z := Unit) (specPtr ct) .running σ10 ∧
        σ10.kheap (specPtr ct) = some (.tcb x10) ∧
        runnable x10.tcbState = true ∧
        x10.tcbArch.tcbVcpu = xct.tcbArch.tcbVcpu ∧
        x10.tcbBoundNotification = xct.tcbBoundNotification ∧
        x10.tcbSchedContext = xct.tcbSchedContext ∧
        (∀ u ∈ Z.T, u ≠ ct → σ10.kheap (specPtr u) = σ.kheap (specPtr u)) ∧
        JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s10 a1 σ10 m ∧
        (SActA σ → SActA σ10) ∧
        WritesIn st s s10 (VcpuWrNoStA st Z OS s) ∧
        SchedValidA σ10 ∧
        VcpuRec6A st Z H OS Bf s10 σ10 ∧
        Clock a1 σ10.machineState ∧
        σ10.machineState.timeState = σ.machineState.timeState ∧
        σ10.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem s10 (runVcpuA ct) = 0#u64 ∧
        L.mem s10 (wa (L.mem s (runVcpuA ct)) 24#u64) = 0#u64 ∧
        (∀ v ∈ Z.V, L.mem s10 v = L.mem s v) ∧
        (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
          (u ≠ ct ∨ o ≠ 3672#u64) → (u ≠ ct ∨ o.val < 256 ∨ 3328 ≤ o.val) →
          L.mem s10 (wa u o) = L.mem s (wa u o)) ∧
        L.ksb s10 = L.ksb s ∧ L.cpu s10 = L.cpu s ∧
        OSKeep st OS s s10 ∧
        FrKeepA st OS s σ s10 σ10) → k s10 a1 ⦃ P ⦄) :
    let vc := L.mem s (runVcpuA ct)
    (do
      let i2 ← lift (wa vc vcpu.RUN_OFFSET)
      let offset ← st.read s i2
      let i3 ← lift (wa vc vcpu.RUN_OUT_MASK)
      let out_mask ← st.read s i3
      let a1 ← ar.vcpu_flush_state a vc out_mask
      let s1 ←
        if out_mask != 0#u64 then do
          let s2 ← obj.Tcb.slot ct layout.tcb.SLOT_BUFFER
          let c ← obj.Slot.cap st s2 s
          match c with
          | capability.Cap.Null => ok s
          | capability.Cap.Untyped _ _ _ _ => ok s
          | capability.Cap.Endpoint _ _ _ _ _ _ => ok s
          | capability.Cap.Notification _ _ _ _ => ok s
          | capability.Cap.Reply _ _ => ok s
          | capability.Cap.CNode _ _ _ _ => ok s
          | capability.Cap.Thread _ => ok s
          | capability.Cap.IrqControl => ok s
          | capability.Cap.IrqHandler _ => ok s
          | capability.Cap.Zombie _ _ _ => ok s
          | capability.Cap.Domain => ok s
          | capability.Cap.SchedContext _ _ => ok s
          | capability.Cap.SchedControl _ => ok s
          | capability.Cap.Frame ptr size rights is_device _ _ _ _ =>
            let i4 ← capability.FrameSize.bits size
            let i5 ← lift (i4 &&& 63#u64)
            let sz ← 1#u64 <<< i5
            if is_device then ok s
            else if rights = capability.VM_READ_WRITE then
              let i6 ← lift (offset &&& 63#u64)
              if i6 = 0#u64 then
                if offset < sz then
                  let i7 ← sz - offset
                  if i7 >= fl4_abi.consts.vcpu_state_mask.SIZE then
                    let i8 ← lift (wa ptr offset)
                    vcpu.read_state_to_frame st ar s a1 vc i8 out_mask
                  else ok s
                else ok s
              else ok s
            else ok s
          | capability.Cap.PageTable _ _ _ _ => ok s
          | capability.Cap.PageDirectory _ _ _ _ => ok s
          | capability.Cap.Pdpt _ _ _ _ => ok s
          | capability.Cap.Pml4 _ _ _ => ok s
          | capability.Cap.Vcpu _ => ok s
          | capability.Cap.Ept _ _ _ _ _ => ok s
          | capability.Cap.AsidControl => ok s
          | capability.Cap.AsidPool _ _ => ok s
          | capability.Cap.IoPortControl => ok s
          | capability.Cap.IoPort _ _ _ => ok s
          | capability.Cap.TdxControl => ok s
          | capability.Cap.HighVSpace _ _ _ => ok s
        else ok s
      let i4 ← lift (wa vc vcpu.RUN_CALLER)
      let s2 ← st.write s1 i4 0#u64
      let i5 ← lift (runVcpuA ct)
      let s3 ← st.write s2 i5 0#u64
      let s4 ← obj.Tcb.set_reg st ct s3 layout.reg.BADGE 0#u64
      let i6 ← msg.msg_register 0#u64
      let s5 ← obj.Tcb.set_reg st ct s4 i6 stop
      let i7 ← msg.msg_register 1#u64
      let s6 ← obj.Tcb.set_reg st ct s5 i7 w1
      let i8 ← msg.msg_register 2#u64
      let s7 ← obj.Tcb.set_reg st ct s6 i8 w2
      let i9 ← msg.msg_register 3#u64
      let s8 ← obj.Tcb.set_reg st ct s7 i9 w3
      let info ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 4#u64
      let s9 ← msg.set_msg_info st s8 ct info
      let ip ← obj.Tcb.reg st ct s9 layout.reg.NEXT_IP
      let s10 ← obj.Tcb.set_reg st ct s9 layout.reg.FAULT_IP ip
      k s10 a1) ⦃ P ⦄ := by
  dsimp only
  set vc := L.mem s (runVcpuA ct)
  have hOskT : ∀ {a b c : S}, OSKeep st OS a b → OSKeep st OS b c → OSKeep st OS a c := fun h1 h2 y hy =>
    ⟨(h2 y hy).1.trans (h1 y hy).1, (h2 y hy).2.1.trans (h1 y hy).2.1,
     (h2 y hy).2.2.1.trans (h1 y hy).2.2.1, (h2 y hy).2.2.2.trans (h1 y hy).2.2.2⟩
  have hWrKeep : ∀ {sA sB : S} (osk : OSKeep st OS sA sB) {b}, VcpuWrNoStA st Z OS sB b → VcpuWrNoStA st Z OS sA b := by
    intro sA sB osk b hb
    rcases hb with h | h | ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, hc, hbits, hal, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨y, hy, ptr, sz, r, mp, ept, asid, va, bits, by rw [← osk.capA hy]; exact hc, hbits, hal, h1, h2⟩)
  obtain ⟨xct0, hkc0, -, hrv_spec⟩ := J.j.2.1.tcb ct hct
  rw [hkc] at hkc0; cases hkc0
  have hvcV : vc ∈ Z.V := (J.vcRun.run ct hct).resolve_left hvc0
  have hrc_eq : L.mem s (wa vc 24#u64) = ct := R6.runBack ct hct hvc0
  obtain ⟨xv, hkv, -, hrc_spec⟩ := J.j.2.1.obj vc hvcV
  have hsnap_vc := R6.snap.snap vc hvcV xv hkv
  have hro_eq : (L.mem s (wa vc 32#u64)).bv = xv.vcpuExt.runOffset := hsnap_vc.2.2.1
  have hrm_eq : (L.mem s (wa vc 40#u64)).bv = xv.vcpuExt.runOutMask := hsnap_vc.2.2.2.1
  have hst_ct_vm : L.mem s (stA ct) = sched.TS_RUNNING_VM := J.runVcpu ct hct hvc0
  have hct_st_spec : xct.tcbState = .ext .runningVM := by
    have hcode := (J.ep.at_tcb hct hkc).st
    rw [hst_ct_vm] at hcode
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at hcode
    cases hs : xct.tcbState with
    | ext e => cases e; rfl
    | _ => rw [hs] at hcode; simp [tsCode] at hcode
  have hro_off : vcpu.RUN_OFFSET = 32#u64 := by simp [vcpu.RUN_OFFSET]
  have hrm_off : vcpu.RUN_OUT_MASK = 40#u64 := by simp [vcpu.RUN_OUT_MASK]
  rw [hro_off, hrm_off, lift_okH, bind_ok, L.read_eq, bind_ok, lift_okH, bind_ok, L.read_eq, bind_ok]
  set offset := L.mem s (wa vc 32#u64)
  set out_mask := L.mem s (wa vc 40#u64)
  refine WP.spec_bind (WP.spec_and (hAK.vcpu_flush_state a Z.hw vc out_mask J.j.1.ar)
    (hClFlushState a σ.machineState vc out_mask hCl)) ?_
  rintro a1 ⟨har1, hCl1⟩
  have J1 : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a1 σ m :=
    JStage3VcpuCoreA.of_vcpuStepA J R6 (WritesIn.refl s _) (VcpuSpecStepA.refl H σ) har1
      (fun _ _ => rfl) J.j.2.1 J.vcRun J.runVcpu J.ep.tcb J.ep.buf
      J.deadExt.vcpu J.deadExt.tvcpu J.deadExt.vcDeadRun J.zombieNoVcpu
  -- Optional read_state_to_frame step
  have hReadStep : (if out_mask != 0#u64 then do
        let s2 ← obj.Tcb.slot ct layout.tcb.SLOT_BUFFER
        let c ← obj.Slot.cap st s2 s
        match c with
        | capability.Cap.Null => ok s
        | capability.Cap.Untyped _ _ _ _ => ok s
        | capability.Cap.Endpoint _ _ _ _ _ _ => ok s
        | capability.Cap.Notification _ _ _ _ => ok s
        | capability.Cap.Reply _ _ => ok s
        | capability.Cap.CNode _ _ _ _ => ok s
        | capability.Cap.Thread _ => ok s
        | capability.Cap.IrqControl => ok s
        | capability.Cap.IrqHandler _ => ok s
        | capability.Cap.Zombie _ _ _ => ok s
        | capability.Cap.Domain => ok s
        | capability.Cap.SchedContext _ _ => ok s
        | capability.Cap.SchedControl _ => ok s
        | capability.Cap.Frame ptr size rights is_device _ _ _ _ =>
          let i4 ← capability.FrameSize.bits size
          let i5 ← lift (i4 &&& 63#u64)
          let sz ← 1#u64 <<< i5
          if is_device then ok s
          else if rights = capability.VM_READ_WRITE then
            let i6 ← lift (offset &&& 63#u64)
            if i6 = 0#u64 then
              if offset < sz then
                let i7 ← sz - offset
                if i7 >= fl4_abi.consts.vcpu_state_mask.SIZE then
                  let i8 ← lift (wa ptr offset)
                  vcpu.read_state_to_frame st ar s a1 vc i8 out_mask
                else ok s
              else ok s
            else ok s
          else ok s
        | capability.Cap.PageTable _ _ _ _ => ok s
        | capability.Cap.PageDirectory _ _ _ _ => ok s
        | capability.Cap.Pdpt _ _ _ _ => ok s
        | capability.Cap.Pml4 _ _ _ => ok s
        | capability.Cap.Vcpu _ => ok s
        | capability.Cap.Ept _ _ _ _ _ => ok s
        | capability.Cap.AsidControl => ok s
        | capability.Cap.AsidPool _ _ => ok s
        | capability.Cap.IoPortControl => ok s
        | capability.Cap.IoPort _ _ _ => ok s
        | capability.Cap.TdxControl => ok s
        | capability.Cap.HighVSpace _ _ _ => ok s
      else ok s) ⦃ s1 =>
      ∃ σ1 : Fl4SpecA64.State Unit,
        (NonDet.when (xv.vcpuExt.runOutMask ≠ 0) do
          let buf ← getCap (specPtr ct, tcbCnodeIndex 2)
          match frameRightsDev buf, stateWindow buf xv.vcpuExt.runOffset with
          | some (R, false), some (some frame) =>
            NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame xv.vcpuExt.runOutMask
          | _, _ => pure ()) σ = ({((), σ1)}, False) ∧
        JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a1 σ1 m ∧
        (SActA σ → SActA σ1) ∧
        WritesIn st s s1 (VcpuWrNoStA st Z OS s) ∧
        SchedValidA σ1 ∧
        VcpuRec6A st Z H OS Bf s1 σ1 ∧
        Clock a1 σ1.machineState ∧
        σ1.machineState.timeState = σ.machineState.timeState ∧
        σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        σ1.kheap = σ.kheap ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        OSKeep st OS s s1 ∧
        (∀ v ∈ Z.V, L.mem s1 v = L.mem s v) ∧
        (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa u o) = L.mem s (wa u o)) ∧
        FrKeepA st OS s σ s1 σ1 ⦄ := by
    by_cases hm0 : (out_mask != 0#u64) = true
    · have hmb : xv.vcpuExt.runOutMask ≠ 0 := by
        rw [← hrm_eq]; intro e
        have h0 : out_mask = 0#u64 := u64_eq_of_bv_eqH e
        exact (bne_iff_ne.mp hm0) h0
      rw [if_pos hm0]
      have hsbuf : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
        rw [tcb_slot_bufferA ct, bufSlot_eqA ct]
      have hcap_ok : obj.Slot.cap st (sbWordA ct) s = ok (capA st s (sbWordA ct)) :=
        Fl4ProofsA64.P1.W7.R.ST.capA_eq s (sbWordA ct)
      have his_buf : IsSlotA Z.th (sbWordA ct) :=
        ⟨ct, Or.inr ⟨(J.sr.thT ct).2 hct, 2, by unfold tcbSlotsA; omega, (bufSlot_eqA ct).symm⟩⟩
      have hos_buf : sbWordA ct ∈ OS := J.j5.2.1 _ his_buf
      have hcapRel : CapRelA (capA st s (sbWordA ct)) xct.tcbIpcframe := by
        obtain ⟨x', hx', hsr⟩ := J.j.1.st.tcb ct ((J.sr.thT ct).2 hct)
        rw [hkc] at hx'; cases hx'
        obtain ⟨ac, hac, hcr⟩ := hsr 2 (by unfold tcbSlotsA; omega)
        rw [tcbCnodeMap_twoA xct] at hac; cases hac
        rw [bufSlot_eqA ct, capAtA_eq] at hcr; exact hcr
      have hgetCap : getCap (Z := Unit) (specPtr ct, tcbCnodeIndex 2) σ = ({(xct.tcbIpcframe, σ)}, False) :=
        getCap_tcb_eqA hkc (tcbCnodeMap_twoA xct)
      have hnoop : ∀ (hsp : (match frameRightsDev xct.tcbIpcframe, stateWindow xct.tcbIpcframe xv.vcpuExt.runOffset with
            | some (R, false), some (some frame) =>
              NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame xv.vcpuExt.runOutMask
            | _, _ => pure ()) σ = ({((), σ)}, False)),
          ok s ⦃ s1 => ∃ σ1, (NonDet.when (xv.vcpuExt.runOutMask ≠ 0) do
              let buf ← getCap (specPtr ct, tcbCnodeIndex 2)
              match frameRightsDev buf, stateWindow buf xv.vcpuExt.runOffset with
              | some (R, false), some (some frame) =>
                NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame xv.vcpuExt.runOutMask
              | _, _ => pure ()) σ = ({((), σ1)}, False) ∧
            JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a1 σ1 m ∧
            (SActA σ → SActA σ1) ∧ WritesIn st s s1 (VcpuWrNoStA st Z OS s) ∧
            SchedValidA σ1 ∧ VcpuRec6A st Z H OS Bf s1 σ1 ∧ Clock a1 σ1.machineState ∧
            σ1.machineState.timeState = σ.machineState.timeState ∧
            σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
            σ1.kheap = σ.kheap ∧ L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
            OSKeep st OS s s1 ∧ (∀ v ∈ Z.V, L.mem s1 v = L.mem s v) ∧
            (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa u o) = L.mem s (wa u o)) ∧
            FrKeepA st OS s σ s1 σ1 ⦄ := fun hsp => by
        rw [WP.spec_ok]
        refine ⟨σ, ?_, J1, id, WritesIn.refl s _, hSV, R6, hCl1, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ _ => rfl, FrKeepA.refl⟩
        unfold NonDet.when; rw [if_pos hmb, nd_bind_oneSc hgetCap]; exact hsp
      rw [hsbuf, bind_ok, hcap_ok, bind_ok]
      rcases hcapRel with ⟨hwf, habs⟩
      have hnat := J.bufNative ct hct; rw [bufSlot_eqA ct] at hnat
      cases hc_eq : capA st s (sbWordA ct) with
      | Frame ptr size rights is_device mp is_s2 asid va =>
        have hs2f : is_s2 = false := by
          have h1 : capAtA (L.mem s) (sbWordA ct) = .Frame ptr size rights is_device mp is_s2 asid va := hc_eq
          rw [h1] at hnat; exact hnat
        subst hs2f
        rw [hc_eq] at habs hwf
        have hbuf_eq : xct.tcbIpcframe = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights)
            (frameSizeOfA size) is_device (mapDataA mp asid va)) := by
          rw [← habs]; rfl
        have hfrd : frameRightsDev xct.tcbIpcframe = some (vmRightsOfA rights, is_device) := by
          rw [hbuf_eq]; rfl
        have hbits_ok : capability.FrameSize.bits size = ok ⟨BitVec.ofNat 64 (frameBitsA size)⟩ := by
          cases size <;> rfl
        have hbits_eq : frameBitsA size = pageBitsForSize (frameSizeOfA size) := by
          cases size <;> rfl
        have hbits_lt64 : frameBitsA size < 64 := by cases size <;> decide
        have hbits_and : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ &&& 63#u64 : U64) =
            ⟨BitVec.ofNat 64 (frameBitsA size)⟩ := by cases size <;> apply UScalar.eq_of_val_eq <;> rfl
        have hbits_val : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ : U64).val = frameBitsA size := by
          cases size <;> rfl
        dsimp only
        rw [hbits_ok, bind_ok, lift_okH, bind_ok, hbits_and,
            u64_shl_u64_okH (by rw [hbits_val]; exact hbits_lt64), hbits_val, bind_ok]
        set sz1 : U64 := ⟨(1#u64 : U64).bv <<< frameBitsA size⟩
        have hsz1_bv : sz1.bv = (1 : Word) <<< pageBitsForSize (frameSizeOfA size) := by
          rw [← hbits_eq]; rfl
        have hsz1_val : sz1.val = 2 ^ frameBitsA size := by
          show ((1#u64 : U64).bv <<< frameBitsA size).toNat = 2 ^ frameBitsA size
          rw [BitVec.toNat_shiftLeft, show (1#u64 : U64).bv.toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbits_lt64)
        have hwf_r : 1 ≤ rights.val ∧ rights.val ≤ 3 := ⟨hwf.1, hwf.2.1⟩
        have hrw_iff : rights = capability.VM_READ_WRITE ↔ vmRightsOfA rights = vmReadWrite := by
          have h3 : capability.VM_READ_WRITE.val = 3 := by unfold capability.VM_READ_WRITE; rfl
          unfold vmRightsOfA
          constructor
          · intro e; rw [e, h3]; rfl
          · intro e
            by_cases hr3 : rights.val = 3
            · exact UScalar.eq_of_val_eq (by omega)
            · by_cases hr2 : rights.val = 2
              · rw [if_neg hr3, if_pos hr2] at e; exfalso
                have hm := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite])
                simp [vmReadOnly] at hm
              · rw [if_neg hr3, if_neg hr2] at e; exfalso
                have hm := (Set.ext_iff.1 e .allowRead).2 (by simp [vmReadWrite])
                simp [vmKernelOnly] at hm
        by_cases hdev : is_device = true
        · rw [if_pos hdev]; exact hnoop (by rw [hfrd, hdev]; rfl)
        · have hdevf : is_device = false := by cases is_device with | true => exact absurd rfl hdev | false => rfl
          rw [if_neg hdev]
          by_cases hrw : rights = capability.VM_READ_WRITE
          · rw [if_pos hrw, lift_okH, bind_ok]
            by_cases hal64 : (offset &&& 63#u64) = 0#u64
            · rw [if_pos hal64]
              have hal64' : offset.bv &&& 63 = 0 := congrArg UScalar.bv hal64
              by_cases hlt_sz : offset < sz1
              · rw [if_pos hlt_sz]
                have hlt_sz_val : offset.val < sz1.val := hlt_sz
                rw [u64_sub_okH (by omega), bind_ok]
                have hsub_val : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val = sz1.val - offset.val := by
                  have hsz_lt : sz1.val < 2 ^ 64 := sz1.bv.isLt
                  show (BitVec.ofNat 64 _).toNat = _
                  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                have hsm_sz : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                  unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                by_cases hge1024 : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64) ≥ fl4_abi.consts.vcpu_state_mask.SIZE
                · rw [if_pos hge1024, lift_okH, bind_ok]
                  have hge1024_val : 1024 ≤ sz1.val - offset.val := by
                    have : fl4_abi.consts.vcpu_state_mask.SIZE.val ≤ (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val := hge1024
                    omega
                  have hcap_rw : capA st s (sbWordA ct) = .Frame ptr size capability.VM_READ_WRITE false mp false asid va := by
                    rwa [hrw, hdevf] at hc_eq
                  refine WP.spec_mono (vcpu_read_state_to_frame_coreA J1 hSV R6 hCl1 hClFr hP hvcV hos_buf
                    hcap_rw hbits_ok hal64 (by rw [hbits_val]; omega) (by rw [hbits_val]; omega) out_mask) ?_
                  rintro s1 ⟨σ1, hsp_rd, J1', hSV1, R6_1, hCl1', ht1, hl1, hkh1, hksb1, hcpu1, osk1, hw1, hHS1, hVcEq1, hTcbEq1, fkr⟩
                  have hsw : stateWindow xct.tcbIpcframe xv.vcpuExt.runOffset = some (some (specPtr (wa ptr offset))) := by
                    rw [hbuf_eq, ← hro_eq]; unfold stateWindow; dsimp only
                    have hcond : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA size) ∨
                        ((1 : Word) <<< pageBitsForSize (frameSizeOfA size)) - offset.bv < smSize) := by
                      rw [← hsz1_bv]
                      rintro (h1 | h2 | h3)
                      · exact h1 hal64'
                      · have : sz1.val ≤ offset.val := BitVec.le_def.mp h2; omega
                      · have hsm : smSize.toNat = 1024 := rfl
                        have hsub_nat : (sz1.bv - offset.bv).toNat = sz1.val - offset.val :=
                          BitVec.toNat_sub_of_le (le_of_lt hlt_sz_val)
                        have : (sz1.bv - offset.bv).toNat < smSize.toNat := BitVec.lt_def.mp h3; omega
                    rw [if_neg hcond]
                    congr 2
                    unfold specPtr
                    obtain ⟨_, _, -, -, -, fo, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
                    have hpH := fo _ hos_buf ptr size _ mp false asid va hcap_rw _ hbits_ok
                    have hpFit := hpH.fits J.ent.heap; simp only [hbits_val] at hpFit
                    have hwa_bv : (wa ptr offset).bv = ptr.bv + offset.bv := by
                      apply BitVec.eq_of_toNat_eq
                      change (wa ptr offset).val = (ptr.bv + offset.bv).toNat
                      rw [wa_valm, BitVec.toNat_add]; rfl
                    rw [hwa_bv, BitVec.add_assoc, BitVec.add_comm pptrShiftA offset.bv, ← BitVec.add_assoc]
                  refine ⟨σ1, ?_, J1', fun hs => hs.of_vcpuStepA hHS1, hw1, hSV1, R6_1, hCl1', ht1, hl1, hkh1, hksb1, hcpu1, osk1, ?_, hTcbEq1, fkr⟩
                  · unfold NonDet.when; rw [if_pos hmb, nd_bind_oneSc hgetCap, hfrd, hdevf, hsw]
                    dsimp only; rw [if_pos (hrw_iff.1 hrw), ← hrm_eq]; exact hsp_rd
                  · intro v hv; simpa [wa_zeroH] using hVcEq1 v hv 0#u64 (by decide) (by decide)
                · rw [if_neg hge1024]
                  refine hnoop ?_
                  rw [hfrd, hdevf, hbuf_eq, ← hro_eq]; unfold stateWindow; dsimp only
                  have hcond : offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA size) ∨
                      ((1 : Word) <<< pageBitsForSize (frameSizeOfA size)) - offset.bv < smSize := by
                    right; right; rw [← hsz1_bv, BitVec.lt_def, BitVec.toNat_sub_of_le (le_of_lt hlt_sz_val)]
                    have hsm : smSize.toNat = 1024 := rfl
                    have h1024 : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                      unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                    have hsub : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val = sz1.val - offset.val := by
                      have hlt64 : sz1.val < 2 ^ 64 := sz1.bv.isLt
                      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                    have hng : ¬ (fl4_abi.consts.vcpu_state_mask.SIZE.val ≤ (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val) := hge1024
                    rw [h1024, hsub] at hng
                    change sz1.val - offset.val < smSize.toNat
                    rw [hsm]; exact Nat.lt_of_not_ge hng
                  rw [if_pos hcond]; rfl
              · rw [if_neg hlt_sz]
                refine hnoop ?_
                rw [hfrd, hdevf, hbuf_eq, ← hro_eq]; unfold stateWindow; dsimp only
                have hcond : offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA size) ∨
                    ((1 : Word) <<< pageBitsForSize (frameSizeOfA size)) - offset.bv < smSize := by
                  right; left; rw [← hsz1_bv]; show sz1.bv ≤ offset.bv; rw [BitVec.le_def]
                  have hnl : ¬ offset.val < sz1.val := hlt_sz
                  change sz1.val ≤ offset.val; omega
                rw [if_pos hcond]; rfl
            · rw [if_neg hal64]
              refine hnoop ?_
              rw [hfrd, hdevf, hbuf_eq, ← hro_eq]; unfold stateWindow; dsimp only
              have hcond : offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ (1 : Word) <<< pageBitsForSize (frameSizeOfA size) ∨
                  ((1 : Word) <<< pageBitsForSize (frameSizeOfA size)) - offset.bv < smSize :=
                Or.inl fun e => hal64 (u64_eq_of_bv_eqH e)
              rw [if_pos hcond]; rfl
          · rw [if_neg hrw]
            refine hnoop ?_
            rw [hfrd, hdevf]
            cases hsw : stateWindow xct.tcbIpcframe xv.vcpuExt.runOffset with
            | none => rfl
            | some mf => cases mf with
              | none => rfl
              | some fr => dsimp only; unfold NonDet.when; rw [if_neg (fun e => hrw (hrw_iff.2 e))]; rfl
      | PageTable p m asid va =>
        cases m
        · rw [hc_eq] at habs; exact hnoop (by rw [← habs]; rfl)
        · cases hcf : xct.tcbIpcframe with
          | archObjectCap ac =>
            cases ac with
            | frameCap _ _ _ _ _ => rw [hcf, hc_eq] at habs; simp [CapEqA, absCapA] at habs
            | _ => exact hnoop (by simp [hcf, frameRightsDev])
          | _ => exact hnoop (by simp [hcf, frameRightsDev])
      | Null | Untyped _ _ _ _ | Endpoint _ _ _ _ _ _ | Notification _ _ _ _ | Reply _ _
      | CNode _ _ _ _ | Thread _ | IrqControl | IrqHandler _ | Zombie _ _ _ | Domain
      | SchedContext _ _ | SchedControl _ | PageDirectory _ _ _ _ | Pdpt _ _ _ _
      | Pml4 _ _ _ | Vcpu _ | Ept _ _ _ _ _ | AsidControl | AsidPool _ _
      | IoPortControl | IoPort _ _ _ | TdxControl | HighVSpace _ _ _ =>
        rw [hc_eq] at habs; exact hnoop (by rw [← habs]; rfl)
    · have hmb : ¬ (xv.vcpuExt.runOutMask ≠ 0) := by
        rw [← hrm_eq]; intro hne; exact hm0 (bne_iff_ne.2 fun e => hne (congrArg UScalar.bv e))
      rw [if_neg hm0, WP.spec_ok]
      exact ⟨σ, by unfold NonDet.when; rw [if_neg hmb]; rfl, J1, id, WritesIn.refl s _, hSV, R6, hCl1, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ _ => rfl, FrKeepA.refl⟩
  refine WP.spec_bind hReadStep ?_
  rintro s1 ⟨σ1, hsp_rd, J1', hSAct1, hw1, hSV1, R6_1, hCl1', ht1, hl1, hkh1, hksb1, hcpu1, osk1, hvc1, htcb1, fkr⟩
  have hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [hkh1]; exact hkv
  have hkc1 : σ1.kheap (specPtr ct) = some (.tcb xct) := by rw [hkh1]; exact hkc
  have hback1 : L.mem s1 (runVcpuA ct) = vc := by
    unfold runVcpuA; rw [htcb1 ct hct 3672#u64 (by decide) (by decide)]; exact rfl
  have hlink1 : L.mem s1 (wa vc 24#u64) = ct := by
    have h := R6_1.runBack ct hct (by rw [hback1]; exact hvc0)
    rwa [hback1] at h
  -- Step A: clear `vc.RUN_CALLER` and `ct.RUN_VCPU`
  have hrc_off : vcpu.RUN_CALLER = 24#u64 := by simp [vcpu.RUN_CALLER]
  rw [hrc_off, lift_okH, bind_ok, L.write_eq, bind_ok, lift_okH, bind_ok, L.write_eq, bind_ok]
  obtain ⟨J3, hHS3, hw3, hSV3, R6_3, hCl3, hvc24_3, hrt_3, hvc0_3, h3664_3, htcb3, hksb3, hcpu3, osk3, fk3⟩ :=
    vcpu_clear_run_pair_coreA J1' hSV1 R6_1 hCl1' hvcV hct hlink1 hback1 hkv1 hkc1
  set s3 := L.wr (L.wr s1 (wa vc 24#u64) 0#u64) (runVcpuA ct) 0#u64
  set σ3 := updKSc (updKSc σ1 (specPtr vc) (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } })))
    (specPtr ct) (.tcb { xct with tcbExt := { xct.tcbExt with tcbRunVcpu := none } })
  have hne_ct_vc : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv] at hkc; cases hkc
  set x3 : Tcb := { xct with tcbExt := { xct.tcbExt with tcbRunVcpu := none } }
  have hkc3 : σ3.kheap (specPtr ct) = some (.tcb x3) := by simp [σ3, x3, updKSc, Function.update]
  -- Step B: 7 TCB user-register writes (BADGE, X2..X5, MSG_INFO, FAULT_IP := NEXT_IP)
  have hmr := msg_reg_0_3_eqH
  have hmi := msginfo_4_eqH
  have hbad_idx : layout.reg.BADGE = regIdxA .x0 := by simp [layout.reg.BADGE, layout.reg.X0, regIdxA]
  have hx2_idx : layout.reg.X2 = regIdxA .x2 := by simp [layout.reg.X2, regIdxA]
  have hx3_idx : layout.reg.X3 = regIdxA .x3 := by simp [layout.reg.X3, regIdxA]
  have hx4_idx : layout.reg.X4 = regIdxA .x4 := by simp [layout.reg.X4, regIdxA]
  have hx5_idx : layout.reg.X5 = regIdxA .x5 := by simp [layout.reg.X5, regIdxA]
  have hmi_idx : layout.reg.MSG_INFO = regIdxA .x1 := by simp [layout.reg.MSG_INFO, layout.reg.X1, regIdxA]
  have hnip_idx : layout.reg.NEXT_IP = regIdxA .nextIP := Endp.regIdxA_nextIP.symm
  have hfip_idx : layout.reg.FAULT_IP = regIdxA .faultIP := by simp [layout.reg.FAULT_IP, regIdxA]
  rw [tcb_set_reg_eqH, bind_ok, hmr.1, bind_ok, tcb_set_reg_eqH, bind_ok,
      hmr.2.1, bind_ok, tcb_set_reg_eqH, bind_ok, hmr.2.2.1, bind_ok, tcb_set_reg_eqH, bind_ok,
      hmr.2.2.2, bind_ok, tcb_set_reg_eqH, bind_ok, hmi.1, bind_ok]
  have hsmi_eq : ∀ s8, msg.set_msg_info st s8 ct ⟨0#u64, 0#u64, 0#u64, 4#u64⟩ =
      ok (L.wr s8 (Endp.regA ct layout.reg.MSG_INFO) 4#u64) := fun s8 => by
    unfold msg.set_msg_info; rw [hmi.2.1, bind_ok, tcb_set_reg_eqH]
  rw [hsmi_eq, bind_ok, tcb_reg_eqH, bind_ok, tcb_set_reg_eqH, bind_ok]
  rw [hbad_idx, hx2_idx, hx3_idx, hx4_idx, hx5_idx, hmi_idx, hnip_idx, hfip_idx]
  obtain ⟨σ10, x10, hsp7r, hkc10, hkh10_ne, hst10_eq, hv10_eq, hb10_eq, hsc10_eq,
    J10, hSAct10, hw10, hSV10, R6_10, hCl10, hms10, hvc10, htcb10, hksb10, hcpu10, osk10, fk10⟩ :=
    vcpu_complete_run_7regs_coreA J3 hSV3 R6_3 hCl3 hct hkc3 hstop w1 w2 w3
  have hw_s_s10 : WritesIn st s _ (VcpuWrNoStA st Z OS s) :=
    ((hw1.trans (hw3.mono (fun _ h => hWrKeep osk1 h))).mono fun _ h => h.elim id id).trans
      (hw10.mono (fun _ h => hWrKeep (hOskT osk1 osk3) h)) |>.mono fun _ h => h.elim id id
  have hsp_pre : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ =
      setThreadState (Z := Unit) (specPtr ct) .running σ10 := by
    unfold fl4CompleteRun
    have hopt : optRefA (L.mem s (runVcpuA ct)) = some (specPtr vc) := by
      change optRefA vc = some (specPtr vc); unfold optRefA; simp [hvc0]
    rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_spec, hopt]
    dsimp only
    rw [nd_bind_oneSc (fl4VcpuFlush_noneA J.curVcpuNone (specPtr vc)),
        nd_bind_oneSc (getVcpu_eqA hkv)]
    trans (((NonDet.when (xv.vcpuExt.runOutMask ≠ 0) do
        let buf ← getCap (Z := Unit) (specPtr ct, tcbCnodeIndex 2)
        match frameRightsDev buf, stateWindow buf xv.vcpuExt.runOffset with
        | some (R, false), some (some frame) =>
          NonDet.when (R = vmReadWrite) (fl4ReadStateToFrame (specPtr vc) frame xv.vcpuExt.runOutMask)
        | _, _ => pure ()) >>= fun _ => do
      fl4VcpuExtUpdate (Z := Unit) (specPtr vc) fun e => { e with runCaller := none }
      setRunVcpu (Z := Unit) (specPtr ct) none
      asUser (Z := Unit) (specPtr ct) (setRegister badge_register 0)
      asUser (Z := Unit) (specPtr ct) do
        setRegister .x2 stopSpec.word
        setRegister .x3 w1.bv
        setRegister .x4 w2.bv
        setRegister .x5 w3.bv
      setMessageInfo (Z := Unit) (specPtr ct) ⟨4, 0, 0, 0⟩
      asUser (Z := Unit) (specPtr ct) do
        let ip ← getRegister nextInstructionRegister
        setRegister faultRegister ip
      setThreadState (Z := Unit) (specPtr ct) .running) σ)
    · rfl
    rw [nd_bind_oneSc hsp_rd]
    have hsp_c1 : fl4VcpuExtUpdate (Z := Unit) (specPtr vc) (fun e => { e with runCaller := none }) σ1 =
        ({((), updKSc σ1 (specPtr vc) (.archObj (.vcpu { xv with vcpuExt := { xv.vcpuExt with runCaller := none } })))}, False) :=
      fl4VcpuExtUpdate_eqA _ hkv1
    rw [nd_bind_oneSc hsp_c1, nd_bind_oneSc (setRunVcpu_eqA none (by rw [updKSc_other _ hne_ct_vc]; exact hkc1))]
    exact hsp7r (fun _ => setThreadState (Z := Unit) (specPtr ct) .running)
  refine hk_cont _ a1 ⟨σ10, x10, hsp_pre, hkc10, by rw [hst10_eq]; show runnable xct.tcbState = true; rw [hct_st_spec]; rfl,
    hv10_eq, hb10_eq, hsc10_eq, ?_, J10, fun hs => hSAct10 ((hSAct1 hs).of_vcpuStepA hHS3), hw_s_s10,
    hSV10, R6_10, hCl10, by rw [hms10]; exact ht1, by rw [hms10]; exact hl1, ?_, ?_, ?_, ?_,
    hksb10.trans (hksb3.trans hksb1), hcpu10.trans (hcpu3.trans hcpu1), hOskT (hOskT osk1 osk3) osk10,
    (fkr.trans fk3).trans fk10⟩
  · intro u hu hne
    have hne1 : specPtr u ≠ specPtr ct := fun e => hne (specPtr_inj e)
    have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
    obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
    have hvH := arm.vh vc hvcV
    have hne2 : specPtr u ≠ specPtr vc := fun e => by
      have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
    rw [hkh10_ne _ hne1]; simp [σ3, updKSc, Function.update, hne1, hne2, hkh1]
  · unfold runVcpuA
    rw [htcb10 ct hct 3672#u64 (by simp) (by simp) (Or.inr (Or.inr (by simp)))]
    exact hrt_3
  · rw [hvc10 vc hvcV 24#u64 (by simp) (by simp)]; exact hvc24_3
  · intro v hv
    have h10 := hvc10 v hv 0#u64 (by simp) (by simp); rw [wa_zeroH] at h10
    rw [h10, hvc0_3 v hv, hvc1 v hv]
  · intro u hu o ho1 ho8 hne1 hne2
    rw [htcb10 u hu o ho1 ho8 hne2, htcb3 u hu o ho1 ho8 hne1, htcb1 u hu o ho1 ho8]

set_option maxHeartbeats 1200000 in
/-- **`vcpu.complete_run` refinement on `JStage3TA`**: flushes VCPU state, optionally reads
registers into the caller's `SLOT_BUFFER` frame, clears `vc.RUN_CALLER` and `ct.RUN_VCPU`,
writes the 7 reply/IP registers, sets `ct` to `TS_RUNNING`, and restores `vspace.set_vm_root`
if `ct = cur_thread`. -/
theorem vcpu_complete_run_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    {ct : U64} (hct : ct ∈ Z.T)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64) :
    vcpu.complete_run st ar s a ct stop w1 w2 w3 ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st { Z with hw := hw' } H OS Bf res.1 σ' ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 (runVcpuA ct) = 0#u64 ∧
        (L.mem s (runVcpuA ct) ≠ 0#u64 → L.mem res.1 (wa (L.mem s (runVcpuA ct)) 24#u64) = 0#u64) ∧
        (∀ v ∈ Z.V, L.mem res.1 v = L.mem s v) ∧
        (∀ u ∈ Z.T, L.mem res.1 (wa u 3664#u64) = L.mem s (wa u 3664#u64)) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ∧
        (∀ u ∈ Z.T, L.mem res.1 (boundA u) = L.mem s (boundA u) ∧ L.mem res.1 (scA u) = L.mem s (scA u)) ∧
        (∀ u ∈ Z.T, u ≠ ct → L.mem res.1 (stA u) = L.mem s (stA u)) ∧
        (∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
          ∃ x', σ'.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            (u ≠ ct → x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu)) ∧
      FrKeepA st OS s σ res.1 σ' ⦄ := by
  unfold vcpu.complete_run
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  have hrun_eq : wa ct 3672#u64 = runVcpuA ct := rfl
  rw [hrv_const, bind_ok, lift_okH, bind_ok, hrun_eq, L.read_eq, bind_ok]
  obtain ⟨xct, hkc, -, hrv_spec⟩ := J.j.2.1.tcb ct hct
  by_cases hvc0 : L.mem s (runVcpuA ct) = 0#u64
  · rw [if_pos hvc0, WP.spec_ok]
    have hsp : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ)}, False) := by
      unfold fl4CompleteRun
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_spec, hvc0]; rfl
    exact ⟨Z.hw, σ, hsp, J, hSV, R6, hCl, rfl, rfl, hvc0, fun h => absurd hvc0 h,
      fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => rfl, fun _ _ x hx => ⟨x, hx, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, FrKeepA.refl⟩
  · rw [if_neg hvc0]
    set vc := L.mem s (runVcpuA ct)
    have hvcV : vc ∈ Z.V := (J.vcRun.run ct hct).resolve_left hvc0
    refine vcpu_complete_run_pre_sts_coreA J.toVcpuCoreA hSV R6 hCl hClFlushState hClFr hP hAK hct hkc hvc0 hstop w1 w2 w3
      (k := fun s10 a1 => do
        let s11 ← sched.set_thread_state st s10 ct sched.TS_RUNNING
        let cur ← sched.cur_thread st s11
        let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ct cur
        if b then vspace.set_vm_root st ar s11 a1 ct else ok (s11, a1)) ?_
    rintro s10 a1 ⟨σ10, x10, hsp_pre, hkc10, hrun10, hv10_eq, hb10_eq, hsc10_eq, hkh10_ne,
      J10_c, hSAct10, -, hSV10, R6_10, hCl10, ht10, hl10, hrt10, hvc24_10, hvc0_10, hTcb10, hksb10, hcpu10, osk10, fk10⟩
    have J10 := J10_c.toTA (hSAct10 J.sact)
    refine WP.spec_bind (set_thread_state_running_stage3TA J10 hSV10 R6_10 hCl10 hct hkc10 hrun10 hrt10) ?_
    rintro s11 ⟨σ11, hsts11, hkh11, J11, hSV11, R6_11, hCl11, hms11, hksb11, hcpu11, osk11, hw11, fk11⟩
    refine WP.spec_mono (vcpu_set_vm_root_if_cur_coreA J11.toVcpuCoreA R6_11 hCl11 hClVm hVR ct) ?_
    rintro ⟨sf, af⟩ ⟨hsf, hw', Jf_c, hClf⟩
    dsimp only at hsf Jf_c hClf; rcases hsf.symm with rfl
    have hsp_full : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ11)}, False) :=
      hsp_pre.trans hsts11
    have hksFit10 : (L.ksb s10).val + 788736 ≤ 2 ^ 64 := J10.ent.ksw
    have hcpu_lt10 : (L.cpu s10).val < 128 := by
      obtain ⟨nn, -, hkn, pcs⟩ := J10.sr.toSchedSRN.csN
      have := (pcs (L.cpu s10)).1 J10.sr.sch.cpuCs; omega
    have hnode10 : (L.nodeAt s10 (L.cpu s10) layout.node.SCHED_ACTION).val =
        (L.ksb s10).val + 223488 + (L.cpu s10).val * 4288 + 16 := by
      have h16 : (layout.node.SCHED_ACTION : U64).val = 16 := by unfold layout.node.SCHED_ACTION; rfl
      have hna := nodeAt_val (J10.sq.nodes _ J10.sr.sch.cpuCs) (by rw [h16]; omega)
      rw [hna, h16]; rfl
    have hVc11 : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s11 (wa v o) = L.mem s10 (wa v o) := by
      intro v hv o ho1 ho8
      obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J10.j7
      have hvH := arm.vh v hv
      have hfv := J10.ent.heap.fits v _ hvH; have hav := J10.ent.heap.align v _ hvH
      simp only [HKind.bits] at hfv hav
      have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine hw11.mem_eq (by show _ % 8 = 0; omega) fun h => ?_
      rcases h with h | h
      · have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
        have hne : v ≠ ct := fun e => by rw [e, htH] at hvH; cases hvH
        have hd := J10.ent.heap.disj v (.other 12) ct .tcb hvH htH hne
        have hft := J10.ent.heap.fits ct .tcb htH; change ct.val + 4096 ≤ 2 ^ 64 at hft
        have hstV : (stA ct).val = ct.val + 3328 := by
          rw [stA_eq, wa_valm]; change (ct.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        change v.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ v.val at hd
        have := congrArg UScalar.val h; rw [ev, hstV] at this; omega
      · have hko := J10.heap_offNodesPA hvH (b := wa v o) (by omega) (by change (wa v o).val < v.val + 4096; omega)
        rw [h] at hko; exact hko ⟨by omega, by omega⟩
    have hTcb11 : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (u ≠ ct ∨ o ≠ 3328#u64) →
        L.mem s11 (wa u o) = L.mem s10 (wa u o) := by
      intro u hu o ho1 ho8 hne
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
      have hfu := J10.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at hfu
      have hft := J10.ent.heap.fits ct .tcb htH; change ct.val + 4096 ≤ 2 ^ 64 at hft
      have ev : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine hw11.mem_eq (field_aligned (J10.sr.core.tcbs u hu) ho1 ho8) fun h => ?_
      rcases h with h | h
      · have hstV : (stA ct).val = ct.val + 3328 := by
          rw [stA_eq, wa_valm]; change (ct.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
        have hev := congrArg UScalar.val h; rw [ev, hstV] at hev
        rcases hne with eut | eo
        · have hd := J10.ent.heap.disj u .tcb ct .tcb huH htH eut
          change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
        · by_cases eut : u = ct
          · subst eut; exact eo (UScalar.eq_of_val_eq (by change o.val = 3328; omega))
          · have hd := J10.ent.heap.disj u .tcb ct .tcb huH htH eut
            change u.val + 4096 ≤ ct.val ∨ ct.val + 4096 ≤ u.val at hd; omega
      · have hko := J10.heap_offNodesPA huH (b := wa u o) (by omega) (by change (wa u o).val < u.val + 4096; omega)
        rw [h] at hko; exact hko ⟨by omega, by omega⟩
    have hOskF : OSKeep st OS s s11 := fun y hy =>
      ⟨(osk11 y hy).1.trans (osk10 y hy).1, (osk11 y hy).2.1.trans (osk10 y hy).2.1,
       (osk11 y hy).2.2.1.trans (osk10 y hy).2.2.1, (osk11 y hy).2.2.2.trans (osk10 y hy).2.2.2⟩
    refine ⟨hw', σ11, hsp_full, Jf_c.toTA J11.sact, hSV11, R6_11.with_hw hw', hClf, by rw [hms11]; exact ht10, by rw [hms11]; exact hl10,
      ?_, ?_, ?_, ?_, hksb11.trans hksb10, hcpu11.trans hcpu10, hOskF, ?_, ?_, ?_, fk10.trans fk11⟩
    · unfold runVcpuA; rw [hTcb11 ct hct 3672#u64 (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this))]; exact hrt10
    · intro _; rw [hVc11 vc hvcV 24#u64 (by simp) (by simp)]; exact hvc24_10
    · intro v hv
      have h0 := hVc11 v hv 0#u64 (by simp) (by simp); rw [wa_zeroH] at h0
      rw [h0, hvc0_10 v hv]
    · intro u hu
      rw [hTcb11 u hu 3664#u64 (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)),
          hTcb10 u hu 3664#u64 (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)) (Or.inr (Or.inr (by simp)))]
    · intro u hu
      refine ⟨?_, ?_⟩
      · unfold boundA
        rw [hTcb11 u hu _ (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)),
            hTcb10 u hu _ (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)) (Or.inr (Or.inr (by simp)))]
      · unfold scA
        rw [hTcb11 u hu _ (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)),
            hTcb10 u hu _ (by simp) (by simp) (Or.inr (fun e => by have := congrArg UScalar.val e; simp at this)) (Or.inr (Or.inr (by simp)))]
    · intro u hu hne
      rw [stA_eq, hTcb11 u hu 3328#u64 (by simp) (by simp) (Or.inl hne),
          hTcb10 u hu 3328#u64 (by simp) (by simp) (Or.inl hne) (Or.inl hne), ← stA_eq]
    · intro u hu y hy
      by_cases eu : u = ct
      · subst eu; rw [hkc] at hy; cases hy
        exact ⟨{ x10 with tcbState := .running }, by rw [hkh11, updKSc_same], hv10_eq, hb10_eq, hsc10_eq, fun h => absurd rfl h⟩
      · have hne1 : specPtr u ≠ specPtr ct := fun e => eu (specPtr_inj e)
        exact ⟨y, by rw [hkh11, updKSc_other _ hne1, hkh10_ne u hu eu]; exact hy, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

set_option maxHeartbeats 1200000 in
/-- **`vcpu.complete_run` refinement on `JStage3A`** (NO `SActA σ` required — non-vacuous when
`curThread` is in `.ext .runningVM`, e.g. VM-exit and `vcpu.run` pre-entry). -/
theorem vcpu_complete_run_stage3A
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    {ct : U64} (hct : ct ∈ Z.T)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64) :
    vcpu.complete_run st ar s a ct stop w1 w2 w3 ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ')}, False) ∧
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) res.1 res.2 σ' m ∧
        (∀ u, σ'.schedulerAction ≠ .switchThread u) ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 (runVcpuA ct) = 0#u64 ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ⦄ := by
  obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
  unfold vcpu.complete_run
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  have hrun_eq : wa ct 3672#u64 = runVcpuA ct := rfl
  rw [hrv_const, bind_ok, lift_okH, bind_ok, hrun_eq, L.read_eq, bind_ok]
  obtain ⟨xct, hkc, -, hrv_spec⟩ := J.j.2.1.tcb ct hct
  by_cases hvc0 : L.mem s (runVcpuA ct) = 0#u64
  · rw [if_pos hvc0, WP.spec_ok]
    have hsp : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ)}, False) := by
      unfold fl4CompleteRun
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_spec, hvc0]; rfl
    exact ⟨Z.hw, σ, hsp, J, hNoSw, hCl, rfl, rfl, hvc0, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [if_neg hvc0]
    refine vcpu_complete_run_pre_sts_coreA (J.toVcpuCoreA hNoSw) J.schedValid (j3aVcpuRec6A J) hCl
      hClFlushState hClFr hP hAK hct hkc hvc0 hstop w1 w2 w3
      (k := fun s10 a1 => do
        let s11 ← sched.set_thread_state st s10 ct sched.TS_RUNNING
        let cur ← sched.cur_thread st s11
        let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ct cur
        if b then vspace.set_vm_root st ar s11 a1 ct else ok (s11, a1)) ?_
    rintro s10 a1 ⟨σ10, x10, hsp_pre, hkc10, hrun10, -, -, -, -,
      J10_c, -, hw10, hSV10, R6_10, hCl10, ht10, hl10, hrt10, -, -, -, hksb10, hcpu10, osk10, -⟩
    obtain ⟨sysl10, symL10⟩ := sysL_symL_of_vcpuWrA J W hNoSw hw10
    have J10 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s10 a1 σ10 m := by
      have hZ : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
      have h := J10_c.toJA_vcpuA J hSV10 R6_10 osk10 sysl10 symL10
      rwa [hZ] at h
    refine WP.spec_bind (set_thread_state_running_stage3A J10 J10_c.noSwitch hCl10 hct hkc10 hrun10 hrt10) ?_
    rintro s11 ⟨σ11, hsts11, -, J11, hNoSw11, hCl11, hms11, hksb11, hcpu11, osk11, hw11⟩
    refine WP.spec_mono (vcpu_set_vm_root_if_cur_coreA (J11.toVcpuCoreA hNoSw11) (j3aVcpuRec6A J11) hCl11 hClVm hVR ct) ?_
    rintro ⟨sf, af⟩ ⟨hsf, hw', Jf_c, hClf⟩
    dsimp only at hsf Jf_c hClf; rcases hsf.symm with rfl
    have hsp_full : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ11)}, False) :=
      hsp_pre.trans hsts11
    have hOskF : OSKeep st OS s s11 := fun y hy =>
      ⟨(osk11 y hy).1.trans (osk10 y hy).1, (osk11 y hy).2.1.trans (osk10 y hy).2.1,
       (osk11 y hy).2.2.1.trans (osk10 y hy).2.2.1, (osk11 y hy).2.2.2.trans (osk10 y hy).2.2.2⟩
    have hrt11 : L.mem s11 (runVcpuA ct) = 0#u64 := by
      have htH : H ct = some .tcb := show ct ∈ H.tcbs by rw [J.tcbs]; exact hct
      have hft := J10.sys.ent.heap.fits ct .tcb htH; change ct.val + 4096 ≤ 2 ^ 64 at hft
      have hrv_val : (runVcpuA ct).val = ct.val + 3672 := by
        unfold runVcpuA; rw [wa_valm]; change (ct.val + 3672) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hst_val : (stA ct).val = ct.val + 3328 := by
        rw [stA_eq, wa_valm]; change (ct.val + 3328) % _ = _; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (runVcpuA ct) := field_aligned (J10.sr.core.tcbs ct hct) (by decide) (by decide)
      rw [hw11.mem_eq hal (fun h => by
        rcases h with h | h
        · have := congrArg UScalar.val h; rw [hrv_val, hst_val] at this; omega
        · have h16 : layout.node.SCHED_ACTION.val = 16 := by unfold layout.node.SCHED_ACTION; rfl
          have hna := nodeAt_val (J10.sq.nodes _ J10.sr.sch.cpuCs) (by rw [h16]; decide)
          unfold LawfulStore.nodeBase at hna
          have hcpu128 : (L.cpu s10).val < 128 := by
            obtain ⟨nn, -, hkn, pcs⟩ := J10.sr.toSchedSRN.csN; have := (pcs _).1 J10.sr.sch.cpuCs; omega
          have hfit := J10.sys.ent.ksw
          have hko := J10.sr.tcb_ks hct; unfold ksSizeA at hko
          have ev := congrArg UScalar.val h; rw [hrv_val, hna, h16] at ev; omega)]
      exact hrt10
    exact ⟨hw', σ11, hsp_full,
      Jf_c.toJA_vcpuA J11 J11.schedValid ((j3aVcpuRec6A J11).with_hw hw') (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) J11.sys.sysl J11.symL,
      hNoSw11, hClf, by rw [hms11]; exact ht10, by rw [hms11]; exact hl10, hrt11,
      hksb11.trans hksb10, hcpu11.trans hcpu10, hOskF⟩

set_option maxHeartbeats 2000000 in
/-- **`vcpu::check` of a `TS_RUNNING_VM` thread with no run link, at the record** (A64 P6 guest-A, A1c): the thread
returns to `Running` past the call (`FAULT_IP := NEXT_IP`, then `set_thread_state … TS_RUNNING`). The register write is
`vcpu_tcb_reg_wr_step_coreA`, the state write `set_thread_state_running_stage3A`.

Named premises: none new (the record, `hNoSw`, the thread's state and an empty run link). -/
theorem vcpu_check_missing_stage3A
    {AR : A → HwRootA → Prop} {nA : U64}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {ct : U64} (hct : ct ∈ Z.T) (hcur : σ.curThread = specPtr ct)
    (hvm : L.mem s (stA ct) = sched.TS_RUNNING_VM)
    (hrv0 : L.mem s (runVcpuA ct) = 0#u64) :
    vcpu.check st ar s a ct ⦃ res =>
      ∃ σ' : Fl4SpecA64.State Unit,
        fl4VcpuCheck (Z := Unit) (specPtr ct) σ = ({((), σ')}, False) ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) res.1 res.2 σ' m ∧
        (∀ u, σ'.schedulerAction ≠ .switchThread u) ∧
        σ'.schedulerAction = σ.schedulerAction ∧ σ'.curThread = σ.curThread ∧
        (∃ x', σ'.kheap (specPtr ct) = some (.tcb x') ∧ x'.tcbState = .running ∧
          ∀ y, σ.kheap (specPtr ct) = some (.tcb y) → x'.tcbSchedContext = y.tcbSchedContext) ⦄ := by
  obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
  obtain ⟨xct, hkc, -, hrv_spec⟩ := J.j.2.1.tcb ct hct
  have hct_st_spec : xct.tcbState = .ext .runningVM := by
    have hcode := (J.ep.at_tcb hct hkc).st
    rw [hvm] at hcode
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at hcode
    cases hs : xct.tcbState with
    | ext e => cases e; rfl
    | _ => rw [hs] at hcode; simp [tsCode] at hcode
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  have hrun_eq : wa ct 3672#u64 = runVcpuA ct := rfl
  have hnip_idx : layout.reg.NEXT_IP = regIdxA .nextIP := Endp.regIdxA_nextIP.symm
  have hfip_idx : layout.reg.FAULT_IP = regIdxA .faultIP := by simp [layout.reg.FAULT_IP, regIdxA]
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s ct), bind_ok]
  rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hvm)]
  rw [hrv_const, bind_ok, lift_okH, bind_ok, hrun_eq, L.read_eq, bind_ok, if_pos hrv0]
  rw [hnip_idx, tcb_reg_eqH, bind_ok, hfip_idx, tcb_set_reg_eqH, bind_ok]
  obtain ⟨σ1, x1, hsp1, hkc1, hne1, hst1, hv1, hb1, hsc1, J1c, hHS1, hw1, hSV1, R6_1, hCl1, hms1, hvc1, htcb1,
      hksb1, hcpu1, osk1, fk1⟩ :=
    vcpu_tcb_reg_wr_step_coreA (Clock := fun _ _ => True) (J.toVcpuCoreA hNoSw) J.schedValid (j3aVcpuRec6A J) trivial
      hct hkc .faultIP (L.mem s (Endp.regA ct (regIdxA .nextIP)))
  obtain ⟨sysl1, symL1⟩ := sysL_symL_of_vcpuWrA J W hNoSw hw1
  have J1 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) (L.wr s (Endp.regA ct (regIdxA .faultIP)) (L.mem s (Endp.regA ct (regIdxA .nextIP)))) a σ1 m := by
    have hZ : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
    have h := J1c.toJA_vcpuA J hSV1 R6_1 osk1 sysl1 symL1
    rwa [hZ] at h
  have hNoSw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => by rw [hHS1.act]; exact hNoSw u
  have hrun1 : runnable x1.tcbState = true := by rw [hst1, hct_st_spec]; rfl
  have hrv0_1 : L.mem (L.wr s (Endp.regA ct (regIdxA .faultIP)) (L.mem s (Endp.regA ct (regIdxA .nextIP))))
      (runVcpuA ct) = 0#u64 :=
    (htcb1 ct hct 3672#u64 (by decide) (by decide) (Or.inr (Or.inr (by decide)))).trans hrv0
  refine WP.spec_bind (set_thread_state_running_stage3A (Clock := fun _ _ => True) J1 hNoSw1 trivial hct hkc1
    hrun1 hrv0_1) ?_
  rintro s2 ⟨σ2, hsts, hkh2, J2, hNoSw2, -, -, -, -, -, -⟩
  have hcur' : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkc
  have hne_idle : σ.curThread ≠ σ.idleThread := fun e => by
    obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
    rw [e, hz] at hcur'
    have hzx := KernelObject.tcb.inj (Option.some.inj hcur')
    rw [hzx, hct_st_spec] at hs
    cases hs
  have hs_sched : specPtr ct = σ1.curThread → σ1.schedulerAction = .resumeCurThread →
      schedulable (specPtr ct) (setObjA σ1 (specPtr ct) (.tcb { x1 with tcbState := .running })) = true := by
    intro _ hres
    have hres0 : σ.schedulerAction = .resumeCurThread := hHS1.act ▸ hres
    obtain ⟨⟨x0, sc, hx0, es, ha⟩, nr⟩ := J.schedValid.act hres0 hne_idle
    rw [hcur'] at hx0
    have hx0e : xct = x0 := KernelObject.tcb.inj (Option.some.inj hx0)
    obtain ⟨y, k, hy, hact⟩ := ha
    have hsc_ne : sc ≠ specPtr ct := fun e => by rw [e, hkc] at hy; cases hy
    have hy1 : σ1.kheap sc = some (.schedContext y k) := by rw [hne1 sc hsc_ne]; exact hy
    refine schedulable_ofA (x := { x1 with tcbState := .running }) (sc := sc) (y := y) (n := k) ?_ rfl ?_ ?_ ?_ ?_
    · simp [setObjA]
    · show x1.tcbSchedContext = some sc
      rw [hsc1, hx0e]; exact es
    · simp only [setObjA, Function.update_of_ne hsc_ne]; exact hy1
    · have h := hact
      simpa [scActive, activeSc] using h
    · change specPtr ct ∉ σ1.releaseQueue
      rw [hHS1.rls]
      have : σ.curThread ∉ σ.releaseQueue := nr
      rwa [hcur] at this
  have hσ2eq : σ2 = setObjA σ1 (specPtr ct) (.tcb { x1 with tcbState := .running }) :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hsts.symm.trans
      (setThreadState_eqA σ1 (specPtr ct) x1 hkc1 .running hs_sched))))
  rw [WP.spec_ok]
  refine ⟨σ2, ?_, J2, hNoSw2, ?_, ?_, ⟨{ x1 with tcbState := .running }, ?_, rfl, fun y hy => ?_⟩⟩
  · -- the spec side
    have hget_ip : (L.mem s (Endp.regA ct (regIdxA .nextIP))).bv = xct.tcbArch.tcbContext.userRegs .nextIP :=
      (J.ep.at_tcb hct hkc).regs .nextIP
    have hf_eq : (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) (archTcbContextGet xct.tcbArch) =
        setRegister .faultIP (L.mem s (Endp.regA ct (regIdxA .nextIP))).bv (archTcbContextGet xct.tcbArch) := by
      rw [nd_bind_oneSc (m := getRegister .nextIP) rfl]; dsimp only [archTcbContextGet]; rw [← hget_ip]
    have hfault_eq : asUser (Z := Unit) (specPtr ct) (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) σ =
        asUser (Z := Unit) (specPtr ct) (setRegister .faultIP (L.mem s (Endp.regA ct (regIdxA .nextIP))).bv) σ := by
      unfold asUser
      have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr ct)) σ = ({(xct, σ)}, False) := by
        simp [NonDet.getsThe, getTcb, readObject, hkc, NonDet.assertOpt]; rfl
      rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet xct.tcbArch) : SMonad Unit UserContext) σ = _ from rfl), hf_eq]
      rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet xct.tcbArch) : SMonad Unit UserContext) σ = _ from rfl)]
    have hasU := hfault_eq.trans hsp1
    unfold fl4VcpuCheck
    rw [nd_bind_oneSc (by unfold getThreadState; exact threadGet_eqSc _ hkc), hct_st_spec]
    unfold NonDet.when; rw [if_pos rfl]
    rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_spec]; unfold optRefA; rw [if_pos hrv0]
    dsimp only
    have hfr : faultRegister = .faultIP := rfl
    have hnr : nextInstructionRegister = .nextIP := rfl
    rw [hnr, hfr, nd_bind_oneSc hasU]
    exact hsts
  · rw [hσ2eq]; exact hHS1.act
  · rw [hσ2eq]; exact hHS1.cur.trans (rfl)
  · rw [hkh2]; exact updKSc_same _ _ _
  · rw [hkc] at hy
    have hyx := KernelObject.tcb.inj (Option.some.inj hy)
    subst hyx
    exact hsc1

/-! ## Section 3: `vcpu.unbind` on `JStage3TA` -/

private theorem spec_bind_prodH {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {P : γ → Prop}
    (hm : m = ok (a, b)) (hf : f a b ⦃ P ⦄) :
    (do let (x, y) ← m; f x y) ⦃ P ⦄ := by
  rw [hm, bind_ok]; exact hf

private theorem vcpu_unbind_phaseA_vm_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z H OS Bf s σ) (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64)
    {xv : Vcpu} (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    {xc : Tcb} (hcT : L.mem s (wa vc 24#u64) ∈ Z.T)
    (hkc : σ.kheap (specPtr (L.mem s (wa vc 24#u64))) = some (.tcb xc))
    (hrc_some : xv.vcpuExt.runCaller = some (specPtr (L.mem s (wa vc 24#u64))))
    (hback : L.mem s (runVcpuA (L.mem s (wa vc 24#u64))) = vc)
    (hvm : L.mem s (stA (L.mem s (wa vc 24#u64))) = sched.TS_RUNNING_VM) :
    vcpu.complete_run st ar s a (L.mem s (wa vc 24#u64)) fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64 ⦃ r1 =>
      ∃ (hw1 : HwRootA) (σ1 : Fl4SpecA64.State Unit),
        fl4VcpuEndRun (Z := Unit) (specPtr vc) σ = ({((), σ1)}, False) ∧
        JStage3TA st AR { Z with hw := hw1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 r1.1 r1.2 σ1 m ∧
        SchedValidA σ1 ∧ VcpuRec6A st { Z with hw := hw1 } H OS Bf r1.1 σ1 ∧ Clock r1.2 σ1.machineState ∧
        σ1.machineState.timeState = σ.machineState.timeState ∧
        σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem r1.1 (wa vc 24#u64) = 0#u64 ∧ L.mem r1.1 vc = L.mem s vc ∧
        L.ksb r1.1 = L.ksb s ∧ L.cpu r1.1 = L.cpu s ∧ OSKeep st OS s r1.1 ∧
        (∀ u ∈ Z.T, L.mem r1.1 (boundA u) = L.mem s (boundA u) ∧ L.mem r1.1 (scA u) = L.mem s (scA u)) ∧
        (∀ u ∈ Z.T, u ≠ L.mem s (wa vc 24#u64) → L.mem r1.1 (stA u) = L.mem s (stA u) ∧ L.mem r1.1 (runVcpuA u) = L.mem s (runVcpuA u)) ∧
        (∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
          ∃ x', σ1.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            (u ≠ L.mem s (wa vc 24#u64) → x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu)) ∧
      FrKeepA st OS s σ r1.1 σ1 ⦄ := by
  have hvm_spec : xc.tcbState = .ext .runningVM := by
    have hcode := (J.ep.at_tcb hcT hkc).st; rw [hvm] at hcode
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at hcode
    cases hs : xc.tcbState with
    | ext e => cases e; rfl
    | _ => rw [hs] at hcode; simp [tsCode] at hcode
  have hint : (fl4_abi.consts.vcpu_run_stop.INTERRUPT : U64).bv = RunStop.interrupt.word := by
    unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl
  refine WP.spec_mono (vcpu_complete_run_stage3TA J hSV R6 hCl hClVm hClFlushState hClFr hP hAK hVR hcT hint 0#u64 0#u64 0#u64) ?_
  rintro r1 ⟨hw1, σ1, hsp_cr, J1, hSV1, R6_1, hCl1, ht1, hl1, -, hvc24_1, hvc0_1, -, hksb1, hcpu1, osk1, hbs1, hst1, hkh1, fk⟩
  have hvc_ne0 : L.mem s (runVcpuA (L.mem s (wa vc 24#u64))) ≠ 0#u64 := by rw [hback]; exact hvc_nz
  refine ⟨hw1, σ1, (fl4VcpuEndRun_runningVmA hkv hkc hrc_some hvm_spec).trans hsp_cr,
    J1, hSV1, R6_1, hCl1, ht1, hl1, by rw [← hback]; exact hvc24_1 hvc_ne0, hvc0_1 vc hvc,
    hksb1, hcpu1, osk1, hbs1, fun u hu hne => ⟨hst1 u hu hne, ?_⟩, hkh1, fk⟩
  obtain ⟨x0, hku0, -, hrv0⟩ := J.j.2.1.tcb u hu
  obtain ⟨x1, hku1, -, hrv1⟩ := J1.j.2.1.tcb u hu
  obtain ⟨x1', hku1', -, -, -, hne_sp⟩ := hkh1 u hu x0 hku0
  rw [hku1'] at hku1; cases hku1
  have hrv_eq : x1.tcbExt.tcbRunVcpu = x0.tcbExt.tcbRunVcpu := (hne_sp hne).2
  rw [hrv0, hrv1] at hrv_eq
  unfold optRefA at hrv_eq
  by_cases h10 : L.mem r1.1 (runVcpuA u) = 0#u64
  · by_cases h00 : L.mem s (runVcpuA u) = 0#u64
    · rw [h10, h00]
    · simp [h10, h00] at hrv_eq
  · by_cases h00 : L.mem s (runVcpuA u) = 0#u64
    · simp [h10, h00] at hrv_eq
    · simp [h10, h00] at hrv_eq; exact specPtr_inj hrv_eq

private theorem vcpu_unbind_phaseA_stale_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ) (R6 : VcpuRec6A st Z H OS Bf s σ) (hCl : Clock a σ.machineState)
    {vc : U64} (hvc : vc ∈ Z.V)
    {xv : Vcpu} (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    {xc : Tcb} (hcT : L.mem s (wa vc 24#u64) ∈ Z.T)
    (hkc : σ.kheap (specPtr (L.mem s (wa vc 24#u64))) = some (.tcb xc))
    (hrc_some : xv.vcpuExt.runCaller = some (specPtr (L.mem s (wa vc 24#u64))))
    (hback : L.mem s (runVcpuA (L.mem s (wa vc 24#u64))) = vc)
    (hvm : L.mem s (stA (L.mem s (wa vc 24#u64))) ≠ sched.TS_RUNNING_VM) :
    (do
      let i2 ← lift (wa vc 24#u64)
      let s3 ← st.write s i2 0#u64
      let i3 ← layout.tcb.RUN_VCPU
      let i4 ← lift (wa (L.mem s (wa vc 24#u64)) i3)
      let s4 ← st.write s3 i4 0#u64
      ok (s4, a)) ⦃ r1 =>
      ∃ (hw1 : HwRootA) (σ1 : Fl4SpecA64.State Unit),
        fl4VcpuEndRun (Z := Unit) (specPtr vc) σ = ({((), σ1)}, False) ∧
        JStage3TA st AR { Z with hw := hw1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 r1.1 r1.2 σ1 m ∧
        SchedValidA σ1 ∧ VcpuRec6A st { Z with hw := hw1 } H OS Bf r1.1 σ1 ∧ Clock r1.2 σ1.machineState ∧
        σ1.machineState.timeState = σ.machineState.timeState ∧
        σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem r1.1 (wa vc 24#u64) = 0#u64 ∧ L.mem r1.1 vc = L.mem s vc ∧
        L.ksb r1.1 = L.ksb s ∧ L.cpu r1.1 = L.cpu s ∧ OSKeep st OS s r1.1 ∧
        (∀ u ∈ Z.T, L.mem r1.1 (boundA u) = L.mem s (boundA u) ∧ L.mem r1.1 (scA u) = L.mem s (scA u)) ∧
        (∀ u ∈ Z.T, u ≠ L.mem s (wa vc 24#u64) → L.mem r1.1 (stA u) = L.mem s (stA u) ∧ L.mem r1.1 (runVcpuA u) = L.mem s (runVcpuA u)) ∧
        (∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
          ∃ x', σ1.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            (u ≠ L.mem s (wa vc 24#u64) → x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu)) ∧
      FrKeepA st OS s σ r1.1 σ1 ⦄ := by
  have hnvm_spec : xc.tcbState ≠ .ext .runningVM := fun e => by
    have hcode := (J.ep.at_tcb hcT hkc).st; rw [e] at hcode
    have h8 : sched.TS_RUNNING_VM.val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    exact hvm (UScalar.eq_of_val_eq (by rw [h8, hcode]; rfl))
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec
  have hrun_eq : wa (L.mem s (wa vc 24#u64)) 3672#u64 = runVcpuA (L.mem s (wa vc 24#u64)) := rfl
  rw [lift_okH, bind_ok, L.write_eq, bind_ok, hrv_const, bind_ok, lift_okH, bind_ok, hrun_eq, L.write_eq, bind_ok, WP.spec_ok]
  obtain ⟨J1, hHS1, -, hSV1, R6_1, hCl1, hvc24_1, -, hvc0_1, -, htcb1, hksb1, hcpu1, osk1, fk⟩ :=
    vcpu_clear_run_pair_coreA J.toVcpuCoreA hSV R6 hCl hvc hcT rfl hback hkv hkc
  refine ⟨Z.hw, _, fl4VcpuEndRun_staleA hkv hkc hrc_some hnvm_spec, J1.toTA (J.sact.of_vcpuStepA hHS1), hSV1, R6_1, hCl1,
    rfl, rfl, hvc24_1, hvc0_1 vc hvc, hksb1, hcpu1, osk1, ?_, ?_, ?_, fk⟩
  · intro u hu
    refine ⟨?_, ?_⟩
    · unfold boundA
      exact htcb1 u hu 3368#u64 (by change (3368 : Nat) < 4096; omega) (by change (3368 : Nat) % 8 = 0; omega)
        (Or.inr (fun e => by have h0 : (3368 : Nat) = 3672 := congrArg UScalar.val e; omega))
    · unfold scA
      exact htcb1 u hu 3464#u64 (by change (3464 : Nat) < 4096; omega) (by change (3464 : Nat) % 8 = 0; omega)
        (Or.inr (fun e => by have h0 : (3464 : Nat) = 3672 := congrArg UScalar.val e; omega))
  · intro u hu hne
    exact ⟨by rw [stA_eq, htcb1 u hu 3328#u64 (by change (3328 : Nat) < 4096; omega) (by change (3328 : Nat) % 8 = 0; omega) (Or.inl hne), ← stA_eq],
           by unfold runVcpuA; exact htcb1 u hu 3672#u64 (by change (3672 : Nat) < 4096; omega) (by change (3672 : Nat) % 8 = 0; omega) (Or.inl hne)⟩
  · intro u hu y hy
    by_cases eu : u = L.mem s (wa vc 24#u64)
    · rw [eu] at hy ⊢; rw [hkc] at hy; cases hy
      exact ⟨{ xc with tcbExt := { xc.tcbExt with tcbRunVcpu := none } }, updKSc_same _ _ _, rfl, rfl, rfl, fun h => absurd rfl h⟩
    · have hne1 : specPtr u ≠ specPtr (L.mem s (wa vc 24#u64)) := fun e => eu (specPtr_inj e)
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
      have hvH := arm.vh vc hvc
      have hne2 : specPtr u ≠ specPtr vc := fun e => by
        have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
      exact ⟨y, (updKSc_other _ hne1).trans ((updKSc_other _ hne2).trans hy), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem vcpu_unbind_phaseA_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) :
    (if L.mem s (wa vc 24#u64) != 0#u64 then do
        let (s2, a2) ← smp.remote_tcb_stall st ar s a (L.mem s (wa vc 24#u64))
        let i1 ← obj.Tcb.state st (L.mem s (wa vc 24#u64)) s2
        if i1 = sched.TS_RUNNING_VM then
          vcpu.complete_run st ar s2 a2 (L.mem s (wa vc 24#u64)) fl4_abi.consts.vcpu_run_stop.INTERRUPT 0#u64 0#u64 0#u64
        else
          let i2 ← lift (wa vc 24#u64)
          let s3 ← st.write s2 i2 0#u64
          let i3 ← layout.tcb.RUN_VCPU
          let i4 ← lift (wa (L.mem s (wa vc 24#u64)) i3)
          let s4 ← st.write s3 i4 0#u64
          ok (s4, a2)
      else ok (s, a)) ⦃ r1 =>
      ∃ (hw1 : HwRootA) (σ1 : Fl4SpecA64.State Unit),
        fl4VcpuEndRun (Z := Unit) (specPtr vc) σ = ({((), σ1)}, False) ∧
        JStage3TA st AR { Z with hw := hw1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 r1.1 r1.2 σ1 m ∧
        SchedValidA σ1 ∧
        VcpuRec6A st { Z with hw := hw1 } H OS Bf r1.1 σ1 ∧
        Clock r1.2 σ1.machineState ∧
        σ1.machineState.timeState = σ.machineState.timeState ∧
        σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem r1.1 (wa vc 24#u64) = 0#u64 ∧
        L.mem r1.1 vc = L.mem s vc ∧
        L.ksb r1.1 = L.ksb s ∧ L.cpu r1.1 = L.cpu s ∧
        OSKeep st OS s r1.1 ∧
        (∀ u ∈ Z.T, L.mem r1.1 (boundA u) = L.mem s (boundA u) ∧ L.mem r1.1 (scA u) = L.mem s (scA u)) ∧
        (∀ u ∈ Z.T, u ≠ L.mem s (wa vc 24#u64) → L.mem r1.1 (stA u) = L.mem s (stA u) ∧ L.mem r1.1 (runVcpuA u) = L.mem s (runVcpuA u)) ∧
        (∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
          ∃ x', σ1.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            (u ≠ L.mem s (wa vc 24#u64) → x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu)) ∧
      FrKeepA st OS s σ r1.1 σ1 ⦄ := by
  set caller_ptr := L.mem s (wa vc 24#u64)
  obtain ⟨xv, hkv, hvt_spec, hrc_spec⟩ := J.j.2.1.obj vc hvc
  by_cases hc0 : caller_ptr = 0#u64
  · have hbn : (caller_ptr != 0#u64) = false := bne_eq_false_iff_eq.mpr hc0
    rw [hbn, if_neg Bool.false_ne_true, WP.spec_ok]
    have hrc_none : xv.vcpuExt.runCaller = none := by rw [hrc_spec]; change optRefA caller_ptr = none; unfold optRefA; simp [hc0]
    exact ⟨Z.hw, σ, fl4VcpuEndRun_noneA hkv hrc_none, J, hSV, R6, hCl, rfl, rfl, hc0, rfl,
      rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ x hx => ⟨x, hx, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, FrKeepA.refl⟩
  · have hbn : (caller_ptr != 0#u64) = true := bne_iff_ne.mpr hc0
    rw [if_pos hbn]
    have hcT : caller_ptr ∈ Z.T := (J.vcRun.vcpu vc hvc).resolve_left hc0
    have hback : L.mem s (runVcpuA caller_ptr) = vc := R6.vcSym2 vc hvc hc0
    obtain ⟨xc, hkc, -, -⟩ := J.j.2.1.tcb caller_ptr hcT
    have hrc_some : xv.vcpuExt.runCaller = some (specPtr caller_ptr) := by
      rw [hrc_spec]; change optRefA caller_ptr = some (specPtr caller_ptr); unfold optRefA; simp [hc0]
    refine spec_bind_prodH (remote_tcb_stall_singleA J hCs h1 hcT) ?_
    have hst_read : obj.Tcb.state st caller_ptr s = ok (L.mem s (stA caller_ptr)) := by
      unfold obj.Tcb.state stA
      rw [lift_okH, bind_ok, L.read_eq]
    rw [hst_read, bind_ok]
    by_cases hvm : L.mem s (stA caller_ptr) = sched.TS_RUNNING_VM
    · rw [if_pos hvm]
      exact vcpu_unbind_phaseA_vm_stage3TA J hSV R6 hCl hClVm hClFlushState hClFr hP hAK hVR hvc hvc_nz hkv hcT hkc hrc_some hback hvm
    · rw [if_neg hvm]
      exact vcpu_unbind_phaseA_stale_stage3TA J hSV R6 hCl hvc hkv hcT hkc hrc_some hback hvm

private theorem vcpu_unbind_phaseB_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s1 : S} {a1 : A} {σ1 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J1 : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a1 σ1 m)
    (hSV1 : SchedValidA σ1)
    (R6_1 : VcpuRec6A st Z H OS Bf s1 σ1)
    (hCl1 : Clock a1 σ1.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlush : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
    (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) :
    (do
      let i1 ← lift (wa vc vcpu.TCB)
      let t_ptr ← st.read s1 i1
      if t_ptr = 0#u64 then ok (s1, a1)
      else do
        let (s2, a2) ← smp.remote_tcb_stall st ar s1 a1 t_ptr
        let a3 ← ar.vcpu_flush a2 vc
        let i2 ← lift (wa vc vcpu.TCB)
        let s3 ← st.write s2 i2 0#u64
        let i3 ← lift (wa vc vcpu.OWNER_CPU)
        let s4 ← st.write s3 i3 0#u64
        let s5 ← vcpu.set_bound st s4 t_ptr 0#u64
        let spsr ← obj.Tcb.reg st t_ptr s5 layout.reg.SPSR_EL1
        let spsr1 ← regs.sanitise layout.reg.SPSR_EL1 spsr
        let s6 ← obj.Tcb.set_reg st t_ptr s5 layout.reg.SPSR_EL1 spsr1
        let cur ← sched.cur_thread st s6
        let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t_ptr cur
        if b then vspace.set_vm_root st ar s6 a3 t_ptr else ok (s6, a3)) ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        (do
          let v ← getVcpu (Z := Unit) (specPtr vc)
          match v.vcpuTcb with
          | some t => dissociateVcpuTcb (specPtr vc) t
          | none => pure ()) σ1 = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st { Z with hw := hw' } H OS Bf res.1 σ' ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ1.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ1.machineState.lastMachineTime ∧
        L.mem res.1 vc = 0#u64 ∧
        L.mem res.1 (wa vc 24#u64) = L.mem s1 (wa vc 24#u64) ∧
        (L.mem s1 vc ≠ 0#u64 → L.mem res.1 (wa (L.mem s1 vc) 3664#u64) = 0#u64) ∧
        L.ksb res.1 = L.ksb s1 ∧ L.cpu res.1 = L.cpu s1 ∧
        OSKeep st OS s1 res.1 ∧
        (∀ u ∈ Z.T, L.mem res.1 (boundA u) = L.mem s1 (boundA u) ∧ L.mem res.1 (scA u) = L.mem s1 (scA u)) ∧
        (∀ u ∈ Z.T, L.mem res.1 (stA u) = L.mem s1 (stA u) ∧ L.mem res.1 (runVcpuA u) = L.mem s1 (runVcpuA u)) ∧
        (∀ u ∈ Z.T, ∀ x1, σ1.kheap (specPtr u) = some (.tcb x1) →
          ∃ x', σ'.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbBoundNotification = x1.tcbBoundNotification ∧
            x'.tcbSchedContext = x1.tcbSchedContext ∧
            x'.tcbState = x1.tcbState ∧
            x'.tcbExt.tcbRunVcpu = x1.tcbExt.tcbRunVcpu ∧
            (u = L.mem s1 vc → x'.tcbArch.tcbVcpu = none)) ∧
      FrKeepA st OS s1 σ1 res.1 σ' ⦄ := by
  have htcb_off : vcpu.TCB = 0#u64 := by simp [vcpu.TCB]
  rw [htcb_off, lift_okH, bind_ok, wa_zeroH, L.read_eq, bind_ok]
  set t_ptr := L.mem s1 vc
  obtain ⟨xv1, hkv1, hvt1_spec, -⟩ := J1.j.2.1.obj vc hvc
  by_cases ht0 : t_ptr = 0#u64
  · rw [if_pos ht0, WP.spec_ok]
    have hvt_none : xv1.vcpuTcb = none := by rw [hvt1_spec]; change optRefA t_ptr = none; unfold optRefA; simp [ht0]
    refine ⟨Z.hw, σ1, by rw [nd_bind_oneSc (getVcpu_eqA hkv1), hvt_none]; rfl,
      J1, hSV1, R6_1, hCl1, rfl, rfl, ht0, rfl,
      fun h => absurd ht0 h, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun u hu x1 hx1 => ?_, FrKeepA.refl⟩
    refine ⟨x1, hx1, rfl, rfl, rfl, rfl, fun eu => ?_⟩
    exfalso; have hu0 : u ≠ 0#u64 := fun e => (J1.sr.core.tcbs u hu).ne0 (by rw [e]; rfl)
    exact hu0 (eu.trans ht0)
  · rw [if_neg ht0]
    have htT : t_ptr ∈ Z.T := (J1.vcRun.vtcb vc hvc).resolve_left ht0
    have hback1 : L.mem s1 (wa t_ptr 3664#u64) = vc := R6_1.vcBack vc hvc ht0
    obtain ⟨xt1, hkt1, -, -⟩ := J1.j.2.1.tcb t_ptr htT
    have hvt_some : xv1.vcpuTcb = some (specPtr t_ptr) := by
      rw [hvt1_spec]; change optRefA t_ptr = some (specPtr t_ptr); unfold optRefA; simp [ht0]
    rw [remote_tcb_stall_singleA J1 hCs h1 htT, bind_ok]
    refine WP.spec_bind (WP.spec_and (hAK.vcpu_flush a1 Z.hw vc J1.j.1.ar) (hClFlush a1 σ1.machineState vc hCl1)) ?_
    rintro a3 ⟨har3, hCl3⟩
    have J1' : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a3 σ1 m :=
      JStage3TA.of_vcpuStepA J1 R6_1 (WritesIn.refl s1 _) (VcpuSpecStepA.refl H σ1) har3
        (fun _ _ => rfl) J1.j.2.1 J1.vcRun J1.runVcpu J1.ep.tcb J1.ep.buf
        J1.deadExt.vcpu J1.deadExt.tvcpu J1.deadExt.vcDeadRun J1.zombieNoVcpu
    have hown_off : vcpu.OWNER_CPU = 8#u64 := by simp [vcpu.OWNER_CPU]
    have hset_bound : ∀ s4, vcpu.set_bound st s4 t_ptr 0#u64 = ok (L.wr s4 (wa t_ptr 3664#u64) 0#u64) := fun s4 => by
      unfold vcpu.set_bound
      have hv_off : layout.tcb.VCPU = ok 3664#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec
      rw [hv_off, bind_ok, lift_okH, bind_ok, L.write_eq]
    have hspsr_idx : layout.reg.SPSR_EL1 = regIdxA .spsrEl1 := by simp [layout.reg.SPSR_EL1, regIdxA]
    rw [bind_ok, L.write_eq, bind_ok,
        hown_off, lift_okH, bind_ok, L.write_eq, bind_ok,
        hset_bound, bind_ok, tcb_reg_eqH, bind_ok, regs_sanitise_spsr_eqH, bind_ok,
        tcb_set_reg_eqH, bind_ok]
    rw [hspsr_idx]
    obtain ⟨hspB, J6, hSV6, R6_6, hCl6, hvc0_6, ht3664_6, hvc24_6, htcb6, hksb6, hcpu6, osk6, fk⟩ :=
      vcpu_dissoc_bind_stage3TA J1' hSV1 R6_1 hCl3 hvc hvc_nz htT rfl hback1 hkv1 hkt1
    refine WP.spec_mono (vcpu_set_vm_root_if_cur_coreA J6.toVcpuCoreA R6_6 hCl6 hClVm hVR t_ptr) ?_
    rintro ⟨sf, af⟩ ⟨hsf, hw', Jf, hClf⟩
    dsimp only at hsf Jf hClf; rcases hsf with rfl
    set σ' := updKSc (updKSc σ1 (specPtr t_ptr) (.tcb (dissociateTcbA xt1))) (specPtr vc)
      (.archObj (.vcpu { xv1 with vcpuTcb := none }))
    refine ⟨hw', σ', by rw [nd_bind_oneSc (getVcpu_eqA hkv1), hvt_some]; exact hspB,
      Jf.toTA J6.sact, hSV6, R6_6.with_hw hw', hClf, rfl, rfl, hvc0_6, hvc24_6,
      fun _ => ht3664_6, hksb6, hcpu6, osk6, ?_, ?_, ?_, fk⟩
    · intro u hu
      exact ⟨by unfold boundA; exact htcb6 u hu _ (by simp) (by simp) (Or.inr ⟨fun e => by have := congrArg UScalar.val e; simp at this, Or.inr (by simp)⟩),
             by unfold scA; exact htcb6 u hu _ (by simp) (by simp) (Or.inr ⟨fun e => by have := congrArg UScalar.val e; simp at this, Or.inr (by simp)⟩)⟩
    · intro u hu
      exact ⟨by rw [stA_eq, htcb6 u hu 3328#u64 (by simp) (by simp) (Or.inr ⟨fun e => by have := congrArg UScalar.val e; simp at this, Or.inr (by simp)⟩), ← stA_eq],
             by unfold runVcpuA; exact htcb6 u hu 3672#u64 (by simp) (by simp) (Or.inr ⟨fun e => by have := congrArg UScalar.val e; simp at this, Or.inr (by simp)⟩)⟩
    · intro u hu x1 hx1
      have hne_vc : specPtr u ≠ specPtr vc := fun e => by
        have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J1.tcbs]; exact hu
        obtain ⟨_, _, -, arm, -, -, -, -, -, -, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J1.j7
        have hvH := arm.vh vc hvc
        have : u = vc := specPtr_inj e; rw [this, hvH] at huH; cases huH
      by_cases eu : u = t_ptr
      · subst eu; rw [hkt1] at hx1; cases hx1
        exact ⟨dissociateTcbA xt1, by simp [σ', updKSc, Function.update, hne_vc], rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · have hne_t : specPtr u ≠ specPtr t_ptr := fun e => eu (specPtr_inj e)
        exact ⟨x1, by simp [σ', updKSc, Function.update, hne_vc, hne_t, hx1], rfl, rfl, rfl, rfl, fun eq => absurd eq eu⟩

/-- **`vcpu.unbind` refinement on `JStage3TA`**: ends any active run on `vc` (`fl4VcpuEndRun`),
then dissociates any bound TCB (`dissociateVcpuTcb`), unconditionally clearing both `vc + 0`
(`TCB`) and `vc + 24` (`RUN_CALLER`). -/
theorem vcpu_unbind_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlush : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) :
    vcpu.unbind st ar s a vc ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4VcpuUnbind (specPtr vc) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st { Z with hw := hw' } H OS Bf res.1 σ' ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 vc = 0#u64 ∧
        L.mem res.1 (wa vc 24#u64) = 0#u64 ∧
        (L.mem s vc ≠ 0#u64 → L.mem res.1 (wa (L.mem s vc) 3664#u64) = 0#u64) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ∧
        (∀ u ∈ Z.T, L.mem res.1 (boundA u) = L.mem s (boundA u) ∧ L.mem res.1 (scA u) = L.mem s (scA u)) ∧
        (∀ u ∈ Z.T, u ≠ L.mem s (wa vc 24#u64) → L.mem res.1 (stA u) = L.mem s (stA u) ∧ L.mem res.1 (runVcpuA u) = L.mem s (runVcpuA u)) ∧
        (∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
          ∃ x', σ'.kheap (specPtr u) = some (.tcb x') ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            (u ≠ L.mem s (wa vc 24#u64) → x'.tcbState = x.tcbState ∧ x'.tcbExt.tcbRunVcpu = x.tcbExt.tcbRunVcpu) ∧
            (u = L.mem s vc → x'.tcbArch.tcbVcpu = none)) ∧
      FrKeepA st OS s σ res.1 σ' ⦄ := by
  unfold vcpu.unbind
  have hrc_off : vcpu.RUN_CALLER = 24#u64 := by simp [vcpu.RUN_CALLER]
  rw [hrc_off, lift_okH, bind_ok, L.read_eq, bind_ok]
  refine WP.spec_bind (vcpu_unbind_phaseA_stage3TA J hSV R6 hCl hClVm hClFlushState hClFr hP hAK hVR hCs h1 hvc hvc_nz) ?_
  rintro ⟨s1, a1⟩ ⟨hw1, σ1, hspA, J1, hSV1, R6_1, hCl1, ht1, hl1, hvc24_1, hvc0_1, hksb1, hcpu1, osk1, hbs1, hst1, hkh1, fk1⟩
  dsimp only at J1 hSV1 R6_1 hCl1 ht1 hl1 hvc24_1 hvc0_1 hksb1 hcpu1 osk1 hbs1 hst1 hkh1 ⊢
  refine WP.spec_mono (vcpu_unbind_phaseB_stage3TA J1 hSV1 R6_1 hCl1 hClVm hClFlush hAK hVR hCs h1 hvc hvc_nz) ?_
  rintro ⟨sf, af⟩ ⟨hw', σ', hspB, Jf, hSVf, R6_f, hClf, htf, hlf, hvc0_f, hvc24_f, ht3664_f, hksbf, hcpuf, oskf, hbsf, hstf, hkhf, fk2⟩
  dsimp only at Jf hSVf R6_f hClf htf hlf hvc0_f hvc24_f ht3664_f hksbf hcpuf oskf hbsf hstf hkhf ⊢
  refine ⟨hw', σ', by unfold fl4VcpuUnbind; rw [nd_bind_oneSc hspA]; exact hspB,
    Jf, hSVf, R6_f, hClf, htf.trans ht1, hlf.trans hl1, hvc0_f, hvc24_f.trans hvc24_1,
    fun h => by rw [← hvc0_1]; exact ht3664_f (by rw [hvc0_1]; exact h),
    hksbf.trans hksb1, hcpuf.trans hcpu1,
    fun y hy => ⟨(oskf y hy).1.trans (osk1 y hy).1, (oskf y hy).2.1.trans (osk1 y hy).2.1,
      (oskf y hy).2.2.1.trans (osk1 y hy).2.2.1, (oskf y hy).2.2.2.trans (osk1 y hy).2.2.2⟩,
    fun u hu => ⟨(hbsf u hu).1.trans (hbs1 u hu).1, (hbsf u hu).2.trans (hbs1 u hu).2⟩,
    fun u hu hne => ⟨(hstf u hu).1.trans (hst1 u hu hne).1, (hstf u hu).2.trans (hst1 u hu hne).2⟩,
    fun u hu x hx => ?_, fk1.trans fk2⟩
  obtain ⟨x1, hx1, -, hb1, hsc1, hne1⟩ := hkh1 u hu x hx
  obtain ⟨x', hx', hbf, hscf, hstf_sp, hrvf_sp, htvf_sp⟩ := hkhf u hu x1 hx1
  exact ⟨x', hx', hbf.trans hb1, hscf.trans hsc1,
    fun hne => ⟨hstf_sp.trans (hne1 hne).1, hrvf_sp.trans (hne1 hne).2⟩,
    fun eu => htvf_sp (eu.trans hvc0_1.symm)⟩

/-! ## Section 4: `vcpu.finalise` on `JStage3TA` -/

/-- **`vcpu.finalise` refinement on `JStage3TA`**: calls `vcpu.unbind` followed by `ar.vcpu_flush`,
matching `fl4VcpuUnbind` and unconditionally clearing both `vc + 0` (`TCB`) and `vc + 24` (`RUN_CALLER`)
as required by `RvVcA`. -/
theorem vcpu_finalise_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z H OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlush : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {vc : U64} (hvc : vc ∈ Z.V) (hvc_nz : vc ≠ 0#u64) :
    vcpu.finalise st ar s a vc ⦃ res =>
      ∃ (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        fl4VcpuUnbind (specPtr vc) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st { Z with hw := hw' } H OS Bf res.1 σ' ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 vc = 0#u64 ∧
        L.mem res.1 (wa vc 24#u64) = 0#u64 ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ∧
      FrKeepA st OS s σ res.1 σ' ⦄ := by
  unfold vcpu.finalise
  refine WP.spec_bind (vcpu_unbind_stage3TA J hSV R6 hCl hClVm hClFlush hClFlushState hClFr hP hAK hVR hCs h1 hvc hvc_nz) ?_
  rintro ⟨s1, a1⟩ ⟨hw1, σ1, hsp, J1, hSV1, R6_1, hCl1, ht1, hl1, hvc0, hvc24, -, hksb1, hcpu1, osk1, -, -, -, fk⟩
  dsimp only at J1 hSV1 R6_1 hCl1 ht1 hl1 hvc0 hvc24 hksb1 hcpu1 osk1 ⊢
  refine WP.spec_bind (WP.spec_and (hAK.vcpu_flush a1 hw1 vc J1.j.1.ar) (hClFlush a1 σ1.machineState vc hCl1)) ?_
  rintro a2 ⟨har2, hCl2⟩
  rw [WP.spec_ok]
  have J2 : JStage3TA st AR { Z with hw := hw1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s1 a2 σ1 m :=
    JStage3TA.of_vcpuStepA J1 R6_1 (WritesIn.refl s1 _) (VcpuSpecStepA.refl H σ1) har2
      (fun _ _ => rfl) J1.j.2.1 J1.vcRun J1.runVcpu J1.ep.tcb J1.ep.buf
      J1.deadExt.vcpu J1.deadExt.tvcpu J1.deadExt.vcDeadRun J1.zombieNoVcpu
  exact ⟨hw1, σ1, hsp, J2, hSV1, R6_1, hCl2, ht1, hl1, hvc0, hvc24, hksb1, hcpu1, osk1, fk⟩

/-! ## Section 5: `vcpu.detach` on `JStage3TA` (`DelS4A.detach` plus `FrKeepA`) -/

/-- `JStage3TA`-level effect of `vcpu.detach` for the TCB finaliser (`par/a64-delhooks`).
Clears `t`'s VCPU binding (`t + 3664`), `t`'s `RUN_VCPU` (`t + 3672`), and (when `t` was bound
to `v₀ ≠ 0`) `v₀`'s `TCB` (`v₀ + 0`) and `RUN_CALLER` (`v₀ + 24`); preserves `JStage3TA`,
`SchedValidA` (F8), `VcSym1A`/`VcSym2A`, `vcBack`/`runBack`, `VcpuStateSnapA`, `UserFrSpecA`,
`OSKeep st OS s res.1`, `Clock` (`DelPpTimeA`), spec time fields (`timeState`/`lastMachineTime`),
and all non-VCPU/non-runner-wake TCB fields of `t`.

Both internal `smp.remote_tcb_stall` calls are discharged from `[S] numNodes = 1` + `[P] hCs`. -/
theorem vcpu_detach_stage3GA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (hSnap : VcpuStateSnapA Z.V (L.mem s) σ)
    (hVcSym1 : VcSym1A st Z.T s) (hVcSym2 : VcSym2A st Z.V s)
    (hVcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v)
    (hRunBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA t)) 24#u64) = t)
    (hVcOS : ∀ b, VcW Z.V b → ¬ InOS OS b)
    (hFrOff : FrOff st Z.Cs OS (L.ksb s) s)
    (hUserFr : UserFrSpecA st H OS s σ) (hFrTh : FrThA st Z.th OS s)
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (hCl : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlush : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T) :
    vcpu.detach st ar s a t ⦃ res =>
      ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
        JStage3TA st AR { Z with Q := Q', R := R', hw := hw' } H OS U Ac Pp Tb Lv ia ie
          N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcpuStateSnapA Z.V (L.mem res.1) σ' ∧
        VcSym1A st Z.T res.1 ∧ VcSym2A st Z.V res.1 ∧
        (∀ v ∈ Z.V, L.mem res.1 v ≠ 0#u64 → L.mem res.1 (wa (L.mem res.1 v) 3664#u64) = v) ∧
        (∀ u ∈ Z.T, L.mem res.1 (runVcpuA u) ≠ 0#u64 → L.mem res.1 (wa (L.mem res.1 (runVcpuA u)) 24#u64) = u) ∧
        UserFrSpecA st H OS res.1 σ' ∧
        Clock res.2 σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        L.mem res.1 (wa t 3664#u64) = 0#u64 ∧
        L.mem res.1 (runVcpuA t) = 0#u64 ∧
        (L.mem s (wa t 3664#u64) ≠ 0#u64 →
          L.mem res.1 (L.mem s (wa t 3664#u64)) = 0#u64 ∧
          L.mem res.1 (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64) ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        OSKeep st OS s res.1 ∧
        (∀ y ∈ OS, capA st res.1 y = capA st s y) ∧
        L.mem res.1 (boundA t) = L.mem s (boundA t) ∧
        L.mem res.1 (scA t) = L.mem s (scA t) ∧
        L.mem res.1 (stA t) = L.mem s (stA t) ∧
        (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
          ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = none ∧ x'.tcbExt.tcbRunVcpu = none ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            x'.tcbState = x.tcbState) ∧
      FrKeepA st OS s σ res.1 σ' ⦄ := by
  let R6 : VcpuRec6A st Z H OS Bf s σ :=
    ⟨hSnap, hVcSym1, hVcSym2, hVcBack, hRunBack, hVcOS, hFrOff, hUserFr, hFrTh, hBfSpec⟩
  unfold vcpu.detach
  refine WP.spec_bind (vcpu_cancel_run_stage3TA J hSV R6 hCl ht) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, ha1, hsp_can, J1, hSV1, R6_1, hCl1, ht1, hl1, hrt1, -, hksb1, hcpu1, osk1, hw1, hHS1, fk1⟩
  dsimp only at ha1 J1 hSV1 R6_1 hCl1 ht1 hl1 hrt1 hksb1 hcpu1 osk1 hw1 hHS1 ⊢
  rcases ha1 with rfl
  have hv_off : layout.tcb.VCPU = ok 3664#u64 := eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec
  have hbound_rd : vcpu.bound st s1 t = ok (L.mem s1 (wa t 3664#u64)) := by
    unfold vcpu.bound; rw [hv_off, bind_ok, lift_okH, bind_ok, L.read_eq]
  change (do let v ← vcpu.bound st s1 t; if v != 0#u64 then vcpu.unbind st ar s1 a1 v else ok (s1, a1)) ⦃ _ ⦄
  rw [hbound_rd, bind_ok]
  -- `vcpu_cancel_run_stage3TA` did not touch `t + 3664`, `boundA t`, `scA t`, `stA t`!
  -- Actually `hw1` is `WritesIn st s s1 (VcpuWrNoStA st Z OS s)`, so let's read `t + 3664` from `J.j.2.1.tcb` + `J1.j.2.1.tcb` + `hHS1`,
  -- and `boundA`/`scA`/`stA` from `J.ep.tcb` + `J1.ep.tcb` + `hHS1`!
  have nd_bind_mem_iffH : ∀ {α β S : Type} {f : NonDet S α} {g : α → NonDet S β} {s0 s' : S} {b : β},
      (b, s') ∈ ((f >>= g) s0).1 ↔ ∃ a sm, (a, sm) ∈ (f s0).1 ∧ (b, s') ∈ (g a sm).1 := by
    intro α β S f g s0 s' b; simp [Bind.bind, NonDet.bind]
  have hkh1_t : ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∃ x1, σ1.kheap (specPtr t) = some (.tcb x1) ∧
        x1.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧
        x1.tcbExt.tcbRunVcpu = none ∧
        x1.tcbBoundNotification = x.tcbBoundNotification ∧
        x1.tcbSchedContext = x.tcbSchedContext ∧
        x1.tcbState = x.tcbState := fun x hx => by
    obtain ⟨x1, hx1, -, hrv1⟩ := J1.j.2.1.tcb t ht
    have hrv1_none : x1.tcbExt.tcbRunVcpu = none := by rw [hrv1]; unfold optRefA; simp [hrt1]
    rcases hHS1.kh (specPtr t) with e | ⟨y0, y1, h0, h1', hkf⟩ | ⟨_, _, h0, -⟩
    · rw [e, hx] at hx1; cases hx1
      exact ⟨x, by rw [e]; exact hx, rfl, hrv1_none, rfl, rfl, rfl⟩
    · rw [hx] at h0; cases h0; rw [hx1] at h1'; cases h1'
      have htv1 : x1.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu := by
        obtain ⟨x0, hx0, -, hrv0⟩ := J.j.2.1.tcb t ht
        rw [hx] at hx0; cases hx0
        unfold fl4CancelRun at hsp_can
        rw [nd_bind_oneSc (getRunVcpu_eqA hx)] at hsp_can
        by_cases hr0 : L.mem s (runVcpuA t) = 0#u64
        · have hrv_none : x.tcbExt.tcbRunVcpu = none := by rw [hrv0]; unfold optRefA; simp [hr0]
          rw [hrv_none] at hsp_can; simp [Pure.pure, NonDet.pure] at hsp_can
          subst hsp_can; rw [hx] at hx1; cases hx1; rfl
        · have hvV : L.mem s (runVcpuA t) ∈ Z.V := (J.vcRun.run t ht).resolve_left hr0
          have hrv_some : x.tcbExt.tcbRunVcpu = some (specPtr (L.mem s (runVcpuA t))) := by
            rw [hrv0]; unfold optRefA; simp [hr0]
          obtain ⟨v, hkv, -, -⟩ := J.j.2.1.obj _ hvV
          have hne_tv : specPtr t ≠ specPtr (L.mem s (runVcpuA t)) := fun eq => by rw [eq, hkv] at hx; cases hx
          rw [hrv_some] at hsp_can; dsimp only at hsp_can
          rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv)] at hsp_can
          rw [setRunVcpu_eqA none (by rw [updKSc_other _ hne_tv]; exact hx)] at hsp_can
          simp at hsp_can; subst hsp_can
          simp [updKSc, Function.update] at hx1; rw [← hx1]
      exact ⟨x1, hx1, htv1, hrv1_none, hkf.bnd, hkf.sc, hkf.state⟩
    · rw [hx] at h0; cases h0
  have h3664_1 : L.mem s1 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := by
    obtain ⟨x0, hx0, htv0, -⟩ := J.j.2.1.tcb t ht
    obtain ⟨x1, hx1, htv1, -⟩ := J1.j.2.1.tcb t ht
    obtain ⟨x1', hx1', htv_eq, -, -, -, -⟩ := hkh1_t x0 hx0
    rw [hx1'] at hx1; cases hx1
    rw [htv0, htv1] at htv_eq
    unfold optRefA at htv_eq
    by_cases h10 : L.mem s1 (wa t 3664#u64) = 0#u64
    · by_cases h00 : L.mem s (wa t 3664#u64) = 0#u64
      · rw [h10, h00]
      · simp [h10, h00] at htv_eq
    · by_cases h00 : L.mem s (wa t 3664#u64) = 0#u64
      · simp [h10, h00] at htv_eq
      · simp [h10, h00] at htv_eq; exact specPtr_inj htv_eq
  have hBnd1 : L.mem s1 (boundA t) = L.mem s (boundA t) := by
    unfold boundA
    exact hw1.mem_eq (field_aligned (J.sr.core.tcbs t ht) (by simp) (by simp))
      (tcbSched_off_vcpuWrA J ht (by simp) (by simp))
  have hSc1 : L.mem s1 (scA t) = L.mem s (scA t) := by
    unfold scA
    exact hw1.mem_eq (field_aligned (J.sr.core.tcbs t ht) (by simp) (by simp))
      (tcbSched_off_vcpuWrA J ht (by simp) (by simp))
  have hSt1 : L.mem s1 (stA t) = L.mem s (stA t) := by
    rw [stA_eq]
    exact hw1.mem_eq (field_aligned (J.sr.core.tcbs t ht) (by decide) (by decide))
      (tcbSched_off_vcpuWrA J ht (by decide) (by decide))
  set v := L.mem s1 (wa t 3664#u64)
  by_cases hv0 : v = 0#u64
  · have hbn : (v != 0#u64) = false := bne_eq_false_iff_eq.mpr hv0
    simp only [hbn, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    obtain ⟨xt1, hkt1, htv1_spec, -⟩ := J1.j.2.1.tcb t ht
    have htv_none : xt1.tcbArch.tcbVcpu = none := by rw [htv1_spec]; change optRefA v = none; unfold optRefA; simp [hv0]
    have hsp : ((), σ1) ∈ (fl4VcpuDetach (specPtr t) σ).1 := by
      unfold fl4VcpuDetach
      rw [nd_bind_mem_iffH]
      refine ⟨(), σ1, hsp_can, ?_⟩
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkt1), htv_none]; rfl
    refine ⟨Z.Q, Z.R, Z.hw, σ1, hsp, J1, hSV1, R6_1.snap, R6_1.vcSym1, R6_1.vcSym2, R6_1.vcBack,
      R6_1.runBack, R6_1.userFr, hCl1, ht1, hl1, hv0, hrt1, fun h => absurd (h3664_1.symm.trans hv0) h,
      hksb1, hcpu1, osk1, fun y hy => by unfold capA; rw [(osk1 y hy).1, (osk1 y hy).2.1],
      hBnd1, hSc1, hSt1, fun x hx => ?_, fk1⟩
    obtain ⟨x1, hx1, -, hrv1, hb1, hsc1, hst1⟩ := hkh1_t x hx
    rw [hkt1] at hx1; cases hx1
    exact ⟨xt1, hkt1, htv_none, hrv1, hb1, hsc1, hst1⟩
  · have hbn : (v != 0#u64) = true := bne_iff_ne.mpr hv0
    simp only [hbn, ↓reduceIte]
    have hvV : v ∈ Z.V := (J1.vcRun.tcb t ht).resolve_left hv0
    have hv_t : L.mem s1 v = t := R6_1.vcSym1 t ht hv0
    have hrc_ne_t : t ≠ L.mem s1 (wa v 24#u64) := fun eq => by
      have hne_rc : L.mem s1 (wa v 24#u64) ≠ 0#u64 := by
        rw [← eq]; exact fun e => (J.sr.core.tcbs t ht).ne0 (by rw [e]; rfl)
      have hsym := R6_1.vcSym2 v hvV hne_rc
      rw [← eq, hrt1] at hsym
      exact hv0 hsym.symm
    obtain ⟨xt1, hkt1, htv1_spec, -⟩ := J1.j.2.1.tcb t ht
    have htv_some : xt1.tcbArch.tcbVcpu = some (specPtr v) := by
      rw [htv1_spec]; change optRefA v = some (specPtr v); unfold optRefA; simp [hv0]
    refine WP.spec_mono (vcpu_unbind_stage3TA J1 hSV1 R6_1 hCl1 hClVm hClFlush hClFlushState hClFr hP hAK hVR hCs h1 hvV hv0) ?_
    rintro res ⟨hw', σ', hsp_ub, J2, hSV2, R6_2, hCl2, ht2, hl2, hv0_2, hv24_2, ht3664_2, hksb2, hcpu2, osk2, hbs2, hst2, hkh2, fk2⟩
    have hsp : ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 := by
      unfold fl4VcpuDetach
      rw [nd_bind_mem_iffH]
      refine ⟨(), σ1, hsp_can, ?_⟩
      rw [nd_bind_oneSc (archThreadGet_eqA _ hkt1), htv_some]; dsimp only; rw [hsp_ub]; simp
    have hOskF : OSKeep st OS s res.1 := fun y hy =>
      ⟨(osk2 y hy).1.trans (osk1 y hy).1, (osk2 y hy).2.1.trans (osk1 y hy).2.1,
       (osk2 y hy).2.2.1.trans (osk1 y hy).2.2.1, (osk2 y hy).2.2.2.trans (osk1 y hy).2.2.2⟩
    have htv0_2 : L.mem res.1 (wa t 3664#u64) = 0#u64 := by
      have hne_vt : L.mem s1 v ≠ 0#u64 := by
        rw [hv_t]; exact fun e => (J.sr.core.tcbs t ht).ne0 (by rw [e]; rfl)
      have h1' := ht3664_2 hne_vt; rwa [hv_t] at h1'
    refine ⟨Z.Q, Z.R, hw', σ', hsp, J2, hSV2, R6_2.snap, R6_2.vcSym1, R6_2.vcSym2, R6_2.vcBack,
      R6_2.runBack, R6_2.userFr, hCl2, ht2.trans ht1, hl2.trans hl1, htv0_2,
      (hst2 t ht hrc_ne_t).2.trans hrt1, fun _ => ⟨by rw [← h3664_1]; exact hv0_2, by rw [← h3664_1]; exact hv24_2⟩,
      hksb2.trans hksb1, hcpu2.trans hcpu1, hOskF,
      fun y hy => by unfold capA; rw [(hOskF y hy).1, (hOskF y hy).2.1],
      (hbs2 t ht).1.trans hBnd1, (hbs2 t ht).2.trans hSc1, (hst2 t ht hrc_ne_t).1.trans hSt1, fun x hx => ?_, fk1.trans fk2⟩
    obtain ⟨x1, hx1, -, hrv1, hb1, hsc1, hst1⟩ := hkh1_t x hx
    obtain ⟨x', hx', hb2, hsc2, hne2, hv2⟩ := hkh2 t ht x1 hx1
    exact ⟨x', hx', hv2 hv_t.symm, (hne2 hrc_ne_t).2.trans hrv1, hb2.trans hb1, hsc2.trans hsc1, (hne2 hrc_ne_t).1.trans hst1⟩

end hooks
end
end Fl4ProofsA64.P3.Vcpu

