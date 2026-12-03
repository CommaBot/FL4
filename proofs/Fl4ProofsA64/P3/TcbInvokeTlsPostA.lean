/-
P3 (AArch64): the SetTLSBase register update and its local reschedule.
[S] Target stall is quiet.
[J] The existing endpoint and scheduler relations hold after caller Restart.
The scheduler interface supplies its current-thread projection.
-/
import Fl4ProofsA64.P3.TcbInvokeThreadFieldsA
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.SchedFootA
import Fl4ProofsA64.P3.EpFootHelpA
import Fl4ProofsA64.P3.SpecFrameSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

set_option trace.profiler true in
private theorem tcbTlsSpecA {σ σTls σFinal : State Unit} {t : ObjRef} {x : Tcb} {word : Word}
    (hk : σ.kheap t = some (.tcb x))
    (hTls : σTls = Notif.updK σ t (.tcb (Notif.setReg x tlsBaseRegister word)))
    (htail : ((), σFinal) ∈ ((Fl4Spec.NonDet.when (t = σTls.curThread)
      (rescheduleRequired (Z := Unit))) σTls).1) :
    (.ok [], σFinal) ∈ ((fl4InvokeTcb (.setTLSBase t word)).run σ).1 := by
  have hInfo : archGetSanitiseRegisterInfo (Z := Unit) t σ =
      ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
    have hVcpu : archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) := by
      unfold archThreadGet
      rw [nd_bind_oneD (Notif.getTcb_eq hk)]
      rfl
    unfold archGetSanitiseRegisterInfo
    rw [nd_bind_oneD hVcpu]
    rfl
  have hSet := Notif.asUser_setRegister_eq tlsBaseRegister word hk
  rw [← hTls] at hSet
  change (.ok [], σFinal) ∈ ((invokeTcb (.setTLSBase t word)).run σ).1
  simp only [invokeTcb]
  apply mem_liftED
  rw [nd_bind_oneD hInfo]
  have hWord : sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister word = word := rfl
  rw [hWord, nd_bind_oneD hSet, Notif.nd_gets_bind]
  exact mem_bind_ndD htail rfl

set_option trace.profiler true in
private theorem tcbTlsSpec_selfA {σ σTls σFinal : State Unit} {t : ObjRef} {x : Tcb} {word : Word}
    (hk : σ.kheap t = some (.tcb x))
    (hTls : σTls = Notif.updK σ t (.tcb (Notif.setReg x tlsBaseRegister word)))
    (hSelf : t = σTls.curThread) (hRun : ((), σFinal) ∈ (rescheduleRequired (Z := Unit) σTls).1) :
    (.ok [], σFinal) ∈ ((fl4InvokeTcb (.setTLSBase t word)).run σ).1 := by
  refine tcbTlsSpecA (σTls := σTls) hk hTls ?_
  rw [Fl4Spec.NonDet.when, if_pos hSelf]
  exact hRun

set_option trace.profiler true in
private theorem tcbTlsSpec_otherA {σ σTls : State Unit} {t : ObjRef} {x : Tcb} {word : Word}
    (hk : σ.kheap t = some (.tcb x))
    (hTls : σTls = Notif.updK σ t (.tcb (Notif.setReg x tlsBaseRegister word)))
    (hOther : t ≠ σTls.curThread) :
    (.ok [], σTls) ∈ ((fl4InvokeTcb (.setTLSBase t word)).run σ).1 := by
  refine tcbTlsSpecA (σTls := σTls) hk hTls ?_
  rw [Fl4Spec.NonDet.when, if_neg hOther]
  rfl

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

set_option trace.profiler true in
/-- The real register update establishes both relations. The concrete self
test agrees with the spec, and only that arm uses the scheduler reschedule. -/
theorem tcbSetTLSBase_performA {T E R : Set U64} {Bf : Set (U64 × Word)}
    {SR : S → State Unit → Prop} (O : SchedOpsEA st T E R Bf SR)
    (hCur : ∀ s σ, SR s σ → σ.curThread = specPtr (L.curW s))
    {s sRestart : S} {a : A} {σRestart : State Unit} {t v : U64} {ctx : tcb.Ctx}
    (hStall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 1#u64) (hArg : tcb.arg st s ctx 0#u64 = ok v)
    (hRestart : tcb.restart_caller st s = ok sRestart)
    (hP : EPlaced T E R Bf) (hE : EpStateRel T E R Bf (L.mem sRestart) σRestart)
    (hS : SR sRestart σRestart)
    (ht : t ∈ T) {x : Tcb} (hk : σRestart.kheap (specPtr t) = some (.tcb x)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σRestart).1 ∧
        EpStateRel T E R Bf (L.mem r.2.1) σFinal ∧ SR r.2.1 σFinal ⦄ := by
  let sTls := L.wr sRestart (Endp.regA t (regIdxA tlsBaseRegister)) v
  let σTls := Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv))
  have hTls : σTls = Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv)) := rfl
  obtain ⟨hEtls, hWrite, hStep⟩ := write_reg_rel hP sRestart σRestart hE ht hk tlsBaseRegister v
  have hStls : SR sTls σTls :=
    O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk _ rfl rfl)
  have eh : (specPtr t = σTls.curThread) ↔ t = L.curW sTls := by
    rw [hCur sTls σTls hStls]
    exact ⟨specPtr_inj, congrArg specPtr⟩
  have hIdx : layout.reg.TLS_BASE = regIdxA tlsBaseRegister := by
    rw [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
    rfl
  rw [tcbSetTLSBase_postA hStall hlen hArg hRestart, hIdx]
  change (do
    let sFinal ← if t = L.curW sTls then sched.reschedule_required st sTls else ok sTls
    ok (core.result.Result.Ok (), sFinal, a)) ⦃ _ ⦄
  by_cases hSelf : t = L.curW sTls
  · rw [if_pos hSelf]
    refine WP.spec_bind (O.reschedule sTls σTls hEtls hStls) ?_
    rintro sFinal ⟨_, σFinal, hRun, hFoot, hK, hFinal⟩
    have hSpec := tcbTlsSpec_selfA (σTls := σTls) hk hTls (eh.mpr hSelf) hRun
    exact (WP.spec_ok _).2 ⟨rfl, rfl, σFinal, hSpec, hEtls.frame hP hFoot hK, hFinal⟩
  · rw [if_neg hSelf, bind_ok]
    have hSpec := tcbTlsSpec_otherA (σTls := σTls) hk hTls (fun e => hSelf (eh.mp e))
    exact (WP.spec_ok _).2 ⟨rfl, rfl, σTls, hSpec, hEtls, hStls⟩


open Fl4ProofsA64.P3.Sched in
/-- The real register update establishes both relations. The concrete self
test agrees with the spec, and only that arm uses the scheduler reschedule. -/
theorem tcbSetTLSBase_footA {T E R : Set U64} {Bf : Set (U64 × Word)}
    {SR : S → State Unit → Prop} (O : SchedOpsEA st T E R Bf SR) {Wr : State Unit → S → U64 → Prop}
    (F : SchedFootEA st T E R Bf SR Wr)
    (hCur : ∀ s σ, SR s σ → σ.curThread = specPtr (L.curW s))
    {s sRestart : S} {a : A} {σRestart : State Unit} {t v : U64} {ctx : tcb.Ctx}
    (hStall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ctx.length < 1#u64) (hArg : tcb.arg st s ctx 0#u64 = ok v)
    (hRestart : tcb.restart_caller st s = ok sRestart)
    (hP : EPlaced T E R Bf) (hE : EpStateRel T E R Bf (L.mem sRestart) σRestart)
    (hS : SR sRestart σRestart)
    (ht : t ∈ T) {x : Tcb} (hk : σRestart.kheap (specPtr t) = some (.tcb x)) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTLSBase t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σFinal,
        (.ok [], σFinal) ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σRestart).1 ∧
        EpStateRel T E R Bf (L.mem r.2.1) σFinal ∧ SR r.2.1 σFinal ∧
        WritesIn st sRestart r.2.1 (fun b => EWrite T E R Bf b ∨
          Wr (Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv)))
            (L.wr sRestart (Endp.regA t (regIdxA tlsBaseRegister)) v) b) ∧
        SSzA σRestart (Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv))) ∧
        L.ksb (L.wr sRestart (Endp.regA t (regIdxA tlsBaseRegister)) v) = L.ksb sRestart ∧
        SchedFrameA σRestart σFinal ⦄ := by
  let sTls := L.wr sRestart (Endp.regA t (regIdxA tlsBaseRegister)) v
  let σTls := Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv))
  have hTls : σTls = Notif.updK σRestart (specPtr t) (.tcb (Notif.setReg x tlsBaseRegister v.bv)) := rfl
  obtain ⟨hEtls, hWrite, hStep⟩ := write_reg_rel hP sRestart σRestart hE ht hk tlsBaseRegister v
  have hStls : SR sTls σTls :=
    O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk _ rfl rfl)
  have eh : (specPtr t = σTls.curThread) ↔ t = L.curW sTls := by
    rw [hCur sTls σTls hStls]
    exact ⟨specPtr_inj, congrArg specPtr⟩
  have hIdx : layout.reg.TLS_BASE = regIdxA tlsBaseRegister := by
    rw [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
    rfl
  rw [tcbSetTLSBase_postA hStall hlen hArg hRestart, hIdx]
  change (do
    let sFinal ← if t = L.curW sTls then sched.reschedule_required st sTls else ok sTls
    ok (core.result.Result.Ok (), sFinal, a)) ⦃ _ ⦄
  by_cases hSelf : t = L.curW sTls
  · rw [if_pos hSelf]
    refine WP.spec_bind (WP.spec_and (O.reschedule sTls σTls hEtls hStls) (F.reschedule sTls σTls hEtls hStls)) ?_
    rintro sFinal ⟨⟨_, σFinal, hRun, hFoot, hK, hFinal⟩, hW⟩
    have hSpec := tcbTlsSpec_selfA (σTls := σTls) hk hTls (eh.mpr hSelf) hRun
    exact (WP.spec_ok _).2 ⟨rfl, rfl, σFinal, hSpec, hEtls.frame hP hFoot hK, hFinal,
      (hWrite.trans hW).mono fun _ h => h, ssz_updK_tcb _ _ _, L.ksb_wr _ _ _,
      PreO.trans (SchedFrameA.upd_tcb (x' := Notif.setReg x tlsBaseRegister v.bv) hk ⟨rfl, rfl, rfl⟩)
        ((inferInstance : SPresInst (rescheduleRequired (Z := Unit))).pres σTls ((), σFinal) hRun)⟩
  · rw [if_neg hSelf, bind_ok]
    have hSpec := tcbTlsSpec_otherA (σTls := σTls) hk hTls (fun e => hSelf (eh.mp e))
    exact (WP.spec_ok _).2 ⟨rfl, rfl, σTls, hSpec, hEtls, hStls, hWrite.mono fun _ h => Or.inl h,
      ssz_updK_tcb _ _ _, L.ksb_wr _ _ _, SchedFrameA.upd_tcb hk ⟨rfl, rfl, rfl⟩⟩


end
end Fl4ProofsA64.P3
