/-
P3, x86 VM kernel entry: the Yield arm at its passing-budget state.
The native operation order is the one in XTopJointYieldSys. The charge
without timeout delivery and the SC consumed-word write each carry the
footprint used by VmEptState.ofNat.

Platform premises [P]: ArchTotal and the existing MAX_RELEASE_TIME and
MIN_BUDGET agreements. The passing dispatch state is Entered [J].
-/
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.XTopJointYieldSys
import Fl4Proofs.P3.XTopJointPPH
import Fl4Proofs.P3.VmEntryS3Oracle
import Fl4Proofs.P3.SpecInvDomE
import Fl4Proofs.P3.SpecInvSgI6
import Fl4Proofs.P3.SpecInvFoG6

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac V X : Set U64}
  {XL : U64 → Nat} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- The SC's consumed word can be written without disturbing VCPU or EPT state. -/
private theorem JAtZB.setScConsumedN (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {p t : U64} (hpC : p ∈ Z.C)
    (ht : t ∈ Z.T) {z : Fl4Spec.SchedContext} {n : Nat} (hkz : σ.kheap p.bv = some (.schedContext z n)) (v : U64) :
    ∃ V', JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac Lst D (L.wr s (scW p 8#u64) v) a
      (updSc σ p.bv { z with scConsumed := v.bv } n) ∧
      NatFoot (L := L) Z s σ (L.wr s (scW p 8#u64) v) (updSc σ p.bv { z with scConsumed := v.bv } n) := by
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨z', n', hkz', hz⟩ := hs.scs p hpC
  rw [hkz] at hkz'; cases hkz'
  obtain ⟨x, hkx, -⟩ := hs.tcb t ht
  have hI := J.xtop.irelK J.ks J.buf
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hpS : p ∈ P1.Heap.scs H := ⟨_, (hJ.sc p z n (J.c0 p hpC) hkz).2⟩
  have hal : P1.Aligned (scW p 8#u64) := (hz.hdr (K := 8#u64) (by simp) (by simp)).1
  obtain ⟨hS1, -, -⟩ := hS.set_sc_consumed hpC hkz v
  have hW1 : P1.WritesIn st s (L.wr s (scW p 8#u64) v)
      (fun b => ScW st Z.C Z.c s σ b ∨ SFootI st Z.T Z.c s b) :=
    (P1.writesIn_wr hal).mono fun b hb => Or.inl (Or.inl (hb ▸ sw_hdr hS hpC (K := 8#u64) (by simp) (by simp) (by decide)))
  have hK := Ipc.nks_updateSchedContext p.bv (fun y => { y with scConsumed := v.bv }) σ ((), _)
    (by rw [updateSchedContext_eq hkz]; exact Set.mem_singleton _)
  have hI1 := sc_step_lift J.ip hI hW1 hK hS1
  set w : Fl4Spec.SchedContext := { z with scConsumed := v.bv } with hwd
  have hpt : p.bv ≠ t.bv := fun e => by rw [e, hkx] at hkz; cases hkz
  have hk1 : (updSc σ p.bv w n).kheap t.bv = some (.tcb x) := by
    simp only [updSc, updK, Function.update_of_ne hpt.symm]; exact hkx
  have eS : updK (updSc σ p.bv w n) t.bv (.tcb x) = updSc σ p.bv w n := by
    unfold updK; rw [← hk1, Function.update_eq_self]
  have hA := QKY.upd2 (w := w) (x' := x) hkz hkx rfl rfl
  have hyk := ykeep_upd2 (w := w) (x' := x) hkz hkx rfl rfl
  rw [eS] at hA hyk
  have hInv := J.inv.scFields (y' := w) hkz rfl rfl rfl rfl
  have ea : scW p 8#u64 = core.num.U64.wrapping_add p layout.sc.CONSUMED := by
    unfold scW layout.sc.CONSUMED; rfl
  obtain ⟨hB1, hF1, -⟩ := P1.consumedW_all (v := v) J.blk hpS
  rw [← ea] at hB1 hF1
  have hw : P1.WritesIn st s (L.wr s (scW p 8#u64) v) (RegCW Z.T Z.C) :=
    (P1.writesIn_wr (st := st) (s := s) (v := v) hal).mono fun b hb => Or.inr ⟨p, hpC, hb⟩
  exact J.reg_frameNC hI1 hw hA hyk hInv hB1 hF1

set_option maxHeartbeats 16000000 in
/-- Refine Yield with the slot and native state frame at its matched outcome. -/
theorem VmEptState.handleYieldFramesV
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hEnter : Entered σ)
    (hmrt : sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) :
    syscall.handle_yield st arI s a ⦃ r => r.2 = a ∧
      ∃ (σ' : Fl4Spec.State Unit) (V' : XVs) (Lst' : U64 → List U64), Fl4Spec.handleYield (Z := Unit) σ = ({((), σ')}, False) ∧
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac Lst' D r.1 r.2 σ' ∧
        NatFoot (L := L) Z s σ r.1 σ' ⦄ := by
  have B := J.1.1
  have hC : CurInv σ := B.cur.resolve_left (by rw [hEnter.2]; intro h; cases h)
  have hnsw : σ.schedulerAction ≠ .switchThread σ.curThread := by rw [hEnter.2]; intro h; cases h
  have hS := B.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨hscC, hsc0, htw, hts, hact, hnr, hnb⟩ := CurInv.facts hS B.inv hC
  have hct : nodeW st s Z.c layout.node.CUR_THREAD ∈ Z.T := hc.curT
  have hpc : (nodeW st s Z.c layout.node.CUR_SC).bv = σ.curSc := hs.curSc.symm
  obtain ⟨x, n, hk, hx⟩ := hs.scs _ hscC
  have hxa : Fl4Spec.scActive x = true := hact (by rw [hpc]; exact B.curSc_ne_idle hC hEnter.1) x n hk
  have hx1 := hx.strong hxa
  have hne : x.scRefills ≠ [] := by
    rw [hx1.refills]; intro e; exact refills_ne' hx1.wf (List.map_eq_nil_iff.1 e)
  unfold syscall.handle_yield
  step with sched.cur_sc.spec' as ⟨csc, hcsc⟩
  rw [hc.cur] at hcsc
  subst hcsc
  step with obj.Sc.consumed.spec' as ⟨i, hi⟩
  step with sched.consumed.spec' as ⟨i1, hi1⟩
  rw [hc.cur] at hi1
  simp only [lift, bind_ok]
  step with sporadic.head.spec as ⟨hd, hhd⟩
  have hhead : (Fl4Spec.refillHd x).rAmount = hd.amount.bv := by
    rw [refillHd_eq hx1.wf hx1.refills, rf0_eq hx1.wf, ← hhd]; rfl
  refine WP.spec_bind (B.toHole.chargeBudgetJ hAT hC hEnter.1 hnsw hmrt hmb hd.amount) ?_
  rintro ⟨s1, a1⟩ ⟨ha1, σ1, h1, -, Lst1, B1, F1⟩
  simp only at ha1 B1 F1
  subst a1
  step with Sched.obj.Sc.set_consumed.spec' as ⟨s2, hs2⟩
  subst hs2
  obtain ⟨Q1, R1, hc1, hs1⟩ := B1.xtop.fin.1.1.1.lists
  obtain ⟨z, n1, hkz, -⟩ := hs1.scs _ hscC
  obtain ⟨V', B2, F2⟩ := B1.setScConsumedN hscC hct hkz (core.num.U64.wrapping_add i i1)
  have F := B.natTrans F1 F2
  have J2 := J.ofNat B2 F
  refine ⟨_, V', Lst1, ?_, B2, J2.1.2, J2.2, F⟩
  have hsp : Fl4Spec.handleYield (Z := Unit) σ = (Fl4Spec.chargeBudget (Z := Unit) hd.amount.bv false >>= fun _ =>
      Fl4Spec.setScObjRef Fl4Spec.scConsumedUpdate (nodeW st s Z.c layout.node.CUR_SC).bv
        (x.scConsumed + σ.consumedTime)) σ := by
    unfold Fl4Spec.handleYield
    rw [nd_gets_bind, ← hpc, nd_bind_one (getSchedContext_eq hk), nd_gets_bind,
      nd_bind_one (getRefillHead_eq hk hne), hhead]
  rw [hsp, nd_bind_one h1]
  unfold Fl4Spec.setScObjRef
  rw [updateSchedContext_eq hkz]
  have ev : x.scConsumed + σ.consumedTime = (core.num.U64.wrapping_add i i1).bv := by
    rw [core.num.U64.wrapping_add_bv_eq, hi, hi1, hx.consumed, hs.consumed]
  rw [ev]; rfl

/-- The concrete Yield arm refines the spec's head-refill charge and consumed-word update. -/
theorem VmEptState.handleYieldV
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hEnter : Entered σ)
    (hmrt : sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) :
    syscall.handle_yield st arI s a ⦃ r => r.2 = a ∧
      ∃ σ', Fl4Spec.handleYield (Z := Unit) σ = ({((), σ')}, False) ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.handleYieldFramesV hAT hEnter hmrt hmb)
    fun _ ⟨e, σ', _, _, hσ', J', _⟩ => ⟨e, σ', hσ', J'.anyX arI⟩

/-- The Yield post for the entry's paired passing-budget outcomes. -/
theorem yieldArmV (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hEnter : Entered σ) {x : Fl4Spec.Tcb} (hx : σ.kheap σ.curThread = some (.tcb x))
    {s2 : S} {a2 : A} {σb : Fl4Spec.State Unit}
    (hb : BudgetAt σ σb true) (hVE : VEAnyX (L := L) arI AR s2 a2 σb) :
    syscall.handle_yield st arI s2 a2 ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σb).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, J⟩ := hVE
  refine WP.spec_mono (J.handleYieldV hAT (hb.entered hnd hx hEnter) (hmrt a2) (hmb a2)) ?_
  rintro r ⟨-, σ', hs, hV'⟩
  exact ⟨((), σ'), by rw [hs]; exact Set.mem_singleton _, hV'⟩

/-- Carry the finish facts through the matched Yield result.
[J] The finish invariants at the passing budget state.
[P] The architecture and scheduler constants for the native charge. -/
theorem VmEptState.handleYieldFinishS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAT : P0.ArchTotal arI) (hEnter : Entered σ)
    (hmrt : sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ)
    (hDom : DomListOK σ) (hFo : FpuOwnOK σ) (hIdle : IdleVt σ) :
    syscall.handle_yield st arI s a ⦃ r => ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ∧ VmOrc st on rc r.1 z.2 ∧
          DomListOK z.2 ∧ FpuOwnOK z.2 ∧ IdleVt z.2 ⦄ := by
  refine WP.spec_mono (J.handleYieldFramesV hAT hEnter hmrt hmb) ?_
  rintro r ⟨_, σ', _, _, hYield, J', F⟩
  have hz : ((), σ') ∈ (Fl4Spec.handleYield (Z := Unit) σ).1 := by
    rw [hYield]
    exact Set.mem_singleton _
  have B := J.1.1
  have B' := J'.1.1
  have hd := SInvDom.domListOK_of_dlV (SInvDom.dl_handleYield σ ((), σ') hz) hDom
  obtain ⟨hOwn, hFo'⟩ := SInvF.oi_handleYield σ ⟨rfl, hFo⟩ ((), σ') hz
  have hIdle' := idleVt_ofSlots B.xtop B.jpl B.zH.1 B'.xtop F.ss
    (SInvG.idk_handleYield σ rfl ((), σ') hz) hIdle
  exact ⟨((), σ'), hz, J'.anyX arI, B.vmOrcAcross B' hO F.fk.1.2.2.1,
    hd, fun o ho => hFo' o (hOwn.symm.trans ho), hIdle'⟩

end

end Fl4Proofs.P3
