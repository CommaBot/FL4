/-
P3 VM/EPT VCPU decoding over the shared VCPU relations.
SetTCB uses the extra thread cap as a witness for the newly bound target.
-/
import Fl4Proofs.P3.EptFinIo
import Fl4Proofs.P3.JAtZV3VDisp5
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

open Fl4Proofs.P3.Vs

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}
  {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
  {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
  {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- Refine the SetTCB body and its concrete restart at a VM/EPT state. The
detach and bind preserve the invoked thread cap's slot. -/
theorem VmEptState.setTcbCoreK (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    {t v x : U64} (ht : Z.th t = some .tcb) (hv : v ∈ V) (hx : IsSlot Z.th x)
    (hc : capV (L.mem s) x = .Thread t) (ct : U64) :
    (do
      let (s3, a2) ← smp.remote_tcb_stall st arI s a t
      let (s4, a3) ← vcpu.detach st arI s3 a2 t
      let i1 ← vcpu.get st s4 v vcpu.TCB
      let b1 ← obj.Tcb.is_null i1
      let (s5, a4) ← if b1 then ok (s4, a3) else vcpu.detach st arI s4 a3 i1
      let s6 ← vcpu.set st s5 v vcpu.TCB t
      let i2 ← layout.tcb.VCPU
      let i3 ← lift (core.num.U64.wrapping_add t i2)
      let s7 ← st.write s6 i3 v
      let s8 ← sched.set_thread_state st s7 ct sched.TS_RESTART
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s8, a4)) ⦃ r =>
        ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64) (s7 : S), r.1 = .Ok () ∧
          Fl4Spec.associateVcpuTcbF (Z := Unit) v.bv t.bv σ = ({((), σ')}, False) ∧
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s7 r.2.2 σ' ∧
          sched.set_thread_state st s7 ct sched.TS_RESTART = ok r.2.1 ⦄ := by
  let Q := fun Ac' Lst' s' a' σ' =>
    VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a' σ' ∧ SlotsSame Z.th (L.mem s) (L.mem s')
  refine setTcbCoreQK (Q := Q)
    (fun _ _ _ _ _ h => h.1.toB)
    (fun _ _ _ _ _ t h ht => WP.spec_mono (h.1.detachF2S hA hVA hK ht)
      fun _ ⟨σ', Ac', Lst', hD, J', hM, hSS, _⟩ => ⟨σ', Ac', Lst', hD, ⟨J', h.2.trans hSS⟩, hM⟩)
    ht hv
    (fun _ _ _ _ _ vs h hw0 hb0 hk =>
      ⟨h.1.bind ht hv hw0 hb0 hk hx ((h.2.capV hx).trans hc),
       h.2.trans (h.1.toF.bind ht hv hw0 hb0 hk { vs with tcb := some t.bv } rfl).ss⟩)
    (show Q Ac Lst s a σ from ⟨J, SlotsSame.refl _ _⟩) _ ?_
  intro s7 a4 σ' Ac' Lst' hA' J'
  obtain ⟨s8, hs8, -⟩ := P1.spec_ex_fd
    (P0.sched.set_thread_state.p0 st s7 ct sched.TS_RESTART (P1.LawfulStore.total (st := st)))
  rw [hs8, bind_ok, WP.spec_ok]
  exact ⟨σ', Ac', Lst', s7, rfl, hA', J'.1, hs8⟩


set_option maxHeartbeats 4000000 in
/-- Revoke a prior grant, write the slot owner, and enable the requested ports. -/
theorem VmEptState.enableIoPortCore
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hK : ARKeep arI AR)
    {p : U64} (hp : p ∈ V) (hcan : Canonical p)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {first last prior lo hi ct : U64}
    (hc : capV (L.mem s) (cslotAddr (pc.bv, idx)) = .IoPort first last prior)
    (hfl : first.val ≤ last.val) (hl : last.val < 65536) (hlo : lo.val ≤ hi.val) (hhi : hi.val < 65536) :
    (do
      let old ← obj.ks_get st s layout.ks.VCPU_HEAD
      let (s3, a2) ← vcpu.decode_loop3 st arI s a first last prior old layout.WALK_FUEL
      let s5 ← obj.Slot.set_cap st (cslotAddr (pc.bv, idx)) s3 (.IoPort first last p)
      let s6 ← vcpu.ports st s5 p lo hi false
      let s7 ← sched.set_thread_state st s6 ct sched.TS_RESTART
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s7, a2)) ⦃ res =>
        ∃ σ' Ac' Lst' s6, res.1 = .Ok () ∧
          Fl4Spec.performVcpuInvocationF (Z := Unit) (.enableIoPort p.bv lo.bv hi.bv
            (.ioPortCap (BitVec.ofNat 16 first.val) (BitVec.ofNat 16 last.val) (ioOwnerOf prior)) (pc.bv, idx)) σ =
              ({([], σ')}, False) ∧ VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s6 res.2.2 σ' ∧
          sched.set_thread_state st s6 ct sched.TS_RESTART = ok res.2.1 ⦄ := by
  have hs : IsSlot Z.th (cslotAddr (pc.bv, idx)) :=
    AbsSlot.isSlot ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hWalk := J.revokeWalk hK (w := prior) hfl hl J.1.1.ar
  simp only [decode_loop3_eq_revoke]
  rw [← Std.bind_assoc]
  refine WP.spec_bind hWalk ?_
  rintro ⟨s3, a2⟩ ⟨σ3, Ac3, Lst3, hRev, J3, hSS, _⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (J3.ioOwnJ hpc hidx ((hSS.capV hs).trans hc) hcan) ?_
  rintro s5 ⟨σ5, hSet, _, J5⟩
  obtain ⟨vs, hk5, _⟩ := J5.1.2.vb p hp
  have hop : ioOwnerOf p = some p.bv := by
    unfold ioOwnerOf
    rw [if_neg (fun h => J5.1.2.extv.nz p hp (UScalar.eq_of_val_eq (by rw [h]; rfl)))]
  have hσ5 : Fl4Spec.ioPortSetOwner (Z := Unit)
      (.ioPortCap (BitVec.ofNat 16 first.val) (BitVec.ofNat 16 last.val) (ioOwnerOf prior))
      p.bv (pc.bv, idx) σ3 = ({((), σ5)}, False) := by
    rw [Fl4Spec.ioPortSetOwner, ← hop]
    exact hSet
  unfold vcpu.ports
  have J5' : VmBaseF (L := L) arI s5 σ5 V AR Z H Cs Ac3 Lst3 D s5 a2
      (Notif.updK σ5 p.bv (.archObj (.vcpu (vsIoLt vs lo.val lo.val false)))) := by
    rw [vsIoLt_self, v3_updK_self hk5]
    exact J5.toF
  refine WP.spec_bind (J5'.portsLoop hp hhi false hk5 _ s5 lo le_rfl (by omega)) fun s6 J6 => ?_
  obtain ⟨s7, h7, -⟩ := P1.spec_ex_fd
    (P0.sched.set_thread_state.p0 st s6 ct sched.TS_RESTART (P1.LawfulStore.total (st := st)))
  rw [h7, bind_ok, WP.spec_ok]
  have hPort : vsIoLt vs lo.val (hi.val + 1) false = vs.setPorts lo.bv hi.bv false :=
    vsIoLt_setPorts vs false (UScalar.bv_toNat lo).symm (by rw [UScalar.bv_toNat])
  rw [hPort] at J6
  refine ⟨_, Ac3, Lst3, s6, rfl, ?_, J5.ofFBind J6 (fun u _ => VcpuBindingKeep.update (after := vs.setPorts lo.bv hi.bv false) hk5 rfl u), h7⟩
  unfold Fl4Spec.performVcpuInvocationF
  dsimp only
  rw [Notif.nd_bind_one hRev, Notif.nd_bind_one hσ5, Notif.nd_bind_one (zv_vcpuUpdate_eq hk5 _)]
  rfl


set_option maxHeartbeats 4000000 in
/-- Decode every VCPU label at VM/EPT state. The typed extra-cap lookup
provides the slot used by SetTCB and EnableIOPort. -/
theorem VmEptState.vcpuDecodeJ
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a') (hAT : P0.ArchTotal arI)
    {p : U64} (hp : p ∈ V) (hcan : Canonical p) {lbl len buf : U64}
    (call : Bool) (hbuf : BufOut V buf) (ex : Array obj.Slot 3#usize)
    {sl : obj.Slot} {b : Bool} (hsl : Array.index_usize ex 0#usize = ok sl)
    (hbn : obj.Slot.is_null sl = ok b) {c : capability.Cap}
    (hc : b = false → obj.Slot.cap st sl s = ok c)
    (hslot : b = false → ∃ pc r idx, Z.th pc = some (.cnode r) ∧ idx.length = r ∧ sl = cslotAddr (pc.bv, idx))
    (hth : b = false → ∀ t, c = .Thread t → Z.th t = some .tcb) :
    vcpu.decode st arI s a lbl len p call buf ex ⦃ res =>
      VDecPostQ st (fun Ac' Lst' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D)
        (VCaps Z.th (Ipc.exAt ex 0) b c) Ac Lst s σ lbl len p call buf res ⦄ := by
  let Q := fun Ac' Lst' => VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D
  let extra := VCaps Z.th (Ipc.exAt ex 0) b c
  have hQ : ∀ a', AR a' σ.archState.x64CurrentCr3 → Q Ac Lst s a' σ := fun _ h => J.archV h
  have liftPost : ∀ {lbl'} {res}, VDecPostQ st
      (fun Ac' Lst' s' a' σ' => VmBaseF (L := L) arI s σ V AR Z H Cs Ac' Lst' D s' a' σ' ∧ VcpuBindingKeep σ σ')
        extra Ac Lst s σ lbl' len p call buf res →
      VDecPostQ st Q extra Ac Lst s σ lbl' len p call buf res :=
    fun h => h.mono fun _ _ _ _ _ h' => J.ofFBind h'.1 (fun u _ => h'.2 u)
  obtain ⟨vs, hk, _⟩ := J.1.2.vb p hp
  have hvk : Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm := by
    have hRel := J.1.2.vr p hp vs hk
    revert hRel
    cases Fl4Spec.virtKind
    all_goals first | (intro h; exact h.elim) | (intro _; exact Or.inl rfl) | (intro _; exact Or.inr rfl)
  rcases hl : Fl4Spec.vcpuLabelOf lbl.bv with _ | lab
  · exact J.toB.vdOther hQ hK hVA hp hl len call buf ex
  cases lab
  case setTcb =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUSetTCB) (by unfold fl4_abi.label.X86VCPUSetTCB; rfl)
    subst lbl
    refine WP.spec_mono (J.toB.setTcbJ (Q := Q) hAT hK hp hQ len call buf ex hsl hbn hc ?_) ?_
    · intro t a' ct hb0 ht J'
      obtain ⟨pc, r, idx, hpc, hidx, hxs⟩ := hslot hb0
      have hs : IsSlot Z.th sl := by
        rw [hxs]
        exact AbsSlot.isSlot ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
      have hcap := hc hb0
      rw [slot_cap_eq, ht] at hcap
      exact J'.setTcbCoreK hAT hVA hK (hth hb0 t ht) hp hs (capV_of_capAt hcap) ct
    · rintro res ⟨ct, hct, hD⟩
      refine ⟨ct, hct, fun args ec _ he => ?_⟩
      rcases hD args ec he.stcb with ⟨e, e', h1, h2, h3, h4, h5⟩ | ⟨t, s7, σ', Ac', Lst', h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨e, e', h1, h2, by rw [h3], h4, h5⟩
      · exact Or.inr ⟨.setTcb p.bv t.bv, [], s7, σ', Ac', Lst', h1, by rw [h2], h3, h4, Or.inl ⟨rfl, h5⟩⟩
  case writeRegisters =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUWriteRegisters) (by unfold fl4_abi.label.X86VCPUWriteRegisters; rfl)
    subst lbl
    by_cases h : 15 ≤ len.val
    · exact WP.spec_mono (J.toF.vdWregs hK hAT hp hk h call hbuf ex) (fun _ => liftPost)
    · exact J.toB.vdWregsS hQ hK hVA hp (by omega) call buf ex
  case flushTlb =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUFlushTLB) (by unfold fl4_abi.label.X86VCPUFlushTLB; rfl)
    subst lbl
    exact WP.spec_mono (J.toF.vdFlush hK hVA hp len call buf ex) (fun _ => liftPost)
  case readVmcs =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUReadVMCS) (by unfold fl4_abi.label.X86VCPUReadVMCS; rfl)
    subst lbl
    by_cases hs : Fl4Spec.virtKind = .svm
    · exact J.toB.vdRvmcsA hQ hK hVA hs hp len call buf ex
    by_cases h : 1 ≤ len.val
    · exact J.toB.readVmcsJ hQ hK hSy hVA hCap hs hp hk h call buf ex
    · exact J.toB.vdRvmcsS hQ hK hVA hs hp (by omega) call buf ex
  case writeVmcs =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUWriteVMCS) (by unfold fl4_abi.label.X86VCPUWriteVMCS; rfl)
    subst lbl
    rcases hvk with hx | hs
    · by_cases h : 2 ≤ len.val
      · exact WP.spec_mono (J.toF.vdWvmcs hK hSy hVA hCap hx hp hk h call buf ex) (fun _ => liftPost)
      · exact J.toB.vdWvmcsS hQ hK hVA hx hp (by omega) call buf ex
    · exact J.toB.vdWvmcsA hQ hK hVA hs hp len call buf ex
  case readVmcb =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUReadVMCB) (by unfold fl4_abi.label.X86VCPUReadVMCB; rfl)
    subst lbl
    by_cases hs : Fl4Spec.virtKind = .svm
    · by_cases h : 2 ≤ len.val
      · exact J.toB.readVmcbJ hQ hK hVA hs hp hk h call buf ex
      · exact J.toB.vdRvmcbS hQ hK hVA hs hp (by omega) call buf ex
    · exact J.toB.vdRvmcbA hQ hK hVA hs hp len call buf ex
  case writeVmcb =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUWriteVMCB) (by unfold fl4_abi.label.X86VCPUWriteVMCB; rfl)
    subst lbl
    by_cases hs : Fl4Spec.virtKind = .svm
    · by_cases h : 2 ≤ len.val
      · exact WP.spec_mono (J.toF.vdWvmcb hK hVA hCap hs hp hk h call buf ex) (fun _ => liftPost)
      · exact J.toB.vdWvmcbS hQ hK hVA hs hp (by omega) call buf ex
    · exact J.toB.vdWvmcbA hQ hK hVA hs hp len call buf ex
  case readMsr =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUReadMSR) (by unfold fl4_abi.label.X86VCPUReadMSR; rfl)
    subst lbl
    by_cases h : 1 ≤ len.val
    · exact J.toB.readMsrJ hQ hK hVA hCap hp hk h call buf ex
    · exact J.toB.vdRmsrS hQ hK hVA hp (by omega) call buf ex
  case writeMsr =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUWriteMSR) (by unfold fl4_abi.label.X86VCPUWriteMSR; rfl)
    subst lbl
    by_cases h : 2 ≤ len.val
    · exact WP.spec_mono (J.toF.vdWmsr hAT hK hVA hCap hp hk h call buf ex) (fun _ => liftPost)
    · exact J.toB.vdWmsrS hQ hK hVA hp (by omega) call buf ex
  case enableIoPort =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUEnableIOPort) (by unfold fl4_abi.label.X86VCPUEnableIOPort; rfl)
    subst lbl
    by_cases hs : Fl4Spec.virtKind = .svm
    · exact J.toB.vdEioA hQ hK hVA hs hp len call buf ex
    by_cases h : 2 ≤ len.val
    · refine J.toB.enableIoPortJ (Q := Q) hQ hK hVA hs hp h call buf ex hsl hbn hc hslot ?_
      intro a' ct first last prior lo hi pc r idx J' hpc hidx hxs _ _ hc' _ hl hfl hlo hhi
      subst sl
      exact J'.enableIoPortCore hK hp hcan hpc hidx hc' hfl hl hlo hhi
    · exact J.toB.vdEioS hQ hK hVA hs hp (by omega) call buf ex
  case disableIoPort =>
    have e := zv_lbl_eqc hl rfl (c := fl4_abi.label.X86VCPUDisableIOPort) (by unfold fl4_abi.label.X86VCPUDisableIOPort; rfl)
    subst lbl
    by_cases hs : Fl4Spec.virtKind = .svm
    · exact J.toB.vdDioA hQ hK hVA hs hp len call buf ex
    by_cases h : 2 ≤ len.val
    · exact WP.spec_mono (J.toF.disableIoPortJ hK hVA hs hp hk h call buf ex) (fun _ => liftPost)
    · exact J.toB.vdDioS hQ hK hVA hs hp (by omega) call buf ex

end

end Fl4Proofs.P3
