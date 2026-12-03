/-
P3 (line mmuAD, Stage 3, `VMidF` producer, plan part (iii), `vfh`; spec only): **every TCB's fault handler stays
valid across the first-phase extended invocation** (`vfh_handleInvocationVF`: P3/SpecInvVfhE's
`vfh_handleInvocationR` for `fl4HandleInvocationVF` with `firstPhase`).

* `vs_of_uk`: a step keeping the untyped view keeps `VS σ0` (`VfhV` and `CnDom` read caps only).
* The VM arms of the extended dispatcher: the VMEnter signal and every VCPU invocation but EnableIOPort keep the
  untyped view; EnableIOPort and the EPT invocations write arch caps over slots holding arch caps (the VM decoders'
  facts, P3/VmFinDecode), no fault-handler slot (`vs_performVcpuInvocationF`, `vs_performEptInvocation`).
* `vs_performFrameBatchVF` (the native `vs_performFrameBatch` over P3/VmFinFbV's entry).
* The base arms are the native `vfh_fl4Perform` (the Untyped's VCPU initialisation keeps the untyped view).

No named premise. New file (spec only).
-/
import Fl4Proofs.P3.VmMidRunQ
import Fl4Proofs.P3.VmFinArmVgC
import Fl4Proofs.P3.SpecInvVfhE
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInvU Fl4Proofs.P3.Vs

noncomputable section

set_option maxHeartbeats 4000000

theorem vs_of_view {σ0 σ σ' : State Unit} (e : uV σ' = uV σ) (h : VS σ0 σ) : VS σ0 σ' := by
  have hc : ∀ p l, capOpt (σ'.kheap p) l = capOpt (σ.kheap p) l := fun p l => by
    have e1 := congrArg (fun w : UView => w.2.1 (p, l)) e
    simp only [uV] at e1
    rw [vfh_capAt, vfh_capAt] at e1
    exact e1
  refine ⟨fun p c h3 h6 => ?_, fun p l hl => h.2.1 p l ?_, cnDom_of_caps hc h.2.2⟩
  · rw [hc] at h3 h6; exact h.1 p c h3 h6
  · rw [hc] at hl; exact hl

theorem vs_of_uk {σ0 : State Unit} {α : Type} {m : NonDet (State Unit) α} (h : ∀ v, UK v m) : IK (VS σ0) m :=
  fun σ hσ y hy => vs_of_view (h (uV σ) σ rfl y hy) hσ

theorem vfc_of_view {σ σ' : State Unit} (e : uV σ' = uV σ) (h : VfC σ) : VfC σ' :=
  (vs_of_view e (VS.refl h)).cur

/-! ## The VM arms -/

theorem uk_performVcpuInvocationF_ne {v : UView} (i : VcpuInvocation)
    (h : ∀ w lo hi c sl, i ≠ .enableIoPort w lo hi c sl) : UK v (performVcpuInvocationF (Z := Unit) i) := by
  cases i with
  | enableIoPort w lo hi c sl => exact absurd rfl (h w lo hi c sl)
  | setTcb w t' =>
    unfold performVcpuInvocationF associateVcpuTcbF
    dsimp only
    refine ik_bind ?_ fun _ => ik_pure _
    refine ik_bind (Fl4Proofs.P3.VmFin.uk_vcpuDetachF _) fun _ => ?_
    refine ik_bind (Fl4Proofs.P3.VmFin.uk_getVcpuV _) fun st => ?_
    cases st.tcb with
    | none => exact Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
    | some old => exact ik_bind (Fl4Proofs.P3.VmFin.uk_vcpuDetachF _) fun _ => Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
  | _ =>
    unfold performVcpuInvocationF
    dsimp only
    repeat' (first
      | exact ik_pure _
      | exact Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _
      | exact Fl4Proofs.P3.VmFin.uk_getVcpuV _
      | refine ik_bind ?_ fun _ => ?_)

theorem vs_performVcpuInvocationF (i : VcpuInvocation) (σ : State Unit) (hv : VfC σ) (h : VcpuOK σ i) :
    ∀ y ∈ (performVcpuInvocationF (Z := Unit) i σ).1, VS σ y.2 := by
  intro y hy
  have h0 : VS σ σ := VS.refl hv
  by_cases he : ∃ w lo hi c sl, i = .enableIoPort w lo hi c sl
  · obtain ⟨w, lo, hi, c, slot, rfl⟩ := he
    obtain ⟨_, cap, sl0, ex, hd, hl⟩ := h
    obtain ⟨-, ⟨f, l, o, rfl⟩, rest, e⟩ := hd
    have hc : SInvU.capAt σ slot = some (.archObjectCap (.ioPortCap f l o)) :=
      hl (_, _) (List.mem_cons_of_mem _ (by rw [e]; exact List.mem_cons_self ..))
    unfold performVcpuInvocationF at hy
    dsimp only at hy
    refine (?_ : IK (VS σ) (do
      ioPortRevoke (Z := Unit) (.ioPortCap f l o)
      ioPortSetOwner (.ioPortCap f l o) w slot
      vcpuUpdate w (VcpuState.setPorts lo hi false)
      pure [])) σ h0 y hy
    refine ik_bind (vs_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_ioPortRevoke _) fun _ => ?_
    refine ik_bind ?_ fun _ => ik_bind (vs_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_vcpuUpdateV _ _) fun _ => ik_pure _
    simp only [ioPortSetOwner]
    exact vs_setCap_nb (vfh_notBad_arch hv.1 hc) (vfh_arch_ok _)
  · exact (vs_of_uk fun _ => uk_performVcpuInvocationF_ne i fun w lo hi c sl e => he ⟨w, lo, hi, c, sl, e⟩) σ h0 y hy

theorem vs_performEptInvocation (i : EptInvocation) (σ : State Unit) (hv : VfC σ) (h : EptOK σ i) :
    ∀ y ∈ (performEptInvocation (Z := Unit) i σ).1, VS σ y.2 := by
  obtain ⟨cap, slot0, ex, hd, hl⟩ := h
  have h0 := hl (cap, slot0) (List.mem_cons_self ..)
  have h00 : VS σ σ := VS.refl hv
  have hsge : ∀ p j e, IK (VS σ) (storeGuestEntry (Z := Unit) p j e) := fun _ _ _ =>
    vs_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_storeGuestEntry _ _ _
  have hgu : ∀ a g p l t, IK (VS σ) (guestUnmap (Z := Unit) a g p l t) := fun _ _ _ _ _ =>
    vs_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_guestUnmap _ _ _ _ _
  intro y hy
  refine (?_ : IK (VS σ) (performEptInvocation (Z := Unit) i)) σ h00 y hy
  cases i with
  | tableMap ptr level slot tbl i asid gpa =>
    obtain ⟨rfl, rfl, -⟩ := hd
    unfold performEptInvocation
    exact ik_bind (hsge _ _ _) fun _ => vs_setCap_nb (vfh_notBad_arch hv.1 h0) (vfh_arch_ok _)
  | tableUnmap ptr level mapped slot =>
    obtain ⟨rfl, rfl, -⟩ := hd
    unfold performEptInvocation
    cases mapped with
    | none => exact ik_pure _
    | some p =>
      obtain ⟨asid, gpa⟩ := p
      dsimp only
      refine ik_bind (hgu _ _ _ _ _) fun _ => ?_
      refine ik_bind (vs_of_uk fun v => ik_of_keepSt (keepSt_getEpt ptr) _) fun e => ?_
      obtain ⟨_, _⟩ := e
      dsimp only
      refine ik_bind (vs_of_uk fun _ => Fl4Proofs.P3.VmFin.uk_setArch _ _) fun _ => ?_
      exact vs_setCap_nb (vfh_notBad_arch hv.1 h0) (vfh_arch_ok _)
  | frameMap newCap slot tbl i entry =>
    obtain ⟨rfl, dev, p, R, mt, sz, mt', m', rfl, -⟩ := hd
    unfold performEptInvocation
    exact ik_bind (vs_setCap_nb (vfh_notBad_arch hv.1 h0) (vfh_arch_ok _)) fun _ => hsge _ _ _
  | frameUnmap c slot =>
    obtain ⟨rfl, rfl, dev, p, R, sz, m, rfl⟩ := hd
    unfold performEptInvocation
    dsimp only
    cases m with
    | none => exact ik_pure _
    | some q =>
      obtain ⟨asid, gpa⟩ := q
      dsimp only
      refine ik_bind ?_ fun _ => vs_setCap_nb (vfh_notBad_arch hv.1 h0) (vfh_arch_ok _)
      unfold NonDet.when
      split
      · exact hgu _ _ _ _ _
      · exact ik_pure _
  | poolAssign asid pool slot =>
    obtain ⟨-, r, rest, e⟩ := hd
    have hc : SInvU.capAt σ slot = some (.archObjectCap (.eptCap r 0 none)) :=
      hl (_, _) (List.mem_cons_of_mem _ (by rw [e]; exact List.mem_cons_self ..))
    unfold performEptInvocation
    refine ik_bind (vs_of_uk fun _ => by uk_auto) fun c => ?_
    split
    · exact ik_bind (vs_setCap_nb (vfh_notBad_arch hv.1 hc) (vfh_arch_ok _)) fun _ =>
        vs_of_uk fun _ => uk_storeAsidPoolEntry _ _ _
    · exact ik_fail

/-- **The extended frame batch keeps `VS σ0`**, given the decode's `CnOk` of the destination CNode cap
(`vs_performFrameBatch` over `fbEntryXV`). -/
theorem vs_performFrameBatchVF {σ0 : State Unit} (b : Fl4FrameBatchInvocation) (hcn : CnOk σ0 b.destCnode) :
    IK (VS σ0) (performFrameBatchVF b) :=
  ik_performFrameBatchXV (fun w => ik_fbEntryXV_of b w fbx_lookupTargetSlot fbx_lookupSourceSlot fbx_ensureEmpty
    fbx_deriveCap
    (fun s c src dest _ hs hc hdest _ _ _ _ => by
      have hf := (vfh_lookupSlotForCnodeOp s hs.2.2 false b.destCnode _ _ (hcn.mono hs.2.1) s rfl dest s
        (by unfold lookupTargetSlot at hdest; exact hdest)).2
      exact vs_pin hs (vs_capInsert src dest (fun hb => (vfh_notBad_cnFull hf hb).elim)
        (cnOk_of_nc fun p r g e => by subst e; exact hc)))
    (fun sl v => ik_fbMapF2 b sl v (fun _ _ _ _ _ _ => fbx_decodePageInvocation _ _ _ _ _)
      (fun s pi dev p R mt sz m hs hok hpg hcap x hx => vs_pin hs (vs_performPageInvocation pi
        (fun c sl0 e v h => by
          subst h
          simp only [PgSl] at hpg; subst hpg
          obtain ⟨c0, hc0, hre, -⟩ := hok
          have hc0' : SInvU.capAt s sl0 = some c0 := hc0
          rw [hcap] at hc0'; cases hc0'
          exact ⟨vfh_notBad_arch hs.1 hcap, vfh_cnOk_refEq_frame hre⟩)
        (fun c sl0 h => by
          subst h
          exact vfh_notBad_arch hs.1 hok)) x hx))
    (fun sl => ik_fbDelXF sl (fun _ => fbx_isFinalCap _) (fun c x => by hv_auto)
      (fun s _ _ _ _ _ _ hs _ x hx => vs_emptySlot sl .nullCap σ0 s hs x hx))
    (fun sl => ik_fbDelXVF sl (fun _ => fbx_isFinalCap _)
      (fun _ _ _ _ _ _ _ => vs_of_uk fun _ => uk_finaliseCapVF_frame _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ _ _ => uk_finaliseCapVF_frame _ _ _ _ _ _ _)
      (fun s _ _ _ _ _ _ hs _ x hx => vs_emptySlot sl .nullCap σ0 s hs x hx))
    (fun _ _ _ _ => by unfold unmapPageUnflushed; hv_auto)
    (fun s _ _ _ _ _ _ sl hs hc0 x hx => vs_pin hs (vs_setCap_nb (vfh_notBad_arch hs.1 hc0) (vfh_arch_ok _)) x hx))
    (by hv_auto)

/-- **Every first-phase extended perform keeps `VfC`** from the decode's facts. -/
theorem vfh_fl4PerformVF (onCore remoteCur : ObjRef → Bool) (blk call don : Bool) (inv : Fl4InvocationV)
    (hf : Fl4Proofs.P3.MidRun.FirstInvV inv) (σ0 σ : State Unit) (hv : VfC σ) (hU : UtInv'' σ)
    (hbase : ∀ b, inv = .base b → SInvV.hV σ = SInvV.hV σ0 ∧ InvOKV (uV σ) b ∧ VInv σ0 b)
    (hept : ∀ i, inv = .ept i → EptOK σ i) (hvc : ∀ i, inv = .vcpu i → VcpuOK σ i) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ).1, VfC y.2 := by
  intro y hy
  cases inv with
  | vcpu i =>
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    exact (vs_performVcpuInvocationF i σ hv (hvc i rfl) x hx).cur
  | ept i =>
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    obtain ⟨z, hz, hx⟩ := hx
    rw [Set.mem_singleton_iff.1 hx]
    exact (vs_performEptInvocation i σ hv (hept i rfl) z hz).cur
  | setEptRoot _ => exact absurd hf id
  | base b =>
    obtain ⟨e, hok, hi⟩ := hbase b rfl
    have nat : ∀ y ∈ ((fl4PerformInvocation (Z := Unit) blk call don b).run σ).1, VfC y.2 :=
      vfh_fl4Perform blk call don b σ0 σ e hv.1 hv.2 hU hok hi
    cases b
    case invokeUntyped ui =>
      simp only [fl4PerformInvocationVF] at hy
      unfold fl4InvokeUntypedV at hy
      have nat' : ∀ z ∈ ((fl4InvokeUntyped (Z := Unit) ui).run σ).1, VfC z.2 := by
        intro z hz
        obtain ⟨r, s⟩ := z
        cases r with
        | error e' =>
          refine nat (.error e', s) ?_
          simp only [fl4PerformInvocation]
          rw [ExceptT.run_bind]
          exact ⟨(.error e', s), hz, Set.mem_singleton _⟩
        | ok u =>
          refine nat (.ok [], s) ?_
          simp only [fl4PerformInvocation]
          rw [ExceptT.run_bind]
          exact ⟨(.ok u, s), hz, Set.mem_singleton _⟩
      have hV : ∀ z ∈ ((do
            fl4InvokeUntyped (Z := Unit) ui
            match ui with
              | .retype _ _ _ retypeBase newType objSz slots _ =>
                NonDetE.liftE (NonDet.when (newType = ApiObjectType.archObject AObjectType.vcpuObj)
                  (NonDet.mapMx (fun v => setVcpu v (initVcpu virtKind))
                    (retypeAddrs fl4ObjBitsApi retypeBase slots.length objSz newType)))
            : PMonad Unit Unit).run σ).1, VfC z.2 := by
        refine Fl4Proofs.P3.MidRun.post_bindE (R := VfC) (Q := VfC) nat' (fun _ h => h) (fun _ s' h z hz => ?_)
        have h' : VfC s' := nat' _ h
        cases ui with
        | retype _ _ _ retypeBase newType objSz slots _ =>
          obtain ⟨x, hx, rfl⟩ := mem_liftE' hz
          refine ((vs_of_uk fun _ => ?_) s' (VS.refl h') x hx).cur
          unfold NonDet.when
          split
          · exact ik_mapMx (fun _ => uk_setVcpuV _ _) _
          · exact ik_pure _
      refine Fl4Proofs.P3.MidRun.post_bindE (R := VfC) (Q := VfC) hV (fun _ h => h) (fun _ s' h z hz => ?_) y hy
      rw [NonDetE.returnOk, ExceptT.run_pure] at hz
      rw [Set.mem_singleton_iff.1 hz]; exact hV _ h
    case invokeNotification ep badge =>
      simp only [fl4PerformInvocationVF, withoutPreemption] at hy
      obtain ⟨z, hz, e'⟩ := mem_ret_bindE hy
      rw [e']
      obtain ⟨x, hx, rfl⟩ := mem_liftE' hz
      exact ((vs_of_uk fun _ => uk_sendSignalVF onCore remoteCur ep badge) σ (VS.refl hv) x hx).cur
    case invokeTCB _ => exact absurd hf id
    case invokeCNode _ => exact absurd hf id
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        simp only [fl4PerformInvocationVF] at hy
        obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
        have hcn : CnOk σ0 bi.destCnode := hi
        have hcn' : CnOk σ bi.destCnode := hcn.mono (domK_view e)
        exact (vs_performFrameBatchVF bi hcn' σ (VS.refl hv) x hx).cur
      | _ => simp only [fl4PerformInvocationVF] at hy; exact nat y hy
    all_goals (simp only [fl4PerformInvocationVF] at hy; exact nat y hy)

/-! ## The shell -/

theorem fke_of_ike {β ε α : Type} {f : State Unit → β} {m : NonDetE (State Unit) ε α}
    (h : ∀ v, IKE (fun s => f s = v) m) : FKE f m := fun σ x hx => h (f σ) σ rfl x hx

theorem uk_midEV (t : ObjRef) (info : MessageInfo) (cptr : CapRef) (a) (v : UView) :
    UKE v (Fl4Proofs.P3.MidRun.midEV t info cptr a) := by
  obtain ⟨sl, cap, ex, buf⟩ := a
  have h : FKE uV (Fl4Proofs.P3.MidRun.midEV t info cptr (sl, cap, ex, buf)) := by
    unfold Fl4Proofs.P3.MidRun.midEV
    refine dke_bind (fke_of_ike fun _ => ike_liftE (uk_getMrs _ _ _)) fun args => ?_
    exact Fl4Proofs.P3.MidRun.fke_decodeFirstV _ _ _ _ _ _ _
      (fke_of_ike fun _ => by uk_auto)
  exact fun σ hσ y hy => (h σ y hy).trans hσ

set_option maxHeartbeats 8000000 in
theorem vfh_handleInvocationVF (onCore remoteCur : ObjRef → Bool) (rep calling blocking don : Bool)
    (cptr : CapRef) :
    IKVE (fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking don true cptr) := by
  unfold fl4HandleInvocationVF
  refine ikve_bind_uk (fun _ => by uk_auto) (by vfc_auto) fun thread =>
    ikve_bind_uk (fun _ => by uk_auto) (by vfc_auto) fun info => ?_
  intro σ hI hU y hy
  have hF : ∀ v, UKE v (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) thread cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
       let extracaps ← lookupExtraCaps thread buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) := fun _ => by uk_auto
  have hFv : IKE VfC (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) thread cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
       let extracaps ← lookupExtraCaps thread buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) := by vfc_auto
  have hOk : OkV (uV σ) (fun r : CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef =>
      (uV σ).2.1 r.1 = some r.2.1 ∧ ∀ p ∈ r.2.2.1, (uV σ).2.1 p.2 = some p.1) (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot (Z := Unit) thread cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
       let extracaps ← lookupExtraCaps thread buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer)) := by
    refine okv_bind (fun _ => uk_capFaultOnFailure _ _ _ (uk_lookupCapAndSlot _ _))
      (okv_capFaultOnFailure _ _ (okv_lookupCapAndSlot _ _)) fun x hx => ?_
    obtain ⟨cap, slot⟩ := x
    dsimp only
    refine okv_bind_uk (fun _ => ike_liftE (uk_lookupIpcBuffer _ _)) fun buf => ?_
    refine okv_bind (fun _ => uk_lookupExtraCaps _ _ _) (okv_lookupExtraCaps _ _ _) fun ex hex => okv_returnOk ?_
    exact ⟨hx, hex⟩
  refine syscall_postU (I := fun s => VfC s ∧ uV s = uV σ) (Q := VfC)
    (fun w hw => ⟨hFv σ hI w hw, hF _ σ rfl w hw⟩) ?_ ?_ ?_ ?_ y hy
  · intro f s hs v hv
    exact (show IK VfC (NonDet.when blocking (handleFault thread f)) by vfc_auto) s hs.1 v hv
  · intro a s has w hw
    have hs : VfC s ∧ uV s = uV σ := ⟨hFv σ hI _ has, hF _ σ rfl _ has⟩
    have e : uV w.2 = uV s := uk_midEV thread info cptr a (uV s) s rfl w hw
    exact ⟨vfc_of_view e hs.1, e.trans hs.2⟩
  · intro e s hs v hv
    exact (by vfc_auto : IK VfC _) s hs.1 v hv
  · intro a s b s' has hbs hI' y hy
    obtain ⟨sl, cap, ex, buf⟩ := a
    have hvs : uV s = uV σ := hF _ σ rfl _ has
    have hs : VfC s := hFv σ hI _ has
    obtain ⟨hc, hex⟩ := hOk σ rfl _ s has
    have hcap : capOpt (s.kheap sl.1) sl.2 = some cap := by
      rw [← vfh_capAt]; show (uV s).2.1 sl = some cap; rw [hvs]; exact hc
    have hexs : ∀ p ∈ ex, capOpt (s.kheap p.2.1) p.2.2 = some p.1 := by
      intro p hp
      rw [← vfh_capAt]; show (uV s).2.1 p.2 = some p.1; rw [hvs]; exact hex p hp
    have hss : uV s' = uV s := uk_midEV thread info cptr (sl, cap, ex, buf) (uV s) s rfl _ hbs
    have hbs' : ((.ok b, s') : Except SyscallError _ × State Unit) ∈
        ((Fl4Proofs.P3.MidRun.midEV thread info cptr (sl, cap, ex, buf)).run s).1 := hbs
    have hout := Fl4Proofs.P3.MidRun.midEV_out hbs'
    have hbase : ∀ b0, b = .base b0 → SInvV.hV s' = SInvV.hV s ∧ InvOKV (uV σ) b0 ∧ VInv s b0 := by
      intro b0 e0
      have hn := hout.2 b0 e0
      have hdec : InvOKV (uV σ) b0 := by
        have := okv_bind_uk (P := InvOKV (uV σ)) (fun _ => ike_liftE (uk_getMrs _ _ _)) (fun args =>
          okv_fl4Decode (w := uV σ) true info.miLabel args cptr sl cap ex buf hc hex) s hvs b0 s' hn
        exact this
      have hvi : SInvV.hV s' = SInvV.hV s ∧ VInv s b0 :=
        SInvV.okv_bind (Q := fun _ => True) (SInvV.okv_frame fun v => by hv_auto)
          (fun args _ => vfh_okv_fl4Decode s hs.1 hs.2 true info.miLabel args cptr sl cap ex buf hcap hexs)
          s rfl b0 s' hn
      exact ⟨hvi.1, hdec, hvi.2⟩
    have hdm : Fl4Proofs.P3.VmFin.VmDec cap sl ex b := by
      have h := hbs'
      unfold Fl4Proofs.P3.MidRun.midEV at h
      obtain ⟨z, hz, ⟨args, ha, h⟩ | ⟨e, he, h'⟩⟩ := mem_bindE' h
      · exact Fl4Proofs.P3.VmFin.fl4DecodeInvocationV_vmDec _ _ _ _ _ _ _ _ _ _ _ h
      · first | (cases h'; done) | (subst h'; cases he) | (rw [h'] at he; cases he)
    have hU' : UtInv'' s' := utInv''_of_view hI'.2 hU
    have hTS : ∀ v, UKE v (withoutPreemption (Z := Unit) (setThreadState thread .restart)) := fun _ => by uk_auto
    have hTSh : ∀ v, SInv.IKE (fun x => SInvV.hV x = v) (withoutPreemption (Z := Unit) (setThreadState thread .restart)) :=
      fun _ => by hv_auto
    have hTSv : IKE VfC (withoutPreemption (Z := Unit) (setThreadState thread .restart)) := by vfc_auto
    obtain ⟨z, hz, ⟨u, hu, hy⟩ | ⟨e, -, rfl⟩⟩ := mem_bindE' hy
    · have hz' : uV z.2 = uV s' := hTS _ s' rfl z hz
      have hzh : SInvV.hV z.2 = SInvV.hV s' := hTSh _ s' rfl z hz
      have hzv : VfC z.2 := hTSv s' hI'.1 z hz
      obtain ⟨r, s1⟩ := z
      simp only at hu; subst hu
      have hv1 : uV s1 = uV σ := hz'.trans hI'.2
      have hv1s : uV s1 = uV s := hz'.trans hss
      have hcaps : ∀ p ∈ (cap, sl) :: ex, SInvU.capAt s1 p.2 = some p.1 := by
        intro p hp
        have e1 : SInvU.capAt s1 p.2 = SInvU.capAt s p.2 := congrArg (fun w : UView => w.2.1 p.2) hv1s
        rw [e1, vfh_capAt]
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hcap
        · exact hexs p hp
      have hperf := vfh_fl4PerformVF onCore remoteCur blocking calling don b hout.1 s s1 hzv
        (utInv''_of_view hz' hU')
        (fun b0 e0 => by
          obtain ⟨h1, h2, h3⟩ := hbase b0 e0
          exact ⟨hzh.trans h1, by rw [hv1]; exact h2, h3⟩)
        (fun i e0 => by
          subst e0
          exact ⟨cap, sl, ex, hdm, hcaps⟩)
        (fun i e0 => by
          subst e0
          obtain ⟨v, -, hd⟩ := hdm
          exact ⟨v, cap, sl, ex, hd, hcaps⟩)
      obtain ⟨z2, hz2, ⟨rp, hr, hy⟩ | ⟨e, -, rfl⟩⟩ := mem_bindE' hy
      · obtain ⟨r2, s2⟩ := z2
        simp only at hr; subst hr
        exact (by vfc_auto : IKE VfC _) s2 (hperf _ hz2) y hy
      · exact hperf _ hz2
    · exact hTSv s' hI'.1 z hz

end

end Fl4Proofs.P3.SInv

namespace Fl4Proofs.P3.SInvG
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

variable {N : ObjRef}

theorem idk_midEV_decode (label : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    IdKE N (fl4DecodeInvocationV (Z := Unit) true label args ci sl cap ex buf) := by
  have h : Fl4Proofs.P3.Vs.FKE (fun s : State Unit => s.idleThread)
      (fl4DecodeInvocationV (Z := Unit) true label args ci sl cap ex buf) :=
    Fl4Proofs.P3.MidRun.fke_decodeFirstV _ _ _ _ _ _ _ fun σ y hy =>
      idk_fl4DecodeInvocation (N := σ.idleThread) _ _ _ _ _ _ _ _ σ rfl y hy
  exact fun σ hσ y hy => (h σ y hy).trans hσ
macro_rules | `(tactic| idk_leaf) => `(tactic| with_reducible exact idk_midEV_decode _ _ _ _ _ _ _)
macro_rules | `(tactic| idk_leaf) => `(tactic| with_reducible exact Fl4Proofs.P3.SInvU.idk_fl4PerformInvocationVF _ _ _ _ _ _)

set_option maxHeartbeats 4000000 in
/-- **The extended first-phase invocation handler keeps the idle thread.** -/
theorem idk_fl4HandleInvocationVF (onCore remoteCur : ObjRef → Bool) (rep calling blocking don : Bool)
    (cptr : CapRef) :
    IdKE N (fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking don true cptr) := by
  unfold fl4HandleInvocationVF
  idk_auto

end

end Fl4Proofs.P3.SInvG
