/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): `FP N K` / `ILF` across the non-deleting arms of the extended
dispatcher (untyped with its VCPU initialisation, VM signal, frame batch, VCPU, EPT; spec only) and the assembled
**`fo_fl4PerformInvocationVF`** (the native `fo_fl4PerformInvocation`'s statement). The VM arms take the slot facts `NT`
that their decoders give (as `il_fl4PerformInvocationVF`). No named premise.
-/
import Fl4Proofs.P3.VmFinArmFo
import Fl4Proofs.P3.VmFinArmIlTop
import Fl4Proofs.P3.VmFinFamFpu
open Classical

namespace Fl4Proofs.P3.SInvF
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 8000000

variable {Qo : Option ObjRef}

/-! ## FPU-owner frame at the VM leaves -/

theorem oif_setVcpu (v : ObjRef) (s : VcpuState) : OIK Qo (setVcpu (Z := Unit) v s) := by
  unfold setVcpu; exact oi_setObject _ _

theorem oif_setArch (p : ObjRef) (a : ArchKernelObj) : OIK Qo (setObject (Z := Unit) p (.archObj a)) :=
  oi_setObject _ _

theorem oif_storeGuestEntry (p : ObjRef) (i : BitVec 9) (e : Word) : OIK Qo (storeGuestEntry (Z := Unit) p i e) := by
  unfold storeGuestEntry
  exact ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun ⟨_, _⟩ => oi_setObject _ _

theorem oif_guestUnmap (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    OIK Qo (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  Fl4Proofs.P3.VmFin.ik_guestUnmapV (fun p a => oif_setArch p a) _ _ _ _ _

theorem oif_ioPortRevoke (c : ArchCap) : OIK Qo (ioPortRevoke (Z := Unit) c) :=
  Fl4Proofs.P3.VmFin.ik_ioPortRevokeV (fun v g => oif_vcpuUpdate v g) _

theorem oif_performEptInvocation (i : EptInvocation) : OIK Qo (performEptInvocation (Z := Unit) i) := by
  cases i with
  | tableMap ptr level slot tbl i asid gpa =>
    unfold performEptInvocation
    exact ik_bind (oif_storeGuestEntry _ _ _) fun _ => oi_setCap _ _
  | tableUnmap ptr level mapped slot =>
    unfold performEptInvocation
    cases mapped with
    | none => exact ik_pure _
    | some p =>
      obtain ⟨asid, gpa⟩ := p
      dsimp only
      refine ik_bind (oif_guestUnmap _ _ _ _ _) fun _ => ?_
      refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun ⟨_, _⟩ => ?_
      exact ik_bind (oif_setArch _ _) fun _ => oi_setCap _ _
  | frameMap newCap slot tbl i entry =>
    unfold performEptInvocation
    exact ik_bind (oi_setCap _ _) fun _ => oif_storeGuestEntry _ _ _
  | frameUnmap cap slot =>
    unfold performEptInvocation
    cases cap with
    | pageCap dev p R mt sz m =>
      dsimp only
      cases m with
      | none => exact ik_pure _
      | some q =>
        obtain ⟨asid, gpa⟩ := q
        dsimp only
        refine ik_bind ?_ fun _ => oi_setCap _ _
        unfold NonDet.when
        split
        · exact oif_guestUnmap _ _ _ _ _
        · exact ik_pure _
    | _ => exact fun _ _ _ hx => hx.elim
  | poolAssign asid pool slot =>
    unfold performEptInvocation
    refine ik_bind (oi_getCap _) fun c => ?_
    cases c with
    | archObjectCap ac =>
      cases ac with
      | eptCap r level mapped =>
        cases level with
        | zero => exact ik_bind (oi_setCap _ _) fun _ => by unfold storeAsidPoolEntry; ofg_auto
        | succ n => exact fun _ _ _ hx => hx.elim
      | _ => exact fun _ _ _ hx => hx.elim
    | _ => exact fun _ _ _ hx => hx.elim

theorem oif_performVcpuInvocationF (i : VcpuInvocation) : OIK Qo (performVcpuInvocationF (Z := Unit) i) := by
  cases i with
  | enableIoPort v lo hi c slot =>
    unfold performVcpuInvocationF
    dsimp only
    refine ik_bind (oif_ioPortRevoke _) fun _ => ?_
    refine ik_bind ?_ fun _ => ik_bind (oif_vcpuUpdate _ _) fun _ => ik_pure _
    unfold ioPortSetOwner
    split
    · exact oi_setCap _ _
    · exact ik_pure _
  | setTcb v t =>
    unfold performVcpuInvocationF associateVcpuTcbF
    dsimp only
    refine ik_bind ?_ fun _ => ik_pure _
    refine ik_bind (oif_vcpuDetachF _) fun _ => ?_
    refine ik_bind (ik_of_keepSt (keepSt_getVcpu _) _) fun st => ?_
    cases st.tcb with
    | none => exact oif_vcpuUpdate _ _
    | some old => exact ik_bind (oif_vcpuDetachF _) fun _ => oif_vcpuUpdate _ _
  | _ =>
    unfold performVcpuInvocationF
    dsimp only
    repeat' (first
      | exact ik_pure _
      | exact oif_vcpuUpdate _ _
      | exact ik_of_keepSt (keepSt_getVcpu _) _
      | refine ik_bind ?_ fun _ => ?_)

theorem oif_sendSignalVF (onCore remoteCur : ObjRef → Bool) (n : ObjRef) (bd : Badge) :
    OIK Qo (sendSignalVF (Z := Unit) onCore remoteCur n bd) := by
  unfold sendSignalVF vmSignalCompletes
  repeat' (first | exact oif_vmReportF _ _ | exact oi_sendSignal _ _ | ofg_auto | split)

theorem oif_finaliseCapVF_frame (dev : Bool) (p : ObjRef) (R : CapRights) (mt : VMMapType) (sz : VMPageSize)
    (m : Option (Asid × VSpaceRef)) (fin : Bool) :
    OIK Qo (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin) := by
  rcases m with _ | ⟨a, gpa⟩ <;> cases mt <;> first
    | exact oi_archFinaliseCap _ _
    | (simp only [finaliseCapVF]
       refine ik_bind ?_ fun _ => ik_pure _
       unfold NonDet.when
       split
       · exact oif_guestUnmap _ _ _ _ _
       · exact ik_pure _)

theorem oif_performFrameBatchVF (b : Fl4FrameBatchInvocation) : OIK Qo (performFrameBatchVF (Z := Unit) b) := by
  refine ik_performFrameBatchXV (fun w => ik_fbEntryXV_of b w fbx_lookupTargetSlot fbx_lookupSourceSlot fbx_ensureEmpty
    fbx_deriveCap (fun s c src dest _ hs _ _ _ _ _ _ => oi_capInsert c src dest s hs)
    (fun sl v => ik_fbMapF b sl v (fun _ _ _ _ _ _ => oi_decodePageInvocation _ _ _ _ _)
      (fun s pi hs _ x hx => oi_performPageInvocation pi s hs x hx))
    (fun sl => ik_fbDelXF sl (fun _ => ik_gets _) (fun c x => oi_archFinaliseCap c x)
      (fun s _ _ _ _ _ _ hs _ x hx => oi_emptySlot sl .nullCap s hs x hx))
    (fun sl => ik_fbDelXVF sl (fun _ => ik_gets _) (fun dev p R mt sz m fin => oif_finaliseCapVF_frame dev p R mt sz m fin)
      (fun dev p R mt sz m fin v => uk_finaliseCapVF_frame dev p R mt sz m fin)
      (fun s _ _ _ _ _ _ hs _ x hx => oi_emptySlot sl .nullCap s hs x hx))
    (fun _ _ _ _ => by unfold unmapPageUnflushed; ofg_auto)
    (fun s _ _ _ _ _ _ sl hs _ x hx => oi_setCap _ sl s hs x hx))
    (oi_flushAll _ _)

/-! ## The arms -/

/-- The extended dispatcher's untyped arm (the native `fo_invokeUntyped`'s statement). -/
theorem fo_fl4InvokeUntypedV {K : List ObjRef} (ui : UntypedInvocation) (σ : State Unit) (hσ : ILF K σ)
    (hU : UtInv'' σ) (hok : UtGapOK (uV σ) ui) :
    ∀ y ∈ (ExceptT.run (fl4InvokeUntypedV (Z := Unit) ui) σ).1, ILF K y.2 := by
  intro y hy
  refine ft_back (Fl4Proofs.P3.VmFin.il_fl4InvokeUntypedV ui σ (il_oL hσ.1 hσ.2) hU hok y hy) ?_
  have hO : OI σ.archState.x64CurrentFpuOwner σ := ⟨rfl, fun t ht => (hσ.2 t ht).1⟩
  unfold fl4InvokeUntypedV at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hbz := oi_invokeUntyped ui σ hO hU hok (fun t ht => (hσ.2 t ht).2) z hz
  obtain ⟨r, s1⟩ := z
  cases r with
  | error e =>
    dsimp only at hy
    obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
  | ok u =>
    dsimp only at hy
    refine (?_ : OIKE _ _) s1 hbz y hy
    cases ui
    refine ike_liftE ?_
    unfold NonDet.when
    split
    · refine ik_mapMx ?_ _
      exact fun v => oif_setVcpu _ _
    · exact ik_pure _

/-- **The extended dispatcher keeps `FT`** (the native `fo_fl4PerformInvocation`'s statement; the base facts asked of
the `.base` invocations only). -/
theorem fo_fl4PerformInvocationVF (N : Irq → ObjRef) (onCore remoteCur : ObjRef → Bool)
    (bl call don fp : Bool) (inv : Fl4InvocationV) (σ : State Unit) (K : List ObjRef) (hσ : FP N K σ)
    (hct : σ.curThread ∈ K)
    (hB : ∀ i, inv = .base i → (∀ t ∈ invRT i, HasTC σ t) ∧ (fp = true → NoDelI i) ∧ InvOKN (uV σ) i ∧
      DecodedFrom (uV σ) i)
    (hE : ∀ i, inv = .ept i → Fl4Proofs.P3.VmFin.NT (Fl4Proofs.P3.VmFin.eptInvSlot i) σ)
    (hV : ∀ i, inv = .vcpu i → ∀ w lo hi c sl, i = .enableIoPort w lo hi c sl → Fl4Proofs.P3.VmFin.NT sl σ)
    (hS : fp = true → ∀ i, inv ≠ .setEptRoot i) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv).run σ).1,
      ILF [] y.2 ∧ (fp = true → ILF K y.2) := by
  have h0 : ILF K σ := fn_ilf hσ.1
  cases inv with
  | base b =>
    obtain ⟨hT, hF, hok, hD⟩ := hB b rfl
    have native := fo_fl4PerformInvocation N bl call don fp b σ K hσ hct hT hF hok hD
    cases b
    case invokeUntyped ui =>
      intro y hy
      obtain ⟨fp0, label, args, ci, sl, cap, ex, buf, σ0, s0, hv, hc, hex, hmem⟩ := hD
      have hf : GapOKN (uV σ) (.invokeUntyped ui) :=
        okv_fl4DecodeG fp0 label args ci sl cap ex buf hc (fun p hp => (hex p hp).1) σ0 hv _ s0 hmem
      simp only [fl4PerformInvocationVF] at hy
      obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
      rw [e]
      exact ilfQ (fo_fl4InvokeUntypedV ui σ h0 hσ.2.1 hf z hz)
    case invokeNotification n bd =>
      intro y hy
      refine ilfQ ((?_ : HKE (FN K) (ILF K) _) σ hσ.1 y hy)
      simp only [fl4PerformInvocationVF, withoutPreemption]
      exact hke_bind (R := ILF K) (hk_liftE (fun s h z hz =>
          fn_ilf (fo_ikn (fun L => Fl4Proofs.P3.VmFin.iln_sendSignalVF (K := L ++ K) onCore remoteCur n bd)
            (fun _ => oif_sendSignalVF _ _ _ _) s h z hz)))
        (fun _ => hk_of_ik (ike_returnOk _)) (fun _ h => h)
    case invokeTCB ti =>
      refine fun y hy => ⟨?_, fun h => (hF h).elim⟩
      simp only [fl4PerformInvocationVF] at hy
      exact fo_invokeTcbVF N ti σ (tcbRT ti ++ K) ⟨⟨⟨il_app hσ.1.1.1 hT, hσ.1.1.2⟩, hσ.1.2⟩, hσ.2⟩
        (fun t ht => List.mem_append_left _ ht) (List.mem_append_right _ hct) y hy
    case invokeCNode ci =>
      refine fun y hy => ⟨?_, fun h => (hF h).elim⟩
      simp only [fl4PerformInvocationVF] at hy
      obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
      rw [e]
      exact fo_invokeCnodeVF N ci σ ⟨⟨⟨il_nil_of hσ.1.1.1, hσ.1.1.2⟩, hσ.1.2⟩, hσ.2⟩ hok z hz
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        intro y hy
        refine ilfQ ((?_ : IKE (ILF K) _) σ h0 y hy)
        simp only [fl4PerformInvocationVF]
        exact ike_liftE (fo_ik (fun _ => Fl4Proofs.P3.SInvU.il_performFrameBatchVF bi) (fun _ => oif_performFrameBatchVF bi))
      | _ => exact native
    all_goals exact native
  | vcpu i =>
    intro y hy
    refine ilfQ ?_
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := ft_mem_liftE hy
    exact ft_back (Fl4Proofs.P3.VmFin.il_performVcpuInvocationF i σ (hV i rfl) (il_oL h0.1 h0.2) x hx)
      (oif_performVcpuInvocationF i σ ⟨rfl, fun t ht => (h0.2 t ht).1⟩ x hx)
  | ept i =>
    intro y hy
    refine ilfQ ?_
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := ft_mem_liftE hy
    obtain ⟨a, ha, hx⟩ := hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ft_back (Fl4Proofs.P3.VmFin.il_performEptInvocation i σ (hE i rfl) (il_oL h0.1 h0.2) a ha)
      (oif_performEptInvocation i σ ⟨rfl, fun t ht => (h0.2 t ht).1⟩ a ha)
  | setEptRoot i =>
    intro y hy
    refine ⟨?_, fun h => (hS h i rfl).elim⟩
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
    rw [e]
    exact fo_invokeSetEptRootF i σ ⟨⟨⟨il_nil_of hσ.1.1.1, hσ.1.1.2⟩, hσ.1.2⟩, hσ.2.1⟩ z hz

end

end Fl4Proofs.P3.SInvF
