/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 3-wit** (policy `gD`, `PolicyWfNI`): `issueSGISignal`, `invokeSetDomain` and an architecture-type `invokeUntyped` retype, each in two runs that differ in the
hidden notification `0`. Scope: the SGI arm of the architecture IRQ control (not `armIRQControlInvocation`); the domain is unchanged (no FPU release); the retype has no destination slots (the VCPU write is shown by `rgSt_equiv_any`).
-/
import Fl4ProofsA64.P4.ConfInvArchIrq
import Fl4ProofsA64.P4.ConfInvDomSet
import Fl4ProofsA64.P4.ConfInvUntypedArch
import Fl4ProofsA64.P4.ConfWitSetDom
import Fl4ProofsA64.P4.ConfWitC6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def w3cs : CnodeContents := Function.update csF [false] (some .irqControlCap)
def w3S (o : Notification) : State DetExt := emb (updK (jS (fBase o)) 4 (.cnode 1 w3cs))

theorem w3cs_wf : wellFormedCnodeN 1 w3cs := wf_updA _ csF_wf rfl

theorem w3_ref (o : Notification) (ho : o = nIdle ∨ o = nAct) : PasRefined (wAag gD ExL.lo) (w3S o) :=
  pasRefined_emb.2 (wit_refinedD ((jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo (fun l c hc => by
    simp only [w3cs, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr ExtCap.irqC))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)))))

theorem w3_k4 (o : Notification) : (w3S o).kheap 4 = some (.cnode 1 w3cs) := by simp [w3S, emb, updK_kheap]

theorem w3_ci (σ : State DetExt) (c : Cap) (hk : σ.kheap 4 = some (.cnode 1 w3cs)) : NEat (capInsert c csSlot hS : SMonad DetExt Unit) σ := by
  have g1 : (Cap.irqControlCap, σ) ∈ ((getCap csSlot : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk w3cs_wf (by simp [w3cs])
  have g2 : (Cap.nullCap, σ) ∈ ((getCap hS : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk w3cs_wf (by simp [w3cs, csF])
  have h5 : ((), σ) ∈ ((setUntypedCapAsFull .irqControlCap c csSlot : SMonad DetExt Unit) σ).1 := by
    unfold setUntypedCapAsFull
    rw [if_neg (by simp [isUntypedCap])]
    exact Set.mem_singleton _
  have h6 := setCap_cnode_memD (σ := σ) (p := 4) (idx := [true]) c hk w3cs_wf rfl
  unfold capInsert
  refine NEat.bind_of _ σ g1 (NEat.bind_of _ σ (Set.mem_singleton _) (NEat.bind_of _ σ g2 (NEat.bind_of () σ ⟨rfl, rfl⟩
    (NEat.bind_of () σ h5 (NEat.bind_of () _ h6 ?_)))))
  refine NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _) (NEat.bind_of _ _ (Set.mem_singleton _)
    (NEat.bind_of _ _ (Set.mem_singleton _) ?_)))
  refine NEat.bind_of () _ ⟨(_, _), Set.mem_singleton _, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩ ?_
  refine NEat.doExt_bind (capInsertExt_ne _ _ _ _ _ _) fun s' => ?_
  exact ⟨_, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem w3_ne (f : Notification → State DetExt) (hf : ∀ n, (f n).kheap 0 = some (.notification n)) : f nIdle ≠ f nAct := fun h =>
  pair_ne (KernelObject.notification.inj (Option.some.inj ((hf _).symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans (hf _)))))

theorem w3_irq_witness (irq : SgiIrq) (target : SgiTarget) :
    let i : ArchIrqControlInvocation := .issueSGISignal irq target csSlot hS
    ArchIrqPre aagC i (w3S nIdle) ∧ ArchIrqPre aagC i (w3S nAct) ∧ w3S nIdle ≠ w3S nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((archInvokeIrqControl i : PMonad DetExt Unit) (w3S nIdle)).1 ∧ y ∈ ((archInvokeIrqControl i : PMonad DetExt Unit) (w3S nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 ∧ x.2 ≠ y.2 := by
  intro i
  have own : aagC.objAbs 4 = aagC.subject := by simp [aagC, wAag]
  have cap : ∀ n, capsOfState (w3S n) csSlot = some .irqControlCap := fun n =>
    (getCap_memC (getCap_cn_memD (w3_k4 n) w3cs_wf (by simp [w3cs]) : (Cap.irqControlCap, w3S n) ∈ ((getCap csSlot : SMonad DetExt Cap) (w3S n)).1)).1
  have auth : ∀ n, IrqCtlAuth aagC (w3S n) (.archIRQControl i) := fun n => ⟨cap n, own, own⟩
  have p0 := w3_ref nIdle (Or.inl rfl)
  have p1 := w3_ref nAct (Or.inr rfl)
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hI, hJ⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 w3cs) [4]
  have ex : ∀ n, ∃ x : Except Unit Unit × State DetExt, x ∈ ((archInvokeIrqControl i : PMonad DetExt Unit) (w3S n)).1 ∧ x.1 = .ok () ∧ x.2.kheap 0 = some (.notification n) := fun n => by
    obtain ⟨⟨u, s'⟩, h⟩ := w3_ci (w3S n) (.archObjectCap (.sgiSignalCap irq target)) (w3_k4 n)
    have k : s'.kheap 0 = (w3S n).kheap 0 := by
      obtain ⟨c, s5, s6, _, _, hc, -, h5, h6, -, -, e⟩ := capInsert_decompD h
      obtain rfl : c = .irqControlCap := Option.some.inj (hc.symm.trans (cap n))
      unfold setUntypedCapAsFull at h5
      rw [if_neg (by simp [isUntypedCap])] at h5
      obtain ⟨_, ko', -, -, e6⟩ := setCap_mem (p := 4) (cref := [true]) h6
      rw [show s' = _ from e]
      show s6.kheap 0 = _
      rw [show s6 = _ from (Prod.mk.inj e6).2]
      show Function.update s5.kheap 4 (some ko') 0 = _
      rw [Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide), show s5 = w3S n from (Prod.mk.inj (pure_mem h5)).2]
    exact ⟨(.ok (), s'), mem_liftED h, rfl, k.trans (by simp [w3S, emb, updK_kheap, jS_kheap, jK, fBase])⟩
  obtain ⟨x, hx, -, kx⟩ := ex nIdle
  obtain ⟨y, hy, -, ky⟩ := ex nAct
  have s0 := archIrqPre_of_auth p0 (auth _)
  have s1 := archIrqPre_of_auth p1 (auth _)
  have rr := archIrqControl_rr aagC ExL.lo gD_policyWfNI hI hJ i s0 s1 x hx y hy
  refine ⟨s0, s1, w3_ne w3S (fun n => by simp [w3S, emb, updK_kheap, jS_kheap, jK, fBase]), x, y, hx, hy, rr.1, rr.2.1, rr.2.2,
    (invokeIrqControl_step p0 (auth _) (show x ∈ ((invokeIrqControl (.archIRQControl i) : PMonad DetExt Unit) (w3S nIdle)).1 from hx)).2,
    (invokeIrqControl_step p1 (auth _) (show y ∈ ((invokeIrqControl (.archIRQControl i) : PMonad DetExt Unit) (w3S nAct)).1 from hy)).2, fun h => ?_⟩
  exact pair_ne (KernelObject.notification.inj (Option.some.inj (kx.symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans ky))))

def w3D (o : Notification) : State DetExt := { dS o with curDomain := (tcbF .running none).tcbDomain }

theorem w3_dom_witness :
    let d := (tcbF .running none).tcbDomain
    DomSetPre aagC 1 (w3D nIdle) ∧ DomSetPre aagC 1 (w3D nAct) ∧ w3D nIdle ≠ w3D nAct ∧
    ∃ s' t' : State DetExt, ((), s') ∈ ((invokeSetDomain 1 d : SMonad DetExt Unit) (w3D nIdle)).1 ∧ ((), t') ∈ ((invokeSetDomain 1 d : SMonad DetExt Unit) (w3D nAct)).1 ∧
      ReadsEquiv aagC s' t' ∧ AffectsEquiv aagC ExL.lo s' t' ∧ PasRefined aagC s' ∧ PasRefined aagC t' ∧ s' ≠ t' := by
  intro d
  obtain ⟨-, -, hR, hA, -⟩ := setDomain_witness
  have st : ∀ e, SubjectReads aagC.policy aagC.subject e → StatesEquivForLabels aagC (· = e) (w3D nIdle) (w3D nAct) := fun e he => by
    have h := hR.states e he; unfold StatesEquivForLabels at h ⊢; exact { h with }
  have hI : ReadsEquiv aagC (w3D nIdle) (w3D nAct) := { hR with curDomain := rfl, states := st }
  have hJ : AffectsEquiv aagC ExL.lo (w3D nIdle) (w3D nAct) := fun hc => by
    have h := hA hc; unfold StatesEquivForLabels at h ⊢; exact { h with }
  have pre : ∀ n, DomSetPre aagC 1 (w3D n) := fun n => ⟨canRead_of_owned (by simp [aagC, wAag]), ⟨_, dS_k1 n, fun sc h => by simp [tcbF, defaultTcb] at h⟩, noSwitch_sw (emb (jS (fBase n))), rfl⟩
  have run : ∀ n, (n = nIdle ∨ n = nAct) → ∃ s' : State DetExt, ((), s') ∈ ((invokeSetDomain 1 d : SMonad DetExt Unit) (w3D n)).1 ∧ s'.kheap 0 = some (.notification n) ∧ PasRefined aagC s' := fun n hn => by
    obtain ⟨s', hs', ss⟩ := setDomain_out (σ := w3D n) (tptr := 1) (x0 := tcbF .running none) (dS_k1 n) (noSwitch_sw (emb (jS (fBase n))))
    refine ⟨s', mem_bind_ndD (x := ((), w3D n)) ?_ hs', (congrFun ss.1 0).trans (dS_k0 n),
      pasRefined_trunc.1 (wit_refinedD (witSt_trunc (ss.trans ⟨rfl, rfl, rfl, rfl⟩) (jS_witSt (fBase_ok n (ntfn_ok hn)))))⟩
    unfold archPrepareSetDomain
    refine mem_bind_ndD (x := ((w3D n).curDomain, w3D n)) rfl ?_
    unfold NonDet.when
    rw [if_neg (fun h => h rfl)]
    exact Set.mem_singleton _
  obtain ⟨s', hs, ks, ps⟩ := run nIdle (Or.inl rfl)
  obtain ⟨t', ht, kt, pt⟩ := run nAct (Or.inr rfl)
  have rr := invokeSetDomain_rr aagC ExL.lo hI hJ (pre _) (pre _) hs ht
  exact ⟨pre _, pre _, w3_ne w3D dS_k0, s', t', hs, ht, rr.1, rr.2, ps, pt, fun h =>
    pair_ne (KernelObject.notification.inj (Option.some.inj (ks.symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans kt))))⟩

theorem w3_rt_witness :
    let i : UntypedInvocation := .retype csSlot false 16 16 (.archObject .vcpuObj) 0 [] false
    let v := defaultObject (.archObject .vcpuObj) false 0 0
    ArchRtPre aagC (fun _ => True) (.invokeUntyped i) (pS nIdle) ∧ ArchRtPre aagC (fun _ => True) (.invokeUntyped i) (pS nAct) ∧ pS nIdle ≠ pS nAct ∧
    ∃ s' t' : State DetExt, (.ok (), s') ∈ ((invokeUntyped i : PMonad DetExt Unit) (pS nIdle)).1 ∧ (.ok (), t') ∈ ((invokeUntyped i : PMonad DetExt Unit) (pS nAct)).1 ∧
      ReadsEquiv aagC s' t' ∧ AffectsEquiv aagC ExL.lo s' t' ∧ PasRefined aagC s' ∧ PasRefined aagC t' ∧ s' ≠ t' ∧ ReadsEquiv aagC (rgSt s' [16] v) (rgSt t' [16] v) ∧ (rgSt s' [16] v).kheap 16 = some v := by
  intro i v
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hI, hJ⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 cuN) [4]
  have ok : UtOk aagC i := ⟨canRead_of_owned (by simp [aagC, wAag, csSlot]), fun d hd => by simp at hd⟩
  have ref : ∀ n, (n = nIdle ∨ n = nAct) → PasRefined aagC (pS n) := fun n h => pasRefined_emb.2 (wit_refinedD (pK_wit n h))
  have rb : ∀ n, ∃ fi, ((), ({ pS n with kheap := Function.update (pS n).kheap 4 (some (.cnode 1 (cuF fi))) } : State DetExt)) ∈
      ((retypeBody csSlot 16 16 (.archObject .vcpuObj) 0 [] false : SMonad DetExt Unit) (pS n)).1 := fun n => by
    have g1 : (uCap, pS n) ∈ ((getCap csSlot : SMonad DetExt Cap) (pS n)).1 := getCap_cn_memD (pS_k4 n) cuN_wf (by simp [cuN])
    refine ⟨unat ((16 : BitVec 64) + (BitVec.ofNat 64 ([] : List CslotPtr).length <<< objBitsApi (.archObject .vcpuObj) 0) - 16), ?_⟩
    refine mem_bind_ndD (x := (uCap, pS n)) g1 (mem_bind_ndD (x := (_, pS n)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, pS n)) (Set.mem_singleton _) ?_))
    refine mem_bind_ndD (x := ((), _)) (setCap_cnode_memD (σ := pS n) (p := 4) (idx := [false]) _ (pS_k4 n) cuN_wf rfl) ?_
    have r0 : ∀ σ : State DetExt, (([] : List ObjRef), σ) ∈ ((retypeRegion 16 ([] : List CslotPtr).length 0 (.archObject .vcpuObj) false : SMonad DetExt (List ObjRef)) σ).1 := fun σ => by
      unfold retypeRegion
      refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := ((), σ)) ?_ (Set.mem_singleton _)))
      unfold NonDet.when
      rw [if_pos (by decide)]
      exact mem_bind_ndD (x := (σ.kheap, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (σ.curDomain, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (Set.mem_singleton _)))
    have i0 : ∀ (σ : State DetExt) (l : List ObjRef), ((), σ) ∈ ((initArchObjects (.archObject .vcpuObj) false 16 0 0 l : SMonad DetExt Unit) σ).1 := fun σ l => by
      unfold initArchObjects; rw [if_neg (by simp), if_neg (by simp)]; exact Set.mem_singleton _
    exact mem_bind_ndD (x := (([] : List ObjRef), _)) (r0 _) (mem_bind_ndD (x := ((), _)) (i0 _ _) (Set.mem_singleton _))
  obtain ⟨c, hs⟩ := rb nIdle
  obtain ⟨c', ht⟩ := rb nAct
  have inv : ∀ σ s' : State DetExt, ((), s') ∈ ((retypeBody csSlot 16 16 (.archObject .vcpuObj) 0 [] false : SMonad DetExt Unit) σ).1 → (.ok (), s') ∈ ((invokeUntyped i : PMonad DetExt Unit) σ).1 :=
    fun σ s' h => mem_bindE_okD (s' := σ) (a := ()) (by unfold NonDetE.whenE; rw [if_neg (by simp)]; exact mem_of_runD (run_returnOkD _ _)) (mem_liftED h)
  have rr := retypeBody_rr_any aagC ExL.lo hI hJ ok.1 ok.2 (CdtLab.ofPas (ref _ (Or.inl rfl)) gD_policyWfNI) (CdtLab.ofPas (ref _ (Or.inr rfl)) gD_policyWfNI) rfl hs ht
  exact ⟨⟨ok, ref _ (Or.inl rfl), rfl, fun h => by cases h⟩, ⟨ok, ref _ (Or.inr rfl), rfl, fun h => by cases h⟩, w3_ne pS pS_k0, _, _, inv _ _ hs, inv _ _ ht, rr.1, rr.2,
    post_ref _ (Or.inl rfl) _, post_ref _ (Or.inr rfl) _, k0_ne pair_ne _ _ (post_k0 _ _) (post_k0 _ _), (rgSt_equiv_any rr.1 rr.2 rfl v [16]).1, by simp [rgSt]⟩

end

end Fl4ProofsA64.P4
