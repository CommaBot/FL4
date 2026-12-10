/-
P4 (DESIGN.md §9), confidentiality **C8-A2b B3: `reset = true` retypes** (policy `gD`, `PolicyWfNI`) on the pair `ursS nIdle` / `ursS nAct` of `ConfWitUntypedResetTop`:
(a) one endpoint object into the real destination slot `hS`; (b) an architecture type (`vcpuObj`) with **no** destination slots.

Premise `hrc` [P] (`4 < resetChunkBits`: the `2^4`-byte region is reset in one step; the build configuration has `8`; `kernelConfig` is opaque).
**Limit of (b):** a real architecture object needs at least `2^12` bytes; resetting such a region in one step needs `12 < resetChunkBits`, false in the build configuration, and the chunked branch is not witnessed here.
-/
import Fl4ProofsA64.P4.ConfWitUntypedResetTop
import Fl4ProofsA64.P4.ConfInvUntypedArch
import Fl4ProofsA64.P4.AcUtCreate
import Fl4ProofsA64.P4.AcUtRetype

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev dstEp : Cap := .endpointCap 16 0 Set.univ

/-- `createCap` of the new endpoint into `hS` has an outcome. -/
theorem cc_ex {σ : State DetExt} {cs : CnodeContents} (hk : σ.kheap 4 = some (.cnode 1 cs)) (hwf : wellFormedCnodeN 1 cs) :
    ∃ s' : State DetExt, ((), s') ∈ ((createCap .endpointObject 0 csSlot false (hS, 16) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = Function.update σ.kheap 4 (some (.cnode 1 (Function.update cs [true] (some dstEp)))) := by
  let s3 : State DetExt := { σ with cdt := Function.update σ.cdt hS (some csSlot) }
  have ex : NEat (createCapExt csSlot hS (σ.cdt hS) : NonDet DetState Unit) s3 := by
    unfold createCapExt
    exact NEat.bind_of () _ (updateCdtList_memD s3 _) ⟨_, updateCdtList_memD _ _⟩
  obtain ⟨⟨u, e⟩, he⟩ := ex
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap hS true }
  have hc := setCap_cnode_memD (σ := s5) (p := 4) (idx := [true]) dstEp hk hwf rfl
  refine ⟨{ s5 with kheap := Function.update s5.kheap 4 (some (.cnode 1 (Function.update cs [true] (some dstEp)))) }, ?_, rfl⟩
  unfold createCap
  refine mem_bind_ndD (x := (σ.cdt hS, σ)) rfl (mem_bind_ndD (x := (σ.cdt, σ)) rfl ?_)
  refine mem_bind_ndD (x := ((), s3)) (mem_bind_ndD (x := (σ, σ)) rfl rfl) (mem_bind_ndD (x := ((), s4)) (doExtendedOp_memD he) ?_)
  exact mem_bind_ndD (x := ((), s5)) (mem_bind_ndD (x := (s4.isOriginalCap, s4)) rfl rfl) hc

/-- The state after the cap update, and the one with the new endpoint at `16`. -/
abbrev G1 (n : Notification) (fi : Nat) : State DetExt := { ursF n with kheap := Function.update (ursF n).kheap 4 (some (.cnode 1 (cuF fi))) }
abbrev G2 (n : Notification) (fi : Nat) : State DetExt := { G1 n fi with kheap := Function.update (G1 n fi).kheap 16 (some (.endpoint defaultEp)) }

theorem rr1_mem (σ : State DetExt) : (([16] : List ObjRef), ({ σ with kheap := Function.update σ.kheap 16 (some (.endpoint defaultEp)) } : State DetExt)) ∈
    ((retypeRegion 16 1 0 .endpointObject false : SMonad DetExt (List ObjRef)) σ).1 := by
  have e : ((List.range 1).map fun p => ptrAdd (16 : Word) (p * 2 ^ objBitsApi .endpointObject 0)) = [16] := by simp [ptrAdd]
  unfold retypeRegion
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (([16] : List ObjRef), σ)) (by rw [e]; exact Set.mem_singleton _) ?_)
  refine mem_bind_ndD (x := ((), _)) ?_ (Set.mem_singleton _)
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact mem_bind_ndD (x := (σ.kheap, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (σ.curDomain, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (Set.mem_singleton _)))

theorem G1_ref (n : Notification) (h : n = nIdle ∨ n = nAct) (c : Nat) : PasRefined aagC (G1 n c) := by
  refine pasRefined_trunc.1 (wit_refinedD (((pK_wit n h).upd 4 (cnode_wo (cuF_h c))).of_eq ?_ rfl rfl rfl))
  show Function.update (Function.update (ursK n).kheap 4 (some (.cnode 1 cuN))) 4 (some (.cnode 1 (cuF c))) = (updK (pK n) 4 (.cnode 1 (cuF c))).kheap
  simp [ursK, pK, updK, Function.update_idem]

/-- **The retype body into `hS`** on the state after the reset: one endpoint at `16`, its cap in `hS`; the outcome is `PasRefined`. -/
theorem dest_body (n : Notification) (h : n = nIdle ∨ n = nAct) : ∃ fi, ∃ s' : State DetExt,
    ((), s') ∈ ((retypeBody csSlot 16 16 .endpointObject 0 [hS] false : SMonad DetExt Unit) (ursF n)).1 ∧
    s'.kheap = Function.update (G2 n fi).kheap 4 (some (.cnode 1 (Function.update (cuF fi) [true] (some dstEp)))) ∧ PasRefined aagC s' := by
  let fi := unat ((16 : BitVec 64) + (BitVec.ofNat 64 [hS].length <<< objBitsApi .endpointObject 0) - 16)
  have k4 : (ursF n).kheap 4 = some (.cnode 1 cuN) := by simp [ursF]
  have g1 : (uCap, ursF n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ursF n)).1 := getCap_cn_memD k4 cuN_wf (by simp [cuN])
  have hset : ((), G1 n fi) ∈ ((setCap (.untypedCap false 16 (bitsOf uCap) fi) csSlot : SMonad DetExt Unit) (ursF n)).1 :=
    setCap_cnode_memD (σ := ursF n) (p := 4) (idx := [false]) _ k4 cuN_wf rfl
  have k4' : (G2 n fi).kheap 4 = some (.cnode 1 (cuF fi)) := by
    show Function.update (G1 n fi).kheap 16 (some (.endpoint defaultEp)) 4 = _
    rw [Function.update_of_ne (show (4 : ObjRef) ≠ 16 by decide)]
    exact Function.update_self (4 : ObjRef) (some (KernelObject.cnode 1 (cuF fi))) (ursF n).kheap
  obtain ⟨s', hcc, ek⟩ := cc_ex k4' (wf_updA _ cuN_wf rfl)
  have own : ∀ p : ObjRef, p ≠ 0 → aagC.objAbs p = aagC.subject := fun p hp => show (if p = 0 then ExL.hi else ExL.lo) = ExL.lo from if_neg hp
  have p2 : PasRefined aagC (G2 n fi) := (retypeRegionWith_step (aag := aagC) (bitsApi := objBitsApi) (ptr := 16) (n := 1) (oBits := 0) (ty := .endpointObject) (dev := false)
    (x := (([16] : List ObjRef), G2 n fi)) (G1_ref n h fi) (fun k hk => by obtain rfl : k = 0 := (by omega); exact own _ (by simp [ptrAdd])) (by simp [aagC, wAag]) (rr1_mem (G1 n fi))).2.1
  have facts : NewCapFacts aagC .endpointObject 0 false 16 :=
    { obj := fun o ho => by
        obtain rfl : o = 16 := by simpa [defaultCap, objRefsAc, objRefs] using ho
        exact own _ (by decide)
      untyped := fun o ho => by simp [defaultCap, untypedRange] at ho
      irq := by simp [defaultCap, capIrqsControlled]
      asid := fun a ha => by cases ha
      grant := fun r r' hc => by cases hc }
  have p3 := (createCap_step (aag := aagC) p2 (own csSlot.1 (by decide)) (own hS.1 (by decide)) facts (own 16 (by decide)) (fun hc => by cases hc) hcc).2.1
  refine ⟨fi, s', ?_, ek, p3⟩
  unfold retypeBody
  refine mem_bind_ndD (x := (uCap, ursF n)) g1 (mem_bind_ndD (x := (_, ursF n)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, ursF n)) (Set.mem_singleton _) ?_))
  refine mem_bind_ndD (x := ((), G1 n fi)) hset (mem_bind_ndD (x := (([16] : List ObjRef), G2 n fi)) (rr1_mem _) (mem_bind_ndD (x := ((), G2 n fi)) ?_ ?_))
  · unfold initArchObjects; rw [if_neg (by simp), if_neg (by simp)]; exact Set.mem_singleton _
  · exact mem_bind_ndD (x := ((), s')) hcc rfl

theorem inv_of {nt : ApiObjectType} {slots : List CslotPtr} (n : Notification) (hrc : 4 < resetChunkBits) {s' : State DetExt}
    (h : ((), s') ∈ ((retypeBody csSlot 16 16 nt 0 slots false : SMonad DetExt Unit) (ursF n)).1) :
    ((Except.ok () : Except Unit Unit), s') ∈ ((invokeUntyped (.retype csSlot true 16 16 nt 0 slots false) : PMonad DetExt Unit) (ursS n)).1 := by
  unfold invokeUntyped
  refine mem_bindE_okD (s' := ursF n) (a := ()) ?_ (mem_liftED h)
  unfold NonDetE.whenE
  rw [if_pos rfl]
  exact urs_reset n hrc

theorem G1_k0 (n : Notification) (c : Nat) : (G1 n c).kheap 0 = some (.notification n) := by
  show Function.update (Function.update (ursK n).kheap 4 (some (.cnode 1 cuN))) 4 (some (.cnode 1 (cuF c))) 0 = _
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  simp [ursK, updK_kheap, jS_kheap, jK, fBase]

theorem k0_diff {s t : State DetExt} (hs : s.kheap 0 = some (.notification nIdle)) (ht : t.kheap 0 = some (.notification nAct)) : s ≠ t := fun h =>
  pair_ne (KernelObject.notification.inj (Option.some.inj (hs.symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans ht))))

/-- **(a) `reset = true` with a real destination slot**: both runs create an endpoint at `16` and put its cap in `hS`. -/
theorem dest_witness (hrc : 4 < resetChunkBits) :
    let i : Invocation := .invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [hS] false)
    PolicyWfNI aagC ∧ RstPre aagC (fun σ => aagC.canRead σ.curSc) i (ursS nIdle) ∧ RstPre aagC (fun σ => aagC.canRead σ.curSc) i (ursS nAct) ∧ ursS nIdle ≠ ursS nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [hS] false) : PMonad DetExt Unit) (ursS nIdle)).1 ∧
      y ∈ ((invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [hS] false) : PMonad DetExt Unit) (ursS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 ∧ x.2 ≠ y.2 ∧
      x.2.kheap 16 = some (.endpoint defaultEp) ∧ capsOfState x.2 hS = some dstEp := by
  intro i
  obtain ⟨wf, p0, p1, ne0, -, -, rI, rA, q0, q1, -⟩ := urs_witness hrc
  have ok : UtOk aagC (.retype csSlot true 16 16 .endpointObject 0 [hS] false) := ⟨p0.1.1, fun d hd => by obtain rfl := List.mem_singleton.1 hd; exact ⟨p0.1.1, rfl⟩⟩
  obtain ⟨fi, s', hs, es, ps⟩ := dest_body nIdle (Or.inl rfl)
  obtain ⟨fi', t', ht, et, pt⟩ := dest_body nAct (Or.inr rfl)
  have rr := retypeBody_rr aagC ExL.lo rI rA ok.1 ok.2 (CdtLab.ofPas q0 gD_policyWfNI) (CdtLab.ofPas q1 gD_policyWfNI) (fun a h => by cases h) hs ht
  have k0 : ∀ n fi (u : State DetExt), u.kheap = Function.update (G2 n fi).kheap 4 (some (.cnode 1 (Function.update (cuF fi) [true] (some dstEp)))) → u.kheap 0 = some (.notification n) :=
    fun n fi u e => by
      rw [e, Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide)]
      show Function.update (G1 n fi).kheap 16 (some (.endpoint defaultEp)) 0 = _
      rw [Function.update_of_ne (show (0 : ObjRef) ≠ 16 by decide)]
      exact G1_k0 n fi
  have k4 : s'.kheap 4 = some (.cnode 1 (Function.update (cuF fi) [true] (some dstEp))) := by rw [es]; exact Function.update_self ..
  have cap : capsOfState s' hS = some dstEp :=
    (getCap_memC (getCap_cn_memD k4 (wf_updA _ (wf_updA _ cuN_wf rfl) rfl) (Function.update_self ..) : (dstEp, s') ∈ ((getCap hS : SMonad DetExt Cap) s').1)).1
  have k16 : s'.kheap 16 = some (.endpoint defaultEp) := by
    rw [es, Function.update_of_ne (show (16 : ObjRef) ≠ 4 by decide)]
    exact Function.update_self (16 : ObjRef) (some (KernelObject.endpoint defaultEp)) (G1 nIdle fi).kheap
  exact ⟨wf, ⟨ok, p0.2⟩, ⟨ok, p1.2⟩, ne0, (.ok (), s'), (.ok (), t'), inv_of _ hrc hs, inv_of _ hrc ht, rfl, rr.1, rr.2, ps, pt, k0_diff (k0 _ _ _ es) (k0 _ _ _ et), k16, cap⟩

/-- **(b) an architecture type with `reset = true`**, no destination slots (see the module docstring for the limit). -/
theorem archReset_witness (hrc : 4 < resetChunkBits) :
    let i : Invocation := .invokeUntyped (.retype csSlot true 16 16 (.archObject .vcpuObj) 0 [] false)
    PolicyWfNI aagC ∧ ArchRtPre aagC (fun σ => aagC.canRead σ.curSc) i (ursS nIdle) ∧ ArchRtPre aagC (fun σ => aagC.canRead σ.curSc) i (ursS nAct) ∧ ursS nIdle ≠ ursS nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped (.retype csSlot true 16 16 (.archObject .vcpuObj) 0 [] false) : PMonad DetExt Unit) (ursS nIdle)).1 ∧
      y ∈ ((invokeUntyped (.retype csSlot true 16 16 (.archObject .vcpuObj) 0 [] false) : PMonad DetExt Unit) (ursS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 ∧ x.2 ≠ y.2 := by
  intro i
  obtain ⟨wf, p0, p1, ne0, -, -, rI, rA, q0, q1, -⟩ := urs_witness hrc
  have ok : UtOk aagC (.retype csSlot true 16 16 (.archObject .vcpuObj) 0 [] false) := ⟨p0.1.1, fun d hd => by simp at hd⟩
  have rb : ∀ n, ∃ fi, ((), G1 n fi) ∈ ((retypeBody csSlot 16 16 (.archObject .vcpuObj) 0 [] false : SMonad DetExt Unit) (ursF n)).1 := fun n => by
    have k4 : (ursF n).kheap 4 = some (.cnode 1 cuN) := by simp [ursF]
    have g1 : (uCap, ursF n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ursF n)).1 := getCap_cn_memD k4 cuN_wf (by simp [cuN])
    refine ⟨unat ((16 : BitVec 64) + (BitVec.ofNat 64 ([] : List CslotPtr).length <<< objBitsApi (.archObject .vcpuObj) 0) - 16), ?_⟩
    refine mem_bind_ndD (x := (uCap, ursF n)) g1 (mem_bind_ndD (x := (_, ursF n)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, ursF n)) (Set.mem_singleton _) ?_))
    refine mem_bind_ndD (x := ((), _)) (setCap_cnode_memD (σ := ursF n) (p := 4) (idx := [false]) _ k4 cuN_wf rfl) ?_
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
  have rr := retypeBody_rr_any aagC ExL.lo rI rA ok.1 ok.2 (CdtLab.ofPas q0 gD_policyWfNI) (CdtLab.ofPas q1 gD_policyWfNI) rfl hs ht
  exact ⟨wf, ⟨ok, p0.2.2.1, rfl, fun _ => ⟨ok, p0.2⟩⟩, ⟨ok, p1.2.2.1, rfl, fun _ => ⟨ok, p1.2⟩⟩, ne0, (.ok (), G1 nIdle c), (.ok (), G1 nAct c'), inv_of _ hrc hs, inv_of _ hrc ht,
    rfl, rr.1, rr.2, G1_ref _ (Or.inl rfl) _, G1_ref _ (Or.inr rfl) _, k0_diff (G1_k0 _ _) (G1_k0 _ _)⟩

end

end Fl4ProofsA64.P4
