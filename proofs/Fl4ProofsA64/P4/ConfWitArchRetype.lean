/-
P4 (DESIGN.md §9), confidentiality **C9 chunk 2b: reset and retype of a real architecture object** (policy `gD`, `PolicyWfNI`).
`invokeUntyped (.retype csSlot true 4096 4096 smallPageObj 0 [hS] false)` on the pair `ckS nIdle` / `ckS nAct` (the untyped cap covers `4096..8191`): the two-chunk reset of
`ConfWitArchChunk`, then one `2^12`-byte small page at `4096` (`retypeRegion`), `initArchObjects` (`cleanCacheRange_RAM`) and its frame cap created in the real destination slot `hS`.
Both runs keep `PasRefined`, stay `ReadsEquiv` / `AffectsEquiv` and end different. Premise `hrc` [P] (`resetChunkBits = 8`; `kernelConfig` is opaque). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfWitArchChunk
import Fl4ProofsA64.P4.ConfWitUntypedDest

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev rtT : ApiObjectType := .archObject .smallPageObj
abbrev rtC : Cap := defaultCap rtT 4096 0 false
/-- `createCap` of the new object into `hS` has an outcome. -/
theorem cc_ex2 {σ : State DetExt} {cs : CnodeContents} (ty : ApiObjectType) (bits : Nat) (oref : ObjRef) (hk : σ.kheap 4 = some (.cnode 1 cs)) (hwf : wellFormedCnodeN 1 cs) :
    ∃ s' : State DetExt, ((), s') ∈ ((createCap ty bits csSlot false (hS, oref) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = Function.update σ.kheap 4 (some (.cnode 1 (Function.update cs [true] (some (defaultCap ty oref bits false))))) := by
  let s3 : State DetExt := { σ with cdt := Function.update σ.cdt hS (some csSlot) }
  have ex : NEat (createCapExt csSlot hS (σ.cdt hS) : NonDet DetState Unit) s3 := by
    unfold createCapExt
    exact NEat.bind_of () _ (updateCdtList_memD s3 _) ⟨_, updateCdtList_memD _ _⟩
  obtain ⟨⟨u, e⟩, he⟩ := ex
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap hS true }
  have hc := setCap_cnode_memD (σ := s5) (p := 4) (idx := [true]) (defaultCap ty oref bits false) hk hwf rfl
  refine ⟨{ s5 with kheap := Function.update s5.kheap 4 (some (.cnode 1 (Function.update cs [true] (some (defaultCap ty oref bits false))))) }, ?_, rfl⟩
  unfold createCap
  refine mem_bind_ndD (x := (σ.cdt hS, σ)) rfl (mem_bind_ndD (x := (σ.cdt, σ)) rfl ?_)
  refine mem_bind_ndD (x := ((), s3)) (mem_bind_ndD (x := (σ, σ)) rfl rfl) (mem_bind_ndD (x := ((), s4)) (doExtendedOp_memD he) ?_)
  exact mem_bind_ndD (x := ((), s5)) (mem_bind_ndD (x := (s4.isOriginalCap, s4)) rfl rfl) hc

/-- The small page is created at `4096` (one object, default object of the current domain). -/
theorem rt_rr (σ : State DetExt) : (([4096] : List ObjRef), ({ σ with kheap := Function.update σ.kheap 4096 (some (defaultObject rtT false 0 σ.curDomain)) } : State DetExt)) ∈
    ((retypeRegion 4096 1 0 rtT false : SMonad DetExt (List ObjRef)) σ).1 := by
  have e : ((List.range 1).map fun p => ptrAdd (4096 : Word) (p * 2 ^ objBitsApi rtT 0)) = [4096] := by simp [ptrAdd]
  unfold retypeRegion
  refine mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (([4096] : List ObjRef), σ)) (by rw [e]; exact Set.mem_singleton _) ?_)
  refine mem_bind_ndD (x := ((), _)) ?_ (Set.mem_singleton _)
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact mem_bind_ndD (x := (σ.kheap, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (σ.curDomain, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (Set.mem_singleton _)))

/-- `initArchObjects` of the page: one `cleanCacheRange_RAM`, a change of the machine state only. -/
theorem rt_init (σ : State DetExt) : ∃ ms, ((), ({ σ with machineState := ms } : State DetExt)) ∈ ((initArchObjects rtT false 4096 1 0 [4096] : SMonad DetExt Unit) σ).1 := by
  obtain ⟨⟨u, m⟩, h⟩ := ml_ex (cleanCacheRange_RAMImpl 4096 (4096 + mask (vsApiobjSize rtT)) (addrFromPPtr 4096)) σ.machineState
  cases u
  refine ⟨m, ?_⟩
  unfold initArchObjects
  rw [if_pos (by simp)]
  exact mem_bind_ndD (x := ((), { σ with machineState := m })) (doMachineOp_mem_rev (σ := σ) (mop := cleanCacheRange_RAM 4096 (4096 + mask (vsApiobjSize rtT)) (addrFromPPtr 4096)) h) rfl


theorem ownA (p : ObjRef) (hp : p ≠ 0) : aagC.objAbs p = aagC.subject := show (if p = 0 then ExL.hi else ExL.lo) = ExL.lo from if_neg hp

theorem ckS_ref (n : Notification) (h : n = nIdle ∨ n = nAct) : PasRefined aagC (ckS n) :=
  pasRefined_trunc.1 (wit_refinedD ((ckK_wit n h).of_eq rfl rfl rfl rfl))

theorem ckS_k0 (n : Notification) : (ckS n).kheap 0 = some (.notification n) := by
  show (ckK n).kheap 0 = _
  simp [ckK, updK_kheap, jS_kheap, jK, fBase]

theorem rt_facts : NewCapFacts aagC rtT 0 false 4096 :=
  { obj := fun o ho => by
      refine ownA _ (fun h0 => ?_)
      subst h0
      simp [defaultCap, archDefaultCap, objRefsAc, archObjRefsAc, ptrRange, pageBitsForSize] at ho <;> first | exact absurd ho.1 (by decide) | bv_omega
    untyped := fun o ho => by simp [defaultCap, archDefaultCap, untypedRange] at ho
    irq := by simp [defaultCap, archDefaultCap, capIrqsControlled]
    asid := fun a ha => by simp [defaultCap, archDefaultCap] at ha; subst ha; simp [acapAsid]
    grant := fun r r' hc => by cases hc }

/-- **The retype body** from any state whose source slot holds the untyped cap: an outcome with the frame cap in `hS`, object `0` kept. -/
theorem rt_body (σ : State DetExt) (cs : CnodeContents) (f : Nat) (hk : σ.kheap 4 = some (.cnode 1 cs)) (hwf : wellFormedCnodeN 1 cs)
    (hcs : cs [false] = some (.untypedCap false 4096 12 f)) : ∃ s' : State DetExt,
    ((), s') ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) σ).1 ∧ s'.kheap 0 = σ.kheap 0 ∧ capsOfState s' hS = some rtC := by
  have g1 : (Cap.untypedCap false 4096 12 f, σ) ∈ ((getCap csSlot : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk hwf hcs
  let fi := unat ((4096 : BitVec 64) + (BitVec.ofNat 64 [hS].length <<< objBitsApi rtT 0) - 4096)
  let cs1 := Function.update cs [false] (some (.untypedCap false 4096 12 fi))
  let H1 : State DetExt := { σ with kheap := Function.update σ.kheap 4 (some (.cnode 1 cs1)) }
  let H2 : State DetExt := { H1 with kheap := Function.update H1.kheap 4096 (some (defaultObject rtT false 0 H1.curDomain)) }
  have hset : ((), H1) ∈ ((setCap (.untypedCap false 4096 12 fi) csSlot : SMonad DetExt Unit) σ).1 :=
    setCap_cnode_memD (σ := σ) (p := 4) (idx := [false]) _ hk hwf rfl
  obtain ⟨ms, hi⟩ := rt_init H2
  have k4' : ({ H2 with machineState := ms } : State DetExt).kheap 4 = some (.cnode 1 cs1) := by
    show Function.update H1.kheap 4096 (some (defaultObject rtT false 0 H1.curDomain)) 4 = _
    rw [Function.update_of_ne (show (4 : ObjRef) ≠ 4096 by decide)]
    exact Function.update_self (4 : ObjRef) _ σ.kheap
  obtain ⟨s', hcc, ek⟩ := cc_ex2 (σ := { H2 with machineState := ms }) rtT 0 4096 k4' (wf_updA _ hwf rfl)
  have k4 : s'.kheap 4 = some (.cnode 1 (Function.update cs1 [true] (some rtC))) := by rw [ek]; exact Function.update_self ..
  refine ⟨s', ?_, ?_, (getCap_memC (getCap_cn_memD k4 (wf_updA _ (wf_updA _ hwf rfl) rfl) (Function.update_self ..) : (rtC, s') ∈ ((getCap hS : SMonad DetExt Cap) s').1)).1⟩
  · unfold retypeBody
    refine mem_bind_ndD (x := (Cap.untypedCap false 4096 12 f, σ)) g1 (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) ?_))
    exact mem_bind_ndD (x := ((), H1)) hset (mem_bind_ndD (x := (([4096] : List ObjRef), H2)) (rt_rr _) (mem_bind_ndD (x := ((), { H2 with machineState := ms })) hi (mem_bind_ndD (x := ((), s')) hcc rfl)))
  · rw [ek, Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide)]
    show Function.update H1.kheap 4096 (some (defaultObject rtT false 0 H1.curDomain)) 0 = _
    rw [Function.update_of_ne (show (0 : ObjRef) ≠ 4096 by decide)]
    exact Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide) (some (KernelObject.cnode 1 cs1)) σ.kheap

/-- The body keeps `PasRefined` (`untypedBody_step`). -/
theorem rt_step {σ s' : State DetExt} (hp : PasRefined aagC σ) {f : Nat} (hc : capsOfState σ csSlot = some (.untypedCap false 4096 12 f))
    (h : ((), s') ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) σ).1) : PasRefined aagC s' := by
  refine (untypedBody_step (aag := aagC) (bitsApi := objBitsApi) (σ := σ) (srcSlot := csSlot) (base := 4096) (retypeBase := 4096) (newType := rtT) (objSz := 0)
    (slots := [hS]) (isDevice := false) (x := ((), s')) hp (ownA 4 (by decide)) (bits := 12) (fun c hc' => ⟨f, by rw [hc] at hc'; exact (Option.some.inj hc').symm⟩) ?_
    (by simp [aagC, wAag]) ?_ ?_ ?_ h).2
  · intro x h1 h2
    exact ownA _ (fun h0 => by subst h0; simp at h1)
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ownA _ (by simp [ptrAdd])
  · intro d hd
    obtain rfl := List.mem_singleton.1 hd
    exact ownA _ (by decide)
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    have e : ptrAdd (4096 : Word) (0 * 2 ^ objBitsApi rtT 0) = (4096 : Word) := by simp [ptrAdd]
    rw [e]
    exact rt_facts

/-- The reset then the body on `ckS n`: both outcomes, with their facts. -/
theorem rt_run (hrc : resetChunkBits = 8) (n : Notification) (h : n = nIdle ∨ n = nAct) : ∃ s1 s2 : State DetExt,
    ((Except.ok () : Except Unit Unit), s1) ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ckS n)).1 ∧
    ((), s2) ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) s1).1 ∧
    s1.archState.armCurrentVcpu = none ∧ PasRefined aagC s1 ∧ PasRefined aagC s2 ∧ s2.kheap 0 = some (.notification n) ∧ capsOfState s2 hS = some rtC := by
  obtain ⟨s1, hr, k0, av, k4⟩ := ck_run hrc n
  have cap : capsOfState (ckS n) csSlot = some (.untypedCap false 4096 12 512) :=
    (getCap_memC (getCap_cn_memD (ckS_k4 n) ckCu_wf (by simp [ckCu]) : (Cap.untypedCap false 4096 12 512, ckS n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ckS n)).1)).1
  have p1 : PasRefined aagC s1 := (resetUntypedCap_step (ckS_ref n h) (ownA 4 (by decide)) cap ⟨by decide, by decide, by decide⟩ (by rw [hrc]; decide) hr).2
  have wf : wellFormedCnodeN 1 (Function.update (Function.update ckCu [false] (some (.untypedCap false 4096 12 256))) [false] (some (.untypedCap false 4096 12 0))) :=
    wf_updA _ (wf_updA _ ckCu_wf rfl) rfl
  obtain ⟨s2, hb, k0', cp⟩ := rt_body s1 _ 0 k4 wf (Function.update_self ..)
  have c1 : capsOfState s1 csSlot = some (.untypedCap false 4096 12 0) :=
    (getCap_memC (getCap_cn_memD k4 wf (Function.update_self ..) : (Cap.untypedCap false 4096 12 0, s1) ∈ ((getCap csSlot : SMonad DetExt Cap) s1).1)).1
  exact ⟨s1, s2, hr, hb, by rw [av]; rfl, p1, rt_step p1 c1 hb, by rw [k0', k0]; exact ckS_k0 n, cp⟩

theorem rt_inv {n : Notification} {s1 s2 : State DetExt} (hr : ((Except.ok () : Except Unit Unit), s1) ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ckS n)).1)
    (h : ((), s2) ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) s1).1) :
    ((Except.ok () : Except Unit Unit), s2) ∈ ((invokeUntyped (.retype csSlot true 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS n)).1 := by
  unfold invokeUntyped
  refine mem_bindE_okD (s' := s1) (a := ()) ?_ (mem_liftED h)
  unfold NonDetE.whenE
  rw [if_pos rfl]
  exact hr

/-- **The witness** (premise `hrc` [P]): reset (two chunks) then a real small-page retype into `hS`; the runs are related, keep `PasRefined`, end different, with the frame cap in `hS`. -/
theorem rtReset_witness (hrc : resetChunkBits = 8) :
    PolicyWfNI aagC ∧ PasRefined aagC (ckS nIdle) ∧ PasRefined aagC (ckS nAct) ∧ ckS nIdle ≠ ckS nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped (.retype csSlot true 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS nIdle)).1 ∧
      y ∈ ((invokeUntyped (.retype csSlot true 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 ∧ x.2 ≠ y.2 ∧
      capsOfState x.2 hS = some rtC ∧ capsOfState y.2 hS = some rtC := by
  have own : aagC.objAbs 4 = aagC.subject := ownA 4 (by decide)
  have rc : aagC.canRead 6 := canRead_of_owned (by simp [aagC, wAag])
  have dest : ∀ d ∈ [hS], aagC.canRead d.1 ∧ aagC.objAbs csSlot.1 = aagC.objAbs d.1 := fun d hd => by
    obtain rfl := List.mem_singleton.1 hd; exact ⟨canRead_of_owned own, by simp [csSlot, hS]⟩
  obtain ⟨s1, s2, hr, hb, av, p1, p2, k0, cp⟩ := rt_run hrc nIdle (Or.inl rfl)
  obtain ⟨t1, t2, gr, gb, bv, q1, q2, l0, cq⟩ := rt_run hrc nAct (Or.inr rfl)
  have r1 := resetUntypedCap_rr aagC ExL.lo ckS_pair.1 ckS_pair.2 (p := 4) (cref := [false]) (canRead_of_owned own) rc _ hr _ gr
  have r2 := retypeBody_rr_any aagC ExL.lo r1.2.1 r1.2.2 (canRead_of_owned own) dest (CdtLab.ofPas p1 gD_policyWfNI) (CdtLab.ofPas q1 gD_policyWfNI) av hb gb
  exact ⟨gD_policyWfNI, ckS_ref _ (Or.inl rfl), ckS_ref _ (Or.inr rfl), fun h => pair_ne (KernelObject.notification.inj (Option.some.inj ((ckS_k0 nIdle).symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans (ckS_k0 nAct))))),
    (.ok (), s2), (.ok (), t2), rt_inv hr hb, rt_inv gr gb, rfl, r2.1, r2.2, p2, q2, k0_diff k0 l0, cp, cq⟩

end

end Fl4ProofsA64.P4
