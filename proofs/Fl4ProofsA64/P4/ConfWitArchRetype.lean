/-
P4 (DESIGN.md §9), confidentiality **C9 chunk 2b: retype of a real architecture object** (policy `gD`, `PolicyWfNI`).
`invokeUntyped (.retype csSlot false 4096 4096 smallPageObj 0 [hS] false)` on the pair `ckS nIdle` / `ckS nAct` (the untyped cap covers `4096..8191`):
one `2^12`-byte small page is created at `4096` (`retypeRegion`), `initArchObjects` runs its `cleanCacheRange_RAM`, and its frame cap is created in the
real, non-empty destination slot `hS`. Both runs keep `PasRefined`, stay `ReadsEquiv` / `AffectsEquiv` and end different. No premise ([J]/[P]/[W]): `reset = false`.
-/
import Fl4ProofsA64.P4.ConfWitArchChunk
import Fl4ProofsA64.P4.ConfWitUntypedDest

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

abbrev rtT : ApiObjectType := .archObject .smallPageObj
abbrev rtC : Cap := defaultCap rtT 4096 0 false
def cuG (fi : Nat) : CnodeContents := Function.update ckCu [false] (some (.untypedCap false 4096 12 fi))

theorem cuG_h (fi : Nat) : ∀ l c, cuG fi l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c := fun l c hc => by
  simp only [cuG, ckCu, Function.update_apply, csF] at hc
  split_ifs at hc
  all_goals first
    | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
    | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
    | (cases hc; exact Or.inl rfl)
    | (cases hc)

abbrev rtG1 (n : Notification) (fi : Nat) : State DetExt := { ckS n with kheap := Function.update (ckS n).kheap 4 (some (.cnode 1 (cuG fi))) }
abbrev rtG2 (n : Notification) (fi : Nat) : State DetExt := { rtG1 n fi with kheap := Function.update (rtG1 n fi).kheap 4096 (some (defaultObject rtT false 0 (rtG1 n fi).curDomain)) }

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

theorem rtG1_k0 (n : Notification) (fi : Nat) : (rtG1 n fi).kheap 0 = some (.notification n) := by
  show Function.update (ckS n).kheap 4 (some (.cnode 1 (cuG fi))) 0 = _
  rw [Function.update_of_ne (by decide)]
  show (ckK n).kheap 0 = _
  simp [ckK, updK_kheap, jS_kheap, jK, fBase]

theorem rtG1_ref (n : Notification) (h : n = nIdle ∨ n = nAct) (fi : Nat) : PasRefined aagC (rtG1 n fi) := by
  refine pasRefined_trunc.1 (wit_refinedD (((ckK_wit n h).upd 4 (cnode_wo (cuG_h fi))).of_eq ?_ rfl rfl rfl))
  show Function.update (ckK n).kheap 4 _ = (updK (ckK n) 4 (.cnode 1 (cuG fi))).kheap
  simp [updK_kheap]

/-- **The retype body into `hS`**: a small page at `4096`, its cap in `hS`; the outcome is `PasRefined`. -/
theorem rt_body (n : Notification) (h : n = nIdle ∨ n = nAct) : ∃ fi, ∃ s' : State DetExt,
    ((), s') ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) (ckS n)).1 ∧
    s'.kheap = Function.update (rtG2 n fi).kheap 4 (some (.cnode 1 (Function.update (cuG fi) [true] (some rtC)))) ∧ PasRefined aagC s' := by
  let fi := unat ((4096 : BitVec 64) + (BitVec.ofNat 64 [hS].length <<< objBitsApi rtT 0) - 4096)
  have g1 : (Cap.untypedCap false 4096 12 512, ckS n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ckS n)).1 := getCap_cn_memD (ckS_k4 n) ckCu_wf (by simp [ckCu])
  have hset : ((), rtG1 n fi) ∈ ((setCap (.untypedCap false 4096 12 fi) csSlot : SMonad DetExt Unit) (ckS n)).1 :=
    setCap_cnode_memD (σ := ckS n) (p := 4) (idx := [false]) _ (ckS_k4 n) ckCu_wf rfl
  obtain ⟨ms, hi⟩ := rt_init (rtG2 n fi)
  have own : ∀ p : ObjRef, p ≠ 0 → aagC.objAbs p = aagC.subject := fun p hp => show (if p = 0 then ExL.hi else ExL.lo) = ExL.lo from if_neg hp
  have p2 : PasRefined aagC (rtG2 n fi) := (retypeRegionWith_step (aag := aagC) (bitsApi := objBitsApi) (ptr := 4096) (n := 1) (oBits := 0) (ty := rtT) (dev := false)
    (x := (([4096] : List ObjRef), rtG2 n fi)) (rtG1_ref n h fi) (fun k hk => by obtain rfl : k = 0 := (by omega); exact own _ (by simp [ptrAdd])) (by simp [aagC, wAag]) (rt_rr (rtG1 n fi))).2.1
  have p2' : PasRefined aagC { rtG2 n fi with machineState := ms } := (MOnly.step p2 (initArchObjects_MOnly hi)).2.1
  have k4' : (rtG2 n fi).kheap 4 = some (.cnode 1 (cuG fi)) := by
    show Function.update (rtG1 n fi).kheap 4096 (some (defaultObject rtT false 0 (rtG1 n fi).curDomain)) 4 = _
    rw [Function.update_of_ne (show (4 : ObjRef) ≠ 4096 by decide)]
    exact Function.update_self (4 : ObjRef) (some (KernelObject.cnode 1 (cuG fi))) (ckS n).kheap
  obtain ⟨s', hcc, ek⟩ := cc_ex2 (σ := { rtG2 n fi with machineState := ms }) rtT 0 4096 k4' (wf_updA _ ckCu_wf rfl)
  have facts : NewCapFacts aagC rtT 0 false 4096 :=
    { obj := fun o ho => by
        refine own _ (fun h0 => ?_)
        subst h0
        simp [defaultCap, archDefaultCap, objRefsAc, archObjRefsAc, ptrRange, pageBitsForSize] at ho <;> first | exact absurd ho.1 (by decide) | bv_omega
      untyped := fun o ho => by simp [defaultCap, archDefaultCap, untypedRange] at ho
      irq := by simp [defaultCap, archDefaultCap, capIrqsControlled]
      asid := fun a ha => by simp [defaultCap, archDefaultCap] at ha; subst ha; simp [acapAsid]
      grant := fun r r' hc => by cases hc }
  have p3 := (createCap_step (aag := aagC) p2' (own csSlot.1 (by decide)) (own hS.1 (by decide)) facts (own 4096 (by decide)) (fun hc => by cases hc) hcc).2.1
  refine ⟨fi, s', ?_, ek, p3⟩
  unfold retypeBody
  refine mem_bind_ndD (x := (Cap.untypedCap false 4096 12 512, ckS n)) g1 (mem_bind_ndD (x := (_, ckS n)) (Set.mem_singleton _) (mem_bind_ndD (x := (_, ckS n)) (Set.mem_singleton _) ?_))
  exact mem_bind_ndD (x := ((), rtG1 n fi)) hset (mem_bind_ndD (x := (([4096] : List ObjRef), rtG2 n fi)) (rt_rr _) (mem_bind_ndD (x := ((), { rtG2 n fi with machineState := ms })) hi (mem_bind_ndD (x := ((), s')) hcc rfl)))

theorem rt_inv {n : Notification} {s' : State DetExt} (h : ((), s') ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) (ckS n)).1) :
    ((Except.ok () : Except Unit Unit), s') ∈ ((invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS n)).1 := by
  unfold invokeUntyped
  refine mem_bindE_okD (s' := ckS n) (a := ()) ?_ (mem_liftED h)
  unfold NonDetE.whenE
  rw [if_neg (by simp)]
  first | exact Set.mem_singleton _ | exact mem_of_runD (run_returnOkD _ _)

/-- **The witness** (no premise): both runs retype a small page into `hS`, are related, keep `PasRefined`, and end different, with the frame cap in `hS`. -/
theorem rt_witness :
    let i : Invocation := .invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false)
    PolicyWfNI aagC ∧ ArchRtPre aagC (fun σ => aagC.canRead σ.curSc) i (ckS nIdle) ∧ ArchRtPre aagC (fun σ => aagC.canRead σ.curSc) i (ckS nAct) ∧ ckS nIdle ≠ ckS nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS nIdle)).1 ∧
      y ∈ ((invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (ckS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 ∧ x.2 ≠ y.2 ∧
      capsOfState x.2 hS = some rtC ∧ capsOfState y.2 hS = some rtC := by
  intro i
  have own : aagC.objAbs 4 = aagC.subject := by simp [aagC, wAag]
  have ref : ∀ n, (n = nIdle ∨ n = nAct) → PasRefined aagC (ckS n) := fun n h => pasRefined_trunc.1 (wit_refinedD ((ckK_wit n h).of_eq rfl rfl rfl rfl))
  have ok : UtOk aagC (.retype csSlot false 4096 4096 rtT 0 [hS] false) := ⟨canRead_of_owned own, fun d hd => by
    obtain rfl := List.mem_singleton.1 hd; exact ⟨canRead_of_owned own, by simp [csSlot, hS]⟩⟩
  have pre : ∀ n, (n = nIdle ∨ n = nAct) → ArchRtPre aagC (fun σ => aagC.canRead σ.curSc) i (ckS n) := fun n h => ⟨ok, ref n h, rfl, fun hr => by cases hr⟩
  have ne : ∀ a b : State DetExt, a.kheap 0 = some (.notification nIdle) → b.kheap 0 = some (.notification nAct) → a ≠ b := fun _ _ => k0_diff
  have k0 : ∀ n, (ckS n).kheap 0 = some (.notification n) := fun n => by show (ckK n).kheap 0 = _; simp [ckK, updK_kheap, jS_kheap, jK, fBase]
  obtain ⟨c, s', hs, es, ps⟩ := rt_body nIdle (Or.inl rfl)
  obtain ⟨c', t', ht, et, pt⟩ := rt_body nAct (Or.inr rfl)
  have rr := retypeBody_rr_any aagC ExL.lo ckS_pair.1 ckS_pair.2 (canRead_of_owned own) ok.2 (CdtLab.ofPas (ref _ (Or.inl rfl)) gD_policyWfNI) (CdtLab.ofPas (ref _ (Or.inr rfl)) gD_policyWfNI) rfl hs ht
  have hk0 : ∀ n fi (u : State DetExt), u.kheap = Function.update (rtG2 n fi).kheap 4 (some (.cnode 1 (Function.update (cuG fi) [true] (some rtC)))) → u.kheap 0 = some (.notification n) :=
    fun n fi u e => by
      rw [e, Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide)]
      show Function.update (rtG1 n fi).kheap 4096 (some (defaultObject rtT false 0 (rtG1 n fi).curDomain)) 0 = _
      rw [Function.update_of_ne (show (0 : ObjRef) ≠ 4096 by decide)]
      exact rtG1_k0 n fi
  have cap : ∀ {n fi} {u : State DetExt}, u.kheap = Function.update (rtG2 n fi).kheap 4 (some (.cnode 1 (Function.update (cuG fi) [true] (some rtC)))) → capsOfState u hS = some rtC := fun {n fi u} e =>
    (getCap_memC (getCap_cn_memD (by rw [e]; exact Function.update_self ..) (wf_updA _ (wf_updA _ ckCu_wf rfl) rfl) (Function.update_self ..) : (rtC, u) ∈ ((getCap hS : SMonad DetExt Cap) u).1)).1
  exact ⟨gD_policyWfNI, pre _ (Or.inl rfl), pre _ (Or.inr rfl), ne _ _ (k0 _) (k0 _), (.ok (), s'), (.ok (), t'), rt_inv hs, rt_inv ht, rfl, rr.1, rr.2, ps, pt,
    ne _ _ (hk0 _ _ _ es) (hk0 _ _ _ et), cap es, cap et⟩

end

end Fl4ProofsA64.P4
