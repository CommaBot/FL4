/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 Untyped witness, a real destination slot**: on the pair `xwu_S 0 / 1` of `ConfWitUtX`, the
endpoint retype now has the destination slot `(xwp_t1, tcbCnodeIndex 1)`, so `createCap` really runs (`setCdt`, the extended CDT-list
operation, `setOriginal`, `setCap`) and the heap, the CDT and the cap table change. The exit states are `PasRefined` (by the access-control
step lemma `untypedBody_step`), differ, and are `ReadsEquivX` and `AffectsEquivX`. Case (iii) (small reset + retype) stays out: the chunked
reset's `preemptionPoint` is opaque behind `irqOracle`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitUtX
import Fl4Proofs.P4.AcUtBody

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwa_dst : CslotPtr := (xwp_t1, tcbCnodeIndex 1)
def xwa_run : SMonad DetExt Unit := retypeBody xwu_slot xwu_base xwu_base .endpointObject 4 [xwa_dst] false

theorem xwa_body : (xwa_run : SMonad DetExt Unit) = untypedBody objBitsApi xwu_slot xwu_base xwu_base .endpointObject 4 [xwa_dst] false := by
  unfold xwa_run retypeBody untypedBody
  rw [retypeRegionWith_objBitsApi]

theorem sc0 {σ : State DetExt} {T : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb T)) (c : Cap) :
    ((), updHeap σ xwp_t1 (.tcb { T with tcbCtable := c })) ∈ ((setCap c xwu_slot : SMonad DetExt Unit) σ).1 := by
  unfold setCap xwu_slot
  refine bi (.tcb T, σ) (goi hk) ?_
  dsimp only
  rw [if_pos rfl]
  exact bi (_, σ) (pi _) (soi hk rfl)

theorem sc1 {σ : State DetExt} {T : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb T)) (c : Cap) :
    ((), updHeap σ xwp_t1 (.tcb { T with tcbVtable := c })) ∈ ((setCap c xwa_dst : SMonad DetExt Unit) σ).1 := by
  have n01 : tcbCnodeIndex 1 ≠ tcbCnodeIndex 0 := by decide
  unfold setCap xwa_dst
  refine bi (.tcb T, σ) (goi hk) ?_
  dsimp only
  rw [if_neg n01, if_pos rfl]
  exact bi (_, σ) (pi _) (soi hk rfl)

theorem udl (σ : State DetExt) (f : CdtList → CdtList) :
    ((), cdtListUpdate (fun _ => f (cdtList σ)) σ) ∈ ((updateCdtList f : NonDet DetState Unit) σ).1 := by
  unfold updateCdtList setCdtList
  exact ⟨(cdtList σ, σ), Set.mem_singleton _, ⟨(σ, σ), Set.mem_singleton _, Set.mem_singleton _⟩⟩

theorem deo {σ σ'' : State DetExt} {eop : NonDet DetState Unit} (h : ((), σ'') ∈ (eop σ).1) :
    ((), { σ with exst := σ''.exst }) ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1 :=
  ⟨(σ, σ), Set.mem_singleton _, ⟨(((), σ''), σ), ⟨h, rfl⟩, rfl⟩⟩

/-- `createCap` of the new endpoint into `xwa_dst` runs; only the thread's `tcbVtable` changes in the heap. -/
theorem cc_ex {σ : State DetExt} {T : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb T)) :
    ∃ s' : State DetExt, ((), s') ∈ ((createCap .endpointObject 4 xwu_slot false (xwa_dst, xwu_base) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = Function.update σ.kheap xwp_t1 (some (.tcb { T with tcbVtable := defaultCap .endpointObject xwu_base 4 false })) := by
  let s3 : State DetExt := { σ with cdt := Function.update σ.cdt xwa_dst (some xwu_slot) }
  obtain ⟨⟨u, e⟩, he⟩ : ∃ y, y ∈ ((createCapExt xwu_slot xwa_dst (σ.cdt xwa_dst) : NonDet DetState Unit) s3).1 := by
    unfold createCapExt
    exact ⟨_, ⟨((), cdtListUpdate (fun _ => _) s3), udl s3 _, udl _ _⟩⟩
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap xwa_dst true }
  have hk5 : s5.kheap xwp_t1 = some (.tcb T) := hk
  have hc := sc1 hk5 (defaultCap .endpointObject xwu_base 4 false)
  refine ⟨updHeap s5 xwp_t1 (.tcb { T with tcbVtable := defaultCap .endpointObject xwu_base 4 false }), ?_, rfl⟩
  unfold createCap
  refine bi (σ.cdt xwa_dst, σ) (Set.mem_singleton _) (bi (σ.cdt, σ) (Set.mem_singleton _) ?_)
  refine bi ((), s3) (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)) (bi ((), s4) (deo (σ'' := e) he) ?_)
  exact bi ((), s5) (bi (s4.isOriginalCap, s4) (Set.mem_singleton _) (Set.mem_singleton _)) hc

theorem rr1 (σ : State DetExt) : (([xwu_base] : List ObjRef), updHeap σ xwu_base (defaultObject .endpointObject false 4 σ.curDomain)) ∈
    ((retypeRegion xwu_base 1 4 .endpointObject false : SMonad DetExt (List ObjRef)) σ).1 := by
  have e : ((List.range 1).map fun p => ptrAdd xwu_base (p * 2 ^ objBitsApi .endpointObject 4)) = [xwu_base] := by simp [ptrAdd]
  unfold retypeRegion
  refine bi (_, σ) (pi _) (bi (([xwu_base] : List ObjRef), σ) (by rw [e]; exact pi _) (bi ((), _) ?_ (pi _)))
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact bi (σ.kheap, σ) (Set.mem_singleton _) (bi (σ.curDomain, σ) (Set.mem_singleton _) (bi (_, σ) (pi _) (Set.mem_singleton _)))

/-- The retype into the destination slot runs from `xwu_S q`; the hidden thread's heap entry is untouched. -/
theorem xwa_runs (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ (xwa_run (xwu_S q)).1 ∧ s'.kheap xwp_t2 = (xwu_S q).kheap xwp_t2 := by
  let C : Cap := .untypedCap false xwu_base (bitsOf xwu_cap) (unat (xwu_base + BitVec.ofNat 64 [xwa_dst].length <<< objBitsApi .endpointObject 4 - xwu_base))
  let s1 : State DetExt := updHeap (xwu_S q) xwp_t1 (.tcb { xwu_tcb with tcbCtable := C })
  let s2 : State DetExt := updHeap s1 xwu_base (defaultObject .endpointObject false 4 s1.curDomain)
  have k1 : s1.kheap xwp_t1 = some (.tcb { xwu_tcb with tcbCtable := C }) := by simp [s1, updHeap]
  have k2 : s2.kheap xwp_t1 = some (.tcb { xwu_tcb with tcbCtable := C }) := by
    have e : s2.kheap xwp_t1 = s1.kheap xwp_t1 := Function.update_of_ne (show xwp_t1 ≠ xwu_base by decide) (some (defaultObject .endpointObject false 4 s1.curDomain)) s1.kheap
    rw [e]; exact k1
  obtain ⟨s3, h3, e3⟩ := cc_ex k2
  refine ⟨s3, ?_, ?_⟩
  · unfold xwa_run retypeBody
    refine bi (xwu_cap, _) (xwu_hg q) (bi (_, _) (pi _) (bi (_, _) (pi _) (bi ((), s1) (sc0 (xwu_hk q) C) (bi ([xwu_base], s2) (rr1 s1) (bi ((), s2) ?_ ?_)))))
    · unfold initArchObjects NonDet.when
      rw [if_neg (by decide)]
      exact pi _
    · exact bi ((), s3) h3 (pi _)
  · have n1 : xwp_t2 ≠ xwp_t1 := by decide
    have n2 : xwp_t2 ≠ xwu_base := by decide
    rw [e3]
    simp [s2, s1, updHeap, Function.update_apply, n1, n2]

theorem xwa_pas (q : Priority) {x : Unit × State DetExt} (h : x ∈ (xwa_run (xwu_S q)).1) : PasRefined wAagSX x.2 := by
  have hp : PasRefined wAagSX (xwu_S q) := xww_pasRefined (xwu_local q)
  have hb : ∀ p, p ∈ ptrRange xwu_base 12 → wAagSX.objAbs p = ExL.lo := fun p hp => xwp_lo (xwu_range hp)
  have hbase : wAagSX.objAbs xwu_base = wAagSX.subject := hb _ ⟨by decide, by decide⟩
  rw [xwa_body] at h
  refine (untypedBody_step (aag := wAagSX) (σ := xwu_S q) (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .endpointObject) (objSz := 4) (slots := [xwa_dst]) (isDevice := false) (bits := 12) hp
    (xwp_lo (by decide)) (fun c hc => ?_) (fun p h1 h2 => hb p ⟨h1, h2⟩) ?_ (fun k hk => ?_) (fun d hd => ?_) (fun k hk => ?_)
    (fun h => by simp at h) h).2
  · have := (getCap_memC (xwu_hg q)).1
    rw [this] at hc
    exact ⟨0, (Option.some.inj hc).symm⟩
  · show ExL.lo ∈ wAagSX.domainAbs xwp_loD
    rw [xwp_domLo]; simp
  · have : k = 0 := by simpa using hk
    subst this
    simpa [ptrAdd] using hbase
  · obtain rfl := List.mem_singleton.mp hd
    exact xwp_lo (by decide)
  · have : k = 0 := by simpa using hk
    subst this
    refine ⟨fun o ho => ?_, fun o ho => ?_, ?_, fun a h => by simp [defaultCap] at h, fun r r' h _ => by simp [defaultCap] at h⟩
    · simp [defaultCap, objRefsAc, objRefs] at ho
      subst ho; simpa [ptrAdd] using hbase
    · simp [defaultCap, untypedRange] at ho
    · simp [defaultCap, capIrqsControlled]

/-- **The retype into a real destination slot** (case (i) with `createCap` running). -/
theorem xwa_witness : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧ CdtLab wAagSX s ∧ CdtLab wAagSX t ∧
    ∃ x ∈ (xwa_run s).1, ∃ y ∈ (xwa_run t).1, PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨hs, ht, hI, hA, hG, -, hne⟩ := xwu_joint
  obtain ⟨x, hx, kx⟩ := xwa_runs 0
  obtain ⟨y, hy, ky⟩ := xwa_runs 1
  have ne : x ≠ y := fun e => by
    have := congrArg (fun s : State DetExt => (match s.kheap xwp_t2 with | some (.tcb t) => t.tcbPriority | _ => 0)) e
    simp only [kx, ky] at this
    revert this; decide
  refine ⟨xwp_wfNI, xwu_S 0, xwu_S 1, xwu_joint, xwc_cdtLab rfl, xwc_cdtLab rfl, ((), x), hx, ((), y), hy, xwa_pas 0 hx, xwa_pas 1 hy, ne, ?_⟩
  exact retypeBody_rr_any (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .endpointObject) (objSz := 4)
    (slots := [xwa_dst]) (isDevice := false) hI hA hG (xwc_read 0)
    (fun d hd => by obtain rfl := List.mem_singleton.mp hd; exact ⟨xwp_read (by decide), rfl⟩) (xwc_cdtLab rfl) (xwc_cdtLab rfl)
    (fun h => nomatch h) (fun h => nomatch h) hx hy

end

end Fl4Proofs.P4
