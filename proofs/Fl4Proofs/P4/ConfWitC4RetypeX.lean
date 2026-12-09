/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, a real TCB Untyped retype** (`fl4InvokeUntyped`'s `retype`, a TCB is 4 KiB), on the pair
`xwu_S 0 / 1` of `ConfWitUtX` with the destination slot of `ConfWitUtArchX`: `createCap` of a thread cap really runs and the heap, the CDT and
the cap table change. The exit states are `PasRefined` (`untypedBody_step` with `fl4ObjBitsApi`), differ, and are `ReadsEquivX` and
`AffectsEquivX` (`xc4_retypeBody_rr`). Not covered: more than one object, a reset. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfWitUtArchX
import Fl4Proofs.P4.ConfC4RetypeWithX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

def xwc4r_run : SMonad DetExt Unit := xc4_retypeBody fl4ObjBitsApi xwu_slot xwu_base xwu_base .tcbObject 0 [xwa_dst] false

theorem xwc4r_body : (xwc4r_run : SMonad DetExt Unit) = untypedBody fl4ObjBitsApi xwu_slot xwu_base xwu_base .tcbObject 0 [xwa_dst] false := rfl

/-- `createCap` of the new TCB into `xwa_dst` runs; only the thread's `tcbVtable` changes in the heap. -/
theorem xwc4r_cc_ex {σ : State DetExt} {T : Tcb} (hk : σ.kheap xwp_t1 = some (.tcb T)) :
    ∃ s' : State DetExt, ((), s') ∈ ((createCap .tcbObject 0 xwu_slot false (xwa_dst, xwu_base) : SMonad DetExt Unit) σ).1 ∧
      s'.kheap = Function.update σ.kheap xwp_t1 (some (.tcb { T with tcbVtable := defaultCap .tcbObject xwu_base 0 false })) := by
  let s3 : State DetExt := { σ with cdt := Function.update σ.cdt xwa_dst (some xwu_slot) }
  obtain ⟨⟨u, e⟩, he⟩ : ∃ y, y ∈ ((createCapExt xwu_slot xwa_dst (σ.cdt xwa_dst) : NonDet DetState Unit) s3).1 := by
    unfold createCapExt
    exact ⟨_, ⟨((), cdtListUpdate (fun _ => _) s3), udl s3 _, udl _ _⟩⟩
  let s4 : State DetExt := { s3 with exst := e.exst }
  let s5 : State DetExt := { s4 with isOriginalCap := Function.update s4.isOriginalCap xwa_dst true }
  have hk5 : s5.kheap xwp_t1 = some (.tcb T) := hk
  have hc := sc1 hk5 (defaultCap .tcbObject xwu_base 0 false)
  refine ⟨updHeap s5 xwp_t1 (.tcb { T with tcbVtable := defaultCap .tcbObject xwu_base 0 false }), ?_, rfl⟩
  unfold createCap
  refine bi (σ.cdt xwa_dst, σ) (Set.mem_singleton _) (bi (σ.cdt, σ) (Set.mem_singleton _) ?_)
  refine bi ((), s3) (bi (σ, σ) (Set.mem_singleton _) (Set.mem_singleton _)) (bi ((), s4) (deo (σ'' := e) he) ?_)
  exact bi ((), s5) (bi (s4.isOriginalCap, s4) (Set.mem_singleton _) (Set.mem_singleton _)) hc

theorem xwc4r_rr1 (σ : State DetExt) : (([xwu_base] : List ObjRef), updHeap σ xwu_base (defaultObject .tcbObject false 0 σ.curDomain)) ∈
    ((retypeRegionWith fl4ObjBitsApi xwu_base 1 0 .tcbObject false : SMonad DetExt (List ObjRef)) σ).1 := by
  have e : ((List.range 1).map fun p => ptrAdd xwu_base (p * 2 ^ fl4ObjBitsApi .tcbObject 0)) = [xwu_base] := by simp [ptrAdd]
  unfold retypeRegionWith
  refine bi (_, σ) (pi _) (bi (([xwu_base] : List ObjRef), σ) (by rw [e]; exact pi _) (bi ((), _) ?_ (pi _)))
  unfold NonDet.when
  rw [if_pos (by decide)]
  exact bi (σ.kheap, σ) (Set.mem_singleton _) (bi (σ.curDomain, σ) (Set.mem_singleton _) (bi (_, σ) (pi _) (Set.mem_singleton _)))

/-- The retype into the destination slot runs from `xwu_S q`; the hidden thread's heap entry is untouched. -/
theorem xwc4r_runs (q : Priority) : ∃ s' : State DetExt, ((), s') ∈ (xwc4r_run (xwu_S q)).1 ∧ s'.kheap xwp_t2 = (xwu_S q).kheap xwp_t2 := by
  let C : Cap := .untypedCap false xwu_base (bitsOf xwu_cap) (unat (xwu_base + BitVec.ofNat 64 [xwa_dst].length <<< fl4ObjBitsApi .tcbObject 0 - xwu_base))
  let s1 : State DetExt := updHeap (xwu_S q) xwp_t1 (.tcb { xwu_tcb with tcbCtable := C })
  let s2 : State DetExt := updHeap s1 xwu_base (defaultObject .tcbObject false 0 s1.curDomain)
  have k1 : s1.kheap xwp_t1 = some (.tcb { xwu_tcb with tcbCtable := C }) := by simp [s1, updHeap]
  have k2 : s2.kheap xwp_t1 = some (.tcb { xwu_tcb with tcbCtable := C }) := by
    have e : s2.kheap xwp_t1 = s1.kheap xwp_t1 := Function.update_of_ne (show xwp_t1 ≠ xwu_base by decide) (some (defaultObject .tcbObject false 0 s1.curDomain)) s1.kheap
    rw [e]; exact k1
  obtain ⟨s3, h3, e3⟩ := xwc4r_cc_ex k2
  refine ⟨s3, ?_, ?_⟩
  · unfold xwc4r_run xc4_retypeBody
    refine bi (xwu_cap, _) (xwu_hg q) (bi (_, _) (pi _) (bi (_, _) (pi _) (bi ((), s1) (sc0 (xwu_hk q) C) (bi ([xwu_base], s2) (xwc4r_rr1 s1) (bi ((), s2) ?_ ?_)))))
    · unfold initArchObjects NonDet.when
      rw [if_neg (by decide)]
      exact pi _
    · exact bi ((), s3) h3 (pi _)
  · have n1 : xwp_t2 ≠ xwp_t1 := by decide
    have n2 : xwp_t2 ≠ xwu_base := by decide
    rw [e3]
    simp [s2, s1, updHeap, Function.update_apply, n1, n2]

theorem xwc4r_pas (q : Priority) {x : Unit × State DetExt} (h : x ∈ (xwc4r_run (xwu_S q)).1) : PasRefined wAagSX x.2 := by
  have hp : PasRefined wAagSX (xwu_S q) := xww_pasRefined (xwu_local q)
  have hb : ∀ p, p ∈ ptrRange xwu_base 12 → wAagSX.objAbs p = ExL.lo := fun p hp => xwp_lo (xwu_range hp)
  have hbase : wAagSX.objAbs xwu_base = wAagSX.subject := hb _ ⟨by decide, by decide⟩
  rw [xwc4r_body] at h
  refine (untypedBody_step (aag := wAagSX) (σ := xwu_S q) (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .tcbObject) (objSz := 0) (slots := [xwa_dst]) (isDevice := false) (bits := 12) hp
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
theorem xwc4r_witness : PolicyWfNI wAagSX ∧ ∃ s t : State DetExt, xwe_Joint s t ∧ CdtLab wAagSX s ∧ CdtLab wAagSX t ∧
    ∃ x ∈ (xwc4r_run s).1, ∃ y ∈ (xwc4r_run t).1, PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := by
  obtain ⟨hs, ht, hI, hA, hG, -, hne⟩ := xwu_joint
  obtain ⟨x, hx, kx⟩ := xwc4r_runs 0
  obtain ⟨y, hy, ky⟩ := xwc4r_runs 1
  have ne : x ≠ y := fun e => by
    have := congrArg (fun s : State DetExt => (match s.kheap xwp_t2 with | some (.tcb t) => t.tcbPriority | _ => 0)) e
    simp only [kx, ky] at this
    revert this; decide
  refine ⟨xwp_wfNI, xwu_S 0, xwu_S 1, xwu_joint, xwc_cdtLab rfl, xwc_cdtLab rfl, ((), x), hx, ((), y), hy, xwc4r_pas 0 hx, xwc4r_pas 1 hy, ne, ?_⟩
  exact xc4_retypeBody_rr (srcSlot := xwu_slot) (base := xwu_base) (retypeBase := xwu_base) (newType := .tcbObject) (objSz := 0)
    (slots := [xwa_dst]) (isDevice := false) hI hA (xwc_read 0)
    (fun d hd => by obtain rfl := List.mem_singleton.mp hd; exact ⟨xwp_read (by decide), rfl⟩) (xwc_cdtLab rfl) (xwc_cdtLab rfl)
    (fun a h => nomatch h) hx hy

end

end Fl4Proofs.P4
