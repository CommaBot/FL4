/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e, a witness for a decoder that reads state**: `SchedContextYieldTo`.
The current thread holds a cap to a scheduling context bound to a second thread of the subject; the two worlds differ at the hidden
thread. `xwy_witness`: the real `decodeInvocation` reads the context's bound thread, the current thread, that thread's priority and the
caller's MCP and yield-to link, and yields the invocation in both; `DecTop` is discharged, the disclosed [S] `ScBound` included (the bound
thread is readable here); `decodeInvocation_rr` applies: states refined, related and different, results equal. A decoder changes no state,
so entry and exit states coincide. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeTopX
import Fl4Proofs.P4.ConfWitVsX
import Fl4Proofs.P3.FrontEndLabel

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std Result
open fl4_core Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwy_t3 : ObjRef := 0xA06000#64
def xwy_s3 : ObjRef := 0xA07000#64
def xwy_cap : Cap := .schedContextCap xwy_s3 minSchedContextBits
def xwy_tcb1 : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := xwy_cap }
def xwy_tcb3 : Tcb := { defaultTcb xwp_loD with tcbState := .running, tcbSchedContext := some xwy_s3 }
def xwy_objs (q : Priority) : List (ObjRef × KernelObject) :=
  (xwp_t1, .tcb xwy_tcb1) :: (xwy_t3, .tcb xwy_tcb3) :: (xwy_s3, .schedContext (xww_sc xwy_t3) 0) :: xww_objs q
def xwy_S (q : Priority) : State DetExt := xww_state (xwy_objs q)
def xwy_slot : CslotPtr := (xwp_t1, tcbCnodeIndex 0)
def xwy_label : Data := fl4_abi.label.SchedContextYieldTo.bv

theorem xwy_ok {q : Priority} {p : ObjRef} {ko : KernelObject} (h : (xwy_S q).kheap p = some ko) : xws_Ok p ko := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have a4 : wAagSX.objAbs xwy_t3 = ExL.lo := xwp_lo (by decide)
  have a5 : wAagSX.objAbs xwy_s3 = ExL.lo := xwp_lo (by decide)
  rcases List.mem_cons.mp (xww_mem (show (xwy_objs q).lookup p = some ko from h)) with e | m
  · cases e
    refine ⟨by simp [xww_ObjL, xwy_tcb1, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => ?_⟩
    have : c = xwy_cap ∨ c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwy_tcb1, xww_tcb, defaultTcb] at e
      split_ifs at e <;> simp_all
    rcases this with rfl | rfl
    · constructor <;> simp [xwy_cap, objRefsAc, objRefs, untypedRange, capIrqsControlled, a1, a5]
    · exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    refine ⟨by simp [xww_ObjL, xwy_tcb3, defaultTcb, tcbStToAuth, xwp_domLo, a4, a5], fun i c e => ?_⟩
    have : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, Function.update_apply, xwy_tcb3, defaultTcb] at e
      split_ifs at e <;> simp_all
    subst this
    exact xws_null _
  rcases List.mem_cons.mp m with e | m
  · cases e
    exact ⟨by simp [xww_ObjL, xww_sc, defaultSchedContext, a4, a5], fun i c e => by cases e⟩
  · exact xws_cleanOk (xww_objsOk q _ m)

theorem xwy_refined (q : Priority) : PasRefined wAagSX (xwy_S q) := xws_refined (fun _ _ h => xwy_ok h) rfl rfl rfl

theorem xwy_joint : xwe_Joint (xwy_S 0) (xwy_S 1) := by
  refine xwe_joint (fun p h => ?_) (xwy_refined 0) (xwy_refined 1) (fun e => ?_)
  · have e := xwe_lookup 0 1 [] p h
    rw [List.append_nil, List.append_nil] at e
    simp only [xwy_objs, List.lookup_cons, e]
  · have q : (0 : Priority) ≠ 1 := by decide
    let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
    exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

theorem xwy_gen : genInvocationType xwy_label = .schedContextYieldTo := by
  have lab : invocationType xwy_label = .genInvocationLabel .schedContextYieldTo := by
    unfold xwy_label
    rw [Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
      show fl4_abi.label.SchedContextYieldTo.val = 45 by simp [fl4_abi.label.SchedContextYieldTo]]
    first | rfl | decide
  unfold genInvocationType
  rw [lab]

theorem xwy_decTop : DecTop wAagSX (xwy_S 0) (xwy_S 1) xwy_label xwy_slot xwy_cap [] := by
  have ht : (xwy_S 0).kheap xwp_t1 = some (.tcb xwy_tcb1) := rfl
  refine ⟨⟨xwp_lo (p := xwp_t1) (by decide), (getCap_memC (getCap_tcb_mk ht (by decide : 0 < 6))).1⟩,
    fun _ h => (by cases h), xwp_read (p := xwp_t1) (by decide), fun sc b e _ sc' n t hk hb => ?_,
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun _ h => (by cases h)⟩
  cases e
  have h3 : (xwy_S 0).kheap xwy_s3 = some (.schedContext (xww_sc xwy_t3) 0) := rfl
  rw [h3] at hk
  injection hk with hk
  injection hk with e1
  subst e1
  cases hb
  exact xwp_read (p := xwy_t3) (by decide)

theorem xwy_threadGet {α : Type} {σ : State DetExt} {t : ObjRef} {tcb : Tcb} (h : σ.kheap t = some (.tcb tcb)) (f : Tcb → α) :
    (f tcb, σ) ∈ ((threadGet f t : SMonad DetExt α) σ).1 := by
  unfold threadGet
  refine bind_ex (tcb, σ) ?_ rfl
  unfold NonDet.getsThe getTcb readObject
  rw [h]; rfl

/-- The decode's run. -/
theorem xwy_decode (q : Priority) : (Except.ok (Invocation.invokeSchedContext (.invokeSchedContextYieldTo xwy_s3)), xwy_S q) ∈
    ((decodeInvocation false xwy_label [] [] xwy_slot xwy_cap [] none : SEMonad DetExt Invocation) (xwy_S q)).1 := by
  have h1 : (xwy_S q).kheap xwp_t1 = some (.tcb xwy_tcb1) := rfl
  have h3 : (xwy_S q).kheap xwy_t3 = some (.tcb xwy_tcb3) := rfl
  have hs : (xwy_S q).kheap xwy_s3 = some (.schedContext (xww_sc xwy_t3) 0) := rfl
  have get : (some xwy_t3, xwy_S q) ∈ ((getScObjRef SchedContext.scTcb xwy_s3 : SMonad DetExt (Option ObjRef)) (xwy_S q)).1 := by
    unfold getScObjRef getSchedContext
    exact bind_ex (xww_sc xwy_t3, xwy_S q) (bind_ex (_, _) (getObject_mk hs) rfl) rfl
  unfold decodeInvocation xwy_cap NonDetE.liftME
  dsimp only
  rw [if_neg (by decide)]
  refine xwv_ebi (.invokeSchedContextYieldTo xwy_s3) (xwy_S q) ?_ rfl
  unfold decodeSchedContextInvocation
  rw [xwy_gen]
  dsimp only
  unfold decodeSchedContextYieldTo
  refine xwv_ebi (some xwy_t3) (xwy_S q) (xwv_lift get) ?_
  refine xwv_ebi () (xwy_S q) (show _ from by unfold NonDetE.whenE; rw [if_neg (by decide)]; rfl) ?_
  refine xwv_ebi xwp_t1 (xwy_S q) (xwv_lift rfl) ?_
  refine xwv_ebi () (xwy_S q) (show _ from by unfold NonDetE.whenE; rw [if_neg (by decide)]; rfl) ?_
  refine xwv_ebi xwy_tcb3.tcbPriority (xwy_S q) (xwv_lift (xwy_threadGet h3 _)) ?_
  refine xwv_ebi xwy_tcb1.tcbMcpriority (xwy_S q) (xwv_lift (xwy_threadGet h1 _)) ?_
  refine xwv_ebi () (xwy_S q) (show _ from by unfold NonDetE.whenE; rw [if_neg (by decide)]; rfl) ?_
  refine xwv_ebi xwy_tcb1.tcbYieldTo (xwy_S q) (xwv_lift (xwy_threadGet h1 _)) ?_
  refine xwv_ebi () (xwy_S q) (show _ from by unfold NonDetE.whenE; rw [if_neg (by decide)]; rfl) ?_
  rfl

/-- **The `yieldTo` decode witness**, `ScBound` included. -/
theorem xwy_witness : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwy_S 0) ∧ PasRefined wAagSX (xwy_S 1) ∧ xwy_S 0 ≠ xwy_S 1 ∧
    ScBound wAagSX (xwy_S 0) xwy_s3 ∧ DecTop wAagSX (xwy_S 0) (xwy_S 1) xwy_label xwy_slot xwy_cap [] ∧
    ∃ x y, x ∈ ((decodeInvocation false xwy_label [] [] xwy_slot xwy_cap [] none : SEMonad DetExt Invocation) (xwy_S 0)).1 ∧
      y ∈ ((decodeInvocation false xwy_label [] [] xwy_slot xwy_cap [] none : SEMonad DetExt Invocation) (xwy_S 1)).1 ∧
      x.1 = y.1 ∧ x.1 = Except.ok (Invocation.invokeSchedContext (.invokeSchedContextYieldTo xwy_s3)) ∧
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwy_joint
  have hx := xwy_decode 0
  have hy := xwy_decode 1
  have r := decodeInvocation_rr wAagSX ExL.lo j.1 j.2.1 j.2.2.1 j.2.2.2.1 false xwy_label [] [] xwy_slot xwy_cap [] none
    xwy_decTop _ hx _ hy
  exact ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, xwy_decTop.bound _ _ rfl xwy_gen, xwy_decTop, _, _, hx, hy, r.1, rfl,
    r.2.1, r.2.2, j.1, j.2.1, j.2.2.2.2.2.2⟩

end

end Fl4Proofs.P4
