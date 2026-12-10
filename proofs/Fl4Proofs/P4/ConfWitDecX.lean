/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e, the witness gate**: the subject thread holds an I/O port cap (`0x10`–`0x1F`) in
slot `0`; the two worlds differ at the hidden thread.
`xwd_witness`: in both, the real `decodeInvocation` of `X86IOPortOut8` (port `0x10`, byte `0x41`) yields the port invocation, with every
premise of `decodeInvocation_rr` discharged (`DecTop`; `xwd_final` also shows `FinalAgree` holds on this pair); then `archPerformInvocation` runs it on both and
`archPerformIo_rr` applies: entry and exit `PasRefined`, related, different on both sides.
Not covered: this decoder reads no state, so the witness shows the premises are satisfiable, not that the table-reading arms are exercised.
[P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfDecodeTopX
import Fl4Proofs.P4.ConfIoPortX
import Fl4Proofs.P4.ConfWitVsX
import Fl4Proofs.P3.FrontEndLabel

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std Result
open fl4_core Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwd_cap : Cap := .archObjectCap (.ioPortCap 0x10 0x1F none)
def xwd_tcb : Tcb := { xww_tcb xwp_loD xwp_n1 xwp_s1 0 with tcbCtable := xwd_cap }
def xwd_objs (q : Priority) : List (ObjRef × KernelObject) := (xwp_t1, .tcb xwd_tcb) :: xww_objs q
def xwd_S (q : Priority) : State DetExt := xww_state (xwd_objs q)
def xwd_slot : CslotPtr := (xwp_t1, tcbCnodeIndex 0)
def xwd_label : Data := fl4_abi.label.X86IOPortOut8.bv
def xwd_inv : ArchInvocation := .invokeIOPort (.ioPortInvocation 0x10 (.ioPortOut8 0x41))

theorem xwd_t1Ok : xws_Ok xwp_t1 (.tcb xwd_tcb) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  refine ⟨by simp [xww_ObjL, xwd_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3], fun i c e => ?_⟩
  have : c = xwd_cap ∨ c = .nullCap := by
    simp only [capOf, tcbCnodeMap, Function.update_apply, xwd_tcb, xww_tcb, defaultTcb] at e
    split_ifs at e <;> simp_all
  rcases this with rfl | rfl
  · have io : ∀ p : IoPort, HasIoAbs.ioAbs p = wAagSX.objAbs xwp_t1 := fun _ => a1.symm
    constructor <;> simp [xwd_cap, objRefsAc, archObjRefsAc, aobjRef, untypedRange, capIrqsControlled, acapAsid, io]
  · exact xws_null _

theorem xwd_refined (q : Priority) : PasRefined wAagSX (xwd_S q) := by
  refine xws_refined (fun p ko h => ?_) rfl rfl rfl
  rcases List.mem_cons.mp (xww_mem (show (xwd_objs q).lookup p = some ko from h)) with e | m
  · cases e; exact xwd_t1Ok
  · exact xws_cleanOk (xww_objsOk q _ m)

theorem xwd_lookup (p : ObjRef) (h : p ≠ xwp_t2) : (xwd_S 0).kheap p = (xwd_S 1).kheap p := by
  show (xwd_objs 0).lookup p = (xwd_objs 1).lookup p
  have e := xwe_lookup 0 1 [] p h
  rw [List.append_nil, List.append_nil] at e
  simp only [xwd_objs, List.lookup_cons, e]

theorem xwd_joint : xwe_Joint (xwd_S 0) (xwd_S 1) := by
  refine xwe_joint (fun p h => xwd_lookup p h) (xwd_refined 0) (xwd_refined 1) (fun e => ?_)
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

/-- `getCap` on a thread reads its cap map only. -/
theorem xwd_getCapTcb {σ : State DetExt} {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) (i : CnodeIndex) :
    (getCap (p, i) : SMonad DetExt Cap) σ = (NonDet.assertOpt (tcbCnodeMap t i) : SMonad DetExt Cap) σ := by
  have g : (getObject p : SMonad DetExt KernelObject) σ = ({(.tcb t, σ)}, False) := by
    unfold getObject NonDet.getsThe readObject
    rw [h]; rfl
  unfold getCap
  show NonDet.bind _ _ σ = _
  rw [Fl4Proofs.P3.Notif.nd_bind_one' g]
  show NonDet.bind (NonDet.pure (tcbCnodeMap t)) _ σ = _
  rw [Fl4Proofs.P3.Notif.nd_bind_one' (show (NonDet.pure (tcbCnodeMap t) : SMonad DetExt _) σ = ({(tcbCnodeMap t, σ)}, False) from rfl)]

/-- Every slot holds the same cap in the two worlds. -/
theorem xwd_getCap (cref : CslotPtr) (c : Cap) :
    ((getCap cref : SMonad DetExt Cap) (xwd_S 0)).1 = {(c, xwd_S 0)} ↔
    ((getCap cref : SMonad DetExt Cap) (xwd_S 1)).1 = {(c, xwd_S 1)} := by
  obtain ⟨p, i⟩ := cref
  by_cases h : p = xwp_t2
  · subst h
    have k : ∀ q, (xwd_S q).kheap xwp_t2 = some (.tcb (xww_tcb xwp_hiD xwp_n2 xwp_s2 q)) := fun q => rfl
    have m : tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 0) = tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 1) := rfl
    rw [xwd_getCapTcb (k 0), xwd_getCapTcb (k 1), ← m]
    cases tcbCnodeMap (xww_tcb xwp_hiD xwp_n2 xwp_s2 0) i with
    | none => exact ⟨fun e => (Set.singleton_ne_empty _ e.symm).elim, fun e => (Set.singleton_ne_empty _ e.symm).elim⟩
    | some c' =>
      have one : ∀ σ : State DetExt, ((NonDet.assertOpt (some c') : SMonad DetExt Cap) σ).1 = {(c, σ)} ↔ c' = c := fun σ =>
        ⟨fun e => (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp e)).1, fun e => by subst e; rfl⟩
      rw [one, one]
  · have n := NdSim.ofGetCap (s := xwd_S 0) (s' := xwd_S 1) (p, i) (xwd_lookup p h)
    obtain ⟨-, fw, bw, -⟩ := n
    constructor
    · intro e
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨(fw (c, xwd_S 0) (by rw [e]; rfl)).2, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := bw x hx
      rw [e] at h2
      exact Prod.ext (Prod.mk.inj h2).1 h1
    · intro e
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨(bw (c, xwd_S 1) (by rw [e]; rfl)).2, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := fw x hx
      rw [e] at h2
      exact Prod.ext (Prod.mk.inj h2).1 h1

theorem xwd_final : FinalAgree wAagSX (xwd_S 0) (xwd_S 1) := fun _ c _ _ => by
  unfold isFinalCap'
  simp only [xwd_getCap]

theorem xwd_decTop : DecTop wAagSX (xwd_S 0) (xwd_S 1) xwd_label xwd_slot xwd_cap [] := by
  have ht : (xwd_S 0).kheap xwp_t1 = some (.tcb xwd_tcb) := rfl
  refine ⟨⟨xwp_lo (p := xwp_t1) (by decide), (getCap_memC (getCap_tcb_mk ht (by decide : 0 < 6))).1⟩,
    fun _ h => (by cases h), xwp_read (p := xwp_t1) (by decide), fun _ _ h => (by cases h),
    ⟨fun _ h => (by cases h), fun _ h u => (by cases h; exact u.elim)⟩, fun a h => ?_⟩
  cases h
  refine ⟨fun hi _ _ _ h => (by cases h), fun x _ _ r => ?_, fun _ _ h => by cases h⟩
  have none : ∀ y, ¬ VsReach (xwd_S 0) y := fun y r => by
    induction r with
    | pool _ _ _ h _ => cases h
    | root _ _ _ _ _ _ ih => exact ih
    | child _ _ _ _ _ _ ih => exact ih
  exact absurd r (none x)

/-- The decode's run: the port invocation, the state unchanged. -/
theorem xwd_decode (q : Priority) : (Except.ok (Invocation.invokeArchObject xwd_inv), xwd_S q) ∈
    ((decodeInvocation false xwd_label [0x10, 0x41] [] xwd_slot xwd_cap [] none : SEMonad DetExt Invocation) (xwd_S q)).1 := by
  have lab : invocationType xwd_label = .archInvocationLabel .x64IOPortOut8 := by
    unfold xwd_label
    rw [Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
      show fl4_abi.label.X86IOPortOut8.val = 67 by simp [fl4_abi.label.X86IOPortOut8]]
    first | rfl | decide
  unfold decodeInvocation xwd_cap NonDetE.liftME
  dsimp only
  refine xwv_ebi xwd_inv (xwd_S q) ?_ rfl
  unfold archDecodeInvocation decodePortInvocation
  dsimp only
  rw [lab]
  dsimp only
  refine xwv_ebi () (xwd_S q) (show _ from by unfold argsAtLeast NonDetE.whenE; rw [if_neg (by decide)]; rfl) ?_
  refine xwv_ebi (0x10 : IoPort) (xwd_S q) rfl (xwv_ebi () (xwd_S q) ?_ (xwv_ebi (0x41 : Word8) (xwd_S q) rfl rfl))
  unfold ensurePortOperationAllowed
  refine xwv_ebi _ (xwd_S q) rfl ?_
  refine xwv_ebi () (xwd_S q) (xwv_lift ⟨by decide, rfl⟩) (xwv_ebi () (xwd_S q) (xwv_lift ⟨by decide, rfl⟩) ?_)
  unfold NonDetE.whenE
  rw [if_neg (by decide)]
  rfl

theorem xwd_run (q : Priority) : ∃ ms, (Except.ok [], { xwd_S q with machineState := ms }) ∈
    ((archPerformInvocation xwd_inv : PMonad DetExt (List Data)) (xwd_S q)).1 := by
  obtain ⟨ms, h⟩ := xwv_mop (out8Impl 0x10 0x41) (xwd_S q)
  refine ⟨ms, ([], { xwd_S q with machineState := ms }), ?_, rfl⟩
  exact bind_ex ((), { xwd_S q with machineState := ms }) h rfl

/-- **The witness gate**: decode, then perform, on two different refined states. -/
theorem xwd_witness [X86HwP] : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xwd_S 0) ∧ PasRefined wAagSX (xwd_S 1) ∧ xwd_S 0 ≠ xwd_S 1 ∧
    (∀ q : Priority, (Except.ok (Invocation.invokeArchObject xwd_inv), xwd_S q) ∈
      ((decodeInvocation false xwd_label [0x10, 0x41] [] xwd_slot xwd_cap [] none : SEMonad DetExt Invocation) (xwd_S q)).1) ∧
    DecTop wAagSX (xwd_S 0) (xwd_S 1) xwd_label xwd_slot xwd_cap [] ∧
    ∃ x y, x ∈ ((archPerformInvocation xwd_inv : PMonad DetExt (List Data)) (xwd_S 0)).1 ∧
      y ∈ ((archPerformInvocation xwd_inv : PMonad DetExt (List Data)) (xwd_S 1)).1 ∧
      x.1 = y.1 ∧ ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 ∧
      PasRefined wAagSX x.2 ∧ PasRefined wAagSX y.2 ∧ x.2 ≠ y.2 := by
  have j := xwd_joint
  obtain ⟨ms, hx⟩ := xwd_run 0
  obtain ⟨mt, hy⟩ := xwd_run 1
  obtain ⟨hra, hal, -⟩ := xwd_decTop.vs _ rfl
  have r := archPerformIo_rr j.1 hra hal j.2.2.1 j.2.2.2.1 xwd_inv trivial _ hx _ hy
  have ref : ∀ q ms, PasRefined wAagSX { xwd_S q with machineState := ms } := fun q _ =>
    PasRefined.of_same (xwd_refined q) rfl rfl rfl rfl
  refine ⟨xwp_wfNI, j.1, j.2.1, j.2.2.2.2.2.2, xwd_decode, xwd_decTop, _, _, hx, hy, r.1, r.2.1, r.2.2, ref _ _, ref _ _,
    fun e => ?_⟩
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg (fun s : State DetExt => f (s.kheap xwp_t2)) e)

end

end Fl4Proofs.P4
