/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, the CNode witnesses**: the premises of `invokeCnode_rr` are satisfiable.
On the witness pair `σX 0` / `σX 1` (and `σXi`): `CdtLab` holds on both sides (no CDT edge), the slots `(xwp_t1, tcbCnodeIndex 0 / 1 / 2)` of
the subject's thread are observed and share a label, so `CnodeRR` holds for an insert, a move and a rotate between them, and
`ReadsEquivX` / `AffectsEquivX` for `lo` hold (`xwe_Joint`). So `invokeCnode_rr` is not vacuous in its hypotheses. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfWitEquivX
import Fl4Proofs.P4.ConfWitSigX
import Fl4Proofs.P4.ConfWitCsRunX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

def xwc_slot (n : Nat) : CslotPtr := (xwp_t1, tcbCnodeIndex n)

theorem xwc_lab (n : Nat) : wAagSX.objAbs (xwc_slot n).1 = ExL.lo := xwp_lo (p := xwp_t1) (by decide)

theorem xwc_read (n : Nat) : wAagSX.canRead (xwc_slot n).1 := xwp_read (p := xwp_t1) (by decide)

theorem xwc_cdtLab {s : State DetExt} (h : s.cdt = fun _ => none) : CdtLab wAagSX s := fun x p hx => by
  rw [h] at hx; cases hx

theorem xwc_cdtLab_X (q : Priority) : CdtLab wAagSX (σX (Z := DetExt) q) ∧ CdtLab wAagSX (σXi (Z := DetExt) q) :=
  ⟨xwc_cdtLab rfl, xwc_cdtLab rfl⟩

theorem xwc_rr (c1 c2 : Cap) : CnodeRR wAagSX (.insertCall c1 (xwc_slot 0) (xwc_slot 1)) ∧
    CnodeRR wAagSX (.moveCall c1 (xwc_slot 0) (xwc_slot 1)) ∧
    CnodeRR wAagSX (.rotateCall c1 c2 (xwc_slot 0) (xwc_slot 1) (xwc_slot 2)) :=
  ⟨.insert _ _ _ (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm),
   .move _ _ _ (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm),
   .rotate _ _ _ _ _ (xwc_read 0) (xwc_read 1) (xwc_read 2) ((xwc_lab 0).trans (xwc_lab 1).symm)
     ((xwc_lab 1).trans (xwc_lab 2).symm)⟩

/-- **The hypotheses of `invokeCnode_rr` hold on the witness pairs.** -/
theorem xwc_witness : (xwe_Joint (σX 0) (σX 1) ∧ CdtLab wAagSX (σX (Z := DetExt) 0) ∧ CdtLab wAagSX (σX (Z := DetExt) 1)) ∧
    (xwe_Joint (σXi 0) (σXi 1) ∧ CdtLab wAagSX (σXi (Z := DetExt) 0) ∧ CdtLab wAagSX (σXi (Z := DetExt) 1)) :=
  ⟨⟨xwe_witness.2.2.1, (xwc_cdtLab_X 0).1, (xwc_cdtLab_X 1).1⟩,
   ⟨xwe_witness.2.2.2, (xwc_cdtLab_X 0).2, (xwc_cdtLab_X 1).2⟩⟩

/-! ### The runs: `capInsert`, `capMove` and `capSwap` on the thread's TCB in `xws_S` -/

def xwc_nc : Cap := .cnodeCap xws_cn 1 []

theorem xwc_t1h (q : Priority) : (xws_S q).kheap xwp_t1 = some (.tcb xws_tcb) := rfl

theorem xwc_c0 (q : Priority) : capsOfState (xws_S q) (xwc_slot 0) = some xwc_nc := rfl

theorem xwc_c1 (q : Priority) : capsOfState (xws_S q) (xwc_slot 1) = some .nullCap := rfl

theorem xws_ne {s t : State DetExt} (h1 : s.kheap xwp_t2 = (xws_S 0).kheap xwp_t2) (h2 : t.kheap xwp_t2 = (xws_S 1).kheap xwp_t2) :
    s ≠ t := fun e => by
  have h : (xws_S 0).kheap xwp_t2 = (xws_S 1).kheap xwp_t2 := h1.symm.trans ((congrArg (fun s : State DetExt => s.kheap xwp_t2) e).trans h2)
  have q : (0 : Priority) ≠ 1 := by decide
  let f : Option KernelObject → Priority := fun k => match k with | some (.tcb t) => t.tcbPriority | _ => 0
  exact q (congrArg f h)

theorem xwc_close {m : SMonad DetExt Unit} (ex : ∀ q, ∃ x, x ∈ (m (xws_S q)).1)
    (pr : ∀ q x, x ∈ (m (xws_S q)).1 → PasRefined wAagSX x.2)
    (rr : ∀ x y, x ∈ (m (xws_S 0)).1 → y ∈ (m (xws_S 1)).1 → ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2)
    (hk : ∀ q x, x ∈ (m (xws_S q)).1 → x.2.kheap xwp_t2 = (xws_S q).kheap xwp_t2) : xws_Ran m := by
  obtain ⟨⟨u, s'⟩, hs⟩ := ex 0
  obtain ⟨⟨v, t'⟩, ht⟩ := ex 1
  cases u; cases v
  obtain ⟨hI, hA⟩ := rr _ _ hs ht
  exact ⟨s', t', hs, ht, pr 0 _ hs, pr 1 _ ht, hI, hA, xws_ne (hk 0 _ hs) (hk 1 _ ht)⟩

theorem xwc_pas (q : Priority) : PasRefined wAagSX (xws_S q) := xws_refined (fun _ _ h => xws_ok q h) rfl rfl rfl

theorem setCap_ne {σ σ' : State DetExt} {c : Cap} {slot : CslotPtr} (h : ((), σ') ∈ ((setCap c slot : SMonad DetExt Unit) σ).1)
    {q : ObjRef} (hq : q ≠ slot.1) : σ'.kheap q = σ.kheap q := by
  obtain ⟨p, cr⟩ := slot
  obtain ⟨ko, ko', -, -, e⟩ := setCap_mem h
  have := (Prod.mk.inj e).2
  subst this
  exact Function.update_of_ne hq _ _

theorem setUC_ne {σ σ' : State DetExt} {c nc : Cap} {slot : CslotPtr} (h : ((), σ') ∈ ((setUntypedCapAsFull c nc slot : SMonad DetExt Unit) σ).1)
    {q : ObjRef} (hq : q ≠ slot.1) : σ'.kheap q = σ.kheap q := by
  unfold setUntypedCapAsFull at h
  split_ifs at h
  · exact setCap_ne h hq
  · exact congrArg (fun z : Unit × State DetExt => z.2.kheap q) h

theorem xwc_t2 : xwp_t2 ≠ xwp_t1 := by decide

theorem xwc_equ {x y : Unit × State DetExt} (R : ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2) :
    ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 := R

theorem xwc_insert : xws_Ran (capInsert xwc_nc (xwc_slot 0) (xwc_slot 1)) := by
  have j := xws_joint
  have l := fun q => (xwc_cdtLab (s := xws_S q) rfl).parent
  refine xwc_close (fun q => capInsert_ex (xwc_t1h q) _ (i := 0) (j := 1) (by decide) (by decide) rfl (by simp [xws_tcb, xww_tcb, defaultTcb, isUntypedCap, tcbField]))
    (fun q x hx => ?_) (fun x y hx hy => ?_) (fun q x hx => ?_)
  · exact (capInsert_step (xwc_pas q) (xwc_lab 0) (xwc_lab 1) (fun c hc => by rw [xwc_c0] at hc; cases hc; exact .refl _) hx).2
  · exact capInsert_rr j.2.2.1 j.2.2.2.1 xwc_nc (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm)
      (l 0 _) (l 0 _) (l 1 _) (l 1 _) hx hy |>.2
  · obtain ⟨c, s5, s6, -, hu, hs, ex⟩ := capInsert_run hx
    rw [ex]
    show s6.kheap xwp_t2 = _
    rw [setCap_ne hs xwc_t2, setUC_ne hu xwc_t2]

theorem xwc_move : xws_Ran (capMove xwc_nc (xwc_slot 0) (xwc_slot 1)) := by
  have j := xws_joint
  have l := fun q => (xwc_cdtLab (s := xws_S q) rfl).parent
  refine xwc_close (fun q => capMove_ex (xwc_t1h q) _ (i := 0) (j := 1) (by decide) (by decide))
    (fun q x hx => ?_) (fun x y hx hy => ?_) (fun q x hx => ?_)
  · exact (capMove_step (xwc_pas q) (xwc_lab 0) (xwc_lab 1) ⟨_, xwc_c0 q, .refl _⟩ hx).2.1
  · exact capMove_rr j.2.2.1 j.2.2.2.1 xwc_nc (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm)
      (l 0 _) (l 0 _) (l 1 _) (l 1 _) hx hy |>.2
  · obtain ⟨s1, s2, h1, h2, ex⟩ := capMove_run hx
    rw [ex]
    show s2.kheap xwp_t2 = _
    rw [setCap_ne h2 xwc_t2, setCap_ne h1 xwc_t2]

theorem xwc_swap : xws_Ran (capSwap xwc_nc (xwc_slot 0) .nullCap (xwc_slot 1)) := by
  have j := xws_joint
  have l := fun q => (xwc_cdtLab (s := xws_S q) rfl).parent
  refine xwc_close (fun q => capSwap_ex (xwc_t1h q) _ _ (i := 0) (j := 1) (by decide) (by decide))
    (fun q x hx => ?_) (fun x y hx hy => ?_) (fun q x hx => ?_)
  · exact (capSwap_step (xwc_pas q) (xwc_lab 0) (xwc_lab 1) ⟨_, xwc_c0 q, .refl _⟩ ⟨_, xwc_c1 q, .refl _⟩ hx).2
  · exact capSwap_rr j.2.2.1 j.2.2.2.1 xwc_nc .nullCap (xwc_read 0) (xwc_read 1) ((xwc_lab 0).trans (xwc_lab 1).symm)
      (l 0 _) (l 0 _) (l 1 _) (l 1 _) hx hy |>.2
  · obtain ⟨a, b, ha, hb, ex⟩ := capSwap_run hx
    rw [ex]
    show b.kheap xwp_t2 = _
    rw [setCap_ne hb xwc_t2, setCap_ne ha xwc_t2]

/-- **The CNode runs are real:** on the witness pair, `capInsert`, `capMove` and `capSwap` run on both sides, keep `PasRefined`,
`ReadsEquivX` / `AffectsEquivX` and end in different states (the entry pair is refined, related and different). -/
theorem xwc_runs : PolicyWfNI wAagSX ∧ PasRefined wAagSX (xws_S 0) ∧ PasRefined wAagSX (xws_S 1) ∧ xws_S 0 ≠ xws_S 1 ∧
    xws_Ran (capInsert xwc_nc (xwc_slot 0) (xwc_slot 1)) ∧ xws_Ran (capMove xwc_nc (xwc_slot 0) (xwc_slot 1)) ∧
    xws_Ran (capSwap xwc_nc (xwc_slot 0) .nullCap (xwc_slot 1)) :=
  ⟨xwp_wfNI, xwc_pas 0, xwc_pas 1, xws_ne rfl rfl, xwc_insert, xwc_move, xwc_swap⟩

end

end Fl4Proofs.P4
