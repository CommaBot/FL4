/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish, the witness**: the premises of `invokeUntyped_rr_any`, of the four
`xps_*` donation theorems and of `xbs_rr_buf` are jointly satisfiable on pairs of states that differ in the hidden thread's
priority (`xwe_Joint`).

`invokeUntyped_rr_any` also runs: a reset (free index 0, so it only reads the cap) followed by an endpoint retype into no
slot. Its PML4 premises are shown satisfiable without a PML4 run. For the donation and buffer theorems this witnesses the
premises only, not a run. The `xbs_rr_buf` part is in `ConfWitPolishBufX`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfUtTopAnyX
import Fl4Proofs.P4.ConfIpcPasScX
import Fl4Proofs.P4.ConfWitPolishBufX
import Fl4Proofs.P4.ConfWitUtX
import Fl4Proofs.P4.ConfWitIpc2X
import Fl4Proofs.P4.ConfWitIpc2RecvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-! ### `invokeUntyped_rr_any` -/

theorem xwpl_bindE {α β : Type} {m : PMonad DetExt α} {f : α → PMonad DetExt β} {s : State DetExt} {a : α}
    {x : Except Unit β × State DetExt} (hm : (.ok a, s) ∈ (m s).1) (hf : x ∈ (f a s).1) : x ∈ ((m >>= f) s).1 :=
  ⟨(.ok a, s), hm, hf⟩

theorem xwpl_liftE {α : Type} {n : SMonad DetExt α} {s : State DetExt} {a : α} (h : (a, s) ∈ (n s).1) :
    (.ok a, s) ∈ ((NonDetE.liftE n : PMonad DetExt α) s).1 :=
  ⟨(a, s), h, Set.mem_singleton _⟩

theorem xwpl_reset (q : Priority) : (.ok (), xwu_S q) ∈ ((resetUntypedCap xwu_slot : PMonad DetExt Unit) (xwu_S q)).1 := by
  rw [resetUntypedCap_eq]
  refine xwpl_bindE (xwpl_liftE (xwu_hg q)) ?_
  unfold resetCont
  refine xwpl_bindE (a := bitsOf xwu_cap) (Set.mem_singleton _) (xwpl_bindE (a := objRefOf xwu_cap) (Set.mem_singleton _) ?_)
  rw [if_pos (show freeIndexOf xwu_cap = 0 from rfl)]
  exact Set.mem_singleton _

theorem xwpl_run (q : Priority) : (.ok (), xwu_S q) ∈
    ((invokeUntyped (.retype xwu_slot true xwu_base xwu_base .endpointObject 4 [] false) : PMonad DetExt Unit) (xwu_S q)).1 := by
  unfold invokeUntyped
  refine xwpl_bindE (a := ()) ?_ (xwpl_liftE (xwu_runs q))
  unfold NonDetE.whenE
  rw [if_pos rfl]
  exact xwpl_reset q

theorem xwpl_far (q : Priority) : XugFar (xwu_S q) (xwp_t1, tcbCnodeIndex 0) := by
  refine ⟨(by show xwp_t1 ≠ initGlobalPml4; decide), (by show xwp_t1 ≠ idleThreadPtr; decide), fun c hc => ?_⟩
  have h1 := (getCap_memC hc).1
  have h2 := (getCap_memC (xwu_hg q)).1
  have e : c.1 = xwu_cap := Option.some.inj (h1.symm.trans h2)
  rw [e]
  constructor
  · show ¬ (xwu_base ≤ initGlobalPml4 ∧ initGlobalPml4 ≤ xwu_base + 2 ^ 12 - 1)
    decide
  · show ¬ (xwu_base ≤ idleThreadPtr ∧ idleThreadPtr ≤ xwu_base + 2 ^ 12 - 1)
    decide

/-- **`invokeUntyped_rr_any`**: its premises hold with `reset = true`, it runs on both states, and the PML4 alignment
premise holds. -/
theorem xwpl_untyped : xwe_Joint (xwu_S 0) (xwu_S 1) ∧ XugFar (xwu_S 0) (xwp_t1, tcbCnodeIndex 0) ∧
    XugFar (xwu_S 1) (xwp_t1, tcbCnodeIndex 0) ∧ (xwu_S 0).archState.x64GlobalPml4.toNat % 4096 = 0 ∧
    (.ok (), xwu_S 0) ∈ ((invokeUntyped (.retype xwu_slot true xwu_base xwu_base .endpointObject 4 [] false) :
      PMonad DetExt Unit) (xwu_S 0)).1 ∧
    (.ok (), xwu_S 1) ∈ ((invokeUntyped (.retype xwu_slot true xwu_base xwu_base .endpointObject 4 [] false) :
      PMonad DetExt Unit) (xwu_S 1)).1 ∧
    ReadsEquivX wAagSX (xwu_S 0) (xwu_S 1) ∧ AffectsEquivX wAagSX ExL.lo (xwu_S 0) (xwu_S 1) := by
  obtain ⟨-, -, hI, hA, hG, -, -⟩ := xwu_joint
  have al : (xwu_S 0).archState.x64GlobalPml4.toNat % 4096 = 0 := by
    show initGlobalPml4.toNat % 4096 = 0
    decide
  have h := invokeUntyped_rr_any wAagSX ExL.lo hI hA hG (p := xwp_t1) (cref := tcbCnodeIndex 0) (reset := true)
    (base := xwu_base) (retypeBase := xwu_base) (newType := .endpointObject) (objSz := 4) (slots := []) (isDevice := false)
    (xwc_read 0) (xwp_read (p := xwp_s1) (by decide)) (fun d hd => nomatch hd) (xwc_cdtLab rfl) (xwc_cdtLab rfl)
    (fun _ => ⟨xwpl_far 0, xwpl_far 1⟩) (fun h => nomatch h) (fun h => nomatch h)
    _ (xwpl_run 0) _ (xwpl_run 1)
  exact ⟨xwu_joint, xwpl_far 0, xwpl_far 1, al, xwpl_run 0, xwpl_run 1, h.2⟩

/-! ### The four `xps_*` donation theorems -/

/-- **The premises of the four donation theorems** (`PasRefined`, the head predicate, readable ends). -/
theorem xwpl_donate :
    wAagSX.canRead xwp_t1 ∧ wAagSX.canRead xw2_t3 ∧ wAagSX.canRead xw3_t3 ∧
    (xwe_Joint (σXw 0 none) (σXw 1 none) ∧ XsdHead wAagSX xwp_t1 xw2_ep xw2_t3 false xwp_s1 (σXw 0 none) ∧
      XsdHead wAagSX xwp_t1 xw2_ep xw2_t3 false xwp_s1 (σXw 1 none)) ∧
    (xwe_Joint (σXw 0 (some xw2_r)) (σXw 1 (some xw2_r)) ∧
      XcdHead wAagSX xwp_t1 xw2_ep xw2_t3 xw2_r false xwp_s1 (σXw 0 (some xw2_r)) ∧
      XcdHead wAagSX xwp_t1 xw2_ep xw2_t3 xw2_r false xwp_s1 (σXw 1 (some xw2_r))) ∧
    (xwe_Joint (σXr 0 false (some xw3_sc)) (σXr 1 false (some xw3_sc)) ∧
      XrdScHead wAagSX xw3_t4 xw3_ep xw3_t3 (xw3_pl false) xw3_sc (σXr 0 false (some xw3_sc)) ∧
      XrdScHead wAagSX xw3_t4 xw3_ep xw3_t3 (xw3_pl false) xw3_sc (σXr 1 false (some xw3_sc))) ∧
    (xwe_Joint (σXr 0 true (some xw3_sc)) (σXr 1 true (some xw3_sc)) ∧
      XrdCallHead wAagSX xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) xw3_sc (σXr 0 true (some xw3_sc)) ∧
      XrdCallHead wAagSX xw3_t4 xw3_ep xw3_t3 xw3_r (xw3_pl true) xw3_sc (σXr 1 true (some xw3_sc))) := by
  have ne : (0 : Priority) ≠ 1 := by decide
  exact ⟨xwp_read (p := xwp_t1) (by decide), xwp_read (p := xw2_t3) (by decide), xwp_read (p := xw3_t3) (by decide),
    ⟨xw2_joint ne none (Or.inl rfl), xw2_donHead 0, xw2_donHead 1⟩,
    ⟨xw2_joint ne _ (Or.inr rfl), xw2_callDonHead 0, xw2_callDonHead 1⟩,
    ⟨xw3_joint ne false _ (Or.inr rfl), xw3_scHead 0, xw3_scHead 1⟩,
    ⟨xw3_joint ne true _ (Or.inr rfl), xw3_callDonHead 0, xw3_callDonHead 1⟩⟩

end

end Fl4Proofs.P4
