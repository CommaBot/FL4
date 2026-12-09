/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4 TCB, `copyRegisters` resuming the target** (`invokeTcb`, l4v
`copy_registers_reads_respects`): the arm `ConfTcbAllX` excluded (`RschPre` was not carried through `restart`).

Without suspending the source, `copyRegisters ... resumeTarget` is `restart dest` (`restart_rr`) followed by the arm without resume
(`copyRegisters_rr`); `xc4r_restart` carries `RschPre` between them. Premises, all [S]: `RestPreX` for the target in both runs and
`RschPre` at entry. With both flags (`suspend` then `restart`) the premises of `restart` would be asked of the state after `suspend`: not
covered. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfC4RschRestartX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xc4c_liftE {ε α : Type} {m : SMonad DetExt α} {σ : State DetExt} {x : α × State DetExt} (h : x ∈ (m σ).1) :
    ((Except.ok x.1, x.2) : Except ε α × State DetExt) ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) σ).1 := by
  unfold NonDetE.liftE
  first
  | exact ⟨x, h, rfl⟩
  | (rw [ExceptT.run_lift]; exact ⟨x, h, rfl⟩)

theorem xc4c_wf (m : SMonad DetExt Unit) (σ : State DetExt) : ((), σ) ∈ ((NonDet.when (false = true) m : SMonad DetExt Unit) σ).1 := by
  unfold NonDet.when
  rw [if_neg (by decide)]
  rfl

/-- **`copyRegisters`** resuming the target, the source not suspended. -/
theorem copyRegisters_resume_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {dest src : ObjRef} (hd : aag.canRead dest) (hs : aag.canRead src) (frame integer : Bool)
    (a : ArchCopyRegisterSets) (hr : RschPre aag s) (h : RestPreX aag dest s) (h' : RestPreX aag dest t) :
    ERun aag l (invokeTcb (.copyRegisters dest src false true frame integer a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_when_false hI hA _) (fun _ s1 t1 h1 g1 I1 A1 => ?_)
  obtain rfl : s1 = s := (Prod.mk.inj (pure_mem (by unfold NonDet.when at h1; rwa [if_neg (by decide)] at h1))).2
  obtain rfl : t1 = t := (Prod.mk.inj (pure_mem (by unfold NonDet.when at g1; rwa [if_neg (by decide)] at g1))).2
  refine rr_bind (xtcr_when I1 A1 fun _ => restart_rr I1 A1 hd h h') (fun _ s2 t2 h2 g2 I2 A2 => ?_)
  have r2 : RschPre aag s2 := by
    unfold NonDet.when at h2
    rw [if_pos rfl] at h2
    exact xc4r_restart hd hr h h2
  intro x hx y hy
  have R := copyRegisters_rr I2 A2 hd hs false frame integer a r2 (fun c => absurd c (by decide))
  have HX : (Except.ok x.1, x.2) ∈ ((invokeTcb (.copyRegisters dest src false false frame integer a) :
      PMonad DetExt (List Data)) s2).1 := by
    unfold invokeTcb
    exact xc4c_liftE ⟨((), s2), xc4c_wf _ _, ⟨((), s2), xc4c_wf _ _, hx⟩⟩
  have HY : (Except.ok y.1, y.2) ∈ ((invokeTcb (.copyRegisters dest src false false frame integer a) :
      PMonad DetExt (List Data)) t2).1 := by
    unfold invokeTcb
    exact xc4c_liftE ⟨((), t2), xc4c_wf _ _, ⟨((), t2), xc4c_wf _ _, hy⟩⟩
  obtain ⟨e, I, A⟩ := R _ HX _ HY
  exact ⟨Except.ok.inj e, I, A⟩

end

end Fl4Proofs.P4
