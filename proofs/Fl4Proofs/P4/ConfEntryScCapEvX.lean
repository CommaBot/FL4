/-
P4 (DESIGN.md §9), x86_64 confidentiality **W22 S2 block C1: the SC-cap `Call` body keeps the two worlds `ReadsEquivX` / `AffectsEquivX lo`** (`ConfEntryScCapEvX`, over `ConfEntryScCapBodyX`; prefix `sce_`).

**This is the spec-side output half of a closed theorem, not a closed theorem**: `sce_pair` says that every outcome of `fl4HandleSyscall true .sysCall` from `cwr_s0 scl_c scl_m` and every outcome from `cwr_sh scl_c scl_m`
are `ReadsEquivX aagWX ∧ AffectsEquivX aagWX lo` after `liftX … xExt` (the body only; the entry, the `J`/`P`/`L` layer for the `cwr_` worlds and the Rust run are not here).
`scb_body` gives the one outcome of each world and their `cewx2_R`; `cewxc_reads` / `cewxc_affects` turn that into the two equivalences (the outcome keeps the arch state, so no FPU owner).
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapBodyX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

theorem sce_sts_arch (σ : State Unit) (t : ObjRef) : (stsAct σ t).archState = σ.archState := by
  unfold stsAct; split <;> rfl

theorem sce_arch (σ : State Unit) (x : Tcb) (c : SchedContext) (n : Nat) : (scb_out σ x c n).archState = σ.archState := by
  simp only [scb_out, scb_c, scb_b, scb_a, sce_sts_arch, updK]

theorem sce_out_equiv :
    ReadsEquivX aagWX (liftX (scb_out (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) xExt)
        (liftX (scb_out (cwr_sh scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX (scb_out (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) xExt)
        (liftX (scb_out (cwr_sh scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0) xExt) := by
  have hf : (scb_out (cwr_s0 scl_c scl_m) (cwr_xr scl_c scl_m) rootScV 0).archState.x64CurrentFpuOwner = none := by
    rw [sce_arch]; rfl
  exact ⟨cewxc_reads scb_body.2.2 xExt hf, cewxc_affects scb_body.2.2 xExt hf⟩

/-- **All pairs of outcomes** of the SC-cap `Call` body from the two worlds are `ReadsEquivX ∧ AffectsEquivX lo`. -/
theorem sce_pair :
    ∀ a ∈ ((fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) (cwr_s0 scl_c scl_m)).1,
      ∀ b ∈ ((fl4HandleSyscall (Z := Unit) true .sysCall : PMonad Unit Unit) (cwr_sh scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ha b hb
  rw [scb_body.1 a] at ha
  rw [scb_body.2.1 b] at hb
  rw [ha, hb]
  exact sce_out_equiv

end

end Fl4Proofs.P4
