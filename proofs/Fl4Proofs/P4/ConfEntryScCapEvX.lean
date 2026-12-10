/-
P4 (DESIGN.md §9), x86_64 confidentiality **W22 S2 block C1: the SC-cap `Call` body keeps the two worlds `ReadsEquivX` / `AffectsEquivX lo`** (`ConfEntryScCapEvX`, over `ConfEntryScCapBodyX`; prefix `sce_`).

**This is the spec-side output half of a closed theorem, not a closed theorem**: `sce_pair` says that every outcome of `fl4HandleSyscall true .sysCall` from `cwr_s0 scl_c scl_m` and every outcome from `cwr_sh scl_c scl_m`
are `ReadsEquivX aagWX ∧ AffectsEquivX aagWX lo` after `liftX … xExt` (the body only; the entry, the `J`/`P`/`L` layer for the `cwr_` worlds and the Rust run are not here).
`scb_body` gives the one outcome of each world and their `cewx2_R`; `cewxc_reads` / `cewxc_affects` turn that into the two equivalences (the outcome keeps the arch state, so no FPU owner).
* `sce_out_eq`, `sce_E`: if the root thread is schedulable (its SC `rS` is active; both `stsAct`s are then the identity) the outcome is two object writes (`rS` := the consumed-updated SC, `rT` := `sce_x4`), and the entry invariant `cewu_E` survives the body. This is the preservation the `cewc_event`-style combinators need;
  the `cwr_` instances of `cewt_J`/`cewu_E` at the state after the `FaultIP` write, and the combinator itself, are not here.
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

/-! ## The entry invariant after the body -/

/-- The root TCB at the end. -/
def sce_x4 (x : Tcb) (c : SchedContext) : Tcb := { scb_x3 x (scb_ms c) with tcbState := .running }

theorem sce_sts_rq (σ : State Unit) (t : ObjRef) : (stsAct σ t).releaseQueue = σ.releaseQueue := by
  unfold stsAct; split <;> rfl

theorem sce_sts_id {σ' : State Unit} {t : ObjRef} (hs : schedulable t σ' = true) : stsAct σ' t = σ' := by
  unfold stsAct
  rw [if_neg]
  rintro ⟨-, -, h⟩
  exact h hs

/-- **With the root thread schedulable, the two `stsAct`s are the identity and the outcome is two object writes.** -/
theorem sce_out_eq {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (hE : cewu_E σ) (h : ScbH σ x c n)
    (hsc : x.tcbSchedContext = some rS.bv) (hact : scActive c = true) :
    scb_out σ x c n = { σ with kheap := (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n)))
      rT.bv (some (.tcb (sce_x4 x c)))) } := by
  have hrq : σ.releaseQueue = [] := hE.K.2.1
  have h1 : schedulable rT.bv (updK σ rT.bv (.tcb (scb_xr x))) = true :=
    schedulable_of (x := scb_xr x) (y := c) (n := n) (scp := rS.bv) (by simp) hsc rfl
      (by rw [updK_kheap, Function.update_of_ne (by decide)]; exact h.sc) hact (by simp [updK, hrq])
  have h2 : schedulable rT.bv (updK (scb_c σ x c n) rT.bv (.tcb { scb_x3 x (scb_ms c) with tcbState := .running })) = true :=
    schedulable_of (x := { scb_x3 x (scb_ms c) with tcbState := .running }) (y := scb_sc c) (n := n) (scp := rS.bv) (by simp) hsc rfl
      (by have hne : rS.bv ≠ rT.bv := by decide
          simp [scb_c, scb_b, scb_a, updK, scb_sts_kheap, Function.update_of_ne hne]) hact (by simp [scb_c, scb_b, scb_a, updK, hrq, sce_sts_rq])
  unfold scb_out
  rw [sce_sts_id h2]
  unfold scb_c scb_b scb_a
  rw [sce_sts_id h1]
  refine congrArg (fun k => ({ σ with kheap := k } : State Unit)) ?_
  funext q
  simp only [updK, Function.update_apply, sce_x4]
  split_ifs <;> first | rfl | (subst_vars; simp_all) | simp_all

/-- **The entry invariant `cewu_E` survives the whole body** (root thread schedulable). -/
theorem sce_E {σ : State Unit} {x : Tcb} {c : SchedContext} {n : Nat} (hE : cewu_E σ) (h : ScbH σ x c n)
    (hsc : x.tcbSchedContext = some rS.bv) (hact : scActive c = true) : cewu_E (scb_out σ x c n) := by
  rw [sce_out_eq hE h hsc hact]
  obtain ⟨a1, a2, a3, a4, tc, hk, hy, hs⟩ := hE.K
  have hcur := hE.cur
  have hxt : tc = x := by
    rw [hcur] at hk
    exact KernelObject.tcb.inj (Option.some.inj (hk.symm.trans h.tcb))
  subst hxt
  have kT : (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (sce_x4 tc c)))) rT.bv = some (.tcb (sce_x4 tc c)) := Function.update_self ..
  have kS : (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (sce_x4 tc c)))) rS.bv = some (.schedContext (scb_sc c) n) := by
    rw [Function.update_of_ne (by decide)]; exact Function.update_self ..
  have kN : ∀ q, q ≠ rT.bv → q ≠ rS.bv → (Function.update (Function.update σ.kheap rS.bv (some (.schedContext (scb_sc c) n))) rT.bv
      (some (.tcb (sce_x4 tc c)))) q = σ.kheap q := by
    intro q h1 h2
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  refine
    { K := ⟨a1, a2, a3, ?_, sce_x4 tc c, ?_, hy, rfl⟩ -- audit:anon-ok
      dt := hE.dt
      rqs := hE.rqs
      idle := hE.idle
      cur := hE.cur
      itcb := ?_
      csc := ?_
      ne := hE.ne
      root := ?_ }
  · intro q tc' hq
    dsimp only at hq
    by_cases e1 : q = rT.bv
    · rw [e1, kT] at hq
      have := KernelObject.tcb.inj (Option.some.inj hq)
      rw [← this]
      exact a4 rT.bv tc (by rw [← hcur]; exact hk)
    · by_cases e2 : q = rS.bv
      · rw [e2, kS] at hq; cases hq
      · rw [kN q e1 e2] at hq; exact a4 q tc' hq
  · dsimp only
    rw [hcur]; exact kT
  · obtain ⟨itc, hit, i1, i2, i3, i4⟩ := hE.itcb
    refine ⟨itc, ?_, i1, i2, i3, i4⟩ -- audit:anon-ok
    dsimp only
    rw [kN idT.bv (by decide) (by decide)]; exact hit
  · obtain ⟨sc, n', hsc'⟩ := hE.csc
    by_cases e : σ.curSc = rS.bv
    · exact ⟨scb_sc c, n, by dsimp only; rw [e]; exact kS⟩
    · have e2 : σ.curSc ≠ rT.bv := fun e3 => by rw [e3, h.tcb] at hsc'; cases hsc'
      exact ⟨sc, n', by dsimp only; rw [kN _ e2 e]; exact hsc'⟩
  · obtain ⟨tc2, hk2, hfh⟩ := hE.root
    have : tc2 = tc := KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans h.tcb))
    subst this
    exact ⟨sce_x4 tc2 c, kT, hfh⟩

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
