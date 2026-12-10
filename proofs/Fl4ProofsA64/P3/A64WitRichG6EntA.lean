/-
P3 (aarch64, A64 P7, line `rich`, E3 part 3): **the entry-phase facts of `JStage3EntryA` at `w1r`** (`curInv`, `offOK`,
`offReady`, `actIdle`, `curScNotIdle`, `validTime`, `sact`).

Before `schedule` the current thread is core 0's idle thread, the current SC is `idleScPtr`, and a `switchThread` to the root TCB
is pending (the root TCB, bound to `vb`, is `schedulable`: running, active SC `SCb`, off the release queue). The new objects are
off every address these facts read (`richK_oldqEnt`), and `rootTcbBA` differs from `rootTcbA` in the VCPU binding only.

Hypotheses: `BootLay1`, `BootLayA`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG6A
import Fl4ProofsA64.P3.Stage3FBootA
import Fl4ProofsA64.P3.ScCfgEntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section
open Classical

section ent
variable {kb ib now mt sl : U64} {nc : Nat}

/-- A spec object at an old address (below the new block, off the replaced objects) is `w1`'s. -/
theorem richK_oldqEnt (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) {q : U64} (h : q.val < S2n) (hp : q.val ≠ PLn) (hrt : q.val ≠ RTb) (hrr : q.val ≠ RRn) :
    richKA kb ib nc now mt sl (specPtr q) = w1KA kb ib nc now mt sl (specPtr q) := by
  have h1 : specPtr q ≠ specPtr (bwv TVn) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vTV] at this; omega
  have h2 : specPtr q ≠ specPtr (bwv VRn) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vVR] at this; omega
  have h3 : specPtr q ≠ specPtr (bwv VBn) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vVB] at this; omega
  have h4 : specPtr q ≠ specPtr (bwv RTb) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vRT'] at this; omega
  have h5 : specPtr q ≠ specPtr (bwv RRb) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vRR] at this; omega
  have h6 : specPtr q ≠ specPtr (bwv FRn) := fun e => by
    have := congrArg UScalar.val (specPtr_inj e); rw [vFR] at this; omega
  rw [richK_old h1 h2 h3 h4 h5 h6, w1vK_old hL hK P h hp]

theorem rich_idle_k (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    richKA kb ib nc now mt sl (specPtr (idleTA ib 0)) =
      some (.tcb (idleTcbA (scRenA (bootMA ib nc) (idleSA ib 0)))) := by
  have := idleTA_val' hL hL.nc0
  have hib := P.ibR
  have hnc := P.w0.nc128
  have hn0 := hL.nc0
  rw [richK_oldqEnt hL hK P (by omega) (by omega) (by omega) (by omega)]
  exact w1KA_idle hL P hL.nc0

theorem rich_idleSc_k (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    richKA kb ib nc now mt sl idleScPtr = some (.schedContext (idleScObjA now mt (specPtr (idleTA ib 0))) 0) := by
  have e := richK_oldqEnt (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl) hL hK P (q := fl4Ptr idleScPtr)
    (by rw [fl4Ptr_idleSc]; omega) (by rw [fl4Ptr_idleSc]; omega) (by rw [fl4Ptr_idleSc]; omega)
    (by rw [fl4Ptr_idleSc]; omega)
  rw [specPtr_fl4Ptr] at e
  rw [e]
  exact w1KA_sc0 hL

theorem rich_sc_k (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    richKA kb ib nc now mt sl (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 0) := by
  rw [richK_oldqEnt hL hK P (by rw [vSC]; omega) (by rw [vSC]; omega) (by rw [vSC]; omega) (by rw [vSC]; omega)]
  exact w1KA_sc

/-- **The entry-phase facts at `w1r`.** -/
theorem rich_entry {r : U64} {uw : U64 → U64} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    CurInvA (richSUA kb ib nc now mt sl uw) ∧ OffOKA (richSUA kb ib nc now mt sl uw) ∧
      OffReadyA (richSUA kb ib nc now mt sl uw) ∧ ActIdleA (richSUA kb ib nc now mt sl uw) ∧
      SActA (richSUA kb ib nc now mt sl uw) := by
  have ht := rich_idle_k (now := now) (mt := mt) (sl := sl) hL hK P
  have hsc := rich_idleSc_k (kb := kb) (nc := nc) (now := now) (mt := mt) (sl := sl) hL hK P
  have hb : (idleTcbA (scRenA (bootMA ib nc) (idleSA ib 0))).tcbSchedContext = some idleScPtr := by
    rw [bootRen0 hL]; rfl
  have hc : (richSUA kb ib nc now mt sl uw).consumedTime = 0 := rfl
  have hr : (richSUA kb ib nc now mt sl uw).releaseQueue = [] := rfl
  have hy : (richSUA kb ib nc now mt sl uw).kheap (richSUA kb ib nc now mt sl uw).curSc =
      some (.schedContext (idleScObjA now mt (specPtr (idleTA ib 0))) 0) := hsc
  have ht' : (refillHd (idleScObjA now mt (specPtr (idleTA ib 0)))).rTime.toNat ≤
      (richSUA kb ib nc now mt sl uw).curTime.toNat := Nat.le_refl _
  refine ⟨⟨⟨_, ht, hb, rfl⟩, ⟨_, _, hsc⟩, fun e => (e rfl).elim, by simp [hr]⟩,
    ?_, ?_, ⟨?_, ⟨_, ht, hb, rfl, by simp [hr]⟩⟩, ⟨?_, ⟨_, ht, Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  · intro hu
    rw [hc] at hu; exact (BitVec.lt_irrefl _ hu).elim
  · intro z k hz
    rw [hy] at hz; cases hz
    simp only [hc]
    simpa using ht'
  · intro t e
    change SchedulerAction.switchThread (specPtr (bwv RTb)) = .switchThread t at e
    cases e
    have hkt := richK_rt (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl)
    have hks := rich_sc_k (kb := kb) (ib := ib) (nc := nc) (now := now) (mt := mt) (sl := sl) hL hK P
    unfold schedulable
    apply decide_eq_true
    have ht0 : tcbsOf (richSUA kb ib nc now mt sl uw) (specPtr (bwv RTb)) = some rootTcbBA := by
      show tcbsOfKh (richKA kb ib nc now mt sl) (specPtr (bwv RTb)) = _
      simp [tcbsOfKh, optMap, tcbOf, hkt]
    have hs0 : scsOf (richSUA kb ib nc now mt sl uw) (specPtr (bwv SCb)) = some (rootScA now sl) := by
      show scsOfKh (richKA kb ib nc now mt sl) (specPtr (bwv SCb)) = _
      simp [scsOfKh, optMap, scOf, hks]
    simp [optPred, optMapSome, optMap, ht0, hs0, rootTcbBA, rootTcbA, rootScA, scActive, activeSc, hr, runnable]
  · intro u h
    change SchedulerAction.switchThread (specPtr (bwv RTb)) = .switchThread u at h
    injection h with h
    subst h
    exact ⟨fun e => idle_ne_rtA hL P hL.nc0 e.symm, fun e => idle_ne_rtA hL P hL.nc0 e.symm⟩

end ent

end

end Fl4ProofsA64.P3.Wit
