/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, W1: the donating fault event, the world and the premises**: `ConfWitTop2FaultX1`'s world
with the faulting thread `t` owning the current budget context (`scTcb = t`, empty reply stack) -- the case `xfw_handleFault_rr` cannot cover.
It shows that `Xc4Head` holds in both runs, that the runs are `ReadsEquivX`/`AffectsEquivX`, that the event premise
`FaultEvPreX .. (Xc4CurFault ..)` holds (budget check and time stamp included), and applies `xc4ft_event_unknownSyscall_rrX`. It does
**not** compute the run of the donating `handle_fault` (no result existence, no `callKernel`; see DESIGN.md X-C4). No premises beyond
[P] none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitTop2FaultX1
import Fl4Proofs.P4.ConfC4FaultEvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

def xwc4ft_tcb : Tcb := { xwh_tT with tcbSchedContext := some xwp_s1 }
def xwc4ft_sc : SchedContext := { xwsy_sc with scTcb := some xwh_t }

def xwc4ft_h (q : Priority) : State DetExt :=
  let σ : State DetExt := updK (updK (σXh q) xwh_t (.tcb xwc4ft_tcb)) xwp_s1 (.schedContext xwc4ft_sc 0)
  { σ with curThread := xwh_t, curTime := gctCur σ.machineState.timeState σ.machineState.lastMachineTime, domainTime := -1 }
def xwc4ft_h0 (q : Priority) : State DetExt := tsF (xwc4ft_h q)

theorem xwc4ft_hts (q : Priority) : (xwc4ft_h0 q).consumedTime = 0 ∧ (xwc4ft_h0 q).domainTime = -1 := by
  have c : gctCur (xwc4ft_h q).machineState.timeState (xwc4ft_h q).machineState.lastMachineTime - (xwc4ft_h q).curTime = 0 :=
    BitVec.sub_self _
  have c0 : (xwc4ft_h q).consumedTime = 0 := rfl
  have d : (xwc4ft_h q).domainTime = -1 := rfl
  refine ⟨?_, ?_⟩
  · show (xwc4ft_h q).consumedTime + (gctCur _ _ - (xwc4ft_h q).curTime) = 0
    rw [c, c0]; exact BitVec.add_zero _
  · show (if numDomains > 1 then (if _ + MIN_BUDGET ≥ (xwc4ft_h q).domainTime then 0 else (xwc4ft_h q).domainTime - _)
      else (xwc4ft_h q).domainTime) = -1
    rw [c, d]
    split_ifs with h1 h2
    · exact absurd h2 xtw_minb
    · exact BitVec.sub_zero _
    · rfl

theorem xwc4ft_hsuff (q : Priority) : readScRefillSufficient (xwc4ft_h0 q).curSc (xwc4ft_h0 q).consumedTime (xwc4ft_h0 q) = some true := by
  have e : (xwc4ft_h0 q).curSc = xwp_s1 := rfl
  have k : (xwc4ft_h0 q).kheap xwp_s1 = some (.schedContext xwc4ft_sc 0) := by
    show Function.update (updK (σXh q) xwh_t (.tcb xwc4ft_tcb)).kheap xwp_s1 (some (KernelObject.schedContext xwc4ft_sc 0)) xwp_s1 = _
    rw [Function.update_self]
  have m : MIN_BUDGET ≤ refillCapacity 0 { rTime := 0, rAmount := -1 } := by
    have h : ∀ k : BitVec 64, k ≤ (if (-1 : BitVec 64) < 0 then 0 else -1 - 0) := fun k => by
      rw [if_neg (by bv_omega)]; bv_omega
    exact h MIN_BUDGET
  rw [e, (xwc4ft_hts q).1]
  have r : xwc4ft_sc.scRefills = [{ rTime := 0, rAmount := -1 }] := rfl
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  simp [bind, ReaderT.bind, k, r, refillSufficient, refillHd, m, Lookup.oreturn, Lookup.ofail, Lookup.oassert]
  exact m

theorem xwc4ft_hnexp (q : Priority) : isCurDomainExpired (xwc4ft_h0 q) = false := by
  unfold isCurDomainExpired
  rw [(xwc4ft_hts q).2]
  exact decide_eq_false (fun h => absurd h.2 (by show (-1 : BitVec 64) ≠ 0; decide))

theorem xwc4ft_hread : wAagSX.canRead xwh_t ∧ wAagSX.canRead xwh_ep ∧ wAagSX.canRead xwp_s1 ∧ wAagSX.canRead xwh_d :=
  ⟨xwp_read (p := xwh_t) (by decide), xwp_read (p := xwh_ep) (by decide), xwp_read (p := xwp_s1) (by decide),
    xwp_read (p := xwh_d) (by decide)⟩

theorem xwc4ft_head (q : Priority) : Xc4Head wAagSX xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f xwp_s1 (xwc4ft_h0 q) where
  thread := ⟨xwc4ft_tcb, rfl, rfl, rfl⟩
  nt := fun tb h => by cases h
  ep := ⟨[], rfl⟩
  dest := ⟨xwh_tD, xwh_pl, rfl, rfl, rfl, rfl⟩
  reply := ⟨_, rfl, rfl⟩
  td := by decide
  grant := Or.inl (by simp [xwh_R])
  ctx := ⟨xwc4ft_sc, 0, rfl, rfl, fun r0 rs h => by simp [xwc4ft_sc, xwsy_sc, xtw_sc, xww_sc, defaultSchedContext] at h⟩
  dcur := by show xwh_d ≠ xwh_t; decide
  swok := fun p h => by cases h
  swsc := fun p x sc h => by cases h

theorem xwc4ft_hpre : FaultEvPreX wAagSX ExL.lo (Xc4CurFault wAagSX (.unknownSyscallException (BitVec.ofNat 64 0)))
    (xwc4ft_h 0) (xwc4ft_h 1) := fun s1 t1 h1 h2 => by
  rw [(Prod.mk.inj (uts_mem h1)).2, (Prod.mk.inj (uts_mem h2)).2]
  refine ⟨Or.inr ⟨⟨xwc4ft_hread.2.2.1, xwc4ft_hsuff 0⟩, xwc4ft_hnexp 0⟩, fun s2 t2 g1 g2 => ?_⟩
  rw [(Prod.mk.inj (checkBudgetRestart_suffX (xwc4ft_hsuff 0) (xwc4ft_hnexp 0) g1)).2,
    (Prod.mk.inj (checkBudgetRestart_suffX (xwc4ft_hsuff 1) (xwc4ft_hnexp 1) g2)).2]
  exact ⟨xwc4ft_hread.1, fun _ => Or.inr ⟨xwh_ep, xwh_d, xwh_r, 0, xwh_R, xwp_s1, xwc4ft_hread.2.1, xwc4ft_hread.2.2.2,
    xwc4ft_hread.2.2.1, xwc4ft_head 0, xwc4ft_head 1⟩⟩

theorem xwc4ft_hE : ReadsEquivX wAagSX (xwc4ft_h 0) (xwc4ft_h 1) ∧ AffectsEquivX wAagSX ExL.lo (xwc4ft_h 0) (xwc4ft_h 1) := by
  have j := xwh_joint (q := 0) (q' := 1) (by decide)
  have W1 := xbl_write2 j.2.2.1 j.2.2.2.1 xwh_t (a := .tcb xwc4ft_tcb) (b := .tcb xwc4ft_tcb) trivial trivial fun _ => rfl
  have W2 := xbl_write2 W1.1 W1.2 xwp_s1 (a := .schedContext xwc4ft_sc 0) (b := .schedContext xwc4ft_sc 0) trivial trivial fun _ => rfl
  exact ⟨{ W2.1 with states := fun d hd => { (W2.1.states d hd) with }, curThread := rfl, curTime := rfl, domainTime := rfl },
    fun h => { (W2.2 h) with }⟩

/-- **The donating fault event witness (premises)**: both runs satisfy `Xc4Head`, the pair is equivalent, the event premise holds,
and every pair of results of the event stage is related. -/
theorem xwc4ft_witness :
    Xc4Head wAagSX xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f xwp_s1 (xwc4ft_h0 0) ∧
    Xc4Head wAagSX xwh_t xwh_ep xwh_d xwh_r 0 xwh_R xwh_f xwp_s1 (xwc4ft_h0 1) ∧
    ReadsEquivX wAagSX (xwc4ft_h 0) (xwc4ft_h 1) ∧ AffectsEquivX wAagSX ExL.lo (xwc4ft_h 0) (xwc4ft_h 1) ∧
    FaultEvPreX wAagSX ExL.lo (Xc4CurFault wAagSX (.unknownSyscallException (BitVec.ofNat 64 0))) (xwc4ft_h 0) (xwc4ft_h 1) ∧
    ∀ x ∈ (evStageX (.unknownSyscall 0) (xwc4ft_h 0)).1, ∀ y ∈ (evStageX (.unknownSyscall 0) (xwc4ft_h 1)).1,
      ReadsEquivX wAagSX x.2 y.2 ∧ AffectsEquivX wAagSX ExL.lo x.2 y.2 :=
  ⟨xwc4ft_head 0, xwc4ft_head 1, xwc4ft_hE.1, xwc4ft_hE.2, xwc4ft_hpre,
    xc4ft_event_unknownSyscall_rrX xwc4ft_hE.1 xwc4ft_hE.2 0 xwc4ft_hpre⟩

end

end Fl4Proofs.P4

#print axioms Fl4Proofs.P4.xwc4ft_witness
