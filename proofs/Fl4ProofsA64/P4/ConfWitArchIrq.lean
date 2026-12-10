/-
P4 (DESIGN.md §9), confidentiality **C7-A2, `ConfWitArchIrq`**: the real execution of `armIRQControlInvocation` (`archIrqControl_rr`), the arm that first runs the opaque machine operation `setIRQTrigger` and then installs an IRQ handler
(`setIrqState .irqSignal irq`, `capInsert (.irqHandlerCap irq) csSlot hS`), in two runs that differ in the hidden notification `0` (policy `gD`, the states of `ConfWitIrqCtl`).
`machineOpLift (setIRQTriggerImpl irq trigger)` is opaque: its outcome exists (`ignoreFailure`) but is not computed; it changes only the opaque rest (`restSet`), so the handler installation then runs from `restSet σ mr` and
produces the same cap in the subject's CNode (`arm_shape`, the `run_shape` of `ConfWitIrqCtl` from that start). `ArchIrqPre` holds: control and handler slot are the subject's CNode `4`.
Gives `PolicyWfNI`, `PasRefined` of both entry states and both outcomes, `s ≠ t`, equal values, related and different outcomes. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitIrqCtl
import Fl4ProofsA64.P4.ConfInvArchIrq

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical
noncomputable section

/-- A lifted machine operation has an outcome (`ignoreFailure`). -/
theorem lift_ex (f : MachineRestMonad Unit) (ms : MachineState) : ∃ ms', ((), ms') ∈ (machineOpLift f ms).1 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ (ignoreFailure f ms.machineStateRest).1 := by
    unfold ignoreFailure
    by_cases h : (f ms.machineStateRest).1 = ∅
    · exact ⟨((), ms.machineStateRest), by simp [h]⟩
    · rw [if_neg h]; exact Set.nonempty_iff_ne_empty.2 h
  exact ⟨{ ms with machineStateRest := a.2 }, (ms.machineStateRest, ms), rfl, (a, ms), ⟨ha, rfl⟩, ((), { ms with machineStateRest := a.2 }), rfl, rfl⟩

theorem arm_shape {irq : Irq} {o : Notification} (ho : o = nIdle ∨ o = nAct) (mr : MachineStateRest) {x : Unit × State DetExt}
    (hx : x ∈ ((do setIrqState .irqSignal irq; capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit) (restSet (emb (jS (fBase o))) mr)).1) :
    WitSt (trunc x.2) ∧ x.2.kheap 0 = some (.notification o) := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := setIrqState_mem hy1
  subst e1
  have hk : (irqSt (restSet (emb (jS (fBase o))) mr) irq .irqSignal).kheap 4 = some (.cnode 1 csF) := by
    simp [irqSt, restSet, emb, jS_kheap, jK]
  obtain ⟨sk, sc, si, sa⟩ := ci_shape hk rfl h1
  have S := jS_witSt (fBase_ok o (ntfn_ok ho))
  have hO : WitObj 4 (.cnode 1 (hC irq)) := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, hC irq, rfl, by decide, fun l c hc => ?_⟩))))
    simp only [hC, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr (ExtCap.irqH irq)))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)
  refine ⟨(S.upd 4 hO).of_eq (σ' := trunc x.2) ?_ ?_ ?_ ?_, ?_⟩
  · simp only [updK_kheap]; exact sk
  · exact sc.trans rfl
  · exact si.trans rfl
  · show x.2.archState.armAsidTable = _
    rw [sa]; rfl
  · rw [sk, Function.update_of_ne (by decide)]
    simp [irqSt, restSet, emb, jS_kheap, jK, fBase]

/-- The arm invocation: IRQ `irq`, handler slot `hS`, control slot `csSlot`. -/
def armI (irq : Irq) (trigger : Bool) : ArchIrqControlInvocation := .armIRQControlInvocation irq hS csSlot trigger

theorem arm_run (irq : Irq) (trigger : Bool) (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    ∃ s', ((Except.ok (), s') ∈ ((archInvokeIrqControl (armI irq trigger) : PMonad DetExt Unit) (emb (jS (fBase o)))).1) ∧
      WitSt (trunc s') ∧ s'.kheap 0 = some (.notification o) := by
  obtain ⟨ms', h⟩ := lift_ex (setIRQTriggerImpl irq trigger) (emb (jS (fBase o))).machineState
  have hd : ((), { emb (jS (fBase o)) with machineState := ms' }) ∈
      ((doMachineOp (machineOpLift (setIRQTriggerImpl irq trigger)) : SMonad DetExt Unit) (emb (jS (fBase o)))).1 :=
    ⟨(_, _), rfl, (((), ms'), _), ⟨h, rfl⟩, ((), _), rfl, rfl⟩
  obtain ⟨mr, e⟩ := doMachineOp_lift_rest _ hd
  have hk : (restSet (emb (jS (fBase o))) mr).kheap 4 = some (.cnode 1 csF) := by simp [restSet, emb, jS_kheap, jK]
  obtain ⟨⟨u, s'⟩, hs'⟩ := NEat.bind_of (f := fun _ => (capInsert (.irqHandlerCap irq) csSlot hS : SMonad DetExt Unit)) () _ (setIrq_memD (restSet (emb (jS (fBase o))) mr) irq .irqSignal)
    (ci_ne (irqSt (restSet (emb (jS (fBase o))) mr) irq .irqSignal) irq hk)
  cases u
  have hs0 := hs'
  rw [← e] at hs'
  exact ⟨s', ⟨((), s'), ⟨_, hd, hs'⟩, rfl⟩, arm_shape (irq := irq) ho mr hs0⟩

theorem armIrq_witness (irq : Irq) (trigger : Bool) :
    PolicyWfNI (wAag gD ExL.lo) ∧ PasRefined (wAag gD ExL.lo) (emb (jS (fBase nIdle))) ∧ PasRefined (wAag gD ExL.lo) (emb (jS (fBase nAct))) ∧
    emb (jS (fBase nIdle)) ≠ emb (jS (fBase nAct)) ∧
    ∃ x y, x ∈ ((archInvokeIrqControl (armI irq trigger) : PMonad DetExt Unit) (emb (jS (fBase nIdle)))).1 ∧
      y ∈ ((archInvokeIrqControl (armI irq trigger) : PMonad DetExt Unit) (emb (jS (fBase nAct)))).1 ∧ x.1 = y.1 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧
      PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, hne⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  have hRe := ReadsEquiv.emb hR
  have hAe := AffectsEquiv.emb hA
  obtain ⟨s', hs', S1, k1⟩ := arm_run irq trigger nIdle (Or.inl rfl)
  obtain ⟨t', ht', S2, k2⟩ := arm_run irq trigger nAct (Or.inr rfl)
  have pI := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nIdle (ntfn_ok (Or.inl rfl)))))
  have pA := pasRefined_emb.2 (wit_refinedD (jS_witSt (fBase_ok nAct (ntfn_ok (Or.inr rfl)))))
  have h4 : (wAag gD ExL.lo).canRead 4 := canRead_of_owned (by simp [wAag])
  have rr := archIrqControl_rr (wAag gD ExL.lo) ExL.lo gD_policyWfNI hRe hAe (armI irq trigger) ⟨h4, h4, rfl, pI⟩ ⟨h4, h4, rfl, pA⟩ _ hs' _ ht'
  refine ⟨gD_policyWfNI, pI, pA, fun h => hne (emb_injective h), _, _, hs', ht', rr.1, rr.2.1, rr.2.2,
    pasRefined_trunc.1 (wit_refinedD S1), pasRefined_trunc.1 (wit_refinedD S2), fun h => ?_⟩
  have e : s'.kheap 0 = t'.kheap 0 := congrArg (fun σ : State DetExt => σ.kheap 0) h
  rw [k1, k2] at e
  exact pair_ne (by simpa using e)


end
end Fl4ProofsA64.P4
