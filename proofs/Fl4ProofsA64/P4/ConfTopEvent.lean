/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D2b: `handleEvent` (every event) and the front of `callKernel`** at `Z = DetExt`.
`.syscallEvent` is `syscallEvent_rr` (D2a). The other events share the prefix `updateTimeStamp; checkBudgetRestart; when restart B` (`pfx_rr`, with `CbrPre`), `B` being
`handleFault` (`unknownSyscall`, `userLevelFault`, from `handleFault_null_rr`/`handleFault_ep_rr` under `FhQ`), `handleVmFault` under `catch` (`vmFaultEvent`) or `handleHypervisorFault`; `.interrupt` is `checkBudget` then
`maybeHandleInterrupt false` (`gaiRes0`: no kernel-IRQ filter). Arm-only [S/C6]: `VmRun` (FAR/ESR/PAR agree) and the ESR equality of the `UNKNOWN_FAULT` hypervisor fault.
-/
import Fl4ProofsA64.P4.ConfTopSys

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The answer of `getActiveIRQ false` (outside the kernel: no `nonKernelIRQs` filter). -/
def gaiRes0 (ms : MachineState) : Option Irq :=
  if ms.irqMasks (irqOracle (ms.irqState + 1)) = true then none else some (irqOracle (ms.irqState + 1))

theorem gai0_mem {ms ms' : MachineState} {r : Option Irq} (h : (r, ms') ∈ (getActiveIRQ false ms).1) :
    ms' = { ms with irqState := ms.irqState + 1 } ∧ r = gaiRes0 ms := by
  unfold getActiveIRQ at h
  obtain ⟨y1, hy1, h1⟩ := h
  have e1 : y1 = (ms.irqMasks, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := h1
  have e2 : y2 = ((), { ms with irqState := ms.irqState + 1 }) := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := h2
  have e3 : y3 = (irqOracle (ms.irqState + 1), { ms with irqState := ms.irqState + 1 }) := hy3
  subst e3
  dsimp only at h3
  by_cases hc : (ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ (false = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs))
  · rw [if_pos hc] at h3
    have e : (r, ms') = (none, { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes0 ms = none := by unfold gaiRes0; exact if_pos (by simpa using hc)
    exact ⟨e2, by rw [hg]; exact e1⟩
  · rw [if_neg hc] at h3
    have e : (r, ms') = (some (irqOracle (ms.irqState + 1)), { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes0 ms = some (irqOracle (ms.irqState + 1)) := by unfold gaiRes0; exact if_neg (fun h => hc (Or.inl h))
    exact ⟨e2, by rw [hg]; exact e1⟩

/-- The premises of `mhi0_rr` (`MhiPre` for `gaiRes0`). -/
def MhiPre0 (aag : PASA L) (s t : State DetExt) : Prop :=
  (∀ irq, gaiRes0 s.machineState = some irq → irq > maxIRQ ∨ aag.canReadIrq irq) ∧
  (∀ irq, gaiRes0 s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq ≠ .irqReserved) ∧
  (∀ irq, gaiRes0 s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
    IrqSigPre aag irq (irqSet s (s.machineState.irqState + 1))) ∧
  (∀ irq, gaiRes0 s.machineState = some irq → irq ≤ maxIRQ → s.interruptStates irq = .irqSignal →
    IrqSigPre aag irq (irqSet t (t.machineState.irqState + 1)))

/-- **`maybeHandleInterrupt false` respects the equivalence** (as `maybeHandleInterrupt_rr`, for the `gaiRes0` answer of the machine). -/
theorem mhi0_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hM : MhiPre0 aag s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hirq, hres, hps, hpt⟩ := hM
  unfold maybeHandleInterrupt at hx hy
  obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
  obtain ⟨⟨b1, b2⟩, hb, hy1⟩ := bind_mem hy
  obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
  obtain ⟨mt4, ht4, hn4⟩ := doMachineOp_mem hb
  obtain ⟨hms4, hga⟩ := gai0_mem hm4
  obtain ⟨hmt4, hgb⟩ := gai0_mem hn4
  dsimp only at hs4 ht4 hga hgb hx1 hy1
  have hgab : gaiRes0 s.machineState = gaiRes0 t.machineState := by
    unfold gaiRes0
    rw [hI.irqMasks, hI.irqState]
  have hI4 : ReadsEquiv aag a2 b2 := by
    rw [hs4, ht4, hms4, hmt4]
    exact hI.irqSet (by rw [hI.irqState])
  have hA4 : AffectsEquiv aag l a2 b2 := by
    rw [hs4, ht4, hms4, hmt4]
    exact hA.irqSet _ _
  rw [hga] at hx1
  rw [hgb, ← hgab] at hy1
  cases hv : gaiRes0 s.machineState with
  | none =>
    rw [hv] at hx1 hy1
    have ex : x = ((), a2) := hx1
    have ey : y = ((), b2) := hy1
    rw [ex, ey]; exact ⟨hI4, hA4⟩
  | some irq =>
    rw [hv] at hx1 hy1
    subst hs4 ht4 hms4 hmt4
    refine handleInterrupt_rr aag l hI4 hA4 irq ?_ ?_ ?_ ?_ hx1 hy1
    · exact hirq irq hv
    · intro hle; exact hres irq hv hle
    · intro hle hsg; exact hps irq hv hle hsg
    · intro hle hsg; exact hpt irq hv hle hsg

section Pfx
variable (aag : PASA L) (l : L) {s t : State DetExt}

/-- The prefix of every non-syscall event: time update, budget check, `B` when the budget allows. -/
def evPfx (B : SMonad DetExt Unit) : SMonad DetExt Unit := do
  updateTimeStamp
  let restart ← checkBudgetRestart
  NonDet.when restart B

/-- `B` of the current thread. -/
def curB (G : ObjRef → SMonad DetExt Unit) : SMonad DetExt Unit := do
  let thread ← NonDet.gets fun s : State DetExt => s.curThread
  G thread

/-- **The prefix respects the equivalence**; `Q` (single-state per run, over the deterministic check's outputs) is what `B` needs. -/
theorem pfx_rr (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (B : SMonad DetExt Unit) (Q : State DetExt → State DetExt → Prop) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → Q r.2 r'.2)
    (hB : ∀ u v, ReadsEquiv aag u v → AffectsEquiv aag l u v → Q u v → ∀ x ∈ (B u).1, ∀ y ∈ (B v).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((evPfx B : SMonad DetExt Unit) s).1) (hy : y ∈ ((evPfx B : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold evPfx at hx hy
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  obtain ⟨v, hv, hy1⟩ := bind_mem hy
  obtain ⟨hI1, hA1⟩ := updateTimeStamp_rr aag l hI hA hu hv
  have eu : u = ((), tsF s) := uts_mem hu
  have ev : v = ((), tsF t) := uts_mem hv
  subst eu ev
  obtain ⟨⟨r, S⟩, hr, hx2⟩ := bind_mem hx1
  obtain ⟨⟨r', S'⟩, hr', hy2⟩ := bind_mem hy1
  obtain ⟨hrr, hI2, hA2⟩ := checkBudgetRestart_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hC.post hr hr'
  dsimp only at hrr hI2 hA2 hx2 hy2
  subst hrr
  rcases when_memT hx2 with ⟨hc, hx3⟩ | ⟨hc, hx3⟩ <;> rcases when_memT hy2 with ⟨hc', hy3⟩ | ⟨hc', hy3⟩
  · exact hB _ _ hI2 hA2 (hQ _ hr _ hr' hc) x hx3 y hy3
  · exact absurd hc hc'
  · exact absurd hc' hc
  · subst hx3 hy3; exact ⟨hI2, hA2⟩

/-- **`curB G` respects the equivalence** when `G th` does at the states whose current thread is `th`. -/
theorem curB_rr (G : ObjRef → SMonad DetExt Unit) (Q : State DetExt → State DetExt → Prop)
    (hG : ∀ th u v, ReadsEquiv aag u v → AffectsEquiv aag l u v → Q u v → u.curThread = th → ∀ x ∈ (G th u).1, ∀ y ∈ (G th v).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∀ u v, ReadsEquiv aag u v → AffectsEquiv aag l u v → Q u v → ∀ x ∈ (curB G u).1, ∀ y ∈ (curB G v).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro u v hI hA hQ x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have ea : a = (u.curThread, u) := ha
  have eb : b = (v.curThread, v) := hb
  subst ea eb
  dsimp only at hx1 hy1
  rw [← hI.curThread] at hy1
  exact hG _ u v hI hA hQ rfl x hx1 y hy1

end Pfx

/-- The fault handler of `th` is null, or an endpoint with no receiver once `f` is written (single-state; `ConfHandleFault`). -/
def FhOk (aag : PASA L) (th : ObjRef) (f : Fault) (σ : State DetExt) : Prop := FhNull th σ ∨ ∃ e, FhEp aag th e f σ

/-- The fault premises at a pair of checked states, keyed at the current thread of the first: ownership and `FhOk` per run. -/
def FhQ (aag : PASA L) (f : Fault) (u v : State DetExt) : Prop :=
  aag.objAbs u.curThread = aag.subject ∧ FhOk aag u.curThread f u ∧ FhOk aag u.curThread f v

/-- **`handleFault th f` respects the equivalence** (`handleFault_null_rr` / `handleFault_ep_rr`; the handlers of two related states agree, `handler_tcb_eq`). -/
theorem hf_rr (aag : PASA L) (l : L) {u v : State DetExt} (th : ObjRef) (f : Fault) (hown : aag.objAbs th = aag.subject)
    (hI : ReadsEquiv aag u v) (hA : AffectsEquiv aag l u v) (hu : FhOk aag th f u) (hv : FhOk aag th f v) :
    ∀ x ∈ (handleFault th f u).1, ∀ y ∈ (handleFault th f v).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := fun x hx y hy => by
  rcases hu with ⟨x1, hk1, hn1⟩ | ⟨e1, x1, b1, r1, hk1, hh1, hn1⟩ <;> rcases hv with ⟨x2, hk2, hn2⟩ | ⟨e2, x2, b2, r2, hk2, hh2, hn2⟩
  · exact (handleFault_null_rr aag l th f u v hI hA ⟨x1, hk1, hn1⟩ ⟨x2, hk2, hn2⟩ x hx y hy).2
  · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
    rw [e12, hn1] at hh2
    cases hh2
  · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
    rw [e12, hh1] at hn2
    cases hn2
  · have e12 := handler_tcb_eq l hI hA hown hk1 hk2
    rw [e12] at hk2 hh2 hn2
    rw [hh1] at hh2
    obtain ⟨rfl, rfl, rfl⟩ := Cap.endpointCap.inj hh2
    exact (handleFault_ep_rr aag l hown f u v hI hA ⟨x1, b1, r1, hk1, hh1, hn1⟩ ⟨x1, b1, r1, hk2, hh1, hn2⟩ x hx y hy).2

theorem hfq_rr (aag : PASA L) (l : L) {u v : State DetExt} (th : ObjRef) (f : Fault) (hI : ReadsEquiv aag u v) (hA : AffectsEquiv aag l u v)
    (hq : FhQ aag f u v) (hth : u.curThread = th) : ∀ x ∈ (handleFault th f u).1, ∀ y ∈ (handleFault th f v).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  subst hth
  exact hf_rr aag l _ f hq.1 hI hA hq.2.1 hq.2.2

section Arms
variable (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
  (hC : CbrPre aag l (tsF s)) (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
include hI hA hC hCT

/-- The shared shape of the four fault-like events. -/
theorem ev_rr (G : ObjRef → SMonad DetExt Unit) (Q : State DetExt → State DetExt → Prop)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1, r.1 = true → Q r.2 r'.2)
    (hG : ∀ th u v, ReadsEquiv aag u v → AffectsEquiv aag l u v → Q u v → u.curThread = th → ∀ x ∈ (G th u).1, ∀ y ∈ (G th v).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ERun aag l (withoutPreemption (evPfx (curB G)) : PMonad DetExt Unit) s t :=
  ERun.liftE fun x hx y hy => ⟨rfl, pfx_rr aag l hI hA _ Q hC hCT hQ (curB_rr aag l G Q hG) hx hy⟩

/-- **`.interrupt`**: time update, `checkBudget`, `maybeHandleInterrupt false` (`MhiPre0` over the check's outputs). -/
theorem interrupt_rr (hM : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudget : SMonad DetExt Bool) (tsF t)).1, MhiPre0 aag r.2 r'.2) :
    ERun aag l (handleEvent .interrupt : PMonad DetExt Unit) s t :=
  ERun.liftE fun x hx y hy => by
    refine ⟨rfl, ?_⟩
    obtain ⟨u, hu, hx1⟩ := bind_mem hx
    obtain ⟨v, hv, hy1⟩ := bind_mem hy
    obtain ⟨hI1, hA1⟩ := updateTimeStamp_rr aag l hI hA hu hv
    have eu : u = ((), tsF s) := uts_mem hu
    have ev : v = ((), tsF t) := uts_mem hv
    subst eu ev
    obtain ⟨⟨r, S⟩, hr, hx2⟩ := bind_mem hx1
    obtain ⟨⟨r', S'⟩, hr', hy2⟩ := bind_mem hy1
    obtain ⟨-, hI2, hA2⟩ := checkBudget_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw hC.cur.hscr hC.pre hCT hr hr'
    exact mhi0_rr aag l hI2 hA2 (hM _ hr _ hr') hx2 hy2

theorem unknownSyscall_rr (n : Nat)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → FhQ aag (.unknownSyscallException (BitVec.ofNat 64 n)) r.2 r'.2) :
    ERun aag l (handleEvent (.unknownSyscall n) : PMonad DetExt Unit) s t :=
  ev_rr aag l hI hA hC hCT (fun th => handleFault th (.unknownSyscallException (BitVec.ofNat 64 n))) (FhQ aag _) hQ
    (fun th u v hI hA hq hth => hfq_rr aag l th _ hI hA hq hth)

theorem userLevelFault_rr (w1 w2 : Word)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → FhQ aag (.userException (w1 &&& mask 32) (w2 &&& mask 28)) r.2 r'.2) :
    ERun aag l (handleEvent (.userLevelFault w1 w2) : PMonad DetExt Unit) s t :=
  ev_rr aag l hI hA hC hCT (fun th => handleFault th (.userException (w1 &&& mask 32) (w2 &&& mask 28))) (FhQ aag _) hQ
    (fun th u v hI hA hq hth => hfq_rr aag l th _ hI hA hq hth)

/-- **`vmFaultEvent`**; `RunRel` of `handleVmFault` at the checked states is the arm-only named premise [S/C6] (FAR/ESR/PAR agree, then the same fault is thrown). -/
theorem vmFault_rr (ft : VMFaultType)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → (∀ f, FhQ aag f r.2 r'.2) ∧ RunRel aag l (handleVmFault r.2.curThread ft) r.2 r'.2) :
    ERun aag l (handleEvent (.vmFaultEvent ft) : PMonad DetExt Unit) s t :=
  ev_rr aag l hI hA hC hCT (fun th => NonDetE.catch (handleVmFault th ft) (handleFault th))
    (fun u v => (∀ f, FhQ aag f u v) ∧ RunRel aag l (handleVmFault u.curThread ft) u v) hQ
    (fun th u v hI hA hq hth x hx y hy => by
      subst hth
      have r := catch_rr aag l (P := fun σ => ∀ f, FhOk aag u.curThread f σ) hI hA (fun f => (hq.1 f).2.1) (fun f => (hq.1 f).2.2) hq.2
        (fun e s' t' hI' hA' hs' ht' x hx y hy => ⟨rfl, hf_rr aag l _ e (hq.1 e).1 hI' hA' (hs' e) (ht' e) x hx y hy⟩) x hx y hy
      exact ⟨r.2.1, r.2.2⟩)

/-- **`hypervisorEvent`** (`UNKNOWN_FAULT` reads the ESR: `ESRVal` equal at the checked states, the arm-only named premise [S/C6]). -/
theorem hypervisor_rr (hsr : Word32)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → (∀ f, FhQ aag f r.2 r'.2) ∧ ESRVal r.2.machineState = ESRVal r'.2.machineState) :
    ERun aag l (handleEvent (.hypervisorEvent (.armVCPUFault hsr)) : PMonad DetExt Unit) s t :=
  ev_rr aag l hI hA hC hCT (fun th => handleHypervisorFault th (.armVCPUFault hsr))
    (fun u v => (∀ f, FhQ aag f u v) ∧ ESRVal u.machineState = ESRVal v.machineState) hQ
    (fun th u v hI hA hq hth x hx y hy => by
      subst hth
      dsimp only [handleHypervisorFault] at hx hy
      by_cases h : hsr = 0x2000000
      · rw [if_pos h] at hx hy
        obtain ⟨a, ha, hx1⟩ := bind_mem hx
        obtain ⟨b, hb, hy1⟩ := bind_mem hy
        obtain ⟨ma, ea, ha'⟩ := doMachineOp_mem ha
        obtain ⟨mb, eb, hb'⟩ := doMachineOp_mem hb
        have ha2 : (a.1, ma) = (ESRVal u.machineState, u.machineState) := ha'
        have hb2 : (b.1, mb) = (ESRVal v.machineState, v.machineState) := hb'
        rw [(Prod.mk.inj ha2).1.trans (hq.2.trans (Prod.mk.inj hb2).1.symm)] at hx1
        rw [(Prod.mk.inj ha2).2] at ea
        rw [(Prod.mk.inj hb2).2] at eb
        have eu : a.2 = u := ea
        have ev : b.2 = v := eb
        rw [eu] at hx1
        rw [ev] at hy1
        exact hfq_rr aag l _ _ hI hA (hq.1 _) rfl x hx1 y hy1
      · rw [if_neg h] at hx hy
        exact hfq_rr aag l _ _ hI hA (hq.1 _) rfl x hx y hy)

end Arms

/-- The premises of `preemptionPath_rr` at the two states where the event was preempted. -/
structure PpPre (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  cur : CurPre aag s
  pre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2
  preT : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) t).1, PostponePre aag l u.2
  hM : ∀ r ∈ ((ppPre : SMonad DetExt Unit) s).1, ∀ r' ∈ ((ppPre : SMonad DetExt Unit) t).1, MhiPre aag r.2 r'.2

/-- **The front of `callKernel`**: `handleE (handleEvent ev) (fun _ => withoutPreemption preemptionPath)`. The two runs of the event are `ERun` related; where both
are preempted (`error`), `PpPre` (guarded by membership in both runs) feeds `preemptionPath_rr`. -/
theorem front_rr (aag : PASA L) (l : L) (ev : Event) {s t : State DetExt} (hE : ERun aag l (handleEvent ev : PMonad DetExt Unit) s t)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((handleEvent ev : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((ExceptT.run (NonDetE.handleE (handleEvent ev) (fun _ => withoutPreemption preemptionPath)) : SMonad DetExt (Except Unit Unit)) s).1)
    (hy : y ∈ ((ExceptT.run (NonDetE.handleE (handleEvent ev) (fun _ => withoutPreemption preemptionPath)) : SMonad DetExt (Except Unit Unit)) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold NonDetE.handleE at hx hy
  obtain ⟨⟨r, S⟩, hr, hx1⟩ := hx
  obtain ⟨⟨r', S'⟩, hr', hy1⟩ := hy
  obtain ⟨hre, hI1, hA1⟩ := hE _ hr _ hr'
  dsimp only at hre hI1 hA1 hx1 hy1
  subst hre
  cases r with
  | ok a =>
    rw [pure_mem hx1, pure_mem hy1]
    exact ⟨hI1, hA1⟩
  | error e =>
    obtain ⟨a1, s1, h1, ex⟩ := liftE_mem hx1
    obtain ⟨b1, t1, g1, ey⟩ := liftE_mem hy1
    have hP' := hP S S' hr hr'
    rw [ex, ey]
    exact preemptionPath_rr aag l hI1 hA1 hP'.cur.hp hP'.cur.hct hP'.cur.hSc hP'.cur.hxt hP'.cur.hctsc hP'.cur.hsw hP'.cur.hscr hP'.pre hP'.preT hP'.hM h1 g1

end

end Fl4ProofsA64.P4
