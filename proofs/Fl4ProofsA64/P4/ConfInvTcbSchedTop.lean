/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`, `invokeTCB (threadControlSched …)`** on `State DetExt` (l4v `invoke_tcb_reads_respects`, `ThreadControlSched` case).

`threadControlSched target slot fh mcp prio sc` runs four stages (`Tcb.lean`): `installTcbCap target slot 3 fh` (`ConfInvTcbInstall.installTcbCap_rr`), `setMcpriority` (`setMcpriority_rr`),
`setPriority` (`setPriority_rr`) and the scheduling-context stage (`scArm_rr`, `ConfInvTcbBind`), then `returnOk []`. `StRR` is the per-stage statement (equal outcome, `ReadsEquiv`,
`AffectsEquiv`, under a unary precondition the same on both runs); `StRR.bind` sequences two stages given that the first one establishes the second's precondition.

**Named premises of `perf_tcb_sched`** (all cross-stage; no field is added to `RdCtx`):
* `h1` [W]: the stage `installTcbCap target slot 3 fh` is `StRR` from `P0` (for `fh = none` it is `returnOk ()`; for `some` it is `installTcbCap_rr` with its `RdR`, `hsrc/hslot/htgt/hlab` and [P] `hCPs/hCPt`);
* `p01` [P]: `installTcbCap` keeps the target's TCB and establishes `PasRefined`/`K` (the `capInsert` preservation, via `trunc`, is the open item);
* `p12`, `p23` [P]: `setMcpriority` / `setPriority` keep the facts the next stage reads (`PasRefined`, `NoSwitch`, the target's TCB and scheduling context, the context's refill fields);
* [S] in `Pre2`: when a priority is set, the target is runnable, `NoSwitch` (C5 removes it), `PasRefined`;
* [S] in `ScArmPre`: non-sporadic context, `RefillOk`, `NoSwitch` (as `ConfInvTcbBind`).
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvTcbInstall
import Fl4ProofsA64.P4.ConfInvTcbSched
import Fl4ProofsA64.P4.ConfInvTcbBind

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- A stage respects the equivalences under the unary precondition `Pre` (the same on both runs). -/
def StRR {α : Type} (aag : PASA L) (l : L) (Pre : State DetExt → Prop) (m : PMonad DetExt α) : Prop :=
  ∀ s t : State DetExt, ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t →
    ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- Sequencing: the first stage establishes the second's precondition. -/
theorem StRR.bind {α β : Type} {aag : PASA L} {l : L} {P1 P2 : State DetExt → Prop} {m : PMonad DetExt α} {f : α → PMonad DetExt β}
    (h1 : StRR aag l P1 m) (hp : ∀ s, P1 s → ∀ a s', (Except.ok a, s') ∈ (m s).1 → P2 s')
    (h2 : ∀ a, StRR aag l P2 (f a)) : StRR aag l P1 (m >>= f) := by
  intro s t hI hA hs ht x hx y hy
  rcases bindE_mem hx with ⟨a, s1, h1x, hx1⟩ | ⟨e, s1, h1x, rfl⟩ <;> rcases bindE_mem hy with ⟨b, t1, h1y, hy1⟩ | ⟨e', t1, h1y, rfl⟩
  · obtain ⟨hab, hI1, hA1⟩ := h1 s t hI hA hs ht _ h1x _ h1y
    have hab' : a = b := by simpa using hab
    subst hab'
    exact h2 a s1 t1 hI1 hA1 (hp s hs a s1 h1x) (hp t ht a t1 h1y) _ hx1 _ hy1
  · have hv := (h1 s t hI hA hs ht _ h1x _ h1y).1
    cases hv
  · have hv := (h1 s t hI hA hs ht _ h1x _ h1y).1
    cases hv
  · obtain ⟨hab, hI1, hA1⟩ := h1 s t hI hA hs ht _ h1x _ h1y
    exact ⟨by simpa using hab, hI1, hA1⟩

/-- A pure-state stage lifted to `PMonad`. -/
theorem StRR.liftE {aag : PASA L} {l : L} {P : State DetExt → Prop} {n : SMonad DetExt Unit}
    (hn : ∀ s t : State DetExt, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t →
      ∀ x ∈ (n s).1, ∀ y ∈ (n t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    StRR aag l P (NonDetE.liftE n : PMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨a, s1, h1, ex⟩ := liftE_mem hx
  obtain ⟨b, t1, g1, ey⟩ := liftE_mem hy
  rw [ex, ey]
  exact ⟨rfl, hn s t hI hA hs ht _ h1 _ g1⟩

theorem StRR.returnOk {α : Type} {aag : PASA L} {l : L} {P : State DetExt → Prop} (a : α) :
    StRR aag l P (NonDetE.returnOk a : PMonad DetExt α) := by
  intro s t hI hA _ _ x hx y hy
  have ex := returnOkE_mem hx
  have ey := returnOkE_mem hy
  subst ex ey
  exact ⟨rfl, hI, hA⟩

/-! ### The `setMcpriority` and `setPriority` stages -/

/-- The target's TCB is there. -/
def HasTcb (target : ObjRef) (s : State DetExt) : Prop := ∃ x, s.kheap target = some (.tcb x)

theorem mcpStage_rr (aag : PASA L) (l : L) {target : ObjRef} (hown : aag.objAbs target = aag.subject) (mcp : Option (Word8 × ObjRef)) :
    ∀ s t : State DetExt, ReadsEquiv aag s t → AffectsEquiv aag l s t → HasTcb target s → HasTcb target t →
      ∀ x ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp : SMonad DetExt Unit) s).1,
      ∀ y ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp : SMonad DetExt Unit) t).1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro s t hI hA ⟨xs, hks⟩ ⟨xt, hkt⟩ x hx y hy
  cases mcp with
  | none =>
    simp only [NonDet.maybeM] at hx hy
    obtain rfl := Set.mem_singleton_iff.mp (show x ∈ ({((), s)} : Set (Unit × State DetExt)) from hx)
    obtain rfl := Set.mem_singleton_iff.mp (show y ∈ ({((), t)} : Set (Unit × State DetExt)) from hy)
    exact ⟨hI, hA⟩
  | some p =>
    simp only [NonDet.maybeM] at hx hy
    rw [setMcpriority_out hks] at hx
    rw [setMcpriority_out hkt] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact setMcpriority_rr aag l hI hA hown hks hkt p.1

/-- [S] the priority stage's scope: when a priority is set, the target is runnable, `NoSwitch`, `PasRefined`. -/
def PrioPre (aag : PASA L) (target : ObjRef) (prio : Option (Word8 × ObjRef)) (s : State DetExt) : Prop :=
  ∃ x, s.kheap target = some (.tcb x) ∧ (prio ≠ none → runnable x.tcbState ∧ NoSwitch s ∧ PasRefined aag s)

theorem prioStage_rr (aag : PASA L) (l : L) {target : ObjRef} (hown : aag.objAbs target = aag.subject) (prio : Option (Word8 × ObjRef)) :
    ∀ s t : State DetExt, ReadsEquiv aag s t → AffectsEquiv aag l s t → PrioPre aag target prio s → PrioPre aag target prio t →
      ∀ x ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio : SMonad DetExt Unit) s).1,
      ∀ y ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio : SMonad DetExt Unit) t).1,
        ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro s t hI hA ⟨xs, hks, hs⟩ ⟨xt, hkt, ht⟩ x hx y hy
  cases prio with
  | none =>
    simp only [NonDet.maybeM] at hx hy
    obtain rfl := Set.mem_singleton_iff.mp (show x ∈ ({((), s)} : Set (Unit × State DetExt)) from hx)
    obtain rfl := Set.mem_singleton_iff.mp (show y ∈ ({((), t)} : Set (Unit × State DetExt)) from hy)
    exact ⟨hI, hA⟩
  | some p =>
    obtain ⟨hrs, nss, pss⟩ := hs (by simp)
    obtain ⟨hrt, nst, -⟩ := ht (by simp)
    simp only [NonDet.maybeM] at hx hy
    rw [setPriority_out hks hrs nss] at hx
    rw [setPriority_out hkt hrt nst] at hy
    obtain rfl := Set.mem_singleton_iff.mp hx
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact setPriority_rr aag l hI hA pss hown hks hkt p.1

/-! ### The assembly -/

/-- **`invokeTcb threadControlSched`** from its four stages. The named premises are in the module docstring. -/
theorem perf_tcb_sched (aag : PASA L) (l : L) (block call canDonate : Bool) {target : ObjRef} {slot : CslotPtr}
    {fh : Option (Cap × CslotPtr)} {mcp prio : Option (Word8 × ObjRef)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (P0 : State DetExt → Prop)
    (h1 : StRR aag l P0 (installTcbCap target slot 3 fh : PMonad DetExt Unit))
    (p01 : ∀ s, P0 s → ∀ (a : Unit) s', (Except.ok a, s') ∈ ((installTcbCap target slot 3 fh : PMonad DetExt Unit) s).1 → HasTcb target s')
    (p12 : ∀ s, HasTcb target s → ∀ s', ((), s') ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp : SMonad DetExt Unit) s).1 →
      PrioPre aag target prio s')
    (p23 : ∀ s, PrioPre aag target prio s → ∀ s', ((), s') ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio : SMonad DetExt Unit) s).1 →
      ScArmPre aag target sc s') :
    PerfArm aag l P0 (performInvocation block call canDonate (.invokeTCB (.threadControlSched target slot fh mcp prio sc))) := by
  have hmcp : StRR aag l (HasTcb target) (NonDetE.liftE (NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp) : PMonad DetExt Unit) :=
    StRR.liftE (mcpStage_rr aag l hown mcp)
  have hprio : StRR aag l (PrioPre aag target prio) (NonDetE.liftE (NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio) : PMonad DetExt Unit) :=
    StRR.liftE (prioStage_rr aag l hown prio)
  have hsc : StRR aag l (ScArmPre aag target sc) (NonDetE.liftE (scArm target sc) : PMonad DetExt Unit) :=
    StRR.liftE fun s t hI hA hs ht x hx y hy => scArm_rr aag l hI hA hr sc hs ht hx hy
  have hall : StRR aag l P0 (invokeTcb (Z := DetExt) (.threadControlSched target slot fh mcp prio sc)) := by
    unfold invokeTcb
    refine StRR.bind h1 p01 fun _ => StRR.bind hmcp ?_ fun _ => StRR.bind hprio ?_ fun _ => StRR.bind (P2 := fun _ => True) hsc (fun _ _ _ _ _ => trivial) fun _ => StRR.returnOk _
    · intro s hs a s' hm
      obtain ⟨u, s2, hu, e⟩ := liftE_mem (show _ ∈ ((NonDetE.liftE _ : PMonad DetExt Unit) s).1 from hm)
      cases e
      exact p12 s hs _ hu
    · intro s hs a s' hm
      obtain ⟨u, s2, hu, e⟩ := liftE_mem (show _ ∈ ((NonDetE.liftE _ : PMonad DetExt Unit) s).1 from hm)
      cases e
      exact p23 s hs _ hu
  intro s t hI hA hs ht x hx y hy
  exact hall s t hI hA hs ht x hx y hy

end

end Fl4ProofsA64.P4
