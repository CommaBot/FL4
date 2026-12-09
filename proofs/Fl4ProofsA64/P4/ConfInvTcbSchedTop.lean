/-
P4 (DESIGN.md §9), confidentiality **C4, `perform_invocation`, `invokeTCB (threadControlSched …)`** on `State DetExt` (l4v `invoke_tcb_reads_respects`, `ThreadControlSched` case).

`threadControlSched target slot fh mcp prio sc` runs four stages (`Tcb.lean`): `installTcbCap target slot 3 fh` (`ConfInvTcbInstall.installTcbCap_rr`), `setMcpriority` (`setMcpriority_rr`),
`setPriority` (`setPriority_rr`) and the scheduling-context stage (`scArm_rr`, `ConfInvTcbBind`), then `returnOk []`. `StRR` is the per-stage statement (equal outcome, `ReadsEquiv`,
`AffectsEquiv`, under a unary precondition the same on both runs); `StRR.bind` sequences two stages given that the first one establishes the second's precondition.

**Named premises of `perf_tcb_sched`** (no field is added to `RdCtx`):
* `h1` [W]: the stage `installTcbCap target slot 3 fh` is `StRR` from `P0` (for `some` it is to be had from `installTcbCap_rr` with its `RdR`, `hsrc/hslot/htgt/hlab` and [P] `hCPs/hCPt`; not instantiated here);
* `p01` [P]: after `installTcbCap` the state satisfies `SchedPre` (its preservation through `capDelete`/`capInsert` is the open item);
* [S] in `PrioPre`: when a priority is set, the target is runnable, `NoSwitch` (C5 removes it), `PasRefined`;
* [S] in `ScArmPre`: non-sporadic context, `RefillOk`, `NoSwitch` (as `ConfInvTcbBind`).

The cross-stage facts of the mcp, priority and sc stages are proved (`mcp_keeps`, `prio_keeps`). `perf_tcb_sched_none` (`fh = none`) has neither `h1` nor `p01`. `perf_tcb_sched_some` (`fh = some`) discharges `h1` from `installTcbCap_rr`; `p01` and `hCPs/hCPt` are the [P] fields of `FhPre`. It has no concrete witness yet (needs an `RdCtx` instance).
-/
import Fl4ProofsA64.P4.ConfInvTop
import Fl4ProofsA64.P4.ConfInvTcbInstall
import Fl4ProofsA64.P4.ConfInvTcbSched
import Fl4ProofsA64.P4.ConfInvTcbBind

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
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

theorem StRR.mono {α : Type} {aag : PASA L} {l : L} {P Q : State DetExt → Prop} {m : PMonad DetExt α} (hPQ : ∀ s, Q s → P s)
    (h : StRR aag l P m) : StRR aag l Q m :=
  fun s t hI hA hs ht => h s t hI hA (hPQ s hs) (hPQ t ht)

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

/-! ### What the priority stages keep -/

/-- The state `σ'` differs from `σ` only in the target's TCB, whose scheduling context and thread state are kept; the clock and `NoSwitch` are kept. -/
def SameSc (target : ObjRef) (σ σ' : State DetExt) : Prop :=
  (∀ p, p ≠ target → σ'.kheap p = σ.kheap p) ∧
  (∀ x, σ.kheap target = some (.tcb x) → ∃ x', σ'.kheap target = some (.tcb x') ∧ x'.tcbSchedContext = x.tcbSchedContext ∧ x'.tcbState = x.tcbState) ∧
  σ'.curTime = σ.curTime ∧ (NoSwitch σ → NoSwitch σ')

theorem SameSc.tcbAt {target : ObjRef} {σ σ' : State DetExt} (h : SameSc target σ σ') {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) :
    ∃ x', σ'.kheap p = some (.tcb x') := by
  by_cases hp : p = target
  · subst hp
    obtain ⟨x', hx', -⟩ := h.2.1 x hk
    exact ⟨x', hx'⟩
  · exact ⟨x, by rw [h.1 p hp]; exact hk⟩

theorem SameSc.scAt {target : ObjRef} {σ σ' : State DetExt} (h : SameSc target σ σ') {p : ObjRef} {c : SchedContext} {n : Nat}
    {x : Tcb} (hk : σ.kheap target = some (.tcb x)) (hs : σ.kheap p = some (.schedContext c n)) : σ'.kheap p = some (.schedContext c n) := by
  have hp : p ≠ target := by
    rintro rfl
    rw [hk] at hs
    cases hs
  rw [h.1 p hp]; exact hs

/-- `ScArmPre` is kept by a `SameSc` step (the target's TCB is there in `σ`). -/
theorem ScArmPre.of_same {aag : PASA L} {target : ObjRef} {sc : Option (Option ObjRef)} {σ σ' : State DetExt} (h : SameSc target σ σ')
    (hT : HasTcb target σ) (hp : ScArmPre aag target sc σ) : ScArmPre aag target sc σ' := by
  obtain ⟨xT, hkT⟩ := hT
  cases sc with
  | none => exact trivial
  | some o =>
    cases o with
    | none =>
      obtain ⟨x, scp, hk, hxs, hr, c, n, tt, x0, hsc, hct, hktt, hrt, hns⟩ := hp
      obtain ⟨x', hk', hxs', -⟩ := h.2.1 x hk
      obtain ⟨x1, hk1⟩ := h.tcbAt hktt
      exact ⟨x', scp, hk', hxs'.trans hxs, hr, c, n, tt, x1, h.scAt hkT hsc, hct, hk1, hrt, h.2.2.2 hns⟩
    | some scp =>
      obtain ⟨hr, x, c, n, hk, hsc, hxs, hspor, hne, hr1, hr2, hns⟩ := hp
      obtain ⟨x', hk', hxs', -⟩ := h.2.1 x hk
      refine ⟨hr, x', c, n, hk', h.scAt hkT hsc, hxs'.trans hxs, hspor, hne, ?_, ?_, h.2.2.2 hns⟩
      · rw [h.2.2.1]; exact hr1
      · exact hr2

/-- After `installTcbCap`: the priority stage's and the scheduling-context stage's scope facts. -/
def SchedPre (aag : PASA L) (target : ObjRef) (prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef)) (s : State DetExt) : Prop :=
  PrioPre aag target prio s ∧ ScArmPre aag target sc s

theorem mcp_same {σ : State DetExt} {target : ObjRef} {x : Tcb} (hk : σ.kheap target = some (.tcb x)) (m : Priority) :
    SameSc target σ (updK σ target (.tcb { x with tcbMcpriority := m })) := by
  refine ⟨fun p hp => by simp [updK, Function.update_of_ne hp], fun x0 hx0 => ?_, rfl, fun h => h⟩
  rw [hk] at hx0
  obtain rfl : x = x0 := by simpa using hx0
  exact ⟨{ x with tcbMcpriority := m }, by simp [updK], rfl, rfl⟩

theorem prio_same {σ : State DetExt} {target : ObjRef} {x : Tcb} (hk : σ.kheap target = some (.tcb x)) (prio : Priority) :
    SameSc target σ (spStep σ target x prio) := by
  unfold spStep
  split_ifs
  · refine ⟨fun p hp => ?_, fun x0 hx0 => ?_, rfl, fun _ p h => by simp [schedUpd] at h⟩
    · simp [schedUpd, rqMap, rqUpd, updK, Function.update_of_ne hp]
    · rw [hk] at hx0
      obtain rfl : x = x0 := by simpa using hx0
      exact ⟨{ x with tcbPriority := prio }, by simp [schedUpd, rqMap, rqUpd, updK], rfl, rfl⟩
  · exact (show SameSc target σ (updK σ target (.tcb { x with tcbPriority := prio })) from by
      refine ⟨fun p hp => by simp [updK, Function.update_of_ne hp], fun x0 hx0 => ?_, rfl, fun h => h⟩
      rw [hk] at hx0
      obtain rfl : x = x0 := by simpa using hx0
      exact ⟨{ x with tcbPriority := prio }, by simp [updK], rfl, rfl⟩)

/-- **`setMcpriority` keeps `SchedPre`** (it rewrites only `tcbMcpriority`: `PasRefined` by `TcbPolEq.mcp`). -/
theorem mcp_keeps (aag : PASA L) {target : ObjRef} (prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef)) (mcp : Option (Word8 × ObjRef))
    {s s' : State DetExt} (hs : SchedPre aag target prio sc s)
    (hm : ((), s') ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp : SMonad DetExt Unit) s).1) :
    SchedPre aag target prio sc s' := by
  obtain ⟨⟨x, hk, hq⟩, hsc⟩ := hs
  cases mcp with
  | none =>
    simp only [NonDet.maybeM] at hm
    obtain rfl := (Prod.mk.inj (Set.mem_singleton_iff.mp (show ((), s') ∈ ({((), s)} : Set (Unit × State DetExt)) from hm))).2
    exact ⟨⟨x, hk, hq⟩, hsc⟩
  | some p =>
    simp only [NonDet.maybeM] at hm
    rw [setMcpriority_out hk] at hm
    obtain rfl := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
    refine ⟨⟨{ x with tcbMcpriority := p.1 }, by simp [updK], fun hne => ?_⟩, ScArmPre.of_same (mcp_same hk p.1) ⟨x, hk⟩ hsc⟩
    obtain ⟨hr, hn, hp⟩ := hq hne
    exact ⟨hr, hn, PasRefined.of_tcbPol hp hk (TcbPolEq.sub (TcbPolEq.mcp x p.1))⟩

/-- **`setPriority` keeps `ScArmPre`.** -/
theorem prio_keeps (aag : PASA L) {target : ObjRef} (prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef))
    {s s' : State DetExt} (hs : PrioPre aag target prio s) (hsc : ScArmPre aag target sc s)
    (hm : ((), s') ∈ ((NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio : SMonad DetExt Unit) s).1) :
    ScArmPre aag target sc s' := by
  obtain ⟨x, hk, hq⟩ := hs
  cases prio with
  | none =>
    simp only [NonDet.maybeM] at hm
    obtain rfl := (Prod.mk.inj (Set.mem_singleton_iff.mp (show ((), s') ∈ ({((), s)} : Set (Unit × State DetExt)) from hm))).2
    exact hsc
  | some p =>
    obtain ⟨hr, hn, -⟩ := hq (by simp)
    simp only [NonDet.maybeM] at hm
    rw [setPriority_out hk hr hn] at hm
    obtain rfl := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
    exact ScArmPre.of_same (prio_same hk p.1) ⟨x, hk⟩ hsc

/-! ### The assembly -/

/-- **`invokeTcb threadControlSched`** from its four stages. Named premises (module docstring): `h1` [W], `p01` [P]; the mcp / priority / sc stages' cross-stage facts are proved
(`mcp_keeps`, `prio_keeps`). -/
theorem perf_tcb_sched (aag : PASA L) (l : L) (block call canDonate : Bool) {target : ObjRef} {slot : CslotPtr}
    {fh : Option (Cap × CslotPtr)} {mcp prio : Option (Word8 × ObjRef)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (P0 : State DetExt → Prop)
    (h1 : StRR aag l P0 (installTcbCap target slot 3 fh : PMonad DetExt Unit))
    (p01 : ∀ s, P0 s → ∀ (a : Unit) s', (Except.ok a, s') ∈ ((installTcbCap target slot 3 fh : PMonad DetExt Unit) s).1 →
      SchedPre aag target prio sc s') :
    PerfArm aag l P0 (performInvocation block call canDonate (.invokeTCB (.threadControlSched target slot fh mcp prio sc))) := by
  have hmcp : StRR aag l (SchedPre aag target prio sc) (NonDetE.liftE (NonDet.maybeM (fun (p : Word8 × ObjRef) => setMcpriority target p.1) mcp) : PMonad DetExt Unit) :=
    StRR.mono (fun (s : State DetExt) (hs : SchedPre aag target prio sc s) => by obtain ⟨⟨x, hk, -⟩, -⟩ := hs; exact ⟨x, hk⟩) (StRR.liftE (mcpStage_rr aag l hown mcp))
  have hprio : StRR aag l (SchedPre aag target prio sc) (NonDetE.liftE (NonDet.maybeM (fun (p : Word8 × ObjRef) => setPriority target p.1) prio) : PMonad DetExt Unit) :=
    StRR.mono (fun (s : State DetExt) (hs : SchedPre aag target prio sc s) => hs.1) (StRR.liftE (prioStage_rr aag l hown prio))
  have hsc : StRR aag l (ScArmPre aag target sc) (NonDetE.liftE (scArm target sc) : PMonad DetExt Unit) :=
    StRR.liftE fun s t hI hA hs ht x hx y hy => scArm_rr aag l hI hA hr sc hs ht hx hy
  have hall : StRR aag l P0 (invokeTcb (Z := DetExt) (.threadControlSched target slot fh mcp prio sc)) := by
    unfold invokeTcb
    refine StRR.bind h1 p01 fun _ => StRR.bind hmcp ?_ fun _ => StRR.bind hprio ?_ fun _ => StRR.bind (P2 := fun _ => True) hsc (fun _ _ _ _ _ => trivial) fun _ => StRR.returnOk _
    · intro s hs a s' hm
      obtain ⟨u, s2, hu, e⟩ := liftE_mem (show _ ∈ ((NonDetE.liftE _ : PMonad DetExt Unit) s).1 from hm)
      cases e
      exact mcp_keeps aag prio sc mcp hs hu
    · intro s hs a s' hm
      obtain ⟨u, s2, hu, e⟩ := liftE_mem (show _ ∈ ((NonDetE.liftE _ : PMonad DetExt Unit) s).1 from hm)
      cases e
      exact prio_keeps aag prio sc hs.1 hs.2 hu
  intro s t hI hA hs ht x hx y hy
  exact hall s t hI hA hs ht x hx y hy

/-- **`threadControlSched` without a fault handler** (`fh = none`): the first stage is `returnOk`, so `h1` and `p01` are discharged; the precondition is `SchedPre`. -/
theorem perf_tcb_sched_none (aag : PASA L) (l : L) (block call canDonate : Bool) {target : ObjRef} {slot : CslotPtr}
    {mcp prio : Option (Word8 × ObjRef)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) :
    PerfArm aag l (SchedPre aag target prio sc)
      (performInvocation block call canDonate (.invokeTCB (.threadControlSched target slot none mcp prio sc))) :=
  perf_tcb_sched aag l block call canDonate hown hr _
    (by
      show StRR aag l _ (NonDetE.returnOk () : PMonad DetExt Unit)
      exact StRR.returnOk ())
    (fun s hs a s' hm => by
      have e := returnOkE_mem (show _ ∈ ((NonDetE.returnOk () : PMonad DetExt Unit) s).1 from hm)
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact hs)

/-- The unary precondition of `threadControlSched` with a fault handler: `PasRefined`, `K` (the context of `capDelete`), and, over the runs of this state, [P] the CDT parents after the deletion
(as `installTcbCap_rr`'s `hCPs`) and [P] `SchedPre` after the installation. -/
structure FhPre (aag : PASA L) (K : State DetExt → Prop) (target : ObjRef) (slot : CslotPtr) (newCap : Cap) (srcSlot : CslotPtr)
    (prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef)) (s : State DetExt) : Prop where
  ps : PasRefined aag s
  ks : K s
  cdt : ∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex 3)).run s).1 →
    CdtParentSame aag s' srcSlot ∧ CdtParentSame aag s' (target, tcbCnodeIndex 3)
  after : ∀ s', (Except.ok (), s') ∈ ((installTcbCap target slot 3 (some (newCap, srcSlot)) : PMonad DetExt Unit) s).1 → SchedPre aag target prio sc s'

/-- **`threadControlSched` with a fault handler** (`fh = some`): `h1` is `installTcbCap_rr`; no free hook. `ctx` is the `rec_del` context the CNode arms take; the rest of the scope is the unary `FhPre`. -/
theorem perf_tcb_sched_some (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (block call canDonate : Bool)
    {target : ObjRef} {slot : CslotPtr} {newCap : Cap} {srcSlot : CslotPtr} {mcp prio : Option (Word8 × ObjRef)} {sc : Option (Option ObjRef)}
    (hown : aag.objAbs target = aag.subject) (hr : aag.canRead target) (hsrc : aag.canRead srcSlot.1) (hslot : aag.canRead slot.1)
    (hlab : aag.objAbs srcSlot.1 = aag.objAbs target) :
    PerfArm aag l (FhPre aag K target slot newCap srcSlot prio sc)
      (performInvocation block call canDonate (.invokeTCB (.threadControlSched target slot (some (newCap, srcSlot)) mcp prio sc))) := by
  refine perf_tcb_sched aag l block call canDonate hown hr _ ?_ (fun s hs a s' hm => hs.after s' hm)
  intro s t hI hA hs ht x hx y hy
  exact installTcbCap_rr aag l ctx hI hA ⟨hI, hA, hs.ps, ht.ps, hs.ks, ht.ks, hown⟩ hsrc hslot hr hlab hs.cdt ht.cdt hx hy

end

end Fl4ProofsA64.P4
