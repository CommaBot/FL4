/-
# P2 (sync, gate gen 1): **the weak racy-read step** `StepR` beside `Serial.Step` (DESIGN §9 item 4, Half 2)

`Serial.Step.rds` reads the *current* memory: a speculative read (`Prog.rds`) of core `c` returns `s.mem a`. On
hardware such a read is racy (another core may be writing the word beside the gate, under a lock `c` does not hold,
or the holder of the word's owner may have written it without any ordering towards `c`), and it may return an older
value of the word's coherence order. `fl4-store`'s `PhysStore::read` is a `read_volatile` of an aligned 64-bit word
(`crates/fl4-store/src/lib.rs:31–34`).

This module adds, **without changing `Serial.lean`**, the weak step relation

* `StepR U s c s'`: a `Serial.Step`, or `rdsW v`, a speculative read that returns an **arbitrary** value `v`
  (`s.ph c = .loc p0 (.rds a k) W` moves to `.loc p0 (k v) W`; nothing else changes), on a **racy** word only
  (gate gen 3, the Architect's ruling of 19:10Z): one core `c` may not read (`¬ Perm s c a`) or an untracked word
  (`U a`: user memory for FL4, which user threads write beside the kernel), whose value class neither the gate nor
  `c` owns (`s.ko a ≠ .gate`, `s.ko a ≠ .core c`). A non-racy speculative read is `Step.rds` (the current value,
  **[P] MM-DRF**).
* Gate gen 4 (the Architect's ruling of 19:58Z, gap 2): `rdsC v`, a speculative read of a racy word whose class the
  gate or `c` owns (`s.ko a = .gate` or `.core c`), returning any `v` of the current value's class
  (`s.cls a v = s.cls a (s.mem a)`): **[P] MM-RACY** gives some value of the word's coherence order, and every write
  to the word in the epoch keeps its class (the class owners are the gate and `c`, `Allowed`'s `wr` clause). fl4-sync's
  glue reads such words speculatively (the CNode's `CAP0`, `ko = .gate`; the current thread's `STATE`,
  `ko = .core c`) before `.start`; `Glue.rds` takes every value, and `SafeW`'s read set `RdW` admits these values
  (`SafeW.lean`).

Any value over-approximates "some value of the word's coherence order", which is what the named premise below
gives; nothing about which value is needed, because `Run.rds` already lets a speculative read return any value in
the sequential meaning. That executions of these steps stay `Allowed` under the path obligations is `SafeW.lean`'s
(`SafeW`, the weak safety of a started body).

* `inv_rdsW`: `InvH` is kept by `rdsW`, for every value (the twin of `inv_rds`, whose proof never used the value).
* `InvH.stepR`, `GReachR` (executions of `StepR` whose steps are `Allowed`), `greachR_inv`, and the three main
  theorems for them: `no_overlapR`, `serializableR`, `serializable_quiescentR`. `GReach.toR` embeds the strong
  executions.

## Named premise (used by `GateImpl.lean`'s `IStepG.rds`, not by any theorem here)

* **[P] MM-RACY**: a racy aligned 64-bit `read_volatile` of kernel memory (`PhysStore::read`,
  `crates/fl4-store/src/lib.rs:31–34`) returns some value of that word's coherence order: it does not tear (an
  aligned 8-byte single-copy-atomic access on x86_64 and AArch64) and does not return a value out of thin air.
  Racing volatile accesses are undefined behaviour in the Rust abstract machine, so this is a trusted compiler and
  hardware fact. `StepR.rdsW` lets the value be anything, so only "the read is one event with some 64-bit value"
  is used.

No [J], no [W]; nothing in `Serial.lean` or any other existing file changed. Gate gen 3 changed `StepR` (the
`U` parameter and `rdsW`'s racy-word condition) and `GReachR` (a `U` per step), with `InvH.stepR`; gate gen 4 added
the constructor `rdsC`.
-/
import Fl4P2Base.Serial

namespace Fl4Proofs.P2.Serial

noncomputable section

variable {A V C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]

/-- One step of core `c` where a speculative read of a racy word may return any value (**[P] MM-RACY**: a racy
aligned word read returns some value of the word's coherence order; any value over-approximates that). `U`: the
untracked words (user memory for FL4; `fun _ => False` if none). -/
inductive StepR (U : A → Prop) (s : Cfg A V C L) (c : C) : Cfg A V C L → Prop
  /-- A step of `Serial.Step`. -/
  | step {s' : Cfg A V C L} : Step s c s' → StepR U s c s'
  /-- A speculative read of a racy word returning `v`, which need not be `s.mem a`. -/
  | rdsW {p0 : Prog A V L} {a : A} {k : V → Prog A V L} {W : Set A} (v : V) :
      s.ph c = .loc p0 (.rds a k) W → (¬ Perm s c a ∨ U a) → s.ko a ≠ .gate → s.ko a ≠ .core c →
      StepR U s c { s with ph := Function.update s.ph c (.loc p0 (k v) W) }
  /-- A speculative read of a racy word whose class the gate or `c` owns, returning a value of the current value's
  class (gate gen 4). -/
  | rdsC {p0 : Prog A V L} {a : A} {k : V → Prog A V L} {W : Set A} (v : V) :
      s.ph c = .loc p0 (.rds a k) W → (¬ Perm s c a ∨ U a) → (s.ko a = .gate ∨ s.ko a = .core c) →
      s.cls a v = s.cls a (s.mem a) →
      StepR U s c { s with ph := Function.update s.ph c (.loc p0 (k v) W) }

/-- `inv_rds` for a value that need not be memory's: a speculative read keeps `InvH` whatever it returns. -/
theorem inv_rdsW {m0 : A → V} {s : Cfg A V C L} {H : A → V} (I : InvH m0 s H) {c : C}
    {p0 : Prog A V L} {a : A} {k : V → Prog A V L} {W : Set A} (v : V)
    (hc : s.ph c = .loc p0 (.rds a k) W) :
    InvH m0 { s with ph := Function.update s.ph c (.loc p0 (k v) W) } H := by
  have Ic := I.loc c p0 _ W hc
  refine I.locstep (p' := k v) (W' := W) hc rfl rfl rfl rfl (subset_refl _)
    (fun _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ _ => rfl)
    rfl rfl (I.clsW hc) ?_
  exact { held := Ic.held, sim := fun n n' hn hcn hr => Ic.sim n n' hn hcn (Run.rds v hr) }

/-- `InvH.step` for the weak steps. -/
theorem InvH.stepR {m0 : A → V} {s s' : Cfg A V C L} {H : A → V} {c : C} {U : A → Prop}
    (I : InvH m0 s H) (hal : Allowed s c) (h : StepR U s c s') :
    ∃ H', InvH m0 s' H' := by
  cases h with
  | step h => exact I.step hal h
  | rdsW v hc _ _ _ => exact ⟨H, inv_rdsW I v hc⟩
  | rdsC v hc _ _ _ => exact ⟨H, inv_rdsW I v hc⟩

/-- Executions of weak steps whose local-path accesses respect ownership (the untracked words `U` of each step its
own: for FL4 the layout's user memory, which serial entries may change). -/
inductive GReachR (s0 : Cfg A V C L) : Cfg A V C L → Prop
  | refl : GReachR s0 s0
  | step {s s' : Cfg A V C L} {c : C} {U : A → Prop} :
      GReachR s0 s → Allowed s c → StepR U s c s' → GReachR s0 s'

/-- Every strong execution is a weak one. -/
theorem GReach.toR {s0 s : Cfg A V C L} (h : GReach s0 s) : GReachR s0 s := by
  induction h with
  | refl => exact .refl
  | step _ hal hs ih => exact .step ih hal (.step (U := fun _ => False) hs)

theorem greachR_inv {s0 s : Cfg A V C L} (h0 : Init s0) (h : GReachR s0 s) :
    ∃ H, InvH s0.mem s H := by
  induction h with
  | refl => exact ⟨_, inv_init h0⟩
  | step _ hal hs ih =>
    obtain ⟨H, I⟩ := ih
    exact I.stepR hal hs

/-- `no_overlap` for executions whose speculative reads may return stale values. -/
theorem no_overlapR {s0 s : Cfg A V C L} (h0 : Init s0) (h : GReachR s0 s) :
    s.gate = .closed → NoLoc s := by
  obtain ⟨H, I⟩ := greachR_inv h0 h
  exact I.clo

/-- `serializable` for executions whose speculative reads may return stale values: the serial order's `Run` lets a
speculative read return any value, so nothing changes. -/
theorem serializableR {s0 s : Cfg A V C L} (h0 : Init s0) (h : GReachR s0 s) :
    ∃ H, RunAll s.log s0.mem H ∧
      ∀ x, (∀ d p0 p W, s.ph d = .loc p0 p W → x ∉ W) → s.mem x = H x := by
  obtain ⟨H, I⟩ := greachR_inv h0 h
  exact ⟨H, I.hist, I.agree⟩

/-- `serializable_quiescent` for executions whose speculative reads may return stale values. -/
theorem serializable_quiescentR {s0 s : Cfg A V C L} (h0 : Init s0) (h : GReachR s0 s)
    (hq : NoLoc s) : RunAll s.log s0.mem s.mem := by
  obtain ⟨H, I⟩ := greachR_inv h0 h
  have : s.mem = H := funext fun x =>
    I.agree x (fun d q0 q U hd => absurd (by rw [hd]; trivial) (hq d))
  rw [this]; exact I.hist

end

end Fl4Proofs.P2.Serial
