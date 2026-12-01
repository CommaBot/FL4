/-
# P2 (sync, gate gen 2): **the lock side of the refinement**, the whole `impl_sim` and `impl_exec` (DESIGN §9 item 4, Half 2)

`GateImpl.lean` transcribes `fl4-sync`'s gate and `fl4-store`'s lock table (`ICfg`, `IStepG`, `IStepL`) and proves
the gate side of the simulation (`impl_sim_gate`). This module adds the lock attempts (`try_lock_object`,
`crates/fl4-store/src/lock.rs:61–79`) and puts the two together.

* **`LkInv idx ι`**, the lock table's invariant (runtime only, beside `Rel`): every object a local path took has
  its word (`idx o`, the hash `index`, `lock.rs:50–57`) among the path's held words (`IPc.heldL`, `lock::Held`); the
  table's word `e` is set by `d` exactly when `e` is among `d`'s held words (so held lists of different cores are
  disjoint); held lists have no duplicates (`held.e.contains(e)` is checked before a CAS, `lock.rs:67`); a core
  about to CAS (`IPc.cas`) does not hold the word.
* `LkInv.gate`: every `IStepG` step keeps it (`unlock_held`'s releases, `lock.rs:83–86`: `LkInv.unlock`).
* **`impl_sim_lock`**: every `IStepL` step is matched by zero or one `StepR` step keeping `Rel` and `LkInv`:
  - `held` (`lock.rs:67–69`) on an object the path already took: a stutter (`dedup`); on another object (a hash
    collision with the path's own word): `lock o true` (the model lock is free: `lk_none`);
  - `full` (`lock.rs:70`), `busy` (`lock.rs:71`), `casFail` (`lock.rs:72–74`): `lock o false`;
  - `free` (`lock.rs:71`): a stutter into `IPc.cas`;
  - `casOk` (`lock.rs:72`, `76–78`): `lock o true`.
* **`impl_sim`** (`IStep` = `IStepG ∨ IStepL` by a running core) and **`impl_exec`**: from a runtime at boot
  (`IInit`, the lock table clear, `lock.rs:44`) and a model state related by `rel_init`'s hypotheses, every runtime
  execution (`IReach`) is matched by a model execution of weak steps (`ReachR`, `StepR` steps) ending in a state
  related by `Rel`, the lock table satisfying `LkInv`.

## Named premises

The four [P]s of `GateImpl.lean` (MM-SB, MM-DRF, MM-RACY, IPI), as justifications of the transcription's step
granularity; no new one, no [J], no [W]. The lock CAS (`lock.rs:72`) is one atomic step (it is an `AtomicU64`
`compare_exchange`); the relaxed load before it (`lock.rs:71`) is its own step (`busy` / `free`), so the CAS may
fail after a load that found the word clear (`casFail`).

## What `impl_exec` does not give, and where it is closed

`ReachR` has no `Allowed` side condition: it is not `GReachR`. Gen 2's stop-first finding (a body's step after a
stale racy read need not be `Allowed` under `Safe`) is closed in gate gen 3 by weak safety (`SafeW.lean`) and the
connection to the AArch64 chain (`Fl4ProofsA64/P2/GateExecA.lean`: `impl_execPA`, `serializable_implPA`), for which
this module adds the pairing facts `holds_phOf`, `isLoc_of_phOf`, `pend_of_phOf_idle`, `IStep.pc_other` and
`stepR_ser_idle` (`IDec`, a release's decisive store on the runtime alone, moved to `GateImpl.lean` in gate gen 4).

Gate gen 4: `impl_sim` carries `GateImpl`'s deferred hardware writes (`Rel Q`; at the decisive store the replay
disjunct); `impl_exec` concludes `Rel []`. New: `LkInv.hw`, `IBody` (the serial body's step, on the runtime alone),
`IStep.pend_cls` (a step is the body, the decisive store, or neither), `IStep.memgh`, `stepR_ser_lk`, `serStep_dec`.
-/
import Fl4P2Base.GateImpl

namespace Fl4Proofs.P2.GateImpl

open Fl4Proofs.P2.Serial

noncomputable section

variable {A V C L E : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L] [DecidableEq E]

namespace IPc

/-- The lock words the core holds (`lock::Held`, most recent first). -/
def heldL : IPc A V C L E → List E
  | .loc _ _ _ _ hs | .cas _ _ _ _ _ hs | .fin hs => hs
  | .idle | .la _ | .lb _ | .lc | .tk .. | .cl .. | .st1 .. | .fen .. | .scn .. | .bd .. | .rl .. | .rn ..
  | .rc .. | .rs .. => []

end IPc

open IPc

/-- **The lock table's invariant** (see the module docstring). -/
structure LkInv (idx : L → E) (ι : ICfg A V C L E) : Prop where
  tk : ∀ d o, o ∈ (ι.pc d).taken → idx o ∈ (ι.pc d).heldL
  tbl : ∀ e d, ι.tbl e = some d ↔ e ∈ (ι.pc d).heldL
  nd : ∀ d, ((ι.pc d).heldL).Nodup
  cas : ∀ d (q0 : Prog A V L) o k T W hs, ι.pc d = .cas q0 o k T W hs → idx o ∉ hs

/-- `dedup` of an attempt on an object already taken: no attempt. -/
theorem dedup_lock_mem {T : Set L} {o : L} {k : Bool → Prog A V L} (h : o ∈ T) :
    dedup T (.lock o k) = dedup T (k true) := by
  rw [dedup, if_pos h]

/-- `dedup` of an attempt on an object not yet taken: the attempt. -/
theorem dedup_lock_nmem {T : Set L} {o : L} {k : Bool → Prog A V L} (h : o ∉ T) :
    dedup T (.lock o k) = .lock o fun b => dedup (if b = true then insert o T else T) (k b) := by
  rw [dedup, if_neg h]

section lk

variable {idx : L → E} {ι ι' : ICfg A V C L E} {s : Cfg A V C L} {c : C} {X Y : IPc A V C L E} {Q : HwQ A V L}

/-- **Frame**: a step of core `c` from `X` to `Y` that keeps the table and the held words keeps `LkInv`, given
that what `Y` took is what `X` took or held. -/
theorem LkInv.frame (I : LkInv idx ι) (hc : ι.pc c = X) (hpc : ι'.pc = Function.update ι.pc c Y)
    (htb : ι'.tbl = ι.tbl) (hh : Y.heldL = X.heldL)
    (ht : ∀ o, o ∈ Y.taken → o ∈ X.taken ∨ idx o ∈ Y.heldL)
    (hcas : ∀ (q0 : Prog A V L) o k T W hs, Y = .cas q0 o k T W hs → idx o ∉ hs) : LkInv idx ι' := by
  have hne : ∀ d, d ≠ c → ι'.pc d = ι.pc d := fun d hd => by rw [hpc, Function.update_of_ne hd]
  have hcY : ι'.pc c = Y := by rw [hpc, Function.update_self]
  refine ⟨fun d o h => ?_, fun e d => ?_, fun d => ?_, fun d q0 o k T W hs h => ?_⟩
  · by_cases hd : d = c
    · rw [hd, hcY] at h ⊢
      rcases ht o h with h1 | h1
      · have := I.tk c o; rw [hc] at this; rw [hh]; exact this h1
      · exact h1
    · rw [hne d hd] at h ⊢; exact I.tk d o h
  · rw [htb]
    by_cases hd : d = c
    · have := I.tbl e c; rw [hc] at this; rw [hd, hcY, hh]; exact this
    · rw [hne d hd]; exact I.tbl e d
  · by_cases hd : d = c
    · have := I.nd c; rw [hc] at this; rw [hd, hcY, hh]; exact this
    · rw [hne d hd]; exact I.nd d
  · by_cases hd : d = c
    · rw [hd, hcY] at h; exact hcas _ _ _ _ _ _ h
    · rw [hne d hd] at h; exact I.cas d _ _ _ _ _ _ h

/-- `unlock_held` releasing its most recent word `e` (`lock.rs:84–85`) keeps `LkInv`. -/
theorem LkInv.unlock (I : LkInv idx ι) {e : E} {r : List E} (hc : ι.pc c = X) (hX : X.heldL = e :: r)
    (hpc : ι'.pc = Function.update ι.pc c (.fin r)) (htb : ι'.tbl = Function.update ι.tbl e none) :
    LkInv idx ι' := by
  have hne : ∀ d, d ≠ c → ι'.pc d = ι.pc d := fun d hd => by rw [hpc, Function.update_of_ne hd]
  have hcY : ι'.pc c = .fin r := by rw [hpc, Function.update_self]
  have hXc : (ι.pc c).heldL = e :: r := by rw [hc]; exact hX
  have hnd := I.nd c
  rw [hXc] at hnd
  have her : e ∉ r := (List.nodup_cons.mp hnd).1
  have hec : ι.tbl e = some c := (I.tbl e c).mpr (by rw [hXc]; simp)
  refine ⟨fun d o h => ?_, fun e' d => ?_, fun d => ?_, fun d q0 o k T W hs h => ?_⟩
  · by_cases hd : d = c
    · rw [hd, hcY] at h; simp [IPc.taken] at h
    · rw [hne d hd] at h ⊢; exact I.tk d o h
  · rw [htb]
    by_cases he : e' = e
    · rw [he, Function.update_self]
      by_cases hd : d = c
      · rw [hd, hcY]; simp [IPc.heldL, her]
      · rw [hne d hd]
        exact ⟨fun h => (by cases h),
          fun h => absurd (Option.some.inj (((I.tbl e d).mpr h).symm.trans hec)) hd⟩
    · rw [Function.update_of_ne he]
      by_cases hd : d = c
      · rw [hd, hcY, I.tbl e' c, hXc]; simp [IPc.heldL, he]
      · rw [hne d hd]; exact I.tbl e' d
  · by_cases hd : d = c
    · rw [hd, hcY]; exact (List.nodup_cons.mp hnd).2
    · rw [hne d hd]; exact I.nd d
  · by_cases hd : d = c
    · rw [hd, hcY] at h; cases h
    · rw [hne d hd] at h; exact I.cas d q0 o k T W hs h

/-- A successful CAS on `idx o` (`lock.rs:72`, `76–78`) keeps `LkInv`. -/
theorem LkInv.acq (I : LkInv idx ι) {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A}
    {hs : List E} (hc : ι.pc c = .cas q0 o k T W hs) (htb : ι.tbl (idx o) = none) :
    LkInv idx { ι with tbl := Function.update ι.tbl (idx o) (some c),
                       pc := Function.update ι.pc c (.loc q0 (k true) (insert o T) W (idx o :: hs)) } := by
  have hne : ∀ d, d ≠ c →
      Function.update ι.pc c (IPc.loc q0 (k true) (insert o T) W (idx o :: hs)) d = ι.pc d :=
    fun d hd => Function.update_of_ne hd _ _
  have hcY : Function.update ι.pc c (IPc.loc q0 (k true) (insert o T) W (idx o :: hs)) c =
      .loc q0 (k true) (insert o T) W (idx o :: hs) := Function.update_self _ _ _
  have hn : idx o ∉ hs := I.cas c _ _ _ _ _ _ hc
  have hhs : (ι.pc c).heldL = hs := by rw [hc]; rfl
  refine ⟨fun d o' h => ?_, fun e d => ?_, fun d => ?_, fun d q0' o' k' T' W' hs' h => ?_⟩
  · dsimp only at h ⊢
    by_cases hd : d = c
    · rw [hd, hcY] at h ⊢
      rcases Set.mem_insert_iff.mp h with h1 | h1
      · rw [h1]; exact List.mem_cons_self ..
      · have := I.tk c o'; rw [hc] at this; exact List.mem_cons_of_mem _ (this h1)
    · rw [hne d hd] at h ⊢; exact I.tk d o' h
  · dsimp only
    by_cases he : e = idx o
    · rw [he, Function.update_self]
      by_cases hd : d = c
      · rw [hd, hcY]; simp [IPc.heldL]
      · rw [hne d hd]
        exact ⟨fun h => absurd (Option.some.inj h).symm hd,
          fun h => by rw [(I.tbl _ d).mpr h] at htb; cases htb⟩
    · rw [Function.update_of_ne he]
      by_cases hd : d = c
      · rw [hd, hcY, I.tbl e c, hhs]; simp [IPc.heldL, he]
      · rw [hne d hd]; exact I.tbl e d
  · dsimp only
    by_cases hd : d = c
    · rw [hd, hcY]; exact List.nodup_cons.mpr ⟨hn, by have := I.nd c; rw [hhs] at this; exact this⟩
    · rw [hne d hd]; exact I.nd d
  · dsimp only at h
    by_cases hd : d = c
    · rw [hd, hcY] at h; cases h
    · rw [hne d hd] at h; exact I.cas d _ _ _ _ _ _ h

/-- **Every gate-protocol step keeps `LkInv`.** -/
theorem LkInv.gate {U : A → Prop} (I : LkInv idx ι) (h : IStepG U ι c ι') : LkInv idx ι' := by
  cases h <;> first
    | exact I
    | exact I.unlock ‹ι.pc c = _› rfl rfl rfl
    | exact I.frame ‹ι.pc c = _› rfl rfl (by exact rfl)
        (fun o h => by first | exact Or.inl h | (simp [IPc.taken] at h))
        (fun _ _ _ _ _ _ h => by cases h)

/-- No core holds `o` in the model when no core whose word `idx o` is set took `o`. -/
theorem lk_none (R : Rel Q ι s) (I : LkInv idx ι) {o : L}
    (h : ∀ d, ι.tbl (idx o) = some d → o ∉ (ι.pc d).taken) : s.lk o = none := by
  cases hl : s.lk o with
  | none => rfl
  | some d =>
    have ho := (R.lk o d).mp hl
    exact absurd ho (h d ((I.tbl _ d).mpr (I.tk d o ho)))

/-- The model's phase at a lock attempt on an object not yet taken. -/
theorem ph_lock (R : Rel Q ι s) {q0 : Prog A V L} {o : L} {k : Bool → Prog A V L} {T : Set L} {W : Set A}
    (hX : phOf ι.closed (ι.pc c) = .loc (dedup ∅ q0) (dedup T (.lock o k)) W) (hoT : o ∉ T) :
    s.ph c = .loc (dedup ∅ q0) (.lock o fun b => dedup (if b = true then insert o T else T) (k b)) W := by
  rw [R.ph c, hX, dedup_lock_nmem hoT]

/-- **A lock attempt matched by the model's `lock b`**, keeping `Rel`. -/
theorem Rel.lockM {U : A → Prop} {p0 : Prog A V L} {o : L} {k' : Bool → Prog A V L} {W : Set A} (b : Bool)
    (R : Rel Q ι s) (hc : ι.pc c = X) (hcr : c ∈ ι.run) (hX : X.isLoc) (hY : Y.isLoc)
    (hph : s.ph c = .loc p0 (.lock o k') W) (hb : b = true → s.lk o = none)
    (hpc : ι'.pc = Function.update ι.pc c Y) (hrn : ι'.run = ι.run) (hact : ι'.active = ι.active)
    (hG : ι'.closed = ι.closed) (hnx : ι'.next = ι.next) (hsv : ι'.serving = ι.serving)
    (hmem : ι'.mem = ι.mem) (hgh : ι'.gh = ι.gh) (hZ : Phase.loc p0 (k' b) W = phOf ι.closed Y)
    (hL : ∀ o', o' ∈ Y.taken ↔ (b = true ∧ o' = o) ∨ o' ∈ X.taken) (hI : LkInv idx ι') :
    ∃ s', (s' = s ∨ StepR U s c s') ∧ Rel Q ι' s' ∧ LkInv idx ι' := by
  refine ⟨_, Or.inr (.step (Step.lock b hph hb)), R.lkStep hc hcr hX hY hpc hrn hact hG hnx hsv rfl rfl rfl hZ rfl
    (fun o' => ?_) (fun o' d hd => ?_) ?_ hgh rfl, hI⟩
  · rw [hL o', ← hc, ← R.lk o' c]
    cases b
    · simp
    · by_cases ho : o' = o
      · subst ho; simp
      · simp [ho, Function.update_of_ne ho]
  · cases b
    · simp
    · by_cases ho : o' = o
      · subst ho
        rw [if_pos rfl]
        dsimp only
        rw [Function.update_self, hb rfl]
        exact ⟨fun h => absurd (Option.some.inj h) (Ne.symm hd), fun h => by cases h⟩
      · simp [ho, Function.update_of_ne ho]
  · show s.mem = ι'.mem
    rw [hmem]; exact R.memE (R.nopend (by rw [hc]; exact hX))

/-- Closes a side condition about fixed phases. -/
local macro "ltriv" : tactic => `(tactic| first
  | rfl
  | exact Iff.rfl
  | (intro _ _ _ h; cases h; done)
  | (intro _ h; cases h; done)
  | (simp [IPc.isLoc, IPc.gOK, IPc.tick, IPc.atSv, IPc.holds, IPc.taken, IPc.pend, IPc.actv, IPc.heldL,
      phOf]; done))

/-- **Every lock attempt of the runtime is matched by zero or one model step** (`try_lock_object`,
`lock.rs:61–79`), keeping `Rel` and `LkInv`. -/
theorem impl_sim_lock {maxHeld : ℕ} {U : A → Prop} (R : Rel Q ι s) (I : LkInv idx ι) (hcr : c ∈ ι.run)
    (h : IStepL idx maxHeld ι c ι') : ∃ s', (s' = s ∨ StepR U s c s') ∧ Rel Q ι' s' ∧ LkInv idx ι' := by
  cases h with
  | @held q0 o k T W hs hc hi =>
    have I' : LkInv idx { ι with pc := Function.update ι.pc c (.loc q0 (k true) (insert o T) W hs) } :=
      I.frame (Y := .loc q0 (k true) (insert o T) W hs) hc rfl rfl rfl
      (fun o' h => (Set.mem_insert_iff.mp h).elim (fun e => Or.inr (by rw [e]; exact hi)) Or.inl)
      (fun _ _ _ _ _ _ h => by cases h)
    by_cases hoT : o ∈ T
    · refine ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (fun _ => trivial)
        (by ltriv) (fun _ => trivial) (by ltriv) Iff.rfl ?_ (Set.insert_eq_of_mem hoT) rfl, I'⟩
      show Phase.loc _ (dedup (insert o T) (k true)) W = Phase.loc _ (dedup T (.lock o k)) W
      rw [dedup_lock_mem hoT, Set.insert_eq_of_mem hoT]
    · have hfree : s.lk o = none := lk_none R I fun d hd hod => by
        have hc' := (I.tbl _ c).mpr (by rw [hc]; exact hi)
        rw [hd] at hc'
        rw [Option.some.inj hc', hc] at hod
        exact hoT hod
      exact R.lockM true hc hcr (by trivial) (by trivial)
        (ph_lock (q0 := q0) (k := k) (W := W) R (by rw [hc]; rfl) hoT) (fun _ => hfree)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun o' => by simp [IPc.taken]) I'
  | @full q0 o k T W hs hc hn _ =>
    have hoT : o ∉ T := fun h => hn (by have := I.tk c o; rw [hc] at this; exact this h)
    exact R.lockM false hc hcr (by trivial) (by trivial)
      (ph_lock (q0 := q0) (k := k) (W := W) R (by rw [hc]; rfl) hoT) (fun h => by cases h)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun o' => by simp [IPc.taken])
      (I.frame (Y := .loc q0 (k false) T W hs) hc rfl rfl rfl (fun _ h => Or.inl h)
        (fun _ _ _ _ _ _ h => by cases h))
  | @busy q0 o k T W hs hc hn _ _ =>
    have hoT : o ∉ T := fun h => hn (by have := I.tk c o; rw [hc] at this; exact this h)
    exact R.lockM false hc hcr (by trivial) (by trivial)
      (ph_lock (q0 := q0) (k := k) (W := W) R (by rw [hc]; rfl) hoT) (fun h => by cases h)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun o' => by simp [IPc.taken])
      (I.frame (Y := .loc q0 (k false) T W hs) hc rfl rfl rfl (fun _ h => Or.inl h)
        (fun _ _ _ _ _ _ h => by cases h))
  | @free q0 o k T W hs hc hn _ _ =>
    exact ⟨s, Or.inl rfl, R.stut hc hcr rfl rfl (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl (fun _ => trivial)
      (by ltriv) (fun _ => trivial) (by ltriv) Iff.rfl rfl rfl rfl,
      I.frame (Y := .cas q0 o k T W hs) hc rfl rfl rfl (fun _ h => Or.inl h)
        (fun _ _ _ _ _ _ h => by cases h; exact hn)⟩
  | @casOk q0 o k T W hs hc htb =>
    have hn : idx o ∉ hs := I.cas c _ _ _ _ _ _ hc
    have hoT : o ∉ T := fun h => hn (by have := I.tk c o; rw [hc] at this; exact this h)
    have hfree : s.lk o = none := lk_none R I fun d hd => by rw [htb] at hd; cases hd
    exact R.lockM true hc hcr (by trivial) (by trivial)
      (ph_lock (q0 := q0) (k := k) (W := W) R (by rw [hc]; rfl) hoT) (fun _ => hfree)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun o' => by simp [IPc.taken]) (I.acq hc htb)
  | @casFail q0 o k T W hs hc _ =>
    have hn : idx o ∉ hs := I.cas c _ _ _ _ _ _ hc
    have hoT : o ∉ T := fun h => hn (by have := I.tk c o; rw [hc] at this; exact this h)
    exact R.lockM false hc hcr (by trivial) (by trivial)
      (ph_lock (q0 := q0) (k := k) (W := W) R (by rw [hc]; rfl) hoT) (fun h => by cases h)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun o' => by simp [IPc.taken])
      (I.frame (Y := .loc q0 (k false) T W hs) hc rfl rfl rfl (fun _ h => Or.inl h)
        (fun _ _ _ _ _ _ h => by cases h))

/-- **The simulation**: every step of the runtime (`IStep`: a gate-protocol step or a lock attempt, by a core the
kernel runs) is matched by zero or one model step (`StepR`), keeping `Rel` and `LkInv`; at a release's decisive
store the model's `serial` is followed by the deferred hardware writes `Q` (gate gen 4). -/
theorem impl_sim {maxHeld : ℕ} {U : A → Prop} (R : Rel Q ι s) (I : LkInv idx ι) (h : IStep U idx maxHeld ι c ι') :
    ∃ s1, (s1 = s ∨ StepR U s c s1) ∧
      (Rel Q ι' s1 ∨ (IDec ι c ι' ∧ s1.mem = hqBase Q ι.mem ∧ Rel [] ι' (hwRun s1 Q))) ∧ LkInv idx ι' :=
  h.2.elim (fun hg => let ⟨s1, h1, h2⟩ := impl_sim_gate R h.1 hg; ⟨s1, h1, h2, I.gate hg⟩)
    (fun hl => let ⟨s1, h1, h2, h3⟩ := impl_sim_lock R I h.1 hl; ⟨s1, h1, Or.inl h2, h3⟩)

/-- A hardware write keeps `LkInv` (it changes only the memory). -/
theorem LkInv.hw (I : LkInv idx ι) (m : A → V) : LkInv idx { ι with mem := m } :=
  ⟨I.tk, I.tbl, I.nd, I.cas⟩

end lk

/-! ## Executions -/

/-- Executions of the runtime (the untracked words `U` of each step its own). -/
inductive IReach (idx : L → E) (maxHeld : ℕ) (ι0 : ICfg A V C L E) : ICfg A V C L E → Prop
  | refl : IReach idx maxHeld ι0 ι0
  | step {ι ι' : ICfg A V C L E} {c : C} {U : A → Prop} :
      IReach idx maxHeld ι0 ι → IStep U idx maxHeld ι c ι' → IReach idx maxHeld ι0 ι'

/-- Executions of the model's weak steps (no `Allowed` side condition). -/
inductive ReachR (s0 : Cfg A V C L) : Cfg A V C L → Prop
  | refl : ReachR s0 s0
  | step {s s' : Cfg A V C L} {c : C} {U : A → Prop} : ReachR s0 s → StepR U s c s' → ReachR s0 s'

/-- `LkInv` at boot: every core idle, the lock table clear (`TABLE`, `lock.rs:44`). -/
theorem lkInv_init {idx : L → E} {ι : ICfg A V C L E} (hι : IInit ι) (htb : ∀ e, ι.tbl e = none) :
    LkInv idx ι where
  tk d o h := by rw [hι.idle d] at h; simp [IPc.taken] at h
  tbl e d := by rw [htb e, hι.idle d]; simp [IPc.heldL]
  nd d := by rw [hι.idle d]; exact List.nodup_nil
  cas d _ _ _ _ _ _ h := by rw [hι.idle d] at h; cases h

/-- **`impl_exec`**: from the runtime at boot (`IInit`, the lock table clear) and a model state with the gate open,
no holder, every core idle, no lock taken and the same memory, every execution of the runtime is matched by an
execution of the model's weak steps, ending in states related by `Rel`, the lock table satisfying `LkInv`. -/
theorem impl_exec {idx : L → E} {maxHeld : ℕ} {ι0 ι : ICfg A V C L E} {s0 : Cfg A V C L}
    (hι : IInit ι0) (htb : ∀ e, ι0.tbl e = none) (hg : s0.gate = .opn) (hh : s0.holder = none)
    (hp : ∀ d, s0.ph d = .idle) (hl : ∀ o, s0.lk o = none) (hm : s0.mem = ι0.mem) (hgh : ghOf s0 = ι0.gh)
    (h : IReach idx maxHeld ι0 ι) : ∃ s, ReachR s0 s ∧ Rel [] ι s ∧ LkInv idx ι := by
  induction h with
  | refl => exact ⟨s0, .refl, rel_init hι hg hh hp hl hm hgh, lkInv_init hι htb⟩
  | step _ hst ih =>
    obtain ⟨s, hr, R, I⟩ := ih
    obtain ⟨s', h1, hR, I'⟩ := impl_sim R I hst
    have R' : Rel [] _ s' := hR.elim id fun h => h.2.2
    rcases h1 with h1 | h1
    · subst h1; exact ⟨s', hr, R', I'⟩
    · exact ⟨s', .step hr h1, R', I'⟩

/-! ## Facts for pairing runtime and model steps (gate gen 3) -/

theorem holds_phOf {X : IPc A V C L E} {g : Gate} (h : X.holds g) (hg : g = .closed) :
    ∃ p, phOf g X = .ser p := by
  subst hg; cases X <;> simp_all [IPc.holds, phOf]

theorem isLoc_of_phOf {X : IPc A V C L E} {g : Gate} (h : (phOf g X).IsLoc) : X.isLoc := by
  cases X <;> simp only [phOf] at h <;> (try split at h) <;> simp_all [Phase.IsLoc, IPc.isLoc]

theorem pend_of_phOf_idle {X : IPc A V C L E} {g : Gate} (h : phOf g X = .idle) : X.pend = none := by
  cases X <;> simp only [phOf] at h <;> (try split at h) <;> simp_all [IPc.pend]

/-- A runtime step of `c` leaves the other cores' phases. -/
theorem IStep.pc_other {U : A → Prop} {idx : L → E} {maxHeld : ℕ} {ι ι' : ICfg A V C L E} {c d : C}
    (h : IStep U idx maxHeld ι c ι') (hd : d ≠ c) : ι'.pc d = ι.pc d := by
  rcases h with ⟨-, h | h⟩ <;> cases h <;> first | rfl | exact Function.update_of_ne hd _ _

/-- A model step of the holder of the closed gate is its serial body: it ends idle. -/
theorem stepR_ser_idle {U : A → Prop} {s s' : Cfg A V C L} {c : C} {p : Prog A V L} (hp : s.ph c = .ser p)
    (hg : s.gate = .closed) (h : StepR U s c s') : s'.ph c = .idle := by
  cases h with
  | rdsW _ hc => rw [hp] at hc; cases hc
  | rdsC _ hc => rw [hp] at hc; cases hc
  | step h => cases h <;> simp_all

/-! ## Pending bodies and hardware writes (gate gen 4) -/

/-- **The serial body's step** (`IStepG.body`), on the runtime alone: the core's body becomes pending release. It is
where a runtime execution switches to the layout the body leaves (`GateExecA.IFl4StepPA.ser`). -/
def IBody (ι : ICfg A V C L E) (c : C) (ι' : ICfg A V C L E) : Prop :=
  (ι.pc c).pend = none ∧ (ι'.pc c).pend ≠ none

/-- A step of the runtime makes its core's body pending (the body), releases it (the decisive store), or neither. -/
theorem IStep.pend_cls {U : A → Prop} {idx : L → E} {maxHeld : ℕ} {ι ι' : ICfg A V C L E} {c : C}
    (h : IStep U idx maxHeld ι c ι') (hg : (ι.pc c).gOK ι.closed) :
    IBody ι c ι' ∨ (IDec ι c ι' ∧ (ι.pc c).pend ≠ none ∧ (ι'.pc c).pend = none) ∨
      (¬ IBody ι c ι' ∧ ¬ IDec ι c ι' ∧ ((ι'.pc c).pend = none ↔ (ι.pc c).pend = none)) := by
  rcases h with ⟨-, h | h⟩
  · cases h with
    | @serve p m0 sv dn hc =>
      cases dn <;> simp_all [IBody, IDec, IPc.pend, IPc.holds, IPc.gOK, phOf]
    | _ => simp_all [IBody, IDec, IPc.pend, IPc.holds, IPc.gOK, phOf]
  · cases h <;> simp_all [IBody, IDec, IPc.pend, IPc.holds, phOf]

/-- A step of the runtime leaves the memory and the ghost maps, unless it is a local path's or the serial body. -/
theorem IStep.memgh {U : A → Prop} {idx : L → E} {maxHeld : ℕ} {ι ι' : ICfg A V C L E} {c : C}
    (h : IStep U idx maxHeld ι c ι') : (ι'.mem = ι.mem ∧ ι'.gh = ι.gh) ∨ (ι.pc c).isLoc ∨ IBody ι c ι' := by
  rcases h with ⟨-, h | h⟩ <;> cases h <;> simp_all [IBody, IPc.isLoc, IPc.pend]

/-- A model step of the holder of the closed gate (its serial body) keeps the locks. -/
theorem stepR_ser_lk {U : A → Prop} {s s' : Cfg A V C L} {c : C} {p : Prog A V L} (hp : s.ph c = .ser p)
    (h : StepR U s c s') : s'.lk = s.lk := by
  cases h with
  | rdsW => rfl
  | rdsC => rfl
  | step h => cases h <;> simp_all

/-- A model step of the holder of the closed gate matched to a runtime step is the release's decisive store. -/
theorem serStep_dec {U : A → Prop} {Q Q' : HwQ A V L} {ι ι' : ICfg A V C L E} {s s1 : Cfg A V C L} {c : C}
    (R : Rel Q ι s) (R1 : Rel Q' ι' s1) (h : StepR U s c s1) (hg : s.gate = .closed) (hh : s.holder = some c) :
    IDec ι c ι' := by
  have hho := (R.hold c).mp hh
  have hcl := R.gate.symm.trans hg
  obtain ⟨p, hp⟩ := holds_phOf hho hcl
  rw [← R.ph c] at hp
  exact ⟨hho, hcl, by rw [← R1.ph c]; exact stepR_ser_idle hp hg h⟩

end

end Fl4Proofs.P2.GateImpl
