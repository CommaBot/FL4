/-
# P2 (sync, gen 1): **the deterministic sequential run** `RunD` (architecture-independent)

`Serial.Run` lets a speculative read `rds` return any value, a class read `rdc` any `K`-related value and a lock
attempt either outcome. `RunD` is the run in which every read (`rd`, `rds`, `rdc`) returns the current memory's
value: the run of a body "agreeing with the store's reads". It is the left-hand side of G1 (adequacy of `tr`),
which each architecture proves against its own extracted store run (`Fl4Proofs/P2/GlueAdeq.lean` on x86_64,
`Fl4ProofsA64/P2/GlueAdeqA.lean` on AArch64).

* `RunD.run`: a deterministic run is a `Run` (for `rdc`, when the class relation is reflexive at the value read).
* `RunD.det`: the deterministic run is unique.

It is stated over `Serial.Prog` only (no `Fl4Core` import), so both architectures share it. The declarations keep
the namespace `Fl4Proofs.P2.Serial`. **Integration note:** `Fl4Proofs/P2/GlueAdeq.lean` (x86_64) still carries its
own copies of these three declarations under the same names; no module imports both today. Folding the x86 copies
into a re-export of this file is a pure deletion there (see `handoff/p2sync.md`).

No premise: no [J], [P] or [W]. No existing statement changed.
-/
import Fl4P2Base.Serial

namespace Fl4Proofs.P2.Serial

noncomputable section

section rund
variable {A V L : Type} [DecidableEq A]

/-- **The deterministic sequential run**: every read returns the current memory's value (module docstring). Bodies
take no locks and have no `start`, so there are no such steps. -/
inductive RunD : Prog A V L → (A → V) → (A → V) → Prop
  | done (m : A → V) : RunD .done m m
  | rd {a : A} {k : V → Prog A V L} {m m' : A → V} : RunD (k (m a)) m m' → RunD (.rd a k) m m'
  | wr {a : A} {v : V} {k : Prog A V L} {m m' : A → V} :
      RunD k (Function.update m a v) m' → RunD (.wr a v k) m m'
  | rds {a : A} {k : V → Prog A V L} {m m' : A → V} : RunD (k (m a)) m m' → RunD (.rds a k) m m'
  | rdc {a : A} {K : V → V → Prop} {k : V → Prog A V L} {m m' : A → V} :
      K (m a) (m a) → RunD (k (m a)) m m' → RunD (.rdc a K k) m m'

/-- A deterministic run is a sequential run. -/
theorem RunD.run {q : Prog A V L} {m m' : A → V} (h : RunD q m m') : Run q m m' := by
  induction h with
  | done m => exact .done m
  | rd _ ih => exact .rd ih
  | wr _ ih => exact .wr ih
  | rds _ ih => exact .rds _ ih
  | rdc hK _ ih => exact .rdc _ hK ih

/-- **The deterministic run is unique.** -/
theorem RunD.det {q : Prog A V L} {m m1 m2 : A → V} (h1 : RunD q m m1) (h2 : RunD q m m2) : m1 = m2 := by
  induction h1 generalizing m2 with
  | done m => cases h2; rfl
  | rd _ ih => cases h2 with | rd h => exact ih h
  | wr _ ih => cases h2 with | wr h => exact ih h
  | rds _ ih => cases h2 with | rds h => exact ih h
  | rdc _ _ ih => cases h2 with | rdc _ h => exact ih h

end rund

end
end Fl4Proofs.P2.Serial
