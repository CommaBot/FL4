-- AArch64 port of Fl4Proofs.P2.SerialSafe (proofs/scratch/a64/port.py): the x86_64 text, re-checked
-- over Fl4CoreA64. Edits beyond the renaming are marked `-- a64:`.
/-
P2 (DESIGN.md §9): **the footprint premise of `Serial` from per-path safety**.

`Serial.serializable` is about executions whose local-path steps are all
`Allowed`. This module derives that from properties of each
local path taken one at a time, at the moment its body starts, so that the
per-path obligations of `PathObl.lean` can discharge it.

A local path's program is the fl4-sync glue (speculative reads and lock
attempts: `Glue`), then a `start` marker, then the extracted body. The glue
needs no ownership. The body must be `Safe` (v2) from this core's view when it
starts: at every memory other cores can reach from the current one by
`Foreign` writes (`FReach`), its next access is permitted (a read of a word
the core holds or the gate owns, or a speculative or class read; a write of a
held word moving owners only between held owners), and the rest is `Safe` from
where that access leaves it, a read returning that memory's value. `Safe` is a
property of the body's *sequential* run interleaved with `Foreign` writes, the
core's locks fixed (the body takes no locks).

Stability (`Safe.foreign`) is then immediate: another core's write, which
`Allowed` restricts to words that core holds and to owner moves between its own
owners, is `Foreign`, and the memories reachable after it were reachable
before. (v1 of `Safe` asked every speculative-read continuation to be safe
from the *unchanged* memory, which `PathObl` cannot discharge:
`P2/SafeGap.lean`, where v2 holds, `body_safe_v2`.)

Executions: `Step.arm` arms *any* program and a serial step installs *any* ghost
maps, so a condition on "every state reachable from `s0`" fails for every `s0`
with an idle core (it can arm a body that writes another core's words). What the
kernel guarantees is asked of the steps of the execution instead: `SafeRun` is an
execution each of whose steps is a `SafeStep`.

Theorems:
* `safeRun_greach`: every step of a `SafeRun` is `Allowed`.
* `serializable_safe`: a `SafeRun` that reaches a state with no local
  path in progress equals running its completed entries one after another.
  As in `Serial`: in that serial order a speculative read may return **any** value,
  not the value memory held at that point; that the result is a real serial
  run of the entry is the per-path refinement obligation (`PathObl.lean`).

What `SafeStep` asks (nothing else is assumed):
* `arm` [P]: an armed program is `PureGlue` (speculative reads and lock attempts
  up to `start`): the shape of fl4-sync's `run_syscall` / `run_vm_fault` /
  `run_timer_irq` local attempts, read off the Rust (trusted).
* `start` [W]: when a body starts, it is `Safe` from the current memory and
  the core's locks. Discharged from `PathObl` + `IsProg` per path (`E2E.lean`),
  with the glue's guarantee that it starts a body only in a state
  satisfying the body's `Pre` [P] (fl4-sync, trusted).

`Deciders`, `MoveLocal` and `MoveHeld` are not needed here; they are for the
`start` bridge (`SafeCert`), which compares owners across memories differing on words the
core does not hold.

## Discharging `start`

Done from the per-path obligations in `P2/SafeCert.lean` (certificates for
`Prog`) and `P2/E2E.lean` (the translation, the certificates from `PathObl`, the
top theorems). Why the write check needs `MoveHeld`: a write's `MoveV` is
needed at the reached memory, where a word the path already read racily may
since have been changed by another core, while `dec_alt` certifies it in the
alternative state holding the read values; `Deciders` alone does not carry it
across (`P2/MoveGap.lean`), `MoveHeld` does (`moveV_transfer`; proved for
`OwnMap.own`; `Deciders` and `MoveLocal` together imply it).
-/
import Fl4ProofsA64.P2.Serial

namespace Fl4ProofsA64.P2.Serial

noncomputable section

variable {A V C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]

/-- Owners a core holding the locks `hs` holds. -/
def HeldV (c : C) (hs : L → Prop) : Owner C L → Prop
  | .core d => d = c
  | .lock l => hs l
  | .gate => False

/-- Owners whose words the core may read: held, or the gate. -/
def PO (c : C) (hs : L → Prop) (o : Owner C L) : Prop := HeldV c hs o ∨ o = .gate

/-- A write from `μ` to `μ'` moves owners only between owners the core holds. -/
def MoveV (own : (A → V) → A → Owner C L) (c : C) (hs : L → Prop) (μ μ' : A → V) : Prop :=
  ∀ x, own μ' x ≠ own μ x → HeldV c hs (own μ x) ∧ HeldV c hs (own μ' x)

/-- What another core's write `b := v` looks like from core `c`: `b` is not a
word `c` may read, every owner it changes is, before and after, one `c` may
not read, and it keeps the class of a word `c` reads by class. -/
def Foreign (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C) (c : C)
    (hs : L → Prop) (μ : A → V) (b : A) (v : V) : Prop :=
  ¬ PO c hs (own μ b) ∧ (∀ x, own (Function.update μ b v) x ≠ own μ x →
    ¬ PO c hs (own μ x) ∧ ¬ PO c hs (own (Function.update μ b v) x)) ∧
  (cls b v = cls b (μ b) ∨ (ko b ≠ .gate ∧ ko b ≠ .core c))

/-- The memories other cores can leave while core `c` (locks `hs`) runs:
reachable from `μ` by `Foreign` writes. -/
inductive FReach (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C)
    (c : C) (hs : L → Prop) : (A → V) → (A → V) → Prop
  | refl (μ : A → V) : FReach own cls ko c hs μ μ
  | step {μ μ' : A → V} {b : A} {v : V} : Foreign own cls ko c hs μ b v →
      FReach own cls ko c hs (Function.update μ b v) μ' → FReach own cls ko c hs μ μ'

/-- **A body safe from core `c`'s view** with locks `hs`, from memory `μ`
(v2): at every memory `μ'` other cores' `Foreign` writes can reach from `μ`,
the next access is permitted (a read of a held or gate-owned word, a write of a
held word moving owners only between held owners) and the rest of the body is
safe from where that access leaves it, a read returning `μ'`'s value. A
speculative read needs no permission. This is the real interleaving's view: the
value a racy read returns is the reached memory's, so values no other core can
write beside the gate are never explored (`SafeGap`). -/
inductive Safe (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C)
    (c : C) (hs : L → Prop) : (A → V) → Prog A V L → Prop
  | done {μ : A → V} : Safe own cls ko c hs μ .done
  | rd {μ : A → V} {a : A} {k : V → Prog A V L} :
      (∀ μ', FReach own cls ko c hs μ μ' → PO c hs (own μ' a)) →
      (∀ μ', FReach own cls ko c hs μ μ' → Safe own cls ko c hs μ' (k (μ' a))) →
      Safe own cls ko c hs μ (.rd a k)
  | rds {μ : A → V} {a : A} {k : V → Prog A V L} :
      (∀ μ', FReach own cls ko c hs μ μ' → Safe own cls ko c hs μ' (k (μ' a))) →
      Safe own cls ko c hs μ (.rds a k)
  | rdc {μ : A → V} {a : A} {K : V → V → Prop} {k : V → Prog A V L} :
      (ko a = .gate ∨ ko a = .core c) → (∀ u w, cls a u = cls a w → K u w) →
      (∀ μ', FReach own cls ko c hs μ μ' → Safe own cls ko c hs μ' (k (μ' a))) →
      Safe own cls ko c hs μ (.rdc a K k)
  | wr {μ : A → V} {a : A} {v : V} {k : Prog A V L} :
      (∀ μ', FReach own cls ko c hs μ μ' → HeldV c hs (own μ' a)) →
      (∀ μ', FReach own cls ko c hs μ μ' → MoveV own c hs μ' (Function.update μ' a v)) →
      (∀ μ', FReach own cls ko c hs μ μ' →
        cls a v = cls a (μ' a) ∨ ko a = .core c ∨ ko a = .free) →
      (∀ μ', FReach own cls ko c hs μ μ' → Safe own cls ko c hs (Function.update μ' a v) k) →
      Safe own cls ko c hs μ (.wr a v k)


/-- The fl4-sync glue: speculative reads and lock attempts, up to `start`. -/
inductive Glue (cls : A → V → V) (ko : A → ClsOwner C) (c : C) : Prog A V L → Prop
  | done : Glue cls ko c .done
  | rds {a : A} {k : V → Prog A V L} : (∀ v, Glue cls ko c (k v)) → Glue cls ko c (.rds a k)
  | rdc {a : A} {K : V → V → Prop} {k : V → Prog A V L} :
      (ko a = .gate ∨ ko a = .core c) → (∀ u w, cls a u = cls a w → K u w) →
      (∀ v, Glue cls ko c (k v)) → Glue cls ko c (.rdc a K k)
  | lock {l : L} {k : Bool → Prog A V L} : (∀ b, Glue cls ko c (k b)) → Glue cls ko c (.lock l k)
  | start (k : Prog A V L) : Glue cls ko c (.start k)

/-- **`Deciders`**: a word's owner changes only through a write to a word with
the same owner, or the gate's. -/
def Deciders (own : (A → V) → A → Owner C L) : Prop :=
  ∀ (m : A → V) (b : A) (v : V) (x : A),
    own (Function.update m b v) x ≠ own m x → own m b = own m x ∨ own m b = .gate

/-! ## Basic facts -/

theorem heldV_congr {c : C} {hs hs' : L → Prop} (h : ∀ l, hs l ↔ hs' l) (o : Owner C L) :
    HeldV c hs o ↔ HeldV c hs' o := by
  cases o with
  | core d => exact Iff.rfl
  | lock l => exact h l
  | gate => exact Iff.rfl

theorem held_of_heldV {lk : L → Option C} {c : C} {o : Owner C L}
    (h : HeldV c (fun l => lk l = some c) o) : Held lk c o := by
  cases o <;> exact h

theorem heldV_of_held {lk : L → Option C} {c : C} {o : Owner C L}
    (h : Held lk c o) : HeldV c (fun l => lk l = some c) o := by
  cases o <;> exact h

theorem heldV_ne_gate {c : C} {hs : L → Prop} {o : Owner C L} (h : HeldV c hs o) : o ≠ .gate := by
  rintro rfl; exact h

/-- Another core's held owners are not this core's readable owners. -/
theorem not_PO_of_held {lk : L → Option C} {e d : C} (hed : e ≠ d) {o : Owner C L}
    (h : Held lk e o) : ¬ PO d (fun l => lk l = some d) o := by
  rintro (hd | hg)
  · cases o with
    | core f =>
      have h1 : f = e := h
      have h2 : f = d := hd
      exact hed (h1.symm.trans h2)
    | lock l =>
      have h1 : lk l = some e := h
      have h2 : lk l = some d := hd
      exact hed (Option.some.inj (h1.symm.trans h2))
    | gate => exact h
  · subst hg; exact h

/-- **`MoveLocal`** (a hypothesis on the abstract ownership map; with
`Deciders` it gives `MoveHeld`, which is what the bridge uses): which owner a write moves a word to is
decided by words of the written word's (non-gate) owner and the gate's only.
Two memories agreeing on those words give every word of that owner the same
owner after the same write. Needed beside `Deciders` to carry a per-write
check from an alternative memory (`PathObl.dec_alt`'s) to the real one
(`moveV_transfer`); `Deciders` alone does not suffice (`P2/MoveGap.lean`). -/
def MoveLocal (own : (A → V) → A → Owner C L) : Prop :=
  ∀ (m m' : A → V) (a : A) (v : V) (x : A), own m a ≠ .gate → own m x = own m a →
    (∀ y, own m y = own m a ∨ own m y = .gate → m' y = m y) →
    own (Function.update m a v) x = own (Function.update m' a v) x

/-- **`MoveHeld`** (a hypothesis on the abstract ownership map, proved for
`OwnMap.own`: `OwnMap.moveHeld`): the words that decide the effect of a *held*
write on owners are the writer's to read. If core `c` (locks `hs`) holds `a` in
`m`, `m'` agrees with `m` on the words `c` may read in `m`, and writing `a`
changes the owner of `x` in `m`, then `x` has the same owners in `m'`, before
and after the write. Weaker than `Deciders` with `MoveLocal`
(`moveHeld_of_local`): a word deciding an owner need not have that owner (a
thread's `STATE` is its home core's and decides whether its queue links are a
lock's); what matters is that whoever may write it sees the words that decide
with it. -/
def MoveHeld (own : (A → V) → A → Owner C L) : Prop :=
  ∀ (c : C) (hs : L → Prop) (m m' : A → V) (a : A) (v : V) (x : A), HeldV c hs (own m a) →
    (∀ y, PO c hs (own m y) → m' y = m y) → own (Function.update m a v) x ≠ own m x →
    own m' x = own m x ∧ own (Function.update m' a v) x = own (Function.update m a v) x

/-- `Deciders` and `MoveLocal` give `MoveHeld`. -/
theorem moveHeld_of_local {own : (A → V) → A → Owner C L} (hD : Deciders own)
    (hL : MoveLocal own) : MoveHeld own := by
  intro c hs μ μ' a v x ha hagr hx
  have hag : ∀ y, own μ y = own μ a ∨ own μ y = .gate → μ' y = μ y := by
    intro y hy
    apply hagr y
    rcases hy with hy | hy
    · left; rw [hy]; exact ha
    · exact Or.inr hy
  have hga : own μ a ≠ .gate := heldV_ne_gate ha
  have hxa : own μ x = own μ a := by
    rcases hD μ a v x hx with h | h
    · exact h.symm
    · exact absurd h hga
  have h1 := hL μ μ' a v x hga hxa hag
  have h := hL μ μ' a (μ a) x hga hxa hag
  rw [Function.update_eq_self, ← hag a (Or.inl rfl), Function.update_eq_self] at h
  exact ⟨h.symm, h1.symm⟩

/-- **Transfer of the per-write check.** If the real memory `μ` and an
alternative `μ'` differ only on words the core may not read in `μ`, a write of
a held word passing `MoveV` in `μ'` passes it in `μ`. -/
theorem moveV_transfer {own : (A → V) → A → Owner C L} (hL : MoveHeld own)
    {c : C} {hs : L → Prop} {μ μ' : A → V} {a : A} {v : V}
    (hdiff : ∀ y, μ' y ≠ μ y → ¬ PO c hs (own μ y)) (ha : HeldV c hs (own μ a))
    (hM : MoveV own c hs μ' (Function.update μ' a v)) :
    MoveV own c hs μ (Function.update μ a v) := by
  intro x hx
  obtain ⟨h0, h1⟩ := hL c hs μ μ' a v x ha
    (fun y hy => by by_contra hne; exact hdiff y hne hy) hx
  have hx' : own (Function.update μ' a v) x ≠ own μ' x := by rw [h0, h1]; exact hx
  rw [← h0, ← h1]; exact hM x hx'

theorem foreign_congr {own : (A → V) → A → Owner C L} {cls : A → V → V} {ko : A → ClsOwner C}
    {c : C} {hs hs' : L → Prop} (h : ∀ l, hs l ↔ hs' l) {μ : A → V} {b : A} {v : V}
    (hF : Foreign own cls ko c hs' μ b v) : Foreign own cls ko c hs μ b v := by
  have hp : ∀ o, PO c hs o → PO c hs' o := fun o ho => ho.imp_left (heldV_congr h o).mp
  exact ⟨fun hb => hF.1 (hp _ hb),
    fun x hx => ⟨fun h1 => (hF.2.1 x hx).1 (hp _ h1), fun h2 => (hF.2.1 x hx).2 (hp _ h2)⟩,
    hF.2.2⟩

theorem FReach.congr {own : (A → V) → A → Owner C L} {cls : A → V → V} {ko : A → ClsOwner C}
    {c : C} {hs hs' : L → Prop} (h : ∀ l, hs l ↔ hs' l) {μ μ' : A → V}
    (hR : FReach own cls ko c hs' μ μ') : FReach own cls ko c hs μ μ' := by
  induction hR with
  | refl => exact .refl _
  | step hF _ ih => exact .step (foreign_congr h hF) ih

theorem Safe.congr {own : (A → V) → A → Owner C L} {cls : A → V → V} {ko : A → ClsOwner C}
    {c : C} {hs hs' : L → Prop}
    (h : ∀ l, hs l ↔ hs' l) {μ : A → V} {q : Prog A V L} (hS : Safe own cls ko c hs μ q) :
    Safe own cls ko c hs' μ q := by
  have hr : ∀ {μ μ'}, FReach own cls ko c hs' μ μ' → FReach own cls ko c hs μ μ' :=
    fun hR => FReach.congr h hR
  induction hS with
  | done => exact .done
  | rd h1 _ ih =>
    exact .rd (fun μ' hR => (h1 μ' (hr hR)).imp_left (heldV_congr h _).mp)
      (fun μ' hR => ih μ' (hr hR))
  | rds _ ih => exact .rds fun μ' hR => ih μ' (hr hR)
  | rdc hko hK _ ih => exact .rdc hko hK fun μ' hR => ih μ' (hr hR)
  | wr h1 h2 h3 _ ih =>
    exact .wr (fun μ' hR => (heldV_congr h _).mp (h1 μ' (hr hR)))
      (fun μ' hR x hx => ⟨(heldV_congr h _).mp (h2 μ' (hr hR) x hx).1,
        (heldV_congr h _).mp (h2 μ' (hr hR) x hx).2⟩)
      (fun μ' hR => h3 μ' (hr hR)) (fun μ' hR => ih μ' (hr hR))

/-! ## Stability under another core's write -/

theorem Foreign.perm {own : (A → V) → A → Owner C L} {cls : A → V → V} {ko : A → ClsOwner C}
    {c : C} {hs : L → Prop} {μ : A → V}
    {b : A} {v : V} (hF : Foreign own cls ko c hs μ b v) {x : A} (hx : PO c hs (own μ x)) :
    own (Function.update μ b v) x = own μ x ∧ Function.update μ b v x = μ x := by
  refine ⟨?_, ?_⟩
  · by_contra hne; exact (hF.2.1 x hne).1 hx
  · have hxb : x ≠ b := by rintro rfl; exact hF.1 hx
    exact Function.update_of_ne hxb _ _

/-- **Stability**: a body `Safe` from `μ` stays `Safe` after another core's
`Foreign` write (immediate: the memories reachable afterwards are reachable
before). -/
theorem Safe.foreign {own : (A → V) → A → Owner C L} {cls : A → V → V}
    {ko : A → ClsOwner C} {c : C}
    {hs : L → Prop} {μ : A → V} {q : Prog A V L} (hS : Safe own cls ko c hs μ q)
    {b : A} {v : V} (hF : Foreign own cls ko c hs μ b v) :
    Safe own cls ko c hs (Function.update μ b v) q := by
  cases hS with
  | done => exact .done
  | rd h1 h2 => exact .rd (fun μ' hR => h1 μ' (.step hF hR)) (fun μ' hR => h2 μ' (.step hF hR))
  | rds h => exact .rds fun μ' hR => h μ' (.step hF hR)
  | rdc hko hK h => exact .rdc hko hK fun μ' hR => h μ' (.step hF hR)
  | wr h1 h2 h3 h4 =>
    exact .wr (fun μ' hR => h1 μ' (.step hF hR)) (fun μ' hR => h2 μ' (.step hF hR))
      (fun μ' hR => h3 μ' (.step hF hR)) (fun μ' hR => h4 μ' (.step hF hR))


/-! ## The invariant -/

/-- Every local path in progress is in its glue, or in a body `Safe` from the
current memory with its current locks. -/
def SInv (s : Cfg A V C L) : Prop :=
  ∀ d p0 q W, s.ph d = .loc p0 q W →
    Glue s.cls s.ko d q ∨ Safe s.own s.cls s.ko d (fun l => s.lk l = some d) s.mem q

/-- **Pure glue**: speculative reads and lock attempts up to the `start` of a
body. `Glue` whatever the classes. -/
inductive PureGlue : Prog A V L → Prop
  | done : PureGlue .done
  | rds {a : A} {k : V → Prog A V L} : (∀ v, PureGlue (k v)) → PureGlue (.rds a k)
  | lock {l : L} {k : Bool → Prog A V L} : (∀ b, PureGlue (k b)) → PureGlue (.lock l k)
  | start (k : Prog A V L) : PureGlue (.start k)

theorem PureGlue.glue {p : Prog A V L} (h : PureGlue p) (cls : A → V → V)
    (ko : A → ClsOwner C) (c : C) : Glue cls ko c p := by
  induction h with
  | done => exact .done
  | rds _ ih => exact .rds ih
  | lock _ ih => exact .lock ih
  | start k => exact .start k

/-- Every armed program is pure glue. -/
def ArmInv (s : Cfg A V C L) : Prop := ∀ c p, s.ph c = .arm p → PureGlue p

/-- **What is asked of a step** of core `c` from `s` to `s'`: a program it arms is
pure glue [P]; a body it starts is `Safe` from the memory and locks at that
point [W] (per path, from `PathObl` and the glue's `Pre` [P]). -/
structure SafeStep (s : Cfg A V C L) (c : C) (s' : Cfg A V C L) : Prop where
  arm : ∀ p, s'.ph c = .arm p → PureGlue p
  start : ∀ p0 k W, s.ph c = .loc p0 (.start k) W →
    Safe s.own s.cls s.ko c (fun l => s.lk l = some c) s.mem k

/-- An execution whose steps are `SafeStep`s. -/
inductive SafeRun (s0 : Cfg A V C L) : Cfg A V C L → Prop
  | refl : SafeRun s0 s0
  | step {s s' : Cfg A V C L} {c : C} :
      SafeRun s0 s → Step s c s' → SafeStep s c s' → SafeRun s0 s'

theorem allowed_of_sinv {s : Cfg A V C L} (I : SInv s) (c : C) : Allowed s c := by
  cases hph : s.ph c with
  | idle => simp only [Allowed, hph]
  | arm p => simp only [Allowed, hph]
  | ser p => simp only [Allowed, hph]
  | loc p0 q W =>
    have hI := I c p0 q W hph
    cases q with
    | rd a k =>
      simp only [Allowed, hph]
      rcases hI with hg | hS
      · cases hg
      · cases hS with
        | rd h _ => exact (h _ (.refl _)).imp_left held_of_heldV
    | wr a v k =>
      simp only [Allowed, hph]
      rcases hI with hg | hS
      · cases hg
      · cases hS with
        | wr h1 h2 h3 _ =>
          have ha := h1 _ (.refl _)
          have hm := h2 _ (.refl _)
          have hcl := h3 _ (.refl _)
          exact ⟨held_of_heldV ha,
            fun x hx => ⟨held_of_heldV (hm x hx).1, held_of_heldV (hm x hx).2⟩, hcl⟩
    | rdc a K k =>
      simp only [Allowed, hph]
      rcases hI with hg | hS
      · cases hg with
        | rdc hko hK _ => exact ⟨hko, hK⟩
      · cases hS with
        | rdc hko hK _ => exact ⟨hko, hK⟩
    | done => simp only [Allowed, hph]
    | rds a k => simp only [Allowed, hph]
    | lock l k => simp only [Allowed, hph]
    | start k => simp only [Allowed, hph]

/-- A core's lock view is unchanged when another core takes or releases locks. -/
theorem sinv_keep {s : Cfg A V C L} {d : C} {own' : (A → V) → A → Owner C L}
    {mem' : A → V} {lk' : L → Option C} (hown : own' = s.own) (hmem : mem' = s.mem)
    (hlk : ∀ l, lk' l = some d ↔ s.lk l = some d) {q : Prog A V L}
    {cls' : A → V → V} {ko' : A → ClsOwner C} (hcl : cls' = s.cls) (hko : ko' = s.ko)
    (h : Glue s.cls s.ko d q ∨ Safe s.own s.cls s.ko d (fun l => s.lk l = some d) s.mem q) :
    Glue cls' ko' d q ∨ Safe own' cls' ko' d (fun l => lk' l = some d) mem' q := by
  subst hown hmem hcl hko
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Safe.congr (own := s.own) (cls := s.cls) (ko := s.ko) (c := d)
      (hs := fun l => s.lk l = some d) (hs' := fun l => lk' l = some d)
      (fun l => (hlk l).symm) h)

theorem sinv_step {s0 s s' : Cfg A V C L} {c : C} (h0 : Init s0) (hr : GReach s0 s)
    (hA : ArmInv s) (hB : ∀ p0 k W, s.ph c = .loc p0 (.start k) W →
      Safe s.own s.cls s.ko c (fun l => s.lk l = some c) s.mem k) (I : SInv s)
    (hal : Allowed s c) (hst : Step s c s') : SInv s' := by
  intro d p0 q W hd
  cases hst with
  | arm p hc =>
    have hd' : Function.update s.ph c (.arm p) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | back hc _ =>
    have hd' : Function.update s.ph c .idle d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @enter p hc _ =>
    have hd' : Function.update s.ph c (.loc p p ∅) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      exact Or.inl ((hA d _ hc).glue _ _ _)
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @rd p1 a k W1 hc =>
    have hd' : Function.update s.ph c (.loc p1 (k (s.mem a)) W1) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      rcases I d _ _ _ hc with hg | hS
      · cases hg
      · cases hS with
        | rd _ h => exact Or.inr (h _ (.refl _))
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @rds p1 a k W1 hc =>
    have hd' : Function.update s.ph c (.loc p1 (k (s.mem a)) W1) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      rcases I d _ _ _ hc with hg | hS
      · cases hg with
        | rds hk => exact Or.inl (hk _)
      · cases hS with
        | rds h => exact Or.inr (h _ (.refl _))
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @rdc p1 a K k W1 hc =>
    have hd' : Function.update s.ph c (.loc p1 (k (s.mem a)) W1) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      rcases I d _ _ _ hc with hg | hS
      · cases hg with
        | rdc _ _ hk => exact Or.inl (hk _)
      · cases hS with
        | rdc _ _ h => exact Or.inr (h _ (.refl _))
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @start p1 k W1 hc =>
    have hd' : Function.update s.ph c (.loc p1 k W1) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      exact Or.inr (hB _ _ _ hc)
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | @wr p1 a v k W1 hc =>
    have hd' : Function.update s.ph c (.loc p1 k (insert a W1)) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      rcases I d _ _ _ hc with hg | hS
      · cases hg
      · cases hS with
        | wr _ _ _ h => exact Or.inr (h _ (.refl _))
    · rw [Function.update_of_ne hdc] at hd'
      rcases I d p0 q W hd' with hg | hS
      · exact Or.inl hg
      · right
        simp only [Allowed, hc] at hal
        obtain ⟨hb, hmv, hcl⟩ := hal
        have hcd : c ≠ d := Ne.symm hdc
        have hF : Foreign s.own s.cls s.ko d (fun l => s.lk l = some d) s.mem a v := by
          refine ⟨not_PO_of_held hcd hb, fun x hx =>
            ⟨not_PO_of_held hcd (hmv x hx).1, not_PO_of_held hcd (hmv x hx).2⟩, ?_⟩
          rcases hcl with h | h | h
          · exact Or.inl h
          · refine Or.inr ⟨?_, ?_⟩
            · rw [h]; intro e; cases e
            · rw [h]; intro e; exact hcd (ClsOwner.core.inj e)
          · refine Or.inr ⟨?_, ?_⟩
            · rw [h]; intro e; cases e
            · rw [h]; intro e; cases e
        exact Safe.foreign (q := q) hS hF
  | @lock p1 l k W1 b hc hb =>
    have hd' : Function.update s.ph c (.loc p1 (k b) W1) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
      rcases I d _ _ _ hc with hg | hS
      · cases hg with
        | lock hk => exact Or.inl (hk b)
      · cases hS
    · rw [Function.update_of_ne hdc] at hd'
      refine sinv_keep (s := s) (lk' := if b then Function.update s.lk l (some c) else s.lk)
        rfl rfl (fun l' => ?_) rfl rfl (I d p0 q W hd')
      cases b with
      | false => rw [if_neg (by decide)]
      | true =>
        rw [if_pos rfl]
        by_cases hl : l' = l
        · subst hl
          rw [Function.update_self, hb rfl]
          exact ⟨fun h => absurd (Option.some.inj h) (Ne.symm hdc), fun h => by cases h⟩
        · rw [Function.update_of_ne hl]
  | @leave p1 W1 hc =>
    have hd' : Function.update s.ph c .idle d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
    · rw [Function.update_of_ne hdc] at hd'
      refine sinv_keep (s := s) (lk' := release s.lk c) rfl rfl (fun l' => ?_) rfl rfl
        (I d p0 q W hd')
      show (if s.lk l' = some c then none else s.lk l') = some d ↔ s.lk l' = some d
      by_cases hl : s.lk l' = some c
      · rw [if_pos hl, hl]
        exact ⟨(fun h => by cases h), fun h => absurd (Option.some.inj h) (Ne.symm hdc)⟩
      · rw [if_neg hl]
  | take p hc _ =>
    have hd' : Function.update s.ph c (.ser p) d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
    · rw [Function.update_of_ne hdc] at hd'; exact I d p0 q W hd'
  | scan e _ _ _ => exact I d p0 q W hd
  | drain _ _ _ => exact I d p0 q W hd
  | serial keep own' cls' ko' _ hg _ _ =>
    have hd' : Function.update s.ph c .idle d = .loc p0 q W := hd
    by_cases hdc : d = c
    · subst hdc; rw [Function.update_self] at hd'; cases hd'
    · rw [Function.update_of_ne hdc] at hd'
      exact absurd (by rw [hd']; trivial) (no_overlap h0 hr hg d)

theorem step_ph_other {s s' : Cfg A V C L} {c d : C} (hst : Step s c s') (hdc : d ≠ c) :
    s'.ph d = s.ph d := by
  cases hst <;> first | rfl | exact Function.update_of_ne hdc _ _

theorem armInv_step {s s' : Cfg A V C L} {c : C} (I : ArmInv s) (hst : Step s c s')
    (h : SafeStep s c s') : ArmInv s' := by
  intro d p hd
  by_cases hdc : d = c
  · subst hdc; exact h.arm p hd
  · rw [step_ph_other hst hdc] at hd; exact I d p hd

/-- **Every step of a `SafeRun` is `Allowed`**, from a state with no local path in
progress and only pure glue armed. -/
theorem safeRun_greach {s0 s : Cfg A V C L} (h0 : Init s0) (hA0 : ArmInv s0)
    (h : SafeRun s0 s) : GReach s0 s ∧ SInv s ∧ ArmInv s := by
  induction h with
  | refl => exact ⟨.refl, fun d p0 q W hd => absurd (by rw [hd]; trivial) (h0.2 d), hA0⟩
  | @step s s' c _ hst hok ih =>
    obtain ⟨hr, hS, hA⟩ := ih
    have hal := allowed_of_sinv hS c
    exact ⟨.step hr hal hst, sinv_step h0 hr hA hok.start hS hal hst, armInv_step hA hst hok⟩

/-- **Every `SafeRun` is a serial one**: where it reaches a
state with no local path in progress, memory is what running the completed
entries one after another, in completion order, produces from the initial
memory. **In that serial order a speculative read may return any value**, not
the value memory held at that point: this theorem alone does not say each
entry's run is one of its real serial runs; that is the per-path refinement
obligation (P2 (2), `PathObl.lean`), which must hold for every value of those
reads. -/
theorem serializable_safe {s0 s : Cfg A V C L} (h0 : Init s0) (hA0 : ArmInv s0)
    (h : SafeRun s0 s) (hq : NoLoc s) : RunAll s.log s0.mem s.mem :=
  serializable_quiescent h0 (safeRun_greach h0 hA0 h).1 hq

end

end Fl4ProofsA64.P2.Serial
