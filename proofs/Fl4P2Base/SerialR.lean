/-
# P2 (sync, gen 2): **the replay record** beside `InvH` (architecture-independent; DESIGN §9 item 4, Half 1 (a))

`InvH` keeps, for each local path in progress, `LocInv.sim`: a `Run` of the logged program from the history. It
forgets which values the path's reads actually returned, so at `leave` nothing ties the memory the path wrote to
*one* sequential run of its body. This module adds, beside `InvH` and without changing it, a record per started
local path (`RecD`: the state `s0` where its body started, the body `b`, a read memory `ρ` and the set `P` of words
it has read speculatively) and the invariant `LocRec`:

* `run`: for every memory `ν` **admissible** at the start (`AdmR`: equal to `s0.mem` on every word the core may
  read, of its class on every class-tracked word) that agrees with `ρ` on `P`, a deterministic run (`RunD`) of what
  is left of the body from `ν` with the path's own writes in place is a deterministic run of `b` from `ν`;
* `once`: along those runs each speculative or class read is of a word not yet in `P` (`OnceD`, read once along the
  deterministic run; Risk 4 of gen 1: per run, not per tree);
* `adm`: `ρ` itself is admissible; `perm` / `ko` / `cls`: what the core may read and the class maps are the start's;
  `stab` / `clsM`: the words the core may read and has not written keep their start value, the class-tracked ones
  their start class.

A speculative read of a fresh word `a` pins `ρ a` to the value read (`racyR`) when the core may not read `a`; a
read of a word the core may read returns its start value (`stab`), which every admissible `ν` has. So at `leave`
(`InvR.leave_run`) the whole body is **one** deterministic run from the admissible memory `ρ`, ending in the memory
the path left on its written words: `RunD b ρ (mix W s.mem ρ)`.

* `InvR m0 s H R`: `InvH m0 s H` and every record of `R` holds (`RecOK`).
* **`InvR.step`**: every `Allowed` step keeps it (`H'` is `InvH.step`'s: the same `H` when the log does not grow,
  `mix W s.mem H` at a `leave`), given at a `start` step the premise `StartOnce` (read-once from every admissible
  memory). `RecFrom` says where the core's new record comes from.
* **`InvR.hw`**: a hardware write (`SerialHw.HwWr`) keeps it, the history taking the same write.
  **Risk 3 (gen 1), checked here:** `HwWr.free` asks that no core hold the written word's lock, so the word is
  `Perm` for no path in progress (`HwWr.ne_of_perm`) and never class-tracked (`HwWr.ko`). A path holding a VCPU
  lock (AArch64's `ARMVCPURun` exit, which takes `lock v` before its body) therefore sees no hardware write of `v`'s
  words at all (`HwWr.not_held`), and one of another lock's words is foreign to it: `LocRec.hw` covers both with
  no case split. On AArch64 `HwStepPA.hwWr` builds `HwWr.free` from `HwStepVA.free : s.lk v = none`.
* `WrIn Q q ν`: every write of the deterministic run of `q` from `ν` is of a word in `Q`; `RunD.wrIn`: the run
  changes nothing outside `Q`.

No premise: no [J], [P] or [W] (`StartOnce` is a hypothesis of `InvR.step`, discharged on AArch64 by
`Fl4ProofsA64/P2/GlueRepA.lean`'s `LocalPath.startOnce` from the path's `ReadOnce` [W]). No existing statement
changed.
-/
import Fl4P2Base.SerialHw
import Fl4P2Base.SerialD
import Fl4P2Base.SafeCert

namespace Fl4Proofs.P2.Serial

noncomputable section

section onced
variable {A V L : Type} [DecidableEq A]

/-- **Read once along the deterministic run** of `q` from `ν`: each speculative or class read is of a word not in
`P` (the words read that way so far), which it then joins; a class read's relation is reflexive at the value read;
no lock attempt, no `start`. -/
def OnceD : Set A → Prog A V L → (A → V) → Prop
  | _, .done, _ => True
  | P, .rd a k, ν => OnceD P (k (ν a)) ν
  | P, .rds a k, ν => a ∉ P ∧ OnceD (insert a P) (k (ν a)) ν
  | P, .rdc a K k, ν => a ∉ P ∧ K (ν a) (ν a) ∧ OnceD (insert a P) (k (ν a)) ν
  | P, .wr a v k, ν => OnceD P k (Function.update ν a v)
  | _, .lock _ _, _ => False
  | _, .start _, _ => False

theorem onceD_done {P : Set A} {ν : A → V} : OnceD P (.done : Prog A V L) ν := trivial

theorem onceD_rd {P : Set A} {a : A} {k : V → Prog A V L} {ν : A → V} :
    OnceD P (.rd a k) ν ↔ OnceD P (k (ν a)) ν := Iff.rfl

theorem onceD_rds {P : Set A} {a : A} {k : V → Prog A V L} {ν : A → V} :
    OnceD P (.rds a k) ν ↔ a ∉ P ∧ OnceD (insert a P) (k (ν a)) ν := Iff.rfl

theorem onceD_rdc {P : Set A} {a : A} {K : V → V → Prop} {k : V → Prog A V L} {ν : A → V} :
    OnceD P (.rdc a K k) ν ↔ a ∉ P ∧ K (ν a) (ν a) ∧ OnceD (insert a P) (k (ν a)) ν := Iff.rfl

theorem onceD_wr {P : Set A} {a : A} {v : V} {k : Prog A V L} {ν : A → V} :
    OnceD P (.wr a v k) ν ↔ OnceD P k (Function.update ν a v) := Iff.rfl

/-- Every write of the deterministic run of `q` from `ν` is of a word in `Q`. -/
def WrIn (Q : A → Prop) : Prog A V L → (A → V) → Prop
  | .done, _ => True
  | .rd a k, ν => WrIn Q (k (ν a)) ν
  | .rds a k, ν => WrIn Q (k (ν a)) ν
  | .rdc a _ k, ν => WrIn Q (k (ν a)) ν
  | .wr a v k, ν => Q a ∧ WrIn Q k (Function.update ν a v)
  | .lock _ _, _ => True
  | .start _, _ => True

theorem wrIn_done {Q : A → Prop} {ν : A → V} : WrIn Q (.done : Prog A V L) ν := trivial

theorem wrIn_wr {Q : A → Prop} {a : A} {v : V} {k : Prog A V L} {ν : A → V} :
    WrIn Q (.wr a v k) ν ↔ Q a ∧ WrIn Q k (Function.update ν a v) := Iff.rfl

/-- **A deterministic run writes only in `Q`** when `WrIn Q` holds along it. -/
theorem RunD.wrIn {Q : A → Prop} {q : Prog A V L} {ν m' : A → V} (h : RunD q ν m') :
    WrIn Q q ν → ∀ x, ¬ Q x → m' x = ν x := by
  induction h with
  | done m => intro _ _ _; rfl
  | rd _ ih => exact ih
  | @wr a v k m m' _ ih =>
    intro hw x hx
    obtain ⟨h1, h2⟩ := wrIn_wr.mp hw
    rw [ih h2 x hx, Function.update_of_ne (fun h => hx (by rw [h]; exact h1))]
  | rds _ ih => exact ih
  | rdc _ _ ih => exact ih

end onced

variable {A V C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]

/-! ## Admissible memories and the record -/

/-- **Admissible memories** for core `d` at the start state `s0` (`SafeCert.Adm` with no pins: `admR_iff`): equal
to `s0.mem` on every word `d` may read, of its class on every word whose class the gate or `d` owns. -/
def AdmR (s0 : Cfg A V C L) (d : C) (ν : A → V) : Prop :=
  (∀ x, Perm s0 d x → ν x = s0.mem x) ∧
    (∀ x, (s0.ko x = .gate ∨ s0.ko x = .core d) → s0.cls x (ν x) = s0.cls x (s0.mem x))

theorem admR_iff {s0 : Cfg A V C L} {d : C} {ν : A → V} :
    AdmR s0 d ν ↔ Adm s0.own s0.cls s0.ko d (fun l => s0.lk l = some d) s0.mem (fun _ => none) ν := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => h1 y ?_, fun y u hu => by simp at hu, h2⟩
    rcases hy with hy | hy
    · exact Or.inl (held_of_heldV hy)
    · exact Or.inr hy
  · rintro ⟨h1, -, h3⟩
    refine ⟨fun y hy => h1 y ?_, h3⟩
    rcases hy with hy | hy
    · exact Or.inl (heldV_of_held hy)
    · exact Or.inr hy

/-- The record of a started local path: the state where its body started, the body, the read memory, the words
read speculatively. -/
structure RecD (A V C L : Type) where
  s0 : Cfg A V C L
  b : Prog A V L
  ρ : A → V
  P : Set A

/-- **The replay record** of core `d`'s local path, `q` left to run, having written `W` (module docstring). -/
structure LocRec (s : Cfg A V C L) (d : C) (e : RecD A V C L) (q : Prog A V L) (W : Set A) : Prop where
  run : ∀ ν, AdmR e.s0 d ν → (∀ x ∈ e.P, ν x = e.ρ x) →
    ∀ m', RunD q (mix W s.mem ν) m' → RunD e.b ν m'
  once : ∀ ν, AdmR e.s0 d ν → (∀ x ∈ e.P, ν x = e.ρ x) → OnceD e.P q (mix W s.mem ν)
  adm : AdmR e.s0 d e.ρ
  perm : ∀ x, Perm s d x ↔ Perm e.s0 d x
  ko : s.ko = e.s0.ko
  cls : s.cls = e.s0.cls
  stab : ∀ x, x ∉ W → Perm s d x → s.mem x = e.s0.mem x
  clsM : ∀ x, x ∉ W → (s.ko x = .gate ∨ s.ko x = .core d) → s.cls x (s.mem x) = s.cls x (e.s0.mem x)

/-- Every record of `R` belongs to a local path in progress and holds. -/
def RecOK (s : Cfg A V C L) (R : C → Option (RecD A V C L)) : Prop :=
  ∀ d e, R d = some e → ∃ p0 q W, s.ph d = .loc p0 q W ∧ LocRec s d e q W

/-- **The invariant with replay records**: `InvH` and the records. -/
structure InvR (m0 : A → V) (s : Cfg A V C L) (H : A → V) (R : C → Option (RecD A V C L)) : Prop where
  inv : InvH m0 s H
  recs : RecOK s R

/-- The premise of a `start` step (`InvR.step`): the started body reads once along its deterministic run from
every admissible memory. -/
def StartOnce (s : Cfg A V C L) (c : C) : Prop :=
  ∀ p0 k W, s.ph c = .loc p0 (.start k) W → ∀ ν, AdmR s c ν → OnceD ∅ k ν

/-- Where core `c`'s record after a step comes from: its record before (same start, same body), or a `start`
step from `s` itself. -/
def RecFrom (s : Cfg A V C L) (c : C) (R : C → Option (RecD A V C L)) (o : Option (RecD A V C L)) : Prop :=
  ∀ e', o = some e' → (∃ e, R c = some e ∧ e'.s0 = e.s0 ∧ e'.b = e.b) ∨
    (∃ p0 W, s.ph c = .loc p0 (.start e'.b) W ∧ e'.s0 = s)

/-- The record a `start` step opens. -/
def startR (s : Cfg A V C L) (k : Prog A V L) : RecD A V C L := ⟨s, k, s.mem, ∅⟩

open Classical in
/-- The record after a speculative or class read of `a`: `a` joins `P`; where the core may not read `a`, `ρ a` is
pinned to the value read. -/
def racyR (s : Cfg A V C L) (c : C) (e : RecD A V C L) (a : A) : RecD A V C L :=
  { e with ρ := if Perm s c a then e.ρ else Function.update e.ρ a (s.mem a), P := insert a e.P }

theorem racyR_pos {s : Cfg A V C L} {c : C} {e : RecD A V C L} {a : A} (hp : Perm s c a) :
    (racyR s c e a).ρ = e.ρ := if_pos hp

theorem racyR_neg {s : Cfg A V C L} {c : C} {e : RecD A V C L} {a : A} (hp : ¬ Perm s c a) :
    (racyR s c e a).ρ = Function.update e.ρ a (s.mem a) := if_neg hp

/-! ## Who may read what, across steps -/

theorem held_lock_iff {lk : L → Option C} {l : L} {c d : C} {b : Bool} (hdc : d ≠ c)
    (hb : b = true → lk l = none) (o : Owner C L) :
    Held (if b then Function.update lk l (some c) else lk) d o ↔ Held lk d o := by
  refine ⟨fun h => ?_, held_lock hb⟩
  cases b with
  | false => rw [if_neg (by decide)] at h; exact h
  | true =>
    rw [if_pos rfl] at h
    cases o with
    | core e => exact h
    | lock l' =>
      have h' : Function.update lk l (some c) l' = some d := h
      by_cases hl : l' = l
      · subst hl; rw [Function.update_self] at h'; exact absurd (Option.some.inj h').symm hdc
      · rw [Function.update_of_ne hl] at h'; exact h'
    | gate => exact h

theorem held_release_iff {lk : L → Option C} {c d : C} (hdc : d ≠ c) (o : Owner C L) :
    Held (release lk c) d o ↔ Held lk d o := by
  refine ⟨fun h => ?_, held_release hdc⟩
  cases o with
  | core e => exact h
  | lock l =>
    have h' : (if lk l = some c then none else lk l) = some d := h
    by_cases hl : lk l = some c
    · rw [if_pos hl] at h'; cases h'
    · rw [if_neg hl] at h'; exact h'
  | gate => exact h

/-- Another core's `Allowed` write leaves what `d` may read unchanged. -/
theorem perm_wr_other {s : Cfg A V C L} {c d : C} (hdc : d ≠ c) {a : A} {v : V}
    (hmv : ∀ x, s.own (Function.update s.mem a v) x ≠ s.own s.mem x →
      Held s.lk c (s.own s.mem x) ∧ Held s.lk c (s.own (Function.update s.mem a v) x)) (x : A) :
    (Held s.lk d (s.own (Function.update s.mem a v) x) ∨ s.own (Function.update s.mem a v) x = .gate) ↔
      Perm s d x := by
  by_cases he : s.own (Function.update s.mem a v) x = s.own s.mem x
  · rw [he]; exact Iff.rfl
  · exact ⟨fun h => absurd h (fun h' => held_disj (Ne.symm hdc) (hmv x he).2 h'),
      fun h => absurd h (fun h' => held_disj (Ne.symm hdc) (hmv x he).1 h')⟩

/-- The core's own `Allowed` write leaves what it may read unchanged (owners move between held ones). -/
theorem perm_wr_own {s : Cfg A V C L} {d : C} {a : A} {v : V}
    (hmv : ∀ x, s.own (Function.update s.mem a v) x ≠ s.own s.mem x →
      Held s.lk d (s.own s.mem x) ∧ Held s.lk d (s.own (Function.update s.mem a v) x)) (x : A) :
    (Held s.lk d (s.own (Function.update s.mem a v) x) ∨ s.own (Function.update s.mem a v) x = .gate) ↔
      Perm s d x := by
  by_cases he : s.own (Function.update s.mem a v) x = s.own s.mem x
  · rw [he]; exact Iff.rfl
  · exact ⟨fun _ => Or.inl (hmv x he).1, fun _ => Or.inl (hmv x he).2⟩

/-- **Risk 3**: a hardware write of a word of lock `l` happens only while no core holds `l`. -/
theorem HwWr.not_held {s : Cfg A V C L} {a : A} {x : V} {l : L} (h : HwWr s a x l) (d : C) :
    s.lk l ≠ some d := by
  rw [h.free]; exact fun h => by cases h

/-! ## The record across steps -/

section rec
variable {s s' : Cfg A V C L} {c d : C} {e : RecD A V C L} {q : Prog A V L} {W : Set A}

/-- **The frame**: a step that changes neither what `d` may read nor the class maps, and writes only words `d` may
not read, has not written, and (if class-tracked for `d`) in their class. -/
theorem LocRec.frame (I : LocRec s d e q W) (hp : ∀ x, Perm s' d x ↔ Perm s d x) (hko : s'.ko = s.ko)
    (hcl : s'.cls = s.cls)
    (hm : ∀ x, s'.mem x ≠ s.mem x → ¬ Perm s d x ∧ x ∉ W ∧
      ((s.ko x = .gate ∨ s.ko x = .core d) → s.cls x (s'.mem x) = s.cls x (s.mem x))) :
    LocRec s' d e q W := by
  have hmix : ∀ ν : A → V, mix W s'.mem ν = mix W s.mem ν := by
    intro ν; funext x
    by_cases hx : x ∈ W
    · rw [mix_mem hx, mix_mem hx]
      by_contra hne; exact (hm x hne).2.1 hx
    · rw [mix_nmem hx, mix_nmem hx]
  refine ⟨fun ν h1 h2 m' hr => I.run ν h1 h2 m' (by rw [← hmix ν]; exact hr),
    fun ν h1 h2 => by rw [hmix ν]; exact I.once ν h1 h2, I.adm, fun x => (hp x).trans (I.perm x),
    hko.trans I.ko, hcl.trans I.cls, fun x hx hpx => ?_, fun x hx hk => ?_⟩
  · have hpx' := (hp x).mp hpx
    have he : s'.mem x = s.mem x := by
      by_contra hne; exact (hm x hne).1 hpx'
    rw [he]; exact I.stab x hx hpx'
  · rw [hko] at hk; rw [hcl]
    by_cases hne : s'.mem x = s.mem x
    · rw [hne]; exact I.clsM x hx hk
    · rw [(hm x hne).2.2 hk]; exact I.clsM x hx hk

/-- A word the core may read has, in every admissible `ν` with its writes in place, the value memory holds. -/
theorem LocRec.val (I : LocRec s c e q W) {ν : A → V} (hν : AdmR e.s0 c ν) {a : A} (hp : Perm s c a) :
    mix W s.mem ν a = s.mem a := by
  by_cases haW : a ∈ W
  · exact mix_mem haW
  · rw [mix_nmem haW, hν.1 a ((I.perm a).mp hp), I.stab a haW hp]

theorem racyR_P {a : A} (ha : a ∉ e.P) {ν : A → V}
    (hρ : ∀ x ∈ (racyR s c e a).P, ν x = (racyR s c e a).ρ x) : ∀ x ∈ e.P, ν x = e.ρ x := by
  intro x hx
  have hxa : x ≠ a := by rintro rfl; exact ha hx
  rw [hρ x (Set.mem_insert_of_mem a hx)]
  by_cases hp : Perm s c a
  · rw [racyR_pos hp]
  · rw [racyR_neg hp, Function.update_of_ne hxa]

theorem LocRec.racyR_val (I : LocRec s c e q W) (hW : ∀ x ∈ W, Perm s c x) {a : A} {ν : A → V}
    (hν : AdmR e.s0 c ν) (hρ : ∀ x ∈ (racyR s c e a).P, ν x = (racyR s c e a).ρ x) :
    mix W s.mem ν a = s.mem a := by
  by_cases hp : Perm s c a
  · exact I.val hν hp
  · have haW : a ∉ W := fun h => hp (hW a h)
    rw [mix_nmem haW, hρ a (Set.mem_insert a e.P), racyR_neg hp, Function.update_self]

theorem LocRec.racyR_adm (I : LocRec s c e q W) (hW : ∀ x ∈ W, Perm s c x) (a : A) :
    AdmR e.s0 c (racyR s c e a).ρ := by
  by_cases hp : Perm s c a
  · rw [racyR_pos hp]; exact I.adm
  · rw [racyR_neg hp]
    have haW : a ∉ W := fun h => hp (hW a h)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hxa : x ≠ a := by rintro rfl; exact hp ((I.perm x).mpr hx)
      rw [Function.update_of_ne hxa]; exact I.adm.1 x hx
    · by_cases hxa : x = a
      · subst hxa
        rw [Function.update_self]
        have h1 := I.clsM x haW (by rw [I.ko]; exact hx)
        rw [I.cls] at h1; exact h1
      · rw [Function.update_of_ne hxa]; exact I.adm.2 x hx

variable {p0 : Prog A V L} {a : A} {k : V → Prog A V L}

/-- The core's own read of a word it may read. -/
theorem LocRec.rd (I : LocRec s c e (.rd a k) W) (hp : Perm s c a) :
    LocRec { s with ph := Function.update s.ph c (.loc p0 (k (s.mem a)) W) } c e (k (s.mem a)) W := by
  refine ⟨fun ν hν hρ m' hr => I.run ν hν hρ m' (.rd ?_), fun ν hν hρ => ?_, I.adm, I.perm, I.ko, I.cls,
    I.stab, I.clsM⟩
  · change RunD (k (s.mem a)) (mix W s.mem ν) m' at hr
    rw [I.val hν hp]; exact hr
  · have h := onceD_rd.mp (I.once ν hν hρ)
    rw [I.val hν hp] at h; exact h

/-- The core's own speculative read. -/
theorem LocRec.rds (I : LocRec s c e (.rds a k) W) (hW : ∀ x ∈ W, Perm s c x) :
    LocRec { s with ph := Function.update s.ph c (.loc p0 (k (s.mem a)) W) } c (racyR s c e a)
      (k (s.mem a)) W := by
  have ha : a ∉ e.P := (onceD_rds.mp (I.once e.ρ I.adm (fun _ _ => rfl))).1
  refine ⟨fun ν hν hρ m' hr => I.run ν hν (racyR_P ha hρ) m' (.rds ?_), fun ν hν hρ => ?_,
    I.racyR_adm hW a, I.perm, I.ko, I.cls, I.stab, I.clsM⟩
  · change RunD (k (s.mem a)) (mix W s.mem ν) m' at hr
    rw [I.racyR_val hW hν hρ]; exact hr
  · have h := (onceD_rds.mp (I.once ν hν (racyR_P ha hρ))).2
    rw [I.racyR_val hW hν hρ] at h; exact h

/-- The core's own class read. -/
theorem LocRec.rdc {K : V → V → Prop} (I : LocRec s c e (.rdc a K k) W) (hW : ∀ x ∈ W, Perm s c x) :
    LocRec { s with ph := Function.update s.ph c (.loc p0 (k (s.mem a)) W) } c (racyR s c e a)
      (k (s.mem a)) W := by
  have ha : a ∉ e.P := (onceD_rdc.mp (I.once e.ρ I.adm (fun _ _ => rfl))).1
  refine ⟨fun ν hν hρ m' hr => ?_, fun ν hν hρ => ?_,
    I.racyR_adm hW a, I.perm, I.ko, I.cls, I.stab, I.clsM⟩
  · have h := onceD_rdc.mp (I.once ν hν (racyR_P ha hρ))
    refine I.run ν hν (racyR_P ha hρ) m' (.rdc h.2.1 ?_)
    change RunD (k (s.mem a)) (mix W s.mem ν) m' at hr
    rw [I.racyR_val hW hν hρ]; exact hr
  · have h := (onceD_rdc.mp (I.once ν hν (racyR_P ha hρ))).2.2
    rw [I.racyR_val hW hν hρ] at h; exact h

/-- The core's own `Allowed` write. -/
theorem LocRec.wr {v : V} {k : Prog A V L} (I : LocRec s c e (.wr a v k) W)
    (hmv : ∀ x, s.own (Function.update s.mem a v) x ≠ s.own s.mem x →
      Held s.lk c (s.own s.mem x) ∧ Held s.lk c (s.own (Function.update s.mem a v) x)) :
    LocRec { s with mem := Function.update s.mem a v,
                    ph := Function.update s.ph c (.loc p0 k (insert a W)) } c e k (insert a W) := by
  refine ⟨fun ν hν hρ m' hr => I.run ν hν hρ m' (.wr ?_), fun ν hν hρ => ?_, I.adm,
    fun x => (perm_wr_own hmv x).trans (I.perm x), I.ko, I.cls, fun x hx hpx => ?_, fun x hx hk => ?_⟩
  · change RunD k (mix (insert a W) (Function.update s.mem a v) ν) m' at hr
    rw [mix_upd]; exact hr
  · have h := onceD_wr.mp (I.once ν hν hρ)
    rw [mix_upd] at h; exact h
  · have hxa : x ≠ a := fun h => hx (by rw [h]; exact Set.mem_insert a W)
    have hxW : x ∉ W := fun h => hx (Set.mem_insert_of_mem a h)
    change Function.update s.mem a v x = _
    rw [Function.update_of_ne hxa]; exact I.stab x hxW ((perm_wr_own hmv x).mp hpx)
  · have hxa : x ≠ a := fun h => hx (by rw [h]; exact Set.mem_insert a W)
    have hxW : x ∉ W := fun h => hx (Set.mem_insert_of_mem a h)
    change s.cls x (Function.update s.mem a v x) = _
    rw [Function.update_of_ne hxa]; exact I.clsM x hxW hk

/-- The record a `start` step opens holds. -/
theorem LocRec.start {k : Prog A V L} (hW : ∀ x ∈ W, Perm s c x) (hO : ∀ ν, AdmR s c ν → OnceD ∅ k ν) :
    LocRec { s with ph := Function.update s.ph c (.loc p0 k W) } c (startR s k) k W := by
  have hmix : ∀ ν, AdmR s c ν → mix W s.mem ν = ν := fun ν hν => funext fun x => by
    by_cases hx : x ∈ W
    · rw [mix_mem hx, hν.1 x (hW x hx)]
    · rw [mix_nmem hx]
  refine ⟨fun ν hν _ m' hr => ?_, fun ν hν _ => ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => Iff.rfl,
    rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · change RunD k (mix W s.mem ν) m' at hr
    rw [hmix ν hν] at hr; exact hr
  · change OnceD ∅ k (mix W s.mem ν)
    rw [hmix ν hν]; exact hO ν hν

/-- **Another core's step** keeps `d`'s record (a serial step cannot happen while `d`'s path is in progress). -/
theorem LocRec.other {m0 H : A → V} (I : InvH m0 s H) (hal : Allowed s c) (h : Step s c s')
    (hdc : d ≠ c) (hd : s.ph d = .loc p0 q W) (R : LocRec s d e q W) :
    s'.ph d = .loc p0 q W ∧ LocRec s' d e q W := by
  have hU : ∀ X : Phase A V L, Function.update s.ph c X d = .loc p0 q W := fun X => by
    rw [Function.update_of_ne hdc]; exact hd
  have tr0 : ∀ s'' : Cfg A V C L, s''.mem = s.mem → s''.lk = s.lk → s''.own = s.own →
      s''.ko = s.ko → s''.cls = s.cls → LocRec s'' d e q W := by
    intro s'' h1 h2 h3 h4 h5
    refine R.frame (fun x => ?_) h4 h5 (fun x hx => absurd (by rw [h1]) hx)
    unfold Perm; rw [h1, h2, h3]
  cases h with
  | arm _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | enter _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | back _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rd _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rds _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | rdc _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | start _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | take _ _ _ => exact ⟨hU _, tr0 _ rfl rfl rfl rfl rfl⟩
  | scan _ _ _ _ => exact ⟨hd, tr0 _ rfl rfl rfl rfl rfl⟩
  | drain _ _ _ => exact ⟨hd, tr0 _ rfl rfl rfl rfl rfl⟩
  | serial _ _ _ _ _ hg _ _ => exact absurd (by rw [hd]; trivial) (I.clo hg d)
  | lock b _ hb =>
    exact ⟨hU _, R.frame (fun x => or_congr (held_lock_iff hdc hb _) Iff.rfl) rfl rfl
      (fun x hx => absurd rfl hx)⟩
  | leave _ =>
    exact ⟨hU _, R.frame (fun x => or_congr (held_release_iff hdc _) Iff.rfl) rfl rfl
      (fun x hx => absurd rfl hx)⟩
  | @wr p1 a v k W1 hc =>
    simp only [Allowed, hc] at hal
    obtain ⟨hb, hmv, hcl⟩ := hal
    refine ⟨hU _, R.frame (fun x => perm_wr_other hdc hmv x) rfl rfl (fun x hx => ?_)⟩
    have hxa : x = a := by
      by_contra hne; exact hx (Function.update_of_ne hne _ _)
    subst hxa
    refine ⟨fun hp => held_disj (Ne.symm hdc) hb hp,
      fun hxW => held_disj (Ne.symm hdc) hb (Or.inl ((I.loc d p0 q W hd).held x hxW)), fun hk => ?_⟩
    change s.cls x (Function.update s.mem x v x) = _
    rw [Function.update_self]
    rcases hcl with h1 | h1 | h1
    · exact h1
    · exfalso
      rcases hk with h2 | h2 <;> rw [h1] at h2
      · cases h2
      · exact hdc (ClsOwner.core.inj h2).symm
    · exfalso
      rcases hk with h2 | h2 <;> rw [h1] at h2 <;> cases h2

/-- **A hardware write** keeps every record (Risk 3: module docstring). -/
theorem LocRec.hw {m0 H : A → V} (R : LocRec s d e q W) (I : InvH m0 s H) {a : A} {x : V} {l : L}
    (h : HwWr s a x l) (hd : s.ph d = .loc p0 q W) : LocRec (hwCfg s a x) d e q W := by
  refine R.frame (fun y => ?_) rfl rfl (fun y hy => ?_)
  · change (Held s.lk d (s.own (Function.update s.mem a x) y) ∨
      s.own (Function.update s.mem a x) y = .gate) ↔ Perm s d y
    rw [h.keep]; exact Iff.rfl
  · have hya : y = a := by
      by_contra hne; exact hy (Function.update_of_ne hne _ _)
    subst hya
    refine ⟨fun hp => h.ne_of_perm hp rfl,
      fun hyW => h.ne_of_held ((I.loc d p0 q W hd).held y hyW) rfl, fun hk => ?_⟩
    rw [h.ko] at hk; rcases hk with hk | hk <;> cases hk

end rec

/-! ## The invariant -/

theorem invR_init {s0 : Cfg A V C L} (h0 : Init s0) : InvR s0.mem s0 s0.mem (fun _ => none) :=
  ⟨inv_init h0, fun _ _ h => by cases h⟩

/-- **Every `Allowed` step keeps `InvR`** (module docstring), the history as `InvH.step`'s. -/
theorem InvR.step {m0 H : A → V} {s s' : Cfg A V C L} {R : C → Option (RecD A V C L)} {c : C}
    (I : InvR m0 s H R) (hal : Allowed s c) (h : Step s c s') (hS : StartOnce s c) :
    ∃ H' R', InvR m0 s' H' R' ∧ (s'.log = s.log → H' = H) ∧
      (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) ∧
      (∀ d, d ≠ c → R' d = R d) ∧ RecFrom s c R (R' c) := by
  obtain ⟨IH, IR⟩ := I
  have fin : ∀ (H' : A → V) (o : Option (RecD A V C L)), InvH m0 s' H' →
      (∀ e', o = some e' → ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRec s' c e' q W) →
      (s'.log = s.log → H' = H) →
      (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) → RecFrom s c R o →
      ∃ H' R', InvR m0 s' H' R' ∧ (s'.log = s.log → H' = H) ∧
        (∀ p0 W, s.ph c = .loc p0 .done W → s'.log ≠ s.log → H' = mix W s.mem H) ∧
        (∀ d, d ≠ c → R' d = R d) ∧ RecFrom s c R (R' c) := by
    intro H' o IH' ho h1 h2 h3
    refine ⟨H', Function.update R c o, ⟨IH', fun d e' hd => ?_⟩, h1, h2,
      fun d hdc => Function.update_of_ne hdc _ _, by rw [Function.update_self]; exact h3⟩
    by_cases hdc : d = c
    · rw [hdc, Function.update_self] at hd; rw [hdc]; exact ho e' hd
    · rw [Function.update_of_ne hdc] at hd
      obtain ⟨p0, q, W, hph, hr⟩ := IR d e' hd
      obtain ⟨h1', h2'⟩ := LocRec.other IH hal h hdc hph hr
      exact ⟨p0, q, W, h1', h2'⟩
  have nk : ∀ e', (none : Option (RecD A V C L)) = some e' →
      ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRec s' c e' q W := fun _ h => by cases h
  have nf : RecFrom s c R none := fun _ h => by cases h
  cases h with
  | arm p hc =>
    exact fin H none (inv_phase IH (Phase.arm_not_loc p) (by rw [hc]; exact Phase.idle_not_loc)) nk
      (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | enter hc hg =>
    exact fin H none (inv_enter IH hc hg) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | back hc _ =>
    exact fin H none (inv_phase IH Phase.idle_not_loc (by rw [hc]; exact Phase.arm_not_loc _)) nk
      (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | @rd p0 a k W hc =>
    simp only [Allowed, hc] at hal
    refine fin H (R c) (inv_rd IH hc hal) (fun e' he => ?_) (fun _ => rfl)
      (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e', he, rfl, rfl⟩)
    obtain ⟨p0', q', W', hph, hr⟩ := IR c e' he
    rw [hc] at hph; cases hph
    exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rd hal⟩
  | @rds p0 a k W hc =>
    have hW : ∀ x ∈ W, Perm s c x := fun x hx => Or.inl ((IH.loc c p0 _ W hc).held x hx)
    cases hRc : R c with
    | none => exact fin H none (inv_rds IH hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
      rw [hc] at hph; cases hph
      refine fin H (some (racyR s c e a)) (inv_rds IH hc) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
      · cases he; exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rds hW⟩
      · cases he; rfl
      · cases he; rfl
  | @rdc p0 a K k W hc =>
    simp only [Allowed, hc] at hal
    have hW : ∀ x ∈ W, Perm s c x := fun x hx => Or.inl ((IH.loc c p0 _ W hc).held x hx)
    cases hRc : R c with
    | none =>
      exact fin H none (inv_rdc IH hc hal.1 hal.2) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := IR c e hRc
      rw [hc] at hph; cases hph
      refine fin H (some (racyR s c e a)) (inv_rdc IH hc hal.1 hal.2) (fun e' he => ?_) (fun _ => rfl)
        (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e, hRc, ?_, ?_⟩)
      · cases he; exact ⟨p0, k (s.mem a), W, Function.update_self .., hr.rdc hW⟩
      · cases he; rfl
      · cases he; rfl
  | @start p0 k W hc =>
    have hW : ∀ x ∈ W, Perm s c x := fun x hx => Or.inl ((IH.loc c p0 _ W hc).held x hx)
    exact fin H (some (startR s k)) (inv_start IH hc)
      (fun e' he => by cases he; exact ⟨p0, k, W, Function.update_self .., LocRec.start hW (hS p0 k W hc)⟩)
      (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim)
      (fun e' he => by cases he; exact Or.inr ⟨p0, W, hc, rfl⟩)
  | @wr p0 a v k W hc =>
    simp only [Allowed, hc] at hal
    obtain ⟨hb, hmv, hcl⟩ := hal
    refine fin H (R c) (inv_wr IH hc hb hmv hcl) (fun e' he => ?_) (fun _ => rfl)
      (fun _ _ _ hne => (hne rfl).elim) (fun e' he => Or.inl ⟨e', he, rfl, rfl⟩)
    obtain ⟨p0', q', W', hph, hr⟩ := IR c e' he
    rw [hc] at hph; cases hph
    exact ⟨p0, k, insert a W, Function.update_self .., hr.wr hmv⟩
  | lock b hc hb =>
    exact fin H none (inv_lock IH hc b hb) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | @leave p0 W hc =>
    exact fin (mix W s.mem H) none (inv_leave IH hc) nk
      (fun hl => absurd (congrArg List.length hl) (by simp))
      (fun p0' W' h' _ => by rw [hc] at h'; cases h'; rfl) nf
  | take p hc _ =>
    exact fin H none (inv_take IH p hc) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | scan e _ _ hd =>
    exact fin H none (inv_scan IH e hd) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | drain _ hg hall =>
    exact fin H none (inv_drain IH hg hall) nk (fun _ => rfl) (fun _ _ _ hne => (hne rfl).elim) nf
  | serial keep own' cls' ko' _ hg hc hr =>
    exact fin _ none (inv_serial IH keep own' cls' ko' hg hr) nk
      (fun hl => absurd (congrArg List.length hl) (by simp))
      (fun p0' W' h' _ => by rw [hc] at h'; cases h') nf

/-- **A hardware write keeps `InvR`**, the history taking the same write (Risk 3: module docstring). -/
theorem InvR.hw {m0 H : A → V} {s : Cfg A V C L} {R : C → Option (RecD A V C L)} (I : InvR m0 s H R)
    {a : A} {x : V} {l : L} (h : HwWr s a x l) : InvR m0 (hwCfg s a x) (Function.update H a x) R := by
  refine ⟨inv_hw I.inv h, fun d e hd => ?_⟩
  obtain ⟨p0, q, W, hph, hr⟩ := I.recs d e hd
  exact ⟨p0, q, W, hph, hr.hw I.inv h hph⟩

/-- **At `leave`, the body is one deterministic run** from the admissible read memory `ρ`, ending in what the path
left on its written words. -/
theorem InvR.leave_run {m0 H : A → V} {s : Cfg A V C L} {R : C → Option (RecD A V C L)} {c : C}
    {p0 : Prog A V L} {W : Set A} {e : RecD A V C L} (I : InvR m0 s H R) (hc : s.ph c = .loc p0 .done W)
    (hR : R c = some e) : RunD e.b e.ρ (mix W s.mem e.ρ) ∧ AdmR e.s0 c e.ρ := by
  obtain ⟨p0', q, W', hph, hr⟩ := I.recs c e hR
  rw [hc] at hph; cases hph
  exact ⟨hr.run e.ρ hr.adm (fun _ _ => rfl) _ (.done _), hr.adm⟩

end

end Fl4Proofs.P2.Serial
