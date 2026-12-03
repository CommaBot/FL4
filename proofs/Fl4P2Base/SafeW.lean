/-
# P2 (sync, gate gen 3): **weak safety** `SafeW`, for executions whose racy reads may return stale values (DESIGN §9 item 4, Half 2)

`SerialSafe.Safe` lets a speculative read (`Prog.rds`) continue only with the value of a memory the other cores can
reach from the current one (`FReach`). The runtime's racy reads may return an older value of the word's coherence
order (**[P] MM-RACY**, `SerialW.StepR.rdsW`), so `Safe` does not cover them (gate gen 2's stop-first finding). The
Architect's ruling of 19:10Z, option (a): a weaker safety whose speculative-read continuation holds for every value
such a read may return, re-derived from the same per-path certificates.

* `U : A → Prop`: the untracked words (FL4: the layout's user memory, `· ∈ K.user`, which user threads write beside
  the kernel; `fun _ => False` if none). Under `OwnMap.own` / `ownP` a user word is the gate's, so `PO` holds of it:
  being readable does not make its value the current one.
* **`RdW own cls ko U c hs μ a v`**: the values a speculative read of `a` from `μ` may return: the current one, or,
  on a racy word (`¬ PO c hs (own μ a) ∨ U a`), any value of the current value's class if the gate or `c` owns the
  word's class, and any value otherwise (gate gen 4, `StepR.rdsC`: the class clause is exactly what `DInvW.pinR`'s
  `pinCls` asks).
* **`SafeW`**: `Safe` with `rds` continuing at every `RdW` value. `SafeW.foreign`: stable under another core's
  `Foreign` write, as `Safe.foreign`.
* **`safe_of_runsW`**: `SafeCert.safe_of_runs` for `SafeW`, from certificates for every memory **`AdmW`**-admissible
  (equal to the real one only on readable *tracked* words, `PO ∧ ¬ U`): a racy read pins its word at the value it
  returned, whatever that is (`DInvW.pinR`). Needs the certificate's `rd` and written words tracked (`hRU`, `hHU`;
  for FL4 they are non-user words).
* **`SInvW U s`** (every local path in its glue or `SafeW` from the current memory and locks), `allowed_of_sinvW`
  (it gives `Allowed`), **`sinv_stepRW`** (kept by a `StepR U` step, given a started body `SafeW` and no local path
  under a closed gate), `sinvW_hw` (kept by a hardware write), `sinvW_noLoc`.
* `XGReachR` (`GReachR` with hardware writes), `xgreachR_inv`, `no_overlapXR`, **`serializable_quiescentXR`**.

No premises: everything is a hypothesis of the theorems. The [P]s MM-DRF / MM-RACY justify `StepR` (`SerialW.lean`)
and the runtime's `IStepG.rds` / `rdsR` / `rdsC` (`GateImpl.lean`); no [J], no [W]. Gate gen 4 widened `RdW` (a
`cls` argument and the class-preserving values on gate- or `c`-class words), so `SafeW` asks a speculative read's
continuation at more values; `safe_of_runsW` gives it unchanged (its `pinR` already asked the class condition).
-/
import Fl4P2Base.SerialW
import Fl4P2Base.SafeCert
import Fl4P2Base.SerialHw

namespace Fl4Proofs.P2.Serial

noncomputable section

variable {A V C L : Type} [DecidableEq A] [DecidableEq C] [DecidableEq L]

/-- The values a speculative read of `a` from `μ` may return on core `c` (locks `hs`): the current value, or, on a
racy word (not readable, or untracked), any value of the current value's class where the gate or `c` owns the class
(gate gen 4), any value elsewhere. -/
def RdW (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C) (U : A → Prop) (c : C)
    (hs : L → Prop) (μ : A → V) (a : A) (v : V) : Prop :=
  v = μ a ∨ ((¬ PO c hs (own μ a) ∨ U a) ∧ ((ko a = .gate ∨ ko a = .core c) → cls a v = cls a (μ a)))

/-- **A body weakly safe from core `c`'s view** (`Safe` with `rds` continuing at every `RdW` value). -/
inductive SafeW (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C) (U : A → Prop)
    (c : C) (hs : L → Prop) : (A → V) → Prog A V L → Prop
  | done {μ : A → V} : SafeW own cls ko U c hs μ .done
  | rd {μ : A → V} {a : A} {k : V → Prog A V L} :
      (∀ μ', FReach own cls ko c hs μ μ' → PO c hs (own μ' a)) →
      (∀ μ', FReach own cls ko c hs μ μ' → SafeW own cls ko U c hs μ' (k (μ' a))) →
      SafeW own cls ko U c hs μ (.rd a k)
  | rds {μ : A → V} {a : A} {k : V → Prog A V L} :
      (∀ μ' v, FReach own cls ko c hs μ μ' → RdW own cls ko U c hs μ' a v → SafeW own cls ko U c hs μ' (k v)) →
      SafeW own cls ko U c hs μ (.rds a k)
  | rdc {μ : A → V} {a : A} {K : V → V → Prop} {k : V → Prog A V L} :
      (ko a = .gate ∨ ko a = .core c) → (∀ u w, cls a u = cls a w → K u w) →
      (∀ μ', FReach own cls ko c hs μ μ' → SafeW own cls ko U c hs μ' (k (μ' a))) →
      SafeW own cls ko U c hs μ (.rdc a K k)
  | wr {μ : A → V} {a : A} {v : V} {k : Prog A V L} :
      (∀ μ', FReach own cls ko c hs μ μ' → HeldV c hs (own μ' a)) →
      (∀ μ', FReach own cls ko c hs μ μ' → MoveV own c hs μ' (Function.update μ' a v)) →
      (∀ μ', FReach own cls ko c hs μ μ' →
        cls a v = cls a (μ' a) ∨ ko a = .core c ∨ ko a = .free) →
      (∀ μ', FReach own cls ko c hs μ μ' → SafeW own cls ko U c hs (Function.update μ' a v) k) →
      SafeW own cls ko U c hs μ (.wr a v k)

variable {own : (A → V) → A → Owner C L} {cls : A → V → V} {ko : A → ClsOwner C} {U : A → Prop} {c : C}
  {hs : L → Prop}

/-- **Stability**: `SafeW` is kept by another core's `Foreign` write. -/
theorem SafeW.foreign {μ : A → V} {q : Prog A V L} (hS : SafeW own cls ko U c hs μ q) {b : A} {v : V}
    (hF : Foreign own cls ko c hs μ b v) : SafeW own cls ko U c hs (Function.update μ b v) q := by
  cases hS with
  | done => exact .done
  | rd h1 h2 => exact .rd (fun μ' hR => h1 μ' (.step hF hR)) (fun μ' hR => h2 μ' (.step hF hR))
  | rds h => exact .rds fun μ' w hR => h μ' w (.step hF hR)
  | rdc hko hK h => exact .rdc hko hK fun μ' hR => h μ' (.step hF hR)
  | wr h1 h2 h3 h4 =>
    exact .wr (fun μ' hR => h1 μ' (.step hF hR)) (fun μ' hR => h2 μ' (.step hF hR))
      (fun μ' hR => h3 μ' (.step hF hR)) (fun μ' hR => h4 μ' (.step hF hR))

/-! ## From certificates -/

/-- `ν` is admissible for the real memory `μ` with pins `π`, weakly: equal to `μ` on the readable *tracked* words,
to the pins, and of `μ`'s class on class-tracked words. -/
def AdmW (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C) (U : A → Prop) (c : C)
    (hs : L → Prop) (μ : A → V) (π : A → Option V) (ν : A → V) : Prop :=
  (∀ y, PO c hs (own μ y) → ¬ U y → ν y = μ y) ∧ (∀ y u, π y = some u → ν y = u) ∧
    (∀ y, (ko y = .gate ∨ ko y = .core c) → cls y (ν y) = cls y (μ y))

/-- `SafeCert.DInv` with `AdmW` (pins of readable words bind only tracked ones). -/
structure DInvW (own : (A → V) → A → Owner C L) (cls : A → V → V) (ko : A → ClsOwner C) (U : A → Prop) (c : C)
    (hs : L → Prop) (Rp Hp : A → Prop) (P : Set A) (q : Prog A V L) (μ : A → V) (π : A → Option V) : Prop where
  run : ∀ ν, AdmW own cls ko U c hs μ π ν →
    ∃ κ, Diff own c hs μ κ ∧ AltRun own cls ko c hs Rp Hp P q ν κ
  pin : ∀ y u, π y = some u → y ∈ P
  pinPO : ∀ y u, π y = some u → PO c hs (own μ y) → ¬ U y → μ y = u
  pinCls : ∀ y u, π y = some u → (ko y = .gate ∨ ko y = .core c) → cls y u = cls y (μ y)
  rinv : RInv own c hs Rp Hp μ

variable {Rp Hp : A → Prop}

theorem DInvW.adm {P : Set A} {q : Prog A V L} {μ : A → V} {π : A → Option V}
    (I : DInvW own cls ko U c hs Rp Hp P q μ π) : AdmW own cls ko U c hs μ π (pick μ π) := by
  refine ⟨fun y hy hu => ?_, fun y u hu => ?_, fun y hy => ?_⟩ <;> unfold pick
  · cases hπ : π y with
    | none => rfl
    | some u => exact (I.pinPO y u hπ hy hu).symm
  · rw [hu]; rfl
  · cases hπ : π y with
    | none => rfl
    | some u => exact I.pinCls y u hπ hy

theorem DInvW.freach {P : Set A} {q : Prog A V L} {μ μ' : A → V} {π : A → Option V}
    (I : DInvW own cls ko U c hs Rp Hp P q μ π) (hR : FReach own cls ko c hs μ μ') :
    DInvW own cls ko U c hs Rp Hp P q μ' π := by
  obtain ⟨f1, f2, f3⟩ := freach_po hR
  refine ⟨fun ν hν => ?_, I.pin, fun y u hu hy hU => ?_, fun y u hu hy => ?_, I.rinv.freach hR⟩
  · obtain ⟨κ, hd, h⟩ := I.run ν ⟨fun y hy hU => by rw [hν.1 y ((f1 y hy).1 ▸ hy) hU, (f1 y hy).2],
      hν.2.1, fun y hy => by rw [hν.2.2 y hy, f3 y hy]⟩
    exact ⟨κ, hd.freach hR, h⟩
  · rw [(f1 y (f2 y hy)).2]; exact I.pinPO y u hu (f2 y hy) hU
  · rw [f3 y hy]; exact I.pinCls y u hu hy

/-- **A speculative or class read of `b` returning `v`**: pin `b` at `v`, which must be the real value if `b` is
readable and tracked, and of its class if `b` is class-tracked. -/
theorem DInvW.pinR {P : Set A} {μ : A → V} {π : A → Option V} {b : A} {k : V → Prog A V L} {q : Prog A V L}
    (v : V) (hq : ∀ ν κ, AltRun own cls ko c hs Rp Hp P q ν κ →
      b ∉ P ∧ AltRun own cls ko c hs Rp Hp (insert b P) (k (ν b)) ν κ)
    (hpo : PO c hs (own μ b) → ¬ U b → μ b = v)
    (hcl : (ko b = .gate ∨ ko b = .core c) → cls b v = cls b (μ b))
    (I : DInvW own cls ko U c hs Rp Hp P q μ π) :
    DInvW own cls ko U c hs Rp Hp (insert b P) (k v) μ (Function.update π b (some v)) := by
  have hπb : π b = none := by
    obtain ⟨κ, -, h⟩ := I.run _ I.adm
    cases h' : π b with
    | none => rfl
    | some u => exact absurd (I.pin b u h') (hq _ _ h).1
  have ext : ∀ y u, π y = some u → Function.update π b (some v) y = some u := by
    intro y u hu
    have hyb : y ≠ b := by rintro rfl; rw [hπb] at hu; cases hu
    rw [Function.update_of_ne hyb]; exact hu
  refine ⟨fun ν hν => ?_, fun y u hu => ?_, fun y u hu hy hU => ?_, fun y u hu hy => ?_, I.rinv⟩
  · obtain ⟨κ, hd, h⟩ := I.run ν ⟨hν.1, fun y u hu => hν.2.1 y u (ext y u hu), hν.2.2⟩
    have h := (hq ν κ h).2
    rw [hν.2.1 b v (by rw [Function.update_self])] at h
    exact ⟨κ, hd, h⟩
  all_goals by_cases hyb : y = b
  · subst hyb; exact Set.mem_insert _ _
  · rw [Function.update_of_ne hyb] at hu; exact Set.mem_insert_of_mem _ (I.pin y u hu)
  · subst hyb; rw [Function.update_self] at hu; rw [← Option.some.inj hu]; exact hpo hy hU
  · rw [Function.update_of_ne hyb] at hu; exact I.pinPO y u hu hy hU
  · subst hyb; rw [Function.update_self] at hu; rw [← Option.some.inj hu]; exact hcl hy
  · rw [Function.update_of_ne hyb] at hu; exact I.pinCls y u hu hy

/-- **`SafeW` from sequential runs** (`safe_of_runs` for `AdmW`): the run reading every weakly admissible memory
passes, its `rd` and written words tracked. -/
theorem safe_of_runsW (hL : MoveHeld own) (hRU : ∀ x, Rp x → ¬ U x) (hHU : ∀ x, Hp x → ¬ U x)
    (q : Prog A V L) :
    ∀ (P : Set A) (μ : A → V) (π : A → Option V), DInvW own cls ko U c hs Rp Hp P q μ π →
      SafeW own cls ko U c hs μ q := by
  induction q with
  | done => intros; exact .done
  | lock l k _ =>
    intro _ _ _ I; obtain ⟨κ, -, h⟩ := I.run _ I.adm; simp only [AltRun] at h
  | start k _ =>
    intro _ _ _ I; obtain ⟨κ, -, h⟩ := I.run _ I.adm; simp only [AltRun] at h
  | rd a k ih =>
    intro P μ π I
    have hRp : Rp a := by
      obtain ⟨κ, -, h⟩ := I.run _ I.adm; simp only [AltRun] at h; exact h.1
    refine .rd (fun μ' hR => (I.freach hR).rinv.2 a hRp) (fun μ' hR => ?_)
    have I' := I.freach hR
    refine ih (μ' a) P μ' π ⟨fun ν hν => ?_, I'.pin, I'.pinPO, I'.pinCls, I'.rinv⟩
    obtain ⟨κ, hd, h⟩ := I'.run ν hν
    simp only [AltRun] at h
    rw [hν.1 a (I'.rinv.2 a hRp) (hRU a hRp)] at h
    exact ⟨κ, hd, h.2⟩
  | rds b k ih =>
    intro P μ π I
    refine .rds fun μ' v hR hv => ih v _ _ _ ((I.freach hR).pinR v
      (fun ν κ h => by simp only [AltRun] at h; exact h) (fun hp hu => ?_) (fun hk => ?_))
    · rcases hv with rfl | ⟨h1, -⟩
      · rfl
      · exact (h1.elim (fun n => n hp) hu).elim
    · rcases hv with rfl | ⟨-, h2⟩
      · rfl
      · exact h2 hk
  | rdc b K k ih =>
    intro P μ π I
    obtain ⟨κ, -, h0⟩ := I.run _ I.adm
    simp only [AltRun] at h0
    refine .rdc h0.2.1 h0.2.2.1 fun μ' hR => ?_
    exact ih _ _ _ _ ((I.freach hR).pinR _
      (fun ν κ h => by simp only [AltRun] at h; exact ⟨h.1, h.2.2.2⟩) (fun _ _ => rfl) (fun _ => rfl))
  | wr a v k ih =>
    intro P μ π I
    have hHp : Hp a := by
      obtain ⟨κ, -, h⟩ := I.run _ I.adm; simp only [AltRun] at h; exact h.1
    have go : ∀ μ', FReach own cls ko c hs μ μ' →
        HeldV c hs (own μ' a) ∧ MoveV own c hs μ' (Function.update μ' a v) ∧
          (cls a v = cls a (μ' a) ∨ ko a = .core c ∨ ko a = .free) := by
      intro μ' hR
      have I' := I.freach hR
      obtain ⟨κ, hd, h0⟩ := I'.run _ I'.adm
      simp only [AltRun] at h0
      obtain ⟨-, ⟨hM, hcl⟩, _⟩ := h0
      have ha := I'.rinv.1 a hHp
      refine ⟨ha, moveV_transfer hL hd ha hM, ?_⟩
      rw [← hd.eq_of_po (Or.inl ha)]; exact hcl
    refine .wr (fun μ' hR => (go μ' hR).1) (fun μ' hR => (go μ' hR).2.1)
      (fun μ' hR => (go μ' hR).2.2) (fun μ' hR => ?_)
    have I' := I.freach hR
    obtain ⟨ha, hM, _⟩ := go μ' hR
    obtain ⟨w1, w2, w3, _⟩ := write_po hM
    have hpoa' : PO c hs (own (Function.update μ' a v) a) := Or.inl (w3 a ha)
    refine ih P (Function.update μ' a v) (Function.update π a none)
      ⟨fun ν'' hν => ?_, fun y u hu => ?_, fun y u hu hy hU => ?_, fun y u hu hy => ?_,
        I'.rinv.write hM⟩
    · -- the certificate memory before the write: `ν''` with `a` at its value before
      have hadm : AdmW own cls ko U c hs μ' π (Function.update ν'' a (μ' a)) := by
        refine ⟨fun y hy hU => ?_, fun y u hu => ?_, fun y hy => ?_⟩ <;> by_cases hya : y = a
        · subst hya; rw [Function.update_self]
        · rw [Function.update_of_ne hya, hν.1 y (w1 y hy) hU, Function.update_of_ne hya]
        · subst hya; rw [Function.update_self]; exact I'.pinPO y u hu (Or.inl ha) (hHU y hHp)
        · rw [Function.update_of_ne hya]; exact hν.2.1 y u (by rw [Function.update_of_ne hya]; exact hu)
        · subst hya; rw [Function.update_self]
        · rw [Function.update_of_ne hya, hν.2.2 y hy, Function.update_of_ne hya]
      obtain ⟨κ, hd, h⟩ := I'.run _ hadm
      simp only [AltRun] at h
      have hva : ν'' a = v := by rw [hν.1 a hpoa' (hHU a hHp), Function.update_self]
      have e : Function.update (Function.update ν'' a (μ' a)) a v = ν'' := by
        rw [Function.update_idem, ← hva, Function.update_eq_self]
      rw [e] at h; exact ⟨_, hd.write hM, h.2.2⟩
    all_goals by_cases hya : y = a
    · subst hya; rw [Function.update_self] at hu; cases hu
    · rw [Function.update_of_ne hya] at hu; exact I'.pin y u hu
    · subst hya; rw [Function.update_self] at hu; cases hu
    · rw [Function.update_of_ne hya] at hu
      rw [Function.update_of_ne hya]; exact I'.pinPO y u hu (w2 y hy) hU
    · subst hya; rw [Function.update_self] at hu; cases hu
    · rw [Function.update_of_ne hya] at hu
      rw [Function.update_of_ne hya]; exact I'.pinCls y u hu hy

/-! ## The invariant along weak executions -/

/-- Every local path in progress is in its glue, or in a body `SafeW` from the current memory with its locks. -/
def SInvW (U : A → Prop) (s : Cfg A V C L) : Prop :=
  ∀ d p0 q W, s.ph d = .loc p0 q W →
    Glue s.cls s.ko d q ∨ SafeW s.own s.cls s.ko U d (fun l => s.lk l = some d) s.mem q

theorem sinvW_noLoc {s : Cfg A V C L} (h : NoLoc s) : SInvW U s :=
  fun d p0 q W hd => absurd (by rw [hd]; trivial) (h d)

theorem allowed_of_sinvW {s : Cfg A V C L} (I : SInvW U s) (c : C) : Allowed s c := by
  unfold Allowed
  split
  next p0 a k W hph =>
    rcases I c _ _ _ hph with hg | hS
    · cases hg
    · cases hS with | rd h _ => exact (h _ (.refl _)).imp_left held_of_heldV
  next p0 a K k W hph =>
    rcases I c _ _ _ hph with hg | hS
    · cases hg with | rdc hko hK _ => exact ⟨hko, hK⟩
    · cases hS with | rdc hko hK _ => exact ⟨hko, hK⟩
  next p0 a v k W hph =>
    rcases I c _ _ _ hph with hg | hS
    · cases hg
    · cases hS with
      | wr h1 h2 h3 _ =>
        exact ⟨held_of_heldV (h1 _ (.refl _)), fun x hx => ⟨held_of_heldV (h2 _ (.refl _) x hx).1,
          held_of_heldV (h2 _ (.refl _) x hx).2⟩, h3 _ (.refl _)⟩
  next => trivial

/-- `SInvW` after a step of `c` that leaves the other cores' phases, the memory, the ghost maps and their locks as
they were, given `c`'s own path. -/
theorem SInvW.other {s s' : Cfg A V C L} (I : SInvW U s)
    (hph : ∀ d, d ≠ c → s'.ph d = s.ph d) (hm : s'.mem = s.mem) (ho : s'.own = s.own) (hcl : s'.cls = s.cls)
    (hk : s'.ko = s.ko) (hlk : ∀ d, d ≠ c → ∀ l, (s'.lk l = some d ↔ s.lk l = some d))
    (hc : ∀ p0 q W, s'.ph c = .loc p0 q W →
      Glue s'.cls s'.ko c q ∨ SafeW s'.own s'.cls s'.ko U c (fun l => s'.lk l = some c) s'.mem q) :
    SInvW U s' := by
  intro d p0 q W hd
  by_cases hdc : d = c
  · subst hdc; exact hc p0 q W hd
  · rw [hph d hdc] at hd
    have e : (fun l => s'.lk l = some d) = (fun l => s.lk l = some d) := funext fun l => propext (hlk d hdc l)
    rw [hm, ho, hcl, hk, e]; exact I d p0 q W hd

/-- What another core sees of an `Allowed` write: a `Foreign` one. -/
theorem foreign_of_wr {s : Cfg A V C L} {d : C} {p0 : Prog A V L} {a : A} {v : V} {k : Prog A V L} {W : Set A}
    (hc : s.ph c = .loc p0 (.wr a v k) W) (hal : Allowed s c) (hdc : d ≠ c) :
    Foreign s.own s.cls s.ko d (fun l => s.lk l = some d) s.mem a v := by
  simp only [Allowed, hc] at hal
  obtain ⟨hb, hmv, hcl⟩ := hal
  have hcd : c ≠ d := Ne.symm hdc
  refine ⟨not_PO_of_held hcd hb, fun x hx =>
    ⟨not_PO_of_held hcd (hmv x hx).1, not_PO_of_held hcd (hmv x hx).2⟩, ?_⟩
  rcases hcl with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨(by rw [h]; exact fun e => by cases e), (by rw [h]; exact fun e => hcd (ClsOwner.core.inj e))⟩
  · exact Or.inr ⟨(by rw [h]; exact fun e => by cases e), (by rw [h]; exact fun e => by cases e)⟩

/-- **`SInvW` is kept by a weak step** `StepR U`, given that a body it starts is `SafeW` (`hB`), armed programs are
pure glue (`hA`), and no local path runs under a closed gate (`hno`). -/
theorem sinv_stepRW {s s' : Cfg A V C L} (hno : s.gate = .closed → NoLoc s) (hA : ArmInv s)
    (hB : ∀ p0 k W, s.ph c = .loc p0 (.start k) W →
      SafeW s.own s.cls s.ko U c (fun l => s.lk l = some c) s.mem k) (I : SInvW U s)
    (hal : Allowed s c) (hst : StepR U s c s') : SInvW U s' := by
  have up : ∀ (X : Phase A V L) d, d ≠ c → Function.update s.ph c X d = s.ph d :=
    fun X d hd => Function.update_of_ne hd _ _
  have nl : ∀ {X : Phase A V L} {p0 q W}, ¬ X.IsLoc → Function.update s.ph c X c ≠ .loc p0 q W :=
    fun {X _ _ _} hX h => hX (by rw [← Function.update_self c X s.ph, h]; trivial)
  have self : ∀ {X : Phase A V L} {p0 q W}, Function.update s.ph c X c = .loc p0 q W → X = .loc p0 q W :=
    fun h => (Function.update_self c _ s.ph).symm.trans h
  cases hst with
  | rdsW v hc hp hk1 hk2 =>
    refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
    cases self h
    rcases I c _ _ _ hc with hg | hS
    · cases hg with | rds hk => exact Or.inl (hk v)
    · cases hS with
      | rds h =>
        refine Or.inr (h _ v (.refl _) (Or.inr ⟨hp.imp_left fun hn hP => hn ?_, fun hk => (hk.elim hk1 hk2).elim⟩))
        exact Or.imp_left held_of_heldV hP
  | rdsC v hc hp hk hcl =>
    refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
    cases self h
    rcases I c _ _ _ hc with hg | hS
    · cases hg with | rds hk => exact Or.inl (hk v)
    · cases hS with
      | rds h =>
        refine Or.inr (h _ v (.refl _) (Or.inr ⟨hp.imp_left fun hn hP => hn ?_, fun _ => hcl⟩))
        exact Or.imp_left held_of_heldV hP
  | step hst =>
    cases hst with
    | arm p hc => exact I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun _ _ _ h => absurd h (nl id)
    | back hc _ => exact I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun _ _ _ h => absurd h (nl id)
    | take p hc _ => exact I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun _ _ _ h => absurd h (nl id)
    | scan _ _ _ _ => exact I
    | drain _ _ _ => exact I
    | @enter p hc _ =>
      refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
      cases self h; exact Or.inl ((hA c _ hc).glue _ _ _)
    | @rd p1 a k W1 hc =>
      refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
      cases self h
      rcases I c _ _ _ hc with hg | hS
      · cases hg
      · cases hS with | rd _ h => exact Or.inr (h _ (.refl _))
    | @rds p1 a k W1 hc =>
      refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
      cases self h
      rcases I c _ _ _ hc with hg | hS
      · cases hg with | rds hk => exact Or.inl (hk _)
      · cases hS with | rds h => exact Or.inr (h _ _ (.refl _) (Or.inl rfl))
    | @rdc p1 a K k W1 hc =>
      refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
      cases self h
      rcases I c _ _ _ hc with hg | hS
      · cases hg with | rdc _ _ hk => exact Or.inl (hk _)
      · cases hS with | rdc _ _ h => exact Or.inr (h _ (.refl _))
    | @start p1 k W1 hc =>
      refine I.other (up _) rfl rfl rfl rfl (fun _ _ _ => Iff.rfl) fun p0 q W h => ?_
      cases self h; exact Or.inr (hB _ _ _ hc)
    | @lock p1 l k W1 b hc hb =>
      refine I.other (up _) rfl rfl rfl rfl (fun d hdc l' => ?_) fun p0 q W h => ?_
      · cases b with
        | false => exact Iff.rfl
        | true =>
          show Function.update s.lk l (some c) l' = some d ↔ s.lk l' = some d
          by_cases hl : l' = l
          · subst hl
            rw [Function.update_self, hb rfl]
            exact ⟨fun h => absurd (Option.some.inj h) (Ne.symm hdc), fun h => by cases h⟩
          · rw [Function.update_of_ne hl]
      · cases self h
        rcases I c _ _ _ hc with hg | hS
        · cases hg with | lock hk => exact Or.inl (hk b)
        · cases hS
    | @leave p1 W1 hc =>
      refine I.other (up _) rfl rfl rfl rfl (fun d hdc l' => ?_) fun _ _ _ h => absurd h (nl id)
      show (if s.lk l' = some c then none else s.lk l') = some d ↔ s.lk l' = some d
      by_cases hl : s.lk l' = some c
      · rw [if_pos hl, hl]
        exact ⟨fun h => (by cases h), fun h => absurd (Option.some.inj h) (Ne.symm hdc)⟩
      · rw [if_neg hl]
    | serial keep own' cls' ko' _ hg _ _ =>
      intro d p0 q W hd
      by_cases hdc : d = c
      · subst hdc; exact absurd hd (nl id)
      · have hd' : s.ph d = .loc p0 q W := (up _ d hdc).symm.trans hd
        exact absurd (by rw [hd']; trivial) (hno hg d)
    | @wr p1 a v k W1 hc =>
      intro d p0 q W hd
      by_cases hdc : d = c
      · subst hdc
        cases self hd
        rcases I d _ _ _ hc with hg | hS
        · cases hg
        · cases hS with | wr _ _ _ h => exact Or.inr (h _ (.refl _))
      · have hd' : s.ph d = .loc p0 q W := (up _ d hdc).symm.trans hd
        rcases I d p0 q W hd' with hg | hS
        · exact Or.inl hg
        · exact Or.inr (hS.foreign (foreign_of_wr hc hal hdc))

/-- **`SInvW` is kept by a hardware write**: to every in-progress local path it is `Foreign`. -/
theorem sinvW_hw {s : Cfg A V C L} (I : SInvW U s) {a : A} {x : V} {l : L} (h : HwWr s a x l) :
    SInvW U (hwCfg s a x) := by
  intro d p0 q W hd
  rcases I d p0 q W hd with hg | hS
  · exact Or.inl hg
  · refine Or.inr (hS.foreign ⟨?_, fun y hy => absurd (by rw [h.keep]) hy, ?_⟩)
    · rw [h.own]; rintro (hl | hl)
      · change s.lk l = some d at hl; rw [h.free] at hl; cases hl
      · cases hl
    · right; rw [h.ko]; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩

/-! ## Weak executions with hardware writes -/

/-- Executions of weak steps whose local-path accesses respect ownership, with hardware writes. -/
inductive XGReachR (s0 : Cfg A V C L) : Cfg A V C L → Prop
  | refl : XGReachR s0 s0
  | step {s s' : Cfg A V C L} {c : C} {U : A → Prop} :
      XGReachR s0 s → Allowed s c → StepR U s c s' → XGReachR s0 s'
  | hw {s : Cfg A V C L} {a : A} {x : V} {l : L} :
      XGReachR s0 s → HwWr s a x l → XGReachR s0 (hwCfg s a x)

theorem xgreachR_inv {s0 s : Cfg A V C L} (h0 : Init s0) (h : XGReachR s0 s) : ∃ H, InvH s0.mem s H := by
  induction h with
  | refl => exact ⟨_, inv_init h0⟩
  | step _ hal hs ih => obtain ⟨H, I⟩ := ih; exact I.stepR hal hs
  | hw _ hh ih => obtain ⟨H, I⟩ := ih; exact ⟨_, inv_hw I hh⟩

/-- `no_overlap` for weak executions with hardware writes. -/
theorem no_overlapXR {s0 s : Cfg A V C L} (h0 : Init s0) (h : XGReachR s0 s) : s.gate = .closed → NoLoc s :=
  (xgreachR_inv h0 h).elim fun _ I => I.clo

/-- **`serializable_quiescent` for weak executions with hardware writes**: with no local path in progress, memory
is the serial run of the completed entries (a speculative read returning any value, as in `Serial`). -/
theorem serializable_quiescentXR {s0 s : Cfg A V C L} (h0 : Init s0) (h : XGReachR s0 s) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem := by
  obtain ⟨H, I⟩ := xgreachR_inv h0 h
  have : s.mem = H := funext fun x => I.agree x (fun d q0 q W hd => absurd (by rw [hd]; trivial) (hq d))
  rw [this]; exact I.hist

end

end Fl4Proofs.P2.Serial
