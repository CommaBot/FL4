/-
P4 (DESIGN.md §9), x86_64 confidentiality **W11 S4 stage S1b: the lockstep framework** (`ConfEntryWitIrqX2`, over `ConfEntryWitIrqX1`).

`cewx2_R s t` says `t` is `s` with the idle TCB's register file and the machine's `machineStateRest` replaced (the two witness worlds, and every pair
of their runs, differ only so). `Rl P Q m` (any extension `Z`, in particular `Unit`: the Rust run's own outcomes) is the relational Hoare triple of one program `m` run from two `R`-related states: every pair of outcomes
has the same result, `R`-related states, and the state post-condition `Q`. It is closed under `pure`, `bind`, `gets`, `modify`, `assert`, `fail`,
`ite`, `when` and `whileLoop`, so a kernel function whose leaves are `Rl` is `Rl` by unfolding; no refill arithmetic is evaluated.
Named premises: none. No [J]/[W].
-/
import Fl4Proofs.P4.ConfEntryWitIrqX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- The kernel heap with the idle TCB's register file replaced. -/
def cewx2_arch (a : ArchTcb) (kh : KHeap) : KHeap :=
  match kh idT.bv with
  | some (.tcb tc) => Function.update kh idT.bv (some (.tcb { tc with tcbArch := a }))
  | _ => kh

/-- `s` with the idle register file `a` and the machine's `machineStateRest` `r`. -/
def cewx2_Ψ (a : ArchTcb) (r : MachineStateRest) (s : State Z) : State Z :=
  { s with kheap := cewx2_arch a s.kheap, machineState := { s.machineState with machineStateRest := r } }

/-- **The lockstep relation.** -/
def cewx2_R (s t : State Z) : Prop := ∃ a r, t = cewx2_Ψ a r s

/-- **The relational triple** (module docstring). -/
def Rl {α : Type} (P : State Z → Prop) (Q : α → State Z → Prop) (m : SMonad Z α) : Prop :=
  ∀ s t, cewx2_R s t → P s → ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ cewx2_R x.2 y.2 ∧ Q x.1 x.2

variable {α β : Type} {P : State Z → Prop} {Q : α → State Z → Prop} {Q' : β → State Z → Prop}

theorem Rl.pure (a : α) (hQ : ∀ s, P s → Q a s) : Rl P Q (NonDet.pure a : SMonad Z α) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨rfl, hR, hQ _ hP⟩

theorem Rl.bind {m : SMonad Z α} {f : α → SMonad Z β} (hm : Rl P Q m)
    (hf : ∀ a, Rl (Q a) Q' (f a)) : Rl P Q' (NonDet.bind m f) := by
  rintro s t hR hP x ⟨x1, hx1, hx⟩ y ⟨y1, hy1, hy⟩
  obtain ⟨e, hR1, hQ1⟩ := hm s t hR hP x1 hx1 y1 hy1
  exact hf x1.1 x1.2 y1.2 hR1 hQ1 x hx y (by rw [e]; exact hy)

theorem Rl.gets (f : State Z → α) (hf : ∀ s t, cewx2_R s t → f s = f t) (hQ : ∀ s, P s → Q (f s) s) :
    Rl P Q (NonDet.gets f : SMonad Z α) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨hf _ _ hR, hR, hQ _ hP⟩

theorem Rl.modify {Q : Unit → State Z → Prop} (g : State Z → State Z) (hg : ∀ s t, cewx2_R s t → cewx2_R (g s) (g t))
    (hQ : ∀ s, P s → Q () (g s)) : Rl P Q (NonDet.modify g : SMonad Z Unit) := by
  rintro s t hR hP x hx y hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨rfl, hg _ _ hR, hQ _ hP⟩

theorem Rl.assert {Q : Unit → State Z → Prop} (c : Prop) (hQ : ∀ s, P s → Q () s) :
    Rl P Q (NonDet.assert c : SMonad Z Unit) := by
  rintro s t hR hP x ⟨hc, rfl⟩ y ⟨-, rfl⟩
  exact ⟨rfl, hR, hQ _ hP⟩

theorem Rl.fail : Rl P Q (NonDet.fail : SMonad Z α) := by
  rintro s t hR hP x hx; exact hx.elim

theorem Rl.ite (c : Prop) [Decidable c] {a b : SMonad Z α} (ha : Rl P Q a) (hb : Rl P Q b) :
    Rl P Q (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem Rl.when (c : Prop) [Decidable c] {Q : Unit → State Z → Prop} {m : SMonad Z Unit} (hm : Rl P Q m)
    (hQ : ∀ s, P s → Q () s) : Rl P Q (NonDet.when c m) := by
  unfold NonDet.when
  exact Rl.ite c hm (Rl.pure () hQ)

theorem Rl.getsThe (f : State Z → Option α) (hf : ∀ s t, cewx2_R s t → f s = f t) (hQ : ∀ s a, P s → f s = some a → Q a s) :
    Rl P Q (NonDet.getsThe f : SMonad Z α) := by
  rintro s t hR hP x hx y hy
  have e := hf _ _ hR
  unfold NonDet.getsThe at hx hy
  cases h : f s with
  | none => rw [h] at hx; exact hx.elim
  | some a =>
    rw [h] at hx; rw [← e, h] at hy
    obtain rfl := Set.mem_singleton_iff.1 hx
    obtain rfl := Set.mem_singleton_iff.1 hy
    exact ⟨rfl, hR, hQ _ _ hP h⟩

theorem Rl.mono {m : SMonad Z α} (h : Rl P Q m) {P₀ : State Z → Prop} {Q₀ : α → State Z → Prop}
    (hP : ∀ s, P₀ s → P s) (hQ : ∀ a s, Q a s → Q₀ a s) : Rl P₀ Q₀ m :=
  fun s t hR hp x hx y hy => let ⟨e, h1, h2⟩ := h s t hR (hP s hp) x hx y hy; ⟨e, h1, hQ _ _ h2⟩

theorem Rl.whileLoop {C : α → State Z → Prop} {B : α → SMonad Z α} {Iv : α → State Z → Prop} {r : α}
    (hC : ∀ s t, cewx2_R s t → ∀ a, C a s ↔ C a t) (hB : ∀ a, Rl (fun s => Iv a s ∧ C a s) Iv (B a))
    (hI0 : ∀ s, P s → Iv r s) : Rl P (fun a s => Iv a s ∧ ¬ C a s) (NonDet.whileLoop C B r) := by
  have key : ∀ (s : State Z) (a : α) (x : α × State Z), NonDet.WhileResults C B a s x → ∀ t y,
      NonDet.WhileResults C B a t y → cewx2_R s t → Iv a s → x.1 = y.1 ∧ cewx2_R x.2 y.2 ∧ Iv x.1 x.2 ∧ ¬ C x.1 x.2 := by
    intro s a x hx
    induction hx with
    | done hc =>
      intro t y hy hR hI
      cases hy with
      | done hc' => exact ⟨rfl, hR, hI, hc⟩
      | step hc' _ _ => exact absurd ((hC _ _ hR _).2 hc') hc
    | @step r s r' s' x hc hb hw ih =>
      intro t y hy hR hI
      cases hy with
      | done hc' => exact absurd ((hC _ _ hR _).1 hc) hc'
      | @step r2 t r2' t' y' hc' hb' hw' =>
        obtain ⟨e, hR', hI'⟩ := hB _ _ _ hR ⟨hI, hc⟩ _ hb _ hb'
        have e' : r' = r2' := e
        subst e'
        exact ih _ _ hw' hR' hI'
  intro s t hR hPs x hx y hy
  exact key s r x hx t y hy hR (hI0 s hPs)


/-! ## Unconditional triples and the scheduling-context leaves

`Rlt m` is `Rl` with trivial pre- and post-conditions: the program is lockstep on every `R`-related pair. Every function built from the
scheduling-context accessors and the non-heap state is `Rlt` by unfolding (`rlt`); no invariant of the witness is used. -/

/-- The unconditional triple. -/
abbrev Rlt {α : Type} (m : SMonad Z α) : Prop := Rl (fun _ => True) (fun _ _ => True) m

theorem Rlt.pure' (a : α) : Rlt (Pure.pure a : SMonad Z α) := Rl.pure a (fun _ _ => trivial)

theorem Rlt.bind' {m : SMonad Z α} {f : α → SMonad Z β} (hm : Rlt m) (hf : ∀ a, Rlt (f a)) : Rlt (m >>= f) :=
  Rl.bind (Q := fun _ _ => True) hm hf

theorem Rlt.gets' (f : State Z → α) (hf : ∀ s t, cewx2_R s t → f s = f t) : Rlt (NonDet.gets f : SMonad Z α) :=
  Rl.gets f hf (fun _ _ => trivial)

theorem Rlt.getsThe' (f : State Z → Option α) (hf : ∀ s t, cewx2_R s t → f s = f t) : Rlt (NonDet.getsThe f : SMonad Z α) :=
  Rl.getsThe f hf (fun _ _ _ _ => trivial)

theorem Rlt.modify' (g : State Z → State Z) (hg : ∀ s t, cewx2_R s t → cewx2_R (g s) (g t)) :
    Rlt (NonDet.modify g : SMonad Z Unit) := Rl.modify g hg (fun _ _ => trivial)

theorem Rlt.assert' (c : Prop) : Rlt (NonDet.assert c : SMonad Z Unit) := Rl.assert c (fun _ _ => trivial)

theorem Rlt.fail' : Rlt (NonDet.fail : SMonad Z α) := Rl.fail

theorem Rlt.ite' (c : Prop) [Decidable c] {a b : SMonad Z α} (ha : Rlt a) (hb : Rlt b) : Rlt (if c then a else b) := Rl.ite c ha hb

theorem Rlt.when' (c : Prop) [Decidable c] {m : SMonad Z Unit} (hm : Rlt m) : Rlt (NonDet.when c m) :=
  Rl.when c hm (fun _ _ => trivial)

theorem Rlt.while' {C : α → State Z → Prop} {B : α → SMonad Z α} {r : α} (hC : ∀ s t, cewx2_R s t → ∀ a, C a s ↔ C a t)
    (hB : ∀ a, Rlt (B a)) : Rlt (NonDet.whileLoop C B r) :=
  Rl.mono (Rl.whileLoop (Iv := fun _ _ => True) hC (fun a => Rl.mono (hB a) (fun _ _ => trivial) (fun _ _ _ => trivial))
    (fun _ _ => trivial)) (fun _ h => h) (fun _ _ _ => trivial)

/-- An `R`-invariant reader. -/
def Rinv {α : Type} (m : RMonad Z α) : Prop := ∀ s t : State Z, cewx2_R s t → m s = m t

theorem Rinv.bind {m : RMonad Z α} {g : α → RMonad Z β} (hm : Rinv m) (hg : ∀ a, Rinv (g a)) : Rinv (m >>= g) := by
  intro s t hR
  show Option.bind (m s) (fun a => g a s) = Option.bind (m t) (fun a => g a t)
  rw [hm s t hR]
  exact congrArg (Option.bind (m t)) (funext fun a => hg a s t hR)

theorem Rinv.oreturn (a : α) : Rinv (Lookup.oreturn a : RMonad Z α) := fun _ _ _ => rfl
theorem Rinv.ofail : Rinv (Lookup.ofail : RMonad Z α) := fun _ _ _ => rfl
theorem Rinv.oassert (c : Prop) [Decidable c] : Rinv (Lookup.oassert c : RMonad Z Unit) := fun _ _ _ => by unfold Lookup.oassert; split <;> rfl
theorem Rinv.asks (f : State Z → α) (hf : ∀ s t, cewx2_R s t → f s = f t) : Rinv (Lookup.asks f : RMonad Z α) :=
  fun s t h => by show some (f s) = some (f t); rw [hf s t h]

theorem cewx2_arch_id {kh : KHeap} {a : ArchTcb} (h : ∀ tc, kh idT.bv ≠ some (.tcb tc)) : cewx2_arch a kh = kh := by
  unfold cewx2_arch
  cases hk : kh idT.bv with
  | none => rfl
  | some o => cases o <;> first | rfl | exact absurd hk (h _)

theorem cewx2_arch_tcb {kh : KHeap} {a : ArchTcb} {tc : Tcb} (h : kh idT.bv = some (.tcb tc)) :
    cewx2_arch a kh = Function.update kh idT.bv (some (.tcb { tc with tcbArch := a })) := by
  unfold cewx2_arch; rw [h]

theorem cewx2_kh_ntcb {s t : State Z} (h : cewx2_R s t) {p : ObjRef} (hp : ∀ tc, s.kheap p ≠ some (.tcb tc)) :
    t.kheap p = s.kheap p := by
  obtain ⟨a, r, rfl⟩ := h
  show cewx2_arch a s.kheap p = s.kheap p
  by_cases hT : ∃ tc, s.kheap idT.bv = some (.tcb tc)
  · obtain ⟨tc, h1⟩ := hT
    rw [cewx2_arch_tcb h1]
    by_cases e : p = idT.bv
    · subst e; exact absurd h1 (hp tc)
    · rw [Function.update_of_ne e]
  · rw [cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]

theorem cewx2_kh_tcb {s t : State Z} (h : cewx2_R s t) {p : ObjRef} {tc : Tcb} (hp : s.kheap p = some (.tcb tc)) :
    ∃ tc', t.kheap p = some (.tcb tc') ∧ { tc' with tcbArch := tc.tcbArch } = tc := by
  obtain ⟨a, r, rfl⟩ := h
  show ∃ tc', cewx2_arch a s.kheap p = _ ∧ _
  by_cases hT : ∃ tc0, s.kheap idT.bv = some (.tcb tc0)
  · obtain ⟨tc0, h1⟩ := hT
    rw [cewx2_arch_tcb h1]
    by_cases e : p = idT.bv
    · subst e
      rw [h1] at hp; cases hp
      exact ⟨{ tc with tcbArch := a }, by rw [Function.update_self], rfl⟩
    · exact ⟨tc, by rw [Function.update_of_ne e]; exact hp, rfl⟩
  · rw [cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]; exact ⟨tc, hp, rfl⟩

/-- Reading a scheduling context is the same in both worlds (the idle TCB is none). -/
theorem cewx2_readSc (p : ObjRef) : Rinv (readSchedContext p : RMonad Z SchedContext) := by
  intro s t h
  have key : ∀ o, s.kheap p = some o → t.kheap p = some o ∨ ∃ tc tc', o = .tcb tc ∧ t.kheap p = some (.tcb tc') := by
    intro o ho
    cases o with
    | tcb tc => obtain ⟨tc', h1, -⟩ := cewx2_kh_tcb h ho; exact Or.inr ⟨tc, tc', rfl, h1⟩
    | _ => left; rw [cewx2_kh_ntcb h (fun tc h' => by rw [ho] at h'; cases h')]; exact ho
  unfold readSchedContext readObject
  cases hs : s.kheap p with
  | none =>
    have : t.kheap p = none := by rw [cewx2_kh_ntcb h (fun tc h' => by rw [hs] at h'; cases h')]; exact hs
    simp [Bind.bind, ReaderT.bind, Lookup.ofail, this, hs]
  | some o =>
    rcases key o hs with ht | ⟨tc, tc', rfl, ht⟩
    · simp [Bind.bind, ReaderT.bind, hs, ht]
      all_goals (try (cases o <;> rfl))
    · simp [Bind.bind, ReaderT.bind, Lookup.ofail, hs, ht]


theorem cewx2_arch_upd {a : ArchTcb} {kh : KHeap} {p : ObjRef} {o : KernelObject} (ho : ∀ tc, o ≠ .tcb tc) :
    cewx2_arch a (Function.update kh p (some o)) = Function.update (cewx2_arch a kh) p (some o) := by
  by_cases hT : ∃ tc, kh idT.bv = some (.tcb tc)
  · obtain ⟨tc, h1⟩ := hT
    rw [cewx2_arch_tcb h1]
    by_cases e : p = idT.bv
    · subst e
      rw [cewx2_arch_id (a := a) (fun tc' h => ho tc' (by rw [Function.update_self] at h; exact Option.some.inj h)),
        Function.update_idem]
    · rw [cewx2_arch_tcb (tc := tc) (by rw [Function.update_of_ne (Ne.symm e)]; exact h1), Function.update_comm e]
  · by_cases e : p = idT.bv
    · subst e
      rw [cewx2_arch_id (fun tc h => ho tc (by rw [Function.update_self] at h; exact Option.some.inj h)),
        cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]
    · rw [cewx2_arch_id (fun tc h => hT ⟨tc, by rw [Function.update_of_ne (Ne.symm e)] at h; exact h⟩),
        cewx2_arch_id (fun tc h => hT ⟨tc, h⟩)]

/-- Writing a non-TCB object keeps the worlds in lockstep. -/
theorem cewx2_R_set {s t : State Z} (h : cewx2_R s t) {p : ObjRef} {o : KernelObject} (ho : ∀ tc, o ≠ .tcb tc) :
    cewx2_R { s with kheap := Function.update s.kheap p (some o) } { t with kheap := Function.update t.kheap p (some o) } := by
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨a, r, ?_⟩
  unfold cewx2_Ψ
  simp only [cewx2_arch_upd ho]

theorem cewx2_getSc_mem {s : State Z} {p : ObjRef} {x : SchedContext × State Z} (hx : x ∈ (getSchedContext p s).1) :
    ∃ n, s.kheap p = some (.schedContext x.1 n) ∧ x.2 = s := by
  unfold getSchedContext getObject NonDet.getsThe at hx
  obtain ⟨y, hy, hx⟩ := hx
  cases hk : s.kheap p with
  | none => simp [NonDet.assertOpt, NonDet.fail, readObject, hk] at hy
  | some o =>
    simp [NonDet.assertOpt, NonDet.pure, readObject, hk] at hy
    subst hy
    cases o with
    | schedContext sc n =>
      have : x = (sc, s) := by simpa [Pure.pure, NonDet.pure] using hx
      subst this; exact ⟨n, rfl, rfl⟩
    | _ => simp [NonDet.fail] at hx

theorem cewx2_updSc_mem {s : State Z} {p : ObjRef} {f : SchedContext → SchedContext} {x : Unit × State Z}
    (hx : x ∈ (updateSchedContext p f s).1) :
    ∃ sc n, s.kheap p = some (.schedContext sc n) ∧
      x.2 = { s with kheap := Function.update s.kheap p (some (.schedContext (f sc) n)) } := by
  unfold updateSchedContext getObject NonDet.getsThe at hx
  obtain ⟨y, hy, hx⟩ := hx
  cases hk : s.kheap p with
  | none => simp [NonDet.assertOpt, NonDet.fail, readObject, hk] at hy
  | some o =>
    simp [NonDet.assertOpt, NonDet.pure, readObject, hk] at hy
    subst hy
    cases o with
    | schedContext sc n =>
      refine ⟨sc, n, rfl, ?_⟩
      simp [setSchedContext, setObject, getObject, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, NonDet.assert, NonDet.get,
        NonDet.put, NonDet.bind, readObject, hk, aType] at hx
      rw [hx]
    | _ => simp [NonDet.fail] at hx

theorem Rlt.getSc (p : ObjRef) : Rlt (getSchedContext p : SMonad Z SchedContext) := by
  rintro s t hR - x hx y hy
  obtain ⟨n, hk, hx2⟩ := cewx2_getSc_mem hx
  obtain ⟨n', hk', hy2⟩ := cewx2_getSc_mem hy
  have e := cewx2_kh_ntcb hR (p := p) (fun tc h => by rw [hk] at h; cases h)
  rw [hk', hk] at e
  have e1 : y.1 = x.1 := (KernelObject.schedContext.inj (Option.some.inj e)).1
  exact ⟨e1.symm, by rw [hx2, hy2]; exact hR, trivial⟩

theorem Rlt.updSc (p : ObjRef) (f : SchedContext → SchedContext) : Rlt (updateSchedContext p f : SMonad Z Unit) := by
  rintro s t hR - x hx y hy
  obtain ⟨sc, n, hk, hx2⟩ := cewx2_updSc_mem hx
  obtain ⟨sc', n', hk', hy2⟩ := cewx2_updSc_mem hy
  have e := cewx2_kh_ntcb hR (p := p) (fun tc h => by rw [hk] at h; cases h)
  rw [hk', hk] at e
  obtain ⟨e1, e2⟩ := KernelObject.schedContext.inj (Option.some.inj e)
  subst e1; subst e2
  refine ⟨Subsingleton.elim _ _, ?_, trivial⟩
  rw [hx2, hy2]
  exact cewx2_R_set hR (fun tc h => by cases h)


theorem cewx2_threadGet_mem {s : State Z} {f : Tcb → α} {p : ObjRef} {x : α × State Z} (hx : x ∈ (threadGet f p s).1) :
    ∃ tc, s.kheap p = some (.tcb tc) ∧ x = (f tc, s) := by
  unfold threadGet at hx
  obtain ⟨y, hy, hx⟩ := hx
  cases hk : s.kheap p with
  | none => simp [NonDet.getsThe, NonDet.assertOpt, NonDet.fail, getTcb, readObject, hk] at hy
  | some o =>
    cases o with
    | tcb tc =>
      simp [NonDet.getsThe, NonDet.assertOpt, NonDet.pure, getTcb, readObject, hk] at hy
      subst hy
      have : x = (f tc, s) := by simpa [Pure.pure, NonDet.pure] using hx
      exact ⟨tc, rfl, this⟩
    | _ => simp [NonDet.getsThe, NonDet.assertOpt, NonDet.fail, getTcb, readObject, hk] at hy

/-- A thread read of a register-independent field. -/
theorem Rlt.threadGet (f : Tcb → α) (hf : ∀ tc a, f { tc with tcbArch := a } = f tc) (p : ObjRef) :
    Rlt (threadGet f p : SMonad Z α) := by
  rintro s t hR - x hx y hy
  obtain ⟨tc, hk, hx2⟩ := cewx2_threadGet_mem hx
  obtain ⟨tc', hk', hy2⟩ := cewx2_threadGet_mem hy
  obtain ⟨tc'', ht, he⟩ := cewx2_kh_tcb hR hk
  rw [hk'] at ht
  have e := KernelObject.tcb.inj (Option.some.inj ht)
  subst e hx2 hy2
  refine ⟨?_, hR, trivial⟩
  show f tc = f tc'
  rw [← he]; exact hf tc' _

theorem Rlt.maybeM {f : α → SMonad Z Unit} (hf : ∀ a, Rlt (f a)) (o : Option α) : Rlt (NonDet.maybeM f o) := by
  cases o with
  | none => exact Rlt.pure' ()
  | some a => exact hf a

theorem cewx2_dmo_mem {s : State Z} {mop : MachineMonad α} {x : α × State Z} (hx : x ∈ (doMachineOp mop s).1) :
    ∃ ms', (x.1, ms') ∈ (mop s.machineState).1 ∧ x.2 = { s with machineState := ms' } := by
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain ⟨⟨⟨r, ms'⟩, s2⟩, hy2, hx⟩ := hx
  obtain ⟨hm, rfl⟩ := hy2
  obtain ⟨y3, hy3, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hy3
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨ms', hm, rfl⟩

/-- A machine operation that changes only `machineStateRest` (and returns `()`). -/
theorem Rlt.dmoRest (mop : MachineMonad Unit)
    (h : ∀ ms (x : Unit × MachineState), x ∈ (mop ms).1 → ∃ r, x.2 = { ms with machineStateRest := r }) :
    Rlt (doMachineOp mop : SMonad Z Unit) := by
  rintro s t hR - x hx y hy
  obtain ⟨ms1, hm1, hx2⟩ := cewx2_dmo_mem hx
  obtain ⟨ms2, hm2, hy2⟩ := cewx2_dmo_mem hy
  obtain ⟨a, r, rfl⟩ := hR
  obtain ⟨r1, e1⟩ := h _ _ hm1
  obtain ⟨r2, e2⟩ := h _ _ hm2
  refine ⟨Subsingleton.elim _ _, ⟨a, r2, ?_⟩, trivial⟩
  rw [hy2, hx2]
  simp only [] at e1 e2
  subst e1 e2
  simp [cewx2_Ψ]


/-- A machine operation whose outcomes from `R`-related machine states agree on the result and differ only in `machineStateRest`. -/
theorem Rlt.dmo (mop : MachineMonad α)
    (h : ∀ (ms : MachineState) r, ∀ x ∈ (mop ms).1, ∀ y ∈ (mop { ms with machineStateRest := r }).1,
      x.1 = y.1 ∧ ∃ r', y.2 = { x.2 with machineStateRest := r' }) :
    Rlt (doMachineOp mop : SMonad Z α) := by
  rintro s t hR - x hx y hy
  obtain ⟨ms1, hm1, hx2⟩ := cewx2_dmo_mem hx
  obtain ⟨ms2, hm2, hy2⟩ := cewx2_dmo_mem hy
  obtain ⟨a, r, rfl⟩ := hR
  have hm2' : (y.1, ms2) ∈ (mop { s.machineState with machineStateRest := r }).1 := hm2
  obtain ⟨e, r', e'⟩ := h s.machineState r _ hm1 _ hm2'
  simp only [] at e e'
  refine ⟨e, ⟨a, r', ?_⟩, trivial⟩
  rw [hy2, hx2]
  subst e'
  simp [cewx2_Ψ]

/-! ## Leaf rules and the `rlt` / `rinv` tactics -/

theorem Rlt.getsThe_r (m : RMonad Z α) (h : Rinv m) : Rlt (NonDet.getsThe m : SMonad Z α) := Rlt.getsThe' m h

theorem Rlt.gets_f (f : State Z → α) (hf : ∀ a r (s : State Z), f (cewx2_Ψ a r s) = f s) : Rlt (NonDet.gets f : SMonad Z α) :=
  Rlt.gets' f (fun s t ⟨a, r, h⟩ => by subst h; exact (hf a r s).symm)

theorem Rlt.modify_f (g : State Z → State Z) (hg : ∀ a r (s : State Z), g (cewx2_Ψ a r s) = cewx2_Ψ a r (g s)) :
    Rlt (NonDet.modify g : SMonad Z Unit) :=
  Rlt.modify' g (fun s t ⟨a, r, h⟩ => by subst h; exact ⟨a, r, hg a r s⟩)

theorem Rlt.while_r {α : Type} (rd : α → State Z → Option Bool) (hr : ∀ a, Rinv (rd a)) {B : α → SMonad Z α}
    (hB : ∀ a, Rlt (B a)) (r : α) : Rlt (NonDet.whileLoop (fun a s => the (rd a s) = true) B r) :=
  Rlt.while' (fun s t hR a => by rw [hr a s t hR]) hB

theorem Rinv.asks_f (f : State Z → α) (hf : ∀ a r (s : State Z), f (cewx2_Ψ a r s) = f s) : Rinv (Lookup.asks f : RMonad Z α) :=
  Rinv.asks f (fun s t ⟨a, r, h⟩ => by subst h; exact (hf a r s).symm)

syntax "rinv_leaf" : tactic
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_readSc _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact Rinv.oreturn _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact Rinv.ofail)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact Rinv.oassert _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact Rinv.asks_f _ (fun _ _ _ => rfl))
/-- Prove `Rinv m` for a reader built from the leaves. -/
macro "rinv" : tactic => `(tactic| repeat' (first | rinv_leaf | refine Rinv.bind ?_ ?_ | intro _))

theorem cewx2_Rinv_head (p : ObjRef) : Rinv (readRefillHead p : RMonad Z Refill) := by unfold readRefillHead; rinv
theorem cewx2_Rinv_tail (p : ObjRef) : Rinv (readRefillTail p : RMonad Z Refill) := by unfold readRefillTail; rinv
theorem cewx2_Rinv_active (p : ObjRef) : Rinv (readScActive p : RMonad Z Bool) := by unfold readScActive; rinv
theorem cewx2_Rinv_suff (p : ObjRef) (u : Ticks) : Rinv (readScRefillSufficient p u : RMonad Z Bool) := by
  unfold readScRefillSufficient; refine Rinv.bind (cewx2_Rinv_head p) fun _ => ?_; rinv
theorem cewx2_Rinv_ready (p : ObjRef) : Rinv (readScRefillReady p : RMonad Z Bool) := by
  unfold readScRefillReady; refine Rinv.bind (cewx2_Rinv_head p) fun _ => ?_; rinv
theorem cewx2_Rinv_cap (p : ObjRef) (u : Ticks) : Rinv (readScRefillCapacity p u : RMonad Z Ticks) := by
  unfold readScRefillCapacity; refine Rinv.bind (cewx2_Rinv_head p) fun _ => ?_; rinv
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_head _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_tail _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_active _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_suff _ _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_ready _)
macro_rules | `(tactic| rinv_leaf) => `(tactic| exact cewx2_Rinv_cap _ _)

syntax "rlt_leaf" : tactic
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.getSc _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.updSc _ _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.gets_f _ (fun _ _ _ => rfl))
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.modify_f _ (fun _ _ _ => rfl))
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.assert' _)
macro_rules | `(tactic| rlt_leaf) => `(tactic| exact Rlt.fail')
macro_rules | `(tactic| rlt_leaf) => `(tactic| (refine Rlt.getsThe_r _ ?_; rinv; done))
/-- Prove `Rlt m` for a program built from the leaves (unfold the definitions first). -/
macro "rlt" : tactic => `(tactic| repeat' (first | rlt_leaf | refine Rlt.bind' ?_ ?_ | refine Rlt.ite' _ ?_ ?_ | refine Rlt.when' _ ?_ | exact Rlt.pure' _ | intro _))

end

end

end Fl4Proofs.P4
