/-
P4 (DESIGN.md §9), confidentiality **C5, the system-call skeleton** (l4v `syscall_reads_respects`, `lookup_cap_reads_respects`).

`ERR aag l Pre m`: two runs of `m` from `ReadsEquiv`/`AffectsEquiv`-related states that both satisfy the **single-state** precondition `Pre` give the same result and related states.
`ERR.of_ndsim`: a read-only deterministic computation (`NdSimE`) respects the equivalence (the state is kept). `lookupCap_rr`: `lookupCap_sim` in this form.

`syscall_rr`: the three-phase `syscall mFault hFault mError hError mFinalise`. The two first phases are read-only (`NdSimE`: the same fault or the same decoded value in both runs, the state unchanged, so `Pre` still holds); the fault and error handlers
and the finaliser are `ERR`. The finaliser's precondition `Fin b` is derived from `Pre`, the phase-one result `a` and the phase-two result `b` of the one state (`hQ`): this is where the decoder's output facts plug in.

No premises beyond the stated arguments. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {Z : Type} [StateExt Z] [ExtView Z]

/-- Two runs from related states, both satisfying the single-state `Pre`, agree on the result and stay related. -/
def ERR (aag : PASA L) (l : L) (Pre : State Z → Prop) {ε α : Type} (m : NonDetE (State Z) ε α) : Prop :=
  ∀ s t : State Z, ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t →
    ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

theorem ndsim_unique {S α : Type} {m : NonDet S α} {s t : S} (h : NdSim m s t) {x y : α × S} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨-, hM, hM', hD, hD'⟩ := h
  have e := hD'.1 (hM x hx).2 hy
  exact ⟨by rw [← e], (hM x hx).1, (hM' y hy).1⟩

theorem ERR.of_ndsim {aag : PASA L} {l : L} {Pre : State Z → Prop} {ε α : Type} {m : NonDetE (State Z) ε α}
    (h : ∀ s t : State Z, ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t → NdSimE m s t) : ERR aag l Pre m := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨e, h1, h2⟩ := ndsim_unique (h s t hI hA hs ht) hx hy
  rw [h1, h2]
  exact ⟨e, hI, hA⟩

/-- **`lookupCap` respects the equivalence** for a thread of the subject. -/
theorem lookupCap_rr (aag : PASA L) (l : L) {Pre : State Z → Prop} (hP : ∀ s, Pre s → PasRefined aag s) {thread : ObjRef}
    (hown : aag.objAbs thread = aag.subject) (ref : CapRef) : ERR aag l Pre (lookupCap thread ref : LFMonad Z Cap) :=
  ERR.of_ndsim fun s _ hI hA hs _ => lookupCap_sim aag l (hP s hs) hI hA hown ref

theorem wp_no_error {α : Type} {m : SMonad Z α} {σ s1 : State Z} {e : Unit}
    (h : (Except.error e, s1) ∈ ((withoutPreemption m : PMonad Z α) σ).1) : False := by
  obtain ⟨a, s', -, h⟩ := liftE_mem h
  cases h

/-- A read-only phase `withoutPreemption (ExceptT.run m)` gives the same result in two related states, and keeps the state. -/
theorem phase_ok {ε' δ : Type} {m : NonDetE (State Z) ε' δ} {s t : State Z} (h : NdSimE m s t) {r r' : Except ε' δ} {s1 t1 : State Z}
    (h1 : (Except.ok r, s1) ∈ ((withoutPreemption (ExceptT.run m : SMonad Z (Except ε' δ))  : PMonad Z (Except ε' δ)) s).1)
    (g1 : (Except.ok r', t1) ∈ ((withoutPreemption (ExceptT.run m : SMonad Z (Except ε' δ)) : PMonad Z (Except ε' δ)) t).1) :
    r = r' ∧ s = s1 ∧ t = t1 ∧ (r, s) ∈ ((ExceptT.run m : SMonad Z (Except ε' δ)) s).1 := by
  obtain ⟨a, s', ha, e⟩ := liftE_mem h1
  obtain ⟨b, t', hb, e'⟩ := liftE_mem g1
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e1', e2'⟩ := Prod.mk.inj e'
  obtain ⟨hab, hs0, ht0⟩ := ndsim_unique h ha hb
  have hs' : s' = s := hs0
  have ht' : t' = t := ht0
  have hab : a = b := hab
  have ra : r = a := Except.ok.inj e1
  have rb : r' = b := Except.ok.inj e1'
  refine ⟨by rw [rb, ra]; exact hab, by rw [e2, hs'], by rw [e2', ht'], ?_⟩
  rw [ra]
  have e3 : (a, s) = (a, s') := by rw [hs']
  rw [e3]
  exact ha

/-- **`syscall` respects the equivalence** (the three-phase combinator; module docstring). -/
theorem syscall_rr {α β γ : Type} (aag : PASA L) (l : L) (Pre : State Z → Prop) (Fin : β → State Z → Prop)
    {mFault : FMonad Z α} {hFault : Fault → SMonad Z γ} {mError : α → SEMonad Z β} {hError : SyscallError → SMonad Z γ}
    {mFinalise : β → PMonad Z γ}
    (hF : ∀ s t : State Z, ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t → NdSimE mFault s t)
    (hE : ∀ (a : α) (s t : State Z), ReadsEquiv aag s t → AffectsEquiv aag l s t → Pre s → Pre t →
      (Except.ok a, s) ∈ (mFault s).1 → NdSimE (mError a) s t)
    (hFl : ∀ f, ERR aag l Pre (withoutPreemption (hFault f) : PMonad Z γ))
    (hEr : ∀ e, ERR aag l Pre (withoutPreemption (hError e) : PMonad Z γ))
    (hFin : ∀ b, ERR aag l (Fin b) (mFinalise b))
    (hQ : ∀ (a : α) (b : β) (s : State Z), Pre s → (Except.ok a, s) ∈ (mFault s).1 → (Except.ok b, s) ∈ (mError a s).1 → Fin b s) :
    ERR aag l Pre (syscall mFault hFault mError hError mFinalise : PMonad Z γ) := by
  intro s t hI hA hs ht x hx y hy
  unfold syscall at hx hy
  rcases bindE_mem hx with ⟨r, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (wp_no_error h1).elim
  rcases bindE_mem hy with ⟨r', t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (wp_no_error g1).elim
  obtain ⟨hr, rfl, rfl, hr0⟩ := phase_ok (hF s t hI hA hs ht) h1 g1
  subst hr
  cases r with
  | error f => exact hFl f s t hI hA hs ht x hx1 y hy1
  | ok a =>
    have hs2 : (Except.ok a, s) ∈ (mFault s).1 := hr0
    rcases bindE_mem hx1 with ⟨q, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (wp_no_error h2).elim
    rcases bindE_mem hy1 with ⟨q', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (wp_no_error g2).elim
    obtain ⟨hq, rfl, rfl, hq0⟩ := phase_ok (hE a s t hI hA hs ht hs2) h2 g2
    subst hq
    cases q with
    | error e => exact hEr e s t hI hA hs ht x hx2 y hy2
    | ok b => exact hFin b s t hI hA (hQ a b s hs hs2 hq0) (hQ a b t ht ((hF s t hI hA hs ht).2.1 _ hs2).2 ((hE a s t hI hA hs ht hs2).2.1 _ hq0).2) x hx2 y hy2

/-- `ERR` with a relation `Rl` between the two start states (a pair-relational fact the run keeps: the read-only phases do not change the states). -/
def ERRr (aag : PASA L) (l : L) (Rl : State Z → State Z → Prop) (Pre : State Z → Prop) {ε α : Type} (m : NonDetE (State Z) ε α) : Prop :=
  ∀ s t : State Z, ReadsEquiv aag s t → AffectsEquiv aag l s t → Rl s t → Pre s → Pre t →
    ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- **`syscall` respects the equivalence, with a pair relation `Rl` of the start states** (`syscall_rr` where the decode phase needs [S] facts about both states,
such as the domain schedule). -/
theorem syscall_rr_rel {α β γ : Type} (aag : PASA L) (l : L) (Rl : State Z → State Z → Prop) (Pre : State Z → Prop) (Fin : β → State Z → Prop)
    {mFault : FMonad Z α} {hFault : Fault → SMonad Z γ} {mError : α → SEMonad Z β} {hError : SyscallError → SMonad Z γ}
    {mFinalise : β → PMonad Z γ}
    (hF : ∀ s t : State Z, ReadsEquiv aag s t → AffectsEquiv aag l s t → Rl s t → Pre s → Pre t → NdSimE mFault s t)
    (hE : ∀ (a : α) (s t : State Z), ReadsEquiv aag s t → AffectsEquiv aag l s t → Rl s t → Pre s → Pre t →
      (Except.ok a, s) ∈ (mFault s).1 → NdSimE (mError a) s t)
    (hFl : ∀ f, ERRr aag l Rl (fun s => Pre s ∧ (Except.error f, s) ∈ (mFault s).1) (withoutPreemption (hFault f) : PMonad Z γ))
    (hEr : ∀ (a : α) (e : SyscallError), ERRr aag l Rl (fun s => Pre s ∧ (Except.ok a, s) ∈ (mFault s).1 ∧ (Except.error e, s) ∈ (mError a s).1)
      (withoutPreemption (hError e) : PMonad Z γ))
    (hFin : ∀ b, ERRr aag l Rl (Fin b) (mFinalise b))
    (hQ : ∀ (a : α) (b : β) (s : State Z), Pre s → (Except.ok a, s) ∈ (mFault s).1 → (Except.ok b, s) ∈ (mError a s).1 → Fin b s) :
    ERRr aag l Rl Pre (syscall mFault hFault mError hError mFinalise : PMonad Z γ) := by
  intro s t hI hA hR hs ht x hx y hy
  unfold syscall at hx hy
  rcases bindE_mem hx with ⟨r, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (wp_no_error h1).elim
  rcases bindE_mem hy with ⟨r', t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (wp_no_error g1).elim
  obtain ⟨hr, rfl, rfl, hr0⟩ := phase_ok (hF s t hI hA hR hs ht) h1 g1
  subst hr
  cases r with
  | error f => exact hFl f s t hI hA hR ⟨hs, hr0⟩ ⟨ht, ((hF s t hI hA hR hs ht).2.1 _ hr0).2⟩ x hx1 y hy1
  | ok a =>
    have hs2 : (Except.ok a, s) ∈ (mFault s).1 := hr0
    rcases bindE_mem hx1 with ⟨q, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (wp_no_error h2).elim
    rcases bindE_mem hy1 with ⟨q', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (wp_no_error g2).elim
    obtain ⟨hq, rfl, rfl, hq0⟩ := phase_ok (hE a s t hI hA hR hs ht hs2) h2 g2
    subst hq
    cases q with
    | error e => exact hEr a e s t hI hA hR ⟨hs, hs2, hq0⟩ ⟨ht, ((hF s t hI hA hR hs ht).2.1 _ hs2).2, ((hE a s t hI hA hR hs ht hs2).2.1 _ hq0).2⟩ x hx2 y hy2
    | ok b => exact hFin b s t hI hA hR (hQ a b s hs hs2 hq0) (hQ a b t ht ((hF s t hI hA hR hs ht).2.1 _ hs2).2 ((hE a s t hI hA hR hs ht hs2).2.1 _ hq0).2) x hx2 y hy2

end

end Fl4ProofsA64.P4
