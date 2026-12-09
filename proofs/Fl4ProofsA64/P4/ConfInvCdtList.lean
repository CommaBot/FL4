/-
P4 (DESIGN.md §9), confidentiality **C4, the CDT child lists at `Z = DetExt`** (l4v `cdt_list`): what two runs of a CDT-writing step do to `cdtListInternal`.

`capMove`/`capSwap`/`capInsert`/`createCap`/`emptySlot` rewrite the child lists of the slots they touch **and of those slots' CDT parents** (`moveL`, `swapL`,
`insL`, `createL`, `emptyL` in `ConfInvExtCdt`). Two runs agree on the observed slots when the slots involved (the two slots and the parents of both, in either run)
are **all** observed or **none** is (`Iso`): all in a label (`iso_of_label`, from `CdtParentSame` = `cdt_same_label` and the two slots sharing a label). In the first
case the `*_agree` lemmas apply, in the second the rewrite does not touch an observed slot (`*_ne`).

`ReadsEquiv.cdtLSet'` / `AffectsEquiv.cdtLSet'` put new lists into equivalent states.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvFinal2
import Fl4ProofsA64.P4.AcConf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- **Every CDT edge stays inside one label** (the global form of `cdt_same_label`): the invariant `CdtSame` / `CdtParentSame` are read off, and which
the CDT-rewriting steps (`emptySlot`, `capMove`, `capSwap`, `capInsert`, `createCap` with same-label slots) keep. -/
def CdtLab (aag : PASA L) (σ : State DetExt) : Prop := ∀ x p, σ.cdt x = some p → aag.objAbs p.1 = aag.objAbs x.1

theorem CdtLab.ofPas {aag : PASA L} {σ : State DetExt} (hp : PasRefined aag σ) (hn : PolicyWfNI aag) : CdtLab aag σ :=
  fun _ _ h => cdt_same_label hp hn h

theorem CdtLab.same {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) (slot : CslotPtr) : CdtSame aag σ slot :=
  fun x hx => (h x slot hx).symm

theorem CdtLab.parent {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) (slot : CslotPtr) : CdtParentSame aag σ slot :=
  fun p hp => h slot p hp

theorem CdtLab.emS {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) (slot : CslotPtr) : CdtLab aag (emS σ slot) := by
  intro x p hxp
  change emptyCdt σ.cdt slot x = some p at hxp
  by_cases hxs : x = slot
  · subst hxs; simp [emptyCdt, Function.update_self] at hxp
  · simp only [emptyCdt, Function.update_of_ne hxs] at hxp
    by_cases hc : σ.cdt x = some slot
    · rw [if_pos hc] at hxp
      rw [h slot p hxp, h x slot hc]
    · rw [if_neg hc] at hxp
      exact h x p hxp

theorem setCap_cdt {σ σ' : State DetExt} {c : Cap} {slot : CslotPtr} (h : ((), σ') ∈ ((setCap c slot : SMonad DetExt Unit) σ).1) :
    σ'.cdt = σ.cdt ∧ σ'.exst = σ.exst := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', -, -, e⟩ := setCap_mem h
  have := (Prod.mk.inj e).2
  subst this
  exact ⟨rfl, rfl⟩

theorem CdtParentSame.of_cdt {aag : PASA L} {σ σ' : State DetExt} {a : CslotPtr} (h : CdtParentSame aag σ a) (e : σ'.cdt = σ.cdt) :
    CdtParentSame aag σ' a := fun p hp => h p (by rw [← e]; exact hp)

/-- `getCap` at an observed slot: the same cap, the state unchanged. -/
theorem getCap_pair {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) {x y : Cap × State DetExt} (hx : x ∈ ((getCap slot : SMonad DetExt Cap) s).1)
    (hy : y ∈ ((getCap slot : SMonad DetExt Cap) t).1) : x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨c1, e1⟩ := getCap_memC hx
  obtain ⟨c2, e2⟩ := getCap_memC hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  rw [hcaps] at c1
  exact ⟨Option.some.inj (c1.symm.trans c2), e1, e2⟩

/-- The slots a CDT-list rewrite of `a`, `b` reads or writes: the two slots and the parents of both in either run. -/
def Near (s t : State DetExt) (a b x : CslotPtr) : Prop :=
  x = a ∨ x = b ∨ s.cdt a = some x ∨ s.cdt b = some x ∨ t.cdt a = some x ∨ t.cdt b = some x

/-- All of the slots in `Near` are observed, or none is. -/
def Iso (P : ObjRef → Prop) (s t : State DetExt) (a b : CslotPtr) : Prop :=
  (∀ x, Near s t a b x → P x.1) ∨ (∀ x, Near s t a b x → ¬ P x.1)

theorem iso_of_label {aag : PASA L} {Pl : L → Prop} {s t : State DetExt} {a b : CslotPtr} (hlab : aag.objAbs a.1 = aag.objAbs b.1)
    (hsa : CdtParentSame aag s a) (hsb : CdtParentSame aag s b) (hta : CdtParentSame aag t a) (htb : CdtParentSame aag t b) :
    Iso (fun o => Pl (aag.objAbs o)) s t a b := by
  have key : ∀ x, Near s t a b x → aag.objAbs x.1 = aag.objAbs a.1 := by
    intro x hx
    rcases hx with rfl | rfl | h | h | h | h
    · rfl
    · exact hlab.symm
    · exact hsa x h
    · rw [hsb x h, hlab]
    · exact hta x h
    · rw [htb x h, hlab]
  by_cases hp : Pl (aag.objAbs a.1)
  · exact Or.inl fun x hx => by show Pl (aag.objAbs x.1); rw [key x hx]; exact hp
  · exact Or.inr fun x hx => by show ¬ Pl (aag.objAbs x.1); rw [key x hx]; exact hp

theorem Near.not {s t : State DetExt} {a b x : CslotPtr} (h : ¬ Near s t a b x) :
    x ≠ a ∧ x ≠ b ∧ s.cdt a ≠ some x ∧ s.cdt b ≠ some x ∧ t.cdt a ≠ some x ∧ t.cdt b ≠ some x := by
  unfold Near at h
  push_neg at h
  exact h

/-! ### Rewrites away from the slots involved -/

theorem moveL_ne {src dest x : CslotPtr} {srcP destP : Option CslotPtr} (l : CdtList) (h1 : x ≠ src) (h2 : x ≠ dest)
    (h3 : srcP ≠ some x) (h4 : destP ≠ some x) : moveL src dest srcP destP l x = l x := by
  unfold moveL mv1 mv2
  cases srcP <;> cases destP <;> split_ifs <;>
    simp_all [Function.update_apply, eq_comm]

theorem swapL_ne {s1 s2 x : CslotPtr} {op1 op2 : Option CslotPtr} (l : CdtList) (h1 : x ≠ s1) (h2 : x ≠ s2)
    (h3 : op1 ≠ some x) (h4 : op2 ≠ some x) : swapL s1 s2 op1 op2 l x = l x := by
  have hp : ∀ o : Option CslotPtr, o ≠ some x → swp s1 s2 o ≠ some x := by
    intro o ho
    unfold swp
    split_ifs with e1 e2
    · intro e; exact h2 (Option.some.inj e).symm
    · intro e; exact h1 (Option.some.inj e).symm
    · exact ho
  have e1 := hp op1 h3
  have e2 := hp op2 h4
  unfold swapL swap2 swap1
  generalize swp s1 s2 op2 = A at e2 ⊢
  generalize swp s1 s2 op1 = B at e1 ⊢
  cases A <;> cases B <;> (try simp only [Function.update_apply]) <;> (try split_ifs) <;> simp_all [eq_comm]

theorem insL_ne {sp : Bool} {src dest x : CslotPtr} {srcP destP : Option CslotPtr} (l : CdtList) (h1 : x ≠ src) (h2 : x ≠ dest)
    (h3 : srcP ≠ some x) (h4 : destP ≠ some x) : insL sp src dest srcP destP l x = l x := by
  unfold insL ins2 mv1
  cases srcP <;> cases destP <;> split_ifs <;> simp_all [Function.update_apply, eq_comm]

theorem createL_ne {untyped dest x : CslotPtr} {destP : Option CslotPtr} (l : CdtList) (h1 : x ≠ untyped) (h4 : destP ≠ some x) :
    createL untyped dest destP l x = l x := by
  unfold createL mv1
  cases destP <;> simp_all [Function.update_apply, eq_comm]

/-! ### Two states, one rewrite -/

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem moveL_eq (h : StatesEquivFor P Q R S s t) {src dest : CslotPtr} (hI : Iso P s t src dest) :
    ∀ x : CslotPtr, P x.1 → moveL src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      moveL src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := by
  intro x hx
  rcases hI with hin | hout
  · have hs := hin src (Or.inl rfl)
    have hd := hin dest (Or.inr (Or.inl rfl))
    have e1 : s.cdt src = t.cdt src := h.cdt src hs
    have e2 : s.cdt dest = t.cdt dest := h.cdt dest hd
    rw [← e1, ← e2]
    exact moveL_agree (fun y hy => h.cdtList y hy) hs hd (fun p hp => hin p (Or.inr (Or.inr (Or.inl hp))))
      (fun p hp => hin p (Or.inr (Or.inr (Or.inr (Or.inl hp))))) x hx
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Near.not fun hn => hout x hn hx
    rw [moveL_ne _ a1 a2 a3 a4, moveL_ne _ a1 a2 a5 a6]
    exact h.cdtList x hx

theorem swapL_eq (h : StatesEquivFor P Q R S s t) {s1 s2 : CslotPtr} (hI : Iso P s t s1 s2) :
    ∀ x : CslotPtr, P x.1 → swapL s1 s2 (s.cdt s1) (s.cdt s2) s.exst.cdtListInternal x =
      swapL s1 s2 (t.cdt s1) (t.cdt s2) t.exst.cdtListInternal x := by
  intro x hx
  rcases hI with hin | hout
  · have h1 := hin s1 (Or.inl rfl)
    have h2 := hin s2 (Or.inr (Or.inl rfl))
    have e1 : s.cdt s1 = t.cdt s1 := h.cdt s1 h1
    have e2 : s.cdt s2 = t.cdt s2 := h.cdt s2 h2
    rw [← e1, ← e2]
    exact swapL_agree (fun y hy => h.cdtList y hy) h1 h2 (fun p hp => hin p (Or.inr (Or.inr (Or.inl hp))))
      (fun p hp => hin p (Or.inr (Or.inr (Or.inr (Or.inl hp))))) x hx
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Near.not fun hn => hout x hn hx
    rw [swapL_ne _ a1 a2 a3 a4, swapL_ne _ a1 a2 a5 a6]
    exact h.cdtList x hx

theorem insL_eq (h : StatesEquivFor P Q R S s t) {src dest : CslotPtr} (sp : Bool) (hI : Iso P s t src dest) :
    ∀ x : CslotPtr, P x.1 → insL sp src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      insL sp src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := by
  intro x hx
  rcases hI with hin | hout
  · have hs := hin src (Or.inl rfl)
    have hd := hin dest (Or.inr (Or.inl rfl))
    have e1 : s.cdt src = t.cdt src := h.cdt src hs
    have e2 : s.cdt dest = t.cdt dest := h.cdt dest hd
    rw [← e1, ← e2]
    exact insL_agree (fun y hy => h.cdtList y hy) hs (fun p hp => hin p (Or.inr (Or.inr (Or.inl hp))))
      (fun p hp => hin p (Or.inr (Or.inr (Or.inr (Or.inl hp))))) x hx
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Near.not fun hn => hout x hn hx
    rw [insL_ne _ a1 a2 a3 a4, insL_ne _ a1 a2 a5 a6]
    exact h.cdtList x hx

/-- `createCap`: the untyped slot is `a`, the new slot `b`. -/
theorem createL_eq (h : StatesEquivFor P Q R S s t) {u dest : CslotPtr} (hI : Iso P s t u dest) :
    ∀ x : CslotPtr, P x.1 → createL u dest (s.cdt dest) s.exst.cdtListInternal x =
      createL u dest (t.cdt dest) t.exst.cdtListInternal x := by
  intro x hx
  rcases hI with hin | hout
  · have hs := hin u (Or.inl rfl)
    have hd := hin dest (Or.inr (Or.inl rfl))
    have e2 : s.cdt dest = t.cdt dest := h.cdt dest hd
    rw [← e2]
    exact createL_agree (fun y hy => h.cdtList y hy) hs (fun p hp => hin p (Or.inr (Or.inr (Or.inr (Or.inl hp))))) x hx
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Near.not fun hn => hout x hn hx
    rw [createL_ne _ a1 a4, createL_ne _ a1 a6]
    exact h.cdtList x hx

end StatesEquivFor

/-! ### Putting new lists into equivalent states -/

theorem ReadsEquiv.cdtLSet' {aag : PASA L} {X Y : State DetExt} (h : ReadsEquiv aag X Y) (a b : CdtList)
    (hab : ∀ d, SubjectReads aag.policy aag.subject d → ∀ x : CslotPtr, aag.objAbs x.1 = d → a x = b x) :
    ReadsEquiv aag (cdtLSet X a) (cdtLSet Y b) :=
  { h with states := fun d hd => StatesEquivFor.cdtLSet (h.states d hd) a b (hab d hd) }

theorem AffectsEquiv.cdtLSet' {aag : PASA L} {l : L} {X Y : State DetExt} (h : AffectsEquiv aag l X Y) (a b : CdtList)
    (hab : aag.canAffectLabel l → ∀ x : CslotPtr, SubjectReads aag.policy l (aag.objAbs x.1) → a x = b x) :
    AffectsEquiv aag l (cdtLSet X a) (cdtLSet Y b) :=
  fun hc => StatesEquivFor.cdtLSet (h hc) a b (hab hc)

end

end Fl4ProofsA64.P4
