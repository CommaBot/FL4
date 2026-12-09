/-
P4 x86_64 confidentiality **X-C1, `commitTime` in two runs** (A64 `ConfSchedSc` port). `commitTime` reads `curSc` and `consumedTime`, charges
the current context (`ScEx`, `ConfSchedScX`) and zeroes `consumedTime`. The two runs share `curSc` when it is readable
(`ReadsEquivX.curSc`), or it is silent in both; `consumedTime` is a shared input (`ReadsEquivX.consumedTime`). No premises.
-/
import Fl4Proofs.P4.ConfSchedRefillX
import Fl4Proofs.P4.ConfSchedOpsX
import Fl4Proofs.P4.ConfSchedRelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The monad leaves the state alone. -/
def Pres {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ

theorem Pres.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : Pres m) (hf : ∀ a, Pres (f a)) : Pres (m >>= f) :=
  fun σ x hx => by
    obtain ⟨y, hy, h⟩ := bind_mem hx
    exact (hf _ _ x h).trans (hm σ y hy)

theorem Pres.pure {α : Type} (a : α) : Pres (NonDet.pure a : SMonad DetExt α) := fun σ x hx => by
  have e : x = (a, σ) := hx
  rw [e]

theorem Pres.getsThe {α : Type} (f : State DetExt → Option α) : Pres (NonDet.getsThe f : SMonad DetExt α) := fun σ x hx => (getsThe_mem' hx).2

theorem scEx_getScActive (p : ObjRef) : ScEx p (getScActive p : SMonad DetExt Bool) :=
  ScEx.getsThe (fun sc => some (scActive sc)) (fun σ sc n hk => by
    unfold readScActive readSchedContext readObject
    simp [Bind.bind, ReaderT.bind, Option.bind, hk, Lookup.oreturn])

/-- The round-robin charge (`refillBudgetCheckRoundRobin` with the context pointer given). -/
def rrAt (p : ObjRef) (u : Time) : SMonad DetExt Unit := do
  updateRefillHd p fun refill => { refill with rAmount := refill.rAmount - u }
  updateRefillTl p fun refill => { refill with rAmount := refill.rAmount + u }

/-- `commitTime` without its final `consumedTime := 0`, the context pointer and the consumed time given. -/
def commitAt (csc isc : ObjRef) (u : Time) : SMonad DetExt Unit := do
  let active ← getScActive csc
  NonDet.when (active ∧ csc ≠ isc) (do
    NonDet.when (0 < u) (do
      let robin ← isRoundRobin csc
      if robin then rrAt csc u else refillBudgetCheckAt csc u)
    updateSchedContext csc fun sc => { sc with scConsumed := sc.scConsumed + u })

theorem scEx_commitAt (p isc : ObjRef) (u : Time) : ScEx p (commitAt p isc u) := by
  unfold commitAt rrAt isRoundRobin
  refine ScEx.bind (scEx_getScActive p) fun _ => ScEx.when ?_ _
  scx

theorem pres_getSC (p : ObjRef) : Pres (getSchedContext p : SMonad DetExt SchedContext) := by
  unfold getSchedContext
  refine Pres.bind (Pres.getsThe _) fun kobj => ?_
  cases kobj <;> first | exact Pres.pure _ | exact fun σ x hx => absurd (show x ∈ (∅ : Set (SchedContext × State DetExt)) from hx) (Set.notMem_empty _)

theorem pres_isRoundRobin (p : ObjRef) : Pres (isRoundRobin p : SMonad DetExt Bool) := by
  unfold isRoundRobin
  exact Pres.bind (pres_getSC p) fun _ => Pres.pure _

/-- **`commitTime` is `commitAt` and `consumedTime := 0`** (the reads of `curSc` and `consumedTime` happen before any write). -/
theorem commit_decomp {σ : State DetExt} {x : Unit × State DetExt} (hx : x ∈ ((commitTime : SMonad DetExt Unit) σ).1) :
    ∃ y ∈ ((commitAt σ.curSc σ.idleSc σ.consumedTime : SMonad DetExt Unit) σ).1, x.2 = { y.2 with consumedTime := 0 } := by
  unfold commitTime at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hs2 : y2.2 = σ := (getsThe_mem' (show y2 ∈ ((NonDet.getsThe (readScActive σ.curSc) : SMonad DetExt Bool) σ).1 from hy2)).2
  obtain ⟨z, hz, h2'⟩ := bind_mem h2
  have ez : z = (σ.idleSc, σ) := by
    have hz' := hz
    rw [hs2] at hz'
    exact hz'
  rw [ez] at h2'
  dsimp only at h2'
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2'
  have e3 : x = ((), { y3.2 with consumedTime := 0 }) := h3
  refine ⟨y3, ?_, by rw [e3]⟩
  unfold commitAt
  refine ⟨y2, hy2, ?_⟩
  rw [hs2]
  dsimp only
  rcases when_memS hy3 with ⟨hc, hb⟩ | ⟨hc, e⟩
  · unfold NonDet.when
    rw [if_pos hc]
    obtain ⟨c1, hc1, h5⟩ := bind_mem hb
    have ec1 : c1 = (σ.consumedTime, σ) := hc1
    rw [ec1] at h5
    dsimp only at h5
    obtain ⟨d, hd, h6⟩ := bind_mem h5
    refine ⟨d, ?_, h6⟩
    rcases when_memS hd with ⟨hc0, hi⟩ | ⟨hc0, e0⟩
    · rw [if_pos hc0]
      obtain ⟨r1, hr1, hi2⟩ := bind_mem hi
      have hr1s : r1.2 = σ := pres_isRoundRobin _ σ r1 hr1
      refine ⟨r1, hr1, ?_⟩
      rw [hr1s] at hi2 ⊢
      try dsimp only at hi2 ⊢
      by_cases hrr : r1.1 = true
      · rw [if_pos hrr] at hi2 ⊢
        obtain ⟨g, hg, hrr2⟩ := bind_mem hi2
        have eg : g = (σ.curSc, σ) := hg
        rw [eg] at hrr2
        exact hrr2
      · rw [if_neg hrr] at hi2 ⊢
        obtain ⟨g, hg, hrr2⟩ := bind_mem hi2
        have eg : g = (σ.curSc, σ) := hg
        rw [eg] at hrr2
        exact hrr2
    · rw [if_neg hc0, e0]
      rfl
  · unfold NonDet.when
    rw [if_neg hc]
    exact e


omit [HasIoAbs L] in
/-- `consumedTime` is not part of `StatesEquivForX`. -/
theorem StatesEquivForX.consumed {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (c c' : Time) :
    StatesEquivForX P Q R S T { s with consumedTime := c } { t with consumedTime := c' } :=
  { h with }

theorem SchedEqX.consumed {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (c : Time) :
    SchedEqX aag { s with consumedTime := c } { t with consumedTime := c } := fun c0 a0 =>
  { h c0 a0 with states := fun d hd => StatesEquivForX.consumed ((h c0 a0).states d hd) c c, consumedTime := rfl }

theorem AffectsEquivX.consumed {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (c : Time) :
    AffectsEquivX aag l { s with consumedTime := c } { t with consumedTime := c } :=
  fun hc => StatesEquivForX.consumed (h hc) c c

/-- A scheduling-context-local monad on a readable context, in two `SchedEqX` runs. -/
theorem ScEx.schedX {α : Type} (aag : PASX L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {s t : State DetExt}
    (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t) (hp : aag.canRead p) (hs : ∃ sc n, s.kheap p = some (.schedContext sc n))
    {x y : α × State DetExt} (hx : x ∈ (m s).1) (hy : y ∈ (m t).1) :
    ∃ o, x.1 = y.1 ∧ x.2 = updK s p o ∧ y.2 = updK t p o ∧ SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  have ht : t.kheap p = some (.schedContext sc n) := by
    have e : s.kheap p = t.kheap p := ((hS 0 .resumeCurThread).states _ hp).kheap p rfl
    rw [← e]; exact hk
  obtain ⟨a, ha, ex⟩ := hR.step s sc n hk x hx
  obtain ⟨b, hb, ey⟩ := hR.step t sc n ht y hy
  obtain ⟨e1, e2⟩ := hR.det _ _ _ _ _ ha hb
  refine ⟨_, e1, ex, by rw [ey, e2], ?_, ?_⟩
  · rw [ex, ey, ← e2]
    exact fun c a' => xcb_reads_write (hS c a') trivial trivial (fun _ => rfl)
  · rw [ex, ey, ← e2]
    exact xcb_affects_write hA trivial trivial (fun _ => rfl)

/-- A scheduling-context-local monad on a **silent** context is invisible to both equivalences. -/
theorem ScEx.silentX {α : Type} (aag : PASX L) (l : L) {p : ObjRef} {m : SMonad DetExt α} (h : ScEx p m) {σ : State DetExt}
    (hsil : SilentX aag l p) (hs : ∃ sc n, σ.kheap p = some (.schedContext sc n)) {x : α × State DetExt} (hx : x ∈ (m σ).1) :
    ∃ o, x.2 = updK σ p o ∧ SchedEqX aag σ x.2 ∧ AffectsEquivX aag l σ x.2 := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨sc, n, hk⟩ := hs
  obtain ⟨a, -, ex⟩ := hR.step σ sc n hk x hx
  refine ⟨_, ex, fun c a' => ?_, ?_⟩
  · have hk' : (setCAX σ c a').kheap p = some (.schedContext sc n) := hk
    have h1 := xcb_reads_write (ReadsEquivX.refl aag (setCAX σ c a')) (p := p) (ko := .schedContext sc n)
      (ko' := .schedContext a n) trivial trivial (fun h => absurd h hsil.1)
    rw [updK_same hk'] at h1
    rw [ex]
    exact h1
  · have h2 := xcb_affects_write (AffectsEquivX.refl aag l σ) (p := p) (ko := .schedContext sc n)
      (ko' := .schedContext a n) trivial trivial (fun h => absurd h hsil.2)
    rw [updK_same hk] at h2
    rw [ex]
    exact h2

/-- **`commitTime`** in two runs whose current context is the same readable one, or silent in both. -/
theorem commit_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (SilentX aag l s.curSc ∧ SilentX aag l t.curSc))
    (hsx : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)) (hst : ∃ sc n, t.kheap t.curSc = some (.schedContext sc n))
    {x y : Unit × State DetExt} (hx : x ∈ ((commitTime : SMonad DetExt Unit) s).1) (hy : y ∈ ((commitTime : SMonad DetExt Unit) t).1) :
    ∃ o o', x.2 = { updK s s.curSc o with consumedTime := 0 } ∧ y.2 = { updK t t.curSc o' with consumedTime := 0 } ∧
      SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨ys, hys, ex⟩ := commit_decomp hx
  obtain ⟨yt, hyt, ey⟩ := commit_decomp hy
  have hc : s.consumedTime = t.consumedTime := (hS 0 .resumeCurThread).consumedTime
  have hi : s.idleSc = t.idleSc := (hS 0 .resumeCurThread).idleSc
  have fin : ∀ {o o' : KernelObject}, ys.2 = updK s s.curSc o → yt.2 = updK t t.curSc o' → SchedEqX aag ys.2 yt.2 →
      AffectsEquivX aag l ys.2 yt.2 → ∃ o o', x.2 = { updK s s.curSc o with consumedTime := 0 } ∧
        y.2 = { updK t t.curSc o' with consumedTime := 0 } ∧ SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
    intro o o' h1 h2 h3 h4
    refine ⟨o, o', by rw [ex, h1], by rw [ey, h2], ?_, ?_⟩
    · rw [ex, ey]; exact h3.consumed 0
    · rw [ex, ey]; exact h4.consumed 0
  rcases hcl with ⟨hr, he⟩ | ⟨hs1, ht1⟩
  · have hyt' : yt ∈ ((commitAt s.curSc s.idleSc s.consumedTime : SMonad DetExt Unit) t).1 := by rw [he, hi, hc]; exact hyt
    obtain ⟨o, -, e1, e2, h3, h4⟩ := (scEx_commitAt s.curSc s.idleSc s.consumedTime).schedX aag l hS hA hr hsx hys hyt'
    exact fin (o := o) (o' := o) e1 (by rw [e2, he]) h3 h4
  · obtain ⟨o, e1, a1, b1⟩ := (scEx_commitAt s.curSc s.idleSc s.consumedTime).silentX aag l hs1 hsx hys
    obtain ⟨o', e2, a2, b2⟩ := (scEx_commitAt t.curSc t.idleSc t.consumedTime).silentX aag l ht1 hst hyt
    exact fin e1 e2 ((a1.symm.trans hS).trans a2) ((b1.symm.trans hA).trans b2)

end
end Fl4Proofs.P4
