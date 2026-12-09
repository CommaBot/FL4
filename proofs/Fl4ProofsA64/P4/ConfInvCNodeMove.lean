/-
P4 (DESIGN.md §9), confidentiality **C4, `capMove` and `capSwap`** (l4v `cap_move_reads_respects`, `cap_swap_reads_respects`), the leaves of `invoke_cnode`'s move / rotate / swap.

Both run on `State DetExt` (`doExtendedOp` rewrites the CDT child lists, `ConfInvCdtList`): they write two slot objects (`setCap`), then rewire the CDT and the original flags with a function of the
**whole** CDT (children of a moved slot now point to the new one). Two runs agree on the observed slots: every value of the new CDT / flags at an observed slot depends on
the old values at that slot and at the two slots involved, and the two slots lie in **one label** (`hlab`), so the one is observed iff the other is
(`StatesEquivFor.mvSt`, `.swSt`). `capMove_rr` / `capSwap_rr`: for two slots of the same, readable label, the two runs end in `ReadsEquiv` / `AffectsEquiv` states.
Cross-label moves are not covered (a declared limit: `PolicyWfNI.control_same` makes them unavailable in C4).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.AcCsMon

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-! ### The CDT and flag rewrites -/

/-- The CDT after `cap_move src dest`: `dest` gets `src`'s parent, `src` none, the children of `src` now point to `dest`. -/
def cdtMv (cdt : CslotPtr → Option CslotPtr) (src dest : CslotPtr) : CslotPtr → Option CslotPtr := fun r =>
  if Function.update (Function.update cdt dest (cdt src)) src none r = some src then some dest
  else Function.update (Function.update cdt dest (cdt src)) src none r

def origMv (o : CslotPtr → Bool) (src dest : CslotPtr) : CslotPtr → Bool :=
  Function.update (Function.update o dest (o src)) src false

/-- The CDT after `cap_swap slot1 slot2`. -/
def cdtSw (cdt : CslotPtr → Option CslotPtr) (s1 s2 : CslotPtr) : CslotPtr → Option CslotPtr :=
  let cdt' := fun n => if cdt n = some s1 then some s2 else if cdt n = some s2 then some s1 else cdt n
  Function.update (Function.update cdt' s1 (cdt' s2)) s2 (cdt' s1)

def origSw (o : CslotPtr → Bool) (s1 s2 : CslotPtr) : CslotPtr → Bool :=
  Function.update (Function.update o s1 (o s2)) s2 (o s1)

theorem cdtSw_congr (c d : CslotPtr → Option CslotPtr) (s1 s2 x : CslotPtr) (hx : c x = d x) (h1 : x = s1 → c s2 = d s2)
    (h2 : x = s2 → c s1 = d s1) : cdtSw c s1 s2 x = cdtSw d s1 s2 x := by
  unfold cdtSw
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem origSw_congr (c d : CslotPtr → Bool) (s1 s2 x : CslotPtr) (hx : c x = d x) (h1 : x = s1 → c s2 = d s2)
    (h2 : x = s2 → c s1 = d s1) : origSw c s1 s2 x = origSw d s1 s2 x := by
  unfold origSw
  simp only [Function.update_apply]
  split_ifs <;> simp_all

variable {Z : Type} [ExtView Z]

def mvS (σ : State Z) (src dest : CslotPtr) : State Z :=
  { σ with cdt := cdtMv σ.cdt src dest, isOriginalCap := origMv σ.isOriginalCap src dest }

def swS (σ : State Z) (s1 s2 : CslotPtr) : State Z :=
  { σ with cdt := cdtSw σ.cdt s1 s2, isOriginalCap := origSw σ.isOriginalCap s1 s2 }

/-- The state after `capMove`'s CDT rewrite, child-list rewrite (`capMoveExt`) and flag updates. -/
def mvSD (σ : State DetExt) (src dest : CslotPtr) : State DetExt :=
  cdtLSet (mvS σ src dest) (moveL src dest (σ.cdt src) (σ.cdt dest) σ.exst.cdtListInternal)

def swSD (σ : State DetExt) (s1 s2 : CslotPtr) : State DetExt :=
  cdtLSet (swS σ s1 s2) (swapL s1 s2 (σ.cdt s1) (σ.cdt s2) σ.exst.cdtListInternal)

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State Z}

theorem mvSt (h : StatesEquivFor P Q R S s t) {src dest : CslotPtr} (hP : P src.1 ↔ P dest.1) :
    StatesEquivFor P Q R S (mvS s src dest) (mvS t src dest) where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => by
    show cdtMv s.cdt src dest x = cdtMv t.cdt src dest x
    by_cases hxs : x = src
    · subst hxs; simp [cdtMv, Function.update_self]
    · by_cases hxd : x = dest
      · subst hxd
        have e2 := h.cdt src (hP.mpr hx)
        simp [cdtMv, Function.update_self, Function.update_of_ne hxs, e2]
      · have e1 := h.cdt x hx
        simp [cdtMv, Function.update_of_ne hxs, Function.update_of_ne hxd, e1]
  cdtList := h.cdtList
  isOriginal := fun x hx => by
    show origMv s.isOriginalCap src dest x = origMv t.isOriginalCap src dest x
    by_cases hxs : x = src
    · subst hxs; simp [origMv, Function.update_self]
    · by_cases hxd : x = dest
      · subst hxd
        have e2 := h.isOriginal src (hP.mpr hx)
        simp [origMv, Function.update_self, Function.update_of_ne hxs, e2]
      · have e1 := h.isOriginal x hx
        simp [origMv, Function.update_of_ne hxs, Function.update_of_ne hxd, e1]
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem swSt (h : StatesEquivFor P Q R S s t) {s1 s2 : CslotPtr} (hP : P s1.1 ↔ P s2.1) :
    StatesEquivFor P Q R S (swS s s1 s2) (swS t s1 s2) where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => cdtSw_congr _ _ _ _ _ (h.cdt x hx) (fun e => h.cdt s2 (hP.mp (e ▸ hx))) (fun e => h.cdt s1 (hP.mpr (e ▸ hx)))
  cdtList := h.cdtList
  isOriginal := fun x hx => origSw_congr _ _ _ _ _ (h.isOriginal x hx) (fun e => h.isOriginal s2 (hP.mp (e ▸ hx)))
    (fun e => h.isOriginal s1 (hP.mpr (e ▸ hx)))
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.mvSt {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {src dest : CslotPtr}
    (hlab : aag.objAbs src.1 = aag.objAbs dest.1) : ReadsEquiv aag (mvS s src dest) (mvS t src dest) :=
  { h with states := fun d hd => StatesEquivFor.mvSt (h.states d hd) (by show aag.objAbs src.1 = d ↔ aag.objAbs dest.1 = d; rw [hlab]) }

theorem AffectsEquiv.mvSt {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {src dest : CslotPtr}
    (hlab : aag.objAbs src.1 = aag.objAbs dest.1) : AffectsEquiv aag l (mvS s src dest) (mvS t src dest) :=
  fun hc => StatesEquivFor.mvSt (h hc) (by show SubjectReads aag.policy l (aag.objAbs src.1) ↔ SubjectReads aag.policy l (aag.objAbs dest.1); rw [hlab])

theorem ReadsEquiv.swSt {aag : PASA L} {s t : State Z} (h : ReadsEquiv aag s t) {s1 s2 : CslotPtr}
    (hlab : aag.objAbs s1.1 = aag.objAbs s2.1) : ReadsEquiv aag (swS s s1 s2) (swS t s1 s2) :=
  { h with states := fun d hd => StatesEquivFor.swSt (h.states d hd) (by show aag.objAbs s1.1 = d ↔ aag.objAbs s2.1 = d; rw [hlab]) }

theorem AffectsEquiv.swSt {aag : PASA L} {l : L} {s t : State Z} (h : AffectsEquiv aag l s t) {s1 s2 : CslotPtr}
    (hlab : aag.objAbs s1.1 = aag.objAbs s2.1) : AffectsEquiv aag l (swS s s1 s2) (swS t s1 s2) :=
  fun hc => StatesEquivFor.swSt (h hc) (by show SubjectReads aag.policy l (aag.objAbs s1.1) ↔ SubjectReads aag.policy l (aag.objAbs s2.1); rw [hlab])

/-! ### The CDT stays labelled -/

theorem CdtLab.mvS {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) {src dest : CslotPtr} (hl : aag.objAbs src.1 = aag.objAbs dest.1) :
    CdtLab aag (mvSD σ src dest) := by
  intro x p hxp
  change cdtMv σ.cdt src dest x = some p at hxp
  unfold cdtMv at hxp
  by_cases hxs : x = src
  · subst hxs; simp [Function.update_self] at hxp
  · by_cases hxd : x = dest
    · subst hxd
      simp only [Function.update_self, Function.update_of_ne hxs] at hxp
      split_ifs at hxp with hc
      · cases hxp; rfl
      · rw [h _ p hxp, hl]
    · simp only [Function.update_of_ne hxs, Function.update_of_ne hxd] at hxp
      split_ifs at hxp with hc
      · cases hxp; rw [← hl]; exact h x src hc
      · exact h x p hxp

theorem CdtLab.swS {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) {s1 s2 : CslotPtr} (hl : aag.objAbs s1.1 = aag.objAbs s2.1) :
    CdtLab aag (swSD σ s1 s2) := by
  have key : ∀ n q, (if σ.cdt n = some s1 then some s2 else if σ.cdt n = some s2 then some s1 else σ.cdt n) = some q →
      aag.objAbs q.1 = aag.objAbs n.1 := by
    intro n q hq
    split_ifs at hq with a b
    · cases hq; rw [← hl]; exact h n s1 a
    · cases hq; rw [hl]; exact h n s2 b
    · exact h n q hq
  intro x p hxp
  change cdtSw σ.cdt s1 s2 x = some p at hxp
  unfold cdtSw at hxp
  by_cases e2 : x = s2
  · subst e2
    simp only [Function.update_self] at hxp
    rw [key _ _ hxp, hl]
  · by_cases e1 : x = s1
    · subst e1
      simp only [Function.update_of_ne e2, Function.update_self] at hxp
      rw [key _ _ hxp, ← hl]
    · simp only [Function.update_of_ne e2, Function.update_of_ne e1] at hxp
      exact key _ _ hxp

/-! ### One run -/

theorem capMove_decomp {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) σ).1) :
    ∃ s1 s2, ((), s1) ∈ ((setCap newCap dest : SMonad DetExt Unit) σ).1 ∧ ((), s2) ∈ ((setCap .nullCap src : SMonad DetExt Unit) s1).1 ∧
      x.2 = mvSD s2 src dest := by
  unfold capMove at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s2.cdt src, s2) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := (show y4 = (s2.cdt dest, s2) from hy4)
  subst e4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 := (show y5 = (s2.cdt, s2) from hy5)
  subst e5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := pure_mem hy7
  subst e7
  obtain ⟨⟨u8, s8⟩, hy8, h8⟩ := bind_mem h7
  have e8 := setCdt_mem hy8
  obtain ⟨⟨u9, s9⟩, hy9, h9⟩ := bind_mem h8
  have e9' := capMoveExt_mem hy9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s9.isOriginalCap, s9) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have e11 := setOriginal_mem hy11
  have e12 := setOriginal_mem h11
  refine ⟨s1, s2, ?_, ?_, ?_⟩
  · have : u1 = () := rfl
    subst this; exact hy1
  · have : u2 = () := rfl
    subst this; exact hy2
  · have hs8 := (Prod.mk.inj e8).2
    have hs9 := (Prod.mk.inj e9').2
    have hs11 := (Prod.mk.inj e11).2
    have hx : x.2 = _ := congrArg Prod.snd e12
    rw [hx, hs11, hs9, hs8]
    rfl

theorem capSwap_decomp {σ : State DetExt} {cap1 cap2 : Cap} {slot1 slot2 : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capSwap cap1 slot1 cap2 slot2 : SMonad DetExt Unit) σ).1) :
    ∃ s1 s2, ((), s1) ∈ ((setCap cap2 slot1 : SMonad DetExt Unit) σ).1 ∧ ((), s2) ∈ ((setCap cap1 slot2 : SMonad DetExt Unit) s1).1 ∧
      x.2 = swSD s2 slot1 slot2 := by
  unfold capSwap at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s2.cdt slot1, s2) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := (show y4 = (s2.cdt slot2, s2) from hy4)
  subst e4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 := (show y5 = (s2.cdt, s2) from hy5)
  subst e5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨⟨u7, s7⟩, hy7, h7⟩ := bind_mem h6
  have e7 := setCdt_mem hy7
  obtain ⟨⟨u8, s8⟩, hy8, h8⟩ := bind_mem h7
  have e8' := capSwapExt_mem hy8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (s8.isOriginalCap, s8) from hy9)
  subst e9
  obtain ⟨⟨u10, s10⟩, hy10, h10⟩ := bind_mem h9
  have e10 := setOriginal_mem hy10
  have e11 := setOriginal_mem h10
  refine ⟨s1, s2, ?_, ?_, ?_⟩
  · have : u1 = () := rfl
    subst this; exact hy1
  · have : u2 = () := rfl
    subst this; exact hy2
  · have hs7 := (Prod.mk.inj e7).2
    have hs8 := (Prod.mk.inj e8').2
    have hs10 := (Prod.mk.inj e10).2
    have hx : x.2 = _ := congrArg Prod.snd e11
    rw [hx, hs10, hs8, hs7]
    rfl

theorem capMove_cdtLab {aag : PASA L} {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} (h : CdtLab aag σ)
    (hl : aag.objAbs src.1 = aag.objAbs dest.1) {x : Unit × State DetExt} (hx : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) σ).1) :
    CdtLab aag x.2 := by
  obtain ⟨s1, s2, h1, h2, ex⟩ := capMove_decomp hx
  obtain ⟨c1, -⟩ := setCap_cdt h1
  obtain ⟨c2, -⟩ := setCap_cdt h2
  have e : s2.cdt = σ.cdt := c2.trans c1
  rw [ex]
  exact CdtLab.mvS (fun a p hap => h a p (e ▸ hap)) hl

theorem capSwap_cdtLab {aag : PASA L} {σ : State DetExt} {cap1 cap2 : Cap} {slot1 slot2 : CslotPtr} (h : CdtLab aag σ)
    (hl : aag.objAbs slot1.1 = aag.objAbs slot2.1) {x : Unit × State DetExt}
    (hx : x ∈ ((capSwap cap1 slot1 cap2 slot2 : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  obtain ⟨s1, s2, h1, h2, ex⟩ := capSwap_decomp hx
  obtain ⟨c1, -⟩ := setCap_cdt h1
  obtain ⟨c2, -⟩ := setCap_cdt h2
  have e : s2.cdt = σ.cdt := c2.trans c1
  rw [ex]
  exact CdtLab.swS (fun a p hap => h a p (e ▸ hap)) hl

/-! ### Two runs -/

theorem capMove_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {newCap : Cap} {src dest : CslotPtr} (hsrc : aag.canRead src.1) (hdest : aag.canRead dest.1)
    (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hps : CdtParentSame aag s src) (hpd : CdtParentSame aag s dest) (hpts : CdtParentSame aag t src) (hptd : CdtParentSame aag t dest) {x y : Unit × State DetExt}
    (hx : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) s).1) (hy : y ∈ ((capMove newCap src dest : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨p, cref⟩ := src
  obtain ⟨dp, dcref⟩ := dest
  obtain ⟨s1, s2, h1, h2, ex⟩ := capMove_decomp hx
  obtain ⟨t1, t2, h1', h2', ey⟩ := capMove_decomp hy
  obtain ⟨I1, A1⟩ := setCap_rr aag l hI hA hdest h1 h1'
  obtain ⟨I2, A2⟩ := setCap_rr aag l I1 A1 hsrc h2 h2'
  obtain ⟨c1, -⟩ := setCap_cdt h1
  obtain ⟨c2, -⟩ := setCap_cdt h2
  obtain ⟨c1', -⟩ := setCap_cdt h1'
  obtain ⟨c2', -⟩ := setCap_cdt h2'
  have e2 : s2.cdt = s.cdt := c2.trans c1
  have e2' : t2.cdt = t.cdt := c2'.trans c1'
  rw [ex, ey]
  refine ⟨(I2.mvSt hlab).cdtLSet' _ _ fun d hd x hx => ?_, (A2.mvSt hlab).cdtLSet' _ _ fun hc x hx => ?_⟩
  · exact (I2.states d hd).moveL_eq (iso_of_label (Pl := fun l' => l' = d) hlab (hps.of_cdt e2) (hpd.of_cdt e2) (hpts.of_cdt e2') (hptd.of_cdt e2')) x hx
  · exact (A2 hc).moveL_eq (iso_of_label (Pl := fun l' => SubjectReads aag.policy l l') hlab (hps.of_cdt e2) (hpd.of_cdt e2) (hpts.of_cdt e2') (hptd.of_cdt e2')) x hx

theorem capSwap_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {cap1 cap2 : Cap} {slot1 slot2 : CslotPtr} (h1r : aag.canRead slot1.1) (h2r : aag.canRead slot2.1)
    (hlab : aag.objAbs slot1.1 = aag.objAbs slot2.1)
    (hps : CdtParentSame aag s slot1) (hpd : CdtParentSame aag s slot2) (hpts : CdtParentSame aag t slot1) (hptd : CdtParentSame aag t slot2) {x y : Unit × State DetExt}
    (hx : x ∈ ((capSwap cap1 slot1 cap2 slot2 : SMonad DetExt Unit) s).1) (hy : y ∈ ((capSwap cap1 slot1 cap2 slot2 : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨p1, c1⟩ := slot1
  obtain ⟨p2, c2⟩ := slot2
  obtain ⟨s1, s2, h1, h2, ex⟩ := capSwap_decomp hx
  obtain ⟨t1, t2, h1', h2', ey⟩ := capSwap_decomp hy
  obtain ⟨I1, A1⟩ := setCap_rr aag l hI hA h1r h1 h1'
  obtain ⟨I2, A2⟩ := setCap_rr aag l I1 A1 h2r h2 h2'
  obtain ⟨c1, -⟩ := setCap_cdt h1
  obtain ⟨c2, -⟩ := setCap_cdt h2
  obtain ⟨c1', -⟩ := setCap_cdt h1'
  obtain ⟨c2', -⟩ := setCap_cdt h2'
  have e2 : s2.cdt = s.cdt := c2.trans c1
  have e2' : t2.cdt = t.cdt := c2'.trans c1'
  rw [ex, ey]
  refine ⟨(I2.swSt hlab).cdtLSet' _ _ fun d hd x hx => ?_, (A2.swSt hlab).cdtLSet' _ _ fun hc x hx => ?_⟩
  · exact (I2.states d hd).swapL_eq (iso_of_label (Pl := fun l' => l' = d) hlab (hps.of_cdt e2) (hpd.of_cdt e2) (hpts.of_cdt e2') (hptd.of_cdt e2')) x hx
  · exact (A2 hc).swapL_eq (iso_of_label (Pl := fun l' => SubjectReads aag.policy l l') hlab (hps.of_cdt e2) (hpd.of_cdt e2) (hpts.of_cdt e2') (hptd.of_cdt e2')) x hx

end

end Fl4ProofsA64.P4
