/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, `capMove` and `capSwap`** (l4v `cap_move_reads_respects`, `cap_swap_reads_respects`).

Same shape as `capInsert_rr` (`ConfCsInsX`): the two slots are observed (`canRead`) and share a label, and so do the CDT parents of both in either run
(`CdtParentSame`, from `CdtLab`). Then the cap writes, the whole-CDT rewrite (on an observed slot it reads the CDT at that slot and at the two
slots), the child-list rewrite (`moveL_eq` / `swapL_eq`) and the original flags agree. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsInsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Whole-CDT writes -/

def cdtSetF (σ : State DetExt) (f : Cdt) : State DetExt := { σ with cdt := f }

theorem xcs_states_cdtF {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {f g : Cdt} (hab : ∀ x : CslotPtr, P x.1 → f x = g x) :
    StatesEquivForX P Q R S T (cdtSetF s f) (cdtSetF t g) := { h with cdt := fun x hx => hab x hx }

theorem xcs_reads_cdtF {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {f g : Cdt}
    (hab : ∀ x : CslotPtr, aag.canRead x.1 → f x = g x) : ReadsEquivX aag (cdtSetF s f) (cdtSetF t g) :=
  { h with states := fun d hd => xcs_states_cdtF (h.states d hd) fun x e => hab x (xcs_canRead hd e) }

theorem xcs_affects_cdtF {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) {f g : Cdt}
    (hab : ∀ x : CslotPtr, aag.canAffect l x.1 → f x = g x) : AffectsEquivX aag l (cdtSetF s f) (cdtSetF t g) :=
  fun hc => xcs_states_cdtF (h hc) fun x e => hab x ⟨hc, e⟩

/-- `capMove`'s CDT: the parent moves to `dest`, children of `src` become children of `dest`. -/
def mvC (c : Cdt) (src dest : CslotPtr) : Cdt := Function.update (Function.update c dest (c src)) src none
def cdtMoveF (c : Cdt) (src dest : CslotPtr) : Cdt := fun r => if mvC c src dest r = some src then some dest else mvC c src dest r

theorem cdtMove_agree {c d : Cdt} {src dest r : CslotPtr} (hr : c r = d r) (hs : c src = d src) :
    cdtMoveF c src dest r = cdtMoveF d src dest r := by
  have a : ∀ n, c n = d n → mvC c src dest n = mvC d src dest n := fun n hn => by
    unfold mvC; simp only [Function.update_apply]; split_ifs <;> simp [hn, hs]
  unfold cdtMoveF
  rw [a r hr]

/-- `capSwap`'s CDT. -/
def swC (c : Cdt) (s1 s2 : CslotPtr) : Cdt := fun n => if c n = some s1 then some s2 else if c n = some s2 then some s1 else c n
def swF (c : Cdt) (s1 s2 : CslotPtr) : Cdt := Function.update (Function.update (swC c s1 s2) s1 (swC c s1 s2 s2)) s2 (swC c s1 s2 s1)

theorem swF_agree {c d : Cdt} {s1 s2 r : CslotPtr} (hr : c r = d r) (h1 : c s1 = d s1) (h2 : c s2 = d s2) :
    swF c s1 s2 r = swF d s1 s2 r := by
  have a : ∀ n, c n = d n → swC c s1 s2 n = swC d s1 s2 n := fun n hn => by unfold swC; rw [hn]
  unfold swF
  simp only [Function.update_apply]
  split_ifs <;> first | exact a _ hr | exact a _ h1 | exact a _ h2

/-! ### The outcomes -/

def cmOut (σ : State DetExt) (src dest : CslotPtr) : State DetExt :=
  origUpd (origUpd (cdtLSet (cdtSetF σ (cdtMoveF σ.cdt src dest)) (moveL src dest (σ.cdt src) (σ.cdt dest) σ.exst.cdtListInternal))
    dest (σ.isOriginalCap src)) src false

theorem capMove_run {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) σ).1) :
    ∃ s1 s2, ((), s1) ∈ ((setCap newCap dest : SMonad DetExt Unit) σ).1 ∧ ((), s2) ∈ ((setCap .nullCap src : SMonad DetExt Unit) s1).1 ∧
      x = ((), cmOut s2 src dest) := by
  unfold capMove at h
  obtain ⟨⟨u1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨⟨u2, s2⟩, hy2, h2⟩ := bind_mem h1
  cases u1
  cases u2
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
  have hs8 := (Prod.mk.inj e8).2
  subst hs8
  obtain ⟨⟨u9, s9⟩, hy9, h9⟩ := bind_mem h8
  have e9 := capMoveExt_mem hy9
  have hs9 := (Prod.mk.inj e9).2
  subst hs9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (_, cdtLSet _ _) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have e11 := setOriginal_mem hy11
  have hs11 := (Prod.mk.inj e11).2
  subst hs11
  have e12 := setOriginal_mem h11
  refine ⟨s1, s2, hy1, hy2, ?_⟩
  rw [e12]
  rfl

theorem cmOut_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {src dest : CslotPtr} (hs : aag.canRead src.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hsa : CdtParentSame aag s src) (hsb : CdtParentSame aag s dest) (hta : CdtParentSame aag t src) (htb : CdtParentSame aag t dest) :
    ReadsEquivX aag (cmOut s src dest) (cmOut t src dest) ∧ AffectsEquivX aag l (cmOut s src dest) (cmOut t src dest) := by
  have ho : s.isOriginalCap src = t.isOriginalCap src := (hI.states (aag.objAbs src.1) hs).isOriginal src rfl
  have hc : s.cdt src = t.cdt src := (hI.states (aag.objAbs src.1) hs).cdt src rfl
  have lR : ∀ x : CslotPtr, aag.canRead x.1 → moveL src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      moveL src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.moveL_eq (hI.states (aag.objAbs x.1) hx)
      (iso_of_label (Pl := fun d => d = aag.objAbs x.1) hlab hsa hsb hta htb) x rfl
  have lA : ∀ x : CslotPtr, aag.canAffect l x.1 → moveL src dest (s.cdt src) (s.cdt dest) s.exst.cdtListInternal x =
      moveL src dest (t.cdt src) (t.cdt dest) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.moveL_eq (hA hx.1)
      (iso_of_label (Pl := fun d => SubjectReads aag.policy l d) hlab hsa hsb hta htb) x hx.2
  have fR : ∀ x : CslotPtr, aag.canRead x.1 → cdtMoveF s.cdt src dest x = cdtMoveF t.cdt src dest x := fun x hx =>
    cdtMove_agree ((hI.states (aag.objAbs x.1) hx).cdt x rfl) hc
  have fA : ∀ x : CslotPtr, aag.canAffect l x.1 → cdtMoveF s.cdt src dest x = cdtMoveF t.cdt src dest x := fun x hx =>
    cdtMove_agree ((hA hx.1).cdt x hx.2) hc
  unfold cmOut
  rw [ho]
  exact ⟨xcs_reads_orig (xcs_reads_orig (xcs_reads_cdtL (xcs_reads_cdtF hI fR) lR) fun _ => rfl) fun _ => rfl,
    xcs_affects_orig (xcs_affects_orig (xcs_affects_cdtL (xcs_affects_cdtF hA fA) lA) fun _ => rfl) fun _ => rfl⟩

/-- **`reads_respects` of `capMove`** (module docstring). -/
theorem capMove_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (newCap : Cap) {src dest : CslotPtr} (hs : aag.canRead src.1) (hd : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1)
    (hsa : CdtParentSame aag s src) (hsb : CdtParentSame aag s dest) (hta : CdtParentSame aag t src) (htb : CdtParentSame aag t dest)
    {x y : Unit × State DetExt} (hx : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capMove newCap src dest : SMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨s1, s2, h1, h2, ex⟩ := capMove_run hx
  obtain ⟨t1, t2, g1, g2, ey⟩ := capMove_run hy
  obtain ⟨hI1, hA1⟩ := xci_setCap hI hA hd h1 g1
  obtain ⟨hI2, hA2⟩ := xci_setCap hI1 hA1 hs h2 g2
  have e1 : s2.cdt = s.cdt := (setCap_cdt' h2).trans (setCap_cdt' h1)
  have e2 : t2.cdt = t.cdt := (setCap_cdt' g2).trans (setCap_cdt' g1)
  have := cmOut_equiv hI2 hA2 hs hlab (hsa.of_cdt e1) (hsb.of_cdt e1) (hta.of_cdt e2) (htb.of_cdt e2)
  rw [ex, ey]
  exact ⟨rfl, this⟩

/-! ### `capSwap` -/

def csOut (σ : State DetExt) (s1 s2 : CslotPtr) : State DetExt :=
  origUpd (origUpd (cdtLSet (cdtSetF σ (swF σ.cdt s1 s2)) (swapL s1 s2 (σ.cdt s1) (σ.cdt s2) σ.exst.cdtListInternal))
    s1 (σ.isOriginalCap s2)) s2 (σ.isOriginalCap s1)

theorem capSwap_run {σ : State DetExt} {cap1 cap2 : Cap} {s1 s2 : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capSwap cap1 s1 cap2 s2 : SMonad DetExt Unit) σ).1) :
    ∃ a b, ((), a) ∈ ((setCap cap2 s1 : SMonad DetExt Unit) σ).1 ∧ ((), b) ∈ ((setCap cap1 s2 : SMonad DetExt Unit) a).1 ∧
      x = ((), csOut b s1 s2) := by
  unfold capSwap at h
  obtain ⟨⟨u1, a⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨⟨u2, b⟩, hy2, h2⟩ := bind_mem h1
  cases u1
  cases u2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (b.cdt s1, b) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := (show y4 = (b.cdt s2, b) from hy4)
  subst e4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 := (show y5 = (b.cdt, b) from hy5)
  subst e5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 := pure_mem hy6
  subst e6
  obtain ⟨⟨u7, c7⟩, hy7, h7⟩ := bind_mem h6
  have e7 := setCdt_mem hy7
  have hs7 := (Prod.mk.inj e7).2
  subst hs7
  obtain ⟨⟨u8, c8⟩, hy8, h8⟩ := bind_mem h7
  have e8 := capSwapExt_mem hy8
  have hs8 := (Prod.mk.inj e8).2
  subst hs8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (_, cdtLSet _ _) from hy9)
  subst e9
  obtain ⟨⟨u10, c10⟩, hy10, h10⟩ := bind_mem h9
  have e10 := setOriginal_mem hy10
  have hs10 := (Prod.mk.inj e10).2
  subst hs10
  have e11 := setOriginal_mem h10
  refine ⟨a, b, hy1, hy2, ?_⟩
  rw [e11]
  rfl

theorem csOut_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {s1 s2 : CslotPtr} (h1 : aag.canRead s1.1) (h2 : aag.canRead s2.1) (hlab : aag.objAbs s1.1 = aag.objAbs s2.1)
    (hsa : CdtParentSame aag s s1) (hsb : CdtParentSame aag s s2) (hta : CdtParentSame aag t s1) (htb : CdtParentSame aag t s2) :
    ReadsEquivX aag (csOut s s1 s2) (csOut t s1 s2) ∧ AffectsEquivX aag l (csOut s s1 s2) (csOut t s1 s2) := by
  have o1 : s.isOriginalCap s1 = t.isOriginalCap s1 := (hI.states (aag.objAbs s1.1) h1).isOriginal s1 rfl
  have o2 : s.isOriginalCap s2 = t.isOriginalCap s2 := (hI.states (aag.objAbs s2.1) h2).isOriginal s2 rfl
  have c1 : s.cdt s1 = t.cdt s1 := (hI.states (aag.objAbs s1.1) h1).cdt s1 rfl
  have c2 : s.cdt s2 = t.cdt s2 := (hI.states (aag.objAbs s2.1) h2).cdt s2 rfl
  have lR : ∀ x : CslotPtr, aag.canRead x.1 → swapL s1 s2 (s.cdt s1) (s.cdt s2) s.exst.cdtListInternal x =
      swapL s1 s2 (t.cdt s1) (t.cdt s2) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.swapL_eq (hI.states (aag.objAbs x.1) hx)
      (iso_of_label (Pl := fun d => d = aag.objAbs x.1) hlab hsa hsb hta htb) x rfl
  have lA : ∀ x : CslotPtr, aag.canAffect l x.1 → swapL s1 s2 (s.cdt s1) (s.cdt s2) s.exst.cdtListInternal x =
      swapL s1 s2 (t.cdt s1) (t.cdt s2) t.exst.cdtListInternal x := fun x hx =>
    StatesEquivForX.swapL_eq (hA hx.1)
      (iso_of_label (Pl := fun d => SubjectReads aag.policy l d) hlab hsa hsb hta htb) x hx.2
  have fR : ∀ x : CslotPtr, aag.canRead x.1 → swF s.cdt s1 s2 x = swF t.cdt s1 s2 x := fun x hx =>
    swF_agree ((hI.states (aag.objAbs x.1) hx).cdt x rfl) c1 c2
  have fA : ∀ x : CslotPtr, aag.canAffect l x.1 → swF s.cdt s1 s2 x = swF t.cdt s1 s2 x := fun x hx =>
    swF_agree ((hA hx.1).cdt x hx.2) c1 c2
  unfold csOut
  rw [o1, o2]
  exact ⟨xcs_reads_orig (xcs_reads_orig (xcs_reads_cdtL (xcs_reads_cdtF hI fR) lR) fun _ => rfl) fun _ => rfl,
    xcs_affects_orig (xcs_affects_orig (xcs_affects_cdtL (xcs_affects_cdtF hA fA) lA) fun _ => rfl) fun _ => rfl⟩

/-- **`reads_respects` of `capSwap`** (module docstring). -/
theorem capSwap_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cap1 cap2 : Cap) {s1 s2 : CslotPtr} (h1 : aag.canRead s1.1) (h2 : aag.canRead s2.1) (hlab : aag.objAbs s1.1 = aag.objAbs s2.1)
    (hsa : CdtParentSame aag s s1) (hsb : CdtParentSame aag s s2) (hta : CdtParentSame aag t s1) (htb : CdtParentSame aag t s2)
    {x y : Unit × State DetExt} (hx : x ∈ ((capSwap cap1 s1 cap2 s2 : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((capSwap cap1 s1 cap2 s2 : SMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨a, b, ha, hb, ex⟩ := capSwap_run hx
  obtain ⟨a', b', ga, gb, ey⟩ := capSwap_run hy
  obtain ⟨hIa, hAa⟩ := xci_setCap hI hA h1 ha ga
  obtain ⟨hIb, hAb⟩ := xci_setCap hIa hAa h2 hb gb
  have e1 : b.cdt = s.cdt := (setCap_cdt' hb).trans (setCap_cdt' ha)
  have e2 : b'.cdt = t.cdt := (setCap_cdt' gb).trans (setCap_cdt' ga)
  have := csOut_equiv hIb hAb h1 h2 hlab (hsa.of_cdt e1) (hsb.of_cdt e1) (hta.of_cdt e2) (htb.of_cdt e2)
  rw [ex, ey]
  exact ⟨rfl, this⟩

end

end Fl4Proofs.P4
