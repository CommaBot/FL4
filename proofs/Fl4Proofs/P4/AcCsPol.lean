/-
P4 (DESIGN.md §9), S2a, AArch64: **one cap-slot write preserves `PasRefined` and `Integrity`.**

* `CapPolicyOk aag σ x c`: every policy edge a cap `c` held in a slot of object `x` would confer is in the policy
  (the five views `PasRefined` reads: object edges, Untyped range, reply link, ASID, IRQ). It holds for a cap already
  in a slot (`of_slot`), for a cap authority-derived from one (`AuthDerived`, `of_derived`), and transfers between slots
  of equally labelled objects (`relabel`).
* `CapSlotUpd`: the object update `setCap` performs. `capsOfState`, `tcbOf` and the reply objects after it.
* `Integrity.of_ownedUpd`: replacing an object of the subject's own label is integrity-neutral (l4v `troa_lrefl`).
* `PasRefined.of_setCap`: a cap-slot write of a `CapPolicyOk` cap into an object of the subject's label.

No premises.
-/
import Fl4Proofs.P4.AcCsBase

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-! ## The policy edges of a cap -/

/-- Every policy edge the cap `c`, held in a slot of object `x`, confers is in the policy. -/
structure CapPolicyOk (aag : PASX L) (σ : State Z) (x : ObjRef) (c : Cap) : Prop where
  objs : ∀ a o, o ∈ objRefsAc c → a ∈ capAuthConferred c → (aag.objAbs x, a, aag.objAbs o) ∈ aag.policy
  untyped : ∀ o, o ∈ untypedRange c → (aag.objAbs x, .control, aag.objAbs o) ∈ aag.policy
  reply : ∀ r r' rep t a, c = .replyCap r r' → a ∈ replyCapRightsToAuth r' → σ.kheap r = some (.reply rep) →
    rep.replyTcb = some t → (aag.objAbs x, a, aag.objAbs t) ∈ aag.policy
  /-- **FL4 MCS** (S0 delta 2, G2): a reply cap sits in an object of the Reply object's label. -/
  replyLbl : ∀ r r', c = .replyCap r r' → aag.objAbs x = aag.objAbs r
  /-- **FL4 MCS** (S0 delta 3, G15): a Grant reply cap sits at a label of `replyGrantLabels`. -/
  replyGrantOk : ∀ r r', c = .replyCap r r' → Rights.allowGrant ∈ r' → aag.objAbs x ∈ aag.replyGrantLabels
  asid : ∀ a asid, c = .archObjectCap a → asid ∈ acapAsid a → (aag.objAbs x, .control, aag.asidAbs asid) ∈ aag.policy
  irq : ∀ i, i ∈ capIrqsControlled c → (aag.objAbs x, .control, aag.irqAbs i) ∈ aag.policy
  /-- **x86**: an I/O port cap's holder controls the labels of its ports. -/
  io : ∀ f l o q, c = .archObjectCap (.ioPortCap f l o) → f ≤ q → q ≤ l →
    (aag.objAbs x, .control, HasIoAbs.ioAbs q) ∈ aag.policy
  /-- **x86**: the I/O port control cap's holder controls every port label. -/
  ioCtl : c = .archObjectCap .ioPortControlCap → ∀ q, (aag.objAbs x, .control, HasIoAbs.ioAbs q) ∈ aag.policy

/-- A cap in a slot already has its edges in the policy. -/
theorem CapPolicyOk.of_slot {σ : State Z} (hp : PasRefined aag σ) {ptr : CslotPtr} {c : Cap}
    (h : capsOfState σ ptr = some c) : CapPolicyOk aag σ ptr.1 c where
  objs a o ho ha := hp.objs _ _ _ (.caps ptr c o a h ho ha)
  untyped o ho := hp.objs _ _ _ (.untyped ptr c o h ho)
  reply r r' rep t a hc ha hk ht := by
    subst hc
    exact hp.objs _ _ _ (.replyCapTcb ptr r t a ⟨r', h, ha, rep, hk, ht⟩)
  replyLbl r r' hc := by
    subst hc
    exact hp.replyCapLabel ptr r r' h
  replyGrantOk r r' hc hg := by
    subst hc
    exact hp.replyGrantLabel ptr r r' h hg
  asid a asid hc ha := by
    subst hc
    exact hp.asids _ _ _ (.asid ptr a asid h ha)
  irq i hi := hp.irqs _ _ _ (.controlled ptr c i h hi)
  io f l o q hc hf hl := by
    subst hc
    exact hp.io _ _ _ (.port ptr f l o q h hf hl)
  ioCtl hc q := by
    subst hc
    exact hp.io _ _ _ (.ctl ptr q h)

/-- `new` confers no more than `src` in each of the five policy views. -/
structure AuthDerived (new src : Cap) : Prop where
  refs : ∀ o, o ∈ objRefsAc new → o ∈ objRefsAc src
  auth : ∀ a, a ∈ capAuthConferred new → a ∈ capAuthConferred src
  untyped : ∀ o, o ∈ untypedRange new → o ∈ untypedRange src
  reply : ∀ r r', new = .replyCap r r' → ∃ r'', src = .replyCap r r'' ∧ (Rights.allowGrant ∈ r' → Rights.allowGrant ∈ r'')
  asid : ∀ a asid, new = .archObjectCap a → asid ∈ acapAsid a → ∃ a', src = .archObjectCap a' ∧ asid ∈ acapAsid a'
  irq : ∀ i, i ∈ capIrqsControlled new → i ∈ capIrqsControlled src
  io : ∀ f l o q, new = .archObjectCap (.ioPortCap f l o) → f ≤ q → q ≤ l →
    ∃ f' l' o', src = .archObjectCap (.ioPortCap f' l' o') ∧ f' ≤ q ∧ q ≤ l'
  ioCtl : new = .archObjectCap .ioPortControlCap → src = .archObjectCap .ioPortControlCap

theorem AuthDerived.refl (c : Cap) : AuthDerived c c :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun r r' h => ⟨r', h, id⟩, fun a asid h ha => ⟨a, h, ha⟩, fun _ h => h,
    fun f l o _ h hf hl => ⟨f, l, o, h, hf, hl⟩, id⟩

theorem AuthDerived.trans {a b c : Cap} (h1 : AuthDerived a b) (h2 : AuthDerived b c) : AuthDerived a c :=
  ⟨fun o h => h2.refs o (h1.refs o h), fun x h => h2.auth x (h1.auth x h), fun o h => h2.untyped o (h1.untyped o h),
   fun r r' h => by
     obtain ⟨r'', h', g1⟩ := h1.reply r r' h
     obtain ⟨r3, h3, g2⟩ := h2.reply r r'' h'
     exact ⟨r3, h3, fun g => g2 (g1 g)⟩,
   fun x asid h ha => by
     obtain ⟨a', h', ha'⟩ := h1.asid x asid h ha
     exact h2.asid a' asid h' ha',
   fun i h => h2.irq i (h1.irq i h),
   fun f l o q h hf hl => by
     obtain ⟨f', l', o', h', hf', hl'⟩ := h1.io f l o q h hf hl
     exact h2.io f' l' o' q h' hf' hl',
   fun h => h2.ioCtl (h1.ioCtl h)⟩

/-- A cap derived from one whose edges are in the policy has its edges in the policy. -/
theorem CapPolicyOk.of_derived {σ σ' : State Z} {x : ObjRef} {new src : Cap} (h : CapPolicyOk aag σ x src)
    (hd : AuthDerived new src)
    (hrep : ∀ r rep, σ'.kheap r = some (.reply rep) → σ.kheap r = some (.reply rep)) : CapPolicyOk aag σ' x new where
  objs a o ho ha := h.objs a o (hd.refs o ho) (hd.auth a ha)
  untyped o ho := h.untyped o (hd.untyped o ho)
  reply r r' rep t a hc ha hk ht := by
    obtain ⟨r'', hs, g⟩ := hd.reply r r' hc
    exact h.reply r r'' rep t a hs (by rcases ha with ha | ha; exacts [Or.inl ha, Or.inr (g ha)]) (hrep r rep hk) ht
  replyLbl r r' hc := by
    obtain ⟨r'', hs, -⟩ := hd.reply r r' hc
    exact h.replyLbl r r'' hs
  replyGrantOk r r' hc hg := by
    obtain ⟨r'', hs, g⟩ := hd.reply r r' hc
    exact h.replyGrantOk r r'' hs (g hg)
  asid a asid hc ha := by
    obtain ⟨a', hs, ha'⟩ := hd.asid a asid hc ha
    exact h.asid a' asid hs ha'
  irq i hi := h.irq i (hd.irq i hi)
  io f l o q hc hf hl := by
    obtain ⟨f', l', o', hs, hf', hl'⟩ := hd.io f l o q hc hf hl
    exact h.io f' l' o' q hs hf' hl'
  ioCtl hc q := h.ioCtl (hd.ioCtl hc) q

/-- The edges depend on the holder only through its label. -/
theorem CapPolicyOk.relabel {σ : State Z} {x x' : ObjRef} {c : Cap} (h : CapPolicyOk aag σ x c)
    (e : aag.objAbs x' = aag.objAbs x) : CapPolicyOk aag σ x' c := by
  refine ⟨fun a o ho ha => ?_, fun o ho => ?_, fun r r' rep t a hc ha hk ht => ?_, fun r r' hc => ?_,
    fun r r' hc hg => ?_, fun a asid hc ha => ?_, fun i hi => ?_, fun f l o q hc hf hl => ?_, fun hc q => ?_⟩
  · rw [e]; exact h.objs a o ho ha
  · rw [e]; exact h.untyped o ho
  · rw [e]; exact h.reply r r' rep t a hc ha hk ht
  · rw [e]; exact h.replyLbl r r' hc
  · rw [e]; exact h.replyGrantOk r r' hc hg
  · rw [e]; exact h.asid a asid hc ha
  · rw [e]; exact h.irq i hi
  · rw [e]; exact h.io f l o q hc hf hl
  · rw [e]; exact h.ioCtl hc q

/-- A state with the same reply objects. -/
theorem CapPolicyOk.of_reply {σ σ' : State Z} {x : ObjRef} {c : Cap} (h : CapPolicyOk aag σ x c)
    (hrep : ∀ r rep, σ'.kheap r = some (.reply rep) → σ.kheap r = some (.reply rep)) : CapPolicyOk aag σ' x c :=
  h.of_derived (AuthDerived.refl c) hrep

/-! ## The object update of `setCap` -/

/-- What `setCap c (_, cref)` does to the object. -/
def CapSlotUpd (cref : CnodeIndex) (c : Cap) : KernelObject → KernelObject → Prop
  | .cnode sz cn, .cnode sz' cn' => sz' = sz ∧ cn' = Function.update cn cref (some c) ∧ cref ∈ dom cn
  | .tcb t, .tcb t' => ∃ i, i < 6 ∧ cref = tcbCnodeIndex i ∧ t' = tcbSetField t c i
  | _, _ => False

theorem CapSlotUpd.capOf_cases {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko')
    {idx : CnodeIndex} {cap : Cap} (hc : capOf ko' idx = some cap) :
    (idx = cref ∧ cap = c) ∨ capOf ko idx = some cap := by
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at h
  case cnode.cnode sz cn sz' cn' =>
    obtain ⟨-, rfl, -⟩ := h
    by_cases hi : idx = cref
    · subst hi
      left
      simp [capOf] at hc
      exact ⟨rfl, hc.symm⟩
    · right
      simpa [capOf, Function.update_of_ne hi] using hc
  case tcb.tcb t t' =>
    obtain ⟨i0, hi0, rfl, rfl⟩ := h
    obtain ⟨i, hi, hidx, hcap⟩ := tcbCnodeMap_some' (t := tcbSetField t c i0) (by simpa [capOf] using hc)
    rw [tcbField_set t c hi0 hi] at hcap
    by_cases hii : i = i0
    · left
      subst hii
      simp at hcap
      exact ⟨hidx, hcap⟩
    · right
      simp [hii] at hcap
      rw [hidx, hcap]
      simpa [capOf] using tcbCnodeMap_field t hi

theorem CapSlotUpd.nonVs {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko') :
    ¬ IsVsObj ko ∧ ¬ IsVsObj ko' := by
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at h <;> simp [IsVsObj]

theorem CapSlotUpd.capOf_ne {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko')
    {idx : CnodeIndex} (hne : idx ≠ cref) : capOf ko' idx = capOf ko idx := by
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at h
  case cnode.cnode sz cn sz' cn' =>
    obtain ⟨-, rfl, -⟩ := h
    simp [capOf, Function.update_of_ne hne]
  case tcb.tcb t t' =>
    obtain ⟨i0, hi0, rfl, rfl⟩ := h
    simp only [capOf]
    cases hq : tcbCnodeMap (tcbSetField t c i0) idx with
    | none =>
      cases hq2 : tcbCnodeMap t idx with
      | none => rfl
      | some c0 =>
        exfalso
        obtain ⟨j, hj, hidx, -⟩ := tcbCnodeMap_some' hq2
        rw [hidx, tcbCnodeMap_field _ hj] at hq
        simp at hq
    | some c1 =>
      obtain ⟨j, hj, hidx, hc1⟩ := tcbCnodeMap_some' hq
      have hji : j ≠ i0 := fun e => hne (by rw [hidx, e])
      rw [tcbField_set t c hi0 hj, if_neg hji] at hc1
      rw [hidx, tcbCnodeMap_field t hj, hc1]

theorem CapSlotUpd.tcb {cref : CnodeIndex} {c : Cap} {ko : KernelObject} {t' : Tcb} (h : CapSlotUpd cref c ko (.tcb t')) :
    ∃ t, ko = .tcb t ∧ TcbSameNonCap t t' := by
  cases ko <;> simp only [CapSlotUpd] at h
  case tcb t =>
    obtain ⟨i, hi, -, rfl⟩ := h
    exact ⟨t, rfl, tcbSetField_same t c hi⟩

theorem CapSlotUpd.cnode_of {cref : CnodeIndex} {c : Cap} {ko : KernelObject} {sz : Nat} {cn' : CnodeIndex → Option Cap}
    (h : CapSlotUpd cref c ko (.cnode sz cn')) : ∃ cn, ko = .cnode sz cn := by
  cases ko <;> simp only [CapSlotUpd] at h
  case cnode sz0 cn =>
    obtain ⟨rfl, -, -⟩ := h
    exact ⟨cn, rfl⟩

theorem CapSlotUpd.other {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko') :
    (∃ sz cn, ko' = .cnode sz cn) ∨ ∃ t, ko' = .tcb t := by
  cases ko <;> cases ko' <;> simp only [CapSlotUpd] at h
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Updating the object at `p`. -/
abbrev updHeap (σ : State Z) (p : ObjRef) (ko : KernelObject) : State Z :=
  { σ with kheap := Function.update σ.kheap p (some ko) }

theorem capsOfState_updHeap (σ : State Z) (p : ObjRef) (ko : KernelObject) (ptr : CslotPtr) :
    capsOfState (updHeap σ p ko) ptr = if ptr.1 = p then capOf ko ptr.2 else capsOfState σ ptr := by
  unfold capsOfState
  by_cases h : ptr.1 = p
  · simp [updHeap, h]
  · simp [updHeap, h, Function.update_of_ne h]

theorem tcbOf_updHeap_ne (σ : State Z) {p : ObjRef} (ko : KernelObject) {o : ObjRef} (h : o ≠ p) :
    tcbOf (updHeap σ p ko) o = tcbOf σ o := by
  simp [tcbOf, updHeap, Function.update_of_ne h]

/-! ## Integrity of an owned update -/

theorem Integrity.of_ownedUpd (σ : State Z) (p : ObjRef) (ko : KernelObject) (hown : aag.objAbs p = aag.subject) :
    Integrity aag σ (updHeap σ p ko) where
  obj x := by
    by_cases hx : x = p
    · subst hx
      exact Relation.ReflTransGen.single (IntegrityAtomic.lrefl _ _ (by rw [hown]; rfl))
    · simp only [updHeap, Function.update_of_ne hx]; exact IntegrityObj.refl _ _
  cdt q := Or.inl rfl
  irq i := IntegrityIrq.refl _ _ _ _
  rq d p := IntegrityRq.refl _ _ _ _
  relq := IntegrityRelQ.refl _ _ _ _
  mem x := .orefl rfl
  dev x := .orefl rfl
  asids x a := by
    have hxp : aag.objAbs x ∉ ({aag.subject} : Set L) → x ≠ p := by
      intro h hx; subst hx; exact h (by rw [hown]; rfl)
    refine ⟨fun h => absurd rfl h, fun hn pool hy => ?_⟩
    have hx := hxp hn
    simp only [updHeap, Function.update_of_ne hx] at *
    exact ⟨⟨pool, hy⟩, fun pool' h hne => by
      rw [hy] at h
      simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
      exact absurd h hne⟩
  hyp x := fun hn v hv => by
    have hx : x ≠ p := by intro hx; subst hx; exact hn (by rw [hown]; rfl)
    have e : vcpuAt (updHeap σ p ko) x = vcpuAt σ x := by simp [vcpuAt, updHeap, Function.update_of_ne hx]
    rw [e]; exact Or.inl hv
  fpu x := fun hn => by
    refine fpuOfState_congr ?_ rfl rfl
    have hx : x ≠ p := by intro hx; subst hx; exact hn (by rw [hown]; rfl)
    rw [tcbOf_updHeap_ne σ ko hx]
  io p := Or.inl rfl

/-! ## `PasRefined` after a cap-slot write -/

theorem TcbSameNonCap.refl (t : Tcb) : TcbSameNonCap t t := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A cap-slot write of a `CapPolicyOk` cap into an object keeps `PasRefined`.** -/
theorem PasRefined.of_setCap {σ : State Z} (hp : PasRefined aag σ) {oref : ObjRef} {cref : CnodeIndex} {c : Cap}
    {ko ko' : KernelObject} (hold : σ.kheap oref = some ko) (hup : CapSlotUpd cref c ko ko')
    (hc : CapPolicyOk aag σ oref c) : PasRefined aag (updHeap σ oref ko') := by
  have hcaps : ∀ ptr cap, capsOfState (updHeap σ oref ko') ptr = some cap →
      (ptr.1 = oref ∧ cap = c) ∨ capsOfState σ ptr = some cap := by
    intro ptr cap h
    rw [capsOfState_updHeap] at h
    by_cases hp1 : ptr.1 = oref
    · rw [if_pos hp1] at h
      rcases hup.capOf_cases h with ⟨_, h2⟩ | h1
      · exact Or.inl ⟨hp1, h2⟩
      · right
        unfold capsOfState
        rw [hp1, hold]
        exact h1
    · rw [if_neg hp1] at h
      exact Or.inr h
  have hNC : ∀ o ob, (updHeap σ oref ko').kheap o = some ob →
      ((∃ sz cn, ob = .cnode sz cn) ∨ ∃ t, ob = .tcb t) ∨ σ.kheap o = some ob := by
    intro o ob h
    by_cases ho : o = oref
    · subst ho
      left
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      exact hup.other
    · right
      simpa [updHeap, Function.update_of_ne ho] using h
  have hrep : ∀ r rep, (updHeap σ oref ko').kheap r = some (.reply rep) → σ.kheap r = some (.reply rep) := by
    intro r rep h
    rcases hNC r _ h with (⟨sz, cn, e⟩ | ⟨t, e⟩) | h1
    · cases e
    · cases e
    · exact h1
  have hkeep : ∀ o ob, (updHeap σ oref ko').kheap o = some ob → (∀ sz cn, ob ≠ .cnode sz cn) → (∀ t, ob ≠ .tcb t) →
      σ.kheap o = some ob := by
    intro o ob h h1 h2
    rcases hNC o ob h with (⟨sz, cn, e⟩ | ⟨t, e⟩) | h3
    · exact absurd e (h1 sz cn)
    · exact absurd e (h2 t)
    · exact h3
  have htcb : ∀ o t', tcbOf (updHeap σ oref ko') o = some t' → ∃ t, tcbOf σ o = some t ∧ TcbSameNonCap t t' := by
    intro o t' h
    by_cases ho : o = oref
    · subst ho
      have hk : ko' = .tcb t' := by
        simp only [tcbOf, updHeap, Function.update_self] at h
        cases ko' <;> simp at h
        subst h; rfl
      subst hk
      obtain ⟨t, rfl, hs⟩ := hup.tcb
      exact ⟨t, by simp [tcbOf, hold], hs⟩
    · rw [tcbOf_updHeap_ne σ ko' ho] at h
      exact ⟨t', h, TcbSameNonCap.refl t'⟩
  have hvcpu : ∀ v, vcpuAt (updHeap σ oref ko') v = vcpuAt σ v := by
    intro v
    by_cases hv : v = oref
    · subst hv
      have e1 : vcpuAt σ v = none := by
        unfold vcpuAt; rw [hold]; cases ko <;> cases ko' <;> simp [CapSlotUpd] at hup ⊢
      have e2 : vcpuAt (updHeap σ v ko') v = none := by
        rcases hup.other with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [vcpuAt, updHeap]
      rw [e1, e2]
    · simp [vcpuAt, updHeap, Function.update_of_ne hv]
  have hK : VsKeepA σ (updHeap σ oref ko') := VsKeepA.of_update hold hup.nonVs.1 hup.nonVs.2 rfl rfl
  refine { io := ?hio, wf := hp.wf, irqMap := hp.irqMap, domMap := ?_, objs := ?_, asids := ?_, irqs := ?_, replyCapLabel := ?_, recvReplyLabel := ?_, replyGrantLabel := ?_ }
  · intro q t h
    by_cases hq : q = oref
    · subst hq
      simp only [updHeap, Function.update_self, Option.some.injEq] at h
      subst h
      obtain ⟨t0, rfl, hs⟩ := hup.tcb
      rw [hs.dom]
      exact hp.domMap _ _ hold
    · exact hp.domMap q t (by simpa [updHeap, Function.update_of_ne hq] using h)
  · intro x a y h
    cases h with
    | caps ptr cap _ _ h1 h2 h3 =>
      rcases hcaps ptr cap h1 with ⟨e1, e2⟩ | h1'
      · subst e2
        rw [e1]
        exact hc.objs _ _ h2 h3
      · exact hp.objs _ _ _ (.caps ptr cap _ _ h1' h2 h3)
    | untyped ptr cap _ h1 h2 =>
      rcases hcaps ptr cap h1 with ⟨e1, e2⟩ | h1'
      · subst e2
        rw [e1]
        exact hc.untyped _ h2
      · exact hp.objs _ _ _ (.untyped ptr cap _ h1' h2)
    | threadSt _ _ st _ h1 h2 =>
      obtain ⟨t', ht', hst⟩ : ∃ t', tcbOf (updHeap σ oref ko') x = some t' ∧ t'.tcbState = st := by
        simpa [tcbStates, Option.map_eq_some_iff] using h1
      obtain ⟨t, ht, hs⟩ := htcb x t' ht'
      exact hp.objs _ _ _ (.threadSt x y st a (by simp [tcbStates, ht, ← hst, hs.state]) h2)
    | bound _ _ _ h1 h2 =>
      obtain ⟨t', ht', hb⟩ := h1
      obtain ⟨t, ht, hs⟩ := htcb x t' ht'
      exact hp.objs _ _ _ (.bound x y a ⟨t, ht, by rw [← hs.bound]; exact hb⟩ h2)
    | cdt slot slot' h1 => exact hp.objs _ _ _ (.cdt slot slot' h1)
    | cdtDel slot slot' h1 => exact hp.objs _ _ _ (.cdtDel slot slot' h1)
    | hrefTcb _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefTcb x y ⟨vc, by rwa [hvcpu] at hvc, ht⟩)
    | hrefVcpu _ _ h1 =>
      obtain ⟨vc, hvc, ht⟩ := h1
      exact hp.objs _ _ _ (.hrefVcpu x y ⟨vc, by rwa [hvcpu] at hvc, ht⟩)
    | scTcb _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      have h2 := hkeep x _ hs (fun _ _ => by simp) (fun _ => by simp)
      exact hp.objs _ _ _ (.scTcb x y ⟨s0, n, h2, ht⟩)
    | scYieldFrom _ _ h1 =>
      obtain ⟨s0, n, hs, ht⟩ := h1
      have h2 := hkeep x _ hs (fun _ _ => by simp) (fun _ => by simp)
      exact hp.objs _ _ _ (.scYieldFrom x y ⟨s0, n, h2, ht⟩)
    | tcbSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      obtain ⟨t, ht, hs⟩ := htcb y x' hx
      exact hp.objs _ _ _ (.tcbSc y x ⟨t, ht, by rw [← hs.sc]; exact hv⟩)
    | ntfnSc _ _ h1 =>
      obtain ⟨x', hx, hv⟩ := h1
      have h2 := hkeep x _ hx (fun _ _ => by simp) (fun _ => by simp)
      exact hp.objs _ _ _ (.ntfnSc x y ⟨x', h2, hv⟩)
    | replyTcb _ _ h1 =>
      obtain ⟨rep, hk, ht⟩ := h1
      exact hp.objs _ _ _ (.replyTcb _ _ ⟨rep, hrep _ rep hk, ht⟩)
    | replyCapTcb ptr r _ a h1 =>
      obtain ⟨r', hcap, ha, rep, hk, ht⟩ := h1
      have hk' := hrep r rep hk
      rcases hcaps ptr _ hcap with ⟨e1, e2⟩ | h1'
      · rw [e1]
        exact hc.reply r r' rep _ a e2.symm ha hk' ht
      · exact hp.objs _ _ _ (.replyCapTcb ptr r _ a ⟨r', h1', ha, rep, hk', ht⟩)
    | scReply _ _ h1 =>
      obtain ⟨s, n, hs, hr⟩ := h1
      have h2 := hkeep x _ hs (fun _ _ => by simp) (fun _ => by simp)
      exact hp.objs _ _ _ (.scReply x y ⟨s, n, h2, hr⟩)
    | vref _ _ _ h1 => exact hp.objs _ _ _ (.vref_of_keep hK h1)
  · intro l a l' h
    cases h with
    | asid ptr a' asid h1 h2 =>
      rcases hcaps ptr _ h1 with ⟨e1, e2⟩ | h1'
      · rw [e1]
        exact hc.asid a' asid e2.symm h2
      · exact hp.asids _ _ _ (.asid ptr a' asid h1' h2)
    | pool asid poolptr h1 h2 => exact hp.asids _ _ _ (.pool asid poolptr h1 h2)
    | lookup asid pp root h1 h2 => exact hp.asids _ _ _ (.lookup_of_keep hK h1 h2)
  · intro l a l' h
    cases h with
    | controlled ptr cap irq h1 h2 =>
      rcases hcaps ptr cap h1 with ⟨e1, e2⟩ | h1'
      · subst e2
        rw [e1]
        exact hc.irq irq h2
      · exact hp.irqs _ _ _ (.controlled ptr cap irq h1' h2)
  · intro sl r rr h
    rcases hcaps sl _ h with ⟨e1, e2⟩ | h1'
    · rw [e1]; exact hc.replyLbl r rr e2.symm
    · exact hp.replyCapLabel sl r rr h1'
  · intro t x ep r pl h hst
    obtain ⟨t0, ht0, hs⟩ := htcb t x (by unfold tcbOf; rw [h])
    have h0 : σ.kheap t = some (.tcb t0) := kheap_of_tcbOf ht0
    exact hp.recvReplyLabel t t0 ep r pl h0 (by rw [← hs.state]; exact hst)
  · intro sl r rr h hg
    rcases hcaps sl _ h with ⟨e1, e2⟩ | h1'
    · rw [e1]; exact hc.replyGrantOk r rr e2.symm hg
    · exact hp.replyGrantLabel sl r rr h1' hg
  case hio =>
    intro l a l' h
    cases h with
    | port ptr f la o q h1 h2 h3 =>
      rcases hcaps ptr _ h1 with ⟨e1, e2⟩ | h1'
      · rw [e1]; exact hc.io f la o q e2.symm h2 h3
      · exact hp.io _ _ _ (.port ptr f la o q h1' h2 h3)
    | ctl ptr q h1 =>
      rcases hcaps ptr _ h1 with ⟨e1, e2⟩ | h1'
      · rw [e1]; exact hc.ioCtl e2.symm q
      · exact hp.io _ _ _ (.ctl ptr q h1')

end

end Fl4Proofs.P4
