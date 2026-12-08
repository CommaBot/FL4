/-
P4 (DESIGN.md §9), S2f, AArch64: **the recursive delete and revoke** (`rec_del`, `cap_delete`, `cap_revoke`; l4v
`rec_del_respects`, `rec_del_pas_refined`, `cap_revoke_respects'`), over any finaliser `Fn` that is `FinOk`.

* `FinOk aag K Fn`: finalising the cap read from a slot of the subject's objects, with the finality the spec computes,
  keeps `Integrity`, `PasRefined` and `K`; the remainder is null or a Zombie whose policy edges are in the policy, and
  the clean-up cap names only the subject's IRQs.
* `FinStable aag K`: the loop invariant `K` is kept by the cap writes of the recursion itself. `K` is where the facts a
  finaliser reads about *intermediate* states live (queue / link consistency); `K := True` is stable
  (`FinStable.trivial`). Neither is a premise of an entry theorem: the finaliser instance discharges both.

No premises.
-/
import Fl4Proofs.P4.AcFinEmpty
import Fl4Proofs.P4.AcInvA

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-- The remainders a finaliser may leave in a slot. -/
def ZombieOrNull (c : Cap) : Prop := c = .nullCap ∨ ∃ p b n, c = .zombie p b n

/-- The finaliser keeps `Integrity`, `PasRefined` and `K` (module docstring). -/
def FinOk (aag : PASX L) (K : State Unit → Prop) (Fn : FinFn) : Prop :=
  ∀ (cap : Cap) (σ : State Unit) (slot : CslotPtr), PasRefined aag σ → K σ → HolderOkA σ slot.1 →
    capsOfState σ slot = some cap →
    aag.objAbs slot.1 = aag.subject →
    ∀ x ∈ (Fn cap (decide (isFinalCap' cap σ)) σ).1,
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧
        CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2

/-- `getCap` succeeds only in a TCB or a well-formed CNode. -/
theorem getCap_holder {σ : State Unit} {ptr : CslotPtr} {y : Cap × State Unit}
    (h : y ∈ ((getCap ptr : SMonad Unit Cap) σ).1) : HolderOkA σ ptr.1 := by
  obtain ⟨oref, cref⟩ := ptr
  unfold getCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | cnode sz cn =>
    dsimp only at h1
    obtain ⟨y2, hy2, -⟩ := bind_mem h1
    exact Or.inr ⟨sz, cn, hk, hy2.1⟩
  | tcb t => exact Or.inl ⟨t, hk⟩
  | _ =>
    dsimp only at h1
    obtain ⟨y3, hy3, -⟩ := bind_mem h1
    simp [NonDet.fail] at hy3

/-- `K` is kept by the recursion's own cap writes. -/
structure FinStable (aag : PASX L) (K : State Unit → Prop) : Prop where
  setCap : ∀ σ c slot x, PasRefined aag σ → K σ → ZombieOrNull c → aag.objAbs slot.1 = aag.subject →
    x ∈ ((setCap c slot : SMonad Unit Unit) σ).1 → K x.2
  empty : ∀ σ slot cl x, PasRefined aag σ → K σ → aag.objAbs slot.1 = aag.subject →
    x ∈ ((emptySlot slot cl : SMonad Unit Unit) σ).1 → K x.2
  swap : ∀ σ s1 s2 x, PasRefined aag σ → K σ → aag.objAbs s1.1 = aag.subject → aag.objAbs s2.1 = aag.subject →
    x ∈ ((capSwapForDelete s1 s2 : SMonad Unit Unit) σ).1 → K x.2
  preempt : ∀ σ y, K σ → y ∈ ((preemptionPoint : PMonad Unit Unit) σ).1 → K y.2

theorem FinStable.trivial : FinStable aag (fun _ => True) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => True.intro, fun _ _ _ _ _ _ _ _ => True.intro,
    fun _ _ _ _ _ _ _ _ _ => True.intro, fun _ _ _ _ => True.intro⟩

/-- The common postcondition. -/
def FinPost (aag : PASX L) (K : State Unit → Prop) (σ σ' : State Unit) : Prop :=
  Integrity aag σ σ' ∧ PasRefined aag σ' ∧ K σ'

theorem FinPost.refl {K : State Unit → Prop} {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ) :
    FinPost aag K σ σ := ⟨Integrity.refl _ _, hp, hk⟩

theorem FinPost.trans {K : State Unit → Prop} {σ σ' σ'' : State Unit} (h1 : FinPost aag K σ σ')
    (h2 : FinPost aag K σ' σ'') : FinPost aag K σ σ'' := ⟨Integrity.trans h1.1 h2.1, h2.2⟩

/-- A Zombie in a slot of the subject's objects may only name the subject's objects. -/
theorem CapPolicyOk.zombie_owned {σ : State Unit} (hp : PasRefined aag σ) {x p : ObjRef} {b : Option Nat} {n : Nat}
    (h : CapPolicyOk aag σ x (.zombie p b n)) (hx : aag.objAbs x = aag.subject) : aag.objAbs p = aag.subject := by
  have := h.objs .control p (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred])
  rw [hx] at this
  exact (hp.wf.1 _ this).symm

theorem CapPolicyOk.zombie_of_owned {σ : State Unit} (hp : PasRefined aag σ) {x p : ObjRef} {b : Option Nat} {n : Nat}
    (hx : aag.objAbs x = aag.subject) (ho : aag.objAbs p = aag.subject) : CapPolicyOk aag σ x (.zombie p b n) where
  objs a o hoo _ := by
    have : o = p := by simpa [objRefsAc, objRefs] using hoo
    rw [this, hx, ho]; exact hp.wf.2.1 _
  untyped o h := by simp [untypedRange] at h
  reply r r' rep t a hc := by cases hc
  replyLbl r r' hc := by cases hc
  replyGrantOk r r' hc _ := by cases hc
  asid a asid hc := by cases hc
  irq i h := by simp [capIrqsControlled] at h
  io f l o q hc := by cases hc
  ioCtl hc := by cases hc

/-- Every outcome of `recDelG Fn` satisfies `P` when `P` is closed under one step (x86 P3 has `rd_of_FG`, not the induction form). -/
theorem rd_inductG {Fn : FinFn} (P : RecDelCall → State Unit → Except Unit (Bool × Cap) × State Unit → Prop)
    (hstep : ∀ c σ y, y ∈ ((recDelFG Fn (fun c' σ' => ({z | P c' σ' z}, True)) c).run σ).1 → P c σ y)
    {c : RecDelCall} {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit} (hy : RDG Fn c σ y) : P c σ y := by
  let f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)) := fun c' σ' => ({z | P c' σ' z}, True)
  have hf : ∀ k t, RDFG Fn f k t ≤ f k t := fun k t => ⟨fun z hz => hstep k t z hz, fun _ => trivial⟩
  exact (lfp_le_prefixed _ f hf c σ).1 hy

/-- What a `rec_del` call asks of its arguments. -/
def RdPre (aag : PASX L) : RecDelCall → Prop
  | .cTEDeleteCall slot _ => aag.objAbs slot.1 = aag.subject
  | .finaliseSlotCall slot _ => aag.objAbs slot.1 = aag.subject
  | .reduceZombieCall cap slot _ => aag.objAbs slot.1 = aag.subject ∧
      ∀ p b n, cap = .zombie p b n → aag.objAbs p = aag.subject

/-- What a successful call returns. -/
def RdRes (aag : PASX L) : RecDelCall → Except Unit (Bool × Cap) → Prop
  | .finaliseSlotCall _ _, .ok v => CleanupOk aag v.2
  | _, _ => True

/-- The induction statement of `rec_del`. -/
def RdGood (aag : PASX L) (K : State Unit → Prop) (c : RecDelCall) (σ : State Unit)
    (y : Except Unit (Bool × Cap) × State Unit) : Prop :=
  PasRefined aag σ → K σ → RdPre aag c → FinPost aag K σ y.2 ∧ RdRes aag c y.1

section
variable {K : State Unit → Prop} {Fn : FinFn}

theorem preemptionPoint_fin (hS : FinStable aag K) {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ)
    {y : Except Unit Unit × State Unit} (h : y ∈ ((preemptionPoint : PMonad Unit Unit) σ).1) : FinPost aag K σ y.2 := by
  obtain ⟨I, P⟩ := preemptionPoint_pive (aag := aag) σ hp y h
  exact ⟨I, P, hS.preempt σ y hk h⟩

/-- One unfolding of `rec_del`, the recursive calls being good. -/
theorem recDel_step (hF : FinOk aag K Fn) (hS : FinStable aag K) (c : RecDelCall) (σ : State Unit)
    (y : Except Unit (Bool × Cap) × State Unit)
    (hy : y ∈ (recDelFG Fn (fun c' σ' => ({z | RdGood aag K c' σ' z}, True)) c σ).1) : RdGood aag K c σ y := by
  intro hp hk hpre
  cases c with
  | cTEDeleteCall slot exposed =>
    unfold recDelFG withoutPreemption at hy
    rcases bindE_mem hy with ⟨a, s1, h1, hy1⟩ | ⟨e, s1, h1, rfl⟩
    · obtain ⟨F1, R1⟩ := (show RdGood aag K (.finaliseSlotCall slot exposed) σ (.ok a, s1) from h1) hp hk hpre
      obtain ⟨success, cl⟩ := a
      rcases bindE_mem hy1 with ⟨u, s2, h2, hy2⟩ | ⟨e, s2, h2, -⟩
      · obtain ⟨u', s2', h2', e2⟩ := liftE_mem h2
        cases e2
        have F2 : FinPost aag K s1 s2 := by
          unfold NonDet.when at h2'
          split at h2'
          · obtain ⟨I, P⟩ := emptySlot_fin F1.2.1 hpre R1 h2'
            exact ⟨I, P, hS.empty _ _ _ _ F1.2.1 F1.2.2 hpre h2'⟩
          · have e : (u', s2) = ((), s1) := h2'
            cases e
            exact FinPost.refl F1.2.1 F1.2.2
        have e := returnOkE_mem hy2
        subst e
        exact ⟨F1.trans F2, True.intro⟩
      · obtain ⟨_, _, _, e2⟩ := liftE_mem h2
        cases e2
    · exact ⟨((show RdGood aag K (.finaliseSlotCall slot exposed) σ (.error e, s1) from h1) hp hk hpre).1, True.intro⟩
  | finaliseSlotCall slot exposed =>
    have hown : aag.objAbs slot.1 = aag.subject := hpre
    unfold recDelFG withoutPreemption at hy
    rcases bindE_mem hy with ⟨cap, s1, h1, hy1⟩ | ⟨e, s1, h1, -⟩
    swap
    · obtain ⟨_, _, _, e2⟩ := liftE_mem h1; cases e2
    obtain ⟨cap', s1', h1', e1⟩ := liftE_mem h1
    cases e1
    have hholder := getCap_holder h1'
    obtain ⟨hcap, es⟩ := getCap_memC h1'
    dsimp only at hcap es
    subst es
    by_cases hnull : cap = .nullCap
    · rw [if_pos hnull] at hy1
      have e := returnOkE_mem hy1
      subst e
      exact ⟨FinPost.refl hp hk, CleanupOk.null⟩
    rw [if_neg hnull] at hy1
    rcases bindE_mem hy1 with ⟨fin, s2, h2, hy2⟩ | ⟨e, s2, h2, -⟩
    swap
    · obtain ⟨_, _, _, e2⟩ := liftE_mem h2; cases e2
    obtain ⟨fin', s2', h2', e2⟩ := liftE_mem h2
    cases e2
    have e2' : (fin, s2) = (decide (isFinalCap' cap s1), s1) := h2'
    cases e2'
    rcases bindE_mem hy2 with ⟨res, s3, h3, hy3⟩ | ⟨e, s3, h3, -⟩
    swap
    · obtain ⟨_, _, _, e3⟩ := liftE_mem h3; cases e3
    obtain ⟨res', s3', h3', e3⟩ := liftE_mem h3
    cases e3
    obtain ⟨I3, P3, K3, Z3, C3, CL3⟩ := hF cap _ slot hp hk hholder hcap hown _ h3'
    have F3 : FinPost aag K s1 s3 := ⟨I3, P3, K3⟩
    obtain ⟨rem, cl⟩ := res
    dsimp only at Z3 C3 CL3 hy3
    by_cases hrm : capRemoveable rem slot
    · rw [if_pos hrm] at hy3
      have e := returnOkE_mem hy3
      subst e
      exact ⟨F3, CL3⟩
    rw [if_neg hrm] at hy3
    -- the write of the remainder, shared by both remaining branches
    have write : ∀ (u : Unit) (s4 : State Unit),
        (Except.ok u, s4) ∈ ((NonDetE.liftE (setCap rem slot) : PMonad Unit Unit) s3).1 → FinPost aag K s3 s4 := by
      intro u s4 h4
      obtain ⟨u', s4', h4', e4⟩ := liftE_mem h4
      cases e4
      obtain ⟨p, cref⟩ := slot
      obtain ⟨I4, P4, -⟩ := setCap_step P3 hown C3 h4'
      exact ⟨I4, P4, hS.setCap _ _ _ _ P3 K3 Z3 hown h4'⟩
    by_cases hcy : capCyclicZombie rem slot ∧ ¬ exposed = true
    · rw [if_pos hcy] at hy3
      rcases bindE_mem hy3 with ⟨u, s4, h4, hy4⟩ | ⟨e, s4, h4, -⟩
      swap
      · obtain ⟨_, _, _, e4⟩ := liftE_mem h4; cases e4
      have e := returnOkE_mem hy4
      subst e
      exact ⟨F3.trans (write u s4 h4), CleanupOk.null⟩
    rw [if_neg hcy] at hy3
    rcases bindE_mem hy3 with ⟨u, s4, h4, hy4⟩ | ⟨e, s4, h4, -⟩
    swap
    · obtain ⟨_, _, _, e4⟩ := liftE_mem h4; cases e4
    have F4 := F3.trans (write u s4 h4)
    have hz : RdPre aag (.reduceZombieCall rem slot exposed) := by
      refine ⟨hown, fun p b n e => ?_⟩
      subst e
      exact C3.zombie_owned P3 hown
    rcases bindE_mem hy4 with ⟨v, s5, h5, hy5⟩ | ⟨e, s5, h5, rfl⟩
    swap
    · have F5 := ((show RdGood aag K (.reduceZombieCall rem slot exposed) s4 (.error e, s5) from h5)
        F4.2.1 F4.2.2 hz).1
      exact ⟨F4.trans F5, True.intro⟩
    have F5 := F4.trans ((show RdGood aag K (.reduceZombieCall rem slot exposed) s4 (.ok v, s5) from h5)
      F4.2.1 F4.2.2 hz).1
    rcases bindE_mem hy5 with ⟨u6, s6, h6, hy6⟩ | ⟨e, s6, h6, rfl⟩
    swap
    · exact ⟨F5.trans (preemptionPoint_fin hS F5.2.1 F5.2.2 h6), True.intro⟩
    have F6 := F5.trans (preemptionPoint_fin hS F5.2.1 F5.2.2 h6)
    obtain ⟨F7, R7⟩ := (show RdGood aag K (.finaliseSlotCall slot exposed) s6 y from hy6) F6.2.1 F6.2.2 hown
    exact ⟨F6.trans F7, R7⟩
  | reduceZombieCall cap slot exposed =>
    obtain ⟨hown, hz⟩ := hpre
    have failCase : y ∈ ((NonDetE.liftE NonDet.fail : PMonad Unit (Bool × Cap)) σ).1 →
        FinPost aag K σ y.2 ∧ RdRes aag (.reduceZombieCall cap slot exposed) y.1 := by
      intro h
      obtain ⟨a, s', ha, -⟩ := liftE_mem h
      simp [NonDet.fail] at ha
    cases cap
    case zombie ptr bits num =>
      cases num with
      | zero => cases exposed <;> exact failCase hy
      | succ n =>
        have hptr : aag.objAbs ptr = aag.subject := hz _ _ _ rfl
        cases exposed with
        | false =>
          unfold recDelFG withoutPreemption at hy
          rcases bindE_mem hy with ⟨cn, s1, h1, hy1⟩ | ⟨e, s1, h1, -⟩
          swap
          · have := returnOkE_mem h1; cases this
          have e1 := returnOkE_mem h1
          cases e1
          rcases bindE_mem hy1 with ⟨u, s2, h2, hy2⟩ | ⟨e, s2, h2, -⟩
          swap
          · unfold NonDetE.assertE at h2
            obtain ⟨_, _, _, e2⟩ := liftE_mem h2; cases e2
          unfold NonDetE.assertE at h2
          obtain ⟨a2, s2', h2', e2⟩ := liftE_mem h2
          cases e2
          obtain ⟨-, e2'⟩ := h2'
          cases e2'
          rcases bindE_mem hy2 with ⟨u3, s3, h3, hy3⟩ | ⟨e, s3, h3, -⟩
          swap
          · obtain ⟨_, _, _, e3⟩ := liftE_mem h3; cases e3
          obtain ⟨u3', s3', h3', e3⟩ := liftE_mem h3
          cases e3
          have hcn : aag.objAbs (firstCslotOf (.zombie ptr bits (n + 1))).1 = aag.subject := hptr
          obtain ⟨I, P⟩ := capSwapForDelete_fin hp hcn hown h3'
          have e := returnOkE_mem hy3
          subst e
          exact ⟨⟨I, P, hS.swap _ _ _ _ hp hk hcn hown h3'⟩, True.intro⟩
        | true =>
          unfold recDelFG withoutPreemption at hy
          rcases bindE_mem hy with ⟨es, s1, h1, hy1⟩ | ⟨e, s1, h1, -⟩
          swap
          · have := returnOkE_mem h1; cases this
          have e1 := returnOkE_mem h1
          cases e1
          have hend : RdPre aag (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) := hptr
          rcases bindE_mem hy1 with ⟨v, s2, h2, hy2⟩ | ⟨e, s2, h2, rfl⟩
          swap
          · exact ⟨((show RdGood aag K (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ
              (.error e, s2) from h2) hp hk hend).1, True.intro⟩
          have F2 := ((show RdGood aag K (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ
            (.ok v, s2) from h2) hp hk hend).1
          rcases bindE_mem hy2 with ⟨nc, s3, h3, hy3⟩ | ⟨e, s3, h3, -⟩
          swap
          · obtain ⟨_, _, _, e3⟩ := liftE_mem h3; cases e3
          obtain ⟨nc', s3', h3', e3⟩ := liftE_mem h3
          cases e3
          obtain ⟨-, es3⟩ := getCap_memC h3'
          dsimp only at es3
          subst es3
          dsimp only at hy3
          by_cases hn : nc = .zombie ptr bits (n + 1)
          · rw [if_pos hn] at hy3
            rcases bindE_mem hy3 with ⟨u4, s4, h4, hy4⟩ | ⟨e, s4, h4, -⟩
            swap
            · obtain ⟨_, _, _, e4⟩ := liftE_mem h4; cases e4
            obtain ⟨u4', s4', h4', e4⟩ := liftE_mem h4
            cases e4
            obtain ⟨p, cref⟩ := slot
            obtain ⟨I, P, -⟩ := setCap_step F2.2.1 hown
              (CapPolicyOk.zombie_of_owned (b := bits) (n := n) F2.2.1 hown hptr) h4'
            have F4 : FinPost aag K s3 s4 :=
              ⟨I, P, hS.setCap _ _ _ _ F2.2.1 F2.2.2 (Or.inr ⟨_, _, _, rfl⟩) hown h4'⟩
            have e := returnOkE_mem hy4
            subst e
            exact ⟨F2.trans F4, True.intro⟩
          · rw [if_neg hn] at hy3
            unfold NonDetE.assertE at hy3
            rcases bindE_mem hy3 with ⟨u4, s4, h4, hy4⟩ | ⟨e, s4, h4, -⟩
            swap
            · obtain ⟨_, _, _, e4⟩ := liftE_mem h4; cases e4
            obtain ⟨a4, s4', h4', e4⟩ := liftE_mem h4
            cases e4
            obtain ⟨-, e4'⟩ := h4'
            cases e4'
            have e := returnOkE_mem hy4
            subst e
            exact ⟨F2, True.intro⟩
    all_goals (cases exposed <;> exact failCase hy)

/-- **`rec_del`** over a good finaliser. -/
theorem recDel_fin (hF : FinOk aag K Fn) (hS : FinStable aag K) {c : RecDelCall} {σ : State Unit}
    {y : Except Unit (Bool × Cap) × State Unit} (hy : RDG Fn c σ y) : RdGood aag K c σ y :=
  rd_inductG (RdGood aag K) (fun c σ y h => recDel_step hF hS c σ y h) hy

/-- **`cap_delete`**. -/
theorem capDelete_fin (hF : FinOk aag K Fn) (hS : FinStable aag K) {slot : CslotPtr} {σ : State Unit}
    (hp : PasRefined aag σ) (hk : K σ) (hown : aag.objAbs slot.1 = aag.subject)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (capDeleteG Fn slot σ).1) : FinPost aag K σ y.2 := by
  unfold capDeleteG at hy
  rcases bindE_mem hy with ⟨v, s1, h1, hy1⟩ | ⟨e, s1, h1, rfl⟩
  · have F1 := (recDel_fin hF hS (show RDG Fn _ σ (.ok v, s1) from h1) hp hk hown).1
    have e := returnOkE_mem hy1
    subst e
    exact F1
  · exact (recDel_fin hF hS (show RDG Fn _ σ (.error e, s1) from h1) hp hk hown).1

end

/-- A descendant of a slot of the subject's objects is in the subject's objects. -/
theorem PasRefined.descendant_owned {σ : State Unit} (hp : PasRefined aag σ) {p q : CslotPtr}
    (h : q ∈ descendantsOf p σ.cdt) (hown : aag.objAbs p.1 = aag.subject) : aag.objAbs q.1 = aag.subject := by
  have h' : Relation.TransGen (fun a b => σ.cdt b = some a) p q := h
  induction h' with
  | single h1 => exact hp.cdt_child_owned h1 hown
  | tail _ h1 ih => exact hp.cdt_child_owned h1 (ih ‹_›)

theorem selectExt_inv {D : Type} {a : State DetExt → D} {A : Set D} {σ : State Unit} {x : D × State Unit}
    (h : x ∈ (selectExt (Z := Unit) a A σ).1) : x.1 ∈ A ∧ x.2 = σ := by
  unfold selectExt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have s2 : y2.2 = σ := hy2.2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hm, e3⟩ := hy3
  subst e3
  have e := pure_mem h3
  subst e
  exact ⟨hm, s2⟩

/-- The induction statement of `cap_revoke`. -/
def CrGood (aag : PASX L) (K : State Unit → Prop) (slot : CslotPtr) (σ : State Unit)
    (y : Except Unit Unit × State Unit) : Prop :=
  PasRefined aag σ → K σ → aag.objAbs slot.1 = aag.subject → FinPost aag K σ y.2

/-- **`cap_revoke`** over a good finaliser. -/
theorem capRevoke_fin {K : State Unit → Prop} {Fn : FinFn} (hF : FinOk aag K Fn) (hS : FinStable aag K)
    {slot : CslotPtr} {σ : State Unit} (hp : PasRefined aag σ) (hk : K σ) (hown : aag.objAbs slot.1 = aag.subject)
    {y : Except Unit Unit × State Unit} (hy : y ∈ (capRevokeG (capDeleteG Fn) slot σ).1) :
    FinPost aag K σ y.2 := by
  let f : CslotPtr → NonDet (State Unit) (Except Unit Unit) := fun c' σ' => ({z | CrGood aag K c' σ' z}, True)
  have hf : ∀ k t, capRevokeFG (capDeleteG Fn) f k t ≤ f k t := by
    intro sl s
    refine ⟨fun z hz => ?_, fun _ => True.intro⟩
    show CrGood aag K sl s z
    intro hp hk hown
    unfold capRevokeFG withoutPreemption at hz
    rcases bindE_mem hz with ⟨cap, s1, h1, hz1⟩ | ⟨e, s1, h1, -⟩
    swap
    · obtain ⟨_, _, _, e1⟩ := liftE_mem h1; cases e1
    obtain ⟨c', s1', h1', e1⟩ := liftE_mem h1
    cases e1
    obtain ⟨-, es⟩ := getCap_memC h1'
    dsimp only at es
    subst es
    rcases bindE_mem hz1 with ⟨cdt, s2, h2, hz2⟩ | ⟨e, s2, h2, -⟩
    swap
    · obtain ⟨_, _, _, e2⟩ := liftE_mem h2; cases e2
    obtain ⟨cdt', s2', h2', e2⟩ := liftE_mem h2
    cases e2
    have e2' : (cdt, s2) = (s1.cdt, s1) := h2'
    cases e2'
    rcases bindE_mem hz2 with ⟨ds, s3, h3, hz3⟩ | ⟨e, s3, h3, -⟩
    swap
    · have := returnOkE_mem h3; cases this
    have e3 := returnOkE_mem h3
    cases e3
    unfold NonDetE.whenE at hz3
    split at hz3
    swap
    · have e := returnOkE_mem hz3
      subst e
      exact FinPost.refl hp hk
    rcases bindE_mem hz3 with ⟨child, s4, h4, hz4⟩ | ⟨e, s4, h4, -⟩
    swap
    · obtain ⟨_, _, _, e4⟩ := liftE_mem h4; cases e4
    obtain ⟨child', s4', h4', e4⟩ := liftE_mem h4
    cases e4
    obtain ⟨hch, es4⟩ := selectExt_inv h4'
    dsimp only at hch es4
    subst es4
    have hco := hp.descendant_owned hch hown
    rcases bindE_mem hz4 with ⟨cc, s5, h5, hz5⟩ | ⟨e, s5, h5, -⟩
    swap
    · obtain ⟨_, _, _, e5⟩ := liftE_mem h5; cases e5
    obtain ⟨cc', s5', h5', e5⟩ := liftE_mem h5
    cases e5
    obtain ⟨-, es5⟩ := getCap_memC h5'
    dsimp only at es5
    subst es5
    rcases bindE_mem hz5 with ⟨u6, s6, h6, hz6⟩ | ⟨e, s6, h6, -⟩
    swap
    · unfold NonDetE.assertE at h6
      obtain ⟨_, _, _, e6⟩ := liftE_mem h6; cases e6
    unfold NonDetE.assertE at h6
    obtain ⟨a6, s6', h6', e6⟩ := liftE_mem h6
    cases e6
    obtain ⟨-, e6'⟩ := h6'
    cases e6'
    rcases bindE_mem hz6 with ⟨u7, s7, h7, hz7⟩ | ⟨e, s7, h7, rfl⟩
    swap
    · exact capDelete_fin hF hS hp hk hco h7
    have F7 := capDelete_fin hF hS hp hk hco h7
    rcases bindE_mem hz7 with ⟨u8, s8, h8, hz8⟩ | ⟨e, s8, h8, rfl⟩
    swap
    · exact F7.trans (preemptionPoint_fin hS F7.2.1 F7.2.2 h8)
    have F8 := F7.trans (preemptionPoint_fin hS F7.2.1 F7.2.2 h8)
    exact F8.trans ((show CrGood aag K sl s8 z from hz8) F8.2.1 F8.2.2 hown)
  exact (lfp_le_prefixed _ f hf slot σ).1 hy hp hk hown

end

end Fl4Proofs.P4
