/-
P4 (DESIGN.md §9), S2b, AArch64: **`resetUntypedCap` keeps "the slot holds `untypedCap dev base sz _`"** (every
outcome). After a reset the invocation re-reads the Untyped cap (`invokeUntypedWith`'s `getCap srcSlot`), so its form
must survive: memory writes and preemption points do not touch the heap, `detype` can only delete the holder, and
the reset's `setCap` writes `untypedCap dev base sz _` again. A state-invariant triple `KV` / `KVE` (no integrity part)
carries `CapOk` through the same structure as `PIVE`. No premises.
-/
import Fl4ProofsA64.P4.AcUtReset2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z]

/-- The slot's cap, if any, is `untypedCap dev base sz _`. -/
def CapOk (slot : CslotPtr) (dev : Bool) (base : ObjRef) (sz : Nat) (σ : State Z) : Prop :=
  ∀ c, capsOfState σ slot = some c → ∃ f, c = .untypedCap dev base sz f

theorem CapOk.of_kheap {slot : CslotPtr} {dev : Bool} {base : ObjRef} {sz : Nat} {σ σ' : State Z}
    (h : σ'.kheap = σ.kheap) (hK : CapOk slot dev base sz σ) : CapOk slot dev base sz σ' := by
  intro c hc
  rw [capsOfState_of_kheap h] at hc
  exact hK c hc

/-- What the reset keeps: the slot's cap form, and the current domain. -/
def ResetInv (slot : CslotPtr) (dev : Bool) (base : ObjRef) (sz : Nat) (d : Domain) (σ : State Z) : Prop :=
  CapOk slot dev base sz σ ∧ σ.curDomain = d

theorem ResetInv.of_keep {slot : CslotPtr} {dev : Bool} {base : ObjRef} {sz : Nat} {d : Domain} {σ σ' : State Z}
    (h : σ'.kheap = σ.kheap) (hd : σ'.curDomain = σ.curDomain) (hK : ResetInv slot dev base sz d σ) :
    ResetInv slot dev base sz d σ' := ⟨hK.1.of_kheap h, hd.trans hK.2⟩

abbrev KV (K : State Z → Prop) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ, K σ → ∀ y ∈ (m σ).1, K y.2

theorem KV.bind {K : State Z → Prop} {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : KV K m)
    (h2 : ∀ a, KV K (f a)) : KV K (m >>= f) := by
  intro s hs y hy
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  exact h2 z.1 z.2 (h1 s hs z hz) y hy'

theorem KV.pure {K : State Z → Prop} {α : Type} (a : α) : KV K (Pure.pure a : SMonad Z α) := by
  intro s hs y hy
  have : y = (a, s) := hy
  subst this; exact hs

theorem KV.ite {K : State Z → Prop} {α : Type} (c : Prop) [Decidable c] {m1 m2 : SMonad Z α} (h1 : c → KV K m1)
    (h2 : ¬ c → KV K m2) : KV K (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem KV.keep {K : State Z → Prop} {α : Type} {m : SMonad Z α}
    (hk : ∀ σ y, y ∈ (m σ).1 → y.2.kheap = σ.kheap ∧ y.2.curDomain = σ.curDomain)
    (hK : ∀ σ σ' : State Z, σ'.kheap = σ.kheap → σ'.curDomain = σ.curDomain → K σ → K σ') : KV K m :=
  fun s hs y hy => hK s y.2 (hk s y hy).1 (hk s y hy).2 hs

theorem KV.when {K : State Z → Prop} (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : c → KV K m) :
    KV K (NonDet.when c m) := by
  unfold NonDet.when
  exact KV.ite c h fun _ => KV.pure ()

theorem KV.unless {K : State Z → Prop} (c : Prop) [Decidable c] {m : SMonad Z Unit} (h : ¬ c → KV K m) :
    KV K (NonDet.unless c m) := by
  unfold NonDet.unless
  exact KV.ite c (fun _ => KV.pure ()) h

abbrev KVE (K : State Z → Prop) {ε α : Type} (m : NonDetE (State Z) ε α) : Prop :=
  ∀ σ, K σ → ∀ y ∈ (m σ).1, K y.2

theorem KVE.liftE {K : State Z → Prop} {ε α : Type} {m : SMonad Z α} (h : KV K m) :
    KVE K (NonDetE.liftE m : NonDetE (State Z) ε α) := by
  intro s hs y hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  exact h s hs (a, s') ha

theorem KVE.returnOk {K : State Z → Prop} {ε α : Type} (a : α) : KVE K (NonDetE.returnOk a : NonDetE (State Z) ε α) := by
  intro s hs y hy
  have := returnOkE_mem hy
  subst this; exact hs

theorem KVE.throwError {K : State Z → Prop} {ε α : Type} (e : ε) : KVE K (NonDetE.throwError e : NonDetE (State Z) ε α) := by
  intro s hs y hy
  have := throwE_mem hy
  subst this; exact hs

theorem KVE.bind {K : State Z → Prop} {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β}
    (h1 : KVE K m) (h2 : ∀ a, KVE K (f a)) : KVE K (m >>= f) := by
  intro s hs y hy
  rcases bindE_mem hy with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
  · exact h2 a s' (h1 s hs _ h1') y h2'
  · subst h2'; exact h1 s hs _ h1'

theorem KVE.bind_ret {K : State Z → Prop} {ε α β : Type} {a : α} {f : α → NonDetE (State Z) ε β} (h : KVE K (f a)) :
    KVE K (NonDetE.returnOk a >>= f) := fun σ hs y hy => h σ hs y (bindE_ret hy)

theorem KVE.ite {K : State Z → Prop} {ε α : Type} (c : Prop) [Decidable c] {m1 m2 : NonDetE (State Z) ε α}
    (h1 : c → KVE K m1) (h2 : ¬ c → KVE K m2) : KVE K (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem KVE.whenE {K : State Z → Prop} {ε : Type} (c : Prop) [Decidable c] {m : NonDetE (State Z) ε Unit}
    (h : c → KVE K m) : KVE K (NonDetE.whenE c m) := by
  unfold NonDetE.whenE
  exact KVE.ite c h fun _ => KVE.returnOk _

theorem KVE.mapMEx {K : State Z → Prop} {ε α β : Type} {f : α → NonDetE (State Z) ε β} :
    ∀ l : List α, (∀ a ∈ l, KVE K (f a)) → KVE K (NonDetE.mapMEx f l)
  | [], _ => KVE.returnOk _
  | a :: l, h => KVE.bind (h a (List.mem_cons_self ..)) fun _ =>
      KVE.mapMEx l fun b hb => h b (List.mem_cons_of_mem _ hb)

/-! ### Atoms that leave the heap alone -/

theorem doMachineOp_kheap {α : Type} {mop : NonDet MachineState α} {σ : State Z} {x : α × State Z}
    (h : x ∈ ((doMachineOp mop : SMonad Z α) σ).1) : x.2.kheap = σ.kheap ∧ x.2.curDomain = σ.curDomain := by
  obtain ⟨ms', e, -⟩ := doMachineOp_mem h
  rw [e]; exact ⟨rfl, rfl⟩

theorem doExtOp_kheap (eop : DetExtMonad Unit) {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((doExtendedOp eop : SMonad Z Unit) σ).1) : x.2.kheap = σ.kheap ∧ x.2.curDomain = σ.curDomain := by
  obtain ⟨e, rfl⟩ := doExtendedOp_mem h
  exact ⟨rfl, rfl⟩

theorem KV.gets' {K : State Z → Prop} {α : Type} (f : State Z → α) : KV K (NonDet.gets f : SMonad Z α) := by
  intro s hs y hy
  have : y = (f s, s) := hy
  subst this; exact hs

theorem KV.modify' {K : State Z → Prop} (f : State Z → State Z)
    (hk : ∀ s, (f s).kheap = s.kheap ∧ (f s).curDomain = s.curDomain)
    (hK : ∀ σ σ' : State Z, σ'.kheap = σ.kheap → σ'.curDomain = σ.curDomain → K σ → K σ') :
    KV K (NonDet.modify f : SMonad Z Unit) := by
  intro s hs y hy
  have : y = ((), f s) := hy
  subst this
  exact hK s _ (hk s).1 (hk s).2 hs

theorem KV.getsThe' {K : State Z → Prop} {α : Type} (f : State Z → Option α) : KV K (NonDet.getsThe f : SMonad Z α) := by
  intro s hs x hx
  unfold NonDet.getsThe at hx
  cases hf : f s with
  | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
  | some a =>
    simp [hf, NonDet.assertOpt, NonDet.pure] at hx
    subst hx; exact hs

theorem KV.selectF' {K : State Z → Prop} {α : Type} (S : Set α × Prop) : KV K (NonDet.selectF S : SMonad Z α) := by
  intro s hs x hx
  obtain ⟨-, hx2⟩ := hx
  have : x = (x.1, s) := by rw [← hx2]
  rw [this]; exact hs

variable {K : State Z → Prop} (hK : ∀ σ σ' : State Z, σ'.kheap = σ.kheap → σ'.curDomain = σ.curDomain → K σ → K σ')
include hK

theorem updateTimeStamp_kv : KV K (updateTimeStamp : SMonad Z Unit) := by
  unfold updateTimeStamp
  refine KV.bind (KV.gets' _) fun _ => KV.bind (KV.keep (fun σ y hy => doMachineOp_kheap hy) hK) fun _ =>
    KV.bind (KV.pure _) fun _ => KV.bind (KV.modify' _ (fun _ => ⟨rfl, rfl⟩) hK) fun _ =>
    KV.bind (KV.modify' _ (fun _ => ⟨rfl, rfl⟩) hK) fun _ => KV.bind (KV.gets' _) fun _ =>
    KV.when _ fun _ => KV.ite _ (fun _ => KV.modify' _ (fun _ => ⟨rfl, rfl⟩) hK) (fun _ => KV.modify' _ (fun _ => ⟨rfl, rfl⟩) hK)

theorem preemptionPoint_kve : KVE K (preemptionPoint : PMonad Z Unit) := by
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (KV.keep (fun σ y hy => doExtOp_kheap _ hy) hK)) fun _ => ?_
  unfold Fl4SpecA64.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  refine KVE.bind (KVE.liftE (KV.keep (fun σ y hy => doExtOp_kheap _ hy) hK)) fun _ =>
    KVE.bind (KVE.liftE (updateTimeStamp_kv hK)) fun _ =>
    KVE.bind (KVE.liftE (KV.keep (fun σ y hy => doMachineOp_kheap hy) hK)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _

end

end Fl4ProofsA64.P4
