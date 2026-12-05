/-
P3 (aarch64, A64-P3 S4 VCPU): **Standalone pure-spec lemmas for `fl4VcpuDetach` and `fl4VcpuEndRun`**.

Provides (matching `WS/handoff/s4-detach-stmt.lean` and `DelThrHookA`'s `hTd`/`hLink`):
- `fl4VcpuDetach_timeA`: `fl4VcpuDetach` keeps `machineState.timeState` and `machineState.lastMachineTime`
  (covering all `armCurrentVcpu` branches via `VcpuDelCommA.dissociateVcpuTcb_mem_iffA`).
- `fl4VcpuEndRun_keeps_bindA`: `fl4CancelRun` followed by `fl4VcpuEndRun` keeps `t.tcbArch.tcbVcpu`
  and `v.vcpuTcb`.

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuDelCommA
import Fl4ProofsA64.P3.VcpuPremisesA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## Section 1: Reflexive-transitive preservation of time + VCPU↔TCB bindings -/

private theorem nd_bind_mem_iffA {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β}
    {s : σ} {b : β} {s' : σ} :
    (b, s') ∈ ((m >>= f) s).1 ↔ ∃ a sm, (a, sm) ∈ (m s).1 ∧ (b, s') ∈ (f a sm).1 := by
  show (b, s') ∈ (NonDet.bind m f s).1 ↔ _; unfold NonDet.bind; simp

private theorem nd_bind2_mem_iffA {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β}
    {s : σ} {b : β} {s' : σ} :
    (b, s') ∈ (NonDet.bind m f s).1 ↔ ∃ a sm, (a, sm) ∈ (m s).1 ∧ (b, s') ∈ (f a sm).1 := by
  unfold NonDet.bind; simp

private theorem nd_assertOpt_mem_iffA {σ α : Type} {o : Option α} {a : α} {s s' : σ} :
    (a, s') ∈ (NonDet.assertOpt o s).1 ↔ o = some a ∧ s' = s := by
  cases o <;> simp [NonDet.assertOpt, NonDet.fail, NonDet.pure, eq_comm]

private theorem nd_getsThe_mem_iffA {σ α : Type} {f : σ → Option α} {s s' : σ} {a : α} :
    (a, s') ∈ (NonDet.getsThe f s).1 ↔ f s = some a ∧ s' = s := by
  unfold NonDet.getsThe; exact nd_assertOpt_mem_iffA

private theorem nd_pure_eqStateA {σ α : Type} {a b : α} {s s' : σ}
    (h : (b, s') ∈ ((pure a : NonDet σ α) s).1) : s' = s := by
  change (b, s') ∈ (NonDet.pure a s).1 at h
  unfold NonDet.pure at h; simp at h; exact h.2

private theorem nd_get_mem_iffA {σ : Type} {s a s' : σ} :
    (a, s') ∈ (NonDet.get s).1 ↔ a = s ∧ s' = s := by
  unfold NonDet.get; simp

private theorem nd_put_mem_iffA {σ : Type} {s0 s s' : σ} {u : Unit} :
    (u, s') ∈ (NonDet.put s0 s).1 ↔ u = () ∧ s' = s0 := by
  unfold NonDet.put; simp

private theorem nd_modify_mem_iffA {σ : Type} {f : σ → σ} {s s' : σ} {u : Unit} :
    (u, s') ∈ (NonDet.modify f s).1 ↔ u = () ∧ s' = f s := by
  unfold NonDet.modify; simp

private theorem nd_assert_mem_iffA {σ : Type} {P : Prop} {s s' : σ} {u : Unit} :
    (u, s') ∈ (NonDet.assert P s).1 ↔ u = () ∧ P ∧ s' = s := by
  unfold NonDet.assert; by_cases h : P <;> simp [h]

private theorem doMachineOp_mem_iff_aA {α : Type} {f : MachineMonad α} {σ σ' : State Unit} {a : α} :
    (a, σ') ∈ (doMachineOp (Z := Unit) f σ).1 ↔
      ∃ ms', (a, ms') ∈ (f σ.machineState).1 ∧ σ' = { σ with machineState := ms' } := by
  unfold doMachineOp
  rw [nd_bind_mem_iffA]; constructor
  · rintro ⟨ms, sm1, h1, h2⟩
    have h1' : ms = σ.machineState ∧ sm1 = σ := by unfold NonDet.gets at h1; simp at h1; exact h1
    obtain ⟨rfl, hsm1⟩ := h1'; subst sm1
    rw [nd_bind_mem_iffA] at h2; obtain ⟨⟨r, ms'⟩, sm2, h2a, h2b⟩ := h2
    have h2a' : (r, ms') ∈ (f σ.machineState).1 ∧ sm2 = σ := by unfold NonDet.selectF at h2a; simp at h2a; exact h2a
    obtain ⟨hfm, hsm2⟩ := h2a'; subst sm2
    rw [nd_bind_mem_iffA] at h2b; obtain ⟨_, sm3, h3, h4⟩ := h2b
    rw [nd_modify_mem_iffA] at h3; obtain ⟨-, rfl⟩ := h3
    have h4' : a = r ∧ σ' = { σ with machineState := ms' } := by
      change (a, σ') ∈ (NonDet.pure r { σ with machineState := ms' }).1 at h4
      unfold NonDet.pure at h4; simp at h4; exact h4
    obtain ⟨rfl, rfl⟩ := h4'; exact ⟨ms', hfm, rfl⟩
  · rintro ⟨ms', hfm, rfl⟩
    refine ⟨σ.machineState, σ, by unfold NonDet.gets; simp, ?_⟩
    rw [nd_bind_mem_iffA]
    refine ⟨(a, ms'), σ, by unfold NonDet.selectF; simp [hfm], ?_⟩
    rw [nd_bind_mem_iffA]
    exact ⟨(), { σ with machineState := ms' }, by rw [nd_modify_mem_iffA]; exact ⟨rfl, rfl⟩,
      by change (a, _) ∈ (NonDet.pure a _).1; unfold NonDet.pure; simp⟩

private theorem machineOpLift_timeA {f : MachineRestMonad Unit} {ms ms' : MachineState}
    (h : ((), ms') ∈ (machineOpLift f ms).1) :
    ms'.timeState = ms.timeState ∧ ms'.lastMachineTime = ms.lastMachineTime := by
  unfold machineOpLift machineRestLift at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨s0, sm0, h0, h⟩ := h
  have h0' : s0 = ms.machineStateRest ∧ sm0 = ms := by unfold NonDet.gets at h0; simp at h0; exact h0
  obtain ⟨rfl, hsm0⟩ := h0'; subst sm0
  rw [nd_bind_mem_iffA] at h; obtain ⟨⟨r, rest'⟩, sm1, h1, h⟩ := h
  have h1' : sm1 = ms := by unfold NonDet.selectF at h1; simp at h1; exact h1.2
  subst sm1
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm2, h2, h3⟩ := h
  rw [nd_modify_mem_iffA] at h2; obtain ⟨-, hsm2⟩ := h2; subst sm2
  have h3' : ms' = { ms with machineStateRest := rest' } := nd_pure_eqStateA h3
  subst ms'; exact ⟨rfl, rfl⟩

/-- Preserves `machineState.timeState`, `machineState.lastMachineTime`, and every TCB's `tcbVcpu`
and every VCPU's `vcpuTcb`. -/
def VcpuSpecKeepA (σ σ' : State Unit) : Prop :=
  σ'.machineState.timeState = σ.machineState.timeState ∧
  σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
  (∀ p x, σ.kheap p = some (.tcb x) → ∃ x', σ'.kheap p = some (.tcb x') ∧ x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu) ∧
  (∀ p v, σ.kheap p = some (.archObj (.vcpu v)) → ∃ v', σ'.kheap p = some (.archObj (.vcpu v')) ∧ v'.vcpuTcb = v.vcpuTcb) ∧
  σ'.curTime = σ.curTime

private theorem VcpuSpecKeepA.refl (σ : State Unit) : VcpuSpecKeepA σ σ :=
  ⟨rfl, rfl, fun _ x h => ⟨x, h, rfl⟩, fun _ v h => ⟨v, h, rfl⟩, rfl⟩

private theorem VcpuSpecKeepA.trans {σ1 σ2 σ3 : State Unit}
    (h1 : VcpuSpecKeepA σ1 σ2) (h2 : VcpuSpecKeepA σ2 σ3) : VcpuSpecKeepA σ1 σ3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun p x hx => let ⟨x', hx', ex⟩ := h1.2.2.1 p x hx; let ⟨x'', hx'', ex'⟩ := h2.2.2.1 p x' hx'
     ⟨x'', hx'', ex'.trans ex⟩,
   fun p v hv => let ⟨v', hv', ev⟩ := h1.2.2.2.1 p v hv; let ⟨v'', hv'', ev'⟩ := h2.2.2.2.1 p v' hv'
     ⟨v'', hv'', ev'.trans ev⟩,
   h2.2.2.2.2.trans h1.2.2.2.2⟩

private theorem VcpuSpecKeepA.of_eq {σ σ' : State Unit} (h : σ' = σ) : VcpuSpecKeepA σ σ' := by
  subst σ'; exact VcpuSpecKeepA.refl σ

private theorem setObject_eq_kheapA {p : ObjRef} {obj : KernelObject} {σ σ' : State Unit} {u : Unit}
    (h : (u, σ') ∈ (setObject (Z := Unit) p obj σ).1) :
    σ' = { σ with kheap := Function.update σ.kheap p (some obj) } := by
  unfold setObject getObject at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨ko, sm0, h0, h⟩ := h
  rw [nd_getsThe_mem_iffA] at h0; obtain ⟨-, hsm0⟩ := h0; subst hsm0
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm1, h1, h⟩ := h
  rw [nd_assert_mem_iffA] at h1; obtain ⟨-, -, hsm1⟩ := h1; subst hsm1
  rw [nd_bind_mem_iffA] at h; obtain ⟨s0, sm2, h2, h⟩ := h
  rw [nd_get_mem_iffA] at h2; obtain ⟨rfl, hsm2⟩ := h2; subst hsm2
  rw [nd_put_mem_iffA] at h; exact h.2

private theorem getVcpu_kheap_eqA {vc : ObjRef} {v : Vcpu} {σ σ' : State Unit}
    (h : (v, σ') ∈ (getVcpu (Z := Unit) vc σ).1) :
    σ.kheap vc = some (.archObj (.vcpu v)) ∧ σ' = σ := by
  unfold getVcpu NonDet.getsMap at h
  rw [nd_bind2_mem_iffA] at h; obtain ⟨m, sm', hm1, hm2⟩ := h
  have hm1' : m = vcpusOf σ ∧ sm' = σ := by unfold NonDet.gets at hm1; simp at hm1; exact hm1
  obtain ⟨rfl, hsm'⟩ := hm1'; subst sm'; rw [nd_assertOpt_mem_iffA] at hm2
  refine ⟨?_, hm2.2⟩
  have hv := hm2.1
  unfold vcpusOf optMap aobjsOf aobjOf vcpuOf at hv
  unfold optMap at hv
  cases hk : σ.kheap vc with
  | none => rw [hk] at hv; simp at hv
  | some ko' =>
    rw [hk] at hv
    cases ko' with
    | archObj ao =>
      cases ao with
      | vcpu vv => simp at hv; subst hv; rfl
      | _ => simp at hv
    | _ => simp at hv

private theorem doMachineOp_lift_keepA (f : MachineRestMonad Unit) :
    ∀ σ σ', ((), σ') ∈ (doMachineOp (Z := Unit) (machineOpLift f) σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  rw [doMachineOp_mem_iff_aA] at h; obtain ⟨ms', hm, rfl⟩ := h
  obtain ⟨ht, hl⟩ := machineOpLift_timeA hm
  exact ⟨ht, hl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩

private theorem doMachineOp_gets_keepA {α : Type} (f : MachineState → α) :
    ∀ σ a σ', (a, σ') ∈ (doMachineOp (Z := Unit) (NonDet.gets f) σ).1 → VcpuSpecKeepA σ σ' := fun σ a σ' h => by
  rw [doMachineOp_mem_iff_aA] at h; obtain ⟨ms', hm, rfl⟩ := h
  have hm' : ms' = σ.machineState := by unfold NonDet.gets at hm; simp at hm; exact hm.2
  subst hm'; exact VcpuSpecKeepA.refl σ

private theorem vcpuUpdate_keepA (vc : ObjRef) (f : Vcpu → Vcpu) (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb) :
    ∀ σ σ', ((), σ') ∈ (vcpuUpdate (Z := Unit) vc f σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold vcpuUpdate at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨v, sm, h1, h2⟩ := h
  obtain ⟨hkv, rfl⟩ := getVcpu_kheap_eqA h1
  unfold setVcpu at h2
  have hσ' := setObject_eq_kheapA h2; subst hσ'
  refine ⟨rfl, rfl, fun p x hx => ?_, fun p v0 hv0 => ?_, rfl⟩
  · by_cases ep : p = vc
    · subst ep; rw [hkv] at hx; cases hx
    · exact ⟨x, by simp [Function.update, ep, hx], rfl⟩
  · by_cases ep : p = vc
    · subst ep; rw [hkv] at hv0; cases hv0; exact ⟨f v, by simp [Function.update], hf v⟩
    · exact ⟨v0, by simp [Function.update, ep, hv0], rfl⟩

private theorem VcpuSpecKeepA.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β}
    (hm : ∀ σ a σ', (a, σ') ∈ (m σ).1 → VcpuSpecKeepA σ σ')
    (hf : ∀ a σ b σ', (b, σ') ∈ (f a σ).1 → VcpuSpecKeepA σ σ') :
    ∀ σ b σ', (b, σ') ∈ ((m >>= f) σ).1 → VcpuSpecKeepA σ σ' := fun σ b σ' h => by
  rw [nd_bind_mem_iffA] at h
  obtain ⟨a, sm, h1, h2⟩ := h
  exact (hm σ a sm h1).trans (hf a sm b σ' h2)

private theorem VcpuSpecKeepA.when {c : Prop} [Decidable c] {m : SMonad Unit Unit}
    (hm : ∀ σ u σ', (u, σ') ∈ (m σ).1 → VcpuSpecKeepA σ σ') :
    ∀ σ u σ', (u, σ') ∈ (NonDet.when c m σ).1 → VcpuSpecKeepA σ σ' := fun σ u σ' h => by
  unfold NonDet.when at h
  split at h
  · exact hm σ u σ' h
  · unfold NonDet.pure at h; simp at h; exact VcpuSpecKeepA.of_eq h

private theorem VcpuSpecKeepA.mapMx {α : Type} {f : α → SMonad Unit Unit}
    (hf : ∀ a σ σ', ((), σ') ∈ (f a σ).1 → VcpuSpecKeepA σ σ') :
    ∀ (l : List α) σ σ', ((), σ') ∈ (NonDet.mapMx f l σ).1 → VcpuSpecKeepA σ σ' := by
  intro l; induction l with
  | nil => intro σ σ' h; unfold NonDet.mapMx NonDet.pure at h; simp at h; exact VcpuSpecKeepA.of_eq h
  | cons hd tl ih =>
    intro σ σ' h
    unfold NonDet.mapMx at h
    rw [nd_bind2_mem_iffA] at h
    obtain ⟨_, sm, h1, h2⟩ := h
    exact (hf hd σ sm h1).trans (ih sm σ' h2)

private theorem msTime_storeWord {p : ObjRef} {w : Word} {ms ms' : MachineState}
    (h : ((), ms') ∈ (storeWord p w ms).1) :
    ms'.timeState = ms.timeState ∧ ms'.lastMachineTime = ms.lastMachineTime := by
  unfold storeWord at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm, h1, h2⟩ := h
  rw [nd_assert_mem_iffA] at h1; obtain ⟨-, -, rfl⟩ := h1
  rw [nd_modify_mem_iffA] at h2; obtain ⟨-, rfl⟩ := h2
  exact ⟨rfl, rfl⟩

private theorem storeWordOffs_keepA (p : ObjRef) (k : Nat) (w : Word) :
    ∀ σ σ', ((), σ') ∈ (storeWordOffs (Z := Unit) p k w σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold storeWordOffs at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨s0, sm0, h0, h⟩ := h
  rw [nd_get_mem_iffA] at h0; obtain ⟨rfl, rfl⟩ := h0
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm1, h1, h⟩ := h
  rw [nd_assert_mem_iffA] at h1; obtain ⟨-, -, rfl⟩ := h1
  rw [doMachineOp_mem_iffA] at h; obtain ⟨ms', hm, rfl⟩ := h
  obtain ⟨ht, hl⟩ := msTime_storeWord hm
  exact ⟨ht, hl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩

private theorem getVcpu_eqStateA {vc : ObjRef} {v : Vcpu} {σ σ' : State Unit}
    (h : (v, σ') ∈ (getVcpu (Z := Unit) vc σ).1) : σ' = σ :=
  (getVcpu_kheap_eqA h).2

private theorem fl4VcpuGet_eqStateA {vc : ObjRef} {r : Nat} {w : Word} {σ σ' : State Unit}
    (h : (w, σ') ∈ (fl4VcpuGet (Z := Unit) vc r σ).1) : σ' = σ := by
  unfold fl4VcpuGet at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨v, sm, h1, h2⟩ := h
  have := getVcpu_eqStateA h1; subst this
  exact nd_pure_eqStateA h2

private theorem fl4VcpuExtUpdate_keepA (vc : ObjRef) (f : ExtVcpu → ExtVcpu) :
    ∀ σ σ', ((), σ') ∈ (fl4VcpuExtUpdate (Z := Unit) vc f σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold fl4VcpuExtUpdate at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨v, sm, h1, h2⟩ := h
  obtain ⟨hkv, rfl⟩ := getVcpu_kheap_eqA h1
  unfold setVcpu at h2
  have hσ' := setObject_eq_kheapA h2; subst hσ'
  refine ⟨rfl, rfl, fun p x hx => ?_, fun p v0 hv0 => ?_, rfl⟩
  · by_cases ep : p = vc
    · subst ep; rw [hkv] at hx; cases hx
    · exact ⟨x, by simp [Function.update, ep, hx], rfl⟩
  · by_cases ep : p = vc
    · subst ep; rw [hkv] at hv0; cases hv0
      exact ⟨{ v with vcpuExt := f v.vcpuExt }, by simp [Function.update], rfl⟩
    · exact ⟨v0, by simp [Function.update, ep, hv0], rfl⟩

private theorem threadGet_eqStateA {α : Type} {f : Tcb → α} {t : ObjRef} {a : α} {σ σ' : State Unit}
    (h : (a, σ') ∈ (threadGet (Z := Unit) f t σ).1) : σ' = σ := by
  unfold threadGet at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨x, sm, h1, h2⟩ := h
  rw [nd_getsThe_mem_iffA] at h1; obtain ⟨-, hsm⟩ := h1; subst hsm
  exact nd_pure_eqStateA h2

private theorem threadSet_keepA {f : Tcb → Tcb} (hf : ∀ x, (f x).tcbArch.tcbVcpu = x.tcbArch.tcbVcpu) (t : ObjRef) :
    ∀ σ (u : Unit) σ', (u, σ') ∈ (threadSet (Z := Unit) f t σ).1 → VcpuSpecKeepA σ σ' := fun σ u σ' h => by
  unfold threadSet at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨x, sm, h1, h2⟩ := h
  rw [nd_getsThe_mem_iffA] at h1; obtain ⟨hx, hsm⟩ := h1; subst hsm
  have hkt : sm.kheap t = some (KernelObject.tcb x) := by
    unfold getTcb readObject at hx
    cases hk : sm.kheap t with
    | none => simp [hk] at hx
    | some ko => cases ko with | tcb y => simp [hk] at hx; subst hx; rfl | _ => simp [hk] at hx
  have hσ' := setObject_eq_kheapA h2; subst hσ'
  refine ⟨rfl, rfl, fun p y hy => ?_, fun p v hv => ?_, rfl⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at hy; cases hy; exact ⟨f x, by simp [Function.update], hf x⟩
    · exact ⟨y, by simp [Function.update, ep, hy], rfl⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at hv; cases hv
    · exact ⟨v, by simp [Function.update, ep, hv], rfl⟩

private theorem asUser_keepA {α : Type} (t : ObjRef) (f : NonDet UserContext α) :
    ∀ σ a σ', (a, σ') ∈ (asUser (Z := Unit) t f σ).1 → VcpuSpecKeepA σ σ' := fun σ a σ' h => by
  unfold asUser at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨x, sm1, h1, h⟩ := h
  rw [nd_getsThe_mem_iffA] at h1; obtain ⟨hx, hsm1⟩ := h1; subst hsm1
  have hkt : sm1.kheap t = some (KernelObject.tcb x) := by
    unfold getTcb readObject at hx
    cases hk : sm1.kheap t with
    | none => simp [hk] at hx
    | some ko => cases ko with | tcb y => simp [hk] at hx; subst hx; rfl | _ => simp [hk] at hx
  rw [nd_bind_mem_iffA] at h; obtain ⟨uc, sm1b, h1b, h⟩ := h
  have hsm1b := nd_pure_eqStateA h1b; subst sm1b
  rw [nd_bind_mem_iffA] at h; obtain ⟨⟨a', uc'⟩, sm2, h2, h⟩ := h
  have hsm2 : sm2 = sm1 := by unfold NonDet.selectF at h2; simp at h2; exact h2.2
  subst sm2
  rw [nd_bind_mem_iffA] at h; obtain ⟨newTcb, sm3, h3, h⟩ := h
  have h3p : newTcb = { x with tcbArch := archTcbContextSet uc' x.tcbArch } ∧ sm3 = sm1 := by
    change (newTcb, sm3) ∈ ({({ x with tcbArch := archTcbContextSet uc' x.tcbArch }, sm1)}, False).1 at h3
    simp at h3; exact h3
  obtain ⟨rfl, rfl⟩ := h3p
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm4, h4, h5⟩ := h
  have hsm4 := setObject_eq_kheapA h4; subst hsm4
  have hσ' := nd_pure_eqStateA h5; subst hσ'
  refine ⟨rfl, rfl, fun p y hy => ?_, fun p v hv => ?_, rfl⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at hy; cases hy
      exact ⟨{ x with tcbArch := archTcbContextSet uc' x.tcbArch }, by simp [Function.update], rfl⟩
    · exact ⟨y, by simp [Function.update, ep, hy], rfl⟩
  · by_cases ep : p = t
    · subst ep; rw [hkt] at hv; cases hv
    · exact ⟨v, by simp [Function.update, ep, hv], rfl⟩

private theorem copyRegsToFrame_keepA (vc frame : ObjRef) (rs : List Nat) :
    ∀ σ σ', ((), σ') ∈ (copyRegsToFrame (Z := Unit) vc frame rs σ).1 → VcpuSpecKeepA σ σ' := by
  unfold copyRegsToFrame
  exact VcpuSpecKeepA.mapMx (fun r =>
    fun σ σ' h => VcpuSpecKeepA.bind (fun _ _ _ h => VcpuSpecKeepA.of_eq (fl4VcpuGet_eqStateA h))
      (fun w σ _ σ' hs => storeWordOffs_keepA frame r w σ σ' hs) σ () σ' h) rs

set_option maxHeartbeats 800000 in
private theorem fl4ReadStateToFrame_keepA (vc frame m : ObjRef) :
    ∀ σ σ', ((), σ') ∈ (fl4ReadStateToFrame (Z := Unit) vc frame m σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  unfold fl4ReadStateToFrame at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, s1, h1, h⟩ := h
  have k1 : VcpuSpecKeepA σ s1 := VcpuSpecKeepA.when (VcpuSpecKeepA.bind
    (fun σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h)
    (fun _ σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h)) σ () s1 h1
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, s2, h2, h⟩ := h
  have k2 : VcpuSpecKeepA s1 s2 := VcpuSpecKeepA.when (VcpuSpecKeepA.bind
    (fun σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h) fun _ =>
    VcpuSpecKeepA.bind (fun σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h)
    (fun _ σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h)) s1 () s2 h2
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3, h3, h⟩ := h
  have k3 : VcpuSpecKeepA s2 s3 := VcpuSpecKeepA.when (VcpuSpecKeepA.bind
    (fun σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h) fun _ =>
    VcpuSpecKeepA.bind (fun _ _ _ h => VcpuSpecKeepA.of_eq (getVcpu_eqStateA h))
    (fun v σ _ σ' h => storeWordOffs_keepA frame _ _ σ σ' h)) s2 () s3 h3
  have k45 : VcpuSpecKeepA s3 σ' := by
    have hGprs : ∀ s4 : State Unit, ∀ σ'' : State Unit,
        ((), σ'') ∈ (NonDet.when (m &&& smGprs ≠ 0) (do
          let v ← getVcpu (Z := Unit) vc
          NonDet.mapMx (fun (ir : Nat × Register) => do
            let w ← match v.vcpuTcb with
              | some t => asUser t (getRegister ir.2)
              | none => pure 0
            storeWordOffs frame (64 + ir.1) w) (List.range fl4UserRegs.length |>.zip fl4UserRegs)) s4).1 →
        VcpuSpecKeepA s4 σ'' := fun s4 σ'' hg =>
      VcpuSpecKeepA.when (VcpuSpecKeepA.bind
        (fun _ _ _ h => VcpuSpecKeepA.of_eq (getVcpu_eqStateA h)) fun v =>
        fun σ _ σ' h => VcpuSpecKeepA.mapMx (fun ir σ σ' h => by
          dsimp only at h
          cases hvt : v.vcpuTcb with
          | some t =>
            simp only [hvt] at h
            exact VcpuSpecKeepA.bind (asUser_keepA t _) (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h
          | none =>
            simp only [hvt] at h
            exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (nd_pure_eqStateA hw))
              (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h) _ σ σ' h) s4 () σ'' hg
    dsimp only at h
    split at h
    · rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3a, ha, h⟩ := h
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3b, hb, h⟩ := h
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3c, hc, h⟩ := h
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3d, hd, hg⟩ := h
      have ka := storeWordOffs_keepA frame _ _ s3 s3a ha
      have kb := copyRegsToFrame_keepA vc frame _ s3a s3b hb
      have kc : VcpuSpecKeepA s3b s3c := VcpuSpecKeepA.mapMx (fun r σ σ' h => by
        split at h
        · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (fl4VcpuGet_eqStateA hw))
            (fun w σ _ σ' hs => storeWordOffs_keepA frame r w σ σ' hs) σ () σ' h
        · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (nd_pure_eqStateA hw))
            (fun w σ _ σ' hs => storeWordOffs_keepA frame r w σ σ' hs) σ () σ' h) _ s3b s3c hc
      have kd : VcpuSpecKeepA s3c s3d := VcpuSpecKeepA.mapMx (fun i σ σ' h => by
        split at h
        · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (fl4VcpuGet_eqStateA hw))
            (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h
        · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (nd_pure_eqStateA hw))
            (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h) _ s3c s3d hd
      exact (((ka.trans kb).trans kc).trans kd).trans (hGprs s3d σ' hg)
    · rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3d, hd, hg⟩ := h
      have kd : VcpuSpecKeepA s3 s3d := VcpuSpecKeepA.when (VcpuSpecKeepA.bind
        (fun σ _ σ' h => copyRegsToFrame_keepA vc frame _ σ σ' h)
        (fun _ σ _ σ' h => VcpuSpecKeepA.mapMx (fun i σ σ' h => by
          split at h
          · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (fl4VcpuGet_eqStateA hw))
              (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h
          · exact VcpuSpecKeepA.bind (fun _ _ _ hw => VcpuSpecKeepA.of_eq (nd_pure_eqStateA hw))
              (fun w σ _ σ' hs => storeWordOffs_keepA frame _ w σ σ' hs) σ () σ' h) _ σ σ' h)) s3 () s3d hd
      exact kd.trans (hGprs s3d σ' hg)
  exact ((k1.trans k2).trans k3).trans k45

private theorem getCap_eqStateA {sl : CslotPtr} {c : Cap} {σ σ' : State Unit}
    (h : (c, σ') ∈ (getCap (Z := Unit) sl σ).1) : σ' = σ := by
  unfold getCap getObject at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨ko, sm, h1, h2⟩ := h
  rw [nd_getsThe_mem_iffA] at h1; obtain ⟨-, rfl⟩ := h1
  cases ko with
  | cnode sz cs =>
    simp only at h2
    rw [nd_bind_mem_iffA] at h2; obtain ⟨_, s1, ha, h2⟩ := h2
    rw [nd_assert_mem_iffA] at ha; obtain ⟨-, -, rfl⟩ := ha
    rw [nd_bind_mem_iffA] at h2; obtain ⟨_, s2, hb, h2⟩ := h2
    have := nd_pure_eqStateA hb; subst s2
    rw [nd_assertOpt_mem_iffA] at h2; exact h2.2
  | tcb x =>
    simp only at h2
    rw [nd_bind_mem_iffA] at h2; obtain ⟨_, s2, hb, h2⟩ := h2
    have := nd_pure_eqStateA hb; subst s2
    rw [nd_assertOpt_mem_iffA] at h2; exact h2.2
  | _ => simp [NonDet.fail] at h2

private theorem setThreadState_keepA (t : ObjRef) (ts : ThreadState) :
    ∀ σ σ', ((), σ') ∈ (setThreadState (Z := Unit) t ts σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold setThreadState at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm1, h1, h2⟩ := h
  have hk1 := threadSet_keepA (f := fun x => { x with tcbState := ts }) (fun _ => rfl) t σ () sm1 h1
  refine hk1.trans ?_
  unfold setThreadStateAct at h2
  rw [nd_bind_mem_iffA] at h2; obtain ⟨ct, sm2, h2a, h2⟩ := h2
  have h2a' : sm2 = sm1 := by unfold NonDet.gets at h2a; simp at h2a; exact h2a.2
  subst sm2
  rw [nd_bind_mem_iffA] at h2; obtain ⟨sa, sm3, h2b, h2⟩ := h2
  have h2b' : sm3 = sm1 := by unfold NonDet.gets at h2b; simp at h2b; exact h2b.2
  subst sm3
  rw [nd_bind_mem_iffA] at h2; obtain ⟨ts', sm4, h2c, h2⟩ := h2
  have h2c' : sm4 = sm1 := by unfold NonDet.gets at h2c; simp at h2c; exact h2c.2
  subst sm4
  unfold NonDet.when at h2; split at h2
  · unfold setSchedulerAction at h2; rw [nd_modify_mem_iffA] at h2; obtain ⟨-, rfl⟩ := h2
    exact ⟨rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩
  · unfold NonDet.pure at h2; simp at h2; exact VcpuSpecKeepA.of_eq h2

private theorem VcpuSpecKeepA.mapM {α β : Type} {f : α → SMonad Unit β}
    (hf : ∀ a σ b σ', (b, σ') ∈ (f a σ).1 → VcpuSpecKeepA σ σ') :
    ∀ (l : List α) σ bs σ', (bs, σ') ∈ (NonDet.mapM f l σ).1 → VcpuSpecKeepA σ σ' := by
  intro l; induction l with
  | nil => intro σ bs σ' h; unfold NonDet.mapM NonDet.pure at h; simp at h; exact VcpuSpecKeepA.of_eq h.2
  | cons hd tl ih =>
    intro σ bs σ' h
    unfold NonDet.mapM at h
    rw [nd_bind2_mem_iffA] at h; obtain ⟨b, sm1, h1, h2⟩ := h
    rw [nd_bind2_mem_iffA] at h2; obtain ⟨bs', sm2, h2a, h2b⟩ := h2
    have h2b' : σ' = sm2 := by unfold NonDet.pure at h2b; simp at h2b; exact h2b.2
    subst σ'
    exact (hf hd σ b sm1 h1).trans (ih sm1 bs' sm2 h2a)

private theorem vcpuSaveReg_keepA (vr : ObjRef) (reg : VCPUReg) :
    ∀ σ σ', ((), σ') ∈ (vcpuSaveReg (Z := Unit) vr reg σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold vcpuSaveReg at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨rval, sm, h1, h2⟩ := h
  have h1k : VcpuSpecKeepA σ sm := by
    unfold readVCPUHardwareReg at h1
    exact doMachineOp_gets_keepA _ σ rval sm h1
  exact h1k.trans (vcpuUpdate_keepA vr (fun vcpu => { vcpu with vcpuRegs := Function.update vcpu.vcpuRegs reg rval }) (fun _ => rfl) sm σ' h2)

private theorem vcpuInvalidateActive_keepA :
    ∀ σ σ', ((), σ') ∈ (vcpuInvalidateActive (Z := Unit) σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold vcpuInvalidateActive at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨cur, sm1, h1, h⟩ := h
  have h1' : sm1 = σ := by unfold NonDet.gets at h1; simp at h1; exact h1.2
  subst sm1
  cases cur with
  | none =>
    simp only at h
    rw [nd_modify_mem_iffA] at h; obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ vv hvv => ⟨vv, hvv, rfl⟩, rfl⟩
  | some p =>
    cases p with
    | mk v act =>
      cases act with
      | false =>
        simp only at h
        rw [nd_modify_mem_iffA] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ vv hvv => ⟨vv, hvv, rfl⟩, rfl⟩
      | true =>
        simp only at h
        rw [nd_bind_mem_iffA] at h; obtain ⟨_, sm2, h2, h3⟩ := h
        have h2k : VcpuSpecKeepA σ sm2 := by
          rw [vcpuDisable_none_eqA, doMachineOp_mem_iffA] at h2
          obtain ⟨ms', hm', rfl⟩ := h2
          have := (vcpuDisableNoneMopA_comm.ok σ.machineState).2.2 ((), ms') hm'
          exact ⟨this.2.1, this.2.2, fun _ x hx => ⟨x, hx, rfl⟩, fun _ vv hvv => ⟨vv, hvv, rfl⟩, rfl⟩
        rw [nd_modify_mem_iffA] at h3; obtain ⟨-, rfl⟩ := h3
        exact h2k.trans ⟨rfl, rfl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ vv hvv => ⟨vv, hvv, rfl⟩, rfl⟩

private theorem vgicUpdate_keepA (vr : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) :
    ∀ σ σ', ((), σ') ∈ (vgicUpdate (Z := Unit) vr f σ).1 → VcpuSpecKeepA σ σ' :=
  fun σ σ' h => vcpuUpdate_keepA vr (fun v => { v with vcpuVgic := f v.vcpuVgic }) (fun _ => rfl) σ σ' h

private theorem vgicUpdateLr_keepA (vr : ObjRef) (i : Nat) (w : Word) :
    ∀ σ σ', ((), σ') ∈ (vgicUpdateLr (Z := Unit) vr i w σ).1 → VcpuSpecKeepA σ σ' :=
  fun σ σ' h => vgicUpdate_keepA vr (fun vgic => { vgic with vgicLr := Function.update vgic.vgicLr i w }) σ σ' h

private theorem getGicVcpuCtrlLr_keepA (n : Word) :
    ∀ σ w σ', (w, σ') ∈ (doMachineOp (Z := Unit) (getGicVcpuCtrlLr n) σ).1 → VcpuSpecKeepA σ σ' := fun σ w σ' h => by
  rw [doMachineOp_mem_iff_aA] at h; obtain ⟨ms', hm, rfl⟩ := h
  unfold getGicVcpuCtrlLr at hm
  rw [nd_bind_mem_iffA] at hm; obtain ⟨u, ms1, hm1, hm2⟩ := hm; cases u
  obtain ⟨ht, hl⟩ := machineOpLift_timeA hm1
  have hm2' : ms' = ms1 := by unfold NonDet.gets at hm2; simp at hm2; exact hm2.2
  subst hm2'
  exact ⟨ht, hl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩

private theorem writeVCPUHardwareReg_keepA (reg : VCPUReg) (val : Word) :
    ∀ σ σ', ((), σ') ∈ (doMachineOp (Z := Unit) (writeVCPUHardwareReg reg val) σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  rw [doMachineOp_mem_iff_aA] at h; obtain ⟨ms', hm, rfl⟩ := h
  unfold writeVCPUHardwareReg at hm
  rw [nd_bind_mem_iffA] at hm; obtain ⟨u, ms1, hm1, hm2⟩ := hm; cases u
  rw [nd_modify_mem_iffA] at hm1; obtain ⟨-, rfl⟩ := hm1
  obtain ⟨ht, hl⟩ := machineOpLift_timeA hm2
  exact ⟨ht, hl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩

private theorem checkExportArchTimer_keepA :
    ∀ σ σ', ((), σ') ∈ (doMachineOp (Z := Unit) checkExportArchTimer σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  rw [doMachineOp_mem_iff_aA] at h; obtain ⟨ms', hm, rfl⟩ := h
  unfold checkExportArchTimer at hm
  rw [nd_bind_mem_iffA] at hm; obtain ⟨u, ms1, hm1, hm2⟩ := hm; cases u
  rw [nd_modify_mem_iffA] at hm1; obtain ⟨-, rfl⟩ := hm1
  obtain ⟨ht, hl⟩ := machineOpLift_timeA hm2
  exact ⟨ht, hl, fun _ x hx => ⟨x, hx, rfl⟩, fun _ v hv => ⟨v, hv, rfl⟩, rfl⟩

private theorem disableVirtTimerTail_keepA :
    ∀ σ σ', ((), σ') ∈ (((do
      doMachineOp (Z := Unit) (writeVCPUHardwareReg .vcpuRegCNTV_CTL 0)
      doMachineOp (Z := Unit) checkExportArchTimer) : SMonad Unit Unit) σ).1 → VcpuSpecKeepA σ σ' := by
  intro s1 σ'' ht
  rw [nd_bind_mem_iffA] at ht; obtain ⟨u2, s2, h2, h3⟩ := ht; cases u2
  exact (writeVCPUHardwareReg_keepA .vcpuRegCNTV_CTL 0 s1 s2 h2).trans (checkExportArchTimer_keepA s2 σ'' h3)

private theorem disableVirtTimer_keepA (vr : Option ObjRef) :
    ∀ σ σ', ((), σ') ∈ (disableVirtTimer (Z := Unit) vr σ).1 → VcpuSpecKeepA σ σ' := fun σ σ' h => by
  unfold disableVirtTimer at h
  cases vr with
  | none =>
    simp only at h
    exact disableVirtTimerTail_keepA σ σ' h
  | some p =>
    simp only at h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s1, h1, h⟩ := h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s2, h2, h⟩ := h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3, h3, h⟩ := h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s4, h4, ht⟩ := h
    exact (((vcpuSaveReg_keepA p .vcpuRegCNTV_CTL σ s1 h1).trans
      (vcpuSaveReg_keepA p .vcpuRegCNTV_CVAL s1 s2 h2)).trans
      (vcpuSaveReg_keepA p .vcpuRegCNTVOFF s2 s3 h3)).trans
      ((vcpuSaveReg_keepA p .vcpuRegCNTKCTL_EL1 s3 s4 h4).trans (disableVirtTimerTail_keepA s4 σ' ht))

private theorem fl4VcpuFlush_keepA (vc : ObjRef) :
    ∀ σ σ', ((), σ') ∈ (fl4VcpuFlush (Z := Unit) vc σ).1 → VcpuSpecKeepA σ σ' := by
  unfold fl4VcpuFlush
  refine fun σ σ' h => VcpuSpecKeepA.bind (fun σ _ σ' h => by unfold NonDet.gets at h; simp at h; exact VcpuSpecKeepA.of_eq h.2)
    (fun cur => VcpuSpecKeepA.when fun σ u σ' h => by
      cases u
      unfold vcpuFlush at h
      rw [nd_bind_mem_iffA] at h; obtain ⟨curV, sm0, h0, h⟩ := h
      have h0' : sm0 = σ := by unfold NonDet.gets at h0; simp at h0; exact h0.2
      subst sm0
      refine VcpuSpecKeepA.when (VcpuSpecKeepA.bind (fun σ u σ' h => ?_) (fun _ σ u σ' h => by cases u; exact vcpuInvalidateActive_keepA σ σ' h)) σ () σ' h
      cases u
      unfold vcpuSave at h
      cases curV with
      | none => unfold NonDet.fail at h; simp at h
      | some p =>
        cases p with
        | mk vr act =>
          simp only at h
          refine VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; unfold dsb at h; exact doMachineOp_lift_keepA dsbImpl σ σ' h) (fun _ =>
            VcpuSpecKeepA.bind (VcpuSpecKeepA.when (
              VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; exact vcpuSaveReg_keepA vr .vcpuRegSCTLR σ σ' h) fun _ =>
              VcpuSpecKeepA.bind (fun σ v σ' h => by unfold getGicVcpuCtrlHcr at h; exact doMachineOp_gets_keepA _ σ v σ' h) fun hcr =>
              VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; exact vgicUpdate_keepA vr _ σ σ' h) fun _ =>
              fun σ u σ' h => by cases u; exact disableVirtTimer_keepA (some vr) σ σ' h)) fun _ =>
            VcpuSpecKeepA.bind (fun σ v σ' h => by unfold getGicVcpuCtrlVmcr at h; exact doMachineOp_gets_keepA _ σ v σ' h) fun vmcr =>
            VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; exact vgicUpdate_keepA vr _ σ σ' h) fun _ =>
            VcpuSpecKeepA.bind (fun σ v σ' h => by unfold getGicVcpuCtrlApr at h; exact doMachineOp_gets_keepA _ σ v σ' h) fun apr =>
            VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; exact vgicUpdate_keepA vr _ σ σ' h) fun _ =>
            VcpuSpecKeepA.bind (fun σ _ σ' h => by unfold NonDet.gets at h; simp at h; exact VcpuSpecKeepA.of_eq h.2) fun nlr =>
            VcpuSpecKeepA.bind (fun σ _ σ' h => VcpuSpecKeepA.of_eq (nd_pure_eqStateA h)) fun idxs =>
            VcpuSpecKeepA.bind (fun σ bs σ' h => VcpuSpecKeepA.mapM (fun vreg =>
              VcpuSpecKeepA.bind (getGicVcpuCtrlLr_keepA _) fun val σ u σ' h => by
                cases u; exact vgicUpdateLr_keepA vr vreg val σ σ' h) idxs σ bs σ' h) fun _ =>
            VcpuSpecKeepA.bind (VcpuSpecKeepA.when (
              VcpuSpecKeepA.bind (fun σ u σ' h => by cases u; exact vcpuSaveReg_keepA vr .vcpuRegCPACR σ σ' h) fun _ =>
              fun σ u σ' h => by cases u; exact vcpuSaveReg_keepA vr .vcpuRegTCR σ σ' h)) fun _ =>
            fun σ u σ' h => by cases u; unfold vcpuSaveRegRange at h; exact VcpuSpecKeepA.mapMx (fun r => vcpuSaveReg_keepA vr r) _ σ σ' h) σ () σ' h) σ () σ' h

private theorem fl4VcpuExtUpdate_clearCaller_keepA (vc : ObjRef) :
    ∀ σ (u : Unit) σ', (u, σ') ∈ (fl4VcpuExtUpdate (Z := Unit) vc (fun e => { e with runCaller := none }) σ).1 →
      VcpuSpecKeepA σ σ' := fun σ u σ' h => by cases u; exact fl4VcpuExtUpdate_keepA vc _ σ σ' h

private theorem setRunVcpu_none_keepA (t : ObjRef) :
    ∀ σ (u : Unit) σ', (u, σ') ∈ (setRunVcpu (Z := Unit) t none σ).1 → VcpuSpecKeepA σ σ' :=
  threadSet_keepA (f := fun tcb => { tcb with tcbExt := { tcb.tcbExt with tcbRunVcpu := none } }) (fun _ => rfl) t

private theorem fl4CompleteRun_keepA (ct : ObjRef) (stop : RunStop) (w1 w2 w3 : Word) :
    ∀ σ σ', ((), σ') ∈ (fl4CompleteRun (Z := Unit) ct stop w1 w2 w3 σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  unfold fl4CompleteRun getRunVcpu at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨vcOpt, s0, h0, h⟩ := h
  have hs0 := threadGet_eqStateA h0; subst s0
  cases vcOpt with
  | none => exact VcpuSpecKeepA.of_eq (nd_pure_eqStateA h)
  | some vc =>
    simp only at h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s1, h1, h⟩ := h
    have k1 := fl4VcpuFlush_keepA vc σ s1 h1
    rw [nd_bind_mem_iffA] at h; obtain ⟨v, s2, h2, h⟩ := h
    have hs2 := getVcpu_eqStateA h2; subst s2
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3, h3, h⟩ := h
    have k3 : VcpuSpecKeepA s1 s3 := VcpuSpecKeepA.when (VcpuSpecKeepA.bind
      (fun _ _ _ h => VcpuSpecKeepA.of_eq (getCap_eqStateA h)) fun buf =>
      fun σ _ σ' h => by
        cases hc1 : frameRightsDev buf with
        | none => simp [hc1] at h; exact VcpuSpecKeepA.of_eq h
        | some rd =>
          cases rd with
          | mk R dev =>
            cases dev with
            | true => simp [hc1] at h; exact VcpuSpecKeepA.of_eq h
            | false =>
              cases hc2 : stateWindow buf v.vcpuExt.runOffset with
              | none => simp [hc1, hc2] at h; exact VcpuSpecKeepA.of_eq h
              | some mf =>
                cases mf with
                | none => simp [hc1, hc2] at h; exact VcpuSpecKeepA.of_eq h
                | some frame =>
                  simp [hc1, hc2] at h
                  exact VcpuSpecKeepA.when (fun σ _ σ' h => fl4ReadStateToFrame_keepA vc frame v.vcpuExt.runOutMask σ σ' h) σ () σ' h) s1 () s3 h3
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s4, h4, h⟩ := h
    have k4 := fl4VcpuExtUpdate_clearCaller_keepA vc s3 () s4 h4
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s5, h5, h⟩ := h
    have k5 := setRunVcpu_none_keepA ct s4 () s5 h5
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s6, h6, h⟩ := h
    have k6 := asUser_keepA ct _ s5 () s6 h6
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s7, h7, h⟩ := h
    have k7 := asUser_keepA ct _ s6 () s7 h7
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s8, h8, h⟩ := h
    have k8 := asUser_keepA ct _ s7 () s8 h8
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s9, h9, h10⟩ := h
    have k9 := asUser_keepA ct _ s8 () s9 h9
    have k10 := setThreadState_keepA ct .running s9 σ' h10
    exact (((((((k1.trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10

private theorem fl4CancelRun_keepA (t : ObjRef) :
    ∀ σ σ', ((), σ') ∈ (fl4CancelRun (Z := Unit) t σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  unfold fl4CancelRun getRunVcpu at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨vcOpt, s0, h0, h⟩ := h
  have hs0 := threadGet_eqStateA h0; subst s0
  cases vcOpt with
  | none => exact VcpuSpecKeepA.of_eq (nd_pure_eqStateA h)
  | some vc =>
    simp only at h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, s1, h1, h2⟩ := h
    exact (fl4VcpuExtUpdate_clearCaller_keepA vc σ () s1 h1).trans (setRunVcpu_none_keepA t s1 () σ' h2)

private theorem fl4VcpuEndRun_keepA (vc : ObjRef) :
    ∀ σ σ', ((), σ') ∈ (fl4VcpuEndRun (Z := Unit) vc σ).1 → VcpuSpecKeepA σ σ' := by
  intro σ σ' h
  unfold fl4VcpuEndRun getThreadState at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨v, s0, h0, h⟩ := h
  have hs0 := getVcpu_eqStateA h0; subst s0
  cases hrc : v.vcpuExt.runCaller with
  | none => simp only [hrc] at h; exact VcpuSpecKeepA.of_eq (nd_pure_eqStateA h)
  | some c =>
    simp only [hrc] at h
    rw [nd_bind_mem_iffA] at h; obtain ⟨st, s1, h1, h⟩ := h
    have hs1 := threadGet_eqStateA h1; subst s1
    split at h
    · exact fl4CompleteRun_keepA c .interrupt 0 0 0 σ σ' h
    · rw [nd_bind_mem_iffA] at h; obtain ⟨_, s2, h2, h3⟩ := h
      exact (fl4VcpuExtUpdate_clearCaller_keepA vc σ () s2 h2).trans (setRunVcpu_none_keepA c s2 () σ' h3)

/-! ## Section 2: Exported standalone theorems (`hTd` and `hLink`) -/

/-- Standalone spec time-keep lemma (`DelThrHookA`'s `hTd`): `fl4VcpuDetach` keeps
`machineState.timeState` and `machineState.lastMachineTime` across all `armCurrentVcpu` branches. -/
theorem fl4VcpuDetach_timeA {t : ObjRef} {σ σ1 : Fl4SpecA64.State Unit}
    (h : ((), σ1) ∈ (fl4VcpuDetach t σ).1) :
    σ1.machineState.timeState = σ.machineState.timeState ∧
    σ1.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
  unfold fl4VcpuDetach at h
  rw [nd_bind_mem_iffA] at h; obtain ⟨_, σc, hc, h⟩ := h
  have hkc := fl4CancelRun_keepA t σ σc hc
  rw [nd_bind_mem_iffA] at h; obtain ⟨vOpt, σg, hg, h⟩ := h
  have hsg := threadGet_eqStateA hg; subst σg
  cases vOpt with
  | none =>
    simp only at h
    have hσ1 := nd_pure_eqStateA h; subst hσ1
    exact ⟨hkc.1, hkc.2.1⟩
  | some vc =>
    simp only at h
    unfold fl4VcpuUnbind at h
    rw [nd_bind_mem_iffA] at h; obtain ⟨_, σe, he, h⟩ := h
    have hke := hkc.trans (fl4VcpuEndRun_keepA vc σc σe he)
    rw [nd_bind_mem_iffA] at h; obtain ⟨v, σv, hv, h⟩ := h
    have hsv := getVcpu_eqStateA hv; subst σv
    cases hvt : v.vcpuTcb with
    | none =>
      simp only [hvt] at h
      have hσ1 := nd_pure_eqStateA h; subst hσ1
      exact ⟨hke.1, hke.2.1⟩
    | some t' =>
      simp only [hvt] at h
      -- Extract time-keep from `dissociateVcpuTcb`
      unfold dissociateVcpuTcb at h
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s1, h1, h⟩ := h
      have hs1 := threadGet_eqStateA h1; subst s1
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s2, h2, h⟩ := h
      have hs2 := getVcpu_eqStateA h2; subst s2
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s3, h3, h⟩ := h
      rw [nd_assert_mem_iffA] at h3; obtain ⟨-, -, hs3⟩ := h3; subst s3
      rw [nd_bind_mem_iffA] at h; obtain ⟨curV, s4, h4, h⟩ := h
      have hs4 : s4 = σe := by unfold NonDet.gets at h4; simp at h4; exact h4.2
      subst s4
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s5, h5, h⟩ := h
      have hk5 : VcpuSpecKeepA σe s5 :=
        VcpuSpecKeepA.when (fun σ _ σ' h => vcpuInvalidateActive_keepA σ σ' h) σe () s5 h5
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s6, h6, h⟩ := h
      have hms6 : s6.machineState = s5.machineState := by
        unfold archThreadSet at h6
        rw [nd_bind_mem_iffA] at h6; obtain ⟨x, sm, ha, hb⟩ := h6
        rw [nd_getsThe_mem_iffA] at ha; obtain ⟨-, hsm⟩ := ha; subst sm
        rw [setObject_eq_kheapA hb]
      rw [nd_bind_mem_iffA] at h; obtain ⟨_, s7, h7, h8⟩ := h
      have hms7 : s7.machineState = s6.machineState := by
        unfold setVcpu at h7
        rw [setObject_eq_kheapA h7]
      have h8k := asUser_keepA t' _ s7 () σ1 h8
      exact ⟨by rw [h8k.1, hms7, hms6, hk5.1, hke.1], by rw [h8k.2.1, hms7, hms6, hk5.2.1, hke.2.1]⟩

/-- Standalone spec link-keep lemma (`DelThrHookA`'s `hLink`): `fl4VcpuEndRun` keeps
the TCB↔VCPU binding links (`tcbVcpu` / `vcpuTcb`). -/
theorem fl4VcpuEndRun_keeps_bindA {σ σc σe : Fl4SpecA64.State Unit} {t v : ObjRef} {xc : Tcb}
    (hv : ∃ xv, σ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t)
    (hc : ((), σc) ∈ (fl4CancelRun (Z := Unit) t σ).1)
    (hkc : σc.kheap t = some (.tcb xc)) (htv : xc.tcbArch.tcbVcpu = some v)
    (he : ((), σe) ∈ (fl4VcpuEndRun (Z := Unit) v σc).1) :
    (∃ xt, σe.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) ∧
    (∃ xv, σe.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) := by
  have hkc' := fl4CancelRun_keepA t σ σc hc
  have hke' := fl4VcpuEndRun_keepA v σc σe he
  obtain ⟨xv0, hkv0, hvt0⟩ := hv
  obtain ⟨xv1, hkv1, hvt1⟩ := hkc'.2.2.2.1 v xv0 hkv0
  obtain ⟨xt, hkt, htv'⟩ := hke'.2.2.1 t xc hkc
  obtain ⟨xv, hkv, hvt'⟩ := hke'.2.2.2.1 v xv1 hkv1
  exact ⟨⟨xt, hkt, htv'.trans htv⟩, ⟨xv, hkv, hvt'.trans (hvt1.trans hvt0)⟩⟩

/-- `fl4VcpuEndRun` preserves `curTime`. -/
theorem fl4VcpuEndRun_curTimeA {v : ObjRef} {σ σ' : Fl4SpecA64.State Unit}
    (h : ((), σ') ∈ (fl4VcpuEndRun (Z := Unit) v σ).1) : σ'.curTime = σ.curTime :=
  (fl4VcpuEndRun_keepA v σ σ' h).2.2.2.2

end
end Fl4ProofsA64.P3.Vcpu
