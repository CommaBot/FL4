/-
P3 (aarch64, A64-P3 Untyped, spec side): **the `vcpu::init` step `fl4InvokeUntypedA64` appends to a VCPU retype**.

* `utVcInitA Q σ`: `σ` with `fl4_vcpu_init` applied to every VCPU object at an address of `Q`.
* `UtVcSpA V`: the spec addresses of the VCPUs of `V`.

New definitions and lemmas only. No named premise.
-/
import Fl4ProofsA64.P3.UtVcpuA
import Fl4ProofsA64.P3.ScSpecA
import Fl4ProofsA64.P3.SpecFrA

namespace Fl4ProofsA64.P3

noncomputable section

open Fl4SpecA64 Fl4Spec Aeneas Aeneas.Std Classical

/-- The spec addresses of the objects at `V`. -/
def UtVcSpA (V : Set U64) (q : ObjRef) : Prop := ∃ v ∈ V, q = specPtr v

/-- `fl4_vcpu_init` on a VCPU object; every other object as it is. -/
def utVcObjA : KernelObject → KernelObject
  | .archObj (.vcpu v) => .archObj (.vcpu (fl4VcpuInit v))
  | o => o

/-- `σ` with `fl4_vcpu_init` applied to every VCPU object at an address of `Q`. -/
def utVcInitA (Q : ObjRef → Prop) (σ : State Unit) : State Unit :=
  { σ with kheap := fun q => if Q q then (σ.kheap q).map utVcObjA else σ.kheap q }

theorem utVcInit_offA {Q : ObjRef → Prop} {σ : State Unit} {q : ObjRef} (h : ¬ Q q) :
    (utVcInitA Q σ).kheap q = σ.kheap q := by
  show (if Q q then (σ.kheap q).map utVcObjA else σ.kheap q) = _
  rw [if_neg h]

theorem utVcInit_onA {Q : ObjRef → Prop} {σ : State Unit} {q : ObjRef} (h : Q q) :
    (utVcInitA Q σ).kheap q = (σ.kheap q).map utVcObjA := by
  show (if Q q then (σ.kheap q).map utVcObjA else σ.kheap q) = _
  rw [if_pos h]

theorem utVcInit_vcpuA {Q : ObjRef → Prop} {σ : State Unit} {q : ObjRef} (hq : Q q) {v : Vcpu}
    (h : σ.kheap q = some (.archObj (.vcpu v))) :
    (utVcInitA Q σ).kheap q = some (.archObj (.vcpu (fl4VcpuInit v))) := by
  show (if Q q then (σ.kheap q).map utVcObjA else σ.kheap q) = _
  rw [if_pos hq, h]
  rfl

/-- The addresses `fl4InvokeUntypedA64` runs `vcpu::init` at. -/
def utVcRetQA (t : ApiObjectType) (retypeBase : Word) (us : Nat) (slots : List CslotPtr) : ObjRef → Prop :=
  fun q => t = .archObject .vcpuObj ∧ q ∈ fl4RetypeAddrs fl4ObjBitsApi retypeBase slots.length us t

/-- **The spec state after the whole A64 invocation**: `σ` is the generic body's outcome. -/
def utInvStA (t : ApiObjectType) (retypeBase : Word) (us : Nat) (slots : List CslotPtr) (σ : State Unit) :
    State Unit :=
  utVcInitA (utVcRetQA t retypeBase us slots) σ

/-- The `vcpu::init` loop over distinct new VCPUs reaches `utVcInitA`. -/
theorem utVcInit_mapMxA (l : List ObjRef) : ∀ σ : State Unit, l.Nodup →
    (∀ q ∈ l, σ.kheap q = some (.archObj (.vcpu defaultVcpu))) →
    ((), utVcInitA (· ∈ l) σ) ∈ (NonDet.mapMx (fun v => (do
      let vcpu ← getVcpu (Z := Unit) v
      setVcpu v (fl4VcpuInit vcpu) : NonDet (State Unit) Unit)) l σ).1 := by
  induction l with
  | nil =>
    intro σ _ _
    have e : utVcInitA (· ∈ ([] : List ObjRef)) σ = σ := by
      unfold utVcInitA
      simp
    rw [e]
    exact Set.mem_singleton _
  | cons a l ih =>
    intro σ nd h
    obtain ⟨na, nd'⟩ := List.nodup_cons.1 nd
    have ha := h a List.mem_cons_self
    obtain ⟨σ1, e1⟩ : ∃ σ1 : State Unit, σ1 = { σ with
        kheap := Function.update σ.kheap a (some (.archObj (.vcpu (fl4VcpuInit defaultVcpu)))) } := ⟨_, rfl⟩
    have k1 : ∀ q, q ≠ a → σ1.kheap q = σ.kheap q := fun q ne => by rw [e1]; exact Function.update_of_ne ne ..
    have ka : σ1.kheap a = some (.archObj (.vcpu (fl4VcpuInit defaultVcpu))) := by
      rw [e1]; exact Function.update_self ..
    have step : ((), σ1) ∈ ((do
        let vcpu ← getVcpu (Z := Unit) a
        setVcpu a (fl4VcpuInit vcpu) : NonDet (State Unit) Unit) σ).1 := by
      refine mem_bindA.2 ⟨(defaultVcpu, σ), ?_, ?_⟩
      · change (defaultVcpu, σ) ∈ ((NonDet.gets (vcpusOf (Z := Unit)) >>= fun m => NonDet.assertOpt (m a)) σ).1
        refine mem_bindA.2 ⟨(vcpusOf σ, σ), rfl, ?_⟩
        have v : vcpusOf σ a = some defaultVcpu := by simp [vcpusOf, aobjsOf, optMap, aobjOf, ha, vcpuOf]
        simp only [v]
        exact Set.mem_singleton _
      · unfold setVcpu
        rw [Sched.setObject_eqSc ha (by rfl)]
        rw [e1]
        exact Set.mem_singleton _
    have rest := ih σ1 nd' fun q hq => by
      rw [k1 q (fun e => na (e ▸ hq))]
      exact h q (List.mem_cons_of_mem _ hq)
    have e : utVcInitA (· ∈ l) σ1 = utVcInitA (· ∈ a :: l) σ := by
      have kk : (utVcInitA (· ∈ l) σ1).kheap = (utVcInitA (· ∈ a :: l) σ).kheap := by
        funext q
        by_cases eq : q = a
        · subst eq
          rw [utVcInit_offA (Q := (· ∈ l)) na, ka, utVcInit_vcpuA (Q := (· ∈ q :: l)) List.mem_cons_self ha]
        · by_cases m : q ∈ l
          · rw [utVcInit_onA (Q := (· ∈ l)) m, utVcInit_onA (Q := (· ∈ a :: l)) (List.mem_cons_of_mem _ m), k1 q eq]
          · rw [utVcInit_offA (Q := (· ∈ l)) m, utVcInit_offA (Q := (· ∈ a :: l)) (by simp [eq, m]), k1 q eq]
      unfold utVcInitA at kk ⊢
      rw [e1] at kk ⊢
      exact congrArg (fun k => { σ with kheap := k }) kk
    rw [← e]
    exact mem_bindA.2 ⟨((), σ1), step, rest⟩

end

end Fl4ProofsA64.P3
