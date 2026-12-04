/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): **the extended dispatcher keeps IfLiveT**.
`il_fl4PerformInvocationVF` has the native `il_fl4PerformInvocation`'s statement (SpecInvNtfnQLP) at
`fl4PerformInvocationVF` (spec only): post `IL []`, and `IL K` for a first-phase decode. Its base-invocation facts
(restart targets hold thread caps, first-phase decode names no deleting invocation, `InvOKN`, `DecodedFrom`) are asked of
the `.base` invocations only; the VM arms take the slot facts `NT` that their decoders give (`nt_eptInvSlot`,
`nt_vcpuInv`); SetEPTRoot deletes, so it is excluded at a first-phase decode (`hS`). The untyped and the arch performs
other than the frame batch are `PerfGapIL`'s (the native `il_fl4PerformInvocation`'s hypothesis `hG`). No new premise.
-/
import Fl4Proofs.P3.VmFinFbV
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 8000000

/-- **The extended dispatcher keeps `IL`** (the native `il_fl4PerformInvocation`'s statement). -/
theorem il_fl4PerformInvocationVF (hG : PerfGapIL) (N : Irq → ObjRef) (onCore remoteCur : ObjRef → Bool)
    (bl call don fp : Bool) (inv : Fl4InvocationV) (σ : State Unit) (K : List ObjRef) (hσ : ILP N K σ)
    (hN : NodeIs N σ) (hct : σ.curThread ∈ K)
    (hB : ∀ i, inv = .base i → (∀ t ∈ invRT i, HasTC σ t) ∧ (fp = true → NoDelI i) ∧ InvOKN (uV σ) i ∧
      DecodedFrom (uV σ) i)
    (hE : ∀ i, inv = .ept i → NT (eptInvSlot i) σ)
    (hV : ∀ i, inv = .vcpu i → ∀ w lo hi c sl, i = .enableIoPort w lo hi c sl → NT sl σ)
    (hS : fp = true → ∀ i, inv ≠ .setEptRoot i) :
    ∀ y ∈ ((fl4PerformInvocationVF (Z := Unit) onCore remoteCur bl call don inv).run σ).1,
      IL [] y.2 ∧ (fp = true → IL K y.2) := by
  cases inv with
  | base b =>
    obtain ⟨hT, hF, hok, hD⟩ := hB b rfl
    have native := il_fl4PerformInvocation hG N bl call don fp b σ K hσ hN hct hT hF hok hD
    cases b
    case invokeUntyped ui =>
      intro y hy
      refine ilQ_of (?_ : IL K y.2)
      obtain ⟨fp0, label, args, ci, sl, cap, ex, buf, σ0, s0, hv, hc, hex, hmem⟩ := hD
      have hf : GapOKN (uV σ) (.invokeUntyped ui) :=
        okv_fl4DecodeG fp0 label args ci sl cap ex buf hc (fun p hp => (hex p hp).1) σ0 hv _ s0 hmem
      simp only [fl4PerformInvocationVF] at hy
      rw [ExceptT.run_bind] at hy
      obtain ⟨z, hz, hy⟩ := hy
      have hbz := il_fl4InvokeUntypedV ui σ hσ.1.1 hσ.2.1 hf z hz
      obtain ⟨r, s1⟩ := z
      cases r with
      | error e =>
        dsimp only at hy
        obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
      | ok u =>
        dsimp only at hy
        obtain rfl := Set.mem_singleton_iff.1 hy; exact hbz
    case invokeNotification n bd =>
      intro y hy
      refine ilQ_of ((?_ : HKE (ILN K) (IL K) _) σ hσ.1 y hy)
      simp only [fl4PerformInvocationVF, withoutPreemption]
      exact hke_bind (R := IL K) (hk_liftE (fun s h z hz => (iln_sendSignalVF (K := K) onCore remoteCur n bd s h z hz).1))
        (fun _ => hk_of_ik (ike_returnOk _)) (fun _ h => h)
    case invokeTCB ti =>
      refine fun y hy => ⟨?_, fun h => (hF h).elim⟩
      simp only [fl4PerformInvocationVF] at hy
      exact il_invokeTcbVF N ti σ (tcbRT ti ++ K) ⟨⟨il_app hσ.1.1 hT, hσ.1.2⟩, hσ.2⟩
        (fun t ht => List.mem_append_left _ ht) y hy
    case invokeCNode ci =>
      refine fun y hy => ⟨?_, fun h => (hF h).elim⟩
      simp only [fl4PerformInvocationVF] at hy
      obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
      rw [e]
      exact il_invokeCnodeVF N ci σ ⟨⟨il_nil_of hσ.1.1, hσ.1.2⟩, hσ.2⟩ hok z hz
    case invokeArchObject i =>
      cases i with
      | frameBatch bi =>
        intro y hy
        refine ilQ_of ((?_ : ILKE K _) σ hσ.1.1 y hy)
        simp only [fl4PerformInvocationVF]
        exact ike_liftE (il_performFrameBatchVF bi)
      | _ => exact native
    all_goals exact native
  | vcpu i =>
    intro y hy
    refine ilQ_of (?_ : IL K y.2)
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    exact il_performVcpuInvocationF i σ (hV i rfl) hσ.1.1 x hx
  | ept i =>
    intro y hy
    refine ilQ_of (?_ : IL K y.2)
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨x, hx, rfl⟩ := mem_liftE' hy
    obtain ⟨a, ha, hx⟩ := hx
    have h1 := il_performEptInvocation i σ (hE i rfl) hσ.1.1 a ha
    rw [Set.mem_singleton_iff.1 hx]
    exact h1
  | setEptRoot i =>
    intro y hy
    refine ⟨?_, fun h => (hS h i rfl).elim⟩
    simp only [fl4PerformInvocationVF] at hy
    obtain ⟨z, hz, e⟩ := mem_ret_bindE hy
    rw [e]
    exact il_invokeSetEptRootF i σ (ilp_ilu ⟨⟨il_nil_of hσ.1.1, hσ.1.2⟩, hσ.2⟩) z hz

end

end Fl4Proofs.P3.VmFin
