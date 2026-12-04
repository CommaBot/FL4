/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvSiA's `ni_recDelF` and its tops over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`), the finaliser's facts as hypotheses.
Written by `handoff/tools/gen_finlong.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvSiA
import Fl4Proofs.P3.VmFinGenBase
import Fl4Proofs.P3.VmFinGenLIo
import Fl4Proofs.P3.SpecInvSiG
open Classical

namespace Fl4Proofs.P3.SInvIV
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU Fl4Proofs.P3.SInvG
noncomputable section
set_option maxHeartbeats 1000000
variable {N : Irq → ObjRef} {t : ObjRef}

open Fl4Proofs.P3.VmFin

theorem ni_recDelFG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (NI t) (Fn c b))
    (hR : ∀ {w : UView}, IVV t w → ∀ {sl : CslotPtr} {cap : Cap}, w.2.1 sl = some cap → ∀ {σ : State Unit}
      {x : (Cap × Cap) × State Unit} {fin : Bool}, x ∈ (Fn cap fin σ).1 → NotIV t sl ∨ x.1.1 = .nullCap)
    (f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)))
    (hrec : ∀ k, HR (IPre t k) (fun _ => NI t) (f k)) (k : RecDelCall) :
    HR (IPre t k) (fun _ => NI t) (recDelFG Fn f k) := by
  have hfin : ∀ s e, IKE (ε := Unit) (NI t) (f (.finaliseSlotCall s e) : NonDetE (State Unit) Unit (Bool × Cap)) :=
    fun s e σ h y hy => hrec (.finaliseSlotCall s e) σ h y hy
  have hcte : ∀ s e, IKE (ε := Unit) (NI t) (f (.cTEDeleteCall s e) : NonDetE (State Unit) Unit (Bool × Cap)) :=
    fun s e σ h y hy => hrec (.cTEDeleteCall s e) σ h y hy
  cases k with
  | cTEDeleteCall s e =>
    intro σ hσ y hy
    replace hσ : NI t σ := hσ
    refine (show IKE (NI t) (recDelFG Fn f (.cTEDeleteCall s e)) by
      unfold recDelFG withoutPreemption; ni0_auto
      all_goals first | exact hfin _ _ | exact hcte _ _) σ hσ y hy
  | finaliseSlotCall sl e =>
    intro σ hσ y hy
    replace hσ : NI t σ := hσ
    simp only [recDelFG, withoutPreemption] at hy
    obtain ⟨z, hz, H⟩ := mem_bindE' hy
    obtain ⟨⟨cap, σ1⟩, hx, rfl⟩ := mem_liftE' hz
    obtain ⟨a, ha, hy1⟩ | ⟨er, her, -⟩ := H
    swap
    · cases her
    injection ha with ha'
    subst ha'
    obtain ⟨e1, hc⟩ := getCap_capAt hx
    simp only at e1 hc
    subst e1
    try dsimp only at hy1
    split at hy1
    · rw [mem_ret_ok hy1]; exact hσ
    · obtain ⟨z, hz, H⟩ := mem_bindE' hy1
      obtain ⟨⟨fin, σ2⟩, hx2, rfl⟩ := mem_liftE' hz
      obtain ⟨a, ha, hy2⟩ | ⟨er, her, -⟩ := H
      swap
      · cases her
      injection ha with ha'
      subst ha'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hx2)
      try dsimp only at hy2
      obtain ⟨z, hz, H⟩ := mem_bindE' hy2
      obtain ⟨⟨rc, σ3⟩, hx3, rfl⟩ := mem_liftE' hz
      obtain ⟨a, ha, hy3⟩ | ⟨er, her, -⟩ := H
      swap
      · cases her
      injection ha with ha'
      subst ha'
      obtain ⟨rem, cl⟩ := rc
      have hO3 : NI t σ3 := hP cap _ _ hσ _ hx3
      have hc3 : SInvU.capAt σ3 sl = some cap := hF.keep hc _ _ hx3
      have hcov : covR rem ⊆ covR cap := hF.cov cap _ _ _ hx3
      have hrem : NotIV t sl ∨ rem = .nullCap := hR hσ.2 hc hx3
      have hO4 : NI t σ3 → IrqOutV (fun _ => t) (vCap sl rem (uV σ3)) ∧ IVV t (vCap sl rem (uV σ3)) := fun h =>
        ⟨irqOut_vCap h.1 (covBy_of hc3 hcov) sl, iv_vCap h.2 hrem⟩
      try dsimp only at hy3
      split at hy3
      · rw [mem_ret_ok hy3]; exact hO3
      · split at hy3
        · obtain ⟨z, hz, ⟨u, -, hy4⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy3
          · obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
            rw [mem_ret_ok hy4]
            have hv4 : uV σ4 = vCap sl rem (uV σ3) := hv_setCap rem sl (uV σ3) σ3 rfl _ hx4
            show IrqOutV (fun _ => t) (uV σ4) ∧ IVV t (uV σ4); rw [hv4]; exact hO4 hO3
          · obtain ⟨x, -, hx⟩ := mem_liftE' hz
            rw [hx] at her; cases her
        · obtain ⟨z, hz, H⟩ := mem_bindE' hy3
          obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
          obtain ⟨a, -, hy4⟩ | ⟨er, her, -⟩ := H
          swap
          · cases her
          have hv4 : uV σ4 = vCap sl rem (uV σ3) := hv_setCap rem sl (uV σ3) σ3 rfl _ hx4
          have hO5 : NI t σ4 := by show IrqOutV (fun _ => t) (uV σ4) ∧ IVV t (uV σ4); rw [hv4]; exact hO4 hO3
          have hc4 : SInvU.capAt σ4 sl = some rem := by
            show (uV σ4).2.1 sl = some rem; rw [hv4, vCap_cap, if_pos rfl]
          obtain ⟨z, hz, H⟩ := mem_bindE' hy4
          have hI5 : NI t z.2 := hrec (.reduceZombieCall rem sl e) σ4 ⟨hO5, hc4⟩ z hz
          obtain ⟨a, -, hy5⟩ | ⟨er, -, rfl⟩ := H
          · obtain ⟨z6, hz6, H⟩ := mem_bindE' hy5
            have hv6 : uV z6.2 = uV z.2 := uk_preemptionPoint (uvw := uV z.2) z.2 rfl z6 hz6
            have hI6 : NI t z6.2 := by show IrqOutV (fun _ => t) (uV z6.2) ∧ IVV t (uV z6.2); rw [hv6]; exact hI5
            obtain ⟨a, -, hy6⟩ | ⟨er, -, rfl⟩ := H
            · exact hrec (.finaliseSlotCall sl e) z6.2 hI6 y hy6
            · exact hI6
          · exact hI5
  | reduceZombieCall c s e =>
    cases c with
    | zombie ptr bits n =>
      cases n with
      | zero => intro σ _ y hy; exact (rz_failG rfl hy).elim
      | succ n =>
        cases e with
        | false =>
          intro σ hσ y hy
          obtain ⟨hσ, hcs⟩ := hσ
          have h1 : NotIV t (firstCslotOf (.zombie ptr bits (n + 1))) :=
            notIV_of_cov (w := uV σ) hσ.1 hcs (by simp [firstCslotOf, covR, capRng, objRefs])
          have h2 : NotIV t s := notIV_of_held (w := uV σ) hσ.2 hcs (fun e => by cases e)
          refine (show IKE (NI t) (recDelFG Fn f (.reduceZombieCall (.zombie ptr bits (n + 1)) s false)) by
            simp only [recDelFG, withoutPreemption]
            repeat' (first | exact ni_capSwapForDelete h1 h2 | ik_step0 | ik_unfold)) σ hσ y hy
        | true =>
          intro σ hσ y hy
          replace hσ := hσ.1
          simp only [recDelFG, withoutPreemption] at hy
          obtain ⟨z, hz, ⟨es, hes, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
          · obtain rfl := mem_ret_ok hz
            cases hes
            try dsimp only at hy
            obtain ⟨z, hz, H⟩ := mem_bindE' hy
            have hp : NI t z.2 := hrec (.cTEDeleteCall _ _) σ hσ z hz
            rcases H with ⟨a, ha, hy⟩ | ⟨er, -, rfl⟩
            swap
            · exact hp
            obtain ⟨z2, hz2, ⟨nc, hnc, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
            swap
            · obtain ⟨x, -, hx⟩ := mem_liftE' hz2
              rw [hx] at her; cases her
            obtain ⟨⟨nc', σ5⟩, hx5, rfl⟩ := mem_liftE' hz2
            cases hnc
            obtain ⟨e5, hc5⟩ := getCap_capAt hx5
            simp only at e5 hc5
            subst e5
            try dsimp only at hy
            split at hy
            · rename_i hnz
              subst hnz
              obtain ⟨z3, hz3, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
              · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz3
                rw [mem_ret_ok hy]
                have hv := hv_setCap (.zombie ptr bits n) s (uV z.2) z.2 rfl _ hx
                show IrqOutV (fun _ => t) (uV x.2) ∧ IVV t (uV x.2)
                rw [hv]
                exact ⟨irqOut_vCap hp.1 (covBy_of hc5 (fun q hq => by simpa [covR, capRng, objRefs] using hq)) s,
                  iv_vCap hp.2 (Or.inl (notIV_of_held (w := uV z.2) hp.2 hc5 (fun e => by cases e)))⟩
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
            · obtain ⟨z3, hz3, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
              · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz3
                obtain ⟨-, rfl⟩ := hx
                rw [mem_ret_ok hy]
                exact hp
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
          · obtain rfl := mem_ret_ok hz; cases her
    | _ => intro σ _ y hy; exact (rz_failG rfl hy).elim

theorem ni_recDelG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (NI t) (Fn c b))
    (hR : ∀ {w : UView}, IVV t w → ∀ {sl : CslotPtr} {cap : Cap}, w.2.1 sl = some cap → ∀ {σ : State Unit}
      {x : (Cap × Cap) × State Unit} {fin : Bool}, x ∈ (Fn cap fin σ).1 → NotIV t sl ∨ x.1.1 = .nullCap) (k : RecDelCall) : HR (IPre t k) (fun _ => NI t) (recDelG Fn k) := by
  unfold recDelG
  exact hr_lfp (IPre t) (fun _ _ => NI t) (fun f hf k => ni_recDelFG hF hP hR f hf k) k

theorem iw_capDeleteG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (NI t) (Fn c b))
    (hR : ∀ {w : UView}, IVV t w → ∀ {sl : CslotPtr} {cap : Cap}, w.2.1 sl = some cap → ∀ {σ : State Unit}
      {x : (Cap × Cap) × State Unit} {fin : Bool}, x ∈ (Fn cap fin σ).1 → NotIV t sl ∨ x.1.1 = .nullCap)
    (hIO : ∀ (K : Irq → ObjRef) c b, IK (IO K) (Fn c b)) (slot : CslotPtr) : IKE (SI N t) (capDeleteG Fn slot) := by
  unfold capDeleteG
  refine ike_bind (iw_of (fun K => p3_of (ikN_recDel_cteG hF _ _) (io_recDelG hF (hIO K) _))
    fun σ h y hy => (ni_recDelG hF hP hR (.cTEDeleteCall slot true) σ ⟨h.2.1, h.2.2⟩ y hy).2) fun _ => ike_returnOk _

theorem iw_capRevokeFG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (NI t) (Fn c b))
    (hR : ∀ {w : UView}, IVV t w → ∀ {sl : CslotPtr} {cap : Cap}, w.2.1 sl = some cap → ∀ {σ : State Unit}
      {x : (Cap × Cap) × State Unit} {fin : Bool}, x ∈ (Fn cap fin σ).1 → NotIV t sl ∨ x.1.1 = .nullCap)
    (hIO : ∀ (K : Irq → ObjRef) c b, IK (IO K) (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IK (SI N t) (f k)) (sl : CslotPtr) : IKE (SI N t) (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IKE (SI N t) (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  iw_auto
  all_goals first | exact hrec' _ | exact iw_capDeleteG hF hP hR hIO _ | apply iw_capDeleteG hF hP hR hIO

theorem iw_capRevokeG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (NI t) (Fn c b))
    (hR : ∀ {w : UView}, IVV t w → ∀ {sl : CslotPtr} {cap : Cap}, w.2.1 sl = some cap → ∀ {σ : State Unit}
      {x : (Cap × Cap) × State Unit} {fin : Bool}, x ∈ (Fn cap fin σ).1 → NotIV t sl ∨ x.1.1 = .nullCap)
    (hIO : ∀ (K : Irq → ObjRef) c b, IK (IO K) (Fn c b))
    (sl : CslotPtr) : IKE (SI N t) (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => iw_capRevokeFG hF hP hR hIO hf k) sl

end

end Fl4Proofs.P3.SInvIV
