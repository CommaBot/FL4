/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtO1's `io_recDelF` and its tops over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`), the finaliser's facts as hypotheses.
Written by `handoff/tools/gen_finlong.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtO1
import Fl4Proofs.P3.VmFinGenBase
import Fl4Proofs.P3.VmFinGenLRd
import Fl4Proofs.P3.SpecInvUtO3
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 1000000
variable {N : Irq → ObjRef}

open Fl4Proofs.P3.VmFin

theorem io_recDelFG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b))
    (f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)))
    (hrec : ∀ k, IK (IO N) (f k)) (k : RecDelCall) :
    IKE (IO N) (recDelFG Fn f k) := by
  have hrec' : ∀ k, IKE (ε := Unit) (IO N) (f k : NonDetE (State Unit) Unit (Bool × Cap)) := hrec
  cases k with
  | cTEDeleteCall s e =>
    unfold recDelFG withoutPreemption; io0_auto
    all_goals exact hrec' _
  | finaliseSlotCall sl e =>
    intro σ hσ y hy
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
      have hO3 : IO N σ3 := hP cap _ _ hσ _ hx3
      have hc3 : SInvU.capAt σ3 sl = some cap := hF.keep hc _ _ hx3
      have hcov : covR rem ⊆ covR cap := hF.cov cap _ _ _ hx3
      have hO4 : IrqOutV N (vCap sl rem (uV σ3)) := irqOut_vCap hO3 (covBy_of hc3 hcov) sl
      try dsimp only at hy3
      split at hy3
      · rw [mem_ret_ok hy3]; exact hO3
      · split at hy3
        · obtain ⟨z, hz, ⟨u, -, hy4⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy3
          · obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
            rw [mem_ret_ok hy4]
            have hv4 : uV σ4 = vCap sl rem (uV σ3) := hv_setCap rem sl (uV σ3) σ3 rfl _ hx4
            show IrqOutV N (uV σ4); rw [hv4]; exact hO4
          · obtain ⟨x, -, hx⟩ := mem_liftE' hz
            rw [hx] at her; cases her
        · obtain ⟨z, hz, H⟩ := mem_bindE' hy3
          obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
          obtain ⟨a, -, hy4⟩ | ⟨er, her, -⟩ := H
          swap
          · cases her
          have hv4 : uV σ4 = vCap sl rem (uV σ3) := hv_setCap rem sl (uV σ3) σ3 rfl _ hx4
          have hO5 : IO N σ4 := by show IrqOutV N (uV σ4); rw [hv4]; exact hO4
          obtain ⟨z, hz, H⟩ := mem_bindE' hy4
          have hI5 : IO N z.2 := hrec _ σ4 hO5 z hz
          obtain ⟨a, -, hy5⟩ | ⟨er, -, rfl⟩ := H
          · obtain ⟨z6, hz6, H⟩ := mem_bindE' hy5
            have hv6 : uV z6.2 = uV z.2 := uk_preemptionPoint (uvw := uV z.2) z.2 rfl z6 hz6
            have hI6 : IO N z6.2 := by show IrqOutV N (uV z6.2); rw [hv6]; exact hI5
            obtain ⟨a, -, hy6⟩ | ⟨er, -, rfl⟩ := H
            · exact hrec _ z6.2 hI6 y hy6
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
          simp only [recDelFG, withoutPreemption]; io0_auto
        | true =>
          intro σ hσ y hy
          simp only [recDelFG, withoutPreemption] at hy
          obtain ⟨z, hz, ⟨es, hes, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
          · obtain rfl := mem_ret_ok hz
            cases hes
            try dsimp only at hy
            obtain ⟨z, hz, H⟩ := mem_bindE' hy
            have hp : IO N z.2 := hrec _ σ hσ z hz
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
                show IrqOutV N (uV x.2)
                rw [hv]
                exact irqOut_vCap hp (covBy_of hc5 (fun q hq => by simpa [covR, capRng, objRefs] using hq)) s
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

theorem io_recDelG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b)) (c : RecDelCall) : IKE (IO N) (recDelG Fn c) := by
  unfold recDelG
  exact ik_lfp (fun f hf k => io_recDelFG hF hP f hf k) c

theorem io_capDeleteG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b)) (slot : CslotPtr) : IKE (IO N) (capDeleteG Fn slot) := by
  unfold capDeleteG
  exact ike_bind (io_recDelG hF hP _) fun _ => ike_returnOk _

theorem p3_capDeleteG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b)) (slot : CslotPtr) : IKE (P3 N) (capDeleteG Fn slot) :=
  p3_of (ikN_capDeleteG hF slot) (io_capDeleteG hF hP slot)

theorem un_capRevokeFG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b))
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IK (P3 N) (f k)) (sl : CslotPtr) : IKE (P3 N) (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IKE (P3 N) (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  un_auto
  all_goals first | exact hrec' _ | exact p3_capDeleteG hF hP _ | apply p3_capDeleteG hF hP

theorem un_capRevokeG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (IO N) (Fn c b))
    (sl : CslotPtr) : IKE (P3 N) (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => un_capRevokeFG hF hP hf k) sl

end

end Fl4Proofs.P3.SInvU
