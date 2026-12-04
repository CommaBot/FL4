/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvUtN5's `rd_step` and its tops over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`), the finaliser's facts as hypotheses.
Written by `handoff/tools/gen_finlong.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvUtN5
import Fl4Proofs.P3.VmFinGenBase
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv
noncomputable section
set_option maxHeartbeats 2000000

open Fl4Proofs.P3.VmFin

theorem rz_failG {Fn : FinFn} {f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap))} {c : Cap} {s : CslotPtr}
    {e : Bool} (h : (recDelFG Fn f (.reduceZombieCall c s e) : NonDet (State Unit) _) =
      (NonDetE.liftE (ε := Unit) (NonDet.fail : NonDet (State Unit) (Bool × Cap)) : NonDet (State Unit) _))
    {σ : State Unit} {y : Except Unit (Bool × Cap) × State Unit}
    (hy : y ∈ ((recDelFG Fn f (.reduceZombieCall c s e) : NonDet (State Unit) _) σ).1) : False := by
  rw [h] at hy
  obtain ⟨x, hx, -⟩ := mem_liftE' (m := (NonDet.fail : NonDet (State Unit) (Bool × Cap))) hy
  exact hx

theorem rd_stepG {Fn : FinFn} (hF : FinFacts Fn)
    (f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)))
    (hrec : ∀ k, HR (RPre k) (RPost k) (f k)) (k : RecDelCall) :
    HR (RPre k) (RPost k) (recDelFG Fn f k : NonDet (State Unit) (Except Unit (Bool × Cap))) := by
  cases k with
  | cTEDeleteCall s e =>
    intro σ hσ y hy
    simp only [recDelFG, withoutPreemption] at hy
    obtain ⟨z, hz, ⟨a, ha, hy⟩ | ⟨er, -, rfl⟩⟩ := mem_bindE' hy
    · have hp := hrec (.finaliseSlotCall s e) σ hσ z hz
      obtain ⟨b, info⟩ := a
      have hp2 := hp.2 b info ha
      try dsimp only at hy
      obtain ⟨z2, hz2, ⟨u, hu, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
      · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz2
        rw [mem_ret_ok hy]; try dsimp only
        unfold NonDet.when at hx
        split at hx
        · rename_i heb
          have hsafe : ∀ c, SInvU.capAt z.2 s = some c → SafeDelV (uV z.2) s c := by
            cases b
            · obtain ⟨he, -⟩ := hp2.2 rfl
              subst he
              simp at heb
            · exact hp2.1 rfl
          obtain ⟨h1, h2⟩ := hv_emptySlotN0 s info z.2 ⟨hp.1, hsafe⟩ x hx
          exact ⟨h1, fun _ _ _ => Or.inl h2⟩
        · rename_i heb
          obtain rfl := Set.mem_singleton_iff.1 hx
          have hb : b = false := by
            cases b
            · rfl
            · exact absurd (Or.inr rfl) heb
          exact ⟨hp.1, fun _ _ _ => Or.inr (hp2.2 hb).2⟩
      · obtain ⟨x, -, hx⟩ := mem_liftE' hz2
        rw [hx] at her; cases her
    · exact ⟨(hrec (.finaliseSlotCall s e) σ hσ z hz).inv, fun a ha _ => by cases ha⟩
  | finaliseSlotCall s e =>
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
    · rename_i hn
      subst hn
      rw [mem_ret_ok hy1]; try dsimp only
      refine ⟨hσ, fun b info h => ?_⟩
      cases h
      refine ⟨fun _ c hc' => ?_, fun h => by cases h⟩
      rw [hc] at hc'; cases hc'
      exact safeDel_of_sRefs rfl
    · rename_i hnn
      obtain ⟨z, hz, H⟩ := mem_bindE' hy1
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
      obtain ⟨hI3, hc3, hB3, hC3⟩ := hF.step hσ hc hnn hx3
      try dsimp only at hy3
      try dsimp only at hI3
      try dsimp only at hc3
      try dsimp only at hB3
      try dsimp only at hC3
      split at hy3
      · rename_i hrm
        rw [mem_ret_ok hy3]; try dsimp only
        refine ⟨hI3, fun b info h => ?_⟩
        cases h
        refine ⟨fun _ c hc' => ?_, fun h => by cases h⟩
        rw [hc3] at hc'; cases hc'
        exact hB3 hrm
      · rename_i hrm
        have hW := hC3 hrm
        split at hy3
        · rename_i hcy
          obtain ⟨z, hz, ⟨u, -, hy4⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy3
          · obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
            rw [mem_ret_ok hy4]; try dsimp only
            have hv4 : uV σ4 = vCap s rem (uV σ3) := hv_setCap rem s (uV σ3) σ3 rfl _ hx4
            refine ⟨by show UtInv''V (uV σ4); rw [hv4]; exact hW, fun b info h => ?_⟩
            cases h
            refine ⟨fun h => (by cases h), fun _ => ⟨by simpa using hcy.2, rem, ?_, ?_⟩⟩
            · show (uV σ4).2.1 s = _
              rw [hv4, vCap_cap, if_pos rfl]
            · obtain ⟨hcz, -⟩ := hcy
              cases rem with
              | zombie p bb n => exact ⟨p, bb, n, rfl, hcz⟩
              | _ => exact False.elim hcz
          · obtain ⟨x, -, hx⟩ := mem_liftE' hz
            rw [hx] at her; cases her
        · rename_i hcy
          obtain ⟨z, hz, H⟩ := mem_bindE' hy3
          obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
          obtain ⟨a, -, hy4⟩ | ⟨er, her, -⟩ := H
          swap
          · cases her
          have hv4 : uV σ4 = vCap s rem (uV σ3) := hv_setCap rem s (uV σ3) σ3 rfl _ hx4
          have hI4 : UtInv'' σ4 := by show UtInv''V (uV σ4); rw [hv4]; exact hW
          have hc4 : SInvU.capAt σ4 s = some rem := by
            show (uV σ4).2.1 s = _
            rw [hv4, vCap_cap, if_pos rfl]
          have hpre : RPre (.reduceZombieCall rem s e) σ4 := by
            refine ⟨hI4, hc4, hrm, fun hcz => ?_⟩
            by_contra hne
            exact hcy ⟨hcz, hne⟩
          obtain ⟨z, hz, H⟩ := mem_bindE' hy4
          have hI5 : UtInv'' z.2 := hrec _ σ4 hpre z hz
          obtain ⟨a, -, hy5⟩ | ⟨er, -, rfl⟩ := H
          · obtain ⟨z6, hz6, H⟩ := mem_bindE' hy5
            have hv6 : uV z6.2 = uV z.2 := uk_preemptionPoint (uvw := uV z.2) z.2 rfl z6 hz6
            have hI6 : UtInv'' z6.2 := by show UtInv''V (uV z6.2); rw [hv6]; exact hI5
            obtain ⟨a, -, hy6⟩ | ⟨er, -, rfl⟩ := H
            · exact hrec (.finaliseSlotCall s e) z6.2 hI6 y hy6
            · exact ⟨hI6, fun _ _ h => by cases h⟩
          · exact ⟨hI5, fun _ _ h => by cases h⟩
  | reduceZombieCall c s e =>
    intro σ hσ y hy
    obtain ⟨hI, hc, hnr, hcy⟩ := hσ
    cases c with
    | zombie ptr bits n =>
      cases n with
      | zero => exact (rz_failG rfl hy).elim
      | succ n =>
        cases e with
        | false =>
          simp only [recDelFG, withoutPreemption] at hy
          obtain ⟨z, hz, ⟨cn, hcn, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
          · obtain rfl := mem_ret_ok hz
            cases hcn
            try dsimp only at hy
            obtain ⟨z, hz, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
            · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz
              obtain ⟨hne, rfl⟩ := hx
              obtain ⟨z, hz, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
              · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz
                rw [mem_ret_ok hy]; try dsimp only
                show UtInv''V (uV x.2)
                refine hv_capSwapForDeleteN _ s σ ⟨hI, fun c1 c2 h1 h2 => ⟨fun _ => ?_, fun _ => ?_⟩⟩ x hx
                · exact posOK_of_nn hI.2 hc (fun e => by cases e)
                · exact posOK_firstSlot hI.2 hc
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz
                rw [hx] at her; cases her
            · obtain ⟨x, -, hx⟩ := mem_liftE' hz
              rw [hx] at her; cases her
          · obtain rfl := mem_ret_ok hz; cases her
        | true =>
          simp only [recDelFG, withoutPreemption] at hy
          obtain ⟨z, hz, ⟨es, hes, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
          · obtain rfl := mem_ret_ok hz
            cases hes
            try dsimp only at hy
            obtain ⟨z, hz, H⟩ := mem_bindE' hy
            have hp := hrec (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ hI z hz
            rcases H with ⟨a, ha, hy⟩ | ⟨er, -, rfl⟩
            swap
            · exact hp.1
            have hend := hp.2 a ha rfl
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
                rw [mem_ret_ok hy]; try dsimp only
                have hv := hv_setCap (.zombie ptr bits n) s (uV z.2) z.2 rfl _ hx
                show UtInv''V (uV x.2)
                rw [hv]
                exact utN_shrink hp.1 hc5 hnr hend
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
            · obtain ⟨z3, hz3, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
              · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz3
                obtain ⟨-, rfl⟩ := hx
                rw [mem_ret_ok hy]; try dsimp only
                exact hp.1
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
          · obtain rfl := mem_ret_ok hz; cases her
    | _ => exact (rz_failG rfl hy).elim

theorem hr_recDelG {Fn : FinFn} (hF : FinFacts Fn) (k : RecDelCall) :
    HR (RPre k) (RPost k) (recDelG Fn k : NonDet (State Unit) (Except Unit (Bool × Cap))) := by
  unfold recDelG
  exact hr_lfp RPre RPost (fun f hf k => rd_stepG hF f hf k) k

theorem ikN_recDel_cteG {Fn : FinFn} (hF : FinFacts Fn) (s : CslotPtr) (e : Bool) :
    IKE UtInv'' (recDelG Fn (.cTEDeleteCall s e)) :=
  fun σ hI y hy => (hr_recDelG hF (.cTEDeleteCall s e) σ hI y hy).inv

theorem ikN_recDel_finG {Fn : FinFn} (hF : FinFacts Fn) (s : CslotPtr) (e : Bool) :
    IKE UtInv'' (recDelG Fn (.finaliseSlotCall s e)) :=
  fun σ hI y hy => (hr_recDelG hF (.finaliseSlotCall s e) σ hI y hy).inv

theorem ikN_capDeleteG {Fn : FinFn} (hF : FinFacts Fn) (slot : CslotPtr) : IKE UtInv'' (capDeleteG Fn slot) := by
  unfold capDeleteG
  exact ike_bind (ikN_recDel_cteG hF slot true) fun _ => ike_returnOk _

end

end Fl4Proofs.P3.SInvU
