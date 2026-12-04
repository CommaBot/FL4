/-
P3 (line mmuAD, Wave 3 finish-fact families): P3/SpecInvFoD's `fo_step` and its tops over a finaliser `Fn`
(`recDelFG` / `capDeleteG` / `capRevokeG`), the finaliser's facts as hypotheses.
Written by `handoff/tools/gen_finlong.py`. No named premise.
-/
import Fl4Proofs.P3.SpecInvFoD
import Fl4Proofs.P3.VmFinGenBase
import Fl4Proofs.P3.VmFinGenLRd
open Classical

namespace Fl4Proofs.P3.SInvF
open Fl4Spec Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU
noncomputable section
set_option maxHeartbeats 2000000
set_option maxErrors 2000

open Fl4Proofs.P3.VmFin

theorem fo_stepG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (FN []) (Fn c b))
    (hTr : ∀ {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit},
      y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 → ∀ {s : CslotPtr}, SInvU.capAt y.2 s = some cap → ¬ capRemoveable y.1.1 s →
      TcSafe (oL y.2 ++ []) y.2 s y.1.1)
    (hTm : ∀ {K : List ObjRef} {σ : State Unit}, SInvU.UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
      ∀ {y : (Cap × Cap) × State Unit}, y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
      SInvU.capAt y.2 s = some cap → capRemoveable y.1.1 s → TcSafe K y.2 s .nullCap)
    (f : RecDelCall → NonDet (State Unit) (Except Unit (Bool × Cap)))
    (hrec : ∀ k, HR (FPre k) (FPost k) (f k)) (k : RecDelCall) :
    HR (FPre k) (FPost k) (recDelFG Fn f k : NonDet (State Unit) (Except Unit (Bool × Cap))) := by
  cases k with
  | cTEDeleteCall s e =>
    intro σ hσ y hy
    simp only [recDelFG, withoutPreemption] at hy
    obtain ⟨z, hz, ⟨a, ha, hy⟩ | ⟨er, -, rfl⟩⟩ := mem_bindE' hy
    · have hp := hrec (.finaliseSlotCall s e) σ hσ z hz
      obtain ⟨b, info⟩ := a
      have hp2 := hp.1.2 b info ha
      try dsimp only at hy
      obtain ⟨z2, hz2, ⟨u, hu, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
      · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz2
        rw [mem_ret_ok hy]; try dsimp only
        unfold NonDet.when at hx
        split at hx
        · rename_i heb
          have hbt : b = true := by
            cases b
            · obtain ⟨he, -⟩ := hp2.2 rfl
              subst he
              simp at heb
            · rfl
          subst hbt
          have hsafe : ∀ c, SInvU.capAt z.2 s = some c → SafeDelV (uV z.2) s c := hp2.1 rfl
          obtain ⟨h1, h2⟩ := hv_emptySlotN0 s info z.2 ⟨hp.1.1, hsafe⟩ x hx
          have hts := hp.2.2 info (by rw [ha])
          have hF := fo_emptySlot_ts s info z.2 hts (fn_ilf hp.2.1) x hx
          exact ⟨⟨h1, fun _ _ _ => Or.inl h2⟩,
            ⟨⟨hF.1, nq_emptySlot s info z.2 hp.2.1.1.2 x hx⟩, hF.2⟩⟩
        · rename_i heb
          obtain rfl := Set.mem_singleton_iff.1 hx
          have hb : b = false := by
            cases b
            · rfl
            · exact absurd (Or.inr rfl) heb
          exact ⟨⟨hp.1.1, fun _ _ _ => Or.inr (hp2.2 hb).2⟩, hp.2.1⟩
      · obtain ⟨x, -, hx⟩ := mem_liftE' hz2
        rw [hx] at her; cases her
    · have hp := hrec (.finaliseSlotCall s e) σ hσ z hz
      exact ⟨⟨hp.inv, fun a ha _ => by cases ha⟩, hp.fn⟩
  | finaliseSlotCall s e =>
    intro σ hσ y hy
    obtain ⟨hI, hL⟩ := hσ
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
      refine ⟨⟨hI, fun b info h => ?_⟩, hL, fun _ _ => tcSafe_of_not fun t e => by rw [hc] at e; cases e⟩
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
      have hL3 : FN [] σ3 := hP cap _ _ hL _ hx3
      have hrem := hTr (s := s) hx3
      have hrmv := hTm (K := oL σ3 ++ []) hI hc hx3
      obtain ⟨rem, cl⟩ := rc
      obtain ⟨hI3, hc3, hB3, hC3⟩ := hF.step hI hc hnn hx3
      try dsimp only at hI3
      try dsimp only at hc3
      try dsimp only at hB3
      try dsimp only at hC3
      try dsimp only at hrem
      try dsimp only at hrmv
      try dsimp only at hy3
      split at hy3
      · rename_i hrm
        rw [mem_ret_ok hy3]; try dsimp only
        refine ⟨⟨hI3, fun b info h => ?_⟩, hL3, fun info h => ?_⟩
        · cases h
          refine ⟨fun _ c hc' => ?_, fun h => by cases h⟩
          rw [hc3] at hc'; cases hc'
          exact hB3 hrm
        · exact hrmv hc3 hrm
      · rename_i hrm
        have hW := hC3 hrm
        have hT : TcSafe (oL σ3 ++ []) σ3 s rem := hrem hc3 hrm
        have hFs : ∀ σ4 u, (u, σ4) ∈ (setCap (Z := Unit) rem s σ3).1 → FN [] σ4 := fun σ4 u hx4 =>
          let hF := fo_setCap_p rem s σ3 hT (fn_ilf hL3) _ hx4
          ⟨⟨hF.1, nq_setCap rem s σ3 hL3.1.2 _ hx4⟩, hF.2⟩
        split at hy3
        · rename_i hcy
          obtain ⟨z, hz, ⟨u, -, hy4⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy3
          · obtain ⟨⟨u', σ4⟩, hx4, rfl⟩ := mem_liftE' hz
            rw [mem_ret_ok hy4]; try dsimp only
            have hv4 : uV σ4 = vCap s rem (uV σ3) := hv_setCap rem s (uV σ3) σ3 rfl _ hx4
            refine ⟨⟨by show UtInv''V (uV σ4); rw [hv4]; exact hW, fun b info h => ?_⟩,
              hFs σ4 u' hx4, fun info h => by cases h⟩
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
          have hL4 : FN [] σ4 := hFs σ4 u' hx4
          have hc4 : SInvU.capAt σ4 s = some rem := by
            show (uV σ4).2.1 s = _
            rw [hv4, vCap_cap, if_pos rfl]
          have hpre : FPre (.reduceZombieCall rem s e) σ4 := by
            refine ⟨⟨hI4, hc4, hrm, fun hcz => ?_⟩, hL4⟩
            by_contra hne
            exact hcy ⟨hcz, hne⟩
          obtain ⟨z, hz, H⟩ := mem_bindE' hy4
          have hP5 := hrec _ σ4 hpre z hz
          obtain ⟨a, -, hy5⟩ | ⟨er, -, rfl⟩ := H
          · obtain ⟨z6, hz6, H⟩ := mem_bindE' hy5
            have hv6 : uV z6.2 = uV z.2 := uk_preemptionPoint (uvw := uV z.2) z.2 rfl z6 hz6
            have hI6 : UtInv'' z6.2 := by show UtInv''V (uV z6.2); rw [hv6]; exact hP5.inv
            have hL6 : FN [] z6.2 := fo_preemptionPoint z.2 hP5.fn z6 hz6
            obtain ⟨a, -, hy6⟩ | ⟨er, -, rfl⟩ := H
            · exact hrec (.finaliseSlotCall s e) z6.2 ⟨hI6, hL6⟩ y hy6
            · exact ⟨⟨hI6, fun _ _ h => by cases h⟩, hL6, fun _ h => by cases h⟩
          · exact ⟨⟨hP5.inv, fun _ _ h => by cases h⟩, hP5.fn, fun _ h => by cases h⟩
  | reduceZombieCall c s e =>
    intro σ hσ y hy
    obtain ⟨⟨hI, hc, hnr, hcy⟩, hL⟩ := hσ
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
                refine ⟨?_, fo_capSwapForDelete _ s σ hL x hx⟩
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
            have hp := hrec (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) σ ⟨hI, hL⟩ z hz
            rcases H with ⟨a, ha, hy⟩ | ⟨er, -, rfl⟩
            swap
            · exact ⟨hp.1.1, hp.2⟩
            have hend := hp.1.2 a ha rfl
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
                have hF := fo_setCap_p (K := []) (.zombie ptr bits n) s z.2
                  (tcSafe_of_not fun t e => by rw [hc5] at e; cases e) (fn_ilf hp.2) x hx
                refine ⟨?_, ⟨hF.1, nq_setCap _ s z.2 hp.2.1.2 x hx⟩, hF.2⟩
                show UtInv''V (uV x.2)
                rw [hv]
                exact utN_shrink hp.1.1 hc5 hnr hend
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
            · obtain ⟨z3, hz3, ⟨u, -, hy⟩ | ⟨er, her, rfl⟩⟩ := mem_bindE' hy
              · obtain ⟨x, hx, rfl⟩ := mem_liftE' hz3
                obtain ⟨-, rfl⟩ := hx
                rw [mem_ret_ok hy]; try dsimp only
                exact ⟨hp.1.1, hp.2⟩
              · obtain ⟨x, -, hx⟩ := mem_liftE' hz3
                rw [hx] at her; cases her
          · obtain rfl := mem_ret_ok hz; cases her
    | _ => exact (rz_failG rfl hy).elim

theorem fo_recDelG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (FN []) (Fn c b))
    (hTr : ∀ {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit},
      y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 → ∀ {s : CslotPtr}, SInvU.capAt y.2 s = some cap → ¬ capRemoveable y.1.1 s →
      TcSafe (oL y.2 ++ []) y.2 s y.1.1)
    (hTm : ∀ {K : List ObjRef} {σ : State Unit}, SInvU.UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
      ∀ {y : (Cap × Cap) × State Unit}, y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
      SInvU.capAt y.2 s = some cap → capRemoveable y.1.1 s → TcSafe K y.2 s .nullCap) (k : RecDelCall) : HR (FPre k) (FPost k) (recDelG Fn k : NonDet (State Unit) (Except Unit (Bool × Cap))) := by
  unfold recDelG
  exact hr_lfp FPre FPost (fun f hf k => fo_stepG hF hP hTr hTm f hf k) k

theorem fou_capDeleteG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (FN []) (Fn c b))
    (hTr : ∀ {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit},
      y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 → ∀ {s : CslotPtr}, SInvU.capAt y.2 s = some cap → ¬ capRemoveable y.1.1 s →
      TcSafe (oL y.2 ++ []) y.2 s y.1.1)
    (hTm : ∀ {K : List ObjRef} {σ : State Unit}, SInvU.UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
      ∀ {y : (Cap × Cap) × State Unit}, y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
      SInvU.capAt y.2 s = some cap → capRemoveable y.1.1 s → TcSafe K y.2 s .nullCap) (slot : CslotPtr) : IKE FU (capDeleteG Fn slot) := by
  unfold capDeleteG
  exact ike_bind (fun σ h y hy => let hp := fo_recDelG hF hP hTr hTm (.cTEDeleteCall slot true) σ ⟨h.2, h.1⟩ y hy
                                  ⟨hp.fn, hp.inv⟩) fun _ => ike_returnOk _

theorem fou_capRevokeFG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (FN []) (Fn c b))
    (hTr : ∀ {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit},
      y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 → ∀ {s : CslotPtr}, SInvU.capAt y.2 s = some cap → ¬ capRemoveable y.1.1 s →
      TcSafe (oL y.2 ++ []) y.2 s y.1.1)
    (hTm : ∀ {K : List ObjRef} {σ : State Unit}, SInvU.UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
      ∀ {y : (Cap × Cap) × State Unit}, y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
      SInvU.capAt y.2 s = some cap → capRemoveable y.1.1 s → TcSafe K y.2 s .nullCap)
    {f : CslotPtr → NonDet (State Unit) (Except Unit Unit)}
    (hrec : ∀ k, IK FU (f k)) (sl : CslotPtr) : IKE FU (capRevokeFG (capDeleteG Fn) f sl) := by
  have hrec' : ∀ k, IKE FU (ε := Unit) (f k : NonDetE (State Unit) Unit Unit) := hrec
  unfold capRevokeFG withoutPreemption selectExt
  repeat' (first
    | (with_reducible exact fou_capDeleteG hF hP hTr hTm _) | (with_reducible exact fou_preemptionPoint)
    | (with_reducible exact hrec' _) | ik_step0 | ik_unfold | (unfold NonDetE.whenE))
  all_goals exact hrec' _

theorem fou_capRevokeG {Fn : FinFn} (hF : FinFacts Fn) (hP : ∀ c b, IK (FN []) (Fn c b))
    (hTr : ∀ {σ : State Unit} {cap : Cap} {y : (Cap × Cap) × State Unit},
      y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 → ∀ {s : CslotPtr}, SInvU.capAt y.2 s = some cap → ¬ capRemoveable y.1.1 s →
      TcSafe (oL y.2 ++ []) y.2 s y.1.1)
    (hTm : ∀ {K : List ObjRef} {σ : State Unit}, SInvU.UtInv'' σ → ∀ {s : CslotPtr} {cap : Cap}, SInvU.capAt σ s = some cap →
      ∀ {y : (Cap × Cap) × State Unit}, y ∈ (Fn cap (decide (isFinalCap' (Z := Unit) cap σ)) σ).1 →
      SInvU.capAt y.2 s = some cap → capRemoveable y.1.1 s → TcSafe K y.2 s .nullCap) (sl : CslotPtr) : IKE FU (capRevokeG (capDeleteG Fn) sl) := by
  unfold capRevokeG
  exact ik_lfp (fun f hf k => fou_capRevokeFG hF hP hTr hTm hf k) sl

end

end Fl4Proofs.P3.SInvF
