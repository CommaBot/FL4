/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `rec_del` / `cap_delete` reads_respects** (the real `rec_del` at `Z = DetExt`; port of
the A64 `ConfInvRecDel`). The relational induction carries membership in `rec_del` along, so that `RdCtxX.good` applies to every
recursive-call outcome. The finaliser's two-run statement is `finaliseCap_rr`; `X86HwP` is its hardware premise.
**Named premises**: the bundle `RdCtxX` (`ConfDelRecBX`), **[W]** and **[P]** as listed there. No [J].
-/
import Fl4Proofs.P4.ConfDelRecCX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Relational induction on the real `rec_del`, with membership in `rec_del` carried along (so that `ctx.good` applies to the recursive-call outcomes). -/
theorem rd_rel_induct2 (R : RecDelCall → State DetExt → State DetExt → Prop)
    (Q : RecDelCall → Except Unit (Bool × Cap) × State DetExt → Except Unit (Bool × Cap) × State DetExt → Prop)
    (step : ∀ c s t, R c s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) c).run s).1 →
      y ∈ ((recDelF recDel c).run t).1 → Q c x y)
    {c : RecDelCall} {s t : State DetExt} (hR : R c s t) {x y : Except Unit (Bool × Cap) × State DetExt}
    (hx : x ∈ ((recDel c).run s).1) (hy : y ∈ ((recDel c).run t).1) : Q c x y := by
  have hle : ∀ c' s', (({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2) : Set (Except Unit (Bool × Cap) × State DetExt) × Prop) ≤ ((recDel c').run s') :=
    fun c' s' => ⟨fun z hz => hz.1, fun h => h⟩
  have hf : ∀ k t, (recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) k).run t ≤
      (({z | z ∈ ((recDel k).run t).1 ∧ ∀ t', R k t t' → ∀ y', y' ∈ ((recDel k).run t').1 → Q k z y'}, ((recDel k).run t).2) :
        Set (Except Unit (Bool × Cap) × State DetExt) × Prop) := by
    intro k t
    have h1 := recDelF_mono (r := fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', R c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 → Q c' z y'},
        ((recDel c').run s').2)) (r' := recDel) hle k t
    have h2 := lfp_prefixedX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) k t
    have h3 := h1.trans h2
    refine ⟨fun y hy => ⟨h3.1 hy, fun t' hR y' hy' => ?_⟩, h3.2⟩
    exact step k t t' hR y y' hy ((lfp_unfoldX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) k t').1 hy')
  have := (Fl4Proofs.P3.lfp_le_prefixed (fun r c => recDelF r c)
    (fun k t => (({z | z ∈ ((recDel k).run t).1 ∧ ∀ t', R k t t' → ∀ y', y' ∈ ((recDel k).run t').1 → Q k z y'}, ((recDel k).run t).2) :
        Set (Except Unit (Bool × Cap) × State DetExt) × Prop)) hf c s).1 hx
  exact this.2 t hR y hy

/-- **One step of `rec_del` (preemption-free), two runs.** -/
theorem recDelRr_step [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) :
    ∀ c s t, RdRX aag l K c s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', RdRX aag l K c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 →
        RdQX aag l c' z y'}, ((recDel c').run s').2)) c).run s).1 →
      y ∈ ((recDelF recDel c).run t).1 → RdQX aag l c x y := by
  intro c s t R x y hx hy
  cases c with
  | cTEDeleteCall slot exposed =>
    have hown : aag.objAbs slot.1 = aag.subject := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    have Rf := R.withPre (.finaliseSlotCall slot exposed) hown
    simp only [recDelF] at hx hy
    rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
    · rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
      · obtain ⟨hG1, hrel⟩ := h1
        obtain ⟨hv, hI1, hA1⟩ := hrel t Rf (.ok b, t1) g1
        have hab : a = b := Except.ok.inj hv
        subst hab
        obtain ⟨success, cl⟩ := a
        obtain ⟨F1, R1⟩ := ctx.good _ _ _ hG1 R.ps R.ks hown (fun _ _ _ e => nomatch e)
        obtain ⟨G2, -⟩ := ctx.good _ _ _ g1 R.pt R.kt hown (fun _ _ _ e => nomatch e)
        have hcs : CdtLab aag s1 := CdtLab.ofPas F1.1 ctx.wf
        have hct : CdtLab aag t1 := CdtLab.ofPas G2.1 ctx.wf
        simp only [withoutPreemption] at hx1 hy1
        rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
        swap
        · exact (liftE_err h2).elim
        rcases bindE_mem hy1 with ⟨u', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
        swap
        · exact (liftE_err g2).elim
        have h2' := liftE_okD h2
        have g2' := liftE_okD g2
        have ex := returnOkE_mem hx2
        have ey := returnOkE_mem hy2
        subst ex ey
        refine ⟨rfl, ?_⟩
        rcases when_memS h2' with ⟨hc, hm⟩ | ⟨hc, e⟩ <;> rcases when_memS g2' with ⟨hc', hm'⟩ | ⟨hc', e'⟩
        · exact emptySlot_rr_any hI1 hA1 hsl hcs hct hm hm'
        · exact absurd hc hc'
        · exact absurd hc' hc
        · have e1 : s2 = s1 := (Prod.mk.inj e).2
          have e2 : t2 = t1 := (Prod.mk.inj e').2
          rw [e1, e2]; exact ⟨hI1, hA1⟩
      · obtain ⟨-, hrel⟩ := h1
        have hv := (hrel t Rf (.error e', t1) g1).1
        cases hv
    · obtain ⟨-, hrel⟩ := h1
      rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
      · have hv := (hrel t Rf (.ok b, t1) g1).1
        cases hv
      · exact hrel t Rf (.error e', t1) g1
  | finaliseSlotCall slot exposed => exact recDelRr_finSlot ctx slot exposed s t R x y hx hy
  | reduceZombieCall cap slot exposed =>
    obtain ⟨hown, hz⟩ := R.pre
    have hsl : aag.canRead slot.1 := canRead_of_owned hown
    cases cap
    case zombie ptr bits num =>
      cases num with
      | zero => simp only [recDelF] at hx; cases exposed <;> exact (liftE_fail hx).elim
      | succ n =>
        have hptr : aag.objAbs ptr = aag.subject := hz _ _ _ rfl
        have hpr : aag.canRead ptr := canRead_of_owned hptr
        cases exposed with
        | false =>
          simp only [recDelF, withoutPreemption] at hx hy
          rcases bindE_mem hx with ⟨es, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem h1)).1
          rcases bindE_mem hy with ⟨et, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem g1)).1
          obtain ⟨rfl, es1⟩ := returnOk_run h1
          obtain ⟨rfl, et1⟩ := returnOk_run g1
          obtain rfl : s = s1 := es1.symm
          obtain rfl : t = t1 := et1.symm
          rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
          swap
          · unfold NonDetE.assertE at h2; exact (liftE_err h2).elim
          rcases bindE_mem hy1 with ⟨u', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
          swap
          · unfold NonDetE.assertE at g2; exact (liftE_err g2).elim
          obtain ⟨-, es2⟩ := assertE_ok h2
          obtain ⟨-, et2⟩ := assertE_ok g2
          obtain rfl : s = s2 := es2.symm
          obtain rfl : t = t2 := et2.symm
          rcases bindE_mem hx2 with ⟨u3, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
          swap
          · exact (liftE_err h3).elim
          rcases bindE_mem hy2 with ⟨u3', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
          swap
          · exact (liftE_err g3).elim
          have hlab : aag.objAbs (firstCslotOf (.zombie ptr bits (n + 1))).1 = aag.objAbs slot.1 := by
            show aag.objAbs ptr = _
            rw [hptr, hown]
          obtain ⟨hI3, hA3⟩ := capSwapForDelete_rr R.rd R.af hpr hsl hlab (CdtLab.ofPas R.ps ctx.wf) (CdtLab.ofPas R.pt ctx.wf) (liftE_okD h3) (liftE_okD g3)
          have ex := returnOkE_mem hx3
          have ey := returnOkE_mem hy3
          subst ex ey
          exact ⟨rfl, hI3, hA3⟩
        | true =>
          simp only [recDelF, withoutPreemption] at hx hy
          rcases bindE_mem hx with ⟨es, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem h1)).1
          rcases bindE_mem hy with ⟨et, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
          swap
          · cases (Prod.mk.inj (returnOkE_mem g1)).1
          obtain ⟨rfl, es1⟩ := returnOk_run h1
          obtain ⟨rfl, et1⟩ := returnOk_run g1
          obtain rfl : s = s1 := es1.symm
          obtain rfl : t = t1 := et1.symm
          have hend : RdPre aag (.cTEDeleteCall (ptr, natToCref (zombieCteBits bits) n) false) := hptr
          have Rend := R.withPre _ hend
          rcases bindE_mem hx1 with ⟨v, s2, h2, hx2⟩ | ⟨e, s2, h2, rfl⟩
          · rcases bindE_mem hy1 with ⟨v', t2, g2, hy2⟩ | ⟨e', t2, g2, rfl⟩
            · obtain ⟨hG2, hrel2⟩ := h2
              obtain ⟨hv2, hI2, hA2⟩ := hrel2 t Rend (.ok v', t2) g2
              obtain ⟨F2, -⟩ := ctx.good _ _ _ hG2 R.ps R.ks hend (fun _ _ _ e => nomatch e)
              obtain ⟨G2, -⟩ := ctx.good _ _ _ g2 R.pt R.kt hend (fun _ _ _ e => nomatch e)
              rcases bindE_mem hx2 with ⟨nc, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
              swap
              · exact (liftE_err h3).elim
              rcases bindE_mem hy2 with ⟨nc', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
              swap
              · exact (liftE_err g3).elim
              have h3' := liftE_okD h3
              have g3' := liftE_okD g3
              obtain ⟨hnc, hs3, ht3⟩ := getCap_pair hI2 hA2 hsl h3' g3'
              dsimp only at hnc hs3 ht3
              subst hnc
              obtain rfl : s2 = s3 := hs3.symm
              obtain rfl : t2 = t3 := ht3.symm
              by_cases hn : nc = .zombie ptr bits (n + 1)
              · rw [if_pos hn] at hx3 hy3
                rcases bindE_mem hx3 with ⟨u4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
                swap
                · exact (liftE_err h4).elim
                rcases bindE_mem hy3 with ⟨u4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
                swap
                · exact (liftE_err g4).elim
                have ex := returnOkE_mem hx4
                have ey := returnOkE_mem hy4
                subst ex ey
                refine ⟨rfl, ?_⟩
                obtain ⟨p, cref⟩ := slot
                exact xci_setCap hI2 hA2 hsl (liftE_okD h4) (liftE_okD g4)
              · rw [if_neg hn] at hx3 hy3
                unfold NonDetE.assertE at hx3 hy3
                rcases bindE_mem hx3 with ⟨u4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
                swap
                · exact (liftE_err h4).elim
                rcases bindE_mem hy3 with ⟨u4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
                swap
                · exact (liftE_err g4).elim
                obtain ⟨-, e4⟩ := liftE_okD h4
                obtain ⟨-, e4'⟩ := liftE_okD g4
                have ex := returnOkE_mem hx4
                have ey := returnOkE_mem hy4
                have es4 : s4 = s2 := (Prod.mk.inj e4).2
                have et4 : t4 = t2 := (Prod.mk.inj e4').2
                subst ex ey
                rw [es4, et4]
                exact ⟨rfl, hI2, hA2⟩
            · obtain ⟨-, hrel2⟩ := h2
              have hv2 := (hrel2 t Rend (.error e', t2) g2).1
              cases hv2
          · obtain ⟨-, hrel2⟩ := h2
            rcases bindE_mem hy1 with ⟨v', t2, g2, hy2⟩ | ⟨e', t2, g2, rfl⟩
            · have hv2 := (hrel2 t Rend (.ok v', t2) g2).1
              cases hv2
            · exact hrel2 t Rend (.error e', t2) g2
    all_goals (simp only [recDelF] at hx; exact (liftE_fail hx).elim)

/-- **`rec_del` respects the equivalence.** -/
theorem recDel_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {c : RecDelCall} {s t : State DetExt}
    (R : RdRX aag l K c s t) {x y : Except Unit (Bool × Cap) × State DetExt} (hx : x ∈ ((recDel c).run s).1) (hy : y ∈ ((recDel c).run t).1) :
    RdQX aag l c x y :=
  rd_rel_induct2 (RdRX aag l K) (RdQX aag l) (recDelRr_step ctx) R hx hy

/-- **`cap_delete` at a slot of the subject's objects** (l4v `cap_delete_reads_respects`). -/
theorem capDelete_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {slot : CslotPtr} {s t : State DetExt}
    (R : RdRX aag l K (.cTEDeleteCall slot true) s t) {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((capDelete slot).run s).1)
    (hy : y ∈ ((capDelete slot).run t).1) : x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold capDelete at hx hy
  rcases bindE_mem hx with ⟨v, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨hv, hI, hA⟩ := recDel_rr ctx R h1 g1
      have ex := returnOkE_mem hx1
      have ey := returnOkE_mem hy1
      subst ex ey
      exact ⟨rfl, hI, hA⟩
    · have hv := (recDel_rr ctx R h1 g1).1
      cases hv
  · rcases bindE_mem hy with ⟨v', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · have hv := (recDel_rr ctx R h1 g1).1
      cases hv
    · obtain ⟨hv, hI, hA⟩ := recDel_rr ctx R h1 g1
      exact ⟨by cases e; cases e'; rfl, hI, hA⟩

end

end Fl4Proofs.P4
