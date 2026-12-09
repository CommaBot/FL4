/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the `finaliseSlotCall` step of `rec_del`** in two runs (port of the A64
`ConfInvRecDel`), with the relations of the induction. **Named premises**: `RdCtxX` (**[W]**/**[P]**, `ConfDelRecBX`), `X86HwP`.
-/
import Fl4Proofs.P4.ConfDelRecBX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The relation between the two runs' start states. -/
structure RdRX (aag : PASX L) (l : L) (K : State DetExt → Prop) (c : RecDelCall) (s t : State DetExt) : Prop where
  rd : ReadsEquivX aag s t
  af : AffectsEquivX aag l s t
  ps : PasRefined aag s
  pt : PasRefined aag t
  ks : K s
  kt : K t
  pre : RdPre aag c

/-- The relation between the two runs' outcomes. -/
def RdQX (aag : PASX L) (l : L) : RecDelCall → Except Unit (Bool × Cap) × State DetExt → Except Unit (Bool × Cap) × State DetExt → Prop :=
  fun _ x y => x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2

/-- The sub-call relation: the same start states, the arguments of the sub-call. -/
theorem RdRX.withPre {aag : PASX L} {l : L} {K : State DetExt → Prop} {c : RecDelCall} {s t : State DetExt} (R : RdRX aag l K c s t) (c' : RecDelCall)
    (h : RdPre aag c') : RdRX aag l K c' s t := { rd := R.rd, af := R.af, ps := R.ps, pt := R.pt, ks := R.ks, kt := R.kt, pre := h }

/-- **The `finaliseSlotCall` step**, two runs. -/
theorem recDelRr_finSlot [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) :
    ∀ (slot : CslotPtr) (exposed : Bool) s t, RdRX aag l K (.finaliseSlotCall slot exposed) s t → ∀ x y,
      x ∈ ((recDelF (fun c' s' => ({z | z ∈ ((recDel c').run s').1 ∧ ∀ t', RdRX aag l K c' s' t' → ∀ y', y' ∈ ((recDel c').run t').1 →
        RdQX aag l c' z y'}, ((recDel c').run s').2)) (.finaliseSlotCall slot exposed)).run s).1 →
      y ∈ ((recDelF recDel (.finaliseSlotCall slot exposed)).run t).1 → RdQX aag l (.finaliseSlotCall slot exposed) x y := by
  intro slot exposed s t R x y hx hy
  have hown : aag.objAbs slot.1 = aag.subject := R.pre
  have hsl : aag.canRead slot.1 := canRead_of_owned hown
  simp only [recDelF, withoutPreemption] at hx hy
  rcases bindE_mem hx with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  rcases bindE_mem hy with ⟨capt, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (liftE_err g1).elim
  have h1' := liftE_okD h1
  have g1' := liftE_okD g1
  obtain ⟨hcapeq, hs1, ht1⟩ := getCap_pair R.rd R.af hsl h1' g1'
  obtain ⟨hcap, -⟩ := getCap_memC h1'
  obtain ⟨hcapt, -⟩ := getCap_memC g1'
  have hholder := getCap_holderX h1'
  have hholdert := getCap_holderX g1'
  dsimp only at hcapeq hs1 ht1 hcap hcapt
  subst hcapeq
  obtain rfl : s = s1 := hs1.symm
  obtain rfl : t = t1 := ht1.symm
  by_cases hnull : cap = .nullCap
  · rw [if_pos hnull] at hx1 hy1
    have ex := returnOkE_mem hx1
    have ey := returnOkE_mem hy1
    subst ex ey
    exact ⟨rfl, R.rd, R.af⟩
  rw [if_neg hnull] at hx1 hy1
  rcases bindE_mem hx1 with ⟨fin, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
  swap
  · exact (liftE_err h2).elim
  rcases bindE_mem hy1 with ⟨fint, t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
  swap
  · exact (liftE_err g2).elim
  have e2 : (fin, s2) = (decide (isFinalCap' cap s), s) := liftE_okD h2
  have e2' : (fint, t2) = (decide (isFinalCap' cap t), t) := liftE_okD g2
  obtain ⟨hf1, hf2⟩ := Prod.mk.inj e2
  obtain ⟨hf1', hf2'⟩ := Prod.mk.inj e2'
  have hag : isFinalCap' cap s ↔ isFinalCap' cap t := ctx.finAgree s t R.rd R.ps R.pt R.ks R.kt slot cap hsl hcap
  have hfin : fin = fint := by rw [hf1, hf1']; exact decide_eq_decide.mpr hag
  obtain rfl : s = s2 := hf2.symm
  obtain rfl : t = t2 := hf2'.symm
  subst hfin
  subst hf1
  rcases bindE_mem hx2 with ⟨res, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
  swap
  · exact (liftE_err h3).elim
  rcases bindE_mem hy2 with ⟨res', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
  swap
  · exact (liftE_err g3).elim
  have h3' := liftE_okD h3
  have g3' := liftE_okD g3
  have hdc : decide (isFinalCap' cap t) = decide (isFinalCap' cap s) := (decide_eq_decide.mpr hag).symm
  obtain ⟨hres, hI3, hA3⟩ := finaliseCap_rr R.rd R.af cap _ (ctx.pre s cap slot R.ps R.ks hcap hown)
    (hdc ▸ ctx.pre t cap slot R.pt R.kt hcapt hown) (fun irq e _ => ctx.irq s t irq slot R.ps R.pt R.ks R.kt (e ▸ hcap) hown)
    _ h3' _ g3'
  dsimp only at hres hI3 hA3
  subst hres
  obtain ⟨rem, cl⟩ := res
  obtain ⟨P3, K3, Z3, C3⟩ := ctx.fin cap s slot R.ps R.ks hholder hcap hown _ h3'
  have hdec : decide (isFinalCap' cap s) = decide (isFinalCap' cap t) := decide_eq_decide.mpr hag
  obtain ⟨P3', K3', Z3', C3'⟩ := ctx.fin cap t slot R.pt R.kt hholdert hcapt hown _ (by rw [← hdec]; exact g3')
  dsimp only at Z3 C3 Z3' C3' hx3 hy3
  by_cases hrm : capRemoveable rem slot
  · rw [if_pos hrm] at hx3 hy3
    have ex := returnOkE_mem hx3
    have ey := returnOkE_mem hy3
    subst ex ey
    exact ⟨rfl, hI3, hA3⟩
  rw [if_neg hrm] at hx3 hy3
  by_cases hcy : capCyclicZombie rem slot ∧ ¬ exposed = true
  · rw [if_pos hcy] at hx3 hy3
    rcases bindE_mem hx3 with ⟨u, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy3 with ⟨u', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    have ex := returnOkE_mem hx4
    have ey := returnOkE_mem hy4
    subst ex ey
    refine ⟨rfl, ?_⟩
    obtain ⟨p, cref⟩ := slot
    exact xci_setCap hI3 hA3 hsl (liftE_okD h4) (liftE_okD g4)
  rw [if_neg hcy] at hx3 hy3
  rcases bindE_mem hx3 with ⟨u, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
  swap
  · exact (liftE_err h4).elim
  rcases bindE_mem hy3 with ⟨u', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
  swap
  · exact (liftE_err g4).elim
  have h4' := liftE_okD h4
  have g4' := liftE_okD g4
  obtain ⟨P4, K4⟩ := ctx.setCap cap s slot R.ps R.ks hcap hown _ h3' hrm _ h4'
  obtain ⟨P4', K4'⟩ := ctx.setCap cap t slot R.pt R.kt hcapt hown _ (by rw [← hdec]; exact g3') hrm _ g4'
  obtain ⟨hI4, hA4⟩ : ReadsEquivX aag s4 t4 ∧ AffectsEquivX aag l s4 t4 := by
    obtain ⟨p, cref⟩ := slot
    exact xci_setCap hI3 hA3 hsl h4' g4'
  have hz : RdPre aag (.reduceZombieCall rem slot exposed) := ⟨hown, fun p b n e => by subst e; exact zombie_ownedX P3 C3 hown⟩
  have R4 : RdRX aag l K (.reduceZombieCall rem slot exposed) s4 t4 :=
    { rd := hI4, af := hA4, ps := P4, pt := P4', ks := K4, kt := K4', pre := hz }
  rcases bindE_mem hx4 with ⟨v, s5, h5, hx5⟩ | ⟨e, s5, h5, rfl⟩
  · rcases bindE_mem hy4 with ⟨v', t5, g5, hy5⟩ | ⟨e', t5, g5, rfl⟩
    · obtain ⟨hG5, hrel5⟩ := h5
      obtain ⟨hv5, hI5, hA5⟩ := hrel5 t4 R4 (.ok v', t5) g5
      obtain ⟨F5, -⟩ := ctx.good _ _ _ hG5 P4 K4 hz (fun _ _ _ e => by cases e; exact setCap_holds h4')
      obtain ⟨G5, -⟩ := ctx.good _ _ _ g5 P4' K4' hz (fun _ _ _ e => by cases e; exact setCap_holds g4')
      rcases bindE_mem hx5 with ⟨w, s6, h6, hx6⟩ | ⟨e, s6, h6, rfl⟩
      · rcases bindE_mem hy5 with ⟨w', t6, g6, hy6⟩ | ⟨e', t6, g6, rfl⟩
        · obtain ⟨-, hI6, hA6⟩ := preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.1 F5.2) h6 g6
          have Pp := ctx.pp _ _ F5.1 F5.2 h6
          have Pp' := ctx.pp _ _ G5.1 G5.2 g6
          obtain ⟨-, hrel7⟩ := hx6
          have R7 : RdRX aag l K (.finaliseSlotCall slot exposed) s6 t6 :=
            { rd := hI6, af := hA6, ps := Pp.1, pt := Pp'.1, ks := Pp.2, kt := Pp'.2, pre := hown }
          exact hrel7 t6 R7 y hy6
        · have hv := (preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.1 F5.2) h6 g6).1
          cases hv
      · rcases bindE_mem hy5 with ⟨w', t6, g6, hy6⟩ | ⟨e', t6, g6, rfl⟩
        · have hv := (preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.1 F5.2) h6 g6).1
          cases hv
        · obtain ⟨-, hI6, hA6⟩ := preemptionPoint_rr aag l hI5 hA5 (ctx.curSc _ F5.1 F5.2) h6 g6
          exact ⟨by cases e; cases e'; rfl, hI6, hA6⟩
    · obtain ⟨-, hrel5⟩ := h5
      have hv5 := (hrel5 t4 R4 (.error e', t5) g5).1
      cases hv5
  · obtain ⟨-, hrel5⟩ := h5
    rcases bindE_mem hy4 with ⟨v', t5, g5, hy5⟩ | ⟨e', t5, g5, rfl⟩
    · have hv5 := (hrel5 t4 R4 (.ok v', t5) g5).1
      cases hv5
    · exact hrel5 t4 R4 (.error e', t5) g5

end

end Fl4Proofs.P4
