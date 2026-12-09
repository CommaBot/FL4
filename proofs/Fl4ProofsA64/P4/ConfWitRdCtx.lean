/-
P4 (DESIGN.md §9), confidentiality **C4, the concrete `RdCtx` K-side witness** (satisfiability only).

`RdCtx` (`ConfInvRecDel`) is instantiated at a two-label policy and a narrow loop invariant `RdK`: every cap in any slot is null, or a Zombie in a slot the subject reads
(so `silc` is `FinalObs` by the shape of the caps, `fc` is `finaliseCap_pure`), and the running scheduling context is readable. **Declared limit**: the witness covers only
states without endpoint / thread / arch caps (no live caps at all but the Zombies the recursion leaves). No premises beyond `hFnArch` (a theorem, `ConfTruncArch`).
-/
import Fl4ProofsA64.P4.ConfTruncArch
import Fl4ProofsA64.P4.ConfInvFinCap
import Fl4ProofsA64.P4.ConfSignal
import Fl4ProofsA64.P4.AcUtKeep
import Fl4ProofsA64.P4.AcFinInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The caps a slot of the witness may hold. -/
def CapG (aag : PASA L) (q : CslotPtr) (c : Cap) : Prop :=
  c = .nullCap ∨ ((∃ p b n, c = .zombie p b n) ∧ aag.canRead q.1)

/-- The narrow loop invariant at `Unit`. -/
def RdK (aag : PASA L) (σ : State Unit) : Prop :=
  (∀ q c, capsOfState σ q = some c → CapG aag q c) ∧ aag.canRead σ.curSc

theorem canRead_owned {aag : PASA L} {x : ObjRef} (h : aag.objAbs x = aag.subject) : aag.canRead x := by
  unfold PAS.canRead; rw [h]; exact .lrefl

theorem CapG.owned {aag : PASA L} {q q' : CslotPtr} {c : Cap} (h : CapG aag q c) (o : aag.objAbs q'.1 = aag.subject) : CapG aag q' c :=
  h.elim Or.inl fun h => Or.inr ⟨h.1, canRead_owned o⟩

theorem RdK.of_same {aag : PASA L} {σ σ' : State Unit} (h : RdK aag σ) (hk : σ'.kheap = σ.kheap) (hc : σ'.curSc = σ.curSc) : RdK aag σ' :=
  ⟨fun q c hq => h.1 q c (by rwa [capsOfState_of_kheap hk] at hq), by rw [hc]; exact h.2⟩

theorem RdK.setCap {aag : PASA L} {σ : State Unit} (h : RdK aag σ) {c : Cap} {slot : CslotPtr} {x : Unit × State Unit}
    (hg : CapG aag slot c) (hx : x ∈ ((setCap c slot : SMonad Unit Unit) σ).1) : RdK aag x.2 := by
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hk, hup, rfl⟩ := setCap_mem hx
  refine ⟨fun q c' hq => ?_, h.2⟩
  rw [capsOfState_updHeap] at hq
  by_cases hq1 : q.1 = p
  · rw [if_pos hq1] at hq
    rcases hup.capOf_cases hq with ⟨e1, e2⟩ | hold
    · subst e2
      have : q = (p, cref) := Prod.ext hq1 e1
      subst this; exact hg
    · exact h.1 q c' (by unfold capsOfState; rw [hq1, hk]; exact hold)
  · rw [if_neg hq1] at hq; exact h.1 q c' hq

theorem postCapDeletion_curSc {σ : State Unit} {cl : Cap} {x : Unit × State Unit}
    (h : x ∈ ((postCapDeletion cl : SMonad Unit Unit) σ).1) : x.2.curSc = σ.curSc := by
  have triv : x = ((), σ) → x.2.curSc = σ.curSc := by rintro rfl; rfl
  cases cl
  case irqHandlerCap i =>
    change x ∈ ((setIrqState .irqInactive i : SMonad Unit Unit) σ).1 at h
    unfold setIrqState at h
    obtain ⟨y, hy, h1⟩ := bind_mem h
    have e : y = ((), { σ with interruptStates := Function.update σ.interruptStates i .irqInactive }) := hy
    subst e
    unfold doMachineOp at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (σ.machineState, { σ with interruptStates := Function.update σ.interruptStates i .irqInactive }) := hy2
    subst e2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    have e3 : y3.2 = { σ with interruptStates := Function.update σ.interruptStates i .irqInactive } := by
      obtain ⟨-, e⟩ := hy3
      exact e
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    have e4 : y4 = ((), { y3.2 with machineState := y3.1.2 }) := hy4
    subst e4
    have e5 := pure_mem h4
    rw [e5, e3]
  all_goals exact triv h

theorem RdK.emptySlot {aag : PASA L} {σ : State Unit} (h : RdK aag σ) {slot : CslotPtr} {cl : Cap} {x : Unit × State Unit}
    (hx : x ∈ ((emptySlot slot cl : SMonad Unit Unit) σ).1) : RdK aag x.2 := by
  obtain ⟨p, cref⟩ := slot
  unfold Fl4SpecA64.emptySlot at hx
  obtain ⟨⟨c, s0⟩, hy, h1⟩ := bind_mem hx
  obtain ⟨-, e0⟩ := getCap_memC hy
  dsimp only at e0 h1
  subst e0
  by_cases hc : c = .nullCap
  · rw [if_pos hc] at h1
    have e := pure_mem h1
    subst e
    exact h
  rw [if_neg hc] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := (show y2 = (s0.cdt (p, cref), s0) from hy2)
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s0.cdt, s0) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, t5⟩, hy5, h5⟩ := bind_mem h4
  have e5 := setCdt_mem hy5
  cases e5
  obtain ⟨⟨u6, t6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨e, e6⟩ := doExtendedOp_mem hy6
  cases e6
  obtain ⟨⟨u7, t7⟩, hy7, h7⟩ := bind_mem h6
  have e7 := setOriginal_mem hy7
  cases e7
  obtain ⟨⟨u8, t8⟩, hy8, h8⟩ := bind_mem h7
  have K8 := RdK.setCap (by exact h.of_same rfl rfl) (Or.inl rfl) hy8
  exact K8.of_same (postCapDeletion_kheap h8).1 (postCapDeletion_curSc h8)

theorem RdK.capSwap {aag : PASA L} {σ : State Unit} (h : RdK aag σ) {c1 c2 : Cap} {s1 s2 : CslotPtr} {x : Unit × State Unit}
    (g1 : CapG aag s2 c1) (g2 : CapG aag s1 c2) (hx : x ∈ ((capSwap c1 s1 c2 s2 : SMonad Unit Unit) σ).1) : RdK aag x.2 := by
  unfold Fl4SpecA64.capSwap at hx
  obtain ⟨⟨u1, t1⟩, w1, g⟩ := bind_mem hx
  obtain ⟨⟨u2, t2⟩, w2, g'⟩ := bind_mem g
  have K2 := RdK.setCap (RdK.setCap h g2 w1) g1 w2
  suffices hs : x.2.kheap = t2.kheap ∧ x.2.curSc = t2.curSc from K2.of_same hs.1 hs.2
  obtain ⟨y3, w3, g3⟩ := bind_mem g'
  have e3 : y3 = (t2.cdt s1, t2) := w3
  subst e3
  obtain ⟨y4, w4, g4⟩ := bind_mem g3
  have e4 : y4 = (t2.cdt s2, t2) := w4
  subst e4
  obtain ⟨y5, w5, g5⟩ := bind_mem g4
  have e5 : y5 = (t2.cdt, t2) := w5
  subst e5
  obtain ⟨y6, w6, g6⟩ := bind_mem g5
  have e6 := pure_mem w6
  subst e6
  obtain ⟨⟨u7, t7⟩, w7, g7⟩ := bind_mem g6
  have e7 := setCdt_mem w7
  cases e7
  obtain ⟨⟨u8, t8⟩, w8, g8⟩ := bind_mem g7
  obtain ⟨e, e8⟩ := doExtendedOp_mem w8
  cases e8
  obtain ⟨y9, w9, g9⟩ := bind_mem g8
  have e9 : y9 = (_, _) := w9
  subst e9
  obtain ⟨⟨u10, t10⟩, w10, g10⟩ := bind_mem g9
  have e10 := setOriginal_mem w10
  cases e10
  have e11 := setOriginal_mem g10
  rw [e11]; exact ⟨rfl, rfl⟩

theorem RdK.capSwapForDelete {aag : PASA L} {σ : State Unit} (h : RdK aag σ) {s1 s2 : CslotPtr} {x : Unit × State Unit}
    (o1 : aag.objAbs s1.1 = aag.subject) (o2 : aag.objAbs s2.1 = aag.subject)
    (hx : x ∈ ((capSwapForDelete s1 s2 : SMonad Unit Unit) σ).1) : RdK aag x.2 := by
  unfold Fl4SpecA64.capSwapForDelete NonDet.when at hx
  by_cases hne : s1 ≠ s2
  · rw [if_pos hne] at hx
    obtain ⟨⟨c1, t1⟩, w1, g1⟩ := bind_mem hx
    obtain ⟨hc1, e1⟩ := getCap_memC w1
    dsimp only at hc1 e1 g1
    subst e1
    obtain ⟨⟨c2, t2⟩, w2, g2⟩ := bind_mem g1
    obtain ⟨hc2, e2⟩ := getCap_memC w2
    dsimp only at hc2 e2 g2
    subst e2
    exact h.capSwap ((h.1 s1 c1 hc1).owned o2) ((h.1 s2 c2 hc2).owned o1) g2
  · rw [if_neg hne] at hx
    have e : x = ((), σ) := hx
    subst e
    exact h

/-! ### The preemption point -/

theorem rdK_mop {aag : PASA L} {α : Type} (mop : NonDet MachineState α) : KV (RdK aag) (doMachineOp mop : SMonad Unit α) := by
  intro σ hs y hy
  obtain ⟨ms', e, -⟩ := doMachineOp_mem hy
  rw [e]; exact hs.of_same rfl rfl

theorem rdK_ext {aag : PASA L} (eop : DetExtMonad Unit) : KV (RdK aag) (doExtendedOp eop : SMonad Unit Unit) := by
  intro σ hs y hy
  obtain ⟨e, rfl⟩ := doExtendedOp_mem hy
  exact hs.of_same rfl rfl

theorem rdK_mod {aag : PASA L} (f : State Unit → State Unit) (hk : ∀ s, (f s).kheap = s.kheap ∧ (f s).curSc = s.curSc) :
    KV (RdK aag) (NonDet.modify f : SMonad Unit Unit) := by
  intro s hs y hy
  have : y = ((), f s) := hy
  subst this
  exact hs.of_same (hk s).1 (hk s).2

theorem rdK_updateTimeStamp {aag : PASA L} : KV (RdK aag) (updateTimeStamp : SMonad Unit Unit) := by
  unfold updateTimeStamp
  refine KV.bind (KV.gets' _) fun _ => KV.bind (rdK_mop _) fun _ =>
    KV.bind (KV.pure _) fun _ => KV.bind (rdK_mod _ (fun _ => ⟨rfl, rfl⟩)) fun _ =>
    KV.bind (rdK_mod _ (fun _ => ⟨rfl, rfl⟩)) fun _ => KV.bind (KV.gets' _) fun _ =>
    KV.when _ fun _ => KV.ite _ (fun _ => rdK_mod _ (fun _ => ⟨rfl, rfl⟩)) (fun _ => rdK_mod _ (fun _ => ⟨rfl, rfl⟩))

theorem rdK_pp {aag : PASA L} : KVE (RdK aag) (preemptionPoint : PMonad Unit Unit) := by
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (rdK_ext _)) fun _ => ?_
  unfold Fl4SpecA64.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  refine KVE.bind (KVE.liftE (rdK_ext _)) fun _ => KVE.bind (KVE.liftE rdK_updateTimeStamp) fun _ =>
    KVE.bind (KVE.liftE (rdK_mop _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _

theorem finStable_rdK (aag : PASA L) : FinStable aag (RdK aag) where
  setCap σ c slot x _ h hz ho hx := h.setCap (hz.elim (fun e => Or.inl e) fun ⟨p, b, n, e⟩ => Or.inr ⟨⟨p, b, n, e⟩, canRead_owned ho⟩) hx
  empty σ slot cl x _ h _ hx := h.emptySlot hx
  swap σ s1 s2 x _ h o1 o2 hx := h.capSwapForDelete o1 o2 hx
  preempt σ y h hy := rdK_pp σ h y hy


/-! ### The finaliser on the narrow states -/

theorem finOk_rdK (aag : PASA L) : FinOk aag (RdK aag) finaliseCap := by
  intro cap σ slot hp hk hh hc ho x hx
  rcases hk.1 slot cap hc with rfl | ⟨⟨p, b, n, rfl⟩, -⟩
  · have e : x = ((.nullCap, .nullCap), σ) := pure_mem hx
    subst e
    exact ⟨Integrity.refl _ _, hp, hk, Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩
  · obtain ⟨y, hy, h2⟩ := bind_mem hx
    have e : y.2 = σ := by rw [hy.2]
    rw [e] at h2
    have e2 := pure_mem h2
    subst e2
    exact ⟨Integrity.refl _ _, hp, hk, Or.inr ⟨p, b, n, rfl⟩, CapPolicyOk.of_slot hp hc, CleanupOk.null⟩

/-! ### The policy: two labels, each with every self-loop -/

/-- Every label has every authority over itself, and nothing else. -/
def gD : AuthGraph ExL := {x | x.1 = x.2.2}

theorem gD_wfNI : PolicyWfNI (wAag gD ExL.lo) := by
  refine ⟨fun l _ => ?_, fun d => ⟨_, rfl⟩, fun a b hab hne => absurd (show a = b from hab) hne⟩
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals intros
  all_goals simp_all [wAag, gD]

/-! ### The context -/

theorem rdCtx_rdK (l : ExL) : RdCtx (wAag gD ExL.lo) l (fun σ => RdK (wAag gD ExL.lo) (trunc σ)) where
  wf := gD_wfNI
  good c σ y hy hp hk hpre := rdCtx_good_of_hFnArch (finOk_rdK _) (finStable_rdK _) hFnArch c σ y hy hp hk hpre
  fin cap σ slot hp hk hh hc ho x hx := rdCtx_fin_of_hFnArch (finOk_rdK _) hFnArch cap σ slot hp hk hh hc ho x hx
  setCap σ c slot x hp hk hz hc ho hx := rdCtx_setCap_of_trunc (finStable_rdK _) σ c slot x hp hk hz hc ho hx
  pp σ y hp hk hy := rdCtx_pp_of_trunc (finStable_rdK _) σ y hp hk hy
  silc σ q cap hk hc _ := by
    intro q' cap' hq' hint
    have hm : (cap', σ) ∈ ((getCap q' : SMonad DetExt Cap) σ).1 := by rw [hq']; exact Set.mem_singleton _
    have hq2 : capsOfState σ q' = some cap' := (getCap_memC hm).1
    rcases hk.1 q' cap' hq2 with rfl | ⟨-, hr⟩
    · exfalso; apply hint
      have h0 : genObjRefs Cap.nullCap = ∅ := by
        ext x; simp [genObjRefs, objRefs, capIrqs, capIrqOpt, archGenRefs, archCapSetMap]
      rw [h0]; exact Set.inter_empty _
    · exact hr
  curSc σ hk := hk.2
  fc s t cap fin slot hI hAf ps pt ks kt ho hcap x hx y hy := by
    have himp : ¬ ImpureFin cap fin := by
      rcases ks.1 slot cap hcap with rfl | ⟨⟨p, b, n, rfl⟩, -⟩ <;> simp [ImpureFin, ArmCap, ArchCapP]
    obtain ⟨v, hv⟩ := finaliseCap_pure himp
    have ex := hv s x hx
    have ey := hv t y hy
    subst ex ey
    exact ⟨rfl, hI, hAf⟩

end

end Fl4ProofsA64.P4
