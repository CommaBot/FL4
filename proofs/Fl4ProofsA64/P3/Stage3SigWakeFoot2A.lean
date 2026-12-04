/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): continuation of `P3/Stage3SigWakeFootA` (split for memory): `wake_from_stateW`,
`wake_spineW`, `wake_refinesW`. No named premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SigWakeFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched

noncomputable section


section Wake
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem wake_from_stateW (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) {W : U64 → Prop}
    (hAr : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
      n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
      L.mem s (affA t) = L.cpu s → DL s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (badge : U64)
    (hnr : Fl4SpecA64.runnable x.tcbState = false) (hon : L.mem s (affA t) = L.cpu s) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n)
    (hK : NScK σ0 σ) (hWb : W (badgeRegA t)) (s2 : S)
    (hR2 : NtfnStateRel N T (L.mem s2) (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
      (specPtr t)))
    (hSR2 : SR s2 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t))) :
      (do
        let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
        rustWakeTail st ar s3 a t n) ⦃ r =>
      r.2 = a ∧ ¬ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
        (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running } Fl4SpecA64.badge_register badge.bv)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t)
        (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running }
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpW st Wr W (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) s2 r.1 ⦄ := by
  have h0 := hH.notQueued s σ t x hSR hk hnr
  have hNQ : NotQueued (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) :=
    ⟨fun d p => by rw [stsAct_readyQueues]; exact h0.1 d p, by rw [stsAct_releaseQueue]; exact h0.2⟩
  have hk2 : (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)).kheap (specPtr t) =
      some (.tcb { x with tcbState := .running }) := by rw [stsAct_kheap, updK_kheap, Function.update_self]
  exact wake_after_stateW hH hO hF hP hAr s2 a _ hR2 hSR2 ht hn hk2 rfl hNQ badge
    ((hO.coreKeep _ _ _ _ hSR hSR2).onCore ht hon) hR0 hSR0 hdl
    (hK.trans ((NScK.upd (fun z h => by rw [hk] at h; cases h) _).trans (NScK.of_kheap (stsAct_kheap _ _)))) hWb

theorem wake_spineW (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) {W : U64 → Prop}
    (hAr : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
      n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
      L.mem s (affA t) = L.cpu s → DL s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue) (badge : U64)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t))
    (hni : x.tcbState ≠ .idleThreadState) (hW : W (stA t))
    (hcut : ∀ s2, NtfnStateRel N T (L.mem s2) (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
      (specPtr t)) → SR s2 (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) →
      (do
        let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
        rustWakeTail st ar s3 a t n) ⦃ r =>
      r.2 = a ∧ ¬ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running }))
        (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running } Fl4SpecA64.badge_register badge.bv)))).2 ∧
      ∃ σ', ((), σ') ∈ (specWakeTail (specPtr t) (specPtr n) (updK (stsAct (updK σ (specPtr t)
        (.tcb { x with tcbState := .running })) (specPtr t)) (specPtr t) (.tcb (setReg { x with tcbState := .running }
        Fl4SpecA64.badge_register badge.bv)))).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpW st Wr W (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .running })) (specPtr t)) s2 r.1 ⦄) :
    rustWake st ar s a t n badge ⦃ r => r.2 = a ∧ ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpW st Wr W σ s r.1 ⦄ := by
  rw [specWake_eq hk badge.bv]
  unfold rustWake
  refine WP.spec_bind (set_thread_state_runningW hH hO hF hP s σ hR hSR ht hk hq hcls hni hW) ?_
  rintro s2 ⟨hR2, hSR2, hfp2⟩
  refine WP.spec_mono (hcut s2 hR2 hSR2) ?_
  rintro r ⟨har, hnf, σ', hm, h1, h2, h3⟩
  exact ⟨har, hnf, σ', hm, h1, h2,
    FpW.trans hF.back hfp2 ((Endp.ssz_updK_tcb σ _ _).trans (Endp.ssz_stsAct _ _)) h3⟩

theorem wake_refinesW (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N) {W : U64 → Prop}
    (hAr : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
      n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
      L.mem s (affA t) = L.cpu s → DL s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue) (badge : U64)
    (hcls : inClassR x.tcbState x.tcbFault ∨ RelIfBound σ (specPtr t)) (hnr : Fl4SpecA64.runnable x.tcbState = false)
    (hni : x.tcbState ≠ .idleThreadState) (hon : L.mem s (affA t) = L.cpu s) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hR0 : NtfnStateRel N T (L.mem s0) σ0) (hSR0 : SR s0 σ0) (hdl : DL s0 n)
    (hK : NScK σ0 σ) (hW : W (stA t)) (hWb : W (badgeRegA t)) :
    rustWake st ar s a t n badge ⦃ r => r.2 = a ∧ ¬ (specWake (specPtr t) (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (specWake (specPtr t) (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpW st Wr W σ s r.1 ⦄ :=
  wake_spineW hH hO hF hP hAr s a σ hR hSR ht hk hq badge hcls hni hW
    (fun s2 hR2 hSR2 => wake_from_stateW hH hO hF hP hAr s a σ hSR ht hn hk badge hnr hon hR0 hSR0 hdl hK hWb s2 hR2 hSR2)

end Wake

end

end Fl4ProofsA64.P3.Notif
