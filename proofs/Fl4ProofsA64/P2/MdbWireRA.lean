/-
# P2 (sync, Track D-a2b): **`MdbSH` along the weak executions `ExecPAR`** (DESIGN §9 item 4, Half 1 (d) on Half 2's model)

`P2/MdbWireA.lean` / `MdbWirePDA.lean` carry P1's MDB field of the history along an `ExecPA`. This module does it
along an `ExecPAR` (stale racy reads, `rdsW` / `rdsC`), through `P2/SerialRU.lean`'s weak replay record `InvRU` and
`P2/GlueRepWA.lean`'s `repW`: `WireIU`, `leave_mdbR`, `wire_hwR`, **`wire_stepR`** (all fourteen core steps),
`wire_execR`, **`serializable_mdbR_of`**, `serializable_fl4_localVP_mdbR` for `fl4LocPB`, and the instances
**`w0_serial_mdbR`** / **`w1_serial_mdbR`** from the Boot witnesses.
The side conditions of `InvRU.stepR` (a started body writes and `rd`s no user word) are derived: `KOK` (reads and writes
off `U`) holds of every translated body (`kok_tr`, `rdN` emits `.rd` only off `U`, `tr` skips user writes) and is kept
along steps by `WireIU.kok`. Hypothesis `hSer` (serial entries keep `MdbSH`), as in `MdbWireA`; no new premise.
-/
import Fl4ProofsA64.P2.SerialRU
import Fl4ProofsA64.P2.GateExecA
import Fl4ProofsA64.P2.MdbBootP
import Fl4ProofsA64.P2.GlueRepWA
import Fl4ProofsA64.P2.MdbWirePDA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4Proofs.P2.Serial (Prog ClsOwner)
open Fl4ProofsA64.P2.E2E (tr rdN Racy LocalPath)

noncomputable section
open Classical

/-! ## Kernel-only accesses: a started body reads (`rd`) and writes only words off `U` -/

/-- Every `rd` and `wr` of the program is of a word off `U` (continuations included). -/
def KOK (U : U64 → Prop) : Prog U64 U64 U64 → Prop
  | .done => True
  | .rd a k => ¬ U a ∧ ∀ v, KOK U (k v)
  | .wr a _ k => ¬ U a ∧ KOK U k
  | .lock _ _ => True
  | .rds _ k => ∀ v, KOK U (k v)
  | .start _ => True
  | .rdc _ _ k => ∀ v, KOK U (k v)

section kok
variable {R User : U64 → Prop} {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {c kb : U64} {mk : U64 × U64}
theorem kok_rdN {Wd : Set U64} {q : U64} {k : U64 → Prog U64 U64 U64} (hk : ∀ v, KOK User (k v)) :
    KOK User (rdN R User cls ko c Wd q k) := by
  unfold rdN
  by_cases h1 : ¬ Racy R User Wd q
  · rw [if_pos h1]
    simp only [Racy, not_not] at h1
    exact And.intro h1.1 hk
  · rw [if_neg h1]
    split_ifs <;> exact hk
theorem kok_tr {X A : Type} (ar : machine.Arch A) (p : SProg X) (Wd : Set U64) (a : A) :
    KOK User (tr R User cls ko c kb mk ar p Wd a) := by
  induction p generalizing Wd a with
  | ret _ => simp [tr, KOK]
  | err _ => simp [tr, KOK]
  | rd q k ih => exact kok_rdN fun v => ih v Wd a
  | rdp q k ih => exact kok_rdN fun v => kok_rdN fun w => ih (v, w) Wd a
  | wr q v k ih =>
    by_cases hq : User q
    · simp only [tr, hq, if_true]; exact ih Wd a
    · simp only [tr, hq, if_false]; exact And.intro hq (ih _ a)
  | zero _ _ _ => simp [tr, KOK]
  | clr _ _ _ => simp [tr, KOK]
  | ksb k ih => exact ih kb Wd a
  | cpu k ih => exact ih c Wd a
  | masks k ih => exact ih mk Wd a
  | arch op k ih =>
    simp only [tr]
    split_ifs with h
    · exact ih _ Wd _
    · simp [KOK]
theorem LocalPath.kok_body {own : (U64 → U64) → U64 → Fl4Proofs.P2.Serial.Owner U64 U64} {cls : U64 → U64 → U64}
    {ko : U64 → ClsOwner U64} {User : U64 → Prop} (P : LocalPath own cls ko User) (σ : P.S) (a : P.A) :
    KOK User (P.body σ a) := by
  letI := P.L
  exact kok_tr P.ar P.p ∅ a
end kok
open Fl4ProofsA64.P2.SerialRU
open Fl4ProofsA64.P2.OwnMap (KLayout)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP ownP ownDepP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA EpAgP StartAtEP Fl4StepPA HwStepPA ExecPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR exec_safeRunPAR noLoc_stepR)
open Fl4Proofs.P2.Serial (Cfg Step StepR Init ArmInv NoLoc Perm Held held_disj InvH RecD RunD mix mix_mem mix_nmem
  mix_empty PureGlue hwCfg inv_init SInvW allowed_of_sinvW startR step_ph_other held_of_heldV Phase PO OnceD XGReachR)
section wireU
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}
abbrev UK (K : KLayoutP) : U64 → Prop := (· ∈ K.user)
theorem admRU_rep {own : (U64 → U64) → U64 → Fl4Proofs.P2.Serial.Owner U64 U64} {cls : U64 → U64 → U64}
    {ko : U64 → ClsOwner U64} {User : U64 → Prop} {s0 : Cfg U64 U64 U64 U64} {c cp : U64} {lk : U64 → Prop}
    {ν : U64 → U64} (hν : AdmRU User s0 c ν) (hown : s0.own = own) (hcls : s0.cls = cls) (hko : s0.ko = ko)
    (hc : cp = c) (hl : lk = fun l => s0.lk l = some c) :
    (∀ x, ¬ User x → PO cp lk (own s0.mem x) → ν x = s0.mem x) ∧
      (∀ x, (ko x = .gate ∨ ko x = .core cp) → cls x (ν x) = cls x (s0.mem x)) := by
  subst hc hl hown hcls hko
  refine ⟨fun x hu hy => hν.1 x ?_ hu, fun x hk => hν.2 x hk⟩
  rcases hy with hy | hy
  · exact Or.inl (held_of_heldV hy)
  · exact Or.inr hy
theorem LocalPath.startOnceU {own : (U64 → U64) → U64 → Fl4Proofs.P2.Serial.Owner U64 U64} {cls : U64 → U64 → U64}
    {ko : U64 → ClsOwner U64} {User : U64 → Prop} (P : LocalPath own cls ko User)
    (hO : E2E.OwnDep own User) {s : Cfg U64 U64 U64 U64} {c : U64} {k : E2E.SP} (hown : s.own = own)
    (hcls : s.cls = cls) (hko : s.ko = ko) (h : E2E.StartAt P c (fun l => s.lk l = some c) s.mem k) :
    ∀ ν, AdmRU User s c ν → OnceD ∅ k ν := by
  obtain ⟨σ, a, hpre, hc, hl, hμ, rfl⟩ := h
  intro ν hν
  have hA := admRU_rep hν hown hcls hko hc hl
  exact (P.repW hO hpre hμ hA.1 hA.2).1
variable (st Q LP) in
/-- **The wiring invariant for stale reads**: `WireI` with the weak replay record `InvRU` and `KOK` of every started
body (reads and writes only off the user words). -/
structure WireIU (m0 : U64 → U64) (s : Cfg U64 U64 U64 U64) (K : KLayoutP) (H : U64 → U64)
    (R : U64 → Option (RecD U64 U64 U64 U64)) : Prop where
  inv : InvRU (UK K) m0 s H R
  mdb : MdbSH st K.toKLayout H
  glue : ∀ d p0 q W, s.ph d = .loc p0 q W → R d = none → PureGlue q ∧ W = ∅
  recW : ∀ d e, R d = some e → RecW Q LP K H d e
  kok : ∀ d e, R d = some e → ∀ p0 q W, s.ph d = .loc p0 q W → KOK (UK K) q ∧ ∀ x ∈ W, ¬ UK K x
theorem WireIU.acc {m0 : U64 → U64} {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {H : U64 → U64}
    {R : U64 → Option (RecD U64 U64 U64 U64)} (hW : WireIU st Q LP m0 s K H R) (c : U64) :
    (∀ p0 q W, s.ph c = .loc p0 q W → ∀ x ∈ W, ¬ UK K x) ∧
      (∀ p0 a k W, s.ph c = .loc p0 (.rd a k) W → ¬ UK K a) := by
  refine ⟨fun p0 q W hc x hx => ?_, fun p0 a k W hc => ?_⟩
  · cases hR : R c with
    | none =>
      rw [(hW.glue c p0 q W hc hR).2] at hx
      exact absurd hx (Set.notMem_empty x)
    | some e => exact (hW.kok c e hR p0 q W hc).2 x hx
  · cases hR : R c with
    | none => cases (hW.glue c _ _ W hc hR).1
    | some e => exact (show ¬ UK K a ∧ _ from (hW.kok c e hR _ _ W hc).1).1
theorem leave_mdbR (hF : WireFam st Q LP) {m0 H : U64 → U64} {s : Cfg U64 U64 U64 U64} {c : U64} {p0 : E2E.SP}
    {W : Set U64} {e : RecD U64 U64 U64 U64} {K : KLayoutP} (I : InvH m0 s H)
    (hph : s.ph c = .loc p0 .done W) (Rc : LocRecU (UK K) s c e .done W) (hR : RecW Q LP K H c e)
    (hM : MdbSH st K.toKLayout H) : MdbSH st K.toKLayout (mix W s.mem H) := by
  have run : RunD e.b e.ρ (mix W s.mem e.ρ) := Rc.run e.ρ Rc.adm (fun _ _ => rfl) _ (.done _)
  obtain ⟨hK, i, σ, a, hpG, hc, hl, hμ, hb⟩ := hR.start
  obtain ⟨ep, hq, hE⟩ := hR.ep
  have hNU := hF.1 K ep hq
  have hW := hF.2 i K e.s0.mem hK ⟨ep, hq⟩
  have G : @GateEpPA (LP i K e.s0.mem hK).S (LP i K e.s0.mem hK).st (LP i K e.s0.mem hK).L Q K σ :=
    ⟨ep, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩
  have hpre := hpG G
  have hA := admRU_rep Rc.adm hR.maps.own hR.maps.cls hR.maps.ko hc hl
  obtain ⟨-, σ', r, hFr, -, hrun, hbr⟩ := (LP i K e.s0.mem hK).repW (ownDepP hK.1 hK.2) hpre hμ hA.1 hA.2
  rw [hb] at run
  have hm' := hrun _ run
  have hWP : ∀ x ∈ W, Perm e.s0 c x := fun x hx => (Rc.perm x).mp (Or.inl ((I.loc c p0 _ W hph).held x hx))
  have hρ : ∀ x, Perm e.s0 c x → x ∉ K.user → e.ρ x = e.s0.mem x := Rc.adm.1
  obtain ⟨v, hv, hMv⟩ := hM
  rcases hbr with ⟨hacc, hpre', hσ', -⟩ | ⟨-, hwr⟩
  · -- accepted: the edit form at `σ'`
    have G' : @GateEpPA (LP i K e.s0.mem hK).S (LP i K e.s0.mem hK).st (LP i K e.s0.mem hK).L Q K σ' :=
      ⟨ep, hq, fun x hx ha hu => (hσ' x ha hu).trans (hE x hx).1⟩
    obtain ⟨D, hDh, hND, hed⟩ := hW.ed σ σ' a r hpre G hpre' G'
      (fun x ha hu => (hσ' x ha hu).trans (hμ x ha hu).symm) hFr hacc
    have hDP : ∀ b, D b → Perm e.s0 c b := by
      intro b hD
      have h1 := hDh b hD
      rw [hc, hl, ownDepP hK.1 hK.2 _ _ hμ] at h1
      show Held e.s0.lk c (e.s0.own e.s0.mem b) ∨ _
      left
      rw [hR.maps.own]
      exact held_of_heldV (E2E.heldBy_iff.mp h1)
    obtain ⟨v', hMv', hv'⟩ := hed v hMv fun b ha hs hD => by
      rw [hv b ha hs, hR.agH b (hDP b hD), hσ' b ha (hNU b hs)]
    refine ⟨v', fun b ha hs => ?_, hMv'⟩
    have hu := hNU b hs
    by_cases hD : D b
    · rw [(hv' b ha hs).1 hD]
      have hp := hDP b hD
      rw [← hm' b ha hu (by rw [hρ b hp hu, hσ' b ha hu])]
      by_cases hbW : b ∈ W
      · rw [mix_mem hbW, mix_mem hbW]
      · rw [mix_nmem hbW, mix_nmem hbW, hρ b hp (hNU b hs), hR.agH b hp]
    · rw [(hv' b ha hs).2 hD, hv b ha hs]
      by_cases hbW : b ∈ W
      · have hp := hWP b hbW
        have e1 := hm' b ha hu (by rw [hρ b hp hu, hσ' b ha hu])
        rw [mix_mem hbW] at e1
        rw [mix_mem hbW, e1, hND b ha hs hD, hσ' b ha hu, hR.agH b hp]
      · rw [mix_nmem hbW]
  · -- declined: no slot word written
    have hk := run.wrIn hwr
    refine ⟨v, fun b ha hs => ?_, hMv⟩
    rw [hv b ha hs]
    by_cases hbW : b ∈ W
    · have hp := hWP b hbW
      have e1 := hk b (fun hd => hW.ds σ b hpre hd hs)
      rw [mix_mem hbW] at e1
      rw [mix_mem hbW, e1, hρ b hp (hNU b hs), hR.agH b hp]
    · rw [mix_nmem hbW]
theorem wire_hwR {m0 : U64 → U64} {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {H : U64 → U64}
    {R : U64 → Option (RecD U64 U64 U64 U64)} {v a x : U64} (hK : ROKP K) (hM : MapsPA K s)
    (hW : WireIU st Q LP m0 s K H R) (h : HwStepPA K s v a x) :
    WireIU st Q LP m0 (hwCfg s a x) K (Function.update H a x) R := by
  have hw := h.hwWr hK hM
  have hns := hw_nsl hK h
  refine ⟨hW.inv.hw hw, ?_, fun d p0 q W hd hn => hW.glue d p0 q W hd hn, fun d e hd => ?_,
    fun d e hd => hW.kok d e hd⟩
  · obtain ⟨u, hu, hMu⟩ := hW.mdb
    exact ⟨u, fun b ha hs => by rw [hu b ha hs, Function.update_of_ne (by rintro rfl; exact hns hs)], hMu⟩
  · have r0 := hW.recW d e hd
    obtain ⟨p0, q, W, -, hr⟩ := hW.inv.recs d e hd
    exact ⟨fun y hy => by rw [Function.update_of_ne (hw.ne_of_perm ((hr.perm y).mpr hy))]; exact r0.agH y hy,
      r0.maps, r0.ep, r0.start⟩
theorem wire_stepR (hF : WireFam st Q LP) {s0 s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}
    {H : U64 → U64} {R : U64 → Option (RecD U64 U64 U64 U64)} (hSI : SInvW (UK K) s) (hAI : ArmInv s) (hK : ROKP K) (hM : MapsPA K s) (hep : ∃ e, Q K e ∧ EpAgP K e s.mem)
    (hW : WireIU st Q LP s0.mem s K H R) (hst : StepR (UK K) s c s') (hS : Fl4StepPA Q LP s K c s' K')
    (hser : E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem) :
    ∃ H' R', WireIU st Q LP s0.mem s' K' H' R' := by
  have hal := allowed_of_sinvW hSI c
  obtain ⟨e0, hq0, hE0⟩ := hep
  have hSO : StartOnceU (UK K) s c := fun p0 k W hph ν hν => by
    obtain ⟨i, hsa⟩ := hS.start p0 k W hph hK
    exact LocalPath.startOnceU (LP i K s.mem hK) (ownDepP hK.1 hK.2) hM.own hM.cls hM.ko (StartAtEP.toStart hsa hq0 hE0) ν hν
  obtain ⟨H', R', IR', hlog, hlv, hoth, -⟩ := hW.inv.stepR hal hst hSO (hW.acc c).1 (hW.acc c).2
  have IH := hW.inv.inv
  by_cases hs : E2E.SerStep s c
  · -- a serial step: no local path before or after
    have hn : NoLoc s := IH.clo hs.1
    have hn' : NoLoc s' := noLoc_stepR hn hs.1 hst
    have e1 : H' = s'.mem :=
      funext fun x => (IR'.inv.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn' d)).symm
    have e0 : s.mem = H :=
      funext fun x => IH.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn d)
    refine ⟨H', fun _ => none, ⟨IR'.inv, fun _ _ h => by cases h⟩, ?_,
      fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn' d), (fun _ _ h => by cases h),
      fun _ _ h => by cases h⟩
    rw [e1]
    exact hser hs (by rw [e0]; exact hW.mdb)
  have hKK := hS.keep hs
  subst K'
  have hph' : ∀ d, d ≠ c → s'.ph d = s.ph d := fun d h => by
    cases hst with
    | step hst => exact step_ph_other hst h
    | rdsW _ _ _ _ _ | rdsC _ _ _ _ _ => exact Function.update_of_ne h _ _
  have hRd : ∀ d, d ≠ c → ∀ e, R d = some e → ∃ p0 q W, s'.ph d = .loc p0 q W ∧ LocRecU (UK K) s' d e q W :=
    fun d hdc e hd => IR'.recs d e (by rw [hoth d hdc]; exact hd)
  have hWc : ∀ p0 q W, s.ph c = .loc p0 q W → ∀ x ∈ W, Perm s c x ∧ ¬ UK K x :=
    fun p0 q W hc x hx => ⟨Or.inl ((IH.loc c p0 q W hc).held x hx), (hW.acc c).1 p0 q W hc x hx⟩
  have fin : ∀ (H'' : U64 → U64) (o : Option (RecD U64 U64 U64 U64)), InvH s0.mem s' H'' →
      (∀ e', o = some e' → ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRecU (UK K) s' c e' q W) →
      (∀ p0 q W, s'.ph c = .loc p0 q W → o = none → PureGlue q ∧ W = ∅) →
      (∀ e', o = some e' → RecW Q LP K H'' c e') → MdbSH st K.toKLayout H'' →
      (∀ d e, d ≠ c → R d = some e → ∀ x, Perm e.s0 d x → H'' x = H x) →
      (∀ e', o = some e' → ∀ p0 q W, s'.ph c = .loc p0 q W → KOK (UK K) q ∧ ∀ x ∈ W, ¬ UK K x) →
      ∃ H' R', WireIU st Q LP s0.mem s' K H' R' := by
    intro H'' o I'' ho hgo hro hmd hag hko
    refine ⟨H'', Function.update R c o, ⟨I'', fun d e hd => ?_⟩, hmd, fun d p0 q W hd hn => ?_,
      fun d e hd => ?_, fun d e hd p0 q W hph => ?_⟩
    · by_cases hdc : d = c
      · subst hdc; rw [Function.update_self] at hd; exact ho e hd
      · rw [Function.update_of_ne hdc] at hd; exact hRd d hdc e hd
    · by_cases hdc : d = c
      · subst hdc; rw [Function.update_self] at hn; exact hgo p0 q W hd hn
      · rw [Function.update_of_ne hdc] at hn; rw [hph' d hdc] at hd; exact hW.glue d p0 q W hd hn
    · by_cases hdc : d = c
      · subst hdc; rw [Function.update_self] at hd; exact hro e hd
      · rw [Function.update_of_ne hdc] at hd
        have r0 := hW.recW d e hd
        exact ⟨fun x hx => (hag d e hdc hd x hx).trans (r0.agH x hx), r0.maps, r0.ep, r0.start⟩
    · by_cases hdc : d = c
      · subst hdc; rw [Function.update_self] at hd; exact hko e hd p0 q W hph
      · rw [Function.update_of_ne hdc] at hd; rw [hph' d hdc] at hph; exact hW.kok d e hd p0 q W hph
  have nk : ∀ e', (none : Option (RecD U64 U64 U64 U64)) = some e' →
      ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRecU (UK K) s' c e' q W := fun _ h => by cases h
  have nko : ∀ e', (none : Option (RecD U64 U64 U64 U64)) = some e' → ∀ p0 q W, s'.ph c = .loc p0 q W →
      KOK (UK K) q ∧ ∀ x ∈ W, ¬ UK K x := fun _ h => by cases h
  have nr : ∀ e', (none : Option (RecD U64 U64 U64 U64)) = some e' → RecW Q LP K H c e' := fun _ h => by cases h
  have sg : ∀ p0 q W, s'.ph c = .loc p0 q W → ∀ e : RecD U64 U64 U64 U64, (some e) = none →
      PureGlue q ∧ W = ∅ := fun _ _ _ _ _ h => by cases h
  have hag0 : ∀ d e, d ≠ c → R d = some e → ∀ x, Perm e.s0 d x → H x = H x := fun _ _ _ _ _ _ => rfl
  cases hst with
  | @rdsW p0 a k W v hc hpu hg hcr =>
    have eH := hlog rfl
    subst H'
    cases hRc : R c with
    | none =>
      obtain ⟨hg', hw0⟩ := hW.glue c _ _ _ hc hRc
      cases hg' with
      | rds hk =>
        refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0 nko
        simp at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        exact ⟨hk _, hw0⟩
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
      rw [hc] at hph; cases hph
      have r0 := hW.recW c e hRc
      refine fin _ (some (racyRU (UK K) s c e a v)) IR'.inv
        (fun e' he => by
          cases he
          exact ⟨p0, _, W, Function.update_self .., hr.rds (hWc _ _ _ hc)
            (fun hp => by rcases hpu with h | h; exacts [absurd hp.1 h, absurd h hp.2])
            (fun hk => by rcases hk with h | h; exacts [absurd h hg, absurd h hcr])⟩)
        (fun p0 q W hd => sg p0 q W hd _)
        (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0 ?_
      intro e' he p0' q' W' hph
      cases he
      simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
      obtain ⟨rfl, rfl, rfl⟩ := hph
      have hk := hW.kok c e hRc p0 _ W hc
      exact ⟨(show ∀ v, KOK (UK K) (k v) from hk.1) _, hk.2⟩
  | @rdsC p0 a k W v hc hpu hk hcl =>
    have eH := hlog rfl
    subst H'
    cases hRc : R c with
    | none =>
      obtain ⟨hg', hw0⟩ := hW.glue c _ _ _ hc hRc
      cases hg' with
      | rds hk =>
        refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0 nko
        simp at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        exact ⟨hk _, hw0⟩
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
      rw [hc] at hph; cases hph
      have r0 := hW.recW c e hRc
      refine fin _ (some (racyRU (UK K) s c e a v)) IR'.inv
        (fun e' he => by
          cases he
          exact ⟨p0, _, W, Function.update_self .., hr.rds (hWc _ _ _ hc)
            (fun hp => by rcases hpu with h | h; exacts [absurd hp.1 h, absurd h hp.2])
            (fun _ => hcl)⟩)
        (fun p0 q W hd => sg p0 q W hd _)
        (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0 ?_
      intro e' he p0' q' W' hph
      cases he
      simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
      obtain ⟨rfl, rfl, rfl⟩ := hph
      have hk := hW.kok c e hRc p0 _ W hc
      exact ⟨(show ∀ v, KOK (UK K) (k v) from hk.1) _, hk.2⟩
  | step hst =>
    cases hst with
    | arm p hc =>
      have eH := hlog rfl
      subst H'
      exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0 nko
    | enter hc hg =>
      have eH := hlog rfl
      subst H'
      refine fin _ none IR'.inv nk (fun p0 q W hd _ => ?_) nr hW.mdb hag0 nko
      simp at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      exact ⟨hAI c _ hc, rfl⟩
    | back hc _ =>
      have eH := hlog rfl
      subst H'
      exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0 nko
    | @rd p0 a k W hc =>
      have eH := hlog rfl
      subst H'
      simp only [Fl4Proofs.P2.Serial.Allowed, hc] at hal
      cases hRc : R c with
      | none => exact absurd (hW.glue c _ _ _ hc hRc).1 (fun h => by cases h)
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        exact fin _ (some e) IR'.inv (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rd hal ((hW.acc c).2 p0 a k W hc)⟩)
          (fun p0 q W hd => sg p0 q W hd e) (fun e' he => by cases he; exact hW.recW c e hRc) hW.mdb hag0 (fun e' he p0' q' W' hph => by
            cases he
            simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
            obtain ⟨rfl, rfl, rfl⟩ := hph
            have hk := hW.kok c e hRc p0 _ W hc
            exact ⟨(show ¬ UK K a ∧ ∀ v, KOK (UK K) (k v) from hk.1).2 _, hk.2⟩)
    | @rds p0 a k W hc =>
      have eH := hlog rfl
      subst H'
      cases hRc : R c with
      | none =>
        obtain ⟨hg, hw0⟩ := hW.glue c _ _ _ hc hRc
        cases hg with
        | rds hk =>
          refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0 nko
          simp at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          exact ⟨hk _, hw0⟩
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        have r0 := hW.recW c e hRc
        exact fin _ (some (racyRU (UK K) s c e a (s.mem a))) IR'.inv
          (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rds (hWc _ _ _ hc) (fun _ => rfl) (fun _ => rfl)⟩)
          (fun p0 q W hd => sg p0 q W hd _)
          (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0 (fun e' he p0' q' W' hph => by
            cases he
            simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
            obtain ⟨rfl, rfl, rfl⟩ := hph
            have hk := hW.kok c e hRc p0 _ W hc
            exact ⟨(show ∀ v, KOK (UK K) (k v) from hk.1) _, hk.2⟩)
    | @rdc p0 a K' k W hc =>
      have eH := hlog rfl
      subst H'
      cases hRc : R c with
      | none => exact absurd (hW.glue c _ _ _ hc hRc).1 (fun h => by cases h)
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        have r0 := hW.recW c e hRc
        exact fin _ (some (racyRU (UK K) s c e a (s.mem a))) IR'.inv
          (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rdc (hWc _ _ _ hc)⟩)
          (fun p0 q W hd => sg p0 q W hd _)
          (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0 (fun e' he p0' q' W' hph => by
            cases he
            simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
            obtain ⟨rfl, rfl, rfl⟩ := hph
            have hk := hW.kok c e hRc p0 _ W hc
            exact ⟨(show ∀ v, KOK (UK K) (k v) from hk.1) _, hk.2⟩)
    | @start p0 k W hc =>
      have eH := hlog rfl
      subst H'
      cases hRc : R c with
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        exact False.elim (hr.once e.ρ hr.adm fun _ _ => rfl)
      | none =>
        have hw0 := (hW.glue c _ _ _ hc hRc).2
        have r1 : RecW Q LP K H c (startR s k) := by
          obtain ⟨i, hsa⟩ := hS.start p0 k W hc hK
          refine ⟨fun x hx => (IH.agree x fun d q0 q U hd hxU => ?_).symm, hM, ⟨e0, hq0, hE0⟩, hK, i, hsa⟩
          by_cases hdc : d = c
          · subst hdc; rw [hc] at hd; cases hd; rw [hw0] at hxU; exact hxU
          · exact held_disj hdc ((IH.loc d q0 q U hd).held x hxU) hx
        exact fin _ (some (startR s k)) IR'.inv
          (fun e' he => by
            cases he
            exact ⟨p0, k, W, Function.update_self .., LocRecU.start (hWc _ _ _ hc) (hSO p0 k W hc)⟩)
          (fun p0 q W hd => sg p0 q W hd _) (fun e' he => by cases he; exact r1) hW.mdb hag0 (fun e' he p0' q' W' hph => by
            cases he
            simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
            obtain ⟨rfl, rfl, rfl⟩ := hph
            obtain ⟨i, hsa⟩ := hS.start p0 k W hc hK
            obtain ⟨σ, a', -, -, -, -, hk⟩ := hsa
            refine ⟨?_, fun x hx => by rw [hw0] at hx; exact absurd hx (Set.notMem_empty x)⟩
            rw [hk]; exact LocalPath.kok_body _ σ a')
    | @wr p0 a v k W hc =>
      have eH := hlog rfl
      subst H'
      simp only [Fl4Proofs.P2.Serial.Allowed, hc] at hal
      obtain ⟨-, hmv, -⟩ := hal
      cases hRc : R c with
      | none => exact absurd (hW.glue c _ _ _ hc hRc).1 (fun h => by cases h)
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        exact fin _ (some e) IR'.inv
          (fun e' he => by cases he; exact ⟨p0, k, insert a W, Function.update_self .., hr.wr hmv⟩)
          (fun p0 q W hd => sg p0 q W hd e) (fun e' he => by cases he; exact hW.recW c e hRc) hW.mdb hag0 (fun e' he p0' q' W' hph => by
            cases he
            simp only [Function.update_self, Fl4Proofs.P2.Serial.Phase.loc.injEq] at hph
            obtain ⟨rfl, rfl, rfl⟩ := hph
            have hk := hW.kok c e hRc p0 _ W hc
            have hk1 : ¬ UK K a ∧ KOK (UK K) k := hk.1
            exact ⟨hk1.2, fun x hx => (Set.mem_insert_iff.mp hx).elim (fun h => h ▸ hk1.1) (hk.2 x)⟩)
    | @lock p0 l k W b hc hb =>
      have eH := hlog rfl
      subst H'
      cases hRc : R c with
      | some e =>
        obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
        rw [hc] at hph; cases hph
        exact False.elim (hr.once e.ρ hr.adm fun _ _ => rfl)
      | none =>
        obtain ⟨hg, hw0⟩ := hW.glue c _ _ _ hc hRc
        cases hg with
        | lock hk =>
          refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0 nko
          simp at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          exact ⟨hk _, hw0⟩
    | @leave p0 W hc =>
      obtain rfl := hlv p0 W hc (fun hl => absurd (congrArg List.length hl) (by simp))
      have hmd : MdbSH st K.toKLayout (mix W s.mem H) := by
        cases hRc : R c with
        | none =>
          rw [(hW.glue c _ _ _ hc hRc).2, mix_empty]
          exact hW.mdb
        | some e =>
          obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
          rw [hc] at hph; cases hph
          exact leave_mdbR hF IH hc hr (hW.recW c e hRc) hW.mdb
      refine fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) (fun _ h => by cases h) hmd
        (fun d e hdc hd x hx => ?_) nko
      obtain ⟨_, _, _, _, hrd⟩ := hW.inv.recs d e hd
      exact mix_nmem fun hxW =>
        held_disj (Ne.symm hdc) ((IH.loc c p0 _ W hc).held x hxW) ((LocRecU.perm hrd x).mpr hx)
    | take p hc _ =>
      have eH := hlog rfl
      subst H'
      exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0 nko
    | scan d' hh hg hd' =>
      have eH := hlog rfl
      subst H'
      refine fin _ (R c) IR'.inv (fun e' he => ?_) (fun p0 q W hd hn => hW.glue c p0 q W hd hn)
        (fun e' he => hW.recW c e' he) hW.mdb hag0 (fun e' he p0 q W hph => hW.kok c e' he p0 q W hph)
      obtain ⟨p0, q, W, hph, hr⟩ := hW.inv.recs c e' he
      exact ⟨p0, q, W, hph, hr.frame (fun _ => Iff.rfl) rfl rfl (fun _ h => absurd rfl h)⟩
    | drain hh hg hall =>
      have eH := hlog rfl
      subst H'
      refine fin _ (R c) IR'.inv (fun e' he => ?_) (fun p0 q W hd hn => hW.glue c p0 q W hd hn)
        (fun e' he => hW.recW c e' he) hW.mdb hag0 (fun e' he p0 q W hph => hW.kok c e' he p0 q W hph)
      obtain ⟨p0, q, W, hph, hr⟩ := hW.inv.recs c e' he
      exact ⟨p0, q, W, hph, hr.frame (fun _ => Iff.rfl) rfl rfl (fun _ h => absurd rfl h)⟩
    | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hs
theorem wire_execR (hF : WireFam st Q LP) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPAR Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPAR Q LP s0 K0 s K) : ∃ H R, WireIU st Q LP s0.mem s K H R := by
  induction h with
  | refl =>
    exact ⟨s0.mem, fun _ => none, ⟨inv_init h0, fun _ _ h => by cases h⟩, hMd0,
      fun d _ _ _ hd _ => absurd (by rw [hd]; trivial) (h0.2 d), (fun _ _ h => by cases h),
      fun _ _ h => by cases h⟩
  | @step s s' K K' c hp hst hS ih =>
    obtain ⟨H, R, hW⟩ := ih
    obtain ⟨hr, hSI, hA, hK, hM, hep⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp
    refine wire_stepR hF hSI hA hK hM hep hW hst hS fun hs hm => ?_
    cases hst with
    | step hst => exact hSer hp hst hS hs hm
    | rdsW _ hc _ _ _ | rdsC _ hc _ _ _ =>
      exact absurd (by rw [hc]; trivial) (Fl4Proofs.P2.Serial.no_overlapXR h0 hr hs.1 c)
  | hw hp hh ih =>
    obtain ⟨H, R, hW⟩ := ih
    obtain ⟨-, -, -, hK, hM, -⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp
    exact ⟨_, _, wire_hwR hK hM hW hh⟩
/-- **`MdbSH` of the history along a weak execution** (`serializable_mdb_of` for `ExecPAR`). -/
theorem serializable_mdbR_of (hF : WireFam st Q LP) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPAR Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPAR Q LP s0 K0 s K) :
    ∃ H R, InvRU (UK K) s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) := by
  obtain ⟨H, R, hW⟩ := wire_execR hF h0 hA0 hK0 hM0 hQ0 hMd0 hSer h
  exact ⟨H, R, hW.inv, hW.mdb, fun hn => funext fun x =>
    (hW.inv.inv.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn d)).symm⟩
end wireU
section fl4R
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)
/-- **`MdbSH` along an `ExecPAR` of `fl4LocPB`** (`serializable_fl4_localVP_mdb` for weak executions). -/
theorem serializable_fl4_localVP_mdbR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPB st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) :
    ∃ H R, InvRU (UK K) s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_mdbR_of (fl4LocPB_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h
end fl4R
section boot
open Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : E2E.MasksWr bst}
/-- **`MdbSH` along an `ExecPAR` from `w0`.** -/
theorem w0_serial_mdbR {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) {s0 s : Cfg U64 U64 U64 U64}
    {K : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0) (hmem : s0.mem = (bootS kb ib nc r now mt).m)
    (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    ∃ H R, InvRU (UK K) s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVP_mdbR bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    ⟨bootS kb ib nc r now mt, fun b _ _ => by rw [hmem]; rfl,
      (boot_mdbST (r := r) (now := now) (mt := mt) P).mdbS⟩ hSer h
/-- **`MdbSH` along an `ExecPAR` from `w1`.** -/
theorem w1_serial_mdbR {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
    {s0 s : Cfg U64 U64 U64 U64} {K : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0)
    (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m) (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    ∃ H R, InvRU (UK K) s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVP_mdbR bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    ⟨w1S kb ib nc r now mt sl uw, fun b _ _ => by rw [hmem]; rfl,
      (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).mdbS⟩ hSer h
end boot
end
end Fl4ProofsA64.P2.E2EVA
