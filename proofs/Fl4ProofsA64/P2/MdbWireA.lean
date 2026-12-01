/-
# P2 (sync, gen 3): **`MdbS` of the history along an AArch64 execution** (DESIGN §9 item 4, Half 1 (d))

`SerialR.InvR` keeps, beside `InvH`'s history `H`, a replay record per started local path. This module carries P1's
MDB field of the history, `MdbSH st K.slots H` (`P2/MdbEditA.lean`), along an `ExecPA` (`P2/E2EPA.lean`):

* **`WireI`**: `InvR`, `MdbSH` of `H`, every in-progress path without a record still in its glue (`PureGlue`, no
  write yet), and per record (**`RecW`**): the history agrees with the record's start on every word the core may
  read there (`agH`), the start's ghost maps and epoch data, and the glue's `StartAtEP` of the body at the start.
* **`leave_mdb`**: at a `leave`, the body is one deterministic run from the record's admissible memory
  (`InvR.leave_run`'s argument), which `LocalPath.rep` (`P2/GlueRepA.lean`) ties to an `F` run from a state `σ'` that
  is the start up to user words (accepted) or to its decline words (declined). The slot's `SlotWireP`
  (`MdbEditA`) then gives `MdbSH` of `mix W s.mem H`: a slot word the core does not hold keeps `H`'s value (it is no
  word the path wrote), a held one takes the run's (`agH`: `H` is the start there).
* **`wire_step`** (a core step; serial steps by the hypothesis `hser`, the others keep `H` but at `leave`),
  **`wire_hw`** (a hardware step writes no slot word, `hw_nsl`), **`wire_exec`** (induction over `ExecPA`).
* **`serializable_mdb_of`**: for any family `LP` whose slots are `SlotWireP` at every layout with epoch data
  (`WireFam`), an execution keeps `InvR` with `MdbSH` of its history, which is the memory at quiescence.
* `StartAtEP.toStart` (the start under the epoch data is a `StartAt`), `noLoc_closed`.

Hypothesis `hSer` of `serializable_mdb_of` (Architect 16:45Z: serial entries keep `MdbSH`, the serial-entry
counterpart of `Fl4StepPA.ser` [J]); otherwise no premise: no [J], [P] or [W]. New module; no existing statement
changes.
-/
import Fl4ProofsA64.P2.MdbEditA
import Fl4ProofsA64.P2.GlueRepA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP ownP ownDepP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA EpAgP StartAtEP Fl4StepPA HwStepPA ExecPA
  exec_safeRunPA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv NoLoc Perm Held held_disj InvH InvR RecD LocRec AdmR StartOnce RunD
  mix mix_mem mix_nmem mix_empty PureGlue hwCfg XSafeRun xsafeRun_greach allowed_of_sinv admR_iff startR racyR
  invR_init step_ph_other held_of_heldV Phase)

noncomputable section
open Classical

section wire
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **A start under the epoch data is a `StartAt`**: the start state agrees with `μ` on the aligned kernel words, and
`μ` with the epoch memory on the gate's words, so the state has the epoch data its `Pre` asks. -/
theorem StartAtEP.toStart {K : KLayoutP} {m : U64 → U64}
    {P : E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user)}
    {c : U64} {hs : U64 → Prop} {μ : U64 → U64} {q : E2E.SP} (h : StartAtEP Q P c hs μ q) {e : U64 → U64}
    (hq : Q K e) (hE : EpAgP K e μ) : E2E.StartAt P c hs μ q :=
  let ⟨σ, a, hp, hc, hl, hμ, hk⟩ := h
  ⟨σ, a, hp ⟨e, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩, hc, hl, hμ, hk⟩

/-- **A step from a quiescent state with the gate closed** starts no local path. -/
theorem noLoc_closed {s s' : Cfg U64 U64 U64 U64} {c : U64} (hg : s.gate = .closed) (hn : NoLoc s)
    (hst : Step s c s') : NoLoc s' := by
  intro d hd
  by_cases hdc : d = c
  · subst hdc
    cases hst with
    | enter _ hg' => rw [hg] at hg'; cases hg'
    | rd hc => exact hn d (by rw [hc]; trivial)
    | rds hc => exact hn d (by rw [hc]; trivial)
    | rdc hc => exact hn d (by rw [hc]; trivial)
    | start hc => exact hn d (by rw [hc]; trivial)
    | wr hc => exact hn d (by rw [hc]; trivial)
    | lock _ hc _ => exact hn d (by rw [hc]; trivial)
    | leave hc => exact hn d (by rw [hc]; trivial)
    | scan _ _ _ _ => exact hn d hd
    | drain _ _ _ => exact hn d hd
    | _ => simp [Phase.IsLoc] at hd
  · exact hn d (by rw [← step_ph_other hst hdc]; exact hd)

variable (Q LP) in
/-- **What the wiring keeps of a started path's record** (module docstring). -/
structure RecW (K : KLayoutP) (H : U64 → U64) (d : U64) (e : RecD U64 U64 U64 U64) : Prop where
  agH : ∀ x, Perm e.s0 d x → H x = e.s0.mem x
  maps : MapsPA K e.s0
  ep : ∃ ep, Q K ep ∧ EpAgP K ep e.s0.mem
  start : ∃ (hK : ROKP K) (i : ι), StartAtEP Q (LP i K e.s0.mem hK) d (fun l => e.s0.lk l = some d) e.s0.mem e.b

variable (st Q LP) in
/-- **The family's slots for the wiring**: slot words are no user words at the epoch layouts, and every slot is
`SlotWireP` at every layout with epoch data. -/
def WireFam : Prop :=
  (∀ K e, Q K e → ∀ b, SlotWd K.toKLayout b → b ∉ K.user) ∧
    ∀ i (K : KLayoutP) m (hK : ROKP K), (∃ e, Q K e) → SlotWireP st Q K (LP i K m hK)

variable (st Q LP) in
/-- **The wiring invariant** (module docstring). -/
structure WireI (m0 : U64 → U64) (s : Cfg U64 U64 U64 U64) (K : KLayoutP) (H : U64 → U64)
    (R : U64 → Option (RecD U64 U64 U64 U64)) : Prop where
  inv : InvR m0 s H R
  mdb : MdbSH st K.toKLayout H
  glue : ∀ d p0 q W, s.ph d = .loc p0 q W → R d = none → PureGlue q ∧ W = ∅
  recW : ∀ d e, R d = some e → RecW Q LP K H d e

/-- **`leave` keeps `MdbSH` of the history** (module docstring). -/
theorem leave_mdb (hF : WireFam st Q LP) {m0 H : U64 → U64} {s : Cfg U64 U64 U64 U64} {c : U64} {p0 : E2E.SP}
    {W : Set U64} {e : RecD U64 U64 U64 U64} {K : KLayoutP} (I : InvH m0 s H)
    (hph : s.ph c = .loc p0 .done W) (Rc : LocRec s c e .done W) (hR : RecW Q LP K H c e)
    (hM : MdbSH st K.toKLayout H) : MdbSH st K.toKLayout (mix W s.mem H) := by
  have run : RunD e.b e.ρ (mix W s.mem e.ρ) := Rc.run e.ρ Rc.adm (fun _ _ => rfl) _ (.done _)
  obtain ⟨hK, i, σ, a, hpG, hc, hl, hμ, hb⟩ := hR.start
  obtain ⟨ep, hq, hE⟩ := hR.ep
  have hNU := hF.1 K ep hq
  have hW := hF.2 i K e.s0.mem hK ⟨ep, hq⟩
  have G : @GateEpPA (LP i K e.s0.mem hK).S (LP i K e.s0.mem hK).st (LP i K e.s0.mem hK).L Q K σ :=
    ⟨ep, hq, fun x hx ha hu => (hμ x ha hu).trans (hE x hx).1⟩
  have hpre := hpG G
  have hA := admR_iff.mp Rc.adm
  rw [hR.maps.own, hR.maps.cls, hR.maps.ko, ← hl, ← hc] at hA
  obtain ⟨-, σ', r, hFr, -, hrun, hbr⟩ := (LP i K e.s0.mem hK).rep (ownDepP hK.1 hK.2) hpre hμ hA
  rw [hb] at run
  have hm' := hrun _ run
  have hWP : ∀ x ∈ W, Perm e.s0 c x := fun x hx => (Rc.perm x).mp (Or.inl ((I.loc c p0 _ W hph).held x hx))
  have hρ : ∀ x, Perm e.s0 c x → e.ρ x = e.s0.mem x := Rc.adm.1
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
      rw [← hm' b ha hu (by rw [hρ b hp, hσ' b ha hu])]
      by_cases hbW : b ∈ W
      · rw [mix_mem hbW, mix_mem hbW]
      · rw [mix_nmem hbW, mix_nmem hbW, hρ b hp, hR.agH b hp]
    · rw [(hv' b ha hs).2 hD, hv b ha hs]
      by_cases hbW : b ∈ W
      · have hp := hWP b hbW
        have e1 := hm' b ha hu (by rw [hρ b hp, hσ' b ha hu])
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
      rw [mix_mem hbW, e1, hρ b hp, hR.agH b hp]
    · rw [mix_nmem hbW]

/-- **A hardware step writes no slot word** (its word is a VCPU's or a guest register of a TCB). -/
theorem hw_nsl {K : KLayoutP} (hK : ROKP K) {s : Cfg U64 U64 U64 U64} {v a x : U64} (h : HwStepPA K s v a x) :
    ¬ SlotWd K.toKLayout a := by
  obtain ⟨hv, -⟩ := HwStepVA.vcpu (M := vmapV) hK.v h
  rintro ⟨q, hq⟩
  rcases hv with ⟨w, hw, hb⟩ | ⟨t, hr, -, -⟩
  · have e := hK.1.base.none w a ⟨hw, hb⟩
    rw [hq] at e
    cases e
  · have hr' : OwnMap.region K.toKLayout a = .tcb t := hr
    rw [hq] at hr'
    cases hr'

/-- **A hardware step keeps the wiring invariant**, the history taking the same write. -/
theorem wire_hw {m0 : U64 → U64} {s : Cfg U64 U64 U64 U64} {K : KLayoutP} {H : U64 → U64}
    {R : U64 → Option (RecD U64 U64 U64 U64)} {v a x : U64} (hK : ROKP K) (hM : MapsPA K s)
    (hW : WireI st Q LP m0 s K H R) (h : HwStepPA K s v a x) :
    WireI st Q LP m0 (hwCfg s a x) K (Function.update H a x) R := by
  have hw := h.hwWr hK hM
  have hns := hw_nsl hK h
  refine ⟨hW.inv.hw hw, ?_, fun d p0 q W hd hn => hW.glue d p0 q W hd hn, fun d e hd => ?_⟩
  · obtain ⟨u, hu, hMu⟩ := hW.mdb
    exact ⟨u, fun b ha hs => by rw [hu b ha hs, Function.update_of_ne (by rintro rfl; exact hns hs)], hMu⟩
  · have r0 := hW.recW d e hd
    obtain ⟨p0, q, W, -, hr⟩ := hW.inv.recs d e hd
    exact ⟨fun y hy => by rw [Function.update_of_ne (hw.ne_of_perm ((hr.perm y).mpr hy))]; exact r0.agH y hy,
      r0.maps, r0.ep, r0.start⟩

/-- **A core step keeps the wiring invariant** (module docstring); a serial step by `hser`. -/
theorem wire_step (hF : WireFam st Q LP) {s0 s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}
    {H : U64 → U64} {R : U64 → Option (RecD U64 U64 U64 U64)} (h0 : Init s0) (hA0 : ArmInv s0)
    (hr : XSafeRun s0 s) (hK : ROKP K) (hM : MapsPA K s) (hep : ∃ e, Q K e ∧ EpAgP K e s.mem)
    (hW : WireI st Q LP s0.mem s K H R) (hst : Step s c s') (hS : Fl4StepPA Q LP s K c s' K')
    (hser : E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem) :
    ∃ H' R', WireI st Q LP s0.mem s' K' H' R' := by
  obtain ⟨-, hSI, hAI⟩ := xsafeRun_greach h0 hA0 hr
  have hal := allowed_of_sinv hSI c
  obtain ⟨e0, hq0, hE0⟩ := hep
  have hSO : StartOnce s c := fun p0 k W hph ν hν => by
    obtain ⟨i, hsa⟩ := hS.start p0 k W hph hK
    exact (LP i K s.mem hK).startOnce (ownDepP hK.1 hK.2) hM.own hM.cls hM.ko (StartAtEP.toStart hsa hq0 hE0) ν hν
  obtain ⟨H', R', IR', hlog, hlv, hoth, -⟩ := hW.inv.step hal hst hSO
  have IH := hW.inv.inv
  by_cases hs : E2E.SerStep s c
  · -- a serial step: no local path before or after
    have hn : NoLoc s := IH.clo hs.1
    have hn' : NoLoc s' := noLoc_closed hs.1 hn hst
    have e1 : H' = s'.mem :=
      funext fun x => (IR'.inv.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn' d)).symm
    have e0 : s.mem = H :=
      funext fun x => IH.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn d)
    refine ⟨H', fun _ => none, ⟨IR'.inv, fun _ _ h => by cases h⟩, ?_,
      fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn' d), fun _ _ h => by cases h⟩
    rw [e1]
    exact hser hs (by rw [e0]; exact hW.mdb)
  have hKK := hS.keep hs
  subst K'
  have hph' : ∀ d, d ≠ c → s'.ph d = s.ph d := fun d h => step_ph_other hst h
  have hRd : ∀ d, d ≠ c → ∀ e, R d = some e → ∃ p0 q W, s'.ph d = .loc p0 q W ∧ LocRec s' d e q W :=
    fun d hdc e hd => IR'.recs d e (by rw [hoth d hdc]; exact hd)
  have hWc : ∀ p0 q W, s.ph c = .loc p0 q W → ∀ x ∈ W, Perm s c x :=
    fun p0 q W hc x hx => Or.inl ((IH.loc c p0 q W hc).held x hx)
  have fin : ∀ (H'' : U64 → U64) (o : Option (RecD U64 U64 U64 U64)), InvH s0.mem s' H'' →
      (∀ e', o = some e' → ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRec s' c e' q W) →
      (∀ p0 q W, s'.ph c = .loc p0 q W → o = none → PureGlue q ∧ W = ∅) →
      (∀ e', o = some e' → RecW Q LP K H'' c e') → MdbSH st K.toKLayout H'' →
      (∀ d e, d ≠ c → R d = some e → ∀ x, Perm e.s0 d x → H'' x = H x) →
      ∃ H' R', WireI st Q LP s0.mem s' K H' R' := by
    intro H'' o I'' ho hgo hro hmd hag
    refine ⟨H'', Function.update R c o, ⟨I'', fun d e hd => ?_⟩, hmd, fun d p0 q W hd hn => ?_,
      fun d e hd => ?_⟩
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
  have nk : ∀ e', (none : Option (RecD U64 U64 U64 U64)) = some e' →
      ∃ p0 q W, s'.ph c = .loc p0 q W ∧ LocRec s' c e' q W := fun _ h => by cases h
  have nr : ∀ e', (none : Option (RecD U64 U64 U64 U64)) = some e' → RecW Q LP K H c e' := fun _ h => by cases h
  have sg : ∀ p0 q W, s'.ph c = .loc p0 q W → ∀ e : RecD U64 U64 U64 U64, (some e) = none →
      PureGlue q ∧ W = ∅ := fun _ _ _ _ _ h => by cases h
  have hag0 : ∀ d e, d ≠ c → R d = some e → ∀ x, Perm e.s0 d x → H x = H x := fun _ _ _ _ _ _ => rfl
  cases hst with
  | arm p hc =>
    have eH := hlog rfl
    subst H'
    exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0
  | enter hc hg =>
    have eH := hlog rfl
    subst H'
    refine fin _ none IR'.inv nk (fun p0 q W hd _ => ?_) nr hW.mdb hag0
    simp at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    exact ⟨hAI c _ hc, rfl⟩
  | back hc _ =>
    have eH := hlog rfl
    subst H'
    exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0
  | @rd p0 a k W hc =>
    have eH := hlog rfl
    subst H'
    simp only [Fl4Proofs.P2.Serial.Allowed, hc] at hal
    cases hRc : R c with
    | none => exact absurd (hW.glue c _ _ _ hc hRc).1 (fun h => by cases h)
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
      rw [hc] at hph; cases hph
      exact fin _ (some e) IR'.inv (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rd hal⟩)
        (fun p0 q W hd => sg p0 q W hd e) (fun e' he => by cases he; exact hW.recW c e hRc) hW.mdb hag0
  | @rds p0 a k W hc =>
    have eH := hlog rfl
    subst H'
    cases hRc : R c with
    | none =>
      obtain ⟨hg, hw0⟩ := hW.glue c _ _ _ hc hRc
      cases hg with
      | rds hk =>
        refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0
        simp at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        exact ⟨hk _, hw0⟩
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
      rw [hc] at hph; cases hph
      have r0 := hW.recW c e hRc
      exact fin _ (some (racyR s c e a)) IR'.inv
        (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rds (hWc _ _ _ hc)⟩)
        (fun p0 q W hd => sg p0 q W hd _)
        (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0
  | @rdc p0 a K' k W hc =>
    have eH := hlog rfl
    subst H'
    cases hRc : R c with
    | none => exact absurd (hW.glue c _ _ _ hc hRc).1 (fun h => by cases h)
    | some e =>
      obtain ⟨p0', q', W', hph, hr⟩ := hW.inv.recs c e hRc
      rw [hc] at hph; cases hph
      have r0 := hW.recW c e hRc
      exact fin _ (some (racyR s c e a)) IR'.inv
        (fun e' he => by cases he; exact ⟨p0, _, W, Function.update_self .., hr.rdc (hWc _ _ _ hc)⟩)
        (fun p0 q W hd => sg p0 q W hd _)
        (fun e' he => by cases he; exact ⟨r0.agH, r0.maps, r0.ep, r0.start⟩) hW.mdb hag0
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
          exact ⟨p0, k, W, Function.update_self .., LocRec.start (hWc _ _ _ hc) (hSO p0 k W hc)⟩)
        (fun p0 q W hd => sg p0 q W hd _) (fun e' he => by cases he; exact r1) hW.mdb hag0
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
        (fun p0 q W hd => sg p0 q W hd e) (fun e' he => by cases he; exact hW.recW c e hRc) hW.mdb hag0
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
        refine fin _ none IR'.inv nk (fun p0' q W' hd _ => ?_) nr hW.mdb hag0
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
        exact leave_mdb hF IH hc hr (hW.recW c e hRc) hW.mdb
    refine fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) (fun _ h => by cases h) hmd
      fun d e hdc hd x hx => ?_
    obtain ⟨_, _, _, _, hrd⟩ := hW.inv.recs d e hd
    exact mix_nmem fun hxW =>
      held_disj (Ne.symm hdc) ((IH.loc c p0 _ W hc).held x hxW) ((LocRec.perm hrd x).mpr hx)
  | take p hc _ =>
    have eH := hlog rfl
    subst H'
    exact fin _ none IR'.inv nk (fun _ _ _ hd _ => by simp at hd) nr hW.mdb hag0
  | scan d' hh hg hd' =>
    have eH := hlog rfl
    subst H'
    refine fin _ (R c) IR'.inv (fun e' he => ?_) (fun p0 q W hd hn => hW.glue c p0 q W hd hn)
      (fun e' he => hW.recW c e' he) hW.mdb hag0
    obtain ⟨p0, q, W, hph, hr⟩ := hW.inv.recs c e' he
    exact ⟨p0, q, W, hph, hr.frame (fun _ => Iff.rfl) rfl rfl (fun _ h => absurd rfl h)⟩
  | drain hh hg hall =>
    have eH := hlog rfl
    subst H'
    refine fin _ (R c) IR'.inv (fun e' he => ?_) (fun p0 q W hd hn => hW.glue c p0 q W hd hn)
      (fun e' he => hW.recW c e' he) hW.mdb hag0
    obtain ⟨p0, q, W, hph, hr⟩ := hW.inv.recs c e' he
    exact ⟨p0, q, W, hph, hr.frame (fun _ => Iff.rfl) rfl rfl (fun _ h => absurd rfl h)⟩
  | serial _ _ _ _ hh hg _ _ => exact absurd ⟨hg, hh⟩ hs

/-- **The wiring invariant along an execution** (module docstring). -/
theorem wire_exec (hF : WireFam st Q LP) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPA Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA Q LP s0 K0 s K) : ∃ H R, WireI st Q LP s0.mem s K H R := by
  induction h with
  | refl =>
    exact ⟨s0.mem, fun _ => none, invR_init h0, hMd0,
      fun d _ _ _ hd _ => absurd (by rw [hd]; trivial) (h0.2 d), fun _ _ h => by cases h⟩
  | step hp hst hS ih =>
    obtain ⟨H, R, hW⟩ := ih
    obtain ⟨hr, hK, hM, hep⟩ := exec_safeRunPA h0 hA0 hK0 hM0 hQ0 hp
    exact wire_step hF h0 hA0 hr hK hM hep hW hst hS (hSer hp hst hS)
  | hw hp hh ih =>
    obtain ⟨H, R, hW⟩ := ih
    obtain ⟨-, hK, hM, -⟩ := exec_safeRunPA h0 hA0 hK0 hM0 hQ0 hp
    exact ⟨_, _, wire_hw hK hM hW hh⟩

/-- **`MdbS` of the history along an execution**, for a family whose slots are in edit form (`WireFam`), given the
initial `MdbSH` and `hSer` (serial entries keep `MdbSH`): the replay invariant holds with a history carrying P1's MDB
field, and at quiescence the history is the memory. -/
theorem serializable_mdb_of (hF : WireFam st Q LP) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64}, ExecPA Q LP s0 K0 s K → Step s c s' →
      Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c → MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPA Q LP s0 K0 s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) := by
  obtain ⟨H, R, hW⟩ := wire_exec hF h0 hA0 hK0 hM0 hQ0 hMd0 hSer h
  exact ⟨H, R, hW.inv, hW.mdb, fun hn => funext fun x =>
    (hW.inv.inv.agree x fun d _ _ _ hd => absurd (by rw [hd]; trivial) (hn d)).symm⟩

end wire

/-! ## The slots of `fl4LocPB` -/

section fl4
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **`fl4LocPB` for the wiring**, given the edit forms of its PageMap and Delete-with-PTE slots (`hPm`, `hDel`:
lemma hypotheses, the interface the two edit forms discharge): the nine frame slots by `SlotWireP.ofKept` (their
`*SlotP_kept` and `*SlotP_ds`, `P2/MdbEditA.lean`), slot words no user words by `EpochAP.slotNU`. -/
theorem fl4LocPB_wireFam
    (hPm : ∀ i (K : KLayoutP) m (hK : ROKP K), (∃ e, EpochAP st K e) → SlotWireP st (EpochAP st) K
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) K m hK))
    (hDel : ∀ i (K : KLayoutP) m (hK : ROKP K), (∃ e, EpochAP st K e) → SlotWireP st (EpochAP st) K
      (fl4LocPB st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K m hK)) :
    WireFam st (EpochAP st) (fl4LocPB st ar hA hm) := by
  refine ⟨fun K e he b hb => he.slotNU hb, fun i K m hK hep => ?_⟩
  obtain ⟨e, he⟩ := hep
  have hS := he.slotLay
  rcases i with i | i | i | i | i | i | j | j | j | i | i
  · exact SlotWireP.ofKept st ((vmFSlotP_kept st ar hA hm i K m hK).toG _) (vmFSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st ((rrSlotP_kept st ar hA hm i K m hK).toG _) (rrSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st ((stSlotP_kept st ar hA hm i K m hK).toG _) (stSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st ((irqSlotP_kept st ar hA hm i K m hK hS).toG _) (irqSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st ((slSlotP_kept st ar hA hm i K m hK hS).toG _) (slSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st ((nbwSlotP_kept st ar hA hm i K m hK).toG _) (nbwSlotP_ds st ar hA hm i K m hK)
  · exact SlotWireP.ofKept st (vxSlotP_kept st ar hA hm j K m hK hS) (vxSlotP_ds st ar hA hm j K m hK)
  · exact SlotWireP.ofKept st ((vtSlotP_kept st ar hA hm j K m hK).toG _) (vtSlotP_ds st ar hA hm j K m hK)
  · exact SlotWireP.ofKept st ((vreSlotP_kept st ar hA hm j K m hK).toG _) (vreSlotP_ds st ar hA hm j K m hK)
  · exact hPm i K m hK ⟨e, he⟩
  · exact hDel i K m hK ⟨e, he⟩

end fl4

end

end Fl4ProofsA64.P2.E2EVA
