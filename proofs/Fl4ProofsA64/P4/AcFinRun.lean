/-
P4 (DESIGN.md §9), S2f, AArch64: **the end of a VCPU run and the VCPU cap arm** (FL4 Ext `vcpu::unbind` /
`complete_run`; no l4v counterpart). The run caller of the subject's VCPU, and the VCPU a thread of the subject runs,
are the subject's (`PasRefined`'s `runVcpu` / `runTcb` edges), so no S0 delta constructor is needed.

`RunFrameLeaf` is the one step not proved here: `complete_run` copying VCPU state into the frame the caller's buffer
slot names. It needs the byte range of that frame cap not to wrap, which `AcInvA.capOk` does not give
(`SpecCapOkA` is `True` on frame caps).
-/
import Fl4ProofsA64.P4.AcFinVcpu
import Fl4ProofsA64.P4.AcFinNtfn
import Fl4ProofsA64.P4.AcFinArms

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `complete_run`'s copy of the VCPU state into the caller's buffer frame. -/
def runFrameCopy (ct vc : ObjRef) (offset outMask : Word) : SMonad Z Unit := do
  let buf ← getCap (ct, tcbCnodeIndex 2)
  match frameRightsDev buf, stateWindow buf offset with
  | some (R, false), some (some frame) =>
    NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame vc frame outMask
  | _, _ => pure ()

/-- Open (module docstring). -/
def RunFrameLeaf (Z : Type) [StateExt Z] (aag : PASA L) : Prop :=
  ∀ (σ : State Z) ct vc offset outMask, PasRefined aag σ → aag.objAbs ct = aag.subject →
    aag.objAbs vc = aag.subject → ∀ x ∈ ((runFrameCopy ct vc offset outMask : SMonad Z Unit) σ).1,
    Integrity aag σ x.2 ∧ PasRefined aag x.2

/-- Both postconditions. -/
def OK (aag : PASA L) {α : Type} (m : SMonad Z α) : Prop :=
  ∀ σ, PasRefined aag σ → ∀ x ∈ (m σ).1, Integrity aag σ x.2 ∧ PasRefined aag x.2

theorem OK.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : OK aag m) (h2 : ∀ a, OK aag (f a)) :
    OK aag (m >>= f) := by
  intro σ hp x hx
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  obtain ⟨I1, P1⟩ := h1 σ hp y hy
  obtain ⟨I2, P2⟩ := h2 y.1 y.2 P1 x hx'
  exact ⟨Integrity.trans I1 I2, P2⟩

theorem OK.fl4VcpuFlush {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) : OK (Z := Z) aag (fl4VcpuFlush vc) := by
  intro σ hp x hx
  unfold Fl4SpecA64.fl4VcpuFlush at hx
  obtain ⟨y1, hy1, g1⟩ := bind_mem hx
  have e1 : y1 = (σ.archState.armCurrentVcpu, σ) := hy1
  subst e1
  dsimp only at g1
  rcases when_mem g1 with g | g
  swap
  · subst g; exact ⟨Integrity.refl _ _, hp⟩
  unfold NonDet.when at g1
  by_cases hcur : σ.archState.armCurrentVcpu.map Prod.fst = some vc
  swap
  · rw [if_neg hcur] at g1
    have e : x = ((), σ) := g1
    subst e; exact ⟨Integrity.refl _ _, hp⟩
  have hc : CurVcpuOwned aag σ := by
    intro p b hpb
    rw [hpb] at hcur
    cases hcur
    exact hv
  unfold vcpuFlush at g
  obtain ⟨y2, hy2, g2⟩ := bind_mem g
  have e2 : y2 = (σ.archState.armCurrentVcpu, σ) := hy2
  subst e2
  dsimp only at g2
  rcases when_mem g2 with g3 | g3
  swap
  · subst g3; exact ⟨Integrity.refl _ _, hp⟩
  obtain ⟨⟨u, s⟩, h4, g4⟩ := bind_mem g3
  cases hh : σ.archState.armCurrentVcpu with
  | none => rw [hh] at hcur; cases hcur
  | some q =>
    obtain ⟨p, b⟩ := q
    rw [hh] at h4
    obtain ⟨I1, P1, C1⟩ := VS.vcpuSave (hc p b hh) σ hp hc _ h4
    obtain ⟨I2, P2, -, -⟩ := VS.vcpuInvalidateActive_step P1 C1 g4
    exact ⟨Integrity.trans I1 I2, P2⟩

theorem fl4VcpuExtUpdate_fin {σ : State Z} {vc : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hv : aag.objAbs vc = aag.subject)
    (h : x ∈ ((fl4VcpuExtUpdate vc fun e => { e with runCaller := none } : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4VcpuExtUpdate at h
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es g
  subst es
  unfold setVcpu at g
  obtain ⟨_, _, e⟩ := setObject_mem g
  subst e
  exact ownedWrite_fin (new := .archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })) hp hv hk
    ⟨Or.inl rfl, Or.inr rfl⟩

theorem setRunVcpuNone_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (h : x ∈ ((setRunVcpu t none : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setRunVcpu at h
  obtain ⟨tc, hk, e⟩ := threadSet_mem h
  subst e
  exact ownedWrite_fin (new := .tcb { tc with tcbExt := { tc.tcbExt with tcbRunVcpu := none } }) hp ht hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, rfl, rfl, fun _ h => h⟩

theorem setThreadStateRunning_fin {σ : State Z} {t : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (ht : aag.objAbs t = aag.subject) (h : x ∈ ((setThreadState t .running : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setThreadState at h
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem h
  obtain ⟨tc, hk, e⟩ := threadSet_mem h1
  cases e
  obtain ⟨I1, P1⟩ := ownedWrite_fin (new := .tcb { tc with tcbState := .running }) hp ht hk
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ h => by simp [tcbStToAuth] at h⟩
  have fr : Frame (updHeap σ t (.tcb { tc with tcbState := .running })) x.2 := by
    unfold setThreadStateAct at g
    obtain ⟨z1, hz1, g1⟩ := bind_mem g
    have e1 := (show z1 = (_, _) from hz1)
    subst e1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    have e2 := (show z2 = (_, _) from hz2)
    subst e2
    obtain ⟨z3, hz3, g3⟩ := bind_mem g2
    have e3 := (show z3 = (_, _) from hz3)
    subst e3
    rcases when_mem g3 with g | g
    · unfold setSchedulerAction at g
      have e : x = ((), _) := g
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩
    · subst g
      exact Frame.refl _
  exact ⟨Integrity.trans I1 (Integrity.of_frame fr), P1.of_frame fr⟩

/-- The VCPU a thread of the subject runs, and the run caller of the subject's VCPU, are the subject's. -/
theorem PasRefined.run_vcpu_owned {σ : State Z} (hp : PasRefined aag σ) {t vc : ObjRef} {tc : Tcb}
    (ht : aag.objAbs t = aag.subject) (hk : σ.kheap t = some (.tcb tc)) (hr : tc.tcbExt.tcbRunVcpu = some vc) :
    aag.objAbs vc = aag.subject := by
  have := hp.objs _ _ _ (.runTcb t vc ⟨tc, by simp [tcbOf, hk], hr⟩)
  rw [ht] at this
  exact (hp.wf.1 _ this).symm

theorem PasRefined.run_caller_owned {σ : State Z} (hp : PasRefined aag σ) {vc c : ObjRef} {v : Vcpu}
    (hv : aag.objAbs vc = aag.subject) (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    (hr : v.vcpuExt.runCaller = some c) : aag.objAbs c = aag.subject := by
  have := hp.objs _ _ _ (.runVcpu vc c ⟨v, hk, hr⟩)
  rw [hv] at this
  exact (hp.wf.1 _ this).symm

/-- **`fl4CompleteRun`** for a thread of the subject. -/
theorem fl4CompleteRun_fin (hF : RunFrameLeaf Z aag) {ct : ObjRef} (ht : aag.objAbs ct = aag.subject)
    (stop : RunStop) (w1 w2 w3 : Word) : OK (Z := Z) aag (fl4CompleteRun ct stop w1 w2 w3) := by
  intro σ hp x hx
  unfold fl4CompleteRun getRunVcpu at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadGet_mem hy
  subst e
  dsimp only at g
  cases hr : tc.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g
    have e : x = ((), σ) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some vc =>
    rw [hr] at g
    have hv := hp.run_vcpu_owned ht hk hr
    obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
    obtain ⟨I1, P1⟩ := OK.fl4VcpuFlush hv σ hp _ h1
    obtain ⟨⟨v, s2⟩, h2, g2⟩ := bind_mem g1
    obtain ⟨-, es⟩ := getVcpu_mem h2
    dsimp only at es g2
    subst es
    obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
    have F3 : Integrity aag s2 s3 ∧ PasRefined aag s3 := by
      rcases when_mem h3 with h | h
      · exact hF s2 ct vc v.vcpuExt.runOffset v.vcpuExt.runOutMask P1 ht hv _ h
      · cases h; exact ⟨Integrity.refl _ _, P1⟩
    obtain ⟨I3, P3⟩ := F3
    obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
    obtain ⟨I4, P4⟩ := fl4VcpuExtUpdate_fin P3 hv h4
    obtain ⟨⟨u5, s5⟩, h5, g5⟩ := bind_mem g4
    obtain ⟨I5, P5⟩ := setRunVcpuNone_fin P4 ht h5
    obtain ⟨⟨u6, s6⟩, h6, g6⟩ := bind_mem g5
    obtain ⟨I6, P6⟩ := asUser_owned P5 ht h6
    obtain ⟨⟨u7, s7⟩, h7, g7⟩ := bind_mem g6
    obtain ⟨I7, P7⟩ := asUser_owned P6 ht h7
    obtain ⟨⟨u8, s8⟩, h8, g8⟩ := bind_mem g7
    unfold setMessageInfo at h8
    obtain ⟨I8, P8⟩ := asUser_owned P7 ht h8
    obtain ⟨⟨u9, s9⟩, h9, g9⟩ := bind_mem g8
    obtain ⟨I9, P9⟩ := asUser_owned P8 ht h9
    obtain ⟨I10, P10⟩ := setThreadStateRunning_fin P9 ht g9
    exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6
      (Integrity.trans I7 (Integrity.trans I8 (Integrity.trans I9 I10))))))), P10⟩

/-- **`fl4VcpuEndRun`** of the subject's VCPU. -/
theorem fl4VcpuEndRun_fin (hF : RunFrameLeaf Z aag) {vc : ObjRef} (hv : aag.objAbs vc = aag.subject) :
    OK (Z := Z) aag (fl4VcpuEndRun vc) := by
  intro σ hp x hx
  unfold fl4VcpuEndRun at hx
  obtain ⟨⟨v, s⟩, hy, g⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getVcpu_mem hy
  dsimp only at hk es g
  subst es
  cases hr : v.vcpuExt.runCaller with
  | none =>
    rw [hr] at g
    have e : x = ((), s) := g
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  | some c =>
    rw [hr] at g
    have hc := hp.run_caller_owned hv hk hr
    obtain ⟨y2, h2, g2⟩ := bind_mem g
    unfold getThreadState at h2
    obtain ⟨tc, -, e⟩ := threadGet_mem h2
    subst e
    dsimp only at g2
    split at g2
    · exact fl4CompleteRun_fin hF hc _ _ _ _ s hp x g2
    · obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
      obtain ⟨I1, P1⟩ := fl4VcpuExtUpdate_fin hp hv h3
      obtain ⟨I2, P2⟩ := setRunVcpuNone_fin P1 hc g3
      exact ⟨Integrity.trans I1 I2, P2⟩

/-- **The VCPU cap arm** of `fl4FinaliseCap`. `hK`: it keeps the loop invariant (owed by `P4-FinInv`). -/
theorem vcpuArm_fin {K : State Unit → Prop} (hF : RunFrameLeaf Unit aag) (v : ObjRef)
    (hK : ∀ (σ : State Unit) final, PasRefined aag σ → K σ → aag.objAbs v = aag.subject →
      ∀ x ∈ (fl4FinaliseCap (.archObjectCap (.vcpuCap v)) final σ).1, K x.2) :
    FinArm aag K fl4FinaliseCap (.archObjectCap (.vcpuCap v)) := by
  intro σ slot hp hk _ hc ho x hx
  have hv : aag.objAbs v = aag.subject :=
    hp.cap_ref_owned ho hc (by simp [capAuthConferred, archCapAuthConferred]) (o := v)
      (by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj])
  have K' := hK σ _ hp hk hv x hx
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u, s⟩, h1, g⟩ := bind_mem hx
  have F1 : Integrity aag σ s ∧ PasRefined aag s := by
    rcases when_mem h1 with h | h
    · exact fl4VcpuEndRun_fin hF hv σ hp _ h
    · cases h; exact ⟨Integrity.refl _ _, hp⟩
  obtain ⟨I1, P1⟩ := F1
  have done : ∀ s', x = ((.nullCap, .nullCap), s') → Integrity aag s s' → PasRefined aag s' →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ K x.2 ∧ ZombieOrNull x.1.1 ∧
        CapPolicyOk aag x.2 slot.1 x.1.1 ∧ CleanupOk aag x.1.2 := by
    intro s' e I P
    subst e
    exact ⟨Integrity.trans I1 I, P, K', Or.inl rfl, CapPolicyOk.nullCap _ _, CleanupOk.null⟩
  unfold finaliseCap archFinaliseCap at g
  cases hfin : decide (isFinalCap' (.archObjectCap (.vcpuCap v)) σ) with
  | false =>
    rw [hfin] at g
    exact done s (pure_mem g) (Integrity.refl _ _) P1
  | true =>
    rw [hfin] at g
    obtain ⟨⟨u2, s2⟩, h2, g2⟩ := bind_mem g
    obtain ⟨I2, P2⟩ := vcpuFinalise_fin P1 hv h2
    exact done s2 (pure_mem g2) I2 P2

end

end Fl4ProofsA64.P4
