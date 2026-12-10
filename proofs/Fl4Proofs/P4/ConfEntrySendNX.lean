/-
P4 (DESIGN.md §9), x86_64 confidentiality **W16 S2 (2/2): `SysNBSend` and `SysSend` at the flag-set root-thread pair** (`ConfEntrySendNX`, over `ConfEntrySendLX`; prefix `cewt_`).

Both are `getCapReg cap_register; handleInvocation false bl false false` (non-calling, **second phase**; `bl = false` / `true`). The root's message label is 0 and its CNode holds only
null / CNode / thread / SC caps, so the decode is an error (`cewt_dec_ce`); with `calling = false` the error arm writes nothing, and for `bl = true` the lookups do not fault
(`cewt_look`, so `handleFault` never runs). The body is the identity (`cewt_inv_id`), the root stays running (`cewx4_K`), and the finish is the interrupt entry's (`cewx4_stepD`:
the flag is set, `fl4Awaken` is the identity; `cewx4_stepE`, `cewx4_stepG`). `cewt_event`, `cewt_call`, `cewt_pair_all`: lockstep and all-pairs NI; `cewt_run_of`: the Rust run.
* **`witPair_nbSend_closed_x`**, **`witPair_send_closed_x`**: input facts `PasRefined aagWX`, `ReadsEquivX`, `AffectsEquivX` of the two worlds and `w1ht ≠ w1t`; `∃` two Rust runs
  that return `ok` and end at spec outcomes (`RJ`); and **for all** pairs of spec outcomes `ReadsEquivX ∧ AffectsEquivX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntrySendLX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section
section
variable {Z : Type} [StateExt Z]

/-! ## The decode of label 0 is an error -/
/-- Every outcome of `m` at `σ` is an error that leaves the state alone. -/
def cewt_CE {ε α : Type} (m : NonDetE (State Z) ε α) (σ : State Z) : Prop :=
  ∀ y ∈ (m σ).1, ∃ e, y.1 = Except.error e ∧ y.2 = σ

theorem cewt_CE_throw {ε α : Type} (e : ε) (σ : State Z) : cewt_CE (NonDetE.throwError e : NonDetE (State Z) ε α) σ :=
  fun y hy => ⟨e, by rw [throwE_mem hy], by rw [throwE_mem hy]⟩

theorem cewt_CE_bind {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {σ : State Z}
    (hm : cewt_CE m σ) : cewt_CE (m >>= f) σ := by
  intro y hy
  rcases bindE_mem hy with ⟨a, s', h1, -⟩ | ⟨e, s', h1, h2⟩
  · obtain ⟨e, he, -⟩ := hm _ h1
    exact absurd he (by simp)
  · obtain ⟨e', he, hs⟩ := hm _ h1
    have : e = e' := Except.error.inj he
    subst this
    rw [h2]
    exact ⟨e, rfl, hs⟩

theorem cewt_gen0 : genInvocationType (0 : Data) = .invalidInvocation := by
  have h : ∃ v : InvocationLabel, v.fromEnum = dataToNat (0 : Data) := ⟨.genInvocationLabel .invalidInvocation, rfl⟩
  unfold genInvocationType invocationType
  rw [if_pos h]
  have e : InvocationLabel.toEnum (dataToNat (0 : Data)) = .genInvocationLabel .invalidInvocation := rfl
  rw [e]

theorem cewt_ext0 : fl4TcbExtLabelOf (0 : Data) = none := by
  unfold fl4TcbExtLabelOf
  rw [if_pos cewt_gen0]
  decide

/-- **The second-phase decode of a null / CNode / thread / scheduling-context cap at label 0 is an error.** -/
theorem cewt_dec_ce {c : Cap} (hc : cewi_Kind c) (args : List Data) (ci : CapRef) (sl : CslotPtr) (ex : List (Cap × CslotPtr))
    (buf : Option ObjRef) (σ : State Z) :
    cewt_CE (fl4DecodeInvocation (Z := Z) false 0 args ci sl c ex buf) σ := by
  rcases hc with rfl | ⟨a, b, g, rfl⟩ | ⟨p, rfl⟩ | ⟨p, z, rfl⟩
  · exact cewt_CE_throw _ _
  · show cewt_CE (NonDetE.liftME _ _) σ
    unfold NonDetE.liftME
    refine cewt_CE_bind ?_
    unfold decodeCnodeInvocation
    refine cewt_CE_bind ?_
    unfold NonDetE.unlessE
    rw [if_neg (by rw [cewt_gen0]; decide)]
    exact cewt_CE_throw _ _
  · show cewt_CE (fl4DecodeTcbInvocation _ _ _ _ _ _) σ
    unfold fl4DecodeTcbInvocation
    rw [if_neg (by rw [cewt_gen0]; decide), cewt_ext0]
    show cewt_CE (NonDetE.liftME _ _) σ
    unfold NonDetE.liftME
    refine cewt_CE_bind ?_
    unfold decodeTcbInvocation
    rw [cewt_gen0]
    exact cewt_CE_throw _ _
  · show cewt_CE (NonDetE.liftME _ _) σ
    unfold NonDetE.liftME
    refine cewt_CE_bind ?_
    unfold decodeSchedContextInvocation
    rw [cewt_gen0]
    exact cewt_CE_throw _ _

end

/-- **The non-calling, second-phase invocation is the identity** at an `NK` state whose current thread is the root after the `FaultIP` write,
non-blocking or with lookups that do not fault. -/
theorem cewt_inv_id {rep : Bool} (bl : Bool) {σ : State Unit} (hN : cewi_NK σ) (hL : cewt_L σ) (cptr : CapRef)
    (hnf : bl = true → cewt_Look σ cptr) :
    ∀ y ∈ ((fl4HandleInvocationR rep false bl false false cptr : PMonad Unit Unit) σ).1, y = (Except.ok (), σ) := by
  intro y hy
  unfold fl4HandleInvocationR at hy
  rcases bindE_mem hy with ⟨thread, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a1, s1', g1, e1⟩ := liftE_mem h1
  have e1a : a1 = σ.curThread ∧ s1' = σ := by
    have : (a1, s1') = (σ.curThread, σ) := g1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  have et : thread = σ.curThread := (Except.ok.inj (Prod.mk.inj e1).1).trans e1a.1
  have es1 : s1 = σ := (Prod.mk.inj e1).2.trans e1a.2
  rw [et, es1] at h2
  clear h1 g1 e1 e1a et es1
  rcases bindE_mem h2 with ⟨info, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h3; simp at e'
  obtain ⟨ia, s2', gi, ei⟩ := liftE_mem h3
  have es2 : s2 = σ := (Prod.mk.inj ei).2.trans ((roGetMessageInfo σ.curThread).ro σ _ gi)
  have hinfo : info = ia := Except.ok.inj (Prod.mk.inj ei).1
  have hi0 : info = cewt_INFO0 := by
    rw [hinfo]
    rw [hL.1] at gi
    exact cewt_mi hL.2.1 gi
  have hlab : info.miLabel = 0 := by rw [hi0]; exact cewt_info0.1
  rw [es2] at h4
  clear h2 h3 es2 ei gi
  unfold syscall at h4
  rcases bindE_mem h4 with ⟨rf, s3, h5, h6⟩ | ⟨e, s3, h5, h6⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h5; simp at e'
  obtain ⟨rf', s3', g5, e5⟩ := liftE_mem h5
  have erf : rf = rf' := Except.ok.inj (Prod.mk.inj e5).1
  have es3 : s3 = s3' := (Prod.mk.inj e5).2
  rw [← erf, ← es3] at g5
  clear h4 h5 e5 erf es3
  have L0 : IsROE (do
      let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <| lookupCapAndSlot σ.curThread cptr
      let buffer ← NonDetE.liftE <| lookupIpcBuffer false σ.curThread
      let extracaps ← lookupExtraCaps σ.curThread buffer info
      NonDetE.returnOk (slot, cap, extracaps, buffer) :
      FMonad Unit (CslotPtr × Cap × List (Cap × CslotPtr) × Option ObjRef)) := by
    have : IsRO (lookupIpcBuffer false σ.curThread : SMonad Unit (Option ObjRef)) := lookupIpcBuffer_ro _ _
    roe
  have es3 : s3 = σ := L0.ro σ _ g5
  rw [es3] at h6 g5
  clear es3
  cases rf with
  | error f =>
    by_cases hb : bl = true
    · subst hi0
      exact absurd g5 (hnf hb f σ)
    have hb' : bl = false := by simpa using hb
    subst hb'
    obtain ⟨a, s', g, e⟩ := liftE_mem h6
    have g' : (a, s') = ((), σ) := by
      have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) σ).1 := by simpa [NonDet.when] using g
      exact this
    rw [e, (Prod.mk.inj g').1, (Prod.mk.inj g').2]
  | ok a =>
    obtain ⟨slot, cap, extracaps, buffer⟩ := a
    have hK : cewi_Kind cap := by
      rcases bindE_mem g5 with ⟨⟨c1, sl1⟩, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
      swap
      · cases (Prod.mk.inj k2).1
      have et1 : t1 = σ := (roeCapFault (ofBl cptr) false (lookupCapAndSlot σ.curThread cptr)).ro σ _ k1
      rw [et1] at k1 k2
      have kc : (Except.ok (c1, sl1), σ) ∈
          ((lookupCapAndSlot σ.curThread cptr : LFMonad Unit (Cap × CslotPtr)) σ).1 :=
        capFault_ok_mem k1
      have hc1 := cewi_lcs kc
      rcases bindE_mem k2 with ⟨buf, t2, k3, k4⟩ | ⟨e, t2, k3, k4⟩
      swap
      · cases (Prod.mk.inj k4).1
      have et2 : t2 = σ := by
        obtain ⟨b, s', g, e⟩ := liftE_mem k3
        exact (Prod.mk.inj e).2.trans ((lookupIpcBuffer_ro false σ.curThread).ro σ _ g)
      rw [et2] at k4
      rcases bindE_mem k4 with ⟨ex, t3, k5, k6⟩ | ⟨e, t3, k5, k6⟩
      swap
      · cases (Prod.mk.inj k6).1
      have er := returnOkE_mem k6
      have er1 := Except.ok.inj (Prod.mk.inj er).1
      have : cap = c1 := (Prod.mk.inj (Prod.mk.inj er1).2).1
      rw [this]
      exact hN _ _ _ hc1
    dsimp only at h6
    rcases bindE_mem h6 with ⟨re, s4, h7, h8⟩ | ⟨e, s4, h7, h8⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem h7; simp at e'
    obtain ⟨re', s4', g7, e7⟩ := liftE_mem h7
    have ere : re = re' := Except.ok.inj (Prod.mk.inj e7).1
    have es4 : s4 = s4' := (Prod.mk.inj e7).2
    rw [← ere, ← es4] at g7
    clear h6 h7 e7 ere es4
    rcases bindE_mem g7 with ⟨args, t1, k1, k2⟩ | ⟨e, t1, k1, k2⟩
    swap
    · obtain ⟨_, _, _, e'⟩ := liftE_mem k1; simp at e'
    have et1 : t1 = σ := by
      obtain ⟨b, s', g, e⟩ := liftE_mem k1
      exact (Prod.mk.inj e).2.trans ((getMrs_ro σ.curThread buffer info).ro σ _ g)
    rw [et1] at k2
    rw [hlab] at k2
    obtain ⟨e0, he0, hs0⟩ := cewt_dec_ce hK args cptr slot extracaps buffer σ _ k2
    have he0' : re = Except.error e0 := he0
    have hs0' : s4 = σ := hs0
    cases re with
    | ok oper => cases he0'
    | error err =>
      obtain ⟨a, s', g, e⟩ := liftE_mem h8
      have g' : (a, s') = ((), s4) := by
        have : (a, s') ∈ ((NonDet.pure () : SMonad Unit Unit) s4).1 := by simpa [NonDet.when] using g
        exact this
      rw [e, (Prod.mk.inj g').1, (Prod.mk.inj g').2, hs0']
/-! ## The event stage and the call -/

theorem cewt_body {c : Syscall} (hc : c = .sysNBSend ∨ c = .sysSend) {σ : State Unit} (hN : cewi_NK σ) (hL : cewt_L σ) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) σ).1, y = (Except.ok (), σ) := by
  intro y hy
  rcases hc with rfl | rfl <;> unfold fl4HandleSyscall at hy <;>
    rcases bindE_mem hy with ⟨d, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨a, s', g, e⟩ := liftE_mem h1
    have es1 : s1 = σ := (Prod.mk.inj e).2.trans ((roGetCapReg cap_register).ro σ _ g)
    rw [es1] at h2
    exact cewt_inv_id false hN hL d (fun h => by cases h) y h2
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  · obtain ⟨a, s', g, e⟩ := liftE_mem h1
    obtain ⟨hd, hs⟩ := cewt_capreg hL g
    have hd' : d = toBl (0 : Data) := (Except.ok.inj (Prod.mk.inj e).1).trans hd
    have es1 : s1 = σ := (Prod.mk.inj e).2.trans hs
    rw [es1] at h2
    subst hd'
    exact cewt_inv_id true hN hL _ (fun _ => cewt_look hL) y h2
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'

def cewt_J (s : State Unit) : Prop := cewi_NK s ∧ cewt_L s

theorem cewt_L_R {s t : State Unit} (h : cewx2_R s t) (hL : cewt_L s) : cewt_L t := by
  have hR := h
  obtain ⟨a, r, rfl⟩ := h
  refine ⟨hL.1, ?_, ?_⟩
  · rw [cewxc_kh_ne hR (p := rT.bv) (by decide)]; exact hL.2.1
  · rw [cewxc_kh_ne hR (p := rC.bv) (by decide)]; exact hL.2.2

theorem cewt_J_R {s t : State Unit} (h : cewx2_R s t) (hJ : cewt_J s) : cewt_J t := ⟨cewi_nk_R h hJ.1, cewt_L_R h hJ.2⟩

theorem cewt_J_ts (hnd : numDomains = 1) {s : State Unit} (hJ : cewt_J s) : ∀ x ∈ (updateTimeStamp s).1, cewt_J x.2 := by
  intro x hx
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x hx
  rw [e]; exact hJ

theorem cewt_run_mem (hnd : numDomains = 1) {c : Syscall} (hc : c = .sysNBSend ∨ c = .sysSend) {s : State Unit} (hJ : cewt_J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
  unfold NonDetE.handleE at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  unfold fl4HandleEvent at hy1
  rcases bindE_mem hy1 with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, e1⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1
  obtain ⟨u1, s1, hts, e1⟩ := liftE_mem h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  rcases bindE_mem h1' with ⟨restart, s2, h2, h2'⟩ | ⟨e, s2, h2, e2⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h2
    cases (Prod.mk.inj e').1
  obtain ⟨r1, s2, hcb, e2⟩ := liftE_mem h2
  obtain ⟨er, rfl⟩ := Prod.mk.inj e2
  have er' : restart = r1 := Except.ok.inj er
  subst er'
  refine ⟨(u1, s1), hts, (restart, s2), hcb, ?_⟩
  by_cases hr : restart = true
  · left
    have hs2 : s2 = s1 := Fl4Proofs.P3.SInvB.checkBudgetRestart_true_eq (x := (restart, s2)) hcb hr
    refine ⟨hr, hs2, ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_pos hr] at h2'
    have hJ1 : cewt_J s1 := cewt_J_ts hnd hJ (u1, s1) hts
    have hJ2 : cewt_J s2 := by rw [hs2]; exact hJ1
    have e3 := cewt_body hc hJ2.1 hJ2.2 y1 h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_neg hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

def cewt_P (s : State Unit) : Prop := cewu_P s ∧ cewt_J s ∧ s.reprogramTimer = true

theorem cewt_event (hnd : numDomains = 1) {c : Syscall} (hc : c = .sysNBSend ∨ c = .sysSend) :
    Rl cewt_P (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
        (fun _ => withoutPreemption preemptionPath))) := by
  intro s t hR hP x hx y hy
  obtain ⟨hPE, hJ, hrt⟩ := hP
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cewt_run_mem hnd hc hJ hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cewt_run_mem hnd hc (cewt_J_R hR hJ) hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hPE x1 hx1 y1 hy1
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  rcases hxx with ⟨-, e2, ex⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr (by rw [hf]; decide)
  rcases hyy with ⟨-, -, ey⟩ | ⟨hf, -⟩
  swap
  · exact absurd (hxy ▸ hr) (by rw [hf]; decide)
  subst ex
  subst ey
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x1 hx1
  exact ⟨rfl, hR2, hE2.K, by rw [e2, e]; exact hrt⟩

theorem cewt_call (hnd : numDomains = 1) {c : Syscall} (hc : c = .sysNBSend ∨ c = .sysSend) :
    Rl cewt_P (fun _ s => cewx4_K s) (fl4CallKernel true (.syscallEvent c) : SMonad Unit Unit) := by
  unfold fl4CallKernel
  refine Rl.bind (cewt_event hnd hc) fun _ => ?_
  exact Rl.bind cewx4_stepD fun _ => Rl.bind (cewx4_stepE hnd) fun _ => cewx4_stepG

theorem cewt_C0 : capOpt (cewt_s0.kheap rC.bv) [false] = some (.threadCap rT.bv) := by
  show capOpt (JBootQ.σ1.kheap rC.bv) [false] = _
  rw [σ1_kheap, kh1_rC]
  simp [capOpt, rootCs_wf, rootCs]

/-- **All pairs of spec outcomes** of `SysNBSend` / `SysSend` from the two worlds are `ReadsEquivX ∧ AffectsEquivX`. -/
theorem cewt_pair_all (hnd : numDomains = 1) {c : Syscall} (hc : c = .sysNBSend ∨ c = .sysSend)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP cewt_s0.curThread cewt_s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c cewt_s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true c cewt_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ho₁ b ho₂
  unfold fl4KernelEntrySyscall at ho₁ ho₂
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ho₁
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := ho₂
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewt_R cewt_E w hw w' hw'
  have hNw : cewi_NK w.2 := cewi_nk_fip cewt_NK hw
  have hk : cewt_s0.kheap cewt_s0.curThread = some (.tcb rootTcbV) := by
    show JBootQ.σ1.kheap JBootQ.σ1.curThread = _
    rw [σ1_cur, σ1_kheap]; exact kh1_rT
  have ew := cewk_fip_out hk w hw
  have hLw : cewt_L w.2 := by
    unfold cewt_L
    rw [ew]
    refine ⟨σ1_cur, ?_, ?_⟩
    · show Function.update cewt_s0.kheap cewt_s0.curThread _ rT.bv = _
      rw [show cewt_s0.curThread = rT.bv from σ1_cur, Function.update_self]
      rfl
    · show capOpt (Function.update cewt_s0.kheap cewt_s0.curThread (some (.tcb cewt_rootFip)) rC.bv) [false] = _
      rw [show cewt_s0.curThread = rT.bv from σ1_cur, Function.update_of_ne (show rC.bv ≠ rT.bv by decide)]
      exact cewt_C0
  have hrw : w.2.reprogramTimer = true := by rw [ew]; rfl
  obtain ⟨-, hR', hK⟩ := cewt_call hnd hc w.2 w'.2 hRw ⟨⟨hEw, hSuf w hw⟩, ⟨hNw, hLw⟩, hrw⟩ a ho₁ b ho₂
  exact ⟨cewxc_reads hR' xExt hK.2.2.1, cewxc_affects hR' xExt hK.2.2.1⟩
/-! ## The Rust runs -/

/-- **A Rust run of a native syscall** at any `JReachU40` world of the witness platform whose caps are `σ1`'s and whose root TCB is `σ1`'s
(`kernel_entry_reachU45nv`, clause `hSys`; `KDispHypsKVU44` by `cewi_jpath` and `cewi_label0`: the K6 case needs label `TCBSetEPTRoot`, the root's is 0). -/
theorem cewt_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (hcap : ∀ p cref, capOpt (σ.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref)
    (hrt : σ.kheap rT.bv = some (.tcb rootTcbV)) (hcur : σ.curThread = rT.bv) (n : I64) (c : Syscall) (hn : NativeSys n c)
    (hfl : ∀ ct v, sched.cur_thread wst s = ok ct → obj.Tcb.flags wst ct (wL.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) :
    ∃ r σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState n = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', hm, hrj, -⟩ := outOf_spec (hSys n c hct hn hfl
    (fun σb hb V' Ac' Lst' D' s' a' _ hJ' => by
      have hcapb : ∀ p cref, capOpt (σb.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref =>
        (budgetAt_capOpt h3 hb p cref).trans (hcap p cref)
      refine KDispHypsKVU44.of_w (W := NK6) ⟨fun _ _ _ _ _ _ => cewi_jpath hcapb, fun _ _ _ _ _ _ => cewi_jpath hcapb⟩
        ⟨?_, ?_⟩
      all_goals
        intro ct _ _ _ hct' _ info mi buf buffer r2 er argsU a1 a2 a3 a4 a5 a6 a7 sl c' e exs a8 a9 a10 a11 a12 a13 a14 hW'
        exfalso
        obtain ⟨p, hp, hl⟩ : ∃ p, c' = .Thread p ∧ info.label = fl4_abi.label.TCBSetEPTRoot := by
          by_contra hne
          exact hW' (fun p hp hl => hne ⟨p, hp, hl⟩)
        obtain ⟨hcb, -⟩ := hJ'.curEq hct'
        have hlab := (hJ'.frontJ hJ'.xferH.1 hJ'.xferH.2.1 hct' a1 a2 a3 a4 a5 a6).1
        have hctr : ct.bv = rT.bv := hcb.symm.trans (cewi_cur h3 hb hrt hcur)
        rw [hctr] at a2
        have h0 := cewi_label0 h3 hb hrt hcur a2
        have : (fl4_abi.label.TCBSetEPTRoot).bv = 0 := by rw [← hl]; exact hlab.trans h0
        revert this
        first | decide | (unfold fl4_abi.label.TCBSetEPTRoot; decide) | simp [fl4_abi.label.TCBSetEPTRoot]))
  exact ⟨r, σ', hr, hm, hrj⟩

/-- **`SysNBSend` at the flag-set root-thread pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring). -/
theorem witPair_nbSend_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP cewt_s0.curThread cewt_s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX (liftX cewt_s0 xExt) ∧ PasRefined aagWX (liftX cewt_t0 xExt) ∧
      ReadsEquivX aagWX (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧ w1ht ≠ w1t) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 w1t cewt_s0.machineState fl4_abi.syscall.SysNBSend = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1ht cewt_t0.machineState fl4_abi.syscall.SysNBSend = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend cewt_s0).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend cewt_t0).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend cewt_s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend cewt_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  have hnat : NativeSys fl4_abi.syscall.SysNBSend .sysNBSend :=
    Or.inl ⟨false, false, false, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_s0 σ1_nonIdle (fun _ _ => rfl)
    (by show JBootQ.σ1.kheap rT.bv = _; rw [σ1_kheap]; exact kh1_rT) σ1_cur _ _ hnat cewt_hfl_s
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_t0 σ1_nonIdle cewi_hid_cap cewi_hid_rt σ1_cur _ _ hnat
    cewt_hfl_t
  exact ⟨⟨cewt_refined, cewt_refinedH, cewt_reads, cewt_affects, cewt_ne⟩, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩,
    cewt_pair_all hnd (Or.inl rfl) hSuf⟩

/-- **`SysSend` (blocking) at the flag-set root-thread pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring). -/
theorem witPair_send_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP cewt_s0.curThread cewt_s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX (liftX cewt_s0 xExt) ∧ PasRefined aagWX (liftX cewt_t0 xExt) ∧
      ReadsEquivX aagWX (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧ w1ht ≠ w1t) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 w1t cewt_s0.machineState fl4_abi.syscall.SysSend = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1ht cewt_t0.machineState fl4_abi.syscall.SysSend = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend cewt_s0).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend cewt_t0).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend cewt_s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend cewt_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  have hnat : NativeSys fl4_abi.syscall.SysSend .sysSend :=
    Or.inl ⟨false, true, false, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_s0 σ1_nonIdle (fun _ _ => rfl)
    (by show JBootQ.σ1.kheap rT.bv = _; rw [σ1_kheap]; exact kh1_rT) σ1_cur _ _ hnat cewt_hfl_s
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_t0 σ1_nonIdle cewi_hid_cap cewi_hid_rt σ1_cur _ _ hnat
    cewt_hfl_t
  exact ⟨⟨cewt_refined, cewt_refinedH, cewt_reads, cewt_affects, cewt_ne⟩, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩,
    cewt_pair_all hnd (Or.inr rfl) hSuf⟩

end

end Fl4Proofs.P4
