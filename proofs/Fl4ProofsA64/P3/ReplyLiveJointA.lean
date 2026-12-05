/-
P3 (AArch64): the live Reply joint producer.

* `ReplyMidA`: the joint state after `reply_remove` and the refill test (scheduler, endpoint
  and reply-stack relations, the spec frame from the entry, the transfer facts, the receiver
  `Inactive`). **`replyRemoveThenUnblockA`**: the removal, then the refill test from the
  reached state (`replyRemoveUnblockJointBorA` split at the removal).
* **`replyNormalJointA`** (recipe steps 1–2): `do_ipc_transfer_anyA` from the joint state
  (fault-free sender, no extra-cap insert), then `set_thread_state_exAnyA` (Running) into
  `SchedSRB` at the receiver; the receiver is in no spec queue.
* `ReplyTailReadyA`, **`replyTailJointA`** (step 3): `replyTailExA` back to `IpcSchedRelA`, or the
  caller's timeout-send relation.
* **`do_reply_transfer_jointA`** (steps 4–5): `do_reply_transfer_liveA` instantiated with the
  above; the fault arm is caller-selected (`faultArm`, through `replyFaultBody_refinesA`).

[S] / [J] as `replyRemoveUnblockJointBorA`: `hlocal`, `unb`, no `hirqR` / `hirqU` premise (R-hirq: `IrqSlotsKeepA.of_replyFoot`)
(`IrqSlotsKeepA`, ruled 17:49Z, discharged at the Stage-3 merge). The extra-cap insert of a
granting transfer is the named Stage-3 obligation (`IpcExtraCapTransferA`); `hcaps` excludes it.
-/
import Fl4ProofsA64.P3.ReplyRemoveBorA
import Fl4ProofsA64.P3.IrqSlotsFootA
import Fl4ProofsA64.P3.ReplyTailExA
import Fl4ProofsA64.P3.ReplyLiveSpecA
import Fl4ProofsA64.P3.IpcScReplyBodyA
import Fl4ProofsA64.P3.EpFaultXferA
import Fl4ProofsA64.P3.Stage3ReplyWA
import Fl4ProofsA64.P3.SpecFrameIpcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The joint state after the removal and the refill test (module docstring). -/
def ReplyMidA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (E R : Set U64) (Bf : Set (U64 × Word)) (s : S) (σ : State Unit) (r t : U64)
    (s2 : S) (σ2 : State Unit) : Prop :=
  ∃ Q1 R1 stack', SchedSRA st { Z with Q := Q1, R := R1 } m κ s2 σ2 ∧
    EpStateRel Z.T E R Bf (L.mem s2) σ2 ∧
    ReplyStackRelA (L.mem s2) R Z.C σ2 (scNameA m) stack' ∧ ReplyIsolatedA (L.mem s2) Z.C stack' r ∧
    RemKeepA σ σ2 ∧ StateRelA Z.th (L.mem s2) σ2 ∧ SlotsValidA Z.th (L.mem s2) ∧
    BufCover st Z.T Bf s2 σ2 ∧ BufNativeA Z.T (L.mem s2) ∧
    (∃ y2, σ2.kheap (specPtr t) = some (.tcb y2) ∧ y2.tcbState = .inactive) ∧
    WritesIn st s s2 (ReplyFootW (st := st) Z m σ s E R Bf) ∧ SSzA σ σ2

private theorem reachedLA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The removal, then the refill test from the reached state.** -/
theorem replyRemoveThenUnblockA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s)) :
    ipc.reply_remove st ar s a r t ⦃ out => ∃ σ1,
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧ out.2 = a ∧
      replyUnblockProgramA st out.1 t ⦃ s2 => ∃ σ2,
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ⦄ ⦄ := by
  have hcls : ¬ inClassRSc xt.tcbState xt.tcbFault := by
    rw [hst]
    simp [inClassRSc, runnable]
  have hTcb : ∀ u ∈ Z.T, ∃ x0, σ.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := HE.tcb u hu
    exact ⟨x, hx⟩
  refine WP.spec_mono (reachedLA (WP.spec_and
    (reply_remove_relBorA a H P PE HE HS hr ht cov hkt hkr hb (Or.inl hst) hq hsc0 hlocal hcls)
    (reply_remove_footBorA a H P PE HE HS hr ht hkt hkr hb (Or.inl hst) hq cov hsc0 hlocal hcls))) ?_
  rintro ⟨s1, a1⟩ ⟨hreach, ⟨ha, σ1, stack', hu1, ⟨Q1, R1, H1⟩, E1, S1, iso1⟩, w1, σ1', hu1', keep1⟩
  have e1 : σ1' = σ1 := det_outA hu1' hu1
  subst e1
  have X1 := replyXferFactsA H.toSchedSRN PE P hoff w1 keep1 (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot H.toSchedSRN PE P w1) hSt hV hC hNative hTcb
  obtain ⟨hon, hrq⟩ := unb s1 σ1' Q1 R1 H1 keep1
  obtain ⟨x1, hk1, -⟩ := E1.tcb t ht
  obtain ⟨yi, hyi, hyst⟩ := replyRemove_inactiveA hu1
  refine ⟨σ1', hu1, ha, ?_⟩
  refine WP.spec_mono (reachedLA (replyUnblockFrameA H1 P PE E1 S1 ht hr iso1 hk1 hon hrq)) ?_
  rintro s2 ⟨hreach2, σ2, hu2, H2, E2, S2', iso2, F, -, hmem, -⟩
  have keep2 : RemKeepA σ1' σ2 := RemKeepA.of_skeep F.keep hmem
  have w2 : WritesIn st s1 s2 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ1' s1 E R Bf) :=
    F.wr.mono fun b hb => Or.inr (Or.inl hb)
  have hTcb1 : ∀ u ∈ Z.T, ∃ x0, σ1'.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := E1.tcb u hu
    exact ⟨x, hx⟩
  have X2 := replyXferFactsA (Z := { Z with Q := Q1, R := R1 }) H1.toSchedSRN PE P hoff w2 keep2
    (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot H1.toSchedSRN PE P w2) X1.1 X1.2.1 X1.2.2.1 X1.2.2.2 hTcb1
  obtain ⟨y2, hy2, o2, ey2⟩ := F.keep.tcb _ _ hyi
  have hz1 : SSzA σ σ1' := (SPresInst.pres (m := replyRemove (Z := Unit) (specPtr t) (specPtr r))) σ ((), σ1')
    (by rw [hu1]; exact Set.mem_singleton _) |>.2.1
  refine ⟨σ2, hu2, Q1, R1, stack', H2, E2, S2', iso2, keep1.trans keep2, X2.1, X2.2.1, X2.2.2.1,
    X2.2.2.2, ⟨y2, hy2, ?_⟩, ReplyFootW.trans rfl rfl w1 hz1 w2, hz1.trans F.sz⟩
  rw [ey2]
  exact hyst

/-- **Recipe steps 1–2: the normal Reply body from the joint state** (module docstring). -/
theorem replyNormalJointA {s2 : S} {a : A} {σ2 : State Unit} {sender t : U64} {grant : Bool}
    (H2 : SchedSRA st Z m κ s2 σ2) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (E2 : EpStateRel Z.T E R Bf (L.mem s2) σ2)
    (hSt : StateRelA Z.th (L.mem s2) σ2) (hV : SlotsValidA Z.th (L.mem s2))
    (hC : BufCover st Z.T Bf s2 σ2) (hNative : BufNativeA Z.T (L.mem s2))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hs : sender ∈ Z.T) (ht : t ∈ Z.T) (hne : sender ≠ t)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hy2 : y2.tcbState = .inactive)
    (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hu : ∀ rp, ipcBufOfA true y2 = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ2) :
    replyBodyProgramA st ar s2 a sender t fl4_abi.consts.fault.NullFault grant ⦃ r => ∃ σ4,
      ((), σ4) ∈ ((fl4DoIpcTransfer (Z := Unit) (specPtr sender) none 0 grant (specPtr t) >>= fun _ =>
        setThreadState (specPtr t) .running) σ2).1 ∧ r.2 = a ∧
      ∃ Q R' x, SchedSRB st { Z with Q := Q, R := R' } m κ r.1 σ4 (specPtr t) ∧
        StEqA Z.T (L.mem r.1) σ4 ∧ σ4.kheap (specPtr t) = some (.tcb x) ∧
        x.tcbState = .running ∧ x.tcbFault = y2.tcbFault ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        WritesIn st s2 r.1 (ReplyW (st := st) N E R Bf Z m σ2 s2) ∧ SSzA σ2 σ4 ⦄ := by
  refine replyNormalBody_refinesA (st := st) (ar := ar) (s := s2) (a := a) (σ := σ2) (sender := sender)
    (t := t) (grant := grant) (M := fun s1 σ1 =>
      XferPostA (st := st) (L := L) Z.T E R Bf (IpcSchedRelA st Z m κ) s2 σ2 t y2 s1 σ1)
    (R := fun s4 a4 σ4 => a4 = a ∧
      ∃ Q R' x, SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧
        StEqA Z.T (L.mem s4) σ4 ∧ σ4.kheap (specPtr t) = some (.tcb x) ∧
        x.tcbState = .running ∧ x.tcbFault = y2.tcbFault ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        WritesIn st s2 s4 (ReplyW (st := st) N E R Bf Z m σ2 s2) ∧ SSzA σ2 σ4) hks hky hfs ?_ ?_
  · refine WP.spec_mono (do_ipc_transfer_anyA (ar := ar) (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P)
      PE H2.place s2 a σ2 E2 ⟨Z.Q, Z.R, H2⟩ hSt hV hC hNative hs ht hne ((H2.thT sender).2 hs)
      ((H2.thT t).2 ht) hks hky hu hoff 0#u64 0#u64 grant (Or.inl ⟨hfs, hcaps⟩) none) ?_
    rintro s1 ⟨σ1, he, hpost⟩
    have hm : ((), σ1) ∈
        (doIpcTransfer (Z := Unit) (specPtr sender) none (0#u64 : U64).bv grant (specPtr t) σ2).1 := by
      rw [he]
      exact Set.mem_singleton _
    exact ⟨σ1, hm, hpost⟩
  · rintro s3 σ3 ⟨E3, ⟨Q3, R3, H3⟩, -, w3, es3, -, x3, hx3, ex3⟩
    have hst3 : StEqA Z.T (L.mem s3) σ3 := fun u hu x hx => (E3.at_tcb hu hx).st
    have hx3s : x3.tcbState = .inactive := (congrArg Tcb.tcbState ex3).trans hy2
    have hnq := H3.notQueued hx3 (by rw [hx3s]; rfl)
    refine WP.spec_mono (set_thread_state_exAnyA H3 hst3 ht hx3 (ts := .running) rfl
      (v := sched.TS_RUNNING) (by unfold sched.TS_RUNNING; rfl)) ?_
    rintro s4 ⟨σ4, he4, hk4, HB, hst4, ws⟩
    have e4 : σ4 = stsActA (updKSc σ3 (specPtr t) (.tcb { x3 with tcbState := .running })) (specPtr t) :=
      det_outA he4 (setThreadState_stsActExA hx3 _)
    have hq4 : σ4.readyQueues = σ3.readyQueues ∧ σ4.releaseQueue = σ3.releaseQueue := by
      rw [e4]
      unfold stsActA
      split <;> exact ⟨rfl, rfl⟩
    have hz23 : SSzA σ2 σ3 := ssz_of_epStep es3
    have hz34 : SSzA σ3 σ4 := by
      intro p y n h
      have hkh : σ4.kheap = Function.update σ3.kheap (specPtr t) (some (.tcb { x3 with tcbState := .running })) := by
        rw [e4]
        unfold stsActA
        split <;> rfl
      rw [hkh] at h
      by_cases e : p = specPtr t
      · subst e; rw [Function.update_self] at h; cases h
      · rw [Function.update_of_ne e] at h; exact ⟨y, h⟩
    have w3' : WritesIn st s2 s3 (ReplyW (st := st) N E R Bf Z m σ2 s2) :=
      w3.mono fun b hb => replyNormalW_wA PE H2.toSchedSRN ht (Or.inl hb)
    have ws' : WritesIn st s3 s4 (ReplyW (st := st) N E R Bf Z m σ3 s3) :=
      ws.mono fun b hb => ReplyW.zc (Z := Z) (Z' := { Z with Q := Q3, R := R3 }) rfl rfl
        (replyNormalW_wA (Z := { Z with Q := Q3, R := R3 }) PE H3.toSchedSRN ht (Or.inr hb))
    refine ⟨σ4, by rw [he4]; exact Set.mem_singleton _, rfl, Q3, R3, { x3 with tcbState := .running },
      HB, hst4, by rw [hk4, updKSc_kheap, Function.update_self], rfl,
      (by have h := congrArg Tcb.tcbFault ex3; exact h), fun d p => by rw [hq4.1]; exact hnq.1 d p, by rw [hq4.2]; exact hnq.2,
      ReplyW.trans w3' hz23 ws', hz23.trans hz34⟩

end Store

/-- What the SC tail needs at its start: the woken receiver's relation, its state words, its
TCB runnable or outside `inClassR`, in no spec queue, and the original fault tag. -/
def ReplyTailReadyA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (t : U64) (s3 : S) (σ3 : State Unit) (ft : U64) (fault : Option Fault) : Prop :=
  ∃ Q R' x, SchedSRB st { Z with Q := Q, R := R' } m κ s3 σ3 (specPtr t) ∧ StEqA Z.T (L.mem s3) σ3 ∧
    σ3.kheap (specPtr t) = some (.tcb x) ∧
    (runnable x.tcbState = true ∨ ¬ inClassRSc x.tcbState x.tcbFault) ∧
    (∀ d p, specPtr t ∉ σ3.readyQueues d p) ∧ specPtr t ∉ σ3.releaseQueue ∧
    (ft != fl4_abi.consts.fault.Timeout) = !fault.elim false isTimeoutFault

section Store2
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **Recipe step 3: the SC tail from `ReplyTailReadyA`.** [S] `tailS`: the receiver and its SC
on the current core (`hon` / `hcpu`); caller: its SC active, the actual timeout-handler test.
The FL4 timeout send is the caller's continuation (`timeout`, from `SchedSRB`). -/
theorem replyTailJointA {s3 : S} {a3 : A} {σ3 : State Unit} {t ft : U64} {fault : Option Fault}
    (ht : t ∈ Z.T) (hmb : Fl4MinBudgetAgreeA ar a3)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler))
    {RT : S → A → State Unit → Prop}
    (timeout : ∀ (s4 : S) (a4 : A) (σ4 : State Unit) Q4 R4 (x : Tcb) (sc : U64) (y : SchedContext)
      (n : Nat) (badge : U64),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
      σ4.kheap (scNameA m sc) = some (.schedContext y n) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true →
      faults.handle_timeout st ar s4 a4 t (.Timeout badge) ⦃ r =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧
          RT r.1 r.2 σ' ∧ WritesIn st s4 r.1 (ReplyW (st := st) N E R Bf Z m σ4 s4) ∧ SSzA σ4 σ' ⦄)
    (T : ReplyTailReadyA st Z m κ t s3 σ3 ft fault) :
    replyTailProgramA st ar s3 a3 t ft ⦃ out => ∃ σ4,
      ((), σ4) ∈ (replyTailSpecA (specPtr t) fault σ3).1 ∧
      (IpcSchedRelA st Z m κ out.1 σ4 ∨ RT out.1 out.2 σ4) ∧
      WritesIn st s3 out.1 (ReplyW (st := st) N E R Bf Z m σ3 s3) ∧ SSzA σ3 σ4 ⦄ := by
  obtain ⟨Q, R', x, HB, hst, hkx, hcls, hnqs, hnrel, hf⟩ := T
  obtain ⟨hon, hcpu, hact, hv⟩ := tailS s3 σ3 Q R' x HB hkx
  exact replyTailExA (R := fun s a σ => (IpcSchedRelA st Z m κ s σ ∨ RT s a σ) ∧
      WritesIn st s3 s (ReplyW (st := st) N E R Bf Z m σ3 s3) ∧ SSzA σ3 σ)
    HB hst ht hon hmb fault hkx hcls hidle hact hv hf hcpu hnqs hnrel
    (fun H => ⟨Or.inl ⟨Q, R', H⟩, WritesIn.refl _ _, SSzA.refl _⟩)
    (fun _ _ Q' H' hk w => ⟨Or.inl ⟨Q', R', H'⟩, w.mono fun b hb => ReplyW.zc
      (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl
      (replySWrA_wA (Z := { Z with Q := Q, R := R' }) (N := N) (E := E) (R := R) (Bf := Bf) (m := m) hb),
      SSzA.of_kheap hk⟩)
    (fun _ _ R'' H' hk _ w => ⟨Or.inl ⟨Q, R'', H'⟩, w.mono fun b hb => ReplyW.zc
      (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl
      (replyPostponeW_wA (Z := { Z with Q := Q, R := R' }) (N := N) (E := E) (R := R) (Bf := Bf)
        HB.toSchedSRN ht hb), SSzA.of_kheap hk⟩)
    (fun sc y n badge h1 h2 h3 h4 h5 _ =>
      WP.spec_mono (timeout s3 a3 σ3 Q R' x sc y n badge HB hkx h1 h2 h3 h4 h5)
        fun _ ⟨σ', hm, hR, hw, hz⟩ => ⟨σ', hm, Or.inr hR, hw, hz⟩)

/-- **The live Reply joint producer** (recipe steps 1–5): `ipc.do_reply_transfer` at a live
reply whose receiver is `BlockedOnReply` refines FL4's `do_reply_transfer`, ending in the
scheduler relation or the caller's timeout-send relation.

[S] `hlocal`, `unb`, `tailS` (locality scopes); no `hirqR` / `hirqU` premise (R-hirq: `IrqSlotsKeepA.of_replyFoot`)
(`IrqSlotsKeepA`, ruled 17:49Z, discharged at the Stage-3 merge); [P] `hmb` (the platform's
minimum budget). Caller-selected: the fault arm `faultArm` (payload and Restart/Inactive leaves
through `replyFaultBody_refinesA`), the timeout send `timeout`; caller premises: `hu` (the
receiver's IPC buffer frames), `hfs` / `hcaps` (a fault-free sender without an extra-cap insert;
the insert is the named Stage-3 obligation `IpcExtraCapTransferA`), `hidle`. -/
theorem do_reply_transfer_jointA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sender r t : U64} {grant : Bool} (hr : r ∈ R) (hs : sender ∈ Z.T) (ht : t ∈ Z.T)
    (hne : sender ≠ t)
    {xt xs : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hks : σ.kheap (specPtr sender) = some (.tcb xs))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hfs : xs.tcbFault = none)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    (tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) →
      L.mem s4 (affA t) = L.cpu s4 ∧
      (L.mem s4 (scA t) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA t))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 t = ok (isEpCap x.tcbTimeoutHandler))
    {RT : S → A → State Unit → Prop}
    (timeout : ∀ (s4 : S) (a4 : A) (σ4 : State Unit) Q4 R4 (x : Tcb) (sc : U64) (y : SchedContext)
      (n : Nat) (badge : U64),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr t) →
      σ4.kheap (specPtr t) = some (.tcb x) → L.mem s4 (scA t) = sc → sc ≠ 0#u64 →
      σ4.kheap (scNameA m sc) = some (.schedContext y n) → badge.bv = y.scBadge →
      isEpCap x.tcbTimeoutHandler = true →
      faults.handle_timeout st ar s4 a4 t (.Timeout badge) ⦃ r =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧
          RT r.1 r.2 σ' ∧ WritesIn st s4 r.1 (ReplyW (st := st) N E R Bf Z m σ4 s4) ∧ SSzA σ4 σ' ⦄)
    (faultArm : ∀ (s2 : S) (a1 : A) (σ2 : State Unit) (y2 : Tcb) (ft : U64) (f : Fault),
      ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 → σ2.kheap (specPtr t) = some (.tcb y2) →
      ft = L.mem s2 (tFaultA t) → ft ≠ fl4_abi.consts.fault.NullFault → y2.tcbFault = some f →
      replyBodyProgramA st ar s2 a1 sender t ft grant ⦃ out => ∃ σ3,
        ((), σ3) ∈ (replyFaultBodyA (specPtr sender) (specPtr t) f σ2).1 ∧
        ReplyTailReadyA st Z m κ t out.1 σ3 ft (some f) ∧
        WritesIn st s2 out.1 (ReplyW (st := st) N E R Bf Z m σ2 s2) ∧ SSzA σ2 σ3 ⦄) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ4,
      ((), σ4) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧
      (IpcSchedRelA st Z m κ out.1 σ4 ∨ RT out.1 out.2 σ4) ∧
      WritesIn st s out.1 (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ4 ⦄ := by
  have hrt : xr.replyTcb = optRef (L.mem s (rTcbA r)) := by
    obtain ⟨x, hx, h⟩ := HE.reply r hr
    rw [hkr] at hx
    cases hx
    exact h
  obtain ⟨hw0, hwt⟩ := optRef_some (hrt.symm.trans hb)
  have hw : L.mem s (rTcbA r) = t := specPtr_inj hwt
  have htr : obj.Reply.tcb st r s = ok t :=
    (eq_of_spec_fd (obj.Reply.tcb.spec (st := st) s r)).trans (by rw [hw])
  have hn : t ≠ 0#u64 := hw ▸ hw0
  have hrel : TcbRelE R (L.mem s) t xt := by
    obtain ⟨x, hx, h⟩ := HE.tcb t ht
    rw [hkt] at hx
    cases hx
    exact h
  have hsw : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY := by
    apply UScalar.eq_of_val_eq
    rw [hrel.st, hst]
    unfold sched.TS_BLOCKED_ON_REPLY
    rfl
  have hsr : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY :=
    (eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)).trans (by rw [hsw])
  refine do_reply_transfer_liveA
    (M1 := fun s1 a1 σ1 => a1 = a ∧ replyUnblockProgramA st s1 t ⦃ s2 => ∃ σ2,
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
      ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ⦄)
    (M2 := fun s2 a1 σ2 => a1 = a ∧ ReplyMidA st Z m κ E R Bf s σ r t s2 σ2)
    (M3 := fun s3 _ σ3 ft fault => ReplyTailReadyA st Z m κ t s3 σ3 ft fault ∧
      WritesIn st s s3 (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ3)
    (R := fun s' a' σ' => (IpcSchedRelA st Z m κ s' σ' ∨ RT s' a' σ') ∧
      WritesIn st s s' (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ')
    hkr hb hkt hst htr hn hsr ?_ ?_ ?_ ?_
  · refine WP.spec_mono (replyRemoveThenUnblockA a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal
      unb hoff hSt hV hC hNative) ?_
    rintro out ⟨σ1, h1, ha, hU⟩
    exact ⟨σ1, h1, ha, hU⟩
  · rintro s1 a1 σ1 ⟨ha, hU⟩
    refine WP.spec_mono hU ?_
    rintro s2 ⟨σ2, h2, hM⟩
    exact ⟨σ2, h2, ha, hM⟩
  · rintro s2 a1 σ2 ft ⟨-, hM⟩ hft
    obtain ⟨Q1, R1, stack', H2, E2, S2, iso2, keep, hSt2, hV2, hC2, hN2, ⟨y2, hy2, hy2s⟩, wm, szm⟩ := id hM
    have wm' : WritesIn st s s2 (ReplyW (st := st) N E R Bf Z m σ s) :=
      wm.mono fun b hb => replyFootW_wA PE hb
    have hrel2 : TcbRelE R (L.mem s2) t y2 := by
      obtain ⟨x, hx, h⟩ := E2.tcb t ht
      rw [hy2] at hx
      cases hx
      exact h
    by_cases h0 : ft = fl4_abi.consts.fault.NullFault
    · have hf0 : y2.tcbFault = none := hrel2.fault0.1 (by rw [← hft, h0]; unfold fl4_abi.consts.fault.NullFault; rfl)
      obtain ⟨ys, st1, sc1, hys, eys⟩ := keep.2.2 _ xs hks
      obtain ⟨yt, st2, sc2, hyt, eyt⟩ := keep.2.2 _ xt hkt
      have e2 : yt = y2 := by
        rw [hy2] at hyt
        exact (KernelObject.tcb.inj (Option.some.inj hyt)).symm
      subst e2
      subst eys
      have hu2 : ∀ rp, ipcBufOfA true yt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ2 := by
        intro rp hrp k hk
        rw [eyt] at hrp
        have hin := hu rp hrp k hk
        unfold inUserFrame at hin ⊢
        obtain ⟨sz, hsz⟩ := hin
        exact ⟨sz, keep.2.1 _ _ hsz (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩
      subst h0
      refine WP.spec_mono (replyNormalJointA (Z := { Z with Q := Q1, R := R1 }) H2 P PE E2 hSt2 hV2 hC2 hN2
        hoff hs ht hne hys hy2 hy2s hfs hcaps hu2) ?_
      rintro out ⟨σ4, hm, -, Q, R', x, HB, hst4, hk4, hx4, -, hnqs, hnrel, wn, szn⟩
      refine ⟨σ4, yt, hy2, Or.inl ⟨hf0, hm⟩, ⟨Q, R', x, HB, hst4, hk4,
        Or.inl (by rw [hx4]; rfl), hnqs, hnrel, ?_⟩,
        ReplyW.transZ (Z' := { Z with Q := Q1, R := R1 }) rfl rfl wm' szm wn, szm.trans szn⟩
      rw [hf0]
      unfold fl4_abi.consts.fault.NullFault fl4_abi.consts.fault.Timeout
      decide
    · obtain ⟨f, hf⟩ : ∃ f, y2.tcbFault = some f := by
        cases e : y2.tcbFault with
        | none => exact absurd (by rw [hft, hrel2.fault0.2 e]; unfold fl4_abi.consts.fault.NullFault; rfl) h0
        | some f => exact ⟨f, rfl⟩
      refine WP.spec_mono (faultArm s2 a1 σ2 y2 ft f hM hy2 hft h0 hf) ?_
      rintro out ⟨σ3, hm, hT, wf, zf⟩
      exact ⟨σ3, y2, hy2, Or.inr ⟨f, hf, hm⟩, by rw [hf]; exact ⟨hT, ReplyW.trans wm' szm wf, szm.trans zf⟩⟩
  · rintro s3 a2 σ3 ft fault ⟨hT, wT, zT⟩
    refine WP.spec_mono (replyTailJointA ht (hmb a2) hidle tailS timeout hT) ?_
    rintro out ⟨σ4, hm, hR, wt, zt⟩
    exact ⟨σ4, hm, hR, ReplyW.trans wT zT wt, zT.trans zt⟩

end Store2

end
end Fl4ProofsA64.P3.Endp
