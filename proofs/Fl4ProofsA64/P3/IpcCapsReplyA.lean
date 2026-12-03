/-
P3 (aarch64, Stage-3 `hcaps` drop, ruling (b), contract §13.4): **the live Reply joint without `hcaps`**.
`ReplyLiveJointA.do_reply_transfer_jointA` takes `hcaps` (no extra-cap insert); `do_ipc_transfer_capsA` lives
downstream of it (`IpcXferCapsDoA → IpcXferOrthA → ReplyLiveJointA`), so the general joint is this new module.
No existing statement changed.

* **`XcReplyFootA`**: the footprint of a Reply joint with a cap transfer (joint words `ReplyW` up to the cap loop, the
  joint relation `JAtZAX` at a new CDT ghost right after `transfer_caps`, then `ReplyW` from there; SC sizes kept on
  both segments), with `.pre` / `.ext` (prefix / suffix segments).
* **`replyNormalCapsA`**: recipe steps 1–2 (`replyNormalJointA`) with `do_ipc_transfer_capsA`.
* **`do_reply_transfer_fullA`**: `do_reply_transfer_jointA` without `hcaps`: the normal arm splits on the extra caps
  (`replyNormalJointA` or `replyNormalCapsA`); the post's footprint is `ReplyW` from the entry state or
  `XcReplyFootA`.

Case hypotheses (no named premise): those of `do_reply_transfer_jointA` without `hcaps`, and those of
`do_ipc_transfer_capsA` (endpoint `0`, no endpoint object) stated at the entry state: `hJ` over every
joint-footprint successor with the SC sizes kept, `hRd` over states with the entry's `ksb`.
-/
import Fl4ProofsA64.P3.IpcCapsSendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {Hh : Heap} {OS : Set U64}
variable {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

variable (st AR Z OS N E R Bf m) in
/-- **The footprint of a Reply joint with a cap transfer** from `(s, σ)` to `(s', σ')` (module docstring). -/
def XcReplyFootA (s : S) (a : A) (σ : State Unit) (s' : S) (σ' : State Unit) : Prop :=
  ∃ sa σa sb σb G', WritesIn st s sa (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σa ∧
    JAtZAX (L := L) AR { Z with G := G' } sb a σb m ∧ TreeA st OS G'.chains G'.par sb ∧
    (∀ n, SInvXA σa m n → SInvXA σb m n) ∧ WritesIn st sb s' (ReplyW (st := st) N E R Bf Z m σb sb) ∧
    SSzA σb σ'

/-- A joint segment before. -/
theorem XcReplyFootA.pre {s0 s s' : S} {a : A} {σ0 σ σ' : State Unit}
    (h : XcReplyFootA st AR Z OS m N E R Bf s a σ s' σ')
    (w : WritesIn st s0 s (ReplyW (st := st) N E R Bf Z m σ0 s0)) (z : SSzA σ0 σ) :
    XcReplyFootA st AR Z OS m N E R Bf s0 a σ0 s' σ' := by
  obtain ⟨sa, σa, sb, σb, G', w1, z1, J, T, SI, w2, z2⟩ := h
  exact ⟨sa, σa, sb, σb, G', ReplyW.trans w z w1, z.trans z1, J, T, SI, w2, z2⟩

/-- A joint segment after. -/
theorem XcReplyFootA.ext {s s1 s2 : S} {a : A} {σ σ1 σ2 : State Unit}
    (h : XcReplyFootA st AR Z OS m N E R Bf s a σ s1 σ1)
    (w : WritesIn st s1 s2 (ReplyW (st := st) N E R Bf Z m σ1 s1)) (z : SSzA σ1 σ2) :
    XcReplyFootA st AR Z OS m N E R Bf s a σ s2 σ2 := by
  obtain ⟨sa, σa, sb, σb, G', w1, z1, J, T, SI, w2, z2⟩ := h
  exact ⟨sa, σa, sb, σb, G', w1, z1, J, T, SI, ReplyW.trans w2 z2 w, z2.trans z⟩

/-- **Recipe steps 1–2 with an extra-cap transfer** (module docstring). -/
theorem replyNormalCapsA {s2 : S} {a : A} {σ2 : State Unit} {sender t : U64} {grant : Bool}
    (hS2 : IpcSchedRelA st Z m κ s2 σ2) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (E2 : EpStateRel Z.T E R Bf (L.mem s2) σ2)
    (hSt : StateRelA Z.th (L.mem s2) σ2) (hV : SlotsValidA Z.th (L.mem s2))
    (hC : BufCover st Z.T Bf s2 σ2) (hNative : BufNativeA Z.T (L.mem s2))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hs : sender ∈ Z.T) (ht : t ∈ Z.T) (hne : sender ≠ t)
    {xs y2 : Tcb} (hks : σ2.kheap (specPtr sender) = some (.tcb xs))
    (hky : σ2.kheap (specPtr t) = some (.tcb y2)) (hy2 : y2.tcbState = .inactive)
    (hfs : xs.tcbFault = none)
    (hu : ∀ rp, ipcBufOfA true y2 = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ2)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s2 s1 (EWrite Z.T E R Bf) → EpStep σ2 σ1 →
      InsBaseA (L := L) AR Z Hh OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA 0#u64 (capA st s1 x) ↔ SUnwA none c))
    (hE : ∀ x, W7.CapW Hh.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s2 → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW Hh.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    replyBodyProgramA st ar s2 a sender t fl4_abi.consts.fault.NullFault grant ⦃ r => ∃ σ4,
      ((), σ4) ∈ ((fl4DoIpcTransfer (Z := Unit) (specPtr sender) none 0 grant (specPtr t) >>= fun _ =>
        setThreadState (specPtr t) .running) σ2).1 ∧ r.2 = a ∧
      ∃ Q R' x, SchedSRB st { Z with Q := Q, R := R' } m κ r.1 σ4 (specPtr t) ∧
        StEqA Z.T (L.mem r.1) σ4 ∧ σ4.kheap (specPtr t) = some (.tcb x) ∧
        x.tcbState = .running ∧ x.tcbFault = y2.tcbFault ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        XcReplyFootA st AR Z OS m N E R Bf s2 a σ2 r.1 σ4 ⦄ := by
  obtain ⟨Q1, R1, H2⟩ := hS2
  refine replyNormalBody_refinesA (st := st) (ar := ar) (s := s2) (a := a) (σ := σ2) (sender := sender)
    (t := t) (grant := grant) (M := fun s1 σ1 => EpStateRel Z.T E R Bf (L.mem s1) σ1 ∧
      IpcSchedRelA st Z m κ s1 σ1 ∧
      (∃ sa σa sb σb G', WritesIn st s2 sa (EWrite Z.T E R Bf) ∧ EpStep σ2 σa ∧
        JAtZAX (L := L) AR { Z with G := G' } sb a σb m ∧ TreeA st OS G'.chains G'.par sb ∧
        (∀ n, SInvXA σa m n → SInvXA σb m n) ∧ WritesIn st sb s1 (EWrite Z.T E R Bf) ∧ EpStep σb σ1) ∧
      ∃ x', σ1.kheap (specPtr t) = some (.tcb x') ∧ tcbNcA x' = tcbNcA { y2 with tcbArch := x'.tcbArch })
    (R := fun s4 a4 σ4 => a4 = a ∧
      ∃ Q R' x, SchedSRB st { Z with Q := Q, R := R' } m κ s4 σ4 (specPtr t) ∧
        StEqA Z.T (L.mem s4) σ4 ∧ σ4.kheap (specPtr t) = some (.tcb x) ∧
        x.tcbState = .running ∧ x.tcbFault = y2.tcbFault ∧
        (∀ d p, specPtr t ∉ σ4.readyQueues d p) ∧ specPtr t ∉ σ4.releaseQueue ∧
        XcReplyFootA st AR Z OS m N E R Bf s2 a σ2 s4 σ4) hks hky hfs ?_ ?_
  · refine WP.spec_mono (do_ipc_transfer_capsA (ar := ar) (AR := AR) (H := Hh) (OS := OS) (a := a) P PE H2.place
      E2 ⟨Q1, R1, H2⟩ hSt hV hC hNative hs ht hne ((H2.thT sender).2 hs) ((H2.thT t).2 ht) hks hky hfs hu hoff
      0#u64 0#u64 grant hsub hJ hep hE hRd) ?_
    rintro s1 ⟨σ1, hm, hR1, hS1, hX, -, -, x', hk', hx'⟩
    exact ⟨σ1, hm, hR1, hS1, hX, x', hk', hx'⟩
  · rintro s3 σ3 ⟨E3, ⟨Q3, R3, H3⟩, ⟨sa, σa, sb, σb, G', hWa, hEa, J, Tr, SI, hWb, hEb⟩, x3, hx3, ex3⟩
    have hst3 : StEqA Z.T (L.mem s3) σ3 := fun u hu x hx => (E3.at_tcb hu hx).st
    have hx3s : x3.tcbState = .inactive := by
      have h := congrArg Tcb.tcbState ex3; exact h.trans hy2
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
    have hza : SSzA σ2 σa := ssz_of_epStep hEa
    have hzb : SSzA σb σ3 := ssz_of_epStep hEb
    have wa' : WritesIn st s2 sa (ReplyW (st := st) N E R Bf Z m σ2 s2) :=
      hWa.mono fun _ hb => ewrite_stepNA_buf PE.tcb hb
    have wb' : WritesIn st sb s3 (ReplyW (st := st) N E R Bf Z m σb sb) :=
      hWb.mono fun _ hb => ewrite_stepNA_buf PE.tcb hb
    have ws' : WritesIn st s3 s4 (ReplyW (st := st) N E R Bf Z m σ3 s3) :=
      ws.mono fun b hb => ReplyW.zc (Z := Z) (Z' := { Z with Q := Q3, R := R3 }) rfl rfl
        (replyNormalW_wA (Z := { Z with Q := Q3, R := R3 }) PE H3.toSchedSRN ht (Or.inr hb))
    refine ⟨σ4, by rw [he4]; exact Set.mem_singleton _, rfl, Q3, R3, { x3 with tcbState := .running },
      HB, hst4, by rw [hk4, updKSc_kheap, Function.update_self], rfl,
      (by have h := congrArg Tcb.tcbFault ex3; exact h), fun d p => by rw [hq4.1]; exact hnq.1 d p,
      by rw [hq4.2]; exact hnq.2,
      ⟨sa, σa, sb, σb, G', wa', hza, J, Tr, SI, ReplyW.trans wb' hzb ws', hzb.trans hz34⟩⟩

/-- **The live Reply joint without `hcaps`** (module docstring; hypotheses as `do_reply_transfer_jointA`, plus the
transfer's cap-insert case hypotheses at the entry state). -/
theorem do_reply_transfer_fullA {s : S} {a : A} {σ : State Unit} {stack : U64 → List U64}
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
        WritesIn st s2 out.1 (ReplyW (st := st) N E R Bf Z m σ2 s2) ∧ SSzA σ2 σ3 ⦄)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (ReplyW (st := st) N E R Bf Z m σ s) → SSzA σ σ1 →
      InsBaseA (L := L) AR Z Hh OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA 0#u64 (capA st s1 x) ↔ SUnwA none c))
    (hE : ∀ x, W7.CapW Hh.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW Hh.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ4,
      ((), σ4) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧
      (IpcSchedRelA st Z m κ out.1 σ4 ∨ RT out.1 out.2 σ4) ∧
      ((WritesIn st s out.1 (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ4) ∨
        XcReplyFootA st AR Z OS m N E R Bf s a σ out.1 σ4) ⦄ := by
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
      ((WritesIn st s s3 (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ3) ∨
        XcReplyFootA st AR Z OS m N E R Bf s a σ s3 σ3))
    (R := fun s' a' σ' => (IpcSchedRelA st Z m κ s' σ' ∨ RT s' a' σ') ∧
      ((WritesIn st s s' (ReplyW (st := st) N E R Bf Z m σ s) ∧ SSzA σ σ') ∨
        XcReplyFootA st AR Z OS m N E R Bf s a σ s' σ'))
    hkr hb hkt hst htr hn hsr ?_ ?_ ?_ ?_
  · refine WP.spec_mono (replyRemoveThenUnblockA a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal
      unb hoff hSt hV hC hNative) ?_
    rintro out ⟨σ1, h1, ha, hU⟩
    exact ⟨σ1, h1, ha, hU⟩
  · rintro s1 a1 σ1 ⟨ha, hU⟩
    refine WP.spec_mono hU ?_
    rintro s2 ⟨σ2, h2, hM⟩
    exact ⟨σ2, h2, ha, hM⟩
  · rintro s2 a1 σ2 ft ⟨ha1, hM⟩ hft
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
      have hto : (fl4_abi.consts.fault.NullFault != fl4_abi.consts.fault.Timeout) =
          !(none : Option Fault).elim false isTimeoutFault := by
        unfold fl4_abi.consts.fault.NullFault fl4_abi.consts.fault.Timeout
        decide
      by_cases hc : grant = false ∨ ipcBufOfA false xs = none ∨
          unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0
      · refine WP.spec_mono (replyNormalJointA (Z := { Z with Q := Q1, R := R1 }) H2 P PE E2 hSt2 hV2 hC2 hN2
          hoff hs ht hne hys hy2 hy2s hfs hc hu2) ?_
        rintro out ⟨σ4, hm, -, Q, R', x, HB, hst4, hk4, hx4, -, hnqs, hnrel, wn, szn⟩
        refine ⟨σ4, yt, hy2, Or.inl ⟨hf0, hm⟩, ⟨Q, R', x, HB, hst4, hk4,
          Or.inl (by rw [hx4]; rfl), hnqs, hnrel, by rw [hf0]; exact hto⟩,
          Or.inl ⟨ReplyW.transZ (Z' := { Z with Q := Q1, R := R1 }) rfl rfl wm' szm wn, szm.trans szn⟩⟩
      · subst ha1
        have hks1 : L.ksb s2 = L.ksb s := wm.1
        refine WP.spec_mono (replyNormalCapsA (AR := AR) (Hh := Hh) (OS := OS) ⟨Q1, R1, H2⟩ P PE E2 hSt2 hV2 hC2
          hN2 hoff hs ht hne hys hy2 hy2s hfs hu2 hsub
          (fun s1 σ1 hR1 hS1 hW1 hE1 => hJ s1 σ1 hR1 hS1
            (ReplyW.trans wm' szm (hW1.mono fun _ hb => ewrite_stepNA_buf PE.tcb hb))
            (szm.trans (ssz_of_epStep hE1)))
          hep hE (fun s1 σ1 h hS => hRd s1 σ1 (h.trans hks1) hS)) ?_
        rintro out ⟨σ4, hm, -, Q, R', x, HB, hst4, hk4, hx4, -, hnqs, hnrel, hX⟩
        exact ⟨σ4, yt, hy2, Or.inl ⟨hf0, hm⟩, ⟨Q, R', x, HB, hst4, hk4,
          Or.inl (by rw [hx4]; rfl), hnqs, hnrel, by rw [hf0]; exact hto⟩, Or.inr (hX.pre wm' szm)⟩
    · obtain ⟨f, hf⟩ : ∃ f, y2.tcbFault = some f := by
        cases e : y2.tcbFault with
        | none => exact absurd (by rw [hft, hrel2.fault0.2 e]; unfold fl4_abi.consts.fault.NullFault; rfl) h0
        | some f => exact ⟨f, rfl⟩
      refine WP.spec_mono (faultArm s2 a1 σ2 y2 ft f hM hy2 hft h0 hf) ?_
      rintro out ⟨σ3, hm, hT, wf, zf⟩
      exact ⟨σ3, y2, hy2, Or.inr ⟨f, hf, hm⟩, by rw [hf]; exact ⟨hT, Or.inl ⟨ReplyW.trans wm' szm wf, szm.trans zf⟩⟩⟩
  · rintro s3 a2 σ3 ft fault ⟨hT, hW⟩
    refine WP.spec_mono (replyTailJointA ht (hmb a2) hidle tailS timeout hT) ?_
    rintro out ⟨σ4, hm, hR, wt, zt⟩
    refine ⟨σ4, hm, hR, ?_⟩
    rcases hW with ⟨wT, zT⟩ | hX
    · exact Or.inl ⟨ReplyW.trans wT zT wt, zT.trans zt⟩
    · exact Or.inr (hX.ext wt zt)

end Store

end

end Fl4ProofsA64.P3.Endp
