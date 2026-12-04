/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`receive_from_sender` from a waiting sender with a timeout fault and an SC,
pushing the reply** (`rv ≠ 0`, call with grant or grant-reply semantics of a faulted sender), the receiver holding its own
SC. `reply_push` is called with `can_donate = false` (the fault is a timeout), so nothing is donated.

* `SchedSRA.blockOutA`, `blockOnReplyOutA`, `pushPrefixRelOutA`: blocking a thread that is *outside* `inClassRSc` (the
  timeout-faulted sender, whose SC may be unreleased: no `RelIfBound`) on a reply.
* `replyPushNoDonProgramA`, **`reply_push_noDonFpA`**: `reply_push .. false` (the donation branch never runs), with the
  reply stacks kept and the write set `PushFpA`.
* `recvSendSelectedNoDonateA`: the program `recvSendAfterCheckA` selects for a timeout sender.
* **`receive_from_senderContTmoA`**: the dequeue and the timeout transfer (`update_consumed` writes the sender's SC) as a
  continuation lemma, passing on the narrow write set (`RecvFpA` or the scheduler words), the frame facts and the
  sender's SC with its reply list kept (from `doIpcTransfer_any_sikA`).
* **`receive_from_sender_pushTmoFpA`**: FL4's `receive_from_sender` runs the spec's `receive_ipc` `SendEP` arm (one outcome)
  and writes only `RecvPushFpA`; `ReplyStackRelA` is carried across the `update_consumed` write.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvTmoFpA
import Fl4ProofsA64.P3.Stage3RecvPushFpA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `SchedSRA.block` for a thread whose new state is outside `inClassRSc` (no `RelIfBound` needed). -/
theorem SchedSRA.blockOutA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ SReadA st Z m s σ a)
    (hS : SStepA σ σ') {p : ObjRef} (hnq : (∀ d q, p ∉ σ.readyQueues d q) ∧ p ∉ σ.releaseQueue)
    (hk : ∀ u x y, σ.kheap u = some (.tcb x) → σ'.kheap u = some (.tcb y) → u ≠ p →
      y.tcbState = x.tcbState ∧ (inClassRSc y.tcbState y.tcbFault → inClassRSc x.tcbState x.tcbFault))
    {y0 : Tcb} (hy0 : σ'.kheap p = some (.tcb y0)) (hc : ¬ inClassRSc y0.tcbState y0.tcbFault) :
    SchedSRA st Z m κ s' σ' := by
  have k : ∀ u, u ≠ p → (∃ x, σ.kheap u = some (.tcb x) ∧ runnable x.tcbState = true) →
      ∃ y, σ'.kheap u = some (.tcb y) ∧ runnable y.tcbState = true := by
    rintro u hu ⟨x, hx, hr⟩
    obtain ⟨y, hy, -⟩ := hS.tcb u x hx
    exact ⟨y, hy, by rw [(hk u x y hx hy hu).1]; exact hr⟩
  refine H.stableR hw hW hS ⟨fun d q u hu => ?_, fun u hu => ?_⟩ ?_
  · rw [hS.rq] at hu
    exact k u (fun e => hnq.1 d q (e ▸ hu)) (H.run.1 d q u hu)
  · rw [hS.rel] at hu
    exact k u (fun e => hnq.2 (e ▸ hu)) (H.run.2 u hu)
  · intro u y hy hcls
    obtain ⟨x, hx⟩ := hS.tcbBack u y hy
    by_cases e : u = p
    · subst e
      rw [hy0] at hy
      cases hy
      exact absurd hcls hc
    · exact (H.rd u x hx ((hk u x y hx hy e).2 hcls)).step hS hx

end

end

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- Block a thread that is outside `inClassRSc` on a reply (the scheduler relation stays). -/
theorem blockOnReplyOutA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {s : S} {σ : State Unit} (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) (r : U64) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr t)) :
    sched.set_blocked_on_reply st s t r ⦃ s' =>
      EpStateRel Z.T E R Bf (L.mem s')
        (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      IpcSchedRelA st Z m κ s'
        (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  obtain ⟨Q, R', H⟩ := hSR
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec (L := L) s t _) ?_
  rintro s1 rfl
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr (L := L) _ t r) ?_
  rintro s2 rfl
  obtain ⟨hAgree, hFields, hst, hrep, hW⟩ := blockOnReplyWrites (st := st) PE (s := s) (r := r) ht
  let y : Tcb := { x with tcbState := .blockedOnReply (specPtr r) }
  have hX : TcbRelE R (L.mem (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)) t y := by
    refine (hR.at_tcb ht hk).restateA (PE.tcb t ht) hFields rfl rfl rfl rfl hst ?_ ?_ ?_ ?_
    · intro e h
      cases h
    · intro e d h
      cases h
    · intro e r d h
      cases h
    · intro r' h
      cases h
      rw [hrep]
  have hRel := hR.upd_tcb PE ht y hAgree (Or.inl hEp) hX
  have hy : (updK σ (specPtr t) (.tcb y)).kheap (specPtr t) = some (.tcb y) := by
    rw [updK_kheap, Function.update_self]
  have hS : IpcSchedRelA st Z m κ (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)
      (updK σ (specPtr t) (.tcb y)) :=
    ⟨Q, R', H.blockOutA hW (fun _ h => endpWriteOffRead H.toSchedSRN P h)
      (endpSchedStep (EpStep.tcb hk y.tcbState x.tcbArch)) hQ
      (fun p x' y' h0 h1 hp => by
        rw [updK_kheap, Function.update_of_ne hp, h0] at h1
        cases h1
        exact ⟨rfl, id⟩) hy (by simp [y, inClassRSc, runnable])⟩
  refine WP.spec_mono (O.scheduleTcb _ _ _ hRel hS ht) ?_
  rintro s' ⟨hf, hnew⟩
  exact ⟨hRel.frame PE hf (KView.stsAct' _ _), hnew⟩

set_option maxHeartbeats 300000 in
/-- The prefix of `reply_push` (link, block) for a thread outside `inClassRSc`. -/
theorem pushPrefixRelOutA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    {s : S} {σ : State Unit} (H : IpcSchedRelA st Z m κ s σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) {f r : U64} (hf : f ∈ Z.T) (hr : r ∈ R)
    {xf : Tcb} {xr : Reply} (hkf : σ.kheap (specPtr f) = some (.tcb xf)) (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) :
    pushPrefixProgramA (st := st) s f r ⦃ out =>
      EpStateRel Z.T E R Bf (L.mem out) (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) ∧
      IpcSchedRelA st Z m κ out (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  let σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr f) })
  have hne : specPtr f ≠ specPtr r := by intro e; rw [e, hkr] at hkf; cases hkf
  have hf1 : σ1.kheap (specPtr f) = some (.tcb xf) := by simp [σ1, hne, hkf]
  have hEp1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue := by
    intro e he z hz
    by_cases h : specPtr e = specPtr r
    · simp [σ1, h] at hz
    · exact hEp e he z (by simpa [σ1, h] using hz)
  have hQ1 : NotQueued σ1 (specPtr f) := hQ
  unfold pushPrefixProgramA
  refine WP.spec_bind (linkReplyA O.to0 PE HE H hf hr hkr) ?_
  rintro s1 ⟨E1, H1⟩
  exact blockOnReplyOutA P PE E1 H1 hf r hf1 hEp1 hQ1

set_option maxHeartbeats 300000 in
def pushNoDonBranchA (s : S) (a : A) (sc d : U64) : Result (S × A) := do
  let b ← obj.Sc.is_null sc
  if b then ok (s, a)
  else
    let ds ← obj.Tcb.sc st d s
    if ds = 0#u64 then ok (s, a) else ok (s, a)

set_option maxHeartbeats 300000 in
theorem pushNoDonBranchEqA (s : S) (a : A) (sc d : U64) :
    pushNoDonBranchA (st := st) s a sc d = ok (s, a) := by
  unfold pushNoDonBranchA
  rw [eq_of_spec_fd (obj.Sc.is_null.spec sc), bind_ok]
  by_cases h0 : sc = 0#u64
  · rw [decide_eq_true h0]
    rfl
  · rw [decide_eq_false h0, if_neg Bool.false_ne_true, eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s d), bind_ok]
    split <;> rfl

set_option maxHeartbeats 300000 in
theorem replyPushNoDonProgramA (s : S) (a : A) (f d r sc : U64)
    (h : obj.Tcb.sc st f s = ok sc) :
    ipc.reply_push st ar s a f d r false =
      (pushPrefixProgramA (st := st) s f r >>= fun s' => pushNoDonBranchA (st := st) s' a sc d) := by
  unfold ipc.reply_push
  rw [h, bind_ok]
  simp only [pushPrefixProgramA, pushNoDonBranchA, Std.bind_tc_eq, Std.bind_assoc, Bool.false_eq_true, ↓reduceIte,
    ite_self]

set_option maxHeartbeats 400000 in
/-- **`reply_push` without donation** (`can_donate = false`) of a thread outside `inClassRSc` to the receiver `d`: the
reply stacks are unchanged, the write set is `PushFpA`. -/
theorem reply_push_noDonFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r f d : U64} (hr : r ∈ R) (hf : f ∈ Z.T) (hfd : f ≠ d) {xd : Tcb}
    (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) :
    ipc.reply_push st ar s a f d r false ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (PushFpA st Z m R σ s f) ⦄ := by
  obtain ⟨xf, hkf, -⟩ := H.sch.tcb f hf
  obtain ⟨xr, hkr, -⟩ := HE.reply r hr
  have hSCRead : obj.Tcb.sc st f s = ok (L.mem s (scA f)) :=
    eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f)
  have hn : specPtr f ≠ specPtr r := by intro e; rw [e, hkr] at hkf; cases hkf
  have hf1 : (updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr f) })).kheap (specPtr f) =
      some (.tcb xf) := by
    rw [updK_kheap, Function.update_of_ne hn]
    exact hkf
  have hSpec : replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) false σ =
      ({((), pushBlockedStateA σ (specPtr f) (specPtr r) xf xr)}, False) := by
    unfold replyPush
    rw [nd_bind_one (getTcbObjRef_eq _ hkf), nd_bind_one (getTcbObjRef_eq _ hkd),
      nd_bind_one (setReplyTcb_eq _ hkr), nd_bind_one (setThreadState_eq _ hf1)]
    simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure, pushBlockedStateA]
  rw [replyPushNoDonProgramA (ar := ar) s a f d r _ hSCRead]
  have hPrefix := WP.spec_and (pushPrefixRelOutA P PE ⟨Z.Q, Z.R, H⟩ HE hf hr hkf hkr hEp hQ)
    (pushPrefixWrites H PE hf hr)
  obtain ⟨keep, linked, hf2, hd2, hQ2⟩ := pushBlockedHeapFactsA hkf hkd hkr hfd hQ
  refine WP.spec_bind hPrefix ?_
  rintro s2 ⟨⟨E2, S2⟩, w2⟩
  obtain ⟨-, links⟩ := pushPrefixVcpuAndLinks H P PE hf hr w2
  have HS2 : ReplyStackRelA (L.mem s2) R Z.C (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) (scNameA m) stack :=
    pushFrameAfterBlockA HS HE hkf hkr keep linked links
  rw [pushNoDonBranchEqA]
  refine (WP.spec_ok _).2 ⟨rfl, _, hSpec, S2, E2, HS2, ?_⟩
  refine w2.mono fun b h => ?_
  rcases h with h | h | h | h
  · exact Or.inl ⟨r, hr, by rw [h, rTcbA_val], by rw [h, rTcbA_val]; omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [h]; exact H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])

/-- The program `recvSendAfterCheckA` selects for a sender with a timeout fault that pushes its reply: no donation. -/
theorem recvSendSelectedNoDonateA (s : S) (a : A) (t f r : U64) (dd : SenderPayload)
    (hr : r ≠ 0#u64) (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (hcf : dd.senderIsCall = true ∨ L.mem s (tFaultA f) ≠ fl4_abi.consts.fault.NullFault)
    (hft : L.mem s (tFaultA f) = fl4_abi.consts.fault.Timeout) :
    recvSendAfterCheckA (st := st) (ar := ar) s a t f r dd =
      ipc.reply_push st ar s a f t r false := by
  have hr' : (r != 0#u64) = true := bne_iff_ne.mpr hr
  have hnt : (L.mem s (tFaultA f) != fl4_abi.consts.fault.Timeout) = false := by
    rw [hft]; exact bne_self_eq_false _
  unfold recvSendAfterCheckA
  rw [eq_of_spec_fd (obj.Tcb.fault_type.spec (L := L) s f), bind_ok]
  by_cases hcall : dd.senderIsCall = true
  all_goals
    first
    | rw [if_pos hcall]
    | have hFault : (L.mem s (tFaultA f) != fl4_abi.consts.fault.NullFault) = true :=
        bne_iff_ne.mpr (hcf.resolve_left hcall)
      rw [if_neg hcall, if_pos hFault]
    by_cases h : dd.senderCanGrant = true
    · rw [if_pos h, if_pos hr', eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f), bind_ok]
      by_cases hsc : (L.mem s (scA f) != 0#u64) = true
      · rw [if_pos hsc, hnt, bind_ok]
      · rw [if_neg hsc, bind_ok]
    · rw [if_neg h, if_pos (hg.resolve_left h), if_pos hr', eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f), bind_ok]
      by_cases hsc : (L.mem s (scA f) != 0#u64) = true
      · rw [if_pos hsc, hnt, bind_ok]
      · rw [if_neg hsc, bind_ok]

end

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop} {NotIdle : U64 → Prop}

open Fl4SpecA64 in
set_option maxHeartbeats 1000000 in
/-- **`receive_from_sender` from a sender with a timeout fault and an SC, as a continuation lemma** (module
docstring). -/
theorem receive_from_senderContTmoA (hO : SchedOpsEA st T E R Bf SR)
    (hTO : TimeoutScOpA st ar T E R Bf SR NotIdle)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    {bd : Word} (hf : xs.tcbFault = some (.timeout bd))
    (hni : NotIdle sd) (hsc0 : L.mem s (scA sd) ≠ 0#u64)
    (hsc : xs.tcbSchedContext = some (specPtr (L.mem s (scA sd))))
    {y : SchedContext} {n : Nat} (hky : σ.kheap (specPtr (L.mem s (scA sd))) = some (.schedContext y n))
    (hscW : ∀ b : U64, (L.mem s (scA sd)).val ≤ b.val ∧
      b.val < (L.mem s (scA sd)).val + 2 ^ (n + minSchedContextBits) → Wr σ s b)
    (rv : U64) {Post : S × A → Prop}
    (hFinish : ∀ {s2 : S} {σ2 : State Unit} {dd : SenderPayload},
      sd ∈ T → t ≠ sd → specPtr sd ≠ specPtr e →
      xs.tcbState = .blockedOnSend (specPtr e) dd →
      EpStateRel T E R Bf (L.mem s2) σ2 → SR s2 σ2 →
      σ2.kheap (specPtr sd) = some (.tcb xs) →
      (∀ e' ∈ E, ∀ z, σ2.kheap (specPtr e') = some (.endpoint z) → specPtr sd ∉ z.epQueue) →
      (doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) dd.senderBadge dd.senderCanGrant (specPtr t)
        (updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd)))) =
        ({((), σ2)}, False)) →
      WritesIn st s s2 (fun b => RecvFpA st T Bf s e t b ∨ Wr σ s b) →
      SSzA σ σ2 → σ2.schedulerAction = σ.schedulerAction → σ2.idleThread = σ.idleThread →
      (∃ y', σ2.kheap (specPtr (L.mem s (scA sd))) = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies) →
      (∀ p, p ≠ specPtr t → p ≠ specPtr (L.mem s (scA sd)) → p ≠ specPtr e → σ2.kheap p = σ.kheap p) →
      (∃ x', σ2.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbSchedContext = xt.tcbSchedContext) →
      recvSendAfterTransferA (st := st) (ar := ar) s2 a t sd rv dd ⦃ Post ⦄) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ Post ⦄ := by
  obtain ⟨hst1, xs0, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : sd = sd' := specPtr_inj hd'
  subst hdd
  have hsT : sd ∈ T := hQ.mem sd (by simp)
  have hsa := hP.tcb sd hsT
  have hxs := hR.at_tcb hsT hks
  have hxt := hR.at_tcb ht hkt
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd (by simp)).1
  have hsb : L.mem s (tBlockA sd) = e := (hB sd (by simp)).2
  obtain ⟨e', dd, hstd⟩ := tsCode_four (hxs.st.symm.trans hs4)
  have he' : e' = specPtr e := by
    have := hxs.blk e' (by rw [hstd]; rfl); rw [hsb] at this; exact this.symm
  subst he'
  obtain ⟨hbadge, hflags⟩ := hxs.send _ _ hstd
  have hts : t ≠ sd := by intro h; subst h; exact hnb (hxt.st.symm.trans hs4)
  have hse : specPtr sd ≠ specPtr e := kheap_ne hks hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have hts' : specPtr t ≠ specPtr sd := fun h => hts (specPtr_inj h)
  have hsw : specPtr sd ≠ specPtr (L.mem s (scA sd)) := fun h => by rw [h, hky] at hks; cases hks
  have htw : specPtr t ≠ specPtr (L.mem s (scA sd)) := fun h => by rw [h, hky] at hkt; cases hkt
  have hwe : specPtr (L.mem s (scA sd)) ≠ specPtr e := fun h => by rw [h, hk] at hky; cases hky
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = sd := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  have hd : specPtr sd ∈ (Endpoint.sendEP (specPtr sd :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw hP s σ hR he hk hd)
    (ep_dequeue_full hP s he sd (sd :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  set σ1 := updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) with hσ1
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by rw [hσ1, updK_kheap, Function.update_of_ne hte, hkt]
  have hks1 : σ1.kheap (specPtr sd) = some (.tcb xs) := by rw [hσ1, updK_kheap, Function.update_of_ne hse, hks]
  have hky1 : σ1.kheap (specPtr (L.mem s (scA sd))) = some (.schedContext y n) := by
    rw [hσ1, updK_kheap, Function.update_of_ne hwe, hky]
  have hsc1 : L.mem s1 (scA sd) = L.mem s (scA sd) :=
    hW1.2.2 _ (field_aligned (hP.tcb sd hsT) (by simp) (by simp))
      (not_ew_offA hP hsT (K := 3464#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  have hbw : L.mem s1 (tBadgeA sd) = L.mem s (tBadgeA sd) := hA1 _ (a_badge hsa).1 ⟨sd, hsT, (a_badge hsa).2⟩
  have hfw : L.mem s1 (tFlagsA sd) = L.mem s (tFlagsA sd) := hA1 _ (a_flags hsa).1 ⟨sd, hsT, (a_flags hsa).2⟩
  step with obj.Tcb.block_badge.spec as ⟨bdg, hbdg⟩
  step with obj.Tcb.block_flags.spec as ⟨fl, hfl⟩
  simp only [lift, bind_ok]
  have hg : (fl &&& endpoint.FLAG_GRANT != 0#u64) = dd.senderCanGrant := by
    rw [hfl, hfw, hflags]; exact flags_grantA dd
  have hgr : (fl &&& endpoint.FLAG_GRANT_REPLY != 0#u64) = dd.senderCanGrantReply := by
    rw [hfl, hfw, hflags]; exact flags_grantReplyA dd
  have hc : (fl &&& endpoint.FLAG_CALL != 0#u64) = dd.senderIsCall := by
    rw [hfl, hfw, hflags]; exact flags_callA dd
  have hbb : bdg.bv = dd.senderBadge := by rw [hbdg, hbw]; exact hbadge
  rw [hg, hgr, hc]
  have hmem : ∀ z, IsSlotA th z → L.mem s1 z = L.mem s z ∧
      L.mem s1 (core.num.U64.wrapping_add z 8#u64) = L.mem s (core.num.U64.wrapping_add z 8#u64) := by
    intro z hz
    have hal' : Aligned z := by have := (IsSlotA.al32 hPl hz).1; unfold Aligned; omega
    exact ⟨hW1.2.2 z hal' (hoff z hz).1, hW1.2.2 _ (wa_al hal' (by simp)) (hoff z hz).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))
  have hV1 : SlotsValidA th (L.mem s1) := slotsValid_xferA hV hmem
  have hC1 : BufCover st T Bf s1 σ1 :=
    BufCover.ewA hP hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, hσ1, updK_kheap, Function.update_self] at hx; cases hx
      rwa [hσ1, updK_kheap, Function.update_of_ne hne] at hx
  -- the transfer, with `update_consumed`
  have htr : ipc.do_ipc_transfer st ar s1 a sd e bdg dd.senderCanGrant t ⦃ s2 => ∃ σ2,
      doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) bdg.bv dd.senderCanGrant (specPtr t) σ1 =
        ({((), σ2)}, False) ∧
      EpStateRel T E R Bf (L.mem s2) σ2 ∧ SR s2 σ2 ∧
      (∃ s0, WritesIn st s0 s2 (EWrite T E R Bf) ∧
        WritesIn st s1 s0 (fun b => (L.mem s1 (scA sd)).val ≤ b.val ∧
          b.val < (L.mem s1 (scA sd)).val + 2 ^ (n + minSchedContextBits)) ∧
        Agree (L.mem s0) (L.mem s2) (fun b => ¬ RcvRegA t b ∧ ¬ BufW Bf b)) ∧
      (σ2.idleThread = σ1.idleThread ∧ σ2.schedulerAction = σ1.schedulerAction) ∧
      (∃ y', σ2.kheap (specPtr (L.mem s1 (scA sd))) = some (.schedContext y' n)) ∧
      (∀ p, p ≠ specPtr t → p ≠ specPtr (L.mem s1 (scA sd)) → σ2.kheap p = σ1.kheap p) ∧
      ∃ x', σ2.kheap (specPtr t) = some (.tcb x') ∧ x' = { xt with tcbArch := x'.tcbArch } ⦄ := by
    have hspec : doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) bdg.bv dd.senderCanGrant (specPtr t) σ1 =
        doFaultTransfer (Z := Unit) bdg.bv (specPtr sd) (specPtr t) (ipcBufOfA true xt) σ1 := by
      unfold doIpcTransfer
      rw [nd_bind_one (lookupIpcBuffer_eqA hkt1 true), nd_bind_one (threadGet_eq _ hks1), hf]
    unfold ipc.do_ipc_transfer
    refine WP.spec_bind (lookup_buf_full s1 σ1 hSt1 hth ht hkt1 hC1 (hNative.ewA hP hW1) true) ?_
    rintro rbw ⟨hrw0, hrwB⟩
    step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
    have hft0 : ¬ ft = fl4_abi.consts.fault.NullFault := by
      intro h
      have : L.mem s1 (tFaultA sd) = 0#u64 := by rw [← hft, h]; unfold fl4_abi.consts.fault.NullFault; rfl
      rw [(hR1.at_tcb hsT hks1).fault0.1 this] at hf; cases hf
    rw [if_neg hft0]
    refine WP.spec_mono (do_fault_transfer_timeoutScA hTO hO.to0 hP s1 a σ1 hR1 hS1 hsT ht (Ne.symm hts) hks1 hkt1 hf
      (by rw [hsc1]; exact hsc) hni (by rw [hsc1]; exact hsc0) (by rw [hsc1]; exact hky1)
      (buf_caseA hrw0 hrwB) bdg) ?_
    rintro s2 ⟨σ2, h1, b1, b2, ⟨s0, -, c2, c3, c4⟩, ⟨-, -, d3, d4⟩, b5, b6, x', b7, b8⟩
    exact ⟨σ2, hspec.trans h1, b1, b2, ⟨s0, c2, c3, c4⟩, d3, d4, b5, b6, x', b7, b8⟩
  refine WP.spec_bind htr ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨s0, hW2, hWsc, hAg⟩, ⟨hidle2, hact2⟩, ⟨y', hky2⟩, hfr2, x2, hkt2, hx2⟩
  rw [hsc1] at hky2 hfr2 hWsc
  rw [hbb] at hT
  -- the writes up to here
  have hfp : WritesIn st s s2 (fun b => RecvFpA st T Bf s e t b ∨ Wr σ s b) := by
    refine ⟨hW2.1.trans (hWsc.1.trans hW1.1), hW2.2.1.trans (hWsc.2.1.trans hW1.2.1), fun b hb hn => ?_⟩
    have a1 : L.mem s2 b = L.mem s0 b := hAg b hb
      ⟨fun h => hn (Or.inl (Or.inr (Or.inr (Or.inl h)))), fun h => hn (Or.inl (Or.inr (Or.inr (Or.inr h))))⟩
    have a2 : L.mem s0 b = L.mem s1 b := hWsc.2.2 b hb fun h => hn (Or.inr (hscW b h))
    have a3 : L.mem s1 b = L.mem s b := hQA b hb ⟨fun h => hn (Or.inl (Or.inl h)),
      fun ⟨w, hw, hl⟩ => hn (Or.inl (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩)))⟩
    exact a1.trans (a2.trans a3)
  have hz1 : SSzA σ σ1 := ssz_of_epStep hE1
  have hz2 : SSzA σ σ2 := by
    refine hz1.trans fun p z k hz => ?_
    by_cases hpw : p = specPtr (L.mem s (scA sd))
    · rw [hpw, hky2] at hz
      cases hz
      exact ⟨y, by rw [hpw]; exact hky1⟩
    by_cases hpt : p = specPtr t
    · rw [hpt, hkt2] at hz; cases hz
    exact ⟨z, by rw [← hfr2 p hpt hpw]; exact hz⟩
  have hks2 : σ2.kheap (specPtr sd) = some (.tcb xs) := by rw [hfr2 _ (Ne.symm hts') hsw, hks1]
  have hk1e : σ1.kheap (specPtr e) = some (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) := by
    rw [hσ1, updK_kheap, Function.update_self]
  have hsb1 : L.mem s1 (tBlockA sd) = e := by rw [hA1 _ (a_blk hsa).1 ⟨sd, hsT, (a_blk hsa).2⟩, hsb]
  have hq1 := dequeued_not_queued hR1 he hsb1 hk1e
    (epDeq_not_mem (z := .sendEP (specPtr sd :: q)) (xs := sd :: xs') (by rw [hq']; rfl) hQ.nodup sd)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr t := by intro h; rw [h, hkt2] at hz; cases hz
    have hnw : specPtr e'' ≠ specPtr (L.mem s (scA sd)) := by intro h; rw [h, hky2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne hnw] at hz)
  -- the sender's SC keeps its reply list (`doIpcTransfer_any_sikA`)
  have sk : SIKA (specPtr sd) (fun _ => False) (fun _ => False) false σ1 σ2 := by
    have hTm : ((), σ2) ∈ (doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) dd.senderBadge
        dd.senderCanGrant (specPtr t) σ1).1 := by
      rw [hT]; exact Set.mem_singleton _
    exact (doIpcTransfer_any_sikA (i := specPtr sd) (M := fun _ => False) (N := fun _ => False) hPl s1 hSt1 hV1 hth
      hks1 hkt1 hal (some (specPtr e)) dd.senderBadge dd.senderCanGrant (Or.inr ⟨_, hf⟩)) σ1 rfl _ hTm
  have hrep : y'.scReplies = y.scReplies := by
    have o := sk.obj (specPtr (L.mem s (scA sd)))
    rw [hky1, hky2] at o
    cases o with
    | same => rfl
    | sc _ _ _ g => exact g.reps rfl
  have act1 : σ1.schedulerAction = σ.schedulerAction := by
    have eq := congrArg AbstractState.schedulerAction hE1.2.1
    exact eq
  have idle1 : σ1.idleThread = σ.idleThread := (SchedKeepA.step hE1).2.2.1
  exact hFinish hsT hts hse hstd hR2 hS2 hks2 hq2 hT hfp hz2 (hact2.trans act1) (hidle2.trans idle1)
    ⟨y', hky2, hrep⟩
    (fun p h1 h2 h3 => by
      rw [hfr2 p h1 h2, hσ1, updK_kheap, Function.update_of_ne h3])
    ⟨x2, hkt2, by have := congrArg Tcb.tcbSchedContext hx2; exact this⟩

end

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- `RecvFpA`'s words are endpoint-code words. -/
theorem recvFp_ewA {s : S} (PE : EPlaced Z.T E R Bf) {t e b : U64} (ht : t ∈ Z.T) (he : e ∈ E)
    (h : RecvFpA st Z.T Bf s e t b) : EWrite Z.T E R Bf b := by
  have fld : ∀ u ∈ Z.T, ∀ k, TWOffN k → b.val = u.val + k → EWrite Z.T E R Bf b := fun u hu k hk hb =>
    Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl ⟨by omega, by rw [hb, Nat.add_sub_cancel_left]; exact hk⟩⟩))
  rcases h with c | ⟨u, hu, -, c⟩ | ⟨r, c⟩ | c
  · exact Or.inl ⟨e, he, c⟩
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr c⟩))
  · have h1 := regIdxA_lt r
    rw [Endp.regA_val (PE.tcb t ht) h1] at c
    exact fld t ht (256 + 8 * (regIdxA r).val) (by unfold TWOffN; omega) (by omega)
  · exact Or.inr (Or.inr (Or.inr c))

set_option maxHeartbeats 1000000 in
/-- **`receive_from_sender` from a sender with a timeout fault and an SC, pushing the reply** (module docstring). -/
theorem receive_from_sender_pushTmoFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4) (htsc : xt.tcbSchedContext ≠ none)
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    {e f : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr f :: q))))
    (hf : f ∈ Z.T) {xs : Tcb} (hks : σ.kheap (specPtr f) = some (.tcb xs))
    {bd : Word} (hft : xs.tcbFault = some (.timeout bd))
    (hTO : TimeoutScOpA st ar Z.T E R Bf (IpcSchedRelA st Z m κ)
      (fun u => ∀ c < fl4A64Platform.numNodes, specPtr u ≠ m.idleThreadOf c))
    (hni : ∀ c < fl4A64Platform.numNodes, specPtr f ≠ m.idleThreadOf c)
    (hsc0 : L.mem s (scA f) ≠ 0#u64) (hsc : xs.tcbSchedContext = some (specPtr (L.mem s (scA f))))
    {y : SchedContext} {kk : Nat} (hky : σ.kheap (specPtr (L.mem s (scA f))) = some (.schedContext y kk))
    (hscW : ∀ b : U64, (L.mem s (scA f)).val ≤ b.val ∧
      b.val < (L.mem s (scA f)).val + 2 ^ (kk + minSchedContextBits) → MWrA (st := st) Z m σ s b)
    {r : U64} (hr : r ∈ R)
    (hgrant : ∀ e' d, xs.tcbState = .blockedOnSend e' d → d.senderCanGrant = true ∨ d.senderCanGrantReply = true) :
    endpoint.receive_from_sender st ar s a t e r ⦃ out => out.2 = a ∧
      ∃ σ', specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (RecvPushFpA st Z m R Bf σ s t e f) ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  refine receive_from_senderContTmoA (Wr := fun σ s => MWrA (st := st) Z m σ s) O hTO PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩
    hSt hVld hC hNative hoff ht ((H.thT t).2 ht) hkt hnb hal he hk ((H.thT f).2 hf) hks hft hni hsc0 hsc hky hscW r ?_
  intro s2 σ2 dd hsT htf hfe hst E2 hS2 hk2 hq2 hT hfp hz2 act2 idle2 ⟨y2, hy2, hrep2⟩ hfr2 ⟨x2, hkt2, hx2⟩
  obtain ⟨Q2, R2, H2⟩ := hS2
  have htsc2 : x2.tcbSchedContext ≠ none := by rw [hx2]; exact htsc
  have HS2 : ReplyStackRelA (L.mem s2) R Z.C σ2 (scNameA m) stack := by
    refine HS.frame (fun r' hr' => ?_) (fun c _ x kk' hkx => ?_) (fun r' hr' x' hx' => ?_)
    · obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr'
      obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr'
      have no : ∀ b : U64, Aligned b → r'.val < b.val → b.val < r'.val + 32 → L.mem s2 b = L.mem s b := by
        intro b hb hl hh
        refine hfp.mem_eq hb ?_
        rintro (hw | hw)
        · exact replyLinkOffEp H.toSchedSRN P PE hr' hl hh (recvFp_ewA PE ht he hw).foot
        · exact (replyWordOffSchedA H.toSchedSRN P hr' hl.le hh).2 hw
      exact ⟨no _ na (by omega) (by omega), no _ pa (by omega) (by omega)⟩
    · by_cases hcs : scNameA m c = specPtr (L.mem s (scA f))
      · rw [hcs, hky] at hkx
        cases hkx
        exact ⟨y2, _, by rw [hcs]; exact hy2, hrep2⟩
      · refine ⟨x, kk', ?_, rfl⟩
        have hne_t : scNameA m c ≠ specPtr t := fun h => by rw [h, hkt] at hkx; cases hkx
        have hne_e : scNameA m c ≠ specPtr e := fun h => by rw [h, hk] at hkx; cases hkx
        rw [hfr2 _ hne_t hcs hne_e]; exact hkx
    · have hne_t : specPtr r' ≠ specPtr t := fun h => by rw [h, hkt2] at hx'; cases hx'
      have hne_s : specPtr r' ≠ specPtr (L.mem s (scA f)) := fun h => by rw [h, hy2] at hx'; cases hx'
      have hne_e : specPtr r' ≠ specPtr e := by
        obtain ⟨z, hz, -⟩ := E2.ep e he
        intro h; rw [h, hz] at hx'; cases hx'
      exact ⟨x', by rw [← hfr2 _ hne_t hne_s hne_e]; exact hx', rfl⟩
  obtain ⟨hcall, hgr⟩ : (dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
      (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) :=
    ⟨Or.inr (by rw [hft]; exact fun h => by cases h), hgrant _ dd hst⟩
  have hnr : runnable xs.tcbState = false := by rw [hst]; rfl
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  unfold recvSendAfterTransferA
  refine WP.spec_bind (recvPushSporadicA H2 P PE E2 HS2 hf hk2 hnr) ?_
  rintro s1 ⟨σ1, hA, H1, E1, S1, w1, keep, hact, hidle⟩
  have hk1 := keep (specPtr f) (.tcb xs) hk2 (fun _ _ e' => by cases e')
  have ht1 := keep (specPtr t) (.tcb x2) hkt2 (fun _ _ e' => by cases e')
  have hEp1 : ∀ e' ∈ E, ∀ z, σ1.kheap (specPtr e') = some (.endpoint z) → specPtr f ∉ z.epQueue := by
    intro e' he' z hz
    obtain ⟨x, hx, _⟩ := E2.ep e' he'
    have hx' := keep (specPtr e') (.endpoint x) hx (fun _ _ e'' => by cases e'')
    have hEq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans hx'))
    exact hq2 e' he' z (hEq.symm ▸ hx)
  have hE1 := E1.at_tcb hf hk1
  have hftT : L.mem s1 (tFaultA f) = fl4_abi.consts.fault.Timeout :=
    (hE1.faultT.2 ⟨bd, hft⟩).trans (by unfold fl4_abi.consts.fault.Timeout; rfl)
  have hcf : dd.senderIsCall = true ∨ L.mem s1 (tFaultA f) ≠ fl4_abi.consts.fault.NullFault :=
    Or.inr fun c => by
      rw [hftT] at c
      exact absurd c (by unfold fl4_abi.consts.fault.Timeout fl4_abi.consts.fault.NullFault; decide)
  rw [recvSendSelectedNoDonateA (ar := ar) s1 a t f r dd hr0 hgr hcf hftT]
  refine WP.spec_mono (reply_push_noDonFpA a H1 P PE E1 S1 hr hf (Ne.symm htf) (xd := x2) ht1 hEp1
    (H1.notQueued hk1 hnr)) ?_
  rintro out ⟨ha, σ', hD, H', E', S', w2⟩
  have hflag : decide (xs.tcbSchedContext ≠ none ∧ ¬ (xs.tcbFault.elim false isTimeoutFault = true)) = false :=
    decide_eq_false fun h => h.2 (by rw [hft]; rfl)
  have hspec : specRecvSendA (specPtr t) (specPtr e) (some (specPtr r)) (specPtr f :: q) σ = ({((), σ')}, False) := by
    rw [recvSend_pushSpecA hk hks hfe hst hT hk2 hA hk1 hcall hgr, hflag]
    exact hD
  refine ⟨ha, σ', hspec, E', H', S', ?_⟩
  have hzz2 : SSzA σ σ2 := hz2
  have hz1 : SSzA σ σ1 := hzz2.trans (F.unblockSz _ _ _ hA)
  have w01 : WritesIn st s s2 (RecvPushFpA st Z m R Bf σ s t e f) :=
    hfp.mono fun b h => h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inl (Or.inr (Or.inr h))
  have w12 : WritesIn st s2 s1 (RecvPushFpA st Z m R Bf σ s t e f) :=
    w1.mono fun _ h => Or.inl (Or.inr (Or.inr (F.back hzz2 hfp.1 h)))
  have ks1 : L.ksb s1 = L.ksb s := w1.1.trans hfp.1
  have w23 : WritesIn st s1 out.1 (RecvPushFpA st Z m R Bf σ s t e f) := w2.mono fun b h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (Or.inr (F.back hz1 ks1 h)))
  exact (WritesIn.trans (st := st) (WritesIn.trans (st := st) w01 w12) w23).mono fun _ h =>
    h.elim (fun h => h.elim id id) id

end

end

end Fl4ProofsA64.P3.Endp
