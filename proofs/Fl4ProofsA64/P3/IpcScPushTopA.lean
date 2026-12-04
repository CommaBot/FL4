/-
P3 (AArch64): full donating reply_push.
[S] The donor is local and the receiver already has the donated SC's affinity.
The joint caller supplies the released-SC obligation after the donation.
-/
import Fl4ProofsA64.P3.IpcScPushBlockA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z Z' : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

set_option maxHeartbeats 300000 in
private theorem pushSpecPrefixA {σ : State Unit} {p f d r : ObjRef} {xf xd : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkd : σ.kheap d = some (.tcb xd))
    (hkr : σ.kheap r = some (.reply xr))
    (hSCf : xf.tcbSchedContext = some p) (hSCd : xd.tcbSchedContext = none) :
    replyPush (Z := Unit) f d r true σ =
      (bindScReply (Z := Unit) p r >>= fun _ => schedContextDonate p d)
        (pushBlockedStateA σ f r xf xr) := by
  have hn : f ≠ r := fun e => by rw [e, hkr] at hkf; cases hkf
  have hf1 : (updK σ r (.reply { xr with replyTcb := some f })).kheap f = some (.tcb xf) := by
    rw [updK_kheap, Function.update_of_ne hn]
    exact hkf
  let σ2 := pushBlockedStateA σ f r xf xr
  have stepBlock : setThreadState (Z := Unit) f (.blockedOnReply r)
      (updK σ r (.reply { xr with replyTcb := some f })) = ({((), σ2)}, False) :=
    setThreadState_eq _ hf1
  change replyPush (Z := Unit) f d r true σ =
    (bindScReply (Z := Unit) p r >>= fun _ => schedContextDonate p d) σ2
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq _ hkf), nd_bind_one (getTcbObjRef_eq _ hkd),
    nd_bind_one (setReplyTcb_eq _ hkr), nd_bind_one stepBlock, hSCf, hSCd]
  have guard : (some p : Option ObjRef) ≠ none ∧ (none : Option ObjRef) = none ∧ (true : Bool) :=
    ⟨Option.some_ne_none p, rfl, rfl⟩
  rw [Fl4Spec.NonDet.when, if_pos guard, Sched.the_someA]

set_option maxHeartbeats 300000 in
/-- The spec reply push with donation allowed to a callee that already has an SC: nothing is donated. -/
private theorem pushSpecNoDonA {σ : State Unit} {f d r : ObjRef} {xf xd : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkd : σ.kheap d = some (.tcb xd))
    (hkr : σ.kheap r = some (.reply xr)) (hSCd : xd.tcbSchedContext ≠ none) :
    replyPush (Z := Unit) f d r true σ = ({((), pushBlockedStateA σ f r xf xr)}, False) := by
  have hn : f ≠ r := fun e => by rw [e, hkr] at hkf; cases hkf
  have hf1 : (updK σ r (.reply { xr with replyTcb := some f })).kheap f = some (.tcb xf) := by
    rw [updK_kheap, Function.update_of_ne hn]
    exact hkf
  have stepBlock : setThreadState (Z := Unit) f (.blockedOnReply r)
      (updK σ r (.reply { xr with replyTcb := some f })) = ({((), pushBlockedStateA σ f r xf xr)}, False) :=
    setThreadState_eq _ hf1
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq _ hkf), nd_bind_one (getTcbObjRef_eq _ hkd),
    nd_bind_one (setReplyTcb_eq _ hkr), nd_bind_one stepBlock]
  rw [Fl4Spec.NonDet.when, if_neg]
  · first | rfl | simp [Fl4Spec.NonDet.pure]
  · rintro ⟨-, h, -⟩
    exact hSCd h

private def pushDonationBranchA (s : S) (a : A) (sc r d : U64) : Result (S × A) := do
  let b ← obj.Sc.is_null sc
  if b then ok (s, a)
  else
    let ds ← obj.Tcb.sc st d s
    if ds = 0#u64 then
      let s' ← replyBindProgramA (st := st) s sc r
      schedcontext.donate st ar s' a sc d
    else ok (s, a)

set_option maxHeartbeats 300000 in
private theorem pushDonationBranchEqA (s : S) (a : A) (sc r d : U64)
    (h0 : sc ≠ 0#u64) (hd : L.mem s (scA d) = 0#u64) :
    pushDonationBranchA (st := st) (ar := ar) s a sc r d =
      (replyBindProgramA (st := st) s sc r >>= fun s' => schedcontext.donate st ar s' a sc d) := by
  unfold pushDonationBranchA
  rw [eq_of_spec_fd (obj.Sc.is_null.spec sc), bind_ok, decide_eq_false h0, if_neg Bool.false_ne_true]
  rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s d), bind_ok, hd, if_pos (show (0#u64 : U64) = 0#u64 from rfl)]
  rfl

set_option maxHeartbeats 300000 in
private theorem pushDonationBranchSkipA (s : S) (a : A) (sc r d : U64)
    (h0 : sc ≠ 0#u64) (hd : L.mem s (scA d) ≠ 0#u64) :
    pushDonationBranchA (st := st) (ar := ar) s a sc r d = ok (s, a) := by
  unfold pushDonationBranchA
  rw [eq_of_spec_fd (obj.Sc.is_null.spec sc), bind_ok, decide_eq_false h0, if_neg Bool.false_ne_true]
  rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s d), bind_ok, if_neg hd]

set_option maxHeartbeats 300000 in
private theorem replyPushDonateProgramA (s : S) (a : A) (f d r sc : U64)
    (h : obj.Tcb.sc st f s = ok sc) :
    ipc.reply_push st ar s a f d r true =
      (pushPrefixProgramA (st := st) s f r >>= fun s' => pushDonationBranchA (st := st) (ar := ar) s' a sc r d) := by
  unfold ipc.reply_push
  rw [h, bind_ok]
  simp only [pushPrefixProgramA, pushDonationBranchA, replyBindProgramA, Std.bind_tc_eq, Std.bind_assoc, ↓reduceIte]

variable (st Z m R) in
/-- The write set of a donating reply push by `f`: reply objects' words, `f`'s state and reply words, MCS words. -/
def PushFpA (σ : State Unit) (s : S) (f b : U64) : Prop :=
  (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ b = stA f ∨ b = tReplyA f ∨ MWrA (st := st) Z m σ s b

/-- The receiver's state and the endpoint queues survive a push by another thread. -/
structure ReplyPushViewA (f : ObjRef) (σ σ' : State Unit) : Prop where
  ep : ∀ q x, σ.kheap q = some (.endpoint x) → σ'.kheap q = some (.endpoint x)
  tcb : ∀ q ≠ f, ∀ x, σ.kheap q = some (.tcb x) →
    ∃ y, σ'.kheap q = some (.tcb y) ∧ y.tcbState = x.tcbState

private theorem ReplyPushViewA.transView {f : ObjRef} {σ σ1 σ' : State Unit}
    (h : ReplyPushViewA f σ σ1) (h' : KView σ1 σ') : ReplyPushViewA f σ σ' := by
  refine ⟨fun q x hk => h'.1 _ _ (h.ep q x hk), ?_⟩
  intro q qf x hk
  obtain ⟨y, hy, hs⟩ := h.tcb q qf x hk
  obtain ⟨z, hz, hs', _⟩ := h'.2.2.1 q y hy
  exact ⟨z, hz, hs'.trans hs⟩

private theorem pushBlockedRecvViewA {σ post : State Unit} {f r : ObjRef} {xf : Tcb} {xr : Reply}
    (hkf : σ.kheap f = some (.tcb xf)) (hkr : σ.kheap r = some (.reply xr))
    (keep : ∀ q, q ≠ r → q ≠ f → post.kheap q = σ.kheap q) :
    ReplyPushViewA f σ post := by
  refine ⟨?_, ?_⟩
  · intro q x hx
    have qr : q ≠ r := by intro e; rw [e, hkr] at hx; cases hx
    have qf : q ≠ f := by intro e; rw [e, hkf] at hx; cases hx
    exact (keep q qr qf).trans hx
  · intro q qf x hx
    have qr : q ≠ r := by intro e; rw [e, hkr] at hx; cases hx
    exact ⟨x, (keep q qr qf).trans hx, rfl⟩

set_option maxHeartbeats 300000 in
private theorem replyPushAfterBlockA {s s2 : S} {σ post : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (H2 : SchedSRA st Z' m κ s2 post)
    (P : IpcSchedPlacementA Z'.th N E R Bf) (PE : EPlaced Z'.T E R Bf)
    (E2 : EpStateRel Z'.T E R Bf (L.mem s2) post)
    (HS2 : ReplyStackRelA (L.mem s2) R Z'.C post (scNameA m) stack)
    {sc r f d : U64} (hc : sc ∈ Z'.C) (hc0 : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hr : r ∈ R) (hi2 : ReplyIsolatedA (L.mem s2) Z'.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hf2 : f ∈ Z'.T) (hd2 : d ∈ Z'.T)
    (hfd : f ≠ d) (hfs2 : L.mem s2 (scA f) = sc) (hd02 : L.mem s2 (scA d) = 0#u64)
    (hfon : L.mem s (affA f) = L.cpu s) (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV2 : L.mem s2 (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ2 : NotQueued post (specPtr f))
    (hFrame : ReplyPushViewA (specPtr f) σ post)
    (hSpec : replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ =
      (bindScReply (Z := Unit) (scNameA m sc) (specPtr r) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr d)) post)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    pushDonationBranchA (st := st) (ar := ar) s2 a sc r d ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z' m κ out.1 σ' ∧ EpStateRel Z'.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z'.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        ReplyPushViewA (specPtr f) σ σ' ∧
        WritesIn st s2 out.1 (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨
          MWrA (st := st) Z' m post s2 b) ⦄ := by
  have hon2 : L.mem s2 (affA f) = L.cpu s2 := by rw [H.aff_eq H2 hf hf2, H.cpu_eq H2, hfon]
  have hmig2 : L.mem s2 (affA d) = L.mem s2 (scCoreA sc) := by
    rw [H.aff_eq H2 hd hd2, H2.scCore sc hc, ← H.scCore sc hc0, hmig]
  rw [pushDonationBranchEqA (ar := ar) s2 a sc r d hsc0 hd02]
  exact WP.spec_mono
    (replyPushDonateTailFpA a H2 P PE E2 HS2 hc hsc0 hr hi2 hf2 hd2 hfd hfs2 hd02 hon2 hmig2
      hV2 hni hQ2 (fun σ' h => hpost σ' (hSpec.trans h))) (fun _ ⟨ha, σ', hs, H', E', S', V, w⟩ =>
        ⟨ha, σ', hSpec.trans hs, H', E', S', hFrame.transView V, w⟩)

set_option maxHeartbeats 20000 in
private theorem replyPushCallerContA {s s2 : S} {σ post : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) {Q2 R2}
    (H2 : SchedSRA st { Z with Q := Q2, R := R2 } m κ s2 post)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (E2 : EpStateRel Z.T E R Bf (L.mem s2) post)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d)
    (hfon : L.mem s (affA f) = L.cpu s) (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ2 : NotQueued post (specPtr f))
    {xf xd : Tcb} {xr : Reply}
    (hkf : σ.kheap (specPtr f) = some (.tcb xf))
    (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (keep : ∀ q : ObjRef, q ≠ specPtr r → q ≠ specPtr f → post.kheap q = σ.kheap q)
    (linked : post.kheap (specPtr r) = some (.reply { xr with replyTcb := some (specPtr f) }))
    (hf2 : post.kheap (specPtr f) = some (.tcb { xf with tcbState := .blockedOnReply (specPtr r) }))
    (hd2 : post.kheap (specPtr d) = some (.tcb xd))
    (hSCf : xf.tcbSchedContext = some (scNameA m sc)) (hSCd : xd.tcbSchedContext = none)
    (w2 : WritesIn st s s2 (fun b => b = rTcbA r ∨ b = stA f ∨ b = tReplyA f ∨
      b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (hSpec : replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ =
      (bindScReply (Z := Unit) (scNameA m sc) (specPtr r) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr d)) post)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    pushDonationBranchA (st := st) (ar := ar) s2 a sc r d ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        ReplyPushViewA (specPtr f) σ σ' ∧
        WritesIn st s out.1 (PushFpA st Z m R σ s f) ⦄ := by
  obtain ⟨V, links⟩ := pushPrefixVcpuAndLinks H P PE hf hr w2
  have HS2 : ReplyStackRelA (L.mem s2) R Z.C post (scNameA m) stack :=
    pushFrameAfterBlockA HS HE hkf hkr keep linked links
  have hi2 : ReplyIsolatedA (L.mem s2) Z.C stack r :=
    ⟨hi.1, (links r hr).1.trans hi.2.1, (links r hr).2.trans hi.2.2⟩
  obtain ⟨hfs2, hd02⟩ := pushAfterBlockScWordsA H2 hf hd hsc0 hni hf2 hd2
    (show { xf with tcbState := .blockedOnReply (specPtr r) }.tcbSchedContext = _ from hSCf) hSCd
  have hz : SSzA σ post := fun p x n h => by
    have pr : p ≠ specPtr r := fun e => by rw [e, linked] at h; cases h
    have pf : p ≠ specPtr f := fun e => by rw [e, hf2] at h; cases h
    exact ⟨x, (keep p pr pf).symm.trans h⟩
  refine WP.spec_mono (replyPushAfterBlockA a H H2 P PE E2 HS2 hc hc hsc0 hr hi2 hf hd hf hd hfd
    hfs2 hd02 hfon hmig (V.trans hV) hni hQ2 (pushBlockedRecvViewA hkf hkr keep) hSpec hpost)
    fun out ⟨ha, σ', hs, H', E', S', V', w⟩ => ⟨ha, σ', hs, H', E', S', V', ?_⟩
  refine (WritesIn.trans (st := st) w2 w).mono fun b h => ?_
  rcases h with (h | h | h | h) | (h | h)
  · exact Or.inl ⟨r, hr, by rw [h, rTcbA_val], by rw [h, rTcbA_val]; omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [h]; exact H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz w2.1 h)))

/-- The endpoint scheduler bundle with disjointness from the typed placement. -/
theorem schedOpsEAOfPlacementA {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} (P : IpcSchedPlacementA Z.th N E R Bf) :
    SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ) :=
  schedOpsEA_of_sched (Z := Z) (m := m) (κ := κ) (fun _ _ _ _ H _ hb => endpWriteOffRead H.toSchedSRN P hb)
    (fun _ _ _ _ H _ hb => endpFootOffWrite H.toSchedSRN P hb)


attribute [local irreducible] pushBlockedStateA stsAct updK

set_option maxHeartbeats 20000 in
private theorem replyPushProgramWpA {s : S} {a : A} {f d r sc : U64}
    (hRead : obj.Tcb.sc st f s = ok sc) {Post : S × A → Prop}
    (h : (pushPrefixProgramA (st := st) s f r >>= fun s' =>
      pushDonationBranchA (st := st) (ar := ar) s' a sc r d) ⦃ Post ⦄) :
    ipc.reply_push st ar s a f d r true ⦃ Post ⦄ :=
  (replyPushDonateProgramA (ar := ar) s a f d r sc hRead).symm ▸ h

set_option maxHeartbeats 20000 in
/-- The full donating `reply_push` at the IPC/scheduler join.

[S] The donor is on the current core and the destination has the SC's affinity.
See FL4 `endpoint.rs:167–182`, `ipc.rs:167–181`, `schedcontext.rs:65–78` and
seL4 `schedcontext.c:320`. The joint caller supplies the post-donation
`RelIfBoundSc` fact for the destination.
-/
theorem reply_push_donateFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) (hRB : RelIfBound σ (specPtr f))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    ipc.reply_push st ar s a f d r true ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        ReplyPushViewA (specPtr f) σ σ' ∧ WritesIn st s out.1 (PushFpA st Z m R σ s f) ⦄ := by
  obtain ⟨xf, hkf, hxf⟩ := H.sch.tcb f hf
  obtain ⟨xd, hkd, hxd⟩ := H.sch.tcb d hd
  obtain ⟨xr, hkr, _⟩ := HE.reply r hr
  let post := pushBlockedStateA σ (specPtr f) (specPtr r) xf xr
  have hSCf : xf.tcbSchedContext = some (scNameA m sc) := by
    rw [hxf, hfs, optScA, if_neg hsc0]
    rfl
  have hSCd : xd.tcbSchedContext = none := by
    rw [hxd, hd0]
    rfl
  have hSpec := pushSpecPrefixA hkf hkd hkr hSCf hSCd
  have hSCRead : obj.Tcb.sc st f s = ok sc :=
    (eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f)).trans (congrArg ok hfs)
  refine replyPushProgramWpA hSCRead ?_
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hPrefix := WP.spec_and (pushPrefixRelA O ⟨Z.Q, Z.R, H⟩ PE HE hf hr hkf hkr hEp hQ hRB hAct hIdle)
    (pushPrefixWrites H PE hf hr)
  obtain ⟨keep, linked, hf2, hd2, hQ2⟩ := pushBlockedHeapFactsA hkf hkd hkr hfd hQ
  refine WP.spec_bind hPrefix ?_
  rintro s2 ⟨⟨E2, Q2, R2, H2⟩, w2⟩
  exact replyPushCallerContA a H H2 P PE HE E2 HS hc hsc0 hr hi hf hd hfd hfon hmig hV hni hQ2
    hkf hkr keep linked hf2 hd2 hSCf hSCd w2 hSpec hpost

/-- `reply_push_donateFpA` without the write set. -/
theorem reply_push_donateViewA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) (hRB : RelIfBound σ (specPtr f))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    ipc.reply_push st ar s a f d r true ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        ReplyPushViewA (specPtr f) σ σ' ⦄ :=
  WP.spec_mono (reply_push_donateFpA a H P PE HE HS hc hsc0 hr hi hf hd hfd hfs hd0 hfon hmig hV hni hEp hQ hRB
    hAct hIdle hpost) fun _ ⟨ha, σ', hs, H', E', S', V, _⟩ => ⟨ha, σ', hs, H', E', S', V⟩

/-- Full donating reply push at the fixed, migration-free scheduler view. -/
theorem reply_push_donateA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) (hRB : RelIfBound σ (specPtr f))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread)
    (hpost : ∀ σ', replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    ipc.reply_push st ar s a f d r true ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ⦄ :=
  WP.spec_mono (reply_push_donateViewA a H P PE HE HS hc hsc0 hr hi hf hd hfd hfs hd0 hfon hmig hV hni hEp hQ hRB
    hAct hIdle hpost) fun _ ⟨ha, σ', hs, H', E', S', _⟩ => ⟨ha, σ', hs, H', E', S'⟩

set_option maxHeartbeats 400000 in
/-- **`reply_push` with donation allowed to a callee that has its own SC**: nothing is donated (the spec step is the
`canDonate = false` one), the reply stacks are unchanged. -/
theorem reply_push_calleeScFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64} (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d)
    (hfs : L.mem s (scA f) = sc) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hdsc : xd.tcbSchedContext ≠ none)
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr f ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr f)) (hRB : RelIfBound σ (specPtr f))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr f) (hIdle : specPtr f ≠ σ.idleThread) :
    ipc.reply_push st ar s a f d r true ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr f) (specPtr d) (specPtr r) true σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        ReplyPushViewA (specPtr f) σ σ' ∧ WritesIn st s out.1 (PushFpA st Z m R σ s f) ⦄ := by
  obtain ⟨xf, hkf, -⟩ := H.sch.tcb f hf
  obtain ⟨xr, hkr, -⟩ := HE.reply r hr
  have hSpec := pushSpecNoDonA hkf hkd hkr hdsc
  have hSCRead : obj.Tcb.sc st f s = ok sc :=
    (eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s f)).trans (congrArg ok hfs)
  refine replyPushProgramWpA hSCRead ?_
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hPrefix := WP.spec_and (pushPrefixRelA O ⟨Z.Q, Z.R, H⟩ PE HE hf hr hkf hkr hEp hQ hRB hAct hIdle)
    (pushPrefixWrites H PE hf hr)
  obtain ⟨keep, linked, hf2, hd2, hQ2⟩ := pushBlockedHeapFactsA hkf hkd hkr hfd hQ
  refine WP.spec_bind hPrefix ?_
  rintro s2 ⟨⟨E2, S2⟩, w2⟩
  obtain ⟨-, links⟩ := pushPrefixVcpuAndLinks H P PE hf hr w2
  have HS2 : ReplyStackRelA (L.mem s2) R Z.C (pushBlockedStateA σ (specPtr f) (specPtr r) xf xr) (scNameA m) stack :=
    pushFrameAfterBlockA HS HE hkf hkr keep linked links
  obtain ⟨Q2, R2, H2⟩ := S2
  have hd02 : L.mem s2 (scA d) ≠ 0#u64 := by
    intro h0
    obtain ⟨yd, hyd, ed⟩ := H2.sch.tcb d hd
    have h : xd.tcbSchedContext = optScA m (L.mem s2 (scA d)) :=
      (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hd2.symm.trans hyd)))).trans ed
    rw [h0, optScA, if_pos rfl] at h
    exact hdsc h
  rw [pushDonationBranchSkipA (ar := ar) s2 a sc r d hsc0 hd02]
  refine (WP.spec_ok _).2 ⟨rfl, _, hSpec, ⟨Q2, R2, H2⟩, E2, HS2, pushBlockedRecvViewA hkf hkr keep, ?_⟩
  refine w2.mono fun b h => ?_
  rcases h with h | h | h | h
  · exact Or.inl ⟨r, hr, by rw [h, rTcbA_val], by rw [h, rTcbA_val]; omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [h]; exact H.node_sks H.sch.cpuCs (by simp [layout.node.SCHED_ACTION])

end
end Fl4ProofsA64.P3.Endp
