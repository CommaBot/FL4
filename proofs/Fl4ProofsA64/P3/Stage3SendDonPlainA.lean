/-
P3 (aarch64, A64-P3 line RecvPreA): **a plain send that donates its SC to a passive receiver**, the program and spec
facts (the donating sibling of `send_ipc_recv_pushDonate_fpA` for a non-call send, `can_donate = true`, a
fault-free sender).

* `sendIpc_recv_donSpecA`: the spec's outcome after the transfer and the reply unlink: the donation, the receiver
  runs, the tail.
* `donTailFpA`: FL4's `schedcontext::donate` of the sender's SC (`sc_donate_fromA`) with the endpoint frames, the
  reply stacks (unchanged) and `MWrA`.
* **`send_ipc_recv_donPlain_fpA`**: FL4's `send_ipc` refines the spec send; write set `SendFpA … False`.
* `relIfBoundSc_donPlainA`: the receiver's `RelIfBoundSc` after the donation (the body's `hReleased`).

[S] The receiver has no SC (a reply object is optional); the sender is on the current core with no bound VCPU and the
receiver has the SC's affinity. No named premise. New module.
-/
import Fl4ProofsA64.P3.IpcScSendPushA
import Fl4ProofsA64.P3.Stage3SendDonateKeepA
import Fl4ProofsA64.P3.Stage3SendDonIrrelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3 Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Spec
open Fl4Spec

/-- The nondeterministic monad's bind is associative. -/
theorem nd_bind_assocA {σ α β γ : Type} (m : NonDet σ α) (g : α → NonDet σ β) (f : β → NonDet σ γ) (s : σ) :
    ((m >>= g) >>= f) s = (m >>= fun x => g x >>= f) s := by
  refine Prod.ext (Set.ext fun r => ?_) (propext ?_)
  · constructor
    · rintro ⟨y, ⟨x, hx, hy⟩, hr⟩
      exact ⟨x, hx, y, hy, hr⟩
    · rintro ⟨x, hx, y, hy, hr⟩
      exact ⟨y, ⟨x, hx, hy⟩, hr⟩
  · constructor
    · rintro ((h | ⟨x, hx, h⟩) | ⟨y, ⟨x, hx, hy⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, Or.inl h⟩
      · exact Or.inr ⟨x, hx, Or.inr ⟨y, hy, h⟩⟩
    · rintro (h | ⟨x, hx, h | ⟨y, hy, h⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨x, hx, h⟩)
      · exact Or.inr ⟨y, ⟨x, hx, hy⟩, h⟩

/-- **The spec's plain send that donates** from the transfer's and the unlink's single outcomes. -/
theorem sendIpc_recv_donSpecA {σ : State Unit} {t e d sc : ObjRef} {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.recvEP (d :: q)))) {xd : Tcb} (hkd : σ.kheap d = some (.tcb xd))
    (hde : d ≠ e) {e' : ObjRef} {dd : ReceiverPayload}
    {rep : Option ObjRef} (hst : xd.tcbState = .blockedOnReceive e' rep dd)
    (blk : Bool) (badge : Badge) (g gr : Bool) {σ2 σ3 : State Unit}
    (hT : doIpcTransfer (Z := Unit) t (some e) badge g d (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))) =
      ({((), σ2)}, False))
    (hU : NonDet.maybeM (replyUnlinkTcb (Z := Unit) d) rep σ2 = ({((), σ3)}, False))
    {xt3 x3 : Tcb} (hkt3 : σ3.kheap t = some (.tcb xt3)) (hkd3 : σ3.kheap d = some (.tcb x3))
    (hf3 : xt3.tcbFault = none) (hsct : xt3.tcbSchedContext = some sc) (hsc : x3.tcbSchedContext = none) :
    sendIpc (Z := Unit) blk false badge g gr true t e σ =
      (do
        schedContextDonate sc d
        setThreadState d .running
        specSendTailA d) σ3 := by
  have hkd1 : (updK σ e (.endpoint (epDeq (.recvEP (d :: q)) d))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hde, hkd]
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases blk <;> dsimp only <;>
  · rw [nd_bind_one (tcbEpDequeue_eq hk (by simp [Endpoint.epQueue])), nd_bind_one (getThreadState_eq hkd1), hst]
    dsimp only
    rw [nd_pure_bind']
    change _ = _
    rw [nd_bind_one hT]
    change (NonDet.maybeM (replyUnlinkTcb d) rep >>= _) σ2 = _
    rw [nd_bind_one hU, nd_bind_one (getTcbObjRef_eq _ hkd3), nd_bind_one (threadGet_eq _ hkt3), hf3]
    simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte, false_and]
    rw [nd_when_true_bindA (by simp [hsc])]
    rw [nd_bind_assocA, nd_bind_one (getTcbObjRef_eq _ hkt3), hsct]
    rfl


theorem donationFromNone {σ σ' : State Unit} {p f t : ObjRef} {y : SchedContext} {k : Nat} {xf xt : Tcb}
    (hp : σ.kheap p = some (.schedContext y k)) (hy : y.scTcb = some f)
    (hf : σ.kheap f = some (.tcb xf)) (ht : σ.kheap t = some (.tcb xt)) (hft : f ≠ t)
    (hdom : xf.tcbDomain = 0) (hnq : NotQueued σ f)
    (h : ((), σ') ∈ (schedContextDonate (Z := Unit) p t σ).1) :
    σ'.kheap f = some (.tcb { xf with tcbSchedContext := none }) := by
  have hget : getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(some f, σ)}, False) := by
    unfold getScObjRef
    rw [nd_bind_oneSc (getSchedContext_eqA hp), hy]
    rfl
  have hs : tcbSchedAction (Z := Unit) tcbSchedDequeue f σ = ({((), σ)}, False) := by
    rw [tcbSchedAction_eqA hf hdom]
    have hfilt : tcbSchedDequeue f (σ.readyQueues 0 xf.tcbPriority) = σ.readyQueues 0 xf.tcbPriority := by
      unfold tcbSchedDequeue
      exact List.filter_eq_self.mpr fun a ha => by
        have hne : f ≠ a := fun e => hnq.1 0 xf.tcbPriority (e ▸ ha)
        simpa using hne
    rw [hfilt, setRqA_selfA]
  unfold schedContextDonate at h
  rw [nd_bind_oneSc hget] at h
  simp only [NonDet.when] at h
  rw [if_pos (show (some f : Option ObjRef) ≠ none by simp)] at h
  have hpre : (do
      let f' ← NonDet.assertOpt (σ := State Unit) (some f)
      tcbSchedAction tcbSchedDequeue f'
      tcbReleaseRemove f'
      setTcbObjRef tcbSchedContextUpdate f' none
      testReschedule f' : SMonad Unit Unit) σ =
      testReschedule (Z := Unit) f (unbTStA σ f xf) := by
    rw [nd_bind_oneSc (show (NonDet.assertOpt (σ := State Unit) (some f)) σ = ({(f, σ)}, False) from rfl)]
    rw [nd_bind_oneSc hs, nd_bind_oneSc (tcbReleaseRemove_notA hnq.2)]
    exact nd_bind_oneSc (threadSet_eqSc _ hf) _
  change ∃ z ∈ ((do
    let f' ← NonDet.assertOpt (σ := State Unit) (some f)
    tcbSchedAction tcbSchedDequeue f'
    tcbReleaseRemove f'
    setTcbObjRef tcbSchedContextUpdate f' none
    testReschedule f' : SMonad Unit Unit) σ).1,
    ((), σ') ∈ ((do
      setScObjRef scTcbUpdate p (some t)
      setTcbObjRef tcbSchedContextUpdate t (some p) : SMonad Unit Unit) z.2).1 at h
  rw [hpre] at h
  obtain ⟨⟨_, s⟩, hres, hs'⟩ := h
  have hsk := testRescheduleKeepsHeap _ _ _ _ hres
  have old (q : ObjRef) (hq : q ≠ f) : s.kheap q = σ.kheap q := by
    rw [hsk, unbTStA_kheap, if_neg hq]
  have poff : p ≠ f := by intro e; rw [e, hf] at hp; cases hp
  have ptoff : p ≠ t := by intro e; rw [e, ht] at hp; cases hp
  have hps := (old p poff).trans hp
  have hts : (updKSc s p (.schedContext { y with scTcb := some t } k)).kheap t = some (.tcb xt) := by
    rw [updKSc_kheap, Function.update_of_ne ptoff.symm, old t hft.symm, ht]
  change _ ∈ ((updateSchedContext p _ >>= _) s).1 at hs'
  rw [nd_bind_oneSc (updateSchedContext_eqA hps _)] at hs'
  change _ ∈ (threadSet _ t (updKSc s p (.schedContext { y with scTcb := some t } k))).1 at hs'
  rw [threadSet_eqSc _ hts] at hs'
  have heq : σ' = updKSc (updKSc s p (.schedContext { y with scTcb := some t } k))
      t (.tcb { xt with tcbSchedContext := some p }) :=
    congrArg Prod.snd (Set.mem_singleton_iff.mp hs')
  rw [heq, updKSc_kheap, Function.update_of_ne hft, updKSc_kheap, Function.update_of_ne (Ne.symm poff), hsk,
    unbTStA_kheap, if_pos rfl]



/-- The receiver's wakeup after a donation keeps another thread's SC binding. -/
theorem donTail_scIs {t d : ObjRef} (htd : t ≠ d) (v : Option ObjRef) :
    HT (fun σ => ScIs t v σ) (do setThreadState (Z := Unit) d .running
                                 specSendTailA d) (fun _ σ => ScIs t v σ) := by
  unfold specSendTailA
  refine HT.bind (Q := fun _ σ => ScIs t v σ) ?_ fun _ => ?_
  · unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => ScIs t v σ) (fun σ h r hr y hy => ?_) fun _ σ h r hr => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ d hr
      rw [e] at hy
      exact h y (by simpa only [Function.update_of_ne htd] using hy)
    · rw [setThreadStateAct_eq] at hr
      have e : r = ((), stsAct σ d) := hr
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  refine HT.bind (Q := fun _ σ => ScIs t v σ) (fun σ h r hr => by
    have e : r.2 = σ := ((threadGet_eqPres _ _) σ r hr).symm
    rw [e]; exact h) fun sc => ?_
  refine HT.bind (Q := fun _ σ => ScIs t v σ) (fun σ h r hr =>
    h.ofTKeep ((by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres :
      TPres (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)) σ r hr)) fun _ => ?_
  intro σ h r hr y hy
  exact h y (((KPresInst.pres : PresR TcbCellsEq (possibleSwitchTo (Z := Unit) d)) σ r hr).2 _ _ |>.2 hy)

end Spec

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

set_option maxHeartbeats 400000 in
/-- **FL4's `donate` of the sender's SC to a passive receiver** (module docstring), the donation suffix of a plain
send: `replyPushDonateTailFpA` without the reply bind. -/
theorem donTailFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc f d : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (wa f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ : NotQueued σ (specPtr f))
    (hpost : ∀ σ', schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    schedcontext.donate st ar s a sc d ⦃ out => out.2 = a ∧ ∃ σ',
      schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧ KView σ σ' ∧
      MFrA (st := st) Z m s out.1 σ σ' ∧
      ∃ xf, σ.kheap (specPtr f) = some (.tcb xf) ∧
        σ'.kheap (specPtr f) = some (.tcb { xf with tcbSchedContext := none }) ⦄ := by
  obtain ⟨xf, hxf, ef⟩ := H.sch.tcb f hf
  obtain ⟨xd, hxd, ed⟩ := H.sch.tcb d hd
  have hstall : smp.remote_tcb_stall st ar s a f = ok (s, a) :=
    stall_keepA a (PE.tcb f hf) hfon hV (WritesIn.refl (st := st) s (fun _ => False)) (fun h => h) (fun h => h)
  have hst1 : StEqA Z.T (L.mem s) σ := by
    intro t ht xt hkt
    exact (HE.at_tcb ht hkt).st
  have hxfSc : xf.tcbSchedContext = some (scNameA m sc) := by
    rw [ef, hfs, optScA, if_neg hsc0]
    rfl
  obtain ⟨xs, ns, hs, ha⟩ := H.scr.sc sc hc
  have scTcb : xs.scTcb = some (specPtr f) := by
    obtain ⟨y, k, hy, hb⟩ := H.inv.back (specPtr f) xf _ hxf hxfSc
    rw [hs] at hy
    cases hy
    exact hb
  have dom : xf.tcbDomain = 0 := by
    obtain ⟨y, hy, hdom, _⟩ := H.rest.prio f hf
    rw [hxf] at hy
    cases hy
    exact hdom
  refine WP.spec_mono (sc_donate_fromA H hst1 a hc hsc0 hf hfs hd hd0 hfd hfon hQ.1 hQ.2 hstall hmig hni) ?_
  rintro out ⟨hArch, σ', Q', hD, HB, F⟩
  have hRes : ((), σ') ∈ (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ).1 := by
    rw [hD]; exact Set.mem_singleton _
  obtain ⟨FW, KW⟩ := epFrameOfMcsA H.toSchedSRN P F (schedContextDonateKeepsUserMemory _ _ _ _ hRes)
  refine ⟨hArch, σ', hD, ⟨Q', Z.R, HB.toA (hpost σ' hD)⟩, HE.frame PE FW KW, ?_, KW, F,
    xf, hxf, donationFromNone hs scTcb hxf hxd (fun eq => hfd (specPtr_inj eq)) dom hQ hRes⟩
  refine HS.frame ?_ (fun q _ y k hq => ?_) ?_
  · intro q hq
    have hn := replyNextPlaceA (Z := Z) PE hq
    have hp := replyPrevPlaceA (Z := Z) PE hq
    exact ⟨F.wr.mem_eq hn.1 (replyWordOffSchedA H.toSchedSRN P hq (by omega) (by omega)).2,
      F.wr.mem_eq hp.1 (replyWordOffSchedA H.toSchedSRN P hq (by omega) (by omega)).2⟩
  · obtain ⟨y', hq', ey⟩ := donationKeepsReplyLists hs scTcb hxf hxd (fun eq => hfd (specPtr_inj eq))
      dom hQ hRes hq
    exact ⟨y', k, hq', ey⟩
  · intro q hq y hky
    obtain ⟨xq, hkq, _⟩ := HE.reply q hq
    have hkq' := F.keep.obj (specPtr q) (.reply xq) hkq (by intro _ _ e; cases e)
      (by intro _ e; cases e)
    rw [hkq'] at hky
    cases hky
    exact ⟨_, hkq, rfl⟩

set_option maxHeartbeats 400000 in
/-- The program after the reply unlink of a plain donating send: the donation and the wakeup. -/
theorem sendRecvDonPlainAfterUnlinkA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t d : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hd : d ∈ Z.T) (htd : t ≠ d)
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hft : xt.tcbFault = none) (hsf : L.mem s (scA t) = sc) (hsd : L.mem s (scA d) = 0#u64)
    (hfon : L.mem s (affA t) = L.cpu s) (hon : L.mem s (affA d) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (wa t 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hRun : SndRunA σ (specPtr t) xt)
    (hnr : runnable xd.tcbState = false ∧ xd.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue)
    (g gr : Bool)
    (hpost : ∀ σ', schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr d)) :
    sendRecvAfterUnlinkA (st := st) (ar := ar) s a t d r false g gr true ⦃ out => out.2 = a ∧
      ∃ σ', (do
        schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d)
        setThreadState (specPtr d) .running
        specSendTailA (specPtr d)) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (fun b => b = stA d ∨ MWrA (st := st) Z m σ s b) ∧
        ScIs (specPtr t) none σ' ⦄ := by
  have hf0 : L.mem s (tFaultA t) = fl4_abi.consts.fault.NullFault := by
    rw [(HE.at_tcb ht hkt).fault0.2 hft]; unfold fl4_abi.consts.fault.NullFault; rfl
  unfold sendRecvAfterUnlinkA
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.fault_type.spec as ⟨i1, hi1⟩
  have hf0' : i1 = fl4_abi.consts.fault.NullFault := by rw [hi1]; exact hf0
  simp only [hf0', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.sc.spec as ⟨i2, hi2⟩
  have hi20 : i2 = 0#u64 := by rw [hi2]; exact hsd
  rw [if_pos hi20]
  step with obj.Tcb.sc.spec as ⟨i3, hi3⟩
  have hi3' : i3 = sc := by rw [hi3]; exact hsf
  subst hi3'
  refine WP.spec_bind (donTailFpA a H P PE HE HS hc hsc0 ht hd htd hsf hsd hfon hmig hV hni hRun.2.1 hpost) ?_
  rintro ⟨s4, a4⟩ ⟨rfl, σ4, hD, ⟨Q4, R4, H4⟩, E4, S4, KW, F4, xf4, hxf4, hn4⟩
  obtain ⟨x4, hk4, hs4, -⟩ := KW.2.2.1 (specPtr d) xd hkd
  have hq4 : ∀ e ∈ E, ∀ z, σ4.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨y, hy, _⟩ := HE.ep e he
    have eq := KernelObject.endpoint.inj (Option.some.inj (hz.symm.trans (KW.1 _ _ hy)))
    exact hq e he z (eq.symm ▸ hy)
  have hon4 : L.mem s4 (affA d) = L.cpu s4 := by rw [H.aff_eq H4 hd hd, H.cpu_eq H4, hon]
  refine WP.spec_mono (WP.spec_and
    (sendWakeAfterPushA a4 H4 P PE E4 S4 hd hon4 hk4 (by rw [hs4]; exact hnr) hq4 (hpost _ hD))
    (sendWakeFpA a4 H4 P PE E4 hd hon4 hk4 (by rw [hs4]; exact hnr) hq4 (hpost _ hD))) ?_
  rintro out ⟨⟨ha, σ', hW, E', H', S'⟩, w5⟩
  have hm : ((), σ') ∈ ((do setThreadState (Z := Unit) (specPtr d) .running
                            specSendTailA (specPtr d)) σ4).1 := by
    rw [hW]; exact Set.mem_singleton _
  have scn : ScIs (specPtr t) none σ' :=
    donTail_scIs (fun e => htd (specPtr_inj e)) none σ4 (fun x hx => by
      obtain rfl := KernelObject.tcb.inj (Option.some.inj (hn4.symm.trans hx))
      rfl) ((), σ') hm
  refine ⟨ha, σ', (nd_bind_one hD _).trans hW, E', H', S', (WritesIn.trans (st := st) F4.wr w5).mono fun b h => ?_,
    scn⟩
  rcases h with h | (h | h)
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inr (mwr_back rfl rfl F4.sz F4.wr.1 h)

set_option maxHeartbeats 400000 in
/-- **A plain send that donates, to a waiting receiver without SC, with or without a reply object** (module
docstring). -/
theorem send_ipc_recv_donPlain_fpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {kb : U64} (hPl : PlaceA Z.th kb) (hSt : StateRelA Z.th (L.mem s) σ) (hVld : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧
      ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {e d : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (badge : U64) (g gr blk : Bool)
    (hft : xt.tcbFault = none)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
    {sc : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hfs : L.mem s (scA t) = sc) (hd0 : L.mem s (scA d) = 0#u64)
    (hfon : L.mem s (affA t) = L.cpu s) (hon : L.mem s (affA d) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (wa t 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) {dd : ReceiverPayload} {rep : Option ObjRef}
    (hRecv : xd.tcbState = .blockedOnReceive (specPtr e) rep dd)
    (hrp : ∀ r', rep = some r' → ∃ r : U64, r' = specPtr r ∧ r ∈ R ∧ ReplyIsolatedA (L.mem s) Z.C stack r)
    (hReleased : ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some (specPtr e)) badge.bv g (specPtr d)
        (updK σ (specPtr e) (.endpoint (epDeq (.recvEP (specPtr d :: q)) (specPtr d)))) = ({((), σ2)}, False) →
      RfKA σ2 σ3 →
      schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d) σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d)) :
    endpoint.send_ipc st ar s a blk false badge g gr true t e ⦃ out => out.2 = a ∧
      ∃ σ', sendIpc (Z := Unit) blk false badge.bv g gr true (specPtr t) (specPtr e) σ = ({((), σ')}, False) ∧
        EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧ IpcSchedRelA st Z m κ out.1 σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack ∧
        WritesIn st s out.1 (SendFpA st Z.T R Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d False) ∧
        ScIs (specPtr t) none σ' ⦄ := by
  let O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have htSpec : xt.tcbSchedContext = some (scNameA m sc) := by
    rw [schedTcbScA H ht hkt, hfs, optScA, if_neg hsc0]
    rfl
  have hdSpec : xd.tcbSchedContext = none := by
    rw [schedTcbScA H hd hkd, hd0, optScA, if_pos (show (0#u64 : U64) = 0#u64 from rfl)]
  refine send_ipc_recvContA O PE hPl s a σ HE ⟨Z.Q, Z.R, H⟩ hSt hVld hC hNative hoff ht
    ((H.thT t).2 ht) hkt (runnable_codeA hRun.1).1 he hk ((H.thT d).2 hd) hkd hu hrep
    badge g gr blk false true (Or.inl ⟨hft, hcaps⟩) ?_
  intro s1' s2 σ2 x2 rep' dd' σ1' _ htd hde hS1 E2 hS2 hW hE hW2 hE2 hfr2 hkt2 hkd1 hkd2 hstd hst2 hrr hq2 hT hfp
  have hrep' : rep' = rep := by
    have eq := hstd.symm.trans hRecv
    injection eq
  subst rep'
  obtain ⟨Q2, R2, H2⟩ := hS2
  have HS2 := endpointStackFrameA H.toSchedSRN P PE HE HS hW hE
  have hv2 := (endpointKeepsVcpuA (Z := Z) PE ht hW).trans hV
  have hdSpec2 := (epStepTcbScA hE hkd hkd2).trans hdSpec
  have h2 : WritesIn st s s2 (SendFpA st Z.T R Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d False) :=
    hfp.mono fun _ h => Or.inl h
  have hz2 : SSzA σ σ2 := ssz_of_epStep hE
  cases rep with
  | none =>
    have hword : L.mem s2 (tReplyA d) = 0#u64 := by
      have h := ((E2.at_tcb hd hkd2).recv _ _ _ hst2).1
      unfold optRef at h
      split_ifs at h with c
      exact c
    unfold sendRecvAfterTransferA
    rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec (L := L) s2 d), bind_ok, hword, if_neg (by simp), bind_ok]
    obtain ⟨hsf3, hsd3⟩ := pushAfterBlockScWordsA H2 ht hd hsc0 hni hkt2 hkd2 htSpec hdSpec2
    have hfon3 : L.mem s2 (affA t) = L.cpu s2 := by rw [H.aff_eq H2 ht ht, H.cpu_eq H2, hfon]
    have hon3 : L.mem s2 (affA d) = L.cpu s2 := by rw [H.aff_eq H2 hd hd, H.cpu_eq H2, hon]
    have hmig3 : L.mem s2 (affA d) = L.mem s2 (scCoreA sc) := by
      rw [H.aff_eq H2 hd hd, H2.scCore sc hc, ← H.scCore sc hc, hmig]
    have hRun3 := hRun.keep (SchedKeepA.step hE)
    have spec := sendIpc_recv_donSpecA hk hkd hde hstd blk badge.bv g gr hT (σ3 := σ2) rfl hkt2 hkd2 hft htSpec
      hdSpec2
    refine WP.spec_mono (sendRecvDonPlainAfterUnlinkA a H2 P PE E2 HS2 hc hsc0 ht hd htd hkt2 hkd2 hft hsf3 hsd3
      hfon3 hon3 hmig3 hv2 hni hRun3 (by rw [hst2]; exact ⟨rfl, fun h => by cases h⟩) hq2 g gr
      (fun σ4 hp => hReleased σ2 σ2 σ4 hT (PreO.refl _) hp)) ?_
    rintro out ⟨ha, σ', hP, E', H', S', w4, scn⟩
    exact ⟨ha, σ', spec.trans hP, E', H', S',
      WritesIn.schedA F h2 hz2 (B := fun b => b = stA d) w4
        (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))), scn⟩
  | some r' =>
  obtain ⟨r, rfl, hr, hi⟩ := hrp r' rfl
  obtain ⟨xr, hkr, hback⟩ := hrr _ rfl
  have hi2 := endpointKeepsIsolatedA H.toSchedSRN P PE hr hi hW
  have hr0 : r ≠ 0#u64 := fun eq => (PE.rep r hr).2.1 (by rw [eq]; rfl)
  have hword : L.mem s2 (tReplyA d) = r := by
    obtain ⟨_, eq⟩ := optRef_some ((E2.at_tcb hd hkd2).recv _ _ _ hst2).1
    exact specPtr_inj eq
  unfold sendRecvAfterTransferA
  rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec (L := L) s2 d), bind_ok, hword, if_pos (bne_iff_ne.mpr hr0)]
  have wu : ipc.reply_unlink st s2 r d ⦃ s3 => WritesIn st s2 s3
      (fun b => (∃ q ∈ R, b = rTcbA q) ∨ b = stA d ∨ MWrA (st := st) Z m σ2 s2 b) ⦄ := by
    have h := send_recv_reply_fpA O.to0 F.to0 PE hS1 E2 hW2 hE2 hd hfr2 (fun h => htd (specPtr_inj h)) hkd1 hkd2 hstd
      hst2 hrr hq2 r hword.symm
    rwa [if_pos (bne_iff_ne.mpr hr0)] at h
  refine WP.spec_bind (WP.spec_and (unlinkReplyRelFrameA H2 P PE E2 HS2 hd hr hi2 hkd2 hkr hback
    (Or.inr ⟨_, _, hst2⟩) hq2) wu) ?_
  rintro s3 ⟨⟨σ3, hU, H3, E3, S3, I3, V3⟩, w3⟩
  obtain ⟨hkt3, hkd3, hq3, keep3⟩ := sendUnlinkFactsA htd hkt2 hkd2 hkr hback hst2 hq2 hU
  obtain ⟨hsf3, hsd3⟩ := pushAfterBlockScWordsA H3 ht hd hsc0 hni hkt3 hkd3 htSpec hdSpec2
  have hfon3 : L.mem s3 (affA t) = L.cpu s3 := by rw [H.aff_eq H3 ht ht, H.cpu_eq H3, hfon]
  have hon3 : L.mem s3 (affA d) = L.cpu s3 := by rw [H.aff_eq H3 hd hd, H.cpu_eq H3, hon]
  have hmig3 : L.mem s3 (affA d) = L.mem s3 (scCoreA sc) := by
    rw [H.aff_eq H3 hd hd, H3.scCore sc hc, ← H.scCore sc hc, hmig]
  have hRun3 := hRun.keep ((SchedKeepA.step hE).trans keep3)
  have spec := sendIpc_recv_donSpecA hk hkd hde hstd blk badge.bv g gr hT hU hkt3 hkd3 hft htSpec hdSpec2
  have mU : ((), σ3) ∈ (replyUnlinkTcb (Z := Unit) (specPtr d) (specPtr r) σ2).1 := by
    rw [hU]; exact Set.mem_singleton _
  refine WP.spec_mono (sendRecvDonPlainAfterUnlinkA a H3 P PE E3 S3 hc hsc0 ht hd htd hkt3 hkd3 hft hsf3 hsd3
    hfon3 hon3 hmig3 ((V3 t ht).trans hv2) hni hRun3 ⟨rfl, fun h => by cases h⟩ hq3 g gr
    (fun σ4 hp => hReleased σ2 σ3 σ4 hT (replyUnlinkTcb_rfA _ _ _ _ mU) hp)) ?_
  rintro out ⟨ha, σ', hP, E', H', S', w4, scn⟩
  have hz3 : SSzA σ σ3 := hz2.trans (sszRunA hU)
  have h3 : WritesIn st s s3 (SendFpA st Z.T R Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d False) :=
    WritesIn.schedA F h2 hz2 (B := fun b => (∃ r ∈ R, b = rTcbA r) ∨ b = stA d)
      (w3.mono fun _ h => or_assoc.mpr h)
      (fun _ h => h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  exact ⟨ha, σ', spec.trans hP, E', H', S',
    WritesIn.schedA F h3 hz3 (B := fun b => b = stA d) w4
      (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))), scn⟩

/-- **The receiver's `RelIfBoundSc` after the donation of a plain send** (the body's `hReleased`): the SC it
receives is the sender's, released at the send (`RelIfBound` of the runnable sender) with the same refills and
clock. -/
theorem relIfBoundSc_donPlainA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {z : Endpoint}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint z)) (z' : Endpoint)
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    {sc : ObjRef} (hsc : xt.tcbSchedContext = some sc)
    (hrl : specPtr t ∉ σ.releaseQueue) (hRB : RelIfBound σ (specPtr t))
    (badge : Badge) (g : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d) (updK σ e (.endpoint z')) =
        ({((), σ2)}, False) →
      RfKA σ2 σ3 →
      schedContextDonate (Z := Unit) sc (specPtr d) σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d) := by
  intro σ2 σ3 σ4 hT R3 hP
  set σ0 := updK σ e (.endpoint z') with hσ0
  have hte : specPtr t ≠ e := fun h => by rw [← h, hkt] at hk; cases hk
  have hde : specPtr d ≠ e := fun h => by rw [← h, hkd] at hk; cases hk
  have hkt0 : σ0.kheap (specPtr t) = some (.tcb xt) := by rw [hσ0, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd0 : σ0.kheap (specPtr d) = some (.tcb xd) := by rw [hσ0, updK_kheap, Function.update_of_ne hde, hkd]
  have HS : SpecSchedA σ σ0 := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h : p = e
    · subst h
      exact Or.inr (Or.inr ⟨_, _, hk, by rw [hσ0, updK_kheap, Function.update_self],
        Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
    · exact Or.inl (by rw [hσ0, updK_kheap, Function.update_of_ne h])
  have R0 : RfKA σ σ0 := RfKA.upd fun _ _ h => by cases h
  have m2 : ((), σ2) ∈ (doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d) σ0).1 := by
    rw [hT]; exact Set.mem_singleton _
  have m4 : ((), σ4) ∈ (schedContextDonate (Z := Unit) sc (specPtr d) σ3).1 := by
    rw [hP]; exact Set.mem_singleton _
  have R2 : RfKA σ0 σ2 := doIpcTransfer_rfA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hf hal _ _ _ hcaps _ m2
  have R4 : RfKA σ3 σ4 := schedContextDonate_rfA _ _ _ _ m4
  have RF : RfKA σ σ4 := PreO.trans R0 (PreO.trans R2 (PreO.trans R3 R4))
  have bound : ∀ y, σ4.kheap (specPtr d) = some (.tcb y) → y.tcbSchedContext = some sc :=
    donate_bindsA sc (specPtr d) σ3 trivial ((), σ4) m4
  intro x scp y n hx hscp hy ha _
  have e1 : scp = sc := Option.some.inj (hscp.symm.trans (bound x hx))
  subst e1
  obtain ⟨y0, hy0, er, em⟩ := RF.2.2 _ _ _ hy
  have a0 : scActive y0 = true := by unfold scActive at ha ⊢; rw [← em]; exact ha
  have rel := hRB xt scp y0 n hkt hsc hy0 a0 hrl
  unfold releasedSc
  unfold released at rel
  have eh : refillHd y = refillHd y0 := by unfold refillHd; rw [er]
  rw [RF.1, eh]
  exact rel

end

end Fl4ProofsA64.P3.Endp
