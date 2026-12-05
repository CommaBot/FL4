/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **blocking `Recv` without a reply object, when the receiver's bound
notification holds the receiver's SC** (`maybe_return_sc` really unbinds: a passive server blocking on its endpoint).
`receive_ipc` runs `maybe_return_sched_context` *before* the endpoint dispatch, so the receiver first loses its SC
(`unbWaitA`: both sides of the binding cleared, `choose_new_thread` pending; Wait's `unbWait_*` transport of
`Stage3RecvWaitUnbA`), then blocks on the endpoint as `recvBlockA` (`blkRecvA` at the unbound state).

* `rcvReturningA` / `specBodyReturningA'`: the programs of `receive_ipc` / `specRecvBodyA` with a bound inactive
  notification and a blocking receive (copies of the private `IpcScRecvReturnA` ones).
* `JStage3A.reply_ipcGA`: `ReplyStackRelA` across a step that may rebind SCs but keeps every SC's reply stack.
* **`RecvPreA.recvBlockUnbA`**: `HRecvPostA`, a switch possibly pending (post at `preschedA`, `Stage3PreSchedA`).
* **`JSyscallA.recvBlockUnbA`**: its syscall-entry form.

The record is carried over the composite step `σ → unbind → block → σ'` as one `SIKA` step with donation
(`SIKA.upTo` of the block), one `QBlkA`, one write set (`mwr_back` turns the block's scheduler words into the
entry's).

[S] the endpoint is idle or holds waiting receivers; `can_reply = false`; the caller's bound notification `n` is
inactive and its SC is the caller's (`BndUnbA`); `numNodes = 1`.
[P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3PreSchedA
import Fl4ProofsA64.P3.Stage3RecvBlockA
import Fl4ProofsA64.P3.Stage3RecvWaitUnbA
import Fl4ProofsA64.P3.IpcScGlueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- FL4's `receive_ipc` body with an inactive bound notification and a blocking receive (copy of the private
`rcvReturningProgramA`). -/
theorem rcvReturningA (s : S) (a : A) (t e n rv : U64)
    (hz : n ≠ 0#u64) (hb : L.mem s (tBoundA t) = n)
    (hs : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE) :
    rcvBodyA st ar s a t e true rv =
      (notification.maybe_return_sched_context st s n t >>= fun s' => rcvDispA st ar s' a t e true rv) := by
  unfold rcvBodyA
  have hbRead := eq_of_spec_fd (obj.Tcb.bound_ntfn.spec (L := L) s t)
  have hsRead := eq_of_spec_fd (obj.Ntfn.state.spec (L := L) s n)
  rw [hbRead, bind_ok, hb, if_pos (show (n != 0#u64) = true by simpa using hz),
    hsRead, bind_ok, epState_eq, if_neg hs]
  simp only [show (n != 0#u64) = true by simpa using hz, ↓reduceIte, Std.bind_tc_eq,
    Std.bind_assoc, bind_ok]
  rfl

end

theorem specBodyReturningA' {σ σ' : State Unit} {t e n : ObjRef} {xt : Tcb}
    {x : Endpoint} {xn : Notification} (hkt : σ.kheap t = some (.tcb xt))
    (hke : σ.kheap e = some (.endpoint x)) (hkn : σ.kheap n = some (.notification xn))
    (hb : xt.tcbBoundNotification = some n) (hs : isActive xn = false)
    (hret : maybeReturnSc (Z := Unit) n t σ = ({((), σ')}, False)) (reply : Option ObjRef) :
    specRecvBodyA t e true reply σ = specDispA t e true reply x σ' := by
  unfold specRecvBodyA
  rw [nd_bind_one (getEndpoint_eq hke), nd_bind_one (getTcbObjRef_eq _ hkt)]
  simp only [hb]
  rw [nd_bind_one (getNotification_eq hkn), if_neg (by simp [hs]),
    nd_when_true_bindA (by simp [hb]), the_someA, nd_bind_one hret]
  cases x <;> rfl

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- (case selector) **The caller's bound notification is inactive and its SC is the caller's**: `maybe_return_sc`
returns the SC to the notification (the complement of `BndOKA`'s blocking clause). -/
def BndUnbA (N : Set U64) (σ : State Unit) (xt : Tcb) : Prop :=
  ∃ n ∈ N, ∃ xn : Notification, ∃ sc : ObjRef, xt.tcbBoundNotification = some (specPtr n) ∧
    σ.kheap (specPtr n) = some (.notification xn) ∧ isActive xn = false ∧ xn.ntfnSc = some sc ∧
    xt.tcbSchedContext = some sc

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit}
  {m : McState}

/-- **`ReplyStackRelA` across a step keeping every SC's reply stack** (`reply_ipcA` without `SIKA ... false`:
the SCs may be unbound). -/
theorem JStage3A.reply_ipcGA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    (w : WritesIn st s s' (IpcFpA st Z E Rp Bf m σ s))
    (hs : ∀ c ∈ Z.C, ∀ x k, σ.kheap (scNameA m c) = some (.schedContext x k) →
      ∃ y k', σ'.kheap (scNameA m c) = some (.schedContext y k') ∧ y.scReplies = x.scReplies)
    (hr : ∀ r ∈ Rp, ∀ y, σ'.kheap (specPtr r) = some (.reply y) →
      ∃ x, σ.kheap (specPtr r) = some (.reply x) ∧ y.replySc = x.replySc) :
    ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
  refine J.reply.frame (fun r hr' => ?_) (fun c hc x k h => hs c hc x k h) (fun r hr' y h => hr r hr' y h)
  have hrH : H r = some .reply := J.utIpc.reply r hr'
  obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep r hr'
  have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
    intro o h1 h2 h3
    have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq (by unfold Aligned; rw [hv]; omega) ?_
    have hw : IpcObjWA N E Rp (wa r o) := Or.inr (Or.inr ⟨r, hr', by omega, by omega⟩)
    have other : ∀ r' ∈ Rp, r' ≠ r → r'.val + 32 ≤ r.val ∨ r.val + 32 ≤ r'.val := fun r' hr'' ne => by
      have := J.sys.ent.heap.disj r' _ r _ (J.utIpc.reply r' hr'') hrH ne
      simp only [HKind.bits] at this
      omega
    rintro (c | c)
    · rcases c with ⟨e, he, c⟩ | ⟨r', hr'', c⟩ | ⟨t, ht, c⟩ | c
      · have := J.iplaced.e.er e he r hr'; omega
      · by_cases er : r' = r
        · subst er; omega
        · have := other r' hr'' er; omega
      · have := J.iplaced.e.rt r hr' t ht
        unfold TWF TL at c
        rcases c with ⟨c1, c2⟩ | c
        · unfold TWOffN at c2; omega
        · omega
      · have := J.iplaced.e.br _ c r hr'; omega
    · exact J.ipc_offMwrA hw c
  exact ⟨one _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
    one _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩

set_option maxHeartbeats 4000000 in
/-- **Blocking `Recv` without a reply object whose bound notification returns the receiver's SC** (module
docstring). -/
theorem RecvPreA.recvBlockUnbA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => ∃ y sc xs ns, σ.kheap σ.curThread = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧
        σ.kheap sc = some (.schedContext xs ns) ∧
        σ' = blkRecvA (unbWaitA (preschedA σ) σ.curThread sc xs ns y) σ.curThread (specPtr p) x
          { y with tcbSchedContext := none }) := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hkc : σ.kheap σ.curThread = some (.tcb xt) := by rw [ct]; exact hkt
  obtain ⟨nn, hnn, xn, sc, hbd, hkn, hna, hsn, hst0⟩ := hbn xt hkc
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  have hnvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := J.nvm
  have hrunS : xt.tcbState = .running ∨ xt.tcbState = .restart := J.state hkt
  have hr : runnable xt.tcbState = true := by rcases hrunS with e | e <;> rw [e] <;> rfl
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have hRun : SndRunA σ (specPtr t) xt := J.sndRun hkt
  have hcm : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hcm hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hte : specPtr t ≠ specPtr p := fun h => by rw [h, hk] at hkt; cases hkt
  -- the unbinding
  obtain ⟨xs0, ns0, hks0⟩ : ∃ xs0 ns0, σ.kheap sc = some (.schedContext xs0 ns0) := by
    obtain ⟨z, j, hz, -⟩ := J.sr.inv.back (specPtr t) xt sc hkt hst0
    exact ⟨z, j, hz⟩
  have hNT : sc ≠ specPtr t := fun e => by rw [e, hkt] at hks0; cases hks0
  have hsi : sc ≠ idleScPtr := fun e => J.sr.inv.ntfnIdle (specPtr nn) xn hkn (by rw [hsn, e])
  have hr' : ActReadyA σ := J.sr.actReady
  have P := preschedA_keepA σ
  have hktp : (preschedA σ).kheap (specPtr t) = some (.tcb xt) := by rw [P.kh]; exact hkt
  have hksp : (preschedA σ).kheap sc = some (.schedContext xs0 ns0) := by rw [P.kh]; exact hks0
  set UW : State Unit := unbWaitA (preschedA σ) (specPtr t) sc xs0 ns0 xt with hUW
  have eU : maybeReturnSc (Z := Unit) (specPtr nn) (specPtr t) σ = ({((), UW)}, False) :=
    maybeReturnSc_unbSwA hkn hkt hsn hst0 hks0 hNT ct.symm hr' (J.pendingSc hkt hst0)
  have hkt1 : UW.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := none }) := unbWait_atTA hNT
  have hks1 : UW.kheap sc = some (.schedContext { xs0 with scTcb := none } ns0) := unbWait_atSA hNT
  have hpS : specPtr p ≠ sc := fun e => by rw [e, hks0] at hk; cases hk
  have hk1 : UW.kheap (specPtr p) = some (.endpoint x) := by
    rw [show UW.kheap (specPtr p) = σ.kheap (specPtr p) from (unbWait_keepA hNT (Ne.symm hte) hpS).trans (congrFun P.kh _)]; exact hk
  have hRun1 : SndRunA UW (specPtr t) { xt with tcbSchedContext := none } := by
    refine ⟨hRun.1, ⟨fun d pr => P.notin _ hRun.2.1.1 (fun h => J.noSelf (by rw [← ct] at h; exact h)) d pr,
      fun h => hRun.2.1.2 (P.rls ▸ h)⟩, fun u hu => ?_, fun h => hRun.2.2.2 (h.trans P.idle)⟩
    have e : UW.schedulerAction = .chooseNewThread := rfl
    rw [e] at hu; cases hu
  have Qu := (P.qk.trans (unbWait_qkeepA hNT hktp hksp)).toSend
  have sorted1 := J.ipcSorted.of_qs Qu
  -- the bound notification word of the caller
  have hz : nn ≠ 0#u64 ∧ L.mem s (tBoundA t) = nn := bound_wordA (J.ep.at_tcb htZ hkt) hbd
  have hns : stOf (L.mem s) nn ≠ obj.NTFN_ACTIVE :=
    stOf_not_activeA (J.ntfn.at_ntfn hnn hkn).obj (fun b e => by simp [isActive, e] at hna)
  -- FL4: `receive_ipc` after the reply cap: the SC return, then the endpoint dispatch
  set σ' : State Unit := blkRecvA UW (specPtr t) (specPtr p) x { xt with tcbSchedContext := none } with hσ'
  have body : rcvBodyA st ar s a t p true 0#u64 ⦃ r => r.2 = a ∧ ∃ (s1 : S) (xs : List U64),
      MFrA (st := st) Z m s s1 σ UW ∧ (∀ y ∈ xs, y ∈ Z.T) ∧ x.epQueue = xs.map specPtr ∧
      (∀ y ∈ xs, L.mem s (Notif.tBlockA y) = p) ∧ (∀ a ∈ x.epQueue, ∃ y, UW.kheap a = some (.tcb y)) ∧
      receiveIpcBlocked (Z := Unit) true (specPtr t) (specPtr p) none UW = ({((), σ')}, False) ∧
      EpStateRel Z.T E Rp Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
      WritesIn st s r.1 (BlkRecvFpA (fun σ s => MWrA (st := st) Z m σ s) σ s t p xs) ⦄ := by
    rw [rcvReturningA (st := st) (ar := ar) s a t p nn 0#u64 hz.1 hz.2 hns]
    refine WP.spec_bind (maybeReturnIpcA J.sr J.ipcPlace J.iplaced.e J.iplaced.n hcm J.ntfn J.ep hnn htZ
      hRun.2.1.2) ?_
    rintro s1 ⟨σU, Q, h, H1, HN1, HE1, F⟩
    have eσU : σU = UW := single_outA (h.symm.trans eU)
    subst eσU
    have hSR1 : IpcSchedRelA st Z m κ s1 UW := ⟨Q, Z.R, H1⟩
    have hx1 := HE1.at_ep hp hk1
    obtain ⟨xs, hQ, hxs, hbq⟩ := hx1.queue
    have hxsT : ∀ y ∈ xs, y ∈ Z.T := fun y hy => hQ.mem y hy
    have hq1 : ∀ a ∈ x.epQueue, ∃ y, UW.kheap a = some (.tcb y) := by
      intro a ha
      rw [hxs] at ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, -⟩ := HE1.tcb u (hxsT u hu)
      exact ⟨y, hy⟩
    have hmq1 : ∀ y ∈ x.epQueue, ∃ z, UW.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf UW y := fun y hy => by
      obtain ⟨z, hz⟩ := hq1 y hy
      refine ⟨z, hz, ?_⟩
      simp [prioOf, Fl4Spec.optMapSome, Fl4Spec.optMap, tcbsOf, tcbsOfKh, tcbOf, hz]
    have htq1 : specPtr t ∉ x.epQueue :=
      not_queued_codeA HE1 htZ hkt1 (runnable_codeA hRun1.1) p hp x hk1
    have hsort1 := prioSorted_of_specA J.iplaced.e.tcb HE1 hx1
      (sorted1.1 (specPtr p) ⟨p, hp, rfl⟩ x hk1)
    have bd := wait_for_sender_blockA (st := st) hO hF J.iplaced.e s1 UW HE1 hSR1 htZ hkt1 hRun1 hp hk1 hcb hsort1
      0#u64 (rep := optRef 0#u64) rfl (fun h => absurd optRef_zero h)
    have nw := wait_for_sender_block_narrowA (st := st) hO hF J.iplaced.e s1 UW HE1 hSR1 htZ hkt1 hRun1 hp hk1 hQ
    obtain ⟨s2, ew, ⟨σ2, hspec, E2, SR2, -⟩, w⟩ := exists_of_specA (WP.spec_and bd nw)
    have hspecB := blkRecv_specA hk1 hkt1 htq1 hcb hmq1
    rw [optRef_zero, hspecB] at hspec
    have eσ : σ2 = σ' := by
      have h : ((), σ2) ∈ ({((), σ')} : Set (Unit × State Unit)) := by
        rw [(Prod.mk.inj hspec).1]; exact Set.mem_singleton _
      exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
    subst eσ
    have hB : ∀ y ∈ xs, L.mem s (Notif.tBlockA y) = p := fun y hy => by
      rw [← (hbq y hy).1]
      symm
      have hya := J.iplaced.e.tcb y (hxsT y hy)
      exact F.wr.mem_eq (Endp.a_blk hya).1 (J.tcbWord_offMwrA (hxsT y hy) (K := 3336#u64) (by simp) (by simp))
    have wC : WritesIn st s s2 (BlkRecvFpA (fun σ s => MWrA (st := st) Z m σ s) σ s t p xs) :=
      (F.wr.trans w).mono fun b hb => by
        rcases hb with h | ((h | h | h) | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (mwr_back (Z := Z) (Z' := Z) rfl rfl F.sz F.wr.1 h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have hdisp : rcvDispA st ar s1 a t p true 0#u64 ⦃ q => q = (s2, a) ⦄ := by
      have hwait : (do
          let s3 ← endpoint.wait_for_sender st s1 t p true 0#u64
          ok (s3, a)) ⦃ q => q = (s2, a) ⦄ := by
        rw [ew, bind_ok]
        exact (WP.spec_ok _).2 rfl
      unfold rcvDispA
      step with obj.Ep.state.spec as ⟨st0, hst0'⟩
      rw [epState_eq] at hst0'
      cases x with
      | idleEP =>
        rw [hx1.1] at hst0'
        subst hst0'
        rw [if_pos ep_state_vals.1.symm]
        exact hwait
      | recvEP q =>
        rw [hx1.1] at hst0'
        subst hst0'
        rw [if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.2.symm]
        exact hwait
      | sendEP q => simp [CanBlockA] at hcb
    refine WP.spec_mono hdisp fun q hq => ?_
    subst hq
    exact ⟨rfl, s1, xs, F, hxsT, hxs, hB, hq1, hspecB, E2, SR2, wC⟩
  obtain ⟨⟨s2, a2⟩, ew, ea, s1, xs, F, hxsT, hxs, hB, hq1, hspecB, E2, SR2, wC⟩ := spec_existsA body
  simp only at ea E2 SR2 wC
  subst a2
  obtain ⟨Q2, Rl, sr2⟩ := SR2
  have hipc : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true .Null =
      ok (s2, a) := by
    have h : endpoint.receive_ipc st ar s a t (.Endpoint p badge send true grant grantReply) true .Null ⦃ q =>
        q = (s2, a) ⦄ := by
      rw [receive_ipc_eqA]
      refine WP.spec_bind (take_reply_plainA (R := Rp) (rc' := .nullCap)
        (Or.inl ⟨rfl, rfl, rfl⟩ : ReplyCapA Rp .Null .nullCap 0#u64) (fun _ h => by cases h)) ?_
      rintro q rfl
      show rcvBodyA st ar s a t p true 0#u64 ⦃ q => q = (s2, a) ⦄
      rw [ew]
      exact (WP.spec_ok _).2 rfl
    obtain ⟨q, hq', e⟩ := spec_existsA h
    rw [hq', e]
  have hfl : syscall.handle_recv st ar s a true false = ok (s2, a) := by
    unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
    exact hipc
  -- the spec: `handle_recv`
  have hSt := J.j.1.st
  have hV := J.j.1.cv
  have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
    rw [← r.regs cap_register, regIdxA_capA]; rfl
  have hrecv : ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr t)
      (absCapA (.Endpoint p badge send true grant grantReply)) true .nullCap σ).1 := by
    rw [show absCapA (.Endpoint p badge send true grant grantReply) =
      .endpointCap (specPtr p) badge.bv (rightsOfA send true grant grantReply) from rfl,
      receiveIpc_bodyA _ _ true (Or.inl ⟨rfl, rfl⟩ : SpecReplyPlainA σ (specPtr t) .nullCap none),
      specBodyReturningA' hkt hk hkn hbd hna eU, specDisp_waitA hcb, hspecB]
    exact Set.mem_singleton _
  have hmem : ((), σ') ∈ (handleRecv (Z := Unit) true false σ).1 := by
    have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
        ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
      rfl
    have hc0 : (lookupCap (Z := Unit) (specPtr t)
        (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := by
      have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
        (L.mem s (regWA t layout.reg.CAP))) hcap
      obtain ⟨e, he, hrel⟩ := l
      cases e with
      | error _ => exact hrel.elim
      | ok ac =>
        obtain rfl : ac = absCapA (.Endpoint p badge send true grant grantReply) :=
          (show absCapA (.Endpoint p badge send true grant grantReply) = ac from hrel.2).symm
        exact he
    rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
    apply mem_bindA.2
    refine ⟨(.ok (), σ'), ?_, rfl⟩
    have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
        (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
        ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
    rw [run_bind_okA hc1]
    dsimp only [absCapA]
    rw [if_pos (by simp [AllowRecv, rightsOfA])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_okA (run_returnOkA _ _)]
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact mem_bindA.2 ⟨((), σ'), hrecv, rfl⟩
  -- P1's walk
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have h : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  have hext : ∀ z ∈ (Aeneas.Std.Array.repeat 3#usize 0#u64).val, z ≠ 0#u64 → z ∈ OS := fun z hz hne => by
    exact absurd (by simpa [Aeneas.Std.Array.repeat] using hz) hne
  have D := J.decPreA (extra := Aeneas.Std.Array.repeat 3#usize 0#u64) hslot hext
  have Pz := J.toJStage3A.sysPlace hext hslot hcov
  have hH : H p = some .ep := J.utIpc.ep p hp
  have regs : RpPost st H Z.Cs OS Z.V ia ie Ac s s2 := by
    have walk := Fl4ProofsA64.P1.W7.R.ST.receive_ipc.rpw (st := st) (ar := ar) hA a t
      (.Endpoint p badge send true grant grantReply) true .Null p I J.core0 J.ko Pz (SW.start J.sys.sysl J.symL h) D.cb
      (by rcases J.runW with e | e | e <;> rw [e] <;>
            simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE])
      rfl hH
      (fun k hk' => by
        rw [hH] at hk'
        cases hk'
        exact ⟨slot, hslot, by rw [hsc]; exact names_ep⟩)
      (fun _ _ c => by cases c)
      (J.tcbs ▸ J.runVcpu) hnvm
    exact (post_of_okA (P := fun q => RpW st H Z.Cs OS Z.V ia ie Ac s q.1) walk hipc).post
  obtain ⟨bxi, sysl, symL, userOK, j7⟩ := J.toJStage3A.finRpA hA hPl rfl regs σ'
  -- the record over the composite step
  have B : RcvStepA UW σ' (specPtr t) (specPtr p) x { xt with tcbSchedContext := none } := blkRecvA_step hte
  have wI : WritesIn st s s2 (IpcFpA st Z E Rp Bf m σ s) := wC.mono fun b h => by
    have hta := J.iplaced.e.tcb t htZ
    have tw : ∀ (k : Nat), b.val = t.val + k → TWOffN k → IpcFpA st Z E Rp Bf m σ s b := fun k hv hk' =>
      Or.inl (Or.inr (Or.inr (Or.inl ⟨t, htZ, Or.inl (twf_ofA k hv hk')⟩)))
    rcases h with (c | c | c) | c | c | ⟨v, hv, c⟩
    · exact tw 3328 c (by unfold TWOffN; omega)
    · exact tw 3336 c (by unfold TWOffN; omega)
    · exact tw 3360 c (by unfold TWOffN; omega)
    · exact Or.inr c
    · exact Or.inl (Or.inl ⟨p, hp, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases List.mem_cons.1 hv with rfl | hv
        exacts [htZ, hxsT v hv]
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
  have wN : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h))
  have wI' : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI.mono fun _ => Or.inl
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have hti : specPtr t ≠ σ.idleThread := hidle
  have K1 : SIKA σ.idleThread M (fun _ => False) true σ UW := (preschedA_sikaA hr').trans (unbWait_sikaA hNT hktp hksp hti hsi P.noSw)
  have K2 : SIKA σ.idleThread M (fun _ => False) false UW σ' := B.sika hkt1 hk1 rfl
  have K : SIKA σ.idleThread M (fun _ => False) true σ σ' := K1.trans K2.upTo
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [h, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at hs <;> cases hs
  have sinv : SInvXA σ' m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => J.swCur u hu h) notM
      (fun h => hRun.2.2.2 h.symm) ?_ (fun _ h => h.elim) (fun _ h => h.elim)
      (fun y hy => by rw [show y = specPtr t from hy]; exact hRun.2.1.2) (J.sidle.rdyA J.sinv)
      (K.mfA J.sinv fun q hq x hx => by
        rw [show q = specPtr t from hq, hkt] at hx; cases hx
        exact fun hf => by have h0 := FaultStA.notRun hf; rw [hRun.1] at h0; cases h0)
    intro y hy dm pr
    rw [show y = specPtr t from hy]
    exact hRun.2.1.1 dm pr
  have wk := J.toJStage3A.ntfnWait_rcvA (s' := s2) htZ hp hxsT hB wC
  have ntfn := J.toJStage3A.ntfn_ipcMA wI' K E2 wk (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, hkt] at hy
    cases hy
    rcases hrunS with e | e <;> rw [e] at h <;> cases h) (fun u hu hm y hy q h => by
    rw [show specPtr u = specPtr t from hm, B.atT] at hy
    cases hy
    cases h)
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := fun u _ hu => by
    rw [specPtr_inj (show specPtr u = specPtr t from hu)]; exact hnvm
  have ssz1 : SSzA σ UW := fun q y k h => by
    by_cases e : q = sc
    · rw [e] at h ⊢
      rw [hks1] at h; cases h
      exact ⟨xs0, hks0⟩
    · have e2 : q ≠ specPtr t := fun e' => by rw [e', hkt1] at h; cases h
      exact ⟨y, by rw [← show UW.kheap q = σ.kheap q from (unbWait_keepA hNT e2 e).trans (congrFun P.kh q)]; exact h⟩
  have ssz2 : SSzA UW σ' := fun q y k h => by
    have e1 : q ≠ specPtr t := fun e' => by rw [e', B.atT] at h; cases h
    have e2 : q ≠ specPtr p := fun e' => by rw [e', B.atE] at h; cases h
    exact ⟨y, by rw [← B.far q e1 e2]; exact h⟩
  have ssz : SSzA σ σ' := ssz1.trans ssz2
  have HS : SpecSchedA σ σ' := (P.spec.trans (unbWait_specSchedA hNT hktp hksp)).trans (B.specSched hkt1 hk1)
  have Qb := B.qblk sorted1 hkt1 hk1 hq1
  have Qk : QBlkA (specPtr '' E) (specPtr '' N) σ σ' :=
    ⟨Qb.sorted, fun h => Qb.act (Qu.act h), fun p' y hp' => by
      obtain ⟨x4, h4, a4⟩ := Qb.rt p' y hp'
      obtain ⟨x0, h0, a0⟩ := Qu.rt p' x4 h4
      exact ⟨x0, h0, fun h => a4 (a0 h)⟩, Qu.dom.trans Qb.dom⟩
  have sv1 : SchedValidA UW := unbWait_schedValidA hNT hktp hksp (preschedA_schedValidA J.schedValid)
    (fun d pr => P.notin _ hRun.2.1.1 (fun h => J.noSelf (by rw [← ct] at h; exact h)) d pr)
    (fun h => hRun.2.1.2 (P.rls ▸ h))
  have sv : SchedValidA σ' := B.schedValid sv1 hkt1 hk1 (fun sc' h => by cases h)
  have keepS : ∀ q y k, σ.kheap q = some (.schedContext y k) → ∃ y', σ'.kheap q = some (.schedContext y' k) ∧
      y'.scReplies = y.scReplies := fun q y k h => by
    by_cases e : q = sc
    · rw [e] at h ⊢
      rw [hks0] at h; cases h
      exact ⟨{ xs0 with scTcb := none }, by rw [B.far sc hNT (Ne.symm hpS)]; exact hks1, rfl⟩
    · have e2 : q ≠ specPtr t := fun e' => by rw [e', hkt] at h; cases h
      have e3 : q ≠ specPtr p := fun e' => by rw [e', hk] at h; cases h
      exact ⟨y, by rw [B.far q e2 e3, show UW.kheap q = σ.kheap q from (unbWait_keepA hNT e2 e).trans (congrFun P.kh q)]; exact h, rfl⟩
  have reply := J.toJStage3A.reply_ipcGA wI
    (fun c _ y k h => by
      obtain ⟨y', h2, e⟩ := keepS _ y k h
      exact ⟨y', k, h2, e⟩)
    (fun r' _ y h => by
      have e1 : specPtr r' ≠ specPtr t := fun e' => by rw [e', B.atT] at h; cases h
      have e2 : specPtr r' ≠ specPtr p := fun e' => by rw [e', B.atE] at h; cases h
      rw [B.far _ e1 e2] at h
      rcases unbWait_casesA hNT h with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, h0⟩
      · cases c
      · cases c
      · exact ⟨y, by rw [P.kh] at h0; exact h0, rfl⟩)
  have J2 := J.toJStage3A.of_ipcStepUSA (Q := Q2) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN
    HS ssz Qk (fun _ _ => by
      show σ'.machineState.underlyingMemory _ = σ.machineState.underlyingMemory _
      rw [B.machine]; exact congrFun (congrArg (fun z => z.underlyingMemory) P.mach) _) (fun _ _ => rfl) bxi sysl symL userOK j7 sr2 E2 ntfn reply J.deadExt.reply K.ipcKeep
    (J.toJStage3A.tw_ipcA wI') sinv (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.toJStage3A.runVcpu_ipcA wI' K E2 hMv)
    (J.toJStage3A.blkQ_recvA htZ hp B K E2 wk) sv
  have hcur : σ'.curThread = σ.curThread := B.curThread.trans P.cur
  refine ⟨s2, a, σ', hfl, hmem, ⟨xt, sc, xs0, ns0, hkc, hst0, hks0, by rw [ct]⟩, A64RelS3.ofJ J2 ?bo,
    curW_keptA J.toJStage3A J2 hcur, ?bo⟩
  have act' : σ'.schedulerAction = .chooseNewThread := by rcases B.act with h | h <;> exact h
  refine J.body.step (σ' := σ') (fun u e => by rw [act'] at e; cases e)
    (by show σ'.curTime = _; rw [B.frame]; exact P.time)
    (by show σ'.machineState.lastMachineTime = _; rw [B.frame]; exact congrArg _ P.mach) hcur
    (by show σ'.curSc = _; rw [B.frame]; exact P.csc) (by show σ'.consumedTime = _; rw [B.frame]; exact P.con)
    (fun _ _ _ _ _ h => by rw [B.releaseQueue] at h; exact P.rls ▸ h)
    (fun y' k' hz => ?_) (fun h => absurd h (by rw [act']; intro c; cases c))
  rcases B.cases hz with ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, -, h0⟩
  · cases c
  · cases c
  · rcases unbWait_casesA hNT h0 with ⟨-, c⟩ | ⟨e, c⟩ | ⟨-, -, h00⟩
    · cases c
    · cases c
      exact ⟨xs0, by rw [e]; exact hks0, rfl, rfl, Or.inr rfl⟩
    · exact ⟨y', by rw [P.kh] at h00; exact h00, rfl, rfl, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- **`RecvPreA.recvBlockUnbA` at a syscall entry** (no switch pending: the enqueue is the identity). -/
theorem JSyscallA.recvBlockUnbA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot : U64} {send grant grantReply : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true false σ
      (fun σ' => ∃ y sc xs ns, σ.kheap σ.curThread = some (.tcb y) ∧ y.tcbSchedContext = some sc ∧
        σ.kheap sc = some (.schedContext xs ns) ∧
        σ' = blkRecvA (unbWaitA σ σ.curThread sc xs ns y) σ.curThread (specPtr p) x
          { y with tcbSchedContext := none }) := by
  have h := RecvPreA.recvBlockUnbA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hp hk hcb hbn
  rw [preschedA_noswitchA J.noSwitch] at h
  exact h

/-- **`BndOKA` without its blocking clause splits into the two blocking arms**: a bound inactive notification
either keeps the receiver's SC out of `maybe_return_sc` (`BndOKA ... true`, `recvBlockA`) or holds it (`BndUnbA`,
`recvBlockUnbA`). So the blocking arms need only `BndOKA ... false` and this dispatcher. -/
theorem JStage3A.bndOK_blockA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    (hcm : m.curCore < fl4A64Platform.numNodes) {xt : Tcb} {t : U64} (ht : t ∈ Z.T)
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (h : BndOKA N (L.mem s) σ t xt false) :
    BndOKA N (L.mem s) σ t xt true ∨ BndUnbA N σ xt := by
  rcases h with hb | ⟨nn, hn, hb, hx⟩
  · exact Or.inl (Or.inl hb)
  · obtain ⟨xn, hkn, -⟩ := J.ntfn.ntfn nn hn
    obtain ⟨hna, -⟩ := hx xn hkn
    by_cases hc : xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none
    · obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.1 hc.2
      exact Or.inr ⟨nn, hn, xn, sc, hb, hkn, hna, hsc, hc.1.symm.trans hsc⟩
    · refine Or.inl (Or.inr ⟨nn, hn, hb, fun xn' hk' => ?_⟩)
      obtain rfl : xn' = xn := by
        rw [hkn] at hk'; exact (KernelObject.notification.inj (Option.some.inj hk')).symm
      refine ⟨hna, fun _ => ⟨hc, ?_⟩⟩
      by_cases h0 : L.mem s (nScA nn) = 0#u64
      · exact Or.inl h0
      · refine Or.inr fun e => hc ?_
        obtain ⟨z, hz, hzs⟩ := notifScWord hn J.ntfn J.sr.inv hcm
        obtain ⟨y, hy, hys⟩ := J.sr.sch.tcb t ht
        rw [hkn] at hz; cases hz
        rw [hkt] at hy; cases hy
        have h1 : optScA m (L.mem s (nScSc nn)) = optScA m (L.mem s (scA t)) := by
          have : L.mem s (nScSc nn) = L.mem s (scA t) := e
          rw [this]
        refine ⟨hzs.trans (h1.trans hys.symm), ?_⟩
        intro hn0
        have h2 := hzs.symm.trans hn0
        unfold optScA at h2
        split_ifs at h2 with hh
        exact h0 hh

end

end

end Fl4ProofsA64.P3
