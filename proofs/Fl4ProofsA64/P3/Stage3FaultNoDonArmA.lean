/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **`handle_fault` to a waiting receiver that has its own SC** (the fault twin
of `JSyscallA.sendNoDonA`): a user or VM fault (`UsrFaultA`) whose handler endpoint holds a waiting receiver blocked
with a reply object and an SC, with grant or grant-reply. The reply is pushed (the faulted sender blocks on it),
nothing is donated, the receiver keeps its SC and runs, the reply stacks are unchanged.

* **`JSyscallA.faultNoDonA`**: the non-donating version of `JSyscallA.faultDonateA`.

[S] (scope selectors) the handler cap and the endpoint's state as in `FaultDonateCaseA`, `hrcv` (the receiver waits
with a reply object and has an SC).
[P] `ArchTotal`, `ArchPlat`, `hCs`, `h1` (`numNodes = 1`), `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3FaultArmA
import Fl4ProofsA64.P3.Stage3SendNoDonKeepA
import Fl4ProofsA64.P3.Stage3FaultNoDonKeepA
import Fl4ProofsA64.P3.Stage3SendFaultValidA
import Fl4ProofsA64.P3.Stage3IpcWakeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **A user or VM fault to a waiting receiver with a reply object and its own SC: a reply push, no donation** (module docstring). -/
theorem JSyscallA.faultNoDonA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fl4SpecA64.Fault} (F : UsrFaultA st (L.curW s) fe ty w0 w1 w2 f)
    (hOk : ∀ (rbo : Option ObjRef) (x : Tcb),
      FaultOKA (L := L) (faultWordsA st s (L.curW s) ty w0 w1 w2) (L.curW s) rbo x f)
    {p badge : U64} {sd rv g gr : Bool}
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False))
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hg : g = true ∨ gr = true)
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext ≠ none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨x, hkx, -⟩ := J.ep.tcb _ htZ
  have P := J.faultPcA F hkx
  have hscW : L.mem s (scA (L.curW s)) ≠ 0#u64 := J.cur.2
  have hprog := handle_fault_sendProgA (ar := ar) s a (L.curW s) F hcap hscW
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  have hr : runnable x.tcbState = true :=
    (runnable_iffA ((J.ep.at_tcb htZ hkx).st)).1 J.running
  set t := L.curW s with ht_def
  set s1 := faultWordsA st s t ty w0 w1 w2 with hs1
  set x1 : Tcb := { x with tcbFault := some f } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have w1' : WritesIn st s s1 (FaultWA t) := faultWords_wrG (st := st) J.sr.core.tcbs htZ s ty w0 w1 w2
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) → L.mem s1 (wa u K) = L.mem s (wa u K) :=
    fun u hu K k1 k2 k3 => w1'.mem_eq (field_aligned (J.sr.core.tcbs u hu) k1 k2)
      (not_faultWA hta (J.sr.core.tcbs u hu) k1 k3)
  have hkt : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [hσ1]
  have far : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp => by simp [hσ1, hp]
  have hft : x1.tcbFault = some f := rfl
  have ne1 : specPtr p ≠ specPtr t := fun e => by rw [e, hkx] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) := by rw [far _ ne1]; exact hk
  -- the receiver
  obtain ⟨hep2, xs, -, hq, hQ, hB⟩ := P.ep.at_ep hp hk1
  have hdx : d ∈ xs := by
    have : specPtr d ∈ xs.map specPtr := by rw [← hq]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hd : d ∈ Z.T := hQ.mem d hdx
  have hdst : (L.mem s1 (stA d)).val = 3 := (hB d hdx).1
  have hdb : L.mem s1 (Notif.tBlockA d) = p := (hB d hdx).2
  have hdb0 : L.mem s (Notif.tBlockA d) = p := by rw [← hdb]; exact (tw d hd 3336#u64 (by simp) (by simp) (by simp)).symm
  have hst0 : L.mem s (stA d) = L.mem s1 (stA d) := by
    rw [stA_eq]; exact (tw d hd _ (by simp) (by simp) (by simp)).symm
  obtain ⟨xd, hkd, rd⟩ := P.ep.tcb d hd
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (rd.st.symm.trans hdst)
  have hnb : tsCode x1.tcbState ≠ 3 := (runnable_codeA (show runnable x1.tcbState = true from hr)).1
  have htd : t ≠ d := fun h => by
    rw [← h, hkt] at hkd
    cases hkd
    exact hnb (by rw [hstd]; rfl)
  have hdt : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hkdσ : σ.kheap (specPtr d) = some (.tcb xd) := by rw [← far _ hdt]; exact hkd
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hdth : Z.th d = some .tcb := (P.sr.thT d).2 hd
  have hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1 :=
    fun rp h k hk => inUserFrame_updTcbA hkx _ (J.toJStage3A.bufFrameA hd hkdσ true rp h k hk)
  have hrep := J.toJStage3A.repOK_faultA hd hdt hkx (some f)
  have hoff := J.toJStage3A.slotOffEwA
  have RW := J.toJStage3A.faultRepA htZ ty w0 w1 w2
  have hidle : specPtr t ≠ σ.idleThread ∧ specPtr d ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hkx] at hy
      cases hy
      rw [show x.tcbState = .idleThreadState from hs] at hr
      exact absurd hr (by decide)
    · rw [← h, hkdσ] at hy; cases hy; rw [hstd] at hs; cases hs
  -- the receiver's reply object, the sender's SC
  obtain ⟨HRCV, er, rr, edd, hsr⟩ := hrcv xd hkdσ
  have hrep0 : rep = some rr := by
    have h := hstd.symm.trans hsr
    injection h
  subst hrep0
  have hrcvw := rd.recv _ _ _ hstd
  obtain ⟨-, hrr⟩ := optRef_some hrcvw.1
  have hRrp : L.mem s1 (tReplyA d) ∈ Rp := hrcvw.2 (by simp)
  set r : U64 := L.mem s1 (tReplyA d) with hr_def
  subst hrr
  have he' : e' = specPtr p := by
    have h := rd.blk e' (by rw [hstd]; rfl)
    rw [← h, hdb]
  subst he'
  obtain ⟨xr, hkr, hback⟩ := hrep xd hkd _ _ _ hstd
  have hnbr0 : L.mem s (stA (L.mem s (Endp.rTcbA r))) ≠ sched.TS_BLOCKED_ON_REPLY := by
    obtain ⟨yr, hyr, er⟩ := P.ep.reply r hRrp
    rw [hkr] at hyr
    cases hyr
    rw [hback] at er
    have eT : L.mem s (Endp.rTcbA r) = d := by
      rw [show Endp.rTcbA r = wa r layout.reply.TCB from rfl,
        ← RW r hRrp layout.reply.TCB (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])]
      exact specPtr_inj (optRef_some er.symm).2
    rw [eT, hst0]
    intro h
    rw [h] at hdst
    revert hdst
    unfold sched.TS_BLOCKED_ON_REPLY
    simp
  have hri : ReplyIsolatedA (L.mem s1) Z.C stack r := by
    obtain ⟨i1, i2, i3⟩ := J.toJStage3A.replyIsolatedA hRrp hnbr0
    exact ⟨i1, (RW r hRrp layout.reply.NEXT (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])).trans i2,
      (RW r hRrp layout.reply.PREV (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])).trans i3⟩
  set sc : U64 := L.mem s1 (scA t) with hsc_def
  have hscs : sc = L.mem s (scA t) := by rw [hsc_def, scA_eq]; exact tw t htZ _ (by simp) (by simp) (by simp)
  have hsc0 : sc ≠ 0#u64 := by rw [hscs]; exact hscW
  have hscC : sc ∈ Z.C := P.sr.rest.scMem t htZ hsc0
  have htSc : x1.tcbSchedContext = some (scNameA m sc) := by
    rw [Endp.schedTcbScA P.sr htZ hkt, ← hsc_def, optScA, if_neg hsc0]
    rfl
  have hDon : DonA σ1 (specPtr t) x1 := by
    intro sc' hsc'
    obtain ⟨y, k, hy, hb⟩ := P.sr.inv.back (specPtr t) x1 sc' hkt hsc'
    refine ⟨fun h => ?_, fun y' k' hy' => by rw [hy] at hy'; cases hy'; exact hb⟩
    obtain ⟨x0, yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
    rw [h, far _ (fun e => by rw [e, hkx] at hyi; cases hyi), hyi] at hy
    cases hy
    exact hidle.1 (Option.some.inj (hb.symm.trans hti))
  have hni : NotIdleScA m (scNameA m sc) := by
    have h1' : scNameA m sc ≠ idleScPtr := (hDon _ htSc).1
    refine ⟨h1', fun c hc' e => ?_⟩
    have hcc : c = m.curCore := by
      have a : c < 1 := h1 ▸ hc'
      have b : m.curCore < 1 := h1 ▸ hc
      exact (Nat.lt_one_iff.1 a).trans (Nat.lt_one_iff.1 b).symm
    rw [hcc] at e
    unfold scNameA at e h1'
    split_ifs at e h1' with g
    · exact h1' rfl
    · exact g e
  have affE : ∀ u ∈ Z.T, L.mem s1 (affA u) = L.cpu s1 := fun u hu => by
    rw [show L.cpu s1 = L.cpu s from w1'.2.1]
    have x := hCs _ (P.sr.core.aff u hu)
    have y := hCs _ J.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hRun : SndRunA σ1 (specPtr t) x1 :=
    J.sndRunA hCs h1 (show runnable x1.tcbState = true from hr) (fun dm pr hm => by
      refine J.sinv.ctQ J.act dm pr ?_
      rw [ct]
      exact hm) rfl rfl hidle.1
  have hal := J.toJStage3A.bufAlign0A hd hkdσ true
  have hdsc := HRCV
  have hrl : specPtr d ∉ σ1.releaseQueue := fun h => by
    obtain ⟨y, hy, hr'⟩ := P.sr.run.2 _ h
    rw [hkd] at hy
    cases hy
    rw [hstd] at hr'
    cases hr'
  have hRBd : RelIfBoundSc σ1 (specPtr d) := P.sr.rd _ _ hkd (Or.inr (Or.inr (Or.inr ⟨_, _, _, hstd⟩)))
  have hRel := relIfBoundSc_noDonPushFA (st := st) P.sr.place s1 P.rel P.cv hdth hk1
    (epDeq (.recvEP (specPtr d :: q)) (specPtr d)) hkt hkd hft hal hdsc hrl hRBd badge.bv g (specPtr r)
  have pd := send_ipc_recv_pushNoDon_fpA (st := st) (ar := ar) a P.sr J.ipcPlace J.iplaced.e P.ep P.reply
    P.sr.place P.rel P.cv P.bufCover P.bufNative hoff htZ hkt hRun hp hk1 hd hkd hu hrep badge g
    gr true false (Or.inr ⟨f, hft, hOk _ _⟩) (sc := sc) (r := r) hsc0 hRrp hri rfl hdsc (affE d hd) hni hstd
    (Or.inr (by rw [hft]; simp)) hg hRel
  obtain ⟨⟨s2, a2⟩, eb, ⟨ha2, σ2, hspecI, E2, ⟨Q, Rl, sr2⟩, rs2, wD⟩⟩ := exists_of_specA pd
  simp only at ha2 eb E2 sr2 rs2 wD
  subst ha2
  have hmem : ((), σ2) ∈ (sendIpc (Z := Unit) true false badge.bv g gr true (specPtr t) (specPtr p) σ1).1 := by
    rw [hspecI]; exact Set.mem_singleton _
  have hp2 := hprog eb
  have hxsc : x.tcbSchedContext ≠ none := by
    rw [show x.tcbSchedContext = x1.tcbSchedContext from rfl, htSc]
    simp
  have hspec : ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 := by
    rw [ct]
    exact handleFault_sendA (σ1 := σ1) hkx hxsc (by rw [← ct]; exact hgc) (by rw [hσ1, hx1]) hmem
  -- the spec outcome's record facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr d with hNdef
  have K : SIKA σ.idleThread M Nq true σ1 σ2 :=
    sendIpc_recv_sikFA (M := M) (N := Nq) P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false
      badge.bv g gr true (Or.inr ⟨f, hft⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
      (fun _ => by rw [htSc]; simp) (fun c => by cases c) _ hmem
  have hact : ActTcbA σ1 (specPtr t) := by
    have h := (P.sv.act J.act (fun c => hidle.1 (ct ▸ c))).1
    obtain ⟨y, sc', ex, es, a'⟩ := h
    exact ⟨y, sc', ct ▸ ex, es, a'⟩
  have Qs : QSendA σ1 σ2 :=
    sendIpc_recv_qsA (i := σ.idleThread) (M := M) (N := Nq) P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal
      true false badge.bv g gr true (Or.inr ⟨f, hft⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
      (fun _ => by
        have h := hact
        obtain ⟨y, sc', ex, es, -⟩ := h
        rw [hkt] at ex
        cases ex
        rw [es]; simp) (fun _ => scActive_of_actTcbA hact hkt)
      (fun e' r dd h => by
        obtain ⟨xr, k, b⟩ := hrep xd hkd e' r dd h
        exact ⟨xr, k, by rw [b]; simp⟩) _ hmem
  have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σ1 σ2 :=
    sendIpc_recv_ufrFA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) _ hmem
  have sv : SchedValidA σ2 :=
    sendIpc_recv_schedValidFA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) hstd
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hg, by simp, rfl, hdt.symm, hdsc, hact⟩)))) P.sv
      (rqDomPrio_of_schedA P.sr) _ hmem
  have run : StIs (specPtr d) .running σ2 := sendIpc_recv_runningA hk1 true false badge.bv g gr true _ hmem
  have snt : StIs (specPtr t) (.blockedOnReply (specPtr r)) σ2 :=
    sendIpc_recv_faultPushA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false badge.bv g gr true hft
      (M := fun _ => True) trivial hdt.symm hstd hg _ hmem
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ2.kheap (specPtr u) = some (.tcb y) →
      epBlocked y.tcbState = none ∧ ∀ p, y.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu y hy
    rcases hu with h | h
    · rw [h] at hy
      rw [snt y hy]
      exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hy
      rw [run y hy]
      exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s2) :=
    J.toJStage3A.ntfnWait_sendXA (W := True) htZ htZ hp hd hdb0 ((w1'.trans wD).mono fun _ h =>
      h.elim Or.inr fun h => Or.inl (h.imp (J.toJStage3A.sendFp_faultA htZ _ ty w0 w1 w2)
        (Or.imp id fun c => ⟨t, htZ, c⟩)))
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) :=
    wD.mono fun _ h => donFpA_splitA J.sr.core.tcbs htZ hp hd h
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkx] at hy
      cases hy
      rw [show x.tcbState = .idleThreadState from hs] at hr
      exact absurd hr (by decide)
    · rw [h, hkdσ] at hy; cases hy; rw [hstd] at hs; cases hs
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · exact hnvm h
    · rw [hst0] at h; rw [h] at hdst; revert hdst; unfold sched.TS_RUNNING_VM; decide
  have hkrσ : σ.kheap (specPtr r) = some (.reply xr) := by
    rw [← far _ (fun e => by rw [e, hkt] at hkr; cases hkr)]; exact hkr
  have HDR : ∀ q' ∈ Rp, DeadA st OS .reply s q' → ∀ c ∈ Z.C, q' ∉ stack c :=
    fun q' hq' hdead c hc' hm => J.deadExt.reply q' hq' hdead c hc' hm
  have J2 := J.faultTailA hA hPl hCs h1 hkx hp2 wI K (Or.inl rfl) U2.1 U2.2.1 (fun h => QSendA.toBlk h Qs)
    (J.toJStage3A.specZero_of_recvBufA hd hkdσ U2.2.2) sr2 E2 (fun _ => rs2) HDR (NtfnWaitKeepA.toM wk)
    (fun u _ hu y hy p h => by
      rcases hu with e | e <;> rw [e] at hy
      · rw [hkx] at hy; cases hy; rw [h] at hr; exact absurd hr (by simp [runnable])
      · rw [hkdσ] at hy; cases hy; rw [hstd] at h; cases h)
    (fun u hu hm y hy => (after u hu hm y hy).2) (fun K13 => J.toJStage3A.blkQ_ipcXA K13 E2 wk after) sv notM
    (fun h => h.elim (fun h => hidle.1 h.symm) fun h => hidle.2 h.symm)
    (fun y hy dm pr hm => by
      rcases hy with rfl | rfl
      · exact J.sinv.ctQ J.act dm pr (ct ▸ hm)
      · obtain ⟨z, hz, hr'⟩ := J.sinv.rq dm pr _ hm
        rw [hkdσ] at hz; cases hz; rw [hstd] at hr'; cases hr')
    (fun y hy => by
      cases hy
      exact ⟨fun h => hdt (h.trans ct), hidle.2, fun c hc' h => notM c hc' (Or.inr h),
        fun z hz => by rw [run z hz]; rfl⟩)
    (fun y hy => by cases hy; exact ⟨xd, hkdσ⟩)
    (fun y hy hr' => by
      rcases hy with rfl | rfl
      · exact hRun.2.1.2 hr'
      · obtain ⟨x', hx, hrn⟩ := J.sinv.rlsRun _ hr'; rw [hkdσ] at hx; cases hx; rw [hstd] at hrn; cases hrn)
    (fun q hq y hy hf => by
      rcases hq with rfl | rfl
      · rw [snt y hy]; exact Or.inr (Or.inl ⟨_, rfl⟩)
      · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
        rw [hkd] at hx0; cases hx0
        exact absurd (g.fault.trans (FaultStOkA.none J.sinv.faultSt hkdσ (by
          rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf)
    hMv
  have hwake : Sched.WakeEndA σ σ2 := by
    have E3 := Sched.sendIpc_recv_endA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) hstd
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hg, by simp, rfl, hdt.symm, hdsc, hact⟩))))
      P.sv (rqDomPrio_of_schedA P.sr) J.noSwitch hDon hidle.1 hidle.2 _ hmem
    have B : Sched.BLA σ1 σ2 := Sched.sendIpc_recv_blFA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false
      badge.bv g gr true (Or.inr ⟨f, hft⟩) _ hmem
    have B0 : Sched.BLA σ σ1 := Sched.BLA.tcbW hkx
    refine ⟨PreO.trans B0 B, E3.1, fun hres => absurd hres (E3.2 ⟨show σ1.curThread = specPtr t from ct, Or.inr (by rw [hft]; simp)⟩)⟩
  exact ⟨σ2, s2, hspec, hp2, hwake, Q, Rl, J2⟩

end

end

end Fl4ProofsA64.P3
