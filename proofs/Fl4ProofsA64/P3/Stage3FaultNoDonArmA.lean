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
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨x, hkx, -⟩ := J.ep.tcb _ htZ
  have J1 := J.of_setFaultA hA hPl hCs h1 F hkx
  have w1' : WritesIn st s (faultWordsA st s (L.curW s) ty w0 w1 w2) (FaultWA (L.curW s)) :=
    faultWords_wrG (st := st) J.sr.core.tcbs htZ s ty w0 w1 w2
  have hsc0' : L.mem s (scA (L.curW s)) ≠ 0#u64 := J.cur.2
  have hprog := handle_fault_sendProgA (ar := ar) s a (L.curW s) F hcap hsc0'
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  have hr : runnable x.tcbState = true :=
    (runnable_iffA ((J.ep.at_tcb htZ hkx).st)).1 J.running
  generalize hs1 : faultWordsA st s (L.curW s) ty w0 w1 w2 = s1 at J1 w1' hprog hOk
  set t := L.curW s with ht_def
  set x1 : Tcb := { x with tcbFault := some f } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have kb1 : L.ksb s1 = L.ksb s := w1'.1
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) → L.mem s1 (wa u K) = L.mem s (wa u K) :=
    fun u hu K k1 k2 k3 => w1'.mem_eq (field_aligned (J.sr.core.tcbs u hu) k1 k2)
      (not_faultWA hta (J.sr.core.tcbs u hu) k1 k3)
  have wS : WritesIn st s s1 (SchedStepNWA (st := st) N E Rp Z m σ s) := w1'.mono fun b hb => by
    obtain ⟨K, hK, rfl⟩ := faultWA_eq hb
    refine Or.inl (Or.inr (tcbStepWA_of_off J.sr.core.tcbs htZ K.val ?_ ?_ ?_ ?_
      (field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)))) <;>
      rcases hK with rfl | rfl | rfl | rfl <;> simp
  have osk1 : OSKeep st OS s s1 := J.toJStage3A.osKeep_stepNA wS
  have hkt : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [hσ1]
  have hft : x1.tcbFault = some f := rfl
  have ne1 : specPtr p ≠ specPtr t := fun e => by rw [e, hkx] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) := by
    rw [hσ1, updK_kheap, Function.update_of_ne ne1]; exact hk
  -- the receiver
  obtain ⟨hep2, xs, -, hq, hQ, hB⟩ := J1.ep.at_ep hp hk1
  have hdx : d ∈ xs := by
    have : specPtr d ∈ xs.map specPtr := by rw [← hq]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hd : d ∈ Z.T := hQ.mem d hdx
  have hdst : (L.mem s1 (stA d)).val = 3 := (hB d hdx).1
  have hdb : L.mem s1 (Notif.tBlockA d) = p := (hB d hdx).2
  obtain ⟨xd, hkd, rd⟩ := J1.ep.tcb d hd
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (rd.st.symm.trans hdst)
  have hnb : tsCode x1.tcbState ≠ 3 := (runnable_codeA (show runnable x1.tcbState = true from hr)).1
  have htd : t ≠ d := fun h => by
    rw [← h, hkt] at hkd
    cases hkd
    exact hnb (by rw [hstd]; rfl)
  have hdt : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hkdσ : σ.kheap (specPtr d) = some (.tcb xd) := by
    rw [← hkd, hσ1, updK_kheap, Function.update_of_ne hdt]
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J1.j.1.sch.core]; exact hCs _ J1.j.1.sch.cpuCs
  have hdth : Z.th d = some .tcb := (J1.sr.thT d).2 hd
  have hu := J1.bufFrameA hd hkd true
  have hrep := J1.repOKA hd
  have hoff := J1.slotOffEwA
  have hidle : specPtr t ≠ σ1.idleThread ∧ specPtr d ≠ σ1.idleThread := by
    obtain ⟨y, hy, hs⟩ := J1.sinv.idleTcb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hkt] at hy
      cases hy
      rw [show x.tcbState = .idleThreadState from hs] at hr
      exact absurd hr (by decide)
    · rw [← h, hkd] at hy; cases hy; rw [hstd] at hs; cases hs
  -- the receiver's reply object, the sender's SC, the donation's side conditions
  obtain ⟨hdsc, er, rr, edd, hsr⟩ := hrcv xd hkdσ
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
  have hnbr : L.mem s1 (stA (L.mem s1 (Endp.rTcbA r))) ≠ sched.TS_BLOCKED_ON_REPLY := by
    obtain ⟨yr, hyr, er⟩ := J1.ep.reply r hRrp
    rw [hkr] at hyr
    cases hyr
    rw [hback] at er
    rw [specPtr_inj (optRef_some er.symm).2]
    intro h
    rw [h] at hdst
    revert hdst
    unfold sched.TS_BLOCKED_ON_REPLY
    simp
  have hri := J1.replyIsolatedA hRrp hnbr
  set sc : U64 := L.mem s1 (scA t) with hsc_def
  have hscs : sc = L.mem s (scA t) := by rw [hsc_def, scA_eq]; exact tw t htZ _ (by simp) (by simp) (by simp)
  have hsc0 : sc ≠ 0#u64 := by rw [hscs]; exact hsc0'
  have hscC : sc ∈ Z.C := J1.sr.rest.scMem t htZ hsc0
  have htSc : x1.tcbSchedContext = some (scNameA m sc) := by
    rw [Endp.schedTcbScA J1.sr htZ hkt, ← hsc_def, optScA, if_neg hsc0]
    rfl
  have hDon : DonA σ1 (specPtr t) x1 := by
    intro sc' hsc'
    obtain ⟨y, k, hy, hb⟩ := J1.sr.inv.back (specPtr t) x1 sc' hkt hsc'
    refine ⟨fun h => ?_, fun y' k' hy' => by rw [hy] at hy'; cases hy'; exact hb⟩
    obtain ⟨x0, yi, ki, -, -, hyi, hti⟩ := J1.sinv.idleSc
    rw [h, hyi] at hy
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
    have x := hCs _ (J1.sr.core.aff u hu)
    have y := hCs _ J1.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hRun : SndRunA σ1 (specPtr t) x1 :=
    J.sndRunA hCs h1 (show runnable x1.tcbState = true from hr) (fun dm pr hm => by
      refine J.sinv.ctQ J.act dm pr ?_
      rw [ct]
      exact hm) rfl rfl hidle.1
  have hal := J1.bufAlign0A hd hkd true
  have hrl : specPtr d ∉ σ1.releaseQueue := fun h => by
    obtain ⟨y, hy, hr'⟩ := J1.sr.run.2 _ h
    rw [hkd] at hy
    cases hy
    rw [hstd] at hr'
    cases hr'
  have hRBd : RelIfBoundSc σ1 (specPtr d) := J1.sr.rd _ _ hkd (Or.inr (Or.inr (Or.inr ⟨_, _, _, hstd⟩)))
  have hRel := relIfBoundSc_noDonPushFA (st := st) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1
    (epDeq (.recvEP (specPtr d :: q)) (specPtr d)) hkt hkd hft hal hdsc hrl hRBd badge.bv g (specPtr r)
  have pd := send_ipc_recv_pushNoDon_fpA (st := st) (ar := ar) a J1.sr J1.ipcPlace J1.iplaced.e J1.ep J1.reply
    J1.sr.place J1.j.1.st J1.j.1.cv J1.bufCover J1.bufNative hoff htZ hkt hRun hp hk1 hd hkd hu hrep badge g
    gr true false (Or.inr ⟨f, hft, hOk _ _⟩) (sc := sc) (r := r) hsc0 hRrp hri rfl hdsc (affE d hd) hni hstd
    (Or.inr (by rw [hft]; simp)) hg hRel
  obtain ⟨⟨s2, a2⟩, eb, ⟨ha2, σ2, hspecI, E2, ⟨Q, Rl, sr2⟩, rs2, wD⟩⟩ := exists_of_specA pd
  simp only at ha2 eb E2 sr2 rs2 wD
  subst ha2
  have hmem : ((), σ2) ∈ (sendIpc (Z := Unit) true false badge.bv g gr true (specPtr t) (specPtr p) σ1).1 := by
    rw [hspecI]; exact Set.mem_singleton _
  have hp2 := hprog eb
  have P1 := J.faultRpA hA hPl hp2
  have hxsc : x.tcbSchedContext ≠ none := by
    rw [show x.tcbSchedContext = x1.tcbSchedContext from rfl, htSc]
    simp
  have hspec : ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 := by
    rw [ct]
    exact handleFault_sendA (σ1 := σ1) hkx hxsc (by rw [← ct]; exact hgc) (by rw [hσ1, hx1]) hmem
  -- the spec outcome's record facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr d with hNdef
  have K : SIKA σ1.idleThread M Nq true σ1 σ2 :=
    sendIpc_recv_sikFA (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal true false
      badge.bv g gr true (Or.inr ⟨f, hft⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
      (fun _ => by rw [htSc]; simp) (fun c => by cases c) _ hmem
  have hact : ActTcbA σ1 (specPtr t) := by
    have h := (J1.schedValid.act J.act (fun c => hidle.1 (ct ▸ c))).1
    obtain ⟨y, sc', ex, es, a'⟩ := h
    exact ⟨y, sc', ct ▸ ex, es, a'⟩
  have Qs : QSendA σ1 σ2 :=
    sendIpc_recv_qsA (i := σ1.idleThread) (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal
      true false badge.bv g gr true (Or.inr ⟨f, hft⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
      (fun _ => by
        have h := hact
        obtain ⟨y, sc', ex, es, -⟩ := h
        rw [hkt] at ex
        cases ex
        rw [es]; simp) (fun _ => scActive_of_actTcbA hact hkt)
      (fun e' r dd h => by
        obtain ⟨xr, k, b⟩ := J1.repOKA hd xd hkd e' r dd h
        exact ⟨xr, k, by rw [b]; simp⟩) _ hmem
  have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σ1 σ2 :=
    sendIpc_recv_ufrFA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) _ hmem
  have hact : ActTcbA σ1 (specPtr t) := by
    have h := (J1.schedValid.act J.act (fun c => hidle.1 (ct ▸ c))).1
    obtain ⟨y, sc', ex, es, a'⟩ := h
    exact ⟨y, sc', ct ▸ ex, es, a'⟩
  have sv : SchedValidA σ2 :=
    sendIpc_recv_schedValidFA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) hstd
      (Or.inr (Or.inr (Or.inr ⟨Or.inr (by rw [hft]; simp), hg, by simp, rfl, hdt.symm, hdsc, hact⟩))) J1.schedValid
      J1.rqDomPrioA _ hmem
  have run : StIs (specPtr d) .running σ2 := sendIpc_recv_runningA hk1 true false badge.bv g gr true _ hmem
  have snt : StIs (specPtr t) (.blockedOnReply (specPtr r)) σ2 :=
    sendIpc_recv_faultPushA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal true false badge.bv g gr true hft
      (M := fun _ => True) trivial hdt.symm hstd hg _ hmem
  have hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ1.kheap (specPtr u) = some (.tcb y) → (y = x1 ∨ y = xd) := by
    intro u _ hu y hy
    rcases hu with h | h
    · rw [h, hkt] at hy; cases hy; exact Or.inl rfl
    · rw [h, hkd] at hy; cases hy; exact Or.inr rfl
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
  have wk : NtfnWaitKeepA Z.T N (L.mem s1) (L.mem s2) :=
    J1.ntfnWait_sendA (W := True) htZ hp hd hdb (wD.mono fun _ h => h.imp id (Or.imp id fun c => ⟨t, htZ, c⟩))
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) :=
    wD.mono fun _ h => donFpA_splitA J1.sr.core.tcbs htZ hp hd h
  have wN : WritesIn st s1 s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim
      (fun h => h.elim (ewrite_stepNA_buf J1.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h)))
      fun h => Or.inl (Or.inr (Or.inr (Or.inr h)))
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkt] at hy
      cases hy
      rw [show x.tcbState = .idleThreadState from hs] at hr
      exact absurd hr (by decide)
    · rw [h, hkd] at hy; cases hy; rw [hstd] at hs; cases hs
  have sinv : SInvXA σ2 m n := by
    refine K.sinv J1.sinv notM (fun h => h.elim (fun h => hidle.1 h.symm) fun h => hidle.2 h.symm) ?_ ?_ ?_ ?_
      (fun y hy hr => by
        rcases hy with rfl | rfl
        · exact hRun.2.1.2 hr
        · obtain ⟨x, hx, hrn⟩ := J1.sinv.rlsRun _ hr; rw [hkd] at hx; cases hx; rw [hstd] at hrn; cases hrn)
      (J1.sidle.rdyA J1.sinv)
      (fun q hq x y hx hy hf => by
        rcases hq with rfl | rfl
        · rw [snt y hy]; exact Or.inr (Or.inl ⟨_, rfl⟩)
        · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
          rw [hkd] at hx0; cases hx0
          exact absurd (g.fault.trans (FaultStOkA.none J1.sinv.faultSt hkd (by
            rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf)
    · intro y hy dm pr hm
      rcases hy with rfl | rfl
      · refine J.sinv.ctQ J.act dm pr ?_
        rw [ct]
        exact hm
      · obtain ⟨z, hz, hr'⟩ := J1.sinv.rq dm pr _ hm
        rw [hkd] at hz; cases hz; rw [hstd] at hr'; cases hr'
    · intro y hy
      cases hy
      refine ⟨fun h => hdt (h.trans ct), hidle.2, fun c hc' h => notM c hc' (Or.inr h),
        fun z hz => by rw [run z hz]; rfl⟩
    · intro y hy
      cases hy
      exact ⟨xd, hkd⟩
    · exact J.noSwitch
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s1 (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · rw [stA_eq, tw t htZ _ (by simp) (by simp) (by simp), ← stA_eq] at h
      exact hnvm h
    · rw [h] at hdst; revert hdst; unfold sched.TS_RUNNING_VM; decide
  have ntfn := J1.ntfn_ipcA wI K E2 wk (fun u hu hm y hy p h => by
    rcases hMs u hu hm y hy with rfl | rfl
    · rw [show x.tcbState = .blockedOnNotification p from h] at hr
      exact absurd hr (by simp [runnable])
    · rw [hstd] at h; cases h) (fun u hu hm y hy => (after u hu hm y hy).2)
  have hdr : ∀ q' ∈ Rp, DeadA st OS .reply s1 q' → ∀ c ∈ Z.C, q' ∉ stack c :=
    fun q' hq' hdead c hc' hm => J1.deadExt.reply q' hq' hdead c hc' hm
  have wall : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    (wS.trans wN).mono fun b h => h.elim Or.inl fun h => h.imp (fun h => h.imp
      (Or.imp (mwr_back rfl rfl (ssz_updK_tcb σ _ _) w1'.1) id) id) id
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s2 σ2 m := J7A.of_rpPostA hA hPl J.toJStage3A P1 wall
  have userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 := J.sys.ent.user.ksb wall.1
  have J2 := J1.of_ipcStepUA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN U2.1 U2.2.1 Qs
    (J1.specZero_of_recvBufA hd hkd U2.2.2) (fun _ _ => rfl) (BlkOK.bxi P1.2.2.1)
    P1.1 P1.2.1 userOK j7 sr2 E2 ntfn rs2 hdr K.ipcKeep (J1.tw_ipcA wI) sinv (K.sidle J1.sidle notM (J1.sidle.rdyA J1.sinv))
    (J1.runVcpu_ipcA wI K E2 hMv) (J1.blkQ_ipcA K E2 wk after) sv
  exact ⟨σ2, s2, hspec, hp2, Q, Rl, J2⟩

end

end

end Fl4ProofsA64.P3
