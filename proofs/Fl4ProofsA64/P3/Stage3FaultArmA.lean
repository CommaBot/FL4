/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b, item 2): **`handle_fault` of the current thread at the record**, for a user or VM
fault (`UsrFaultA`), the arm the kernel-entry fault paths consume.

* `handle_fault_sendProgA` / `handle_fault_nullProgA`: the program with an endpoint handler is `set_fault` then
  `send_ipc` (blocking, non-call, donation allowed); with no handler it is `set_thread_state … Inactive`.
* **`JSyscallA.faultRecvA`**: the handler endpoint holds waiting receivers and no reply object is pushed (no grant and
  no grant-reply, or the receiver has none): the receiver gets the fault message and runs, the sender is `Inactive`.
* **`JSyscallA.faultDonateA`**: grant or grant-reply and a receiver blocked with a reply object and no SC: the reply
  is pushed on the sender's SC, which is donated to the receiver.
* **`JSyscallA.faultNullA`**: no handler: the thread is `Inactive`.

[S] (scope selectors) the handler cap and the endpoint's state as above; `h1` (`numNodes = 1`); in the donating arm
`hrcv` (receiver with a reply object and no SC), `hV` (the sender's VCPU word is 0). Not covered: no waiting receiver
(the blocking send, record edit #8c `IpcSortedA`); a reply push to a receiver that has its own SC.
[P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPreA
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3FaultTailA
import Fl4ProofsA64.P3.Stage3FaultSpecA
import Fl4ProofsA64.P3.Stage3IpcWakeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The current thread written to a state that is not runnable**, and `set_thread_state_act` on it: the body end
(only the current thread's TCB changes; the action is kept or `chooseNewThread`, never resuming). -/
theorem Sched.BodyEndA.ofStopA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState} {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x2 : Tcb} (hns : runnable x2.tcbState = false) :
    BodyEndA σ (stsAct (updK σ σ.curThread (.tcb x2)) σ.curThread) m := by
  have ne : σ.curSc ≠ σ.curThread := fun h => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    obtain ⟨x, hx, -⟩ := J.curInv.tcb
    rw [h, hx] at h0; cases h0
  refine ⟨BodyOKA.ofEntry J ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun y' k h => ?_) (fun h => ?_), ?_⟩
  all_goals first
    | (unfold stsAct; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl)
    | (unfold stsAct; split_ifs <;> rfl)
    | skip
  · simp only [stsAct_kheap, updK_kheap, Function.update_of_ne ne] at h
    exact ⟨y', h, rfl, rfl, rfl⟩
  · unfold stsAct at h
    split_ifs at h with hc
    all_goals first
      | cases h
      | (exfalso
         refine hc ⟨rfl, h, fun hs => ?_⟩
         have := (schedulable_partsA hs).1 x2 (by rw [updK_kheap, Function.update_self])
         rw [hns] at this
         cases this)

theorem faultSlot_progA (t : U64) :
    obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := by
  simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]

/-- The program of `handle_fault` with an endpoint handler. -/
theorem handle_fault_sendProgA (s : S) (a : A) (t : U64) {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fl4SpecA64.Fault}
    (F : UsrFaultA st t fe ty w0 w1 w2 f) {p badge : U64} {sd rv g gr : Bool}
    (hcap : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr)
    (hsc : L.mem s (scA t) ≠ 0#u64) ⦃s2 : S⦄ ⦃a2 : A⦄
    (eb : endpoint.send_ipc st ar (faultWordsA st s t ty w0 w1 w2) a true false badge g gr true t p = ok (s2, a2)) :
    faults.handle_fault st ar s a t fe = ok (s2, a2) := by
  obtain ⟨i, ei, hi⟩ := exists_of_specA (obj.Tcb.sc.spec (L := L) s t)
  have hb : (i != 0#u64) = true := by rw [bne_iff_ne, hi]; exact hsc
  unfold faults.handle_fault
  rw [faultSlot_progA, bind_ok, capA_eq, bind_ok, hcap, ei, bind_ok]
  unfold faults.send_fault_ipc
  simp only [F.exact s, bind_ok, hb, eb, uncurry_apply_pair, ↓reduceIte]

/-- The program of `handle_fault` with no handler. -/
theorem handle_fault_nullProgA (s : S) (a : A) (t : U64) (fe : error.Fault)
    (hcap : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null) ⦃s2 : S⦄
    (eb : sched.set_thread_state st s t sched.TS_INACTIVE = ok s2) :
    faults.handle_fault st ar s a t fe = ok (s2, a) := by
  obtain ⟨i, ei, -⟩ := exists_of_specA (obj.Tcb.sc.spec (L := L) s t)
  unfold faults.handle_fault
  rw [faultSlot_progA, bind_ok, capA_eq, bind_ok, hcap, ei, bind_ok]
  unfold faults.send_fault_ipc
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, eb]

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **A user or VM fault to a waiting receiver without a reply push** (module docstring). -/
theorem JSyscallA.faultRecvA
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
    (hnp : (g = false ∧ gr = false) ∨ ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      ∀ e r dd, y.tcbState ≠ .blockedOnReceive e (some r) dd) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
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
  have hnp' : (g = false ∧ gr = false) ∨ ∀ e r dd, xd.tcbState ≠ .blockedOnReceive e (some r) dd :=
    hnp.imp id fun h => h xd hkdσ
  have hnp2 : (g = false ∧ gr = false) ∨ rep = none := hnp'.imp id fun h => by
    cases rep with
    | none => rfl
    | some r => exact absurd hstd (h _ r _)
  have hn : ¬ ((g = true ∨ gr = true) ∧ rep ≠ none) := by
    rintro ⟨c1, c2⟩
    rcases hnp2 with ⟨rfl, rfl⟩ | h
    · simp at c1
    · exact c2 h
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J.iplaced J.ipcPlace hc hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s1 σ1 := ⟨Z.Q, Z.R, P.sr⟩
  have hdth : Z.th d = some .tcb := (P.sr.thT d).2 hd
  have hon : L.mem s1 (affA d) = L.cpu s1 := by
    rw [show L.cpu s1 = L.cpu s from w1'.2.1]
    have x := hCs _ (P.sr.core.aff d hd)
    have y := hCs _ J.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ1 :=
    fun rp h k hk => inUserFrame_updTcbA hkx _ (J.toJStage3A.bufFrameA hd hkdσ true rp h k hk)
  have hrep := J.toJStage3A.repOK_faultA hd hdt hkx (some f)
  have hoff := J.toJStage3A.slotOffEwA
  have hidle : specPtr t ≠ σ.idleThread ∧ specPtr d ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hkx] at hy
      cases hy
      rw [show x.tcbState = .idleThreadState from hs] at hr
      exact absurd hr (by decide)
    · rw [← h, hkdσ] at hy; cases hy; rw [hstd] at hs; cases hs
  have hRun : SndRunA σ1 (specPtr t) x1 :=
    J.sndRunA hCs h1 (show runnable x1.tcbState = true from hr) (fun dm pr hm => by
      refine J.sinv.ctQ J.act dm pr ?_
      rw [ct]
      exact hm) rfl rfl hidle.1
  have hbr : (false = true ∨ x1.tcbFault ≠ none) ∧
      ((g = false ∧ gr = false) ∨ ∀ e r dd, xd.tcbState ≠ .blockedOnReceive e (some r) dd) ∧
      SndRunA σ1 (specPtr t) x1 := ⟨Or.inr (by rw [hft]; simp), hnp', hRun⟩
  have body := send_ipc_recvA (st := st) (ar := ar) hO hF J.iplaced.e P.sr.place s1 a σ1 P.ep hSR P.rel
    P.cv P.bufCover P.bufNative hoff htZ ((P.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge g
    gr true false true (Or.inr ⟨f, hft, hOk _ _⟩) (Or.inr hbr)
  have fpw := send_ipc_recv_fpA (st := st) (ar := ar) hO hF J.iplaced.e P.sr.place s1 a σ1 P.ep hSR P.rel
    P.cv P.bufCover P.bufNative hoff htZ ((P.sr.thT t).2 htZ) hkt hnb hp hk1 hdth hkd hu hrep hon badge g
    gr true false true (Or.inr ⟨f, hft, hOk _ _⟩) (Or.inr hbr)
  obtain ⟨⟨s2, a2⟩, eb, ⟨⟨ha2, -, σ2, hmem, E2, ⟨Q, Rl, sr2⟩, w⟩, wn⟩⟩ := exists_of_specA (WP.spec_and body fpw)
  simp only at ha2 eb E2 sr2 w wn
  subst ha2
  have hp2 := hprog eb
  have hxsc : x.tcbSchedContext ≠ none := by
    rw [Endp.schedTcbScA J.sr htZ hkx, optScA, if_neg hscW]
    simp
  have hspec : ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 := by
    rw [ct]
    exact handleFault_sendA (σ1 := σ1) hkx hxsc (by rw [← ct]; exact hgc) (by rw [hσ1, hx1]) hmem
  -- the spec outcome's record facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr d with hNdef
  have hal := J.toJStage3A.bufAlign0A hd hkdσ true
  have KB := sendIpc_recv_faultBlockA (i := σ.idleThread) (M := M) (N := Nq) P.sr.place s1 P.rel P.cv hdth
    hk1 hkt hkd hal true false badge.bv g gr true hft (Or.inl rfl) (Or.inr rfl) rfl hdt.symm hstd hn _ hmem
  have K := KB.1
  have hDon : DonA σ1 (specPtr t) x1 := by
    intro sc hsc
    obtain ⟨y, k, hy, hb⟩ := P.sr.inv.back (specPtr t) x1 sc hkt hsc
    refine ⟨fun h => ?_, fun y' k' hy' => by rw [hy] at hy'; cases hy'; exact hb⟩
    obtain ⟨x', yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
    rw [h, far _ (fun e => by rw [e, hkx] at hyi; cases hyi), hyi] at hy
    cases hy
    exact hidle.1 (Option.some.inj (hb.symm.trans hti))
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
      (Or.inr ⟨f, hft⟩) hstd (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hnp2⟩)) P.sv (rqDomPrio_of_schedA P.sr)
      _ hmem
  have run : StIs (specPtr d) .running σ2 := sendIpc_recv_runningA hk1 true false badge.bv g gr true _ hmem
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ2.kheap (specPtr u) = some (.tcb y) →
      epBlocked y.tcbState = none ∧ ∀ p, y.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu y hy
    rcases hu with h | h
    · rw [h] at hy
      rw [KB.2 y hy]
      exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hy
      rw [run y hy]
      exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s2) :=
    J.toJStage3A.ntfnWait_sendXA htZ htZ hp hd hdb0 ((w1'.trans wn).mono fun _ h =>
      h.elim Or.inr fun h => Or.inl (Or.inl (J.toJStage3A.sendFp_faultA htZ _ ty w0 w1 w2 h)))
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) := WritesIn.mono w fun _ => Or.inl
  have wF : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ FaultWA t b) :=
    (w1'.trans w).mono fun _ h => h.elim Or.inr fun h => Or.inl (h.imp id (mwr_back rfl rfl (ssz_updK_tcb σ _ _) w1'.1))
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
  have hwake : Sched.WakeEndA σ σ2 := by
    have E3 := Sched.sendIpc_recv_endA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false badge.bv g gr true
      (Or.inr ⟨f, hft⟩) hstd
      (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hnp2⟩))
      P.sv (rqDomPrio_of_schedA P.sr) J.noSwitch hDon hidle.1 hidle.2 _ hmem
    have B : Sched.BLA σ1 σ2 := Sched.sendIpc_recv_blFA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false
      badge.bv g gr true (Or.inr ⟨f, hft⟩) _ hmem
    have B0 : Sched.BLA σ σ1 := Sched.BLA.tcbW hkx
    exact ⟨PreO.trans B0 B, E3.1,
      fun hres => absurd hres (E3.2 ⟨show σ1.curThread = specPtr t from ct, Or.inr (by rw [hft]; simp)⟩)⟩
  refine ⟨σ2, s2, hspec, hp2, hwake, Q, Rl, ?_⟩
  exact J.faultTailA hA hPl hCs h1 hkx hp2 wI K (Or.inl rfl) U2.1 U2.2.1 (fun h => QSendA.toBlk h Qs)
    (J.toJStage3A.specZero_of_recvBufA hd hkdσ U2.2.2) sr2 E2 (fun K13 => J.toJStage3A.reply_ipcXA wF htZ K13)
    J.deadExt.reply (NtfnWaitKeepA.toM wk)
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
      · rw [KB.2 y hy]; exact Or.inr (Or.inr rfl)
      · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
        rw [hkd] at hx0; cases hx0
        exact absurd (g.fault.trans (FaultStOkA.none J.sinv.faultSt hkdσ (by
          rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf)
    hMv

set_option maxHeartbeats 2000000 in
/-- **A user or VM fault to a waiting receiver with a reply push and donation** (module docstring). -/
theorem JSyscallA.faultDonateA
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
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (wa (L.curW s) 3664#u64) = 0#u64) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl, ∃ r ∈ Rp, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        (Function.update stack (L.mem s (scA (L.curW s))) (r :: stack (L.mem s (scA (L.curW s))))) κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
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
  have hd0 := HRCV
  have hmig : L.mem s1 (affA d) = L.mem s1 (scCoreA sc) := by
    have x := hCs _ (P.sr.core.aff d hd)
    have y := J.scCpu sc hscC
    refine UScalar.eq_of_val_eq ?_
    rw [P.sr.scCore sc hscC]
    omega
  have hV1 : L.mem s1 (wa t 3664#u64) = 0#u64 := by
    rw [tw t htZ _ (by simp) (by simp) (by simp)]; exact hV
  have hRB : RelIfBound σ1 (specPtr t) := P.sr.rd _ _ hkt (Or.inl hRun.1)
  have hRel := relIfBoundSc_donPushFA (st := st) P.sr.place s1 P.rel P.cv hdth hk1
    (epDeq (.recvEP (specPtr d :: q)) (specPtr d)) hkt hkd hft hal hdt.symm hd0 htSc hDon hidle.1 hidle.2
    hRun.2.1.2 hRB badge.bv g (specPtr r)
  have pd := send_ipc_recv_pushDonate_fpA (st := st) (ar := ar) a P.sr J.ipcPlace J.iplaced.e P.ep P.reply
    P.sr.place P.rel P.cv P.bufCover P.bufNative hoff htZ hkt hRun hp hk1 hd hkd hu hrep badge g
    gr true false (Or.inr ⟨f, hft, hOk _ _⟩) (sc := sc) (r := r) hscC hsc0 hRrp hri rfl
    (by
      refine UScalar.eq_of_val_eq ?_
      have h := Endp.schedTcbScA P.sr hd hkd
      rw [hd0] at h
      unfold optScA at h
      split_ifs at h with c
      rw [c])
    (affE t htZ) (affE d hd) hmig hV1 hni hstd (Or.inr (by rw [hft]; simp)) hg hRel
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
      (Or.inr (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hg, by simp, hdt.symm, hact, fun _ => hd0⟩))) P.sv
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
  have HDR : ∀ q' ∈ Rp, DeadA st OS .reply s q' → ∀ c ∈ Z.C, q' ∉ Function.update stack sc (r :: stack sc) c := by
    intro q' hq' hdead c hc' hm
    have old : q' ∈ stack c → False := fun h => J.deadExt.reply q' hq' hdead c hc' h
    by_cases ec : c = sc
    · subst ec
      rw [Function.update_self] at hm
      rcases List.mem_cons.1 hm with e | h
      · subst e
        exact absurd (J.deadExt.replyTcb r hRrp hdead xr hkrσ) (by rw [hback]; simp)
      · exact old h
    · rw [Function.update_of_ne ec] at hm
      exact old hm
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
      (Or.inr (Or.inr (Or.inl ⟨Or.inr (by rw [hft]; simp), hg, by simp, hdt.symm, hact, fun _ => HRCV⟩)))
      P.sv (rqDomPrio_of_schedA P.sr) J.noSwitch hDon hidle.1 hidle.2 _ hmem
    have B : Sched.BLA σ1 σ2 := Sched.sendIpc_recv_blFA P.sr.place s1 P.rel P.cv hdth hk1 hkt hkd hal true false
      badge.bv g gr true (Or.inr ⟨f, hft⟩) _ hmem
    have B0 : Sched.BLA σ σ1 := Sched.BLA.tcbW hkx
    exact ⟨PreO.trans B0 B, E3.1,
      fun hres => absurd hres (E3.2 ⟨show σ1.curThread = specPtr t from ct, Or.inr (by rw [hft]; simp)⟩)⟩
  rw [hscs] at J2
  exact ⟨σ2, s2, hspec, hp2, hwake, Q, Rl, r, hRrp, J2⟩

/-! ## The `handle_fault` placement and P1 post over `RecvPreA` -/

/-- The current thread's fault handler slot is an `OS` slot. -/
theorem RecvPreA.faultSlotA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m) :
    slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER ∈ OS := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have htH : L.curW s ∈ H.tcbs := by rw [J.tcbs]; exact J.sr.curT
  exact I.ts _ htH _ (by simp [layout.tcb.SLOT_FAULT_HANDLER])

/-- P1's placement with the current thread's fault handler slot as the invoked slot. -/
theorem RecvPreA.faultPlaceA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m) :
    SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s (Array.repeat 3#usize (0#u64 : obj.Slot))
      (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) := by
  have hx := J.faultSlotA hA hPl
  have e0 : wa (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) 0#u64 =
      slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER := by
    apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  refine ⟨J.sys.ent.heap, J.sys.ent.os, J.toJStage3A.winOK, J.toJStage3A.slotTy, J.toJStage3A.core0, faultExtraA, hx,
    ⟨?_, fun o o1 o2 => ?_⟩, J.toJStage3A.wuApart⟩
  · have := J.sys.ent.os.al hx (k := 0#u64) (by simp) (by simp)
    rwa [e0] at this
  · have hfit := J.sys.ent.os.fit _ hx
    have hv : (wa (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) o).val =
        (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER).val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hta := J.sr.core.tcbs _ J.sr.curT
    have hf := hta.fits
    have es : (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER).val = (L.curW s).val + 96 := by
      unfold slotIdx layout.tcb.SLOT_FAULT_HANDLER
      rw [show core.num.U64.wrapping_mul 3#u64 32#u64 = 96#u64 from rfl, wa_valm]
      simp
      omega
    have ek : (wa 96#u64 o).val = 96 + o.val := by
      rw [wa_valm]
      simp
      omega
    refine Or.inl ⟨L.curW s, by rw [J.tcbs]; exact J.sr.curT, wa 96#u64 o, by omega, ?_⟩
    apply UScalar.eq_of_val_eq
    rw [hv, es, field_val hta (by omega : (wa 96#u64 o).val < 4096), ek]
    omega

/-- **P1's post of `handle_fault`** at a syscall-entry record (`faults.handle_fault.rpw`). -/
theorem RecvPreA.faultRpA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {fe : error.Fault} {s' : S} {a' : A}
    (hp : faults.handle_fault st ar s a (L.curW s) fe = ok (s', a')) :
    RpPost st H Z.Cs OS Z.V ia ie Ac s s' := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
    rcases J.runW with h | h | h <;> rw [h] <;> unfold sched.TS_INACTIVE <;>
      first
        | (unfold sched.TS_RUNNING; decide)
        | (unfold sched.TS_RESTART; decide)
        | (unfold sched.TS_RUNNING_VM; decide)
  have hRV : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  have p := faults.handle_fault.rpw (st := st) (ar := ar) hA a (L.curW s) fe (J.faultPlaceA hA hPl)
    (RpW.start (Vc := Z.V) J.sys.sysl J.symL (BXI.blk J.sys.ent.bxi)) I.del.sca I.ts J.ko I.del.vr J.canBlock hrun hRV
  have h := post_of_okA p hp
  simpa only [WP.uncurry'_pair] using h

set_option maxHeartbeats 1000000 in
/-- **A fault with no handler, with the post state** (module docstring): the thread becomes `Inactive` and the
scheduler action `chooseNewThread`; `JSyscallA.faultNullA` is its projection. -/
theorem RecvPreA.faultNullExA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (fe : error.Fault) (f : Fl4SpecA64.Fault)
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    ∃ σ2 s2, ∃ x : Tcb, σ.kheap σ.curThread = some (.tcb x) ∧
      σ2 = stsAct (updK σ σ.curThread (.tcb { x with tcbState := .inactive })) σ.curThread ∧
      σ2.schedulerAction ≠ .resumeCurThread ∧
      (σ.schedulerAction = .resumeCurThread → σ2.schedulerAction = .chooseNewThread) ∧ Sched.SwA σ2 ∧ ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨x, hkx, -⟩ := J.ep.tcb _ htZ
  have hprog := handle_fault_nullProgA (ar := ar) s a (L.curW s) fe hcap
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.nvm
  have hr : runnable x.tcbState = true := by
    rcases J.state hkx with e | e <;> rw [e] <;> rfl
  set t := L.curW s with ht_def
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have hidle : specPtr t ≠ σ.idleThread := by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    intro h
    rw [← h, hkx] at hy
    cases hy
    rw [hs] at hr
    exact absurd hr (by decide)
  have hRun : SndRunA σ (specPtr t) x := J.sndRun hkx
  have hqt := not_queued_codeA J.ep htZ hkx (runnable_codeA hr)
  have HB : SchedSRB st Z m κ s σ (specPtr t) := ⟨J.sr.toSchedSRN, fun u y _ hy hc => J.sr.rd u y hy hc⟩
  have body := set_thread_state_blockBA (st := st) (m := m) (κ := κ) J.ipcPlace J.iplaced.e s σ J.ep HB htZ hkx hqt
    hRun.2.1
  obtain ⟨s2, eb, E2, ⟨Q, Rl, sr2⟩, w⟩ := exists_of_specA body
  set x2 : Tcb := { x with tcbState := .inactive } with hx2
  set σ2 := stsAct (updK σ (specPtr t) (.tcb x2)) (specPtr t) with hσ2
  have hp2 := hprog eb
  have P1 := J.faultRpA hA hPl hp2
  have hset : setThreadState (Z := Unit) (specPtr t) .inactive σ = ({((), σ2)}, False) := setThreadState_eq _ hkx
  have hspec : ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 := by
    rw [ct]
    exact handleFault_nullA (σ2 := σ2) hkx (by rw [← ct]; exact hgc) (by rw [hσ2, hx2])
  set M : ObjRef → Prop := fun o => o = specPtr t with hMdef
  have K : SIKA σ.idleThread M (fun _ => False) false σ σ2 :=
    setThreadState_sikA (i := σ.idleThread) (M := M) (N := fun _ => False) (don := false) (specPtr t) rfl .inactive
      (by intro h; cases h) σ ((), σ2) (by rw [hset]; exact Set.mem_singleton _)
  have kh : ∀ p, p ≠ specPtr t → σ2.kheap p = σ.kheap p := fun p hp => by
    rw [hσ2, stsAct_kheap, updK_kheap, Function.update_of_ne hp]
  have hk2 : σ2.kheap (specPtr t) = some (.tcb x2) := by rw [hσ2, stsAct_kheap, updK_kheap, Function.update_self]
  have HS : SpecSchedA σ σ2 :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · right; left
          subst e
          exact ⟨x, x2, hkx, hk2, ⟨rfl, rfl, rfl⟩⟩
        · exact Or.inl (kh p e)
      irqS := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl
      irqN := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl
      asid := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl
      vcur := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl
      cdt := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl
      orig := by rw [hσ2]; unfold stsAct; split_ifs <;> rfl }
  have SSz : SSzA σ σ2 := (ssz_updK_tcb σ _ _).trans (ssz_stsAct _ _)
  have wN : WritesIn st s s2 (SchedStepNWA (st := st) N E Rp Z m σ s) := w.mono fun b h => by
    rcases h with h | h
    · rw [h]; exact Or.inl (Or.inr (stA_tcbStepWA (fun t ht => J.sr.core.tcbs t ht) htZ))
    · exact Or.inl (Or.inl h)
  have wI0 : WritesIn st s s2 (IpcFpA st Z E Rp Bf m σ s) := w.mono fun b h => by
    rcases h with h | h
    · rw [h]; exact Or.inl (stA_ew J.iplaced.e htZ)
    · exact Or.inr h
  have wI : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b) := wI0.mono fun _ => Or.inl
  have kept : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      L.mem s2 (wa u K) = L.mem s (wa u K) := fun u hu K k1 k2 k3 => by
    refine w.mem_eq (field_aligned (J.sr.core.tcbs u hu) k1 k2) ?_
    rintro (c | c)
    · exact field_ne (K1 := 3328#u64) (K2 := K) hta (J.sr.core.tcbs u hu) (by simp) k1 (fun _ => by simp; omega)
        (by rw [← stA_eq]; exact c.symm)
    · exact J.tcbWord_offMwrA hu k1 k3.2 c
  have wk : NtfnWaitKeepA Z.T N (L.mem s) (L.mem s2) := fun y hy _ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [show Notif.tBlockA y = wa y 3336#u64 from rfl]; exact kept y hy _ (by simp) (by simp) (by simp)
    · rw [show prevA .Ep y = wa y 3504#u64 from rfl]; exact kept y hy _ (by simp) (by simp) (by simp)
    · rw [show nextA .Ep y = wa y 3496#u64 from rfl]; exact kept y hy _ (by simp) (by simp) (by simp)
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ2.kheap (specPtr u) = some (.tcb y) →
      epBlocked y.tcbState = none ∧ ∀ p, y.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu y hy
    rw [show specPtr u = specPtr t from hu, hk2] at hy
    cases hy
    exact ⟨rfl, fun _ h => by cases h⟩
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc'
    rw [show m.idleThreadOf c = specPtr t from h, hkx] at hy
    cases hy
    rw [hs] at hr
    exact absurd hr (by decide)
  have sinv : SInvXA σ2 m n := by
    refine K.sinvSw J.sinv J.sidle J.body.sw J.noSelf (fun u hu h => J.swCur u hu h) notM
      (fun h => hidle (Eq.symm h)) ?_ (fun _ h => h.elim) (fun _ h => h.elim)
      (fun y hy => by rw [show y = specPtr t from hy]; exact hRun.2.1.2) (J.sidle.rdyA J.sinv)
      (fun q hq x y hx hy hf => by
        rw [show q = specPtr t from hq, hk2] at hy; cases hy; exact Or.inr (Or.inr rfl))
    intro y hy dm pr hm
    rw [show y = specPtr t from hy] at hm
    exact J.noQ dm pr (ct.symm ▸ hm)
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rw [specPtr_inj (show specPtr u = specPtr t from hu)] at h
    exact hnvm h
  have ntfn := J.ntfn_ipcA wI K E2 wk (fun u _ hm y hy p h => by
    rw [show specPtr u = specPtr t from hm, hkx] at hy
    cases hy
    rw [h] at hr
    exact absurd hr (by simp [runnable])) (fun u hu hm y hy => (after u hu hm y hy).2)
  have glob : σ2.readyQueues = σ.readyQueues ∧ σ2.releaseQueue = σ.releaseQueue := by
    rw [hσ2]; unfold stsAct; split_ifs <;> exact ⟨rfl, rfl⟩
  have actEq : σ2.schedulerAction =
      if σ.schedulerAction = .resumeCurThread then .chooseNewThread else σ.schedulerAction := by
    have hns : ¬ schedulable (specPtr t) (updK σ (specPtr t) (.tcb x2)) = true := fun h => by
      have r := (schedulable_partsA h).1 x2 (by rw [updK_kheap, Function.update_self])
      rw [show x2.tcbState = .inactive from rfl] at r
      exact absurd r (by simp [runnable])
    rw [hσ2]
    unfold stsAct
    by_cases c : σ.schedulerAction = .resumeCurThread
    · rw [if_pos ⟨ct.symm, c, hns⟩, if_pos c]
    · rw [if_neg (fun h => c h.2.1), if_neg c]
      rfl
  have act2 : σ2.schedulerAction ≠ .resumeCurThread := by
    rw [actEq]; split_ifs with c
    · intro h; cases h
    · exact c
  have act3 : σ.schedulerAction = .resumeCurThread → σ2.schedulerAction = .chooseNewThread := fun c => by
    rw [actEq, if_pos c]
  have sv : SchedValidA σ2 := by
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA σ2 p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, by rw [kh p (fun h => by rw [h, hkx] at e; cases e)]; exact e, act⟩
    have tcbAct : ∀ u, u ≠ specPtr t →
        (∃ y c, σ.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, σ2.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ2 c :=
      fun u hu ⟨y, c, e, es, act⟩ => ⟨y, c, by rw [kh u hu]; exact e, es, sc _ act⟩
    refine ⟨fun dm pr u hm => ?_, fun e1 _ => ?_, fun u x' c e1 e2 e3 => ?_, fun u hu => ?_⟩
    · rw [glob.1] at hm
      obtain ⟨act, nr⟩ := J.schedValid.rq dm pr u hm
      exact ⟨tcbAct u (fun e => hRun.2.1.1 dm pr (e ▸ hm)) act, by rw [glob.2]; exact nr⟩
    · exact absurd e1 act2
    · by_cases h : u = specPtr t
      · rw [h, hk2] at e1
        cases e1
        simp [hx2, BlockedTsA] at e2
      · rw [kh u h] at e1
        exact sc _ (J.schedValid.blk u x' c e1 e2 e3)
    · rw [glob.2] at hu
      exact tcbAct u (fun e => hRun.2.1.2 (e ▸ hu)) (J.schedValid.rls u hu)
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s2 σ2 m :=
    J7A.of_rpPostA hA hPl J.toJStage3A P1 (wN.mono fun _ h => Or.inl h)
  have userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 := J.sys.ent.user.ksb wN.1
  have swa : SwA σ2 := K.swA J.body.sw (fun u hu h => J.swCur u hu h) (fun c => by cases c) (fun _ h _ => h.elim)
  refine ⟨σ2, s2, x, by rw [ct]; exact hkx, by rw [ct], act2, act3, swa, hspec, hp2, Q, Rl, ?_⟩
  exact J.toJStage3A.of_ipcStepA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz
    ((QKeepA.upd hkx (QObjA.ofTcb (y := x2) rfl)).trans (QKeepA.of_kheap (by rw [hσ2, stsAct_kheap]; rfl) (by rw [hσ2]; exact ⟨by unfold stsAct updK; split_ifs <;> rfl, by unfold stsAct updK; split_ifs <;> rfl, by unfold stsAct updK; split_ifs <;> rfl, by unfold stsAct updK; split_ifs <;> rfl⟩)))
    (by rw [hσ2]; unfold stsAct; split_ifs <;> rfl) (fun _ _ => rfl) (BlkOK.bxi P1.2.2.1) P1.1 P1.2.1 userOK j7 sr2 E2
    ntfn (J.reply_ipcA wI0 K) K.ipcKeep (J.tw_ipcA wI) sinv
    (K.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.runVcpu_ipcA wI K E2 hMv) (J.blkQ_ipcA K E2 wk after) sv

set_option maxHeartbeats 1000000 in
/-- **A fault with no handler, with the post state** (module docstring): the thread becomes `Inactive` and the
scheduler action `chooseNewThread`; `JSyscallA.faultNullA` is its projection. -/
theorem JSyscallA.faultNullExA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (fe : error.Fault) (f : Fl4SpecA64.Fault)
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    ∃ σ2 s2, ∃ x : Tcb, σ.kheap σ.curThread = some (.tcb x) ∧
      σ2 = stsAct (updK σ σ.curThread (.tcb { x with tcbState := .inactive })) σ.curThread ∧
      σ2.schedulerAction = .chooseNewThread ∧ ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  obtain ⟨σ2, s2, x, h1', h2', -, h3', -, h4', h5', h6'⟩ := J.toRecvPreA.faultNullExA hA hPl hCs h1 fe f hcap hgc
  exact ⟨σ2, s2, x, h1', h2', h3' J.act, h4', h5', h6'⟩

/-- **A fault with no handler**: the thread becomes `Inactive` (module docstring). -/
theorem JSyscallA.faultNullA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (fe : error.Fault) (f : Fl4SpecA64.Fault)
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      Sched.BodyEndA σ σ2 m ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  obtain ⟨σ2, s2, x, -, e, -, hm, hf, hJ⟩ := J.faultNullExA hA hPl hCs h1 fe f hcap hgc
  have hend : Sched.BodyEndA σ σ2 m := by
    rw [e]
    exact Sched.BodyEndA.ofStopA J (x2 := { x with tcbState := .inactive }) rfl
  exact ⟨σ2, s2, hm, hf, hend, hJ⟩

end

end

end Fl4ProofsA64.P3
