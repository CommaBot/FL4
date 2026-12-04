/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **blocking send / call with no receiver waiting, and `handle_fault` with no
receiver waiting, at the record.** The handler endpoint is idle or holds waiting senders; the current thread blocks
on it, inserted by priority (`Stage3SendBlkA.sendBlkA`).

* **`JSyscallA.sendBlockA`** / **`sendBlockDispA`**: `decode_invocation` on an Endpoint send cap with
  `blocking = true` (any call / donate / grant flags, any sender: faulted or with extra caps too).
* **`JSyscallA.faultBlockA`**: `handle_fault` of the current thread (user or VM fault, `UsrFaultA`) whose fault
  handler is an endpoint with no waiting receiver.

The spec data of the arms (endpoint, badge, rights) are those of the FL4 cap read at the entry (`hcap`; for the fault
arm also `hgc`): no free datum.

[S] the endpoint's state; `h1` (`numNodes = 1`).
[P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`. New module.
-/
import Fl4ProofsA64.P3.Stage3SendBlkA
import Fl4ProofsA64.P3.Stage3FaultArmA
import Fl4ProofsA64.P1.MdbSendE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The endpoint's state word of an idle or sending endpoint. -/
theorem EpObjRel.canBlock_stA {m : U64 → U64} {T : Set U64} {p : U64} {x : Endpoint} (h : EpObjRel m T p x)
    (hc : CanBlockA false x) : stOf m p = 0#u64 ∨ stOf m p = 1#u64 := by
  cases x with
  | idleEP => exact Or.inl h.1
  | sendEP q => exact Or.inr h.1
  | recvEP q => simp [CanBlockA] at hc

set_option maxHeartbeats 2000000 in
/-- **Blocking send or call with no receiver waiting, at a syscall entry** (module docstring). -/
theorem JSyscallA.sendBlockA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sendIpc (Z := Unit) true call badge.bv grant grantReply don σ.curThread (specPtr p) σ1 =
        ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) true call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hst1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA (L.curW s)) = sched.TS_RESTART :=
    rd_wr_eq (by rw [stA_eq]; exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp))
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1 hOS1 hst1
  set t := L.curW s with ht_def
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have kb1 : L.ksb s1 = L.ksb s := by rw [← hs1]; exact L.ksb_wr _ _ _
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have htZ : t ∈ Z.T := J.sr.curT
  set xt : Tcb := { xc with tcbState := .restart } with hxt
  have hkt : σ1.kheap (specPtr t) = some (.tcb xt) := by
    rw [hσ1, ← ct]; simp [stUpdA, setObjA, hxt]
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have hidle : specPtr t ≠ σ1.idleThread := by
    obtain ⟨y, hy, hs⟩ := J1.sinv.idleTcb
    intro h
    rw [← h, hkt] at hy
    cases hy
    cases hs
  have hRun : SndRunA σ1 (specPtr t) xt :=
    J.sndRunA hCs h1 (by rw [hxt]; rfl) (fun dm pr hm => by
      refine J1.sinv.ctQ (by show σ.schedulerAction = .resumeCurThread; rw [J.sr.sch.act]; unfold actOfA; rw [if_pos J.actW]) dm pr ?_
      rw [show σ1.curThread = specPtr t from ct]
      exact hm) rfl rfl hidle
  have hsc : ∀ sc, xt.tcbSchedContext = some sc → ScActiveAtA σ1 sc := by
    intro sc hs
    obtain ⟨y, sc', ex, es, a'⟩ := (J1.schedValid.act J.act (fun c => hidle (ct ▸ c))).1
    rw [show σ1.curThread = specPtr t from ct, hkt] at ex
    cases ex
    rw [hs] at es
    cases es
    exact a'
  have hnvm1 : L.mem s1 (stA t) ≠ sched.TS_RUNNING_VM := by
    rw [hst1]; unfold sched.TS_RESTART sched.TS_RUNNING_VM; decide
  obtain ⟨s2, eb, hspec, -, Q, Rl, K⟩ := J1.sendBlkA (ar := ar) hCs hmb hmax htu htZ hkt hRun hsc hnvm1 J.noSwitch hp hk1
    hc call badge grant grantReply don
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) true call don fp buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeEndpoint_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, ← ht_def, hst]
    rw [show endpoint.send_ipc st ar s1 a true call badge grant grantReply don t p = ok (s2, a) from eb]
    simp only [bind_ok]
    rfl
  -- P1's invariants after the send
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J1.j7.unp
  have I := J1.delIn hA hPl W
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have kt := spec_at (sched.set_thread_state.restart_blk (Es := ∅) s t (BXI.blk J.sys.ent.bxi)
    htH (runnable_ok J.running).1 (runnable_ok J.running).2) hst
  have D := J.decPreA hslot hext
  have kt1 := kt.2.2.2
  have hc1 := D.cb.restart (BXI.blk J.sys.ent.bxi).1.choose_spec.choose_spec.tcbs kt1 kt.2.2.1
  have hH : H p = some .ep := J.utIpc.ep p hp
  have P := (J.toJStage3A.sysPlace hext hslot hcov).keepO hOS1 kb1
  have hnames : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s1 x) p k := fun k hk' => by
    rw [hH] at hk'
    cases hk'
    exact ⟨slot, hslot, by rw [hOS1.capA hslot, hcap]; exact names_ep⟩
  have hep : L.epState s1 p = 0#u64 ∨ L.epState s1 p = 1#u64 := by
    rw [epState_eq]; exact EpObjRel.canBlock_stA (J1.ep.at_ep hp hk1) hc
  have p1 := Fl4ProofsA64.P1.W7.R.ST.endpoint.send_ipc.blockL (st := st) (ar := ar) a true call badge grant grantReply don t p
    P (BXI.blk J1.sys.ent.bxi) I.del.sca J1.sys.sysl J1.symL hH hep hnames (fun _ => hc1)
    (by rw [hst1]; unfold sched.TS_RESTART sched.TS_INACTIVE; decide)
  have p1' := post_of_okA p1 eb
  simp only [WP.uncurry'_pair] at p1'
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (blkSendA σ1 (specPtr t) (specPtr p) x xt (sndPlA badge.bv grant grantReply call)) m
  obtain ⟨-, -, -, -, -, userOK, j7⟩ := F
  exact ⟨xc, σ1, _, s2, hkc, rfl, hsp, by rw [ct]; exact hspec, hdec, Q, Rl,
    K (BlkOK.bxi p1'.2.2) p1'.1 p1'.2.1 userOK j7⟩

/-- **The arm in the dispatch top's shape** (module docstring). -/
theorem JSyscallA.sendBlockDispA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    DispPostA st AR ar hPl.ipa s a m lbl len slot true call don fp buf extra (fun σ' =>
      ∃ σ1, setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        sendIpc (Z := Unit) true call badge.bv grant grantReply don σ.curThread (specPtr p) σ1 =
          ({((), σ')}, False)) := by
  obtain ⟨-, σ1, σ2, s2, -, -, hsp, hspec, hdec, Q, Rl, J2⟩ :=
    J.sendBlockA (lbl := lbl) (len := len) (buf := buf) (fp := fp) (call := call) (don := don) hA hM hPl hfm hCs h1 hmb
      hmax htu hslot hcov hcap hext hSC hp hk hc
  exact ⟨_, _, _, σ2, hdec, ⟨σ1, hsp, hspec⟩, A64RelS3.ofJ J2⟩

set_option maxHeartbeats 2000000 in
/-- **A user or VM fault with no receiver waiting on the handler endpoint** (module docstring): the faulted thread
blocks on it. -/
theorem JSyscallA.faultBlockA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {fe : error.Fault} {ty w0 w1 w2 : U64} {f : Fl4SpecA64.Fault} (F : UsrFaultA st (L.curW s) fe ty w0 w1 w2 f)
    {p badge : U64} {sd rv g gr : Bool}
    (hcap : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Endpoint p badge sd rv g gr)
    (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ =
      ({(.endpointCap (specPtr p) badge.bv (rightsOfA sd rv g gr), σ)}, False))
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hc : CanBlockA false x) :
    ∃ σ2 s2, ((), σ2) ∈ (handleFault (Z := Unit) σ.curThread f σ).1 ∧
      faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨y, hky, -⟩ := J.ep.tcb _ htZ
  have J1 := J.of_setFaultA hA hPl hCs h1 F hky
  have w1' : WritesIn st s (faultWordsA st s (L.curW s) ty w0 w1 w2) (FaultWA (L.curW s)) :=
    faultWords_wrG (st := st) J.sr.core.tcbs htZ s ty w0 w1 w2
  have hsc0 : L.mem s (scA (L.curW s)) ≠ 0#u64 := J.cur.2
  have hprog := handle_fault_sendProgA (ar := ar) s a (L.curW s) F hcap hsc0
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  have hr : runnable y.tcbState = true :=
    (runnable_iffA ((J.ep.at_tcb htZ hky).st)).1 J.running
  generalize hs1 : faultWordsA st s (L.curW s) ty w0 w1 w2 = s1 at J1 w1' hprog
  set t := L.curW s with ht_def
  set x1 : Tcb := { y with tcbFault := some f } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have hta : TcbAddr t := J.sr.core.tcbs _ htZ
  have wS : WritesIn st s s1 (SchedStepNWA (st := st) N E Rp Z m σ s) := w1'.mono fun b hb => by
    obtain ⟨K, hK, rfl⟩ := faultWA_eq hb
    refine Or.inl (Or.inr (tcbStepWA_of_off J.sr.core.tcbs htZ K.val ?_ ?_ ?_ ?_
      (field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)))) <;>
      rcases hK with rfl | rfl | rfl | rfl <;> simp
  have hkt : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [hσ1]
  have ne1 : specPtr p ≠ specPtr t := fun e => by rw [e, hky] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint x) := by
    rw [hσ1, updK_kheap, Function.update_of_ne ne1]; exact hk
  have hidle : specPtr t ≠ σ1.idleThread := by
    obtain ⟨z, hz, hs⟩ := J1.sinv.idleTcb
    intro h
    rw [← h, hkt] at hz
    cases hz
    rw [show y.tcbState = .idleThreadState from hs] at hr
    exact absurd hr (by decide)
  have hRun : SndRunA σ1 (specPtr t) x1 :=
    J.sndRunA hCs h1 (show runnable x1.tcbState = true from hr) (fun dm pr hm => by
      refine J.sinv.ctQ J.act dm pr ?_
      rw [ct]
      exact hm) rfl rfl hidle
  have hsc : ∀ sc, x1.tcbSchedContext = some sc → ScActiveAtA σ1 sc := by
    intro sc hs
    obtain ⟨z, sc', ex, es, a'⟩ := (J1.schedValid.act J.act (fun c => hidle (ct ▸ c))).1
    rw [show σ1.curThread = specPtr t from ct, hkt] at ex
    cases ex
    rw [hs] at es
    cases es
    exact a'
  have hnvm1 : L.mem s1 (stA t) ≠ sched.TS_RUNNING_VM := by
    rw [w1'.mem_eq (by rw [stA_eq]; exact field_aligned hta (by simp) (by simp))
      (by rw [stA_eq]; exact not_faultWA hta hta (by simp) (by simp))]
    exact hnvm
  obtain ⟨s2, eb, hspec, wN, Q, Rl, K⟩ := J1.sendBlkA (ar := ar) hCs hmb hmax htu htZ hkt hRun hsc hnvm1 J.noSwitch hp hk1
    hc false badge g gr true
  have hp2 := hprog eb
  have P1 := J.faultRpA hA hPl hp2
  have hxsc : y.tcbSchedContext ≠ none := by
    rw [Endp.schedTcbScA J.sr htZ hky, optScA, if_neg hsc0]
    simp
  have hmem : ((), blkSendA σ1 (specPtr t) (specPtr p) x x1 (sndPlA badge.bv g gr false)) ∈
      (sendIpc (Z := Unit) true false badge.bv g gr true (specPtr t) (specPtr p) σ1).1 := by
    rw [hspec]; exact Set.mem_singleton _
  have hsp : ((), blkSendA σ1 (specPtr t) (specPtr p) x x1 (sndPlA badge.bv g gr false)) ∈
      (handleFault (Z := Unit) σ.curThread f σ).1 := by
    rw [ct]
    exact handleFault_sendA (σ1 := σ1) hky hxsc (by rw [← ct]; exact hgc) (by rw [hσ1, hx1]) hmem
  have wall : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    (wS.trans wN).mono fun b h => h.elim Or.inl fun h => h.imp (fun h => h.imp
      (Or.imp (mwr_back rfl rfl (ssz_updK_tcb σ _ _) w1'.1) id) id) id
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s2 (blkSendA σ1 (specPtr t) (specPtr p) x x1
      (sndPlA badge.bv g gr false)) m := J7A.of_rpPostA hA hPl J.toJStage3A P1 wall
  have userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 := J.sys.ent.user.ksb wall.1
  exact ⟨_, s2, hsp, hp2, Q, Rl, K (BlkOK.bxi P1.2.2.1) P1.1 P1.2.1 userOK j7⟩

end

end

end Fl4ProofsA64.P3
