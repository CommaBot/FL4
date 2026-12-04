/-
P3 (aarch64, A64-P3 line RecvPreA): **the donating plain send (`can_donate = true`, not a call) to a passive
receiver**, at the record, and `NBSendRecv` / `NBSendWait` through it.

* **`JSyscallA.sendDonPlainA`**: `decode_invocation` (`blocking`, `call = false`, `can_donate = true`) on an Endpoint
  send cap whose endpoint holds a receiver blocked with a reply object and without an SC, from a sender without a fault
  and without extra caps to transfer: the message is transferred, the reply object is unlinked, the sender's SC goes
  to the receiver (`send_ipc_recv_donPlain_fpA`) and the receiver runs; the sender stays `Restart` without an SC; the
  reply stacks are unchanged.
* **`JSyscallA.nbWakeEpiDonA`**: the success epilogue of a waking operation after which the caller may have lost its
  SC (`nbWakeEpiA` with `x.tcbSchedContext ∈ {some curSc, none}`).
* **`JSyscallA.nbSendDonFirstA`**: `NBSendRecv` / `NBSendWait` whose send half donates to a passive receiver ends in
  `RecvPreA`.

[S] `hsnd` (the sender has no fault and no extra caps), `hrcv` (the receiver waits with a reply object and has no SC),
`hV` (the sender's VCPU word is 0). [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `h1`
(`numNodes = 1`), `hmb`, `hmax`, `htu`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendDonPlainA
import Fl4ProofsA64.P3.Stage3SendDonateArmA
import Fl4ProofsA64.P3.Stage3NBSendIpcA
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
  {n : Nat} {nA : U64} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **The donating plain send to a passive receiver, at a syscall entry** (module docstring). -/
theorem JSyscallA.sendDonPlainA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply blk fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (wa (L.curW s) 3664#u64) = 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendIpc (Z := Unit) blk false badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false true fp buf extra =
        ok (.Ok (), s2, a) ∧
      Sched.WakeEndA σ σ2 ∧ specPtr d ≠ σ.curThread ∧
      SIKA σ.idleThread (fun o => o = σ.curThread ∨ o = specPtr d) (fun o => o = specPtr d) true σ1 σ2 ∧
      (∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart ∧ x.tcbSchedContext = none) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hws : WritesIn st s (L.wr s (stA (L.curW s)) sched.TS_RESTART) (fun b => b = stA (L.curW s)) := by
    refine writesIn_wr ?_
    rw [stA_eq]
    exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp)
  have hst1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA (L.curW s)) = sched.TS_RESTART :=
    rd_wr_eq (by rw [stA_eq]; exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp))
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1 hOS1 hws hst1
  set t := L.curW s with ht_def
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have kb1 : L.ksb s1 = L.ksb s := hws.1
  have cpu1 : L.cpu s1 = L.cpu s := hws.2.1
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have htZ : t ∈ Z.T := J.sr.curT
  set xt : Tcb := { xc with tcbState := .restart } with hxt
  have hkt : σ1.kheap (specPtr t) = some (.tcb xt) := by
    rw [hσ1, ← ct]; simp [stUpdA, setObjA, hxt]
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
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
  have htd : t ≠ d := fun h => by
    have : (L.mem s1 (stA t)).val = 3 := h ▸ hdst
    rw [hst1] at this
    unfold sched.TS_RESTART at this
    simp at this
  have hdt : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hkdσ : σ.kheap (specPtr d) = some (.tcb xd) := by
    rw [← hkd, hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne hdt]
  -- the sender and the receiver in the spec
  obtain ⟨hft, hcaps⟩ : xt.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) := hsnd xc hkc
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J1.j.1.sch.core]; exact hCs _ J1.j.1.sch.cpuCs
  have hO : SchedOpsEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) :=
    (ipcSchedOpsA (ar := ar) J1.iplaced J1.ipcPlace hc hmb hmax htu).2.2.1
  have hF : SchedFootEA st Z.T E Rp Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  have hSR : IpcSchedRelA st Z m κ s1 σ1 := ⟨Z.Q, Z.R, J1.sr⟩
  have hdth : Z.th d = some .tcb := (J1.sr.thT d).2 hd
  have hon : L.mem s1 (affA d) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff d hd)
    have y := hCs _ J1.j.1.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnb : tsCode xt.tcbState ≠ 3 := by simp [hxt, tsCode]
  have hu := J1.bufFrameA hd hkd true
  have hrep := J1.repOKA hd
  have hoff := J1.slotOffEwA
  have hidle : specPtr t ≠ σ1.idleThread ∧ specPtr d ≠ σ1.idleThread := by
    obtain ⟨x, hx, hs⟩ := J1.sinv.idleTcb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hkt] at hx; cases hx; cases hs
    · rw [← h, hkd] at hx; cases hx; rw [hstd] at hs; cases hs
  -- the receiver's reply object, the sender's SC, the donation's side conditions
  obtain ⟨hd0, er, rr, edd, hsr⟩ := hrcv xd hkdσ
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
  have hrep := J1.repOKA hd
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
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have kt := spec_at (sched.set_thread_state.restart_blk (Es := ∅) s t (BXI.blk J.sys.ent.bxi)
    htH (runnable_ok J.running).1 (runnable_ok J.running).2) hst
  have kt1 := kt.2.2.2
  have hscs : sc = L.mem s (scA t) := by rw [hsc_def]; exact kt1.scf htH
  have hsc1 : L.mem s1 (scA t) ≠ 0#u64 := by rw [kt1.scf htH]; exact J.cur.2
  have hsc0 : sc ≠ 0#u64 := hsc1
  have hscC : sc ∈ Z.C := J1.sr.rest.scMem t htZ hsc1
  have htSc : xt.tcbSchedContext = some (scNameA m sc) := by
    rw [Endp.schedTcbScA J1.sr htZ hkt, ← hsc_def, optScA, if_neg hsc0]
    rfl
  have hDon : DonA σ1 (specPtr t) xt := by
    intro sc' hsc'
    obtain ⟨y, k, hy, hb⟩ := J1.sr.inv.back (specPtr t) xt sc' hkt hsc'
    refine ⟨fun h => ?_, fun y' k' hy' => by rw [hy] at hy'; cases hy'; exact hb⟩
    obtain ⟨x, yi, ki, -, -, hyi, hti⟩ := J1.sinv.idleSc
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
  have hmig : L.mem s1 (affA d) = L.mem s1 (scCoreA sc) := by
    have x := hCs _ (J1.sr.core.aff d hd)
    have y := J1.scCpu sc hscC
    refine UScalar.eq_of_val_eq ?_
    rw [J1.sr.scCore sc hscC]
    omega
  have hV1 : L.mem s1 (wa t 3664#u64) = 0#u64 := by
    have hta := J.sr.core.tcbs t htZ
    have hv : (wa t 3664#u64).val = t.val + 3664 := by
      have := hta.fits
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [← hV]
    refine hws.mem_eq (field_aligned hta (by simp) (by simp)) fun c => ?_
    have h' := congrArg (fun w : U64 => w.val) c
    simp only [hv, Endp.val_st (J.iplaced.e.tcb t htZ)] at h'
    omega
  have hRun : SndRunA σ1 (specPtr t) xt :=
    J.sndRunA hCs h1 (by rw [hxt]; rfl) (fun dm pr hm => by
      refine J1.sinv.ctQ (by show σ.schedulerAction = .resumeCurThread; rw [J.sr.sch.act]; unfold actOfA; rw [if_pos J.actW]) dm pr ?_
      rw [show σ1.curThread = specPtr t from ct]
      exact hm) rfl rfl hidle.1
  have hal := J1.bufAlign0A hd hkd true
  have hRB : RelIfBound σ1 (specPtr t) := J1.sr.rd _ _ hkt (Or.inl hRun.1)
  have hRel := relIfBoundSc_donPlainA (st := st) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1
    (epDeq (.recvEP (specPtr d :: q)) (specPtr d)) hkt hkd hft hal htSc hRun.2.1.2 hRB badge.bv grant hcaps
    (specPtr r)
  have pd := send_ipc_recv_donPlain_fpA (st := st) (ar := ar) a J1.sr J1.ipcPlace J1.iplaced.e J1.ep J1.reply
    J1.sr.place J1.j.1.st J1.j.1.cv J1.bufCover J1.bufNative hoff htZ hkt hRun hp hk1 hd hkd hu hrep badge grant
    grantReply blk hft hcaps (sc := sc) (r := r) hscC hsc0 hRrp hri rfl
    (by
      refine UScalar.eq_of_val_eq ?_
      have h := Endp.schedTcbScA J1.sr hd hkd
      rw [hd0] at h
      unfold optScA at h
      split_ifs at h with c
      rw [c])
    (affE t htZ) (affE d hd) hmig hV1 hni hstd hRel
  -- P1's invariants after the send
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J1.j7.unp
  have I := J1.delIn hA hPl W
  have D := J.decPreA hslot hext
  have hc1 := D.cb.restart (BXI.blk J.sys.ent.bxi).1.choose_spec.choose_spec.tcbs kt1 kt.2.2.1
  have hH : H p = some .ep := J.utIpc.ep p hp
  have P := (J.toJStage3A.sysPlace hext hslot hcov).keepO hOS1 kb1
  have hnames : ∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s1 x) p k := fun k hk' => by
    rw [hH] at hk'
    cases hk'
    exact ⟨slot, hslot, by rw [hOS1.capA hslot, hcap]; exact names_ep⟩
  have p1 := Fl4ProofsA64.P1.W7.R.ST.endpoint.send_ipc.recvS (st := st) (ar := ar) (Vc' := Z.V) (Vc := Z.V)
    (Ub := Ub) (Pt := Pt) hA a blk false badge grant grantReply true t p P (BXI.blk J1.sys.ent.bxi) I.del.sca I.ts
    J1.sys.sysl J1.symL hH (by rw [epState_eq]; exact hep2) hnames hc1
    (by rw [hst1]; unfold sched.TS_RESTART sched.TS_INACTIVE; decide) (fun _ => hsc1)
    (D.rv.restart kt1 (D.rv.zero htH D.nvm))
  obtain ⟨⟨s2, a2⟩, eb, ⟨⟨ha2, σ2, hspecI, E2, ⟨Q, Rl, sr2⟩, rs2, wD, scn⟩, p1post⟩⟩ :=
    exists_of_specA (WP.spec_and pd p1)
  simp only at ha2 eb E2 sr2 rs2 wD scn p1post
  subst ha2
  have hmem : ((), σ2) ∈ (sendIpc (Z := Unit) blk false badge.bv grant grantReply true (specPtr t) (specPtr p) σ1).1 := by
    rw [hspecI]; exact Set.mem_singleton _
  have blk2 := p1post.2.2.1
  have hdec : syscall.decode_invocation st ar s a2 lbl len slot (capA st s slot) blk false true fp buf extra =
      ok (.Ok (), s2, a2) := by
    rw [hcap, decodeEndpoint_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, ← ht_def, hst]
    rw [show endpoint.send_ipc st ar s1 a2 blk false badge grant grantReply true t p = ok (s2, a2) from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  -- the spec outcome's record facts
  set M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d with hMdef
  set Nq : ObjRef → Prop := fun o => o = specPtr d with hNdef
  have K : SIKA σ1.idleThread M Nq true σ1 σ2 :=
    sendIpc_recv_sikA (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal blk false
      badge.bv grant grantReply true hcaps (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2 hDon
      (fun _ => by rw [htSc]; simp) (fun c => by cases c) _ hmem
  have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σ1 σ2 :=
    sendIpc_recv_ufrA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal blk false badge.bv grant
      grantReply true hcaps _ hmem
  have hact : ActTcbA σ1 (specPtr t) := by
    have h := (J1.schedValid.act J.act (fun c => hidle.1 (ct ▸ c))).1
    obtain ⟨x, sc', ex, es, a'⟩ := h
    exact ⟨x, sc', ct ▸ ex, es, a'⟩
  have Qs : QSendA σ1 σ2 :=
    sendIpc_recv_qsA (i := σ1.idleThread) (M := M) (N := Nq) J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal
      blk false badge.bv grant grantReply true (Or.inl ⟨hft, hcaps⟩) (Or.inl rfl) (Or.inr rfl) rfl hidle.1 hidle.2
      hDon (fun _ => by rw [htSc]; simp) (fun _ => scActive_of_actTcbA hact hkt)
      (fun e' r dd h => by
        obtain ⟨xr, k, b⟩ := J1.repOKA hd xd hkd e' r dd h
        exact ⟨xr, k, by rw [b]; simp⟩) _ hmem
  have sv : SchedValidA σ2 :=
    sendIpc_recv_schedValidFA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal blk false
      badge.bv grant grantReply true (Or.inl ⟨hft, hcaps⟩) hstd
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hft, by simp, hd0, hact⟩)))) J1.schedValid J1.rqDomPrioA _ hmem
  have run : StIs (specPtr d) .running σ2 := sendIpc_recv_runningA hk1 blk false badge.bv grant grantReply true _ hmem
  -- the senders and receivers before and after
  have hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ1.kheap (specPtr u) = some (.tcb x) →
      (x = xt ∨ x = xd) := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [h, hkt] at hx; cases hx; exact Or.inl rfl
    · rw [h, hkd] at hx; cases hx; exact Or.inr rfl
  have hst2 : L.mem s2 (stA t) = L.mem s1 (stA t) := by
    have hta := J1.sr.core.tcbs t htZ
    refine (wD.mono fun _ h => h).mem_eq (a_st hta).1 ?_
    have hv := Endp.val_st hta
    rintro (c | ⟨r, hr, c⟩ | ⟨c, -⟩ | c | c)
    · have apart : ∀ u ∈ Z.T, u ≠ t → u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := fun u hu ne => by
        have := J1.sr.place.apart u t .tcb .tcb ((J1.sr.thT u).2 hu) ((J1.sr.thT t).2 htZ) ne
        have hsz : ObjKindA.size .tcb = 4096 := rfl
        omega
      rcases c with c | ⟨u, hu, -, c⟩ | ⟨r, c⟩ | c
      · have := J1.iplaced.e.et p hp t htZ; unfold Endp.EW at c; omega
      · have := (J1.iplaced.e.tcb u hu).fits
        unfold TL at c
        by_cases e : u = t
        · subst e; omega
        · have := apart u hu e; omega
      · rw [Endp.regA_val (J1.iplaced.e.tcb d hd) (regIdxA_lt r)] at c
        have := regIdxA_lt r
        have := apart d hd htd.symm
        omega
      · have := J1.iplaced.e.bt _ c t htZ; omega
    · have := J1.iplaced.e.rt r hr t htZ
      rw [c, Endp.rTcbA_val] at hv
      omega
    · exact c.elim
    · have h' := congrArg (fun w : U64 => w.val) c
      simp only [hv, Endp.val_st (J1.iplaced.e.tcb d hd)] at h'
      exact htd (UScalar.eq_of_val_eq (by omega))
    · rw [stA_eq] at c
      exact J1.tcbWord_offMwrA htZ (by simp) (by simp) c
  have hres : ∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart := by
    intro x hx
    rw [ct] at hx
    obtain ⟨y, hy, r⟩ := E2.tcb t htZ
    rw [hx] at hy
    cases hy
    have h2 : tsCode x.tcbState = 2 := by rw [← r.st, hst2, hst1]; unfold sched.TS_RESTART; rfl
    revert h2
    cases x.tcbState <;> intro h2 <;> first | rfl | (simp [tsCode] at h2) | (rename_i e; cases e; simp [tsCode] at h2)
  have after : ∀ u ∈ Z.T, M (specPtr u) → ∀ x, σ2.kheap (specPtr u) = some (.tcb x) →
      epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rcases hu with h | h
    · rw [specPtr_inj h] at hx
      have h2 := hres x (by rw [ct]; exact hx)
      rw [h2]
      exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx
      rw [run x hx]
      exact ⟨rfl, fun _ h => by cases h⟩
  have wk : NtfnWaitKeepA Z.T N (L.mem s1) (L.mem s2) :=
    J1.ntfnWait_sendA (W := False) htZ hp hd hdb (wD.mono fun _ h => Or.inl h)
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) :=
    wD.mono fun _ h => donFpA_splitA J1.sr.core.tcbs htZ hp hd
      (Or.inl (h.imp id (Or.imp id (Or.imp (fun c => c.1.elim) id))))
  have wN : WritesIn st s1 s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) :=
    wI.mono fun _ h => h.elim
      (fun h => h.elim (ewrite_stepNA_buf J1.sr.core.tcbs) fun h => Or.inl (Or.inl (Or.inl h)))
      fun h => Or.inl (Or.inr (Or.inr (Or.inr h)))
  have notM : ∀ c < n, ¬ M (m.idleThreadOf c) := by
    intro c hc' h
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc'
    rcases h with h | h
    · rw [h, hkt] at hy; cases hy; cases hs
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
        · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
          rw [hkt] at hx0; cases hx0
          exact absurd (g.fault.trans hft) hf
        · obtain ⟨x0, hx0, g⟩ := K.tcbB hy
          rw [hkd] at hx0; cases hx0
          exact absurd (g.fault.trans (FaultStOkA.none J1.sinv.faultSt hkd (by
            rw [hstd]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf)
    · intro y hy dm pr hm
      rcases hy with rfl | rfl
      · refine J1.sinv.ctQ (by show σ.schedulerAction = .resumeCurThread; rw [J.sr.sch.act]; unfold actOfA; rw [if_pos J.actW]) dm pr ?_
        rw [show σ1.curThread = specPtr t from ct]
        exact hm
      · obtain ⟨x, hx, hr⟩ := J1.sinv.rq dm pr _ hm
        rw [hkd] at hx; cases hx; rw [hstd] at hr; cases hr
    · intro y hy
      cases hy
      refine ⟨fun h => hdt (h.trans (show σ1.curThread = specPtr t from ct)), hidle.2, fun c hc' h =>
        notM c hc' (Or.inr h), fun z hz => by rw [run z hz]; rfl⟩
    · intro y hy
      cases hy
      exact ⟨xd, hkd⟩
    · exact J.noSwitch
  have hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s1 (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rcases hu with e | e <;> rw [specPtr_inj e] at h
    · rw [hst1] at h; revert h; unfold sched.TS_RESTART sched.TS_RUNNING_VM; decide
    · rw [h] at hdst; revert hdst; unfold sched.TS_RUNNING_VM; decide
  have ntfn := J1.ntfn_ipcA wI K E2 wk (fun u hu hm x hx p h => by
    rcases hMs u hu hm x hx with rfl | rfl
    · cases h
    · rw [hstd] at h; cases h) (fun u hu hm x hx => (after u hu hm x hx).2)
  have J2 := J1.of_ipcStepUA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wN U2.1 U2.2.1 Qs
    (J1.specZero_of_recvBufA hd hkd U2.2.2) (fun _ _ => rfl) (BlkOK.bxi blk2) sysl symL
    userOK j7 sr2 E2 ntfn rs2 J1.deadExt.reply K.ipcKeep (J1.tw_ipcA wI) sinv
    (K.sidle J1.sidle notM (J1.sidle.rdyA J1.sinv))
    (J1.runVcpu_ipcA wI K E2 hMv) (J1.blkQ_ipcA K E2 wk after) sv
  have hwake : Sched.WakeEndA σ σ2 := by
    have E3 := Sched.sendIpc_recv_endA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hal blk false badge.bv
      grant grantReply true (Or.inl ⟨hft, hcaps⟩) hstd
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hft, by simp, hd0, hact⟩))))
      J1.schedValid J1.rqDomPrioA J.noSwitch hDon hidle.1 hidle.2 _ hmem
    have B : Sched.BLA σ1 σ2 := Sched.sendIpc_recv_blA J1.sr.place s1 J1.j.1.st J1.j.1.cv hdth hk1 hkt hkd hft hal
      blk false badge.bv grant grantReply true hcaps _ hmem
    have B0 : Sched.BLA σ σ1 := Sched.BLA.tcbW hkc
    refine ⟨PreO.trans B0 B, E3.1, fun _ x hx => Or.inr (hres x hx)⟩
  have hK : SIKA σ.idleThread (fun o => o = σ.curThread ∨ o = specPtr d) (fun o => o = specPtr d) true σ1 σ2 := by
    rw [ct]; exact K
  refine ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, by rw [ct]; exact hmem, hdec, hwake, fun e => hdt (e.trans ct), hK,
    fun x hx => ⟨hres x hx, scn x (by rw [← ct]; exact hx)⟩, Q, Rl, J2⟩

set_option maxHeartbeats 2000000 in
/-- **From a donating operation's end record to `RecvPreA`**: the caller is still `Restart` and has lost its SC
(module docstring). -/
theorem JSyscallA.nbWakeEpiDonA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {σ2 : State Unit} {s2 : S} {Q1 : U64 → U64 → List U64} {R1 : U64 → List U64}
    (J2 : JStage3A st AR { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m)
    (W : Sched.WakeEndA σ σ2) (off : OffQA σ.curThread σ2)
    (hx : ∀ x, σ2.kheap σ.curThread = some (.tcb x) → x.tcbState = .restart ∧ x.tcbSchedContext = none) :
    getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
    ∃ σ3 s3, ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have P0' := J.toRecvPreA
  have B := Sched.BodyEndA.ofWakeA (nA := hPl.ipa) J J2 W
  have thr : σ2.curThread = σ.curThread := B.2
  have htZ : t ∈ Z.T := J.sr.curT
  obtain ⟨x2, hx2, -⟩ := J2.ep.tcb t htZ
  have hk2c : σ2.kheap σ.curThread = some (.tcb x2) := by rw [ct]; exact hx2
  have hk2 : σ2.kheap σ2.curThread = some (.tcb x2) := by rw [thr]; exact hk2c
  obtain ⟨hst2, hsc2⟩ := hx x2 hk2c
  have act2 : ∀ sc, x2.tcbSchedContext = some sc → ScActiveAtA σ2 sc := fun sc hs =>
    absurd (hsc2.symm.trans hs) (by simp)
  have get2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
    rw [← hst2]; exact threadGet_eqA Tcb.tcbState hk2c
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩ :=
    J.epiBridgeA hA hPl J2 B.1 thr hk2 hst2 (fun d p => by rw [thr]; exact off.1 d p) (by rw [thr]; exact off.2.1)
      act2 (fun e => off.2.2 _ e thr)
  refine ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, fun x hxx => ?_, Q3, R3, P3⟩
  rw [own3 x hxx]
  exact hsc2


set_option maxHeartbeats 2000000 in
/-- **`NBSendRecv` / `NBSendWait` donating to a passive receiver ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSendDonFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv grant grantReply fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hcap : capA st s slot = .Endpoint p badge true recv grant grantReply)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbSchedContext = none ∧ ∃ e r dd, y.tcbState = .blockedOnReceive e (some r) dd)
    (hV : L.mem s (wa (L.curW s) 3664#u64) = 0#u64) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendIpc (Z := Unit) false false badge.bv grant grantReply true σ.curThread (specPtr p) σ1).1 ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) false false true fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = none) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hmem, hdec, W, hdne, K, hres, Q1, R1, J2⟩ :=
    J.sendDonPlainA (lbl := lbl) (len := len) (buf := buf) (blk := false) (fp := fp)
      hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hp hk hsnd hrcv hV
  have P0' := J.toRecvPreA
  have f1 : σ1.curThread = σ.curThread ∧ σ1.readyQueues = σ.readyQueues ∧ σ1.releaseQueue = σ.releaseQueue ∧
      σ1.schedulerAction = σ.schedulerAction := by rw [hσ1]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨-, f1q, f1r, f1a⟩ := f1
  have off : OffQA σ.curThread σ2 := by
    refine ⟨fun dm pr h => ?_, fun h => ?_, fun u e eu => ?_⟩
    · rcases K.rq dm pr _ h with h | h | h
      · rw [f1q] at h; exact P0'.noQ dm pr h
      · exact hdne h.symm
      · rw [f1a] at h; exact J.noSwitch _ h
    · have := K.rls _ h
      rw [f1r] at this
      exact P0'.notRel this
    · rcases K.act with c | c | ⟨y, hy, c⟩
      · rw [c, f1a] at e; exact J.noSwitch u e
      · rw [c] at e; cases e
      · rw [c] at e
        cases e
        exact hdne (hy.symm.trans eu)
  obtain ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩ :=
    J.nbWakeEpiDonA hA hPl J2 W off hres
  exact ⟨xc, σ1, σ2, σ3, s2, s3, hkc, hσ1, hsp, hmem, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩

end

end

end Fl4ProofsA64.P3
