/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority of a runnable thread that is queued or current**
(`JSyscallA.setPrioQueuedA`): `decode_invocation` at a syscall entry for the SetPriority label, `set_priority` being
`dequeue; set_prio; enqueue; reschedule_required` (`setPriority_queuedA`, spec `setPriority_queuedSpecA`), the record step
`JStage3A.prioQ_stepA`.

* `SchedSRA.qBitNeA`: a thread of the current core in a spec ready queue has its `Q_QUEUED` bit set.
* `prioStageA`: the scheduler relation and the state words across the `PRIO` write after the dequeue.

Named premises as `JSyscallA.setPrioInactiveA`. The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioQStepA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem Sched.SchedSRA.qBitNeA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hm : specPtr t ∈ σ.readyQueues x.tcbDomain x.tcbPriority) :
    (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 := by
  intro h0
  obtain ⟨x', hk', hd, -, hpr⟩ := H.rest.prio t ht
  rw [hk] at hk'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hk')
  have hpe := ofNat_prio_eqA hpr
  have hq0 := H.rest.rq _ (H.core.prio t ht)
  rw [hpe] at hq0
  rw [hd, hq0, ← hon, mem_map_specPtrSc] at hm
  exact H.core.notQ ht h0 (H.core.aff t ht) (H.core.prio t ht) hm

theorem prioStageA {Z : XSetsA} {m : McState} {κ : U64 → U64} {sd : S} {σd : State Unit}
    (H : SchedSRA st Z m κ sd σd) (S0 : StEqA Z.T (L.mem sd) σd) {t v : U64} (ht : t ∈ Z.T) {y : Tcb}
    (hy : σd.kheap (specPtr t) = some (.tcb y)) (hq0 : (L.mem sd (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hv : v.val < 256) :
    SchedSRA st Z m κ (L.wr sd (prioA t) v) (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)) ∧
      StEqA Z.T (L.mem (L.wr sd (prioA t) v)) (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)) := by
  have aP : Aligned (prioA t) := (a_prio (H.core.tcbs t ht)).1
  have vP := val_prio (H.core.tcbs t ht)
  refine ⟨H.prioWrA ht hy hq0 hv, S0.keep (fun u hu => ?_) (fun u x hx => ?_)⟩
  · have hua := H.core.tcbs u hu
    rw [stA_eq]
    refine mem_wr_ne' aP (field_aligned hua (by simp) (by simp)) (fun e => ?_)
    have k : (3328#u64 : U64).val = 3328 := by simp
    have e' : (wa u 3328#u64).val = t.val + 3448 := by rw [← e]; exact vP
    rw [Notif.tfield_val hua (by simp)] at e'
    by_cases e2 : u = t
    · subst e2; omega
    · have := H.place.apart u t .tcb .tcb ((H.thT u).2 hu) ((H.thT t).2 ht) e2
      rw [show ObjKindA.size .tcb = 4096 from rfl] at this
      omega
  · obtain ⟨z, hz, e⟩ := prioBwdA hy hx
    exact ⟨z, hz, by rw [e]⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB SetPriority of a runnable thread that is queued or current** (module docstring). -/
theorem JSyscallA.setPrioQueuedA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (hrun : runnable y.tcbState = true)
    (hqc : (∃ d q, specPtr t ∈ σ.readyQueues d q) ∨ specPtr t = σ.curThread) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  -- the target's TCB after the restart write
  obtain ⟨y1, hy1, hy1c, hy1o⟩ : ∃ y1, σ1.kheap (specPtr t) = some (.tcb y1) ∧
      (specPtr t = σ.curThread → y1.tcbState = .restart) ∧ (specPtr t ≠ σ.curThread → y1 = y) := by
    by_cases e : specPtr t = σ.curThread
    · rw [e, hkc] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨{ xc with tcbState := .restart }, by rw [e]; simp only [hσ1, stUpdA, setObjA, Function.update_self],
        fun _ => rfl, fun h => absurd e h⟩
    · refine ⟨y, ?_, fun h => absurd h e, fun _ => rfl⟩
      rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne e]; exact hy
  have hrun1 : runnable y1.tcbState = true := by
    by_cases e : specPtr t = σ.curThread
    · rw [hy1c e]; rfl
    · rw [hy1o e]; exact hrun
  have hSt : StEqA Z.T (L.mem s1) σ1 := fun u hu z hz => (J1.ep.at_tcb hu hz).st
  have hcq : tsCode y1.tcbState ≠ 3 ∧ tsCode y1.tcbState ≠ 4 := by
    revert hrun1
    cases y1.tcbState <;> simp [Notif.tsCode, runnable]
  have hnb : ∀ q, y1.tcbState ≠ .blockedOnNotification q := fun q h => by
    rw [h] at hrun1; simp [runnable] at hrun1
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff t ht)
    have y := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  -- queued or current, on both sides
  have hqc1 : specPtr t ∈ σ1.readyQueues y1.tcbDomain y1.tcbPriority ∨ specPtr t = σ1.curThread := by
    rcases hqc with ⟨d, q, hm⟩ | h
    · left
      obtain ⟨hd, hq⟩ := rqDomPrio_of_schedA J1.sr _ d q y1 hy1 hm
      rw [← hd, ← hq]; exact hm
    · right; exact h
  have hqcC : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ∨ t = L.curW s1 := by
    rcases hqc1 with hm | h
    · exact Or.inl (J1.sr.qBitNeA ht hon1 hy1 hm)
    · exact Or.inr (specPtr_inj (h.trans J1.sr.sch.curThread))
  have hcw : L.curW s1 = L.curW s := specPtr_inj (J1.sr.sch.curThread.symm.trans J.sr.sch.curThread)
  -- the spec invariants at the restart state and the target
  have sact1 : SActA σ1 :=
    ⟨fun u h => by rw [hσ1] at h ⊢; exact J.sact.f1 u h,
      ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
        Or.inr (Or.inl rfl)⟩⟩
  have L1 : LoopInvA σ1 m n := ⟨J1.sinv, J1.sidle, sact1⟩
  have hnidle : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
    obtain ⟨z, hz, hz'⟩ := J1.sidle.f3 c hc
    rw [e, hy1] at hz
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
    rw [hz'] at hrun1
    cases hrun1
  have hT : TgtA (specPtr t) σ1 := by
    rcases hqc1 with hm | hc
    · exact J1.schedValid.rq _ _ _ hm
    · have hcn : σ1.curThread ≠ σ1.idleThread := fun e => by
        obtain ⟨x, hx, hs⟩ := J1.sinv.idleTcb
        rw [← e, ← hc, hy1] at hx
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
        rw [hy1c hc] at hs
        cases hs
      have := J1.schedValid.act J.act hcn
      rw [← hc] at this
      exact this
  -- dequeue
  obtain ⟨sd, ed, σd, d, kd, rd, -, SRd, Fd⟩ := exists_of_specA (dequeue_refines_localA J1.sr ht hon1)
  have hond := yieldAffKeepA J1.sr SRd ht ht hon1
  have dm : ((), σd) ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue (specPtr t) σ1).1 := by
    rw [d]; exact Set.mem_singleton _
  have hnqd : NoQ (specPtr t) σd :=
    (deqD (specPtr t) (fun _ => True) (fun _ _ _ => trivial) σ1
      ⟨Sched.SchedValidA.toFIA J1.schedValid, rqDomPrio_of_schedA J1.sr, trivial⟩ _ dm).2.2
  have hq0 : (L.mem sd (inqA t) &&& sched.Q_QUEUED) = 0#u64 := SRd.toSchedSRN.qBit0 ht hond hnqd
  have Sd := tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) (specPtr t) dm
  have hyd : σd.kheap (specPtr t) = some (.tcb y1) := by rw [congrArg (fun z => z.kheap) Sd.1.1]; exact hy1
  have states_d : StEqA Z.T (L.mem sd) σd :=
    hSt.keep (fun u hu => by
        rw [stA_eq]
        exact yieldWordKeepA J1.sr.toSchedSRN J1.sr.curT (Fd.wr.mono fun _ h => Or.inl h) hu (Or.inl rfl))
      (fun u x hx => ⟨x, by rw [← congrArg (fun z => z.kheap) Sd.1.1]; exact hx, rfl⟩)
  -- the priority write, enqueue, reschedule
  obtain ⟨SR2, S2⟩ := prioStageA SRd states_d ht hyd hq0 hWidth
  have hon2 := yieldAffKeepA SRd SR2 ht ht hond
  have hrunp : ∀ x, (prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val)).kheap (specPtr t) = some (.tcb x) →
      runnable x.tcbState = true := fun x hx => by
    rw [prioKhA, if_pos rfl] at hx
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
    exact hrun1
  have hnrp : specPtr t ∉ (prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val)).releaseQueue := by
    show specPtr t ∉ σd.releaseQueue
    rw [rd]; exact hT.2
  obtain ⟨se, ee, σe, e, ke, re, hae, wE, SRe⟩ := exists_of_specA
    (enqueue_refines_localA SR2 t ht hon2 (fun _ => (SR2.relOn ht hon2).2 hnrp) hrunp)
  have FE := MFrA.of_sw (Z := { Z with Q := deqQA (st := st) s1 t Z.Q }) (m := m) ke
    (wE.mono fun _ h => SR2.toSchedSRN.enq_swr ht h)
  have states_e : StEqA Z.T (L.mem se) σe :=
    S2.keep (fun u hu => by
        rw [stA_eq]
        exact yieldWordKeepA SR2.toSchedSRN SR2.curT (FE.wr.mono fun _ h => Or.inl h) hu (Or.inl rfl))
      (fun u x hx => ⟨x, by rw [ke] at hx; exact hx, rfl⟩)
  obtain ⟨sr, er, σr, Qr, r, kr, rr, wR, SRr⟩ := exists_of_specA (reschedule_required_refinesA SRe states_e)
  have FR := MFrA.of_sw (Z := { Z with Q := enqQA st (L.wr sd (prioA t) p) t (deqQA (st := st) s1 t Z.Q) }) (m := m) kr wR
  have F2 := FE.trans FR rfl rfl
  have em : ((), σe) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue (specPtr t)
      (prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val))).1 := by rw [e]; exact Set.mem_singleton _
  have rm : ((), σr) ∈ (rescheduleRequired (Z := Unit) σe).1 := by rw [r]; exact Set.mem_singleton _
  have Se := tcbSchedAction_enq_memA (specPtr t) em
  have Rs := rescheduleRequired_memA rm
  have eqd : σd = { σ1 with readyQueues := σd.readyQueues, schedulerAction := σd.schedulerAction } := Sd.1.1
  have hσe : σe = { prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val) with
      readyQueues := σe.readyQueues, schedulerAction := σe.schedulerAction } := Se.1.1
  have hσr : σr = { σe with readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction } := Rs.1.1
  have eqr : σr = { prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val) with
      readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction } :=
    hσr.trans (by rw [hσe])
  -- the spec invariants
  obtain ⟨LI, sv, -, -⟩ := prioQ_specInvA L1 J1.schedValid (rqDomPrio_of_schedA J1.sr) hy1 hrun1 hT hnidle d rfl e r
  -- the concrete equation and the decode
  have hsp1 : sched.set_priority st s1 t p = ok sr :=
    setPriority_queuedA (hSt t ht y1 hy1) hrun1 hqcC ed ee er
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), sr, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbSetPriority_postA hstall he hp ha hle hr,
      hsp1, bind_ok]
  have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  -- the concrete invariant
  have hca : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (wa (L.curW s) K) = L.mem s (wa (L.curW s) K) := fun K h1 h2 h3 =>
    mem_wr_ne' sA (field_aligned hca h1 h2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hca hca (by simp) h1 (fun _ => by simpa using Ne.symm h3))
  have hcN : t = L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) → t = L.curW s := fun e => by
    rw [show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s1 from rfl] at e
    exact e.trans hcw
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac sr := by
    have h := sched.set_priority.blk (st := st) s1 t p (BXI.blk J1.sys.ent.bxi) htH hWidth
      (fun e => by
        rw [hcN e]
        rw [show L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) from far 3592#u64 (by simp) (by simp) (by simp)]
        exact RS.cur.1)
      (fun e => by
        rw [hcN e]
        rw [show L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) from far 3464#u64 (by simp) (by simp) (by simp)]
        exact RS.cur.2.1)
      (fun e => by
        rw [hcN e]
        rw [show L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) from far 3464#u64 (by simp) (by simp) (by simp)]
        exact RS.cur.2.2)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σr m
  have J2 := J1.prioQ_stepA ht hWidth hy1 hcq hnb SRd Fd eqd hq0 F2 SRr eqr LI sv (BlkOK.bxi blk) sysl symL userOK j7
  have hSet := setPriority_queuedSpecA (σp := prioStateA σd (specPtr t) y1 (BitVec.ofNat 8 p.val))
    (BitVec.ofNat 8 p.val) hy1 hrun1 hqc1 d (congrArg (fun z => z.kheap) eqd) rfl e r
  have hB : Sched.BodyEndA σ σr m := by
    have kh : σr.kheap = Function.update σ1.kheap (specPtr t)
        (some (.tcb { y1 with tcbPriority := BitVec.ofNat 8 p.val })) := by
      have h := congrArg (fun z => z.kheap) eqr
      simp only [prioStateA, updKSc] at h
      rw [h, kd]
    exact Sched.BodyEndA.ofChoose J hkc hy1 kh Rs.2
      ((congrArg (fun z => z.curTime) eqr).trans (congrArg (fun z => z.curTime) eqd))
      ((congrArg (fun z => z.machineState.lastMachineTime) eqr).trans
        (congrArg (fun z => z.machineState.lastMachineTime) eqd))
      ((congrArg (fun z => z.curThread) eqr).trans (congrArg (fun z => z.curThread) eqd))
      ((congrArg (fun z => z.curSc) eqr).trans (congrArg (fun z => z.curSc) eqd))
      ((congrArg (fun z => z.consumedTime) eqr).trans (congrArg (fun z => z.consumedTime) eqd))
      ((congrArg (fun z => z.releaseQueue) eqr).trans (congrArg (fun z => z.releaseQueue) eqd))
  exact ⟨xc, σ1, σr, sr, hkc, rfl, hsp, fun κs => by
    rw [fl4InvokeTcb_setPriorityA _ hSet]; rfl, hdec, _, _, J2, hB⟩

end

end

end Fl4ProofsA64.P3
