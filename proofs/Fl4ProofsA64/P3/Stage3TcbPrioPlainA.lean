/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority of a thread whose priority word is the only write**:
inactive, blocked on a reply, or runnable but neither queued nor current.

* **`setPriority_wordA`**: FL4's `set_priority` is one `PRIO` word write in these cases.
* **`tcbPriority_plainSpecA`**: the spec writes `tcbPriority` only.
* **`JSyscallA.setPrioPlainA`**: `decode_invocation` at a syscall entry (record step `JStage3A.prioWr_stepA`).

Named premises as `JSyscallA.setPrioInactiveA`. The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem setPriority_wordA {s : S} {t p : U64} {y : Tcb} {P : Prop}
    (hSt : (L.mem s (stA t)).val = tsCodeA y.tcbState)
    (hpl : y.tcbState = .inactive ∨ (∃ r, y.tcbState = .blockedOnReply r) ∨
      (runnable y.tcbState = true ∧ P))
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hc : t ≠ L.curW s) :
    sched.set_priority st s t p = ok (L.wr s (prioA t) p) := by
  have hw : (L.mem s (stA t)) = 0#u64 ∨ (L.mem s (stA t)) = 5#u64 ∨ (L.mem s (stA t)) = sched.TS_RUNNING ∨
      (L.mem s (stA t)) = sched.TS_RESTART ∨ (L.mem s (stA t)) = sched.TS_RUNNING_VM := by
    rcases hpl with h | ⟨r, h⟩ | ⟨h, -⟩
    · rw [h] at hSt; exact Or.inl (UScalar.eq_of_val_eq hSt)
    · rw [h] at hSt; exact Or.inr (Or.inl (UScalar.eq_of_val_eq hSt))
    · revert h hSt
      cases hs : y.tcbState with
      | running => intro hSt _; exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RUNNING] using hSt))))
      | restart => intro hSt _; exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RESTART] using hSt)))))
      | ext e => cases e; intro hSt _; exact Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RUNNING_VM] using hSt)))))
      | _ => intro _ h; simp [runnable] at h
  have hq : sched.queued st s t = ok false := by
    rw [eq_of_spec_fd (Fl4ProofsA64.P1.sched.queued.spec (L := L) s t)]; simp [hq0]
  have hne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW s) = ok false := by
    unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp [hc]
  have hsp : obj.Tcb.set_prio st t s p = ok (L.wr s (prioA t) p) := eq_of_spec_fd (obj.Tcb.set_prio.spec s t p)
  rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s t), bind_ok]
  rcases hw with h | h | h | h | h <;> rw [h] <;>
    simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
      sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_NTFN, ite_false, ite_true,
      hq, bind_ok, Bool.false_eq_true, cur_thread_ok, hne, hsp]

/-- The spec's `set_priority` of an inactive, reply-blocked, or runnable thread that is neither queued nor current
writes `tcbPriority` only. -/
theorem setPriority_plainA {σ : State Unit} {t : ObjRef}
    {x : Tcb} {P : Prop} (prio : Priority) (hk : σ.kheap t = some (.tcb x))
    (hpl : x.tcbState = .inactive ∨ (∃ r, x.tcbState = .blockedOnReply r) ∨
      (runnable x.tcbState = true ∧ P))
    (hc : t ≠ σ.curThread) (hnq : ∀ d q, t ∉ σ.readyQueues d q) :
    setPriority t prio σ = ({((), updKSc σ t (.tcb {x with tcbPriority := prio}))}, False) := by
  have hGet := Notif.getThreadState_eq hk
  have hSet0 : threadSetPriority (Z := Unit) t prio σ =
      ({((), updKSc σ t (.tcb {x with tcbPriority := prio}))}, False) :=
    threadSet_eqSc (fun y => {y with tcbPriority := prio}) hk
  unfold setPriority
  rw [nd_bind_oneSc hGet]
  rcases hpl with h | ⟨r, h⟩ | ⟨h, -⟩
  · rw [if_neg (show ¬ runnable x.tcbState = true by rw [h]; decide), nd_bind_oneSc hSet0, h]
    change (Fl4Spec.NonDet.pure () >>= fun _ => Fl4Spec.NonDet.pure ()) _ = _
    exact nd_bind_oneSc (m := Fl4Spec.NonDet.pure ()) (a := ()) rfl _
  · rw [if_neg (show ¬ runnable x.tcbState = true by rw [h]; simp [runnable]), nd_bind_oneSc hSet0, h]
    change (Fl4Spec.NonDet.pure () >>= fun _ => Fl4Spec.NonDet.pure ()) _ = _
    exact nd_bind_oneSc (m := Fl4Spec.NonDet.pure ()) (a := ()) rfl _
  · rw [if_pos h]
    have hd : threadGet (Z := Unit) Tcb.tcbDomain t σ = ({(x.tcbDomain, σ)}, False) :=
      threadGet_eqSc _ hk
    have hp : threadGet (Z := Unit) Tcb.tcbPriority t σ = ({(x.tcbPriority, σ)}, False) :=
      threadGet_eqSc _ hk
    rw [nd_bind_oneSc hd, nd_bind_oneSc hp,
      nd_bind_oneSc (show getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ =
        ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) from by
          unfold getTcbQueue
          exact nd_bind_oneSc (m := Fl4Spec.NonDet.gets _) rfl _),
      nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ =
        ({(σ.curThread, σ)}, False) from rfl),
      if_neg (show ¬ (t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread) from
        fun h => h.elim (hnq _ _) hc)]
    exact hSet0

theorem tcbPriority_plainSpecA {σ : State Unit} {t auth : ObjRef} {slot : CslotPtr}
    {x : Tcb} {P : Prop} (prio : Priority) (hk : σ.kheap t = some (.tcb x))
    (hpl : x.tcbState = .inactive ∨ (∃ r, x.tcbState = .blockedOnReply r) ∨
      (runnable x.tcbState = true ∧ P))
    (hc : t ≠ σ.curThread) (hnq : ∀ d q, t ∉ σ.readyQueues d q) :
    (fl4InvokeTcb (.threadControlSched t slot none none (some (prio, auth)) none)).run σ =
      ({(.ok [], updKSc σ t (.tcb {x with tcbPriority := prio}))}, False) := by
  have hSet := setPriority_plainA prio hk hpl hc hnq
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_returnOkD () σ),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD hSet),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB SetPriority of a thread that only has its priority word written** (module docstring). -/
theorem JSyscallA.setPrioPlainA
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
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
    (hpl : y.tcbState = .inactive ∨ (∃ r, y.tcbState = .blockedOnReply r) ∨
      (runnable y.tcbState = true ∧ ∀ d q, specPtr t ∉ σ.readyQueues d q)) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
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
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne htc]; exact hy
  have hSt : StEqA Z.T (L.mem s1) σ1 := fun u hu z hz => (J1.ep.at_tcb hu hz).st
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  -- the target's state and ready-queue bit
  have hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4 := by
    rcases hpl with h | ⟨r, h⟩ | ⟨h, -⟩
    · rw [h]; simp [Notif.tsCode]
    · rw [h]; simp [Notif.tsCode]
    · revert h
      cases y.tcbState <;> simp [Notif.tsCode, runnable]
  have hnb : ∀ q, y.tcbState ≠ .blockedOnNotification q := fun q h => by
    rcases hpl with h' | ⟨r, h'⟩ | ⟨h', -⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
    · rw [h] at h'; cases h'
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff t ht)
    have y := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnq : ∀ d q, specPtr t ∉ σ1.readyQueues d q := fun d q hm => by
    rcases hpl with h | ⟨r, h⟩ | ⟨-, h⟩
    · obtain ⟨z, hz, hr⟩ := J1.sr.run.1 d q _ hm
      rw [hy1] at hz; cases hz
      rw [h] at hr; cases hr
    · obtain ⟨z, hz, hr⟩ := J1.sr.run.1 d q _ hm
      rw [hy1] at hz; cases hz
      rw [h] at hr; cases hr
    · exact h d q hm
  have hq0 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := J1.sr.toSchedSRN.qBit0 ht hon1 hnq
  have hcurNe : t ≠ L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) := fun e => htc (by
    rw [show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s1 from rfl] at e
    rw [e, ← J1.sr.sch.curThread]
    rfl)
  have hsp1 : sched.set_priority st s1 t p = ok (L.wr s1 (prioA t) p) :=
    setPriority_wordA (hSt t ht y hy1) hpl hq0 (fun e => hcurNe e)
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), L.wr s1 (prioA t) p, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbSetPriority_postA hstall he hp ha hle hr,
      hsp1, bind_ok]
  have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac (L.wr s1 (prioA t) p) := by
    have h := sched.set_priority.blk (st := st) s1 t p (BXI.blk J1.sys.ent.bxi) htH hWidth
      (fun e => absurd e hcurNe) (fun e => absurd e hcurNe) (fun e => absurd e hcurNe)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (prioStateA σ1 (specPtr t) y (BitVec.ofNat 8 p.val)) m
  have J2 := J1.prioWr_stepA (st := st) ht hWidth hy1 hq0
    hcq hnb
    (BlkOK.bxi blk) sysl symL userOK j7
  refine ⟨xc, σ1, _, _, hkc, rfl, hsp, fun κs => ?_, hdec, J2, Sched.BodyEndA.ofTcbUpd J hkc hy1 rfl⟩
  rw [tcbPriority_plainSpecA _ hy1 hpl (fun e => htc e) hnq]
  rfl

end

end

end Fl4ProofsA64.P3
